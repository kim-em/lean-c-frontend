/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.Interp.Eval
import LeanCFrontend.Interp.FlatInit
import LeanCFrontend.Interp.PtrTypes

/-!
# Running a program

`run` executes `main` and returns the *set* of observations it found. Where
the AST leaves an evaluation order open, a run makes a choice
(`Interp.choose`). Without a seed, the runs explore every sequence of
choices depth-first, up to `Config.maxRuns` runs; with a seed, there is one
run whose choices are pseudo-random. See `docs/INTERP.md`.
-/

namespace LeanCFrontend.Interp

open Ast

/-- The number of pointer types with their own tags (from `Tag.firstPtr`). -/
def ptrTagCount : Nat := 256 - Tag.firstPtr.toNat

/-- The state of `pointerTags`: the memo of `PtrTypes.query`, the
composites met, and the keys of the pointer types met, in order. -/
abbrev PtrState (p : Program) := Squash (PtrTypes.Memo p) × Std.HashSet Nat × Array String

mutual
/-- The keys of the pointer types `evs` meets (`PtrTypes.evC`), appended to
the state's, with the members of each composite it meets for the first
time walked where it meets it; up to `ptrTagCount` keys, the rest having
no tags of their own. -/
partial def addPtrEvents (p : Program) (evs : Array PtrTypes.Ev) (st : PtrState p) : PtrState p :=
  evs.foldl (init := st) fun st e =>
    if st.2.2.size ≥ ptrTagCount then st
    else match e with
      | .key k => if st.2.2.contains k then st else (st.1, st.2.1, st.2.2.push k)
      | .comp id =>
        if st.2.1.contains id then st
        else ((p.composites[id]?.map (·.members)).getD #[]).foldl
          (fun st m => addPtrType p m.type.ty st) (st.1, st.2.1.insert id, st.2.2)

/-- The keys of the pointer types within `ty` (its own, and those of its
pointees, elements, members, and return and parameter types), in the order
a walk down it meets them, appended to the state's. Each node of `ty` is
walked once (`PtrTypes.query`): a walk down its tree would take time
exponential in its depth on a type whose components are shared (issue
#298). -/
partial def addPtrType (p : Program) (ty : CType) (st : PtrState p) : PtrState p :=
  let (S, evs) := PtrTypes.query st.1 ty
  addPtrEvents p evs.1 (S, st.2.1, st.2.2)
end

/-- An effective-type tag for each object pointer type of the program (the
types of its objects, members and expressions), so that an object of one
pointer type read through an lvalue of an incompatible one is detected
(C11 6.5p7). Past the tags available, the rest share `Tag.ptr`, which
agrees with every pointer tag. -/
def pointerTags (p : Program) : PtrTags × Std.HashMap UInt8 String := Id.run do
  let mut st : PtrState p := (default, {}, #[])
  for g in p.globals do st := addPtrType p g.type.ty st
  for c in p.composites do
    for m in c.members do st := addPtrType p m.type.ty st
  for fd in p.functions do
    st := addPtrType p (.function fd.type) st
    if let some b := fd.body then
      for prm in b.params do st := addPtrType p prm.var.type.ty st
      for l in b.locals do st := addPtrType p l.type.ty st
      for e in exprsOfStmt b.body #[] do st := addPtrType p e.ty.ty st
  let mut tags : PtrTags := {}
  let mut names : Std.HashMap UInt8 String := {}
  let mut next := Tag.firstPtr.toNat
  for k in st.2.2 do
    if next > 255 then break
    tags := tags.insert k (UInt8.ofNat next)
    names := names.insert (UInt8.ofNat next) s!"'{k}'"
    next := next + 1
  return (tags, names)

/-- The per-program context. -/
def mkCtx (p : Program) (t : Target) : Ctx := Id.run do
  let mut info : Array (Std.HashMap String LocalVar) := #[]
  let mut priv : Array (Std.HashSet String) := #[]
  let mut bySym : Std.HashMap String Nat := {}
  for h : i in [0:p.functions.size] do
    let fd := p.functions[i]
    let mut m : Std.HashMap String LocalVar := {}
    let mut ps : Std.HashSet String := {}
    if let some b := fd.body then
      for prm in b.params do m := m.insert prm.var.name prm.var
      for l in b.locals do m := m.insert l.name l
      let taken := addressTaken b.body
      for (n, _) in m.toList do
        if !taken.contains n then ps := ps.insert n
      bySym := bySym.insert fd.symbol i
    else if !bySym.contains fd.symbol then
      bySym := bySym.insert fd.symbol i
    info := info.push m
    priv := priv.push ps
  let fenvUsed := usesFenv p
  let floating := if fenvUsed then floatingFunctions p else {}
  let pure := pureFunctions p floating
  let (ptrTags, ptrTagNames) := pointerTags p
  return { prog := p, target := t, localInfo := info, funBySymbol := bySym, pureFns := pure,
           readOnlyFns := readOnlyFunctions p pure floating, privateLocals := priv, ptrTags, ptrTagNames,
           fenvUsed }

/-- The bytes a flattened static initialiser denotes (`denote`, whose
zero-run merging is proved to preserve them in `Interp/FlatInit.lean`),
with each address item the eight fragments of a pointer to its symbol's
allocation. -/
def flatBytes (items : Array DataItem) (loc : SrcPos) : M (Array MByte) := do
  let syms := (← get).symbols
  let mut labels : Std.HashMap (String × String) AllocId := {}
  for it in items do
    if let .addr sym _ := it then
      if !syms.contains sym then internal loc s!"unknown symbol '{sym}' in an initialiser"
    -- A label address: the label's allocation (`labelAlloc`).
    if let .labelAddr f l := it then
      let some fn := (← get).ctx.funBySymbol[f]?
        | internal loc s!"the label '{l}' of an unknown function '{f}' in an initialiser"
      labels := labels.insert (f, l) (← labelAlloc fn l)
  let addr (sym : String) (off : Int) : List MByte :=
    (List.range 8).map (MByte.frag (.addr (syms.getD sym 0) off))
  let label (f l : String) : List MByte :=
    (List.range 8).map (MByte.frag (.addr (labels.getD (f, l) 0) 0))
  return (denote addr label items.toList).toArray

/-- The labels on the statement that the label `first` labels, after it
(through `case` and `default` labels too), each mapped to `first` onto
`m`, unless `first` is itself mapped (to the first of an outer chain). -/
def stackedLabels (first : String) (s : Stmt) (m : Std.HashMap String String) : Std.HashMap String String :=
  if m.contains first then m else go s m
where
  go : Stmt → Std.HashMap String String → Std.HashMap String String
    | .label n s, m => go s (m.insert n first)
    | .case _ _ s, m | .default s, m => go s m
    | _, m => m

/-- Lay out every function, string literal and object with static storage
duration. -/
def setup : M Unit := do
  let p ← prog
  let t ← tgt
  -- Functions: one allocation each, so that function pointers are distinct.
  for h : i in [0:p.functions.size] do
    let fd := p.functions[i]
    let id ← newAlloc fd.name (.function i) 1 1 #[.lit 0] none (readOnly := true)
    let s ← get
    if (s.ctx.funBySymbol[fd.symbol]? == some i) then
      modify fun s => { s with symbols := s.symbols.insert fd.symbol id }
  -- The addresses of the labels the bodies take (`&&L`), made here, so
  -- that evaluating `&&L` allocates nothing: labels on one statement first
  -- share the first's (`IState.labelCanon`).
  for h : i in [0:p.functions.size] do
    if let some b := p.functions[i].body then
      let canon := foldS (fun m _ => m) (fun m st => match st with
          | .label n s => stackedLabels n s m
          | _ => m) ({} : Std.HashMap String String) b.body
      modify fun s => { s with labelCanon := canon.fold (fun m l c => m.insert (i, l) c) s.labelCanon }
      let taken := foldS (fun acc e => match e.node with
          | .labelAddr _ l => if acc.contains l then acc else acc.push l
          | _ => acc) (fun acc _ => acc) (#[] : Array String) b.body
      for l in taken do let _ ← labelAlloc i l
  -- glibc's ctype tables, when the program calls for them: created here,
  -- so that the functions returning them allocate nothing.
  for (fn, which) in [("__ctype_b_loc", "b"), ("__ctype_toupper_loc", "toupper"),
      ("__ctype_tolower_loc", "tolower")] do
    if p.functions.any (fun fd => fd.symbol == fn && fd.body.isNone) then
      let _ ← ctypeLoc which
  for sd in p.strings do
    let es := (t.intLayout sd.elem).size
    let mut bs := #[]
    for u in sd.units do bs := bs ++ leBytes u es
    let ty : CType := .array (.ofType (.int sd.elem)) (.fixed sd.units.size)
    let id ← newAlloc "a string literal" .string bs.size es bs (some ty) (readOnly := true)
    modify fun s => { s with symbols := s.symbols.insert sd.symbol id }
  for g in p.globals do
    -- An object whose flexible array member is initialised (#214) extends
    -- past its type's size, as its flattened initialiser does.
    let size := match g.init with
      | some gi => if gi.flexCount == 0 then sizeOf p t g.type.ty else flatSize gi.flat.toList
      | none => sizeOf p t g.type.ty
    -- glibc's `stdin`, `stdout` and `stderr` are modelled: pointers to
    -- opaque `FILE` objects.
    let stream := g.status == .declaration && (g.type.ty matches .pointer _) &&
      ["stdin", "stdout", "stderr"].contains g.symbol
    let kind := if g.status == .declaration && !stream then AllocKind.external else .static
    let bytes ← if stream then do
        let fp ← streamPtr g.symbol
        pure ((List.range 8).toArray.map (MByte.frag fp))
      else pure (Array.replicate size (.lit 0))
    let id ← newAlloc g.name kind size g.align bytes (some g.type.ty) (readOnly := g.readOnly)
    -- Its initialised flexible array elements have their declared type,
    -- as the elements of a fixed array would (`declTags` of the structure
    -- stops at the member).
    if let some gi := g.init then
      if gi.flexCount != 0 then
        if let .composite c := g.type.ty then
          if let some m := (p.composites[c]?.bind (·.members.back?)) then
            if let .array e .incomplete := m.type.ty then
              let pt := (← get).ctx.ptrTags
              modify fun s => { s with mem := s.mem.modify id fun a =>
                { a with tags := declTags p t pt (.array e (.fixed gi.flexCount)) m.offset a.tags } }
    if g.status != .declaration || !(← get).symbols.contains g.symbol then
      modify fun s => { s with symbols := s.symbols.insert g.symbol id }
  -- Aliases.
  for g in p.globals do
    if let some target := g.attrs.aliasOf then
      if let some id := (← get).symbols[target]? then
        modify fun s => { s with symbols := s.symbols.insert g.symbol id }
  for fd in p.functions do
    if let some target := fd.attrs.aliasOf then
      if let some id := (← get).symbols[target]? then
        modify fun s => { s with symbols := s.symbols.insert fd.symbol id }
  -- Initialisers. Their folding is part of the run: a free floating
  -- result there (`GlobalInit.freeFloat`) is recorded first. Its bytes do
  -- not record a NaN's free sign, which is so lost (`IState.signLost`).
  for g in p.globals do
    if let some gi := g.init then
      if let some loc := gi.freeFloat then
        noteFree loc
        loseSign
      let some (.addr id ..) := ((← get).symbols[g.symbol]?).map (Ptr.addr · 0) | pure ()
      let bs ← flatBytes gi.flat g.loc
      writeBytes id 0 (bs.extract 0 (if gi.flexCount == 0 then sizeOf p t g.type.ty else bs.size))

/-- Call `main`; its status. -/
def runMain : M Nat := do
  let p ← prog
  -- File-scope asm can change anything (define symbols, add constructors
  -- to `.init_array`, ...), so a program with any is not run.
  if let some a := p.fileAsms[0]? then
    unsupported "asm" a.loc "file-scope asm (the interpreter cannot model assembly)"
  let some idx := p.functions.findIdx? (fun fd => fd.name == "main" && fd.body.isSome)
    | unsupported "no-main" default "the program defines no function main"
  let fd := p.functions[idx]!
  let nparams := (fd.body.map (·.params.size)).getD 0
  let args ← if nparams == 0 then pure #[]
    else if nparams == 2 then do
      -- argc = 1, argv = { "a.out", NULL }.
      let name := "a.out".toUTF8.toList.map (fun b => MByte.lit b) |>.toArray |>.push (.lit 0)
      let sid ← newAlloc "argv[0]" .static name.size 1 name (some (.array (.ofType (.int .char)) (.fixed name.size)))
      let argvBytes := (List.range 8).toArray.map (MByte.frag (.addr sid 0)) ++ leBytes 0 8
      let charPtr : QualType := .ofType (.pointer (.ofType (.int .char)))
      let aid ← newAlloc "argv" .static 16 8 argvBytes (some (.array charPtr (.fixed 2)))
      let ps := fd.type.params.toArray
      pure #[(ps[0]?.getD (.ofType (.int .int)), Value.int 1),
             (ps[1]?.getD (.ofType (.pointer charPtr)), Value.ptr (.addr aid 0))]
    else unsupported "main-signature" fd.loc "main with neither zero nor two parameters"
  let r ← callFunction idx fd.type args fd.loc
  match r with
  | .int v => return toBits 8 v
  | _ => return 0

/-- One observation: how the run ended, and what it wrote to stdout. -/
structure Observation where
  outcome : Stop
  stdout : ByteArray
  /-- Where the run first executed a floating operation with a free result
  (`IState.freeFloat`), if it did. -/
  freeFloat : Option SrcPos := none
  deriving Inhabited

def renderLoc (p : SrcPos) : String :=
  if p.file.isEmpty then "<unknown>:0:0" else s!"{p.file}:{p.line}:{p.col}"

def Stop.render : Stop → String
  | .exit n => s!"exit {n}"
  | .abort _ => "abort"
  | .ub r loc msg => s!"ub {r} {renderLoc loc} -- {msg}"
  | .unsupported w loc msg => s!"unsupported {w} {renderLoc loc} -- {msg}"
  | .outOfFuel msg => s!"out-of-fuel -- {msg}"

/-- One run, replaying the choices `replay`. -/
def runOnce (ctx : Ctx) (cfg : Config) (replay : Array Nat) : Observation × Array (Nat × Nat) :=
  let s0 : IState := { ctx, cfg, fuel := cfg.fuel, replay, rng := cfg.seed.getD 0 }
  match (do setup; runMain : M Nat).run s0 with
  | .ok status s => ({ outcome := .exit status, stdout := s.out, freeFloat := s.freeFloat }, s.trace)
  | .error e s => ({ outcome := e, stdout := s.out, freeFloat := s.freeFloat }, s.trace)

/-- The next sequence of choices to explore, depth-first, or `none` when
every sequence has been explored. -/
def nextReplay (trace : Array (Nat × Nat)) : Option (Array Nat) := Id.run do
  let mut j := trace.size
  while j > 0 do
    j := j - 1
    let (c, n) := trace[j]!
    if c + 1 < n then
      return some ((trace.extract 0 j).map (·.1) |>.push (c + 1))
  return none

structure Result where
  observations : Array Observation
  runs : Nat
  complete : Bool
  seed : Option Nat := none
  /-- Where a run first executed a floating operation with a free result
  (`FloatBits.isFree`: an operation that is not exact with an operand that
  is a signalling NaN or a NaN result), in the first of the runs made that
  executed one; `none` when no run did, so that in every run every
  floating result was forced (`docs/INTERP.md`, *Free floating
  results*). -/
  freeFloat : Option SrcPos := none

def addObs (obs : Array Observation) (o : Observation) : Array Observation :=
  match obs.findIdx? (fun x => x.outcome.render == o.outcome.render && x.stdout.data == o.stdout.data) with
  -- An observation that some run with a free result gave is marked free.
  | some i => if obs[i]!.freeFloat.isNone && o.freeFloat.isSome then obs.set! i o else obs
  | none => obs.push o

def run (p : Program) (t : Target) (cfg : Config) : Result := Id.run do
  let ctx := mkCtx p t
  if cfg.seed.isSome then
    let (o, _) := runOnce ctx cfg #[]
    return { observations := #[o], runs := 1, complete := false, seed := cfg.seed,
             freeFloat := o.freeFloat }
  let mut obs := #[]
  let mut replay := #[]
  let mut runs := 0
  let mut free : Option SrcPos := none
  -- At most `maxRuns` iterations.
  for _ in [0:max cfg.maxRuns 1] do
    let (o, trace) := runOnce ctx cfg replay
    obs := addObs obs o
    if free.isNone then free := o.freeFloat
    runs := runs + 1
    match nextReplay trace with
    | none => return { observations := obs, runs, complete := true, freeFloat := free }
    | some r => replay := r
  return { observations := obs, runs, complete := false, freeFloat := free }

/-- The stable report of a run (`docs/INTERP.md`). -/
def Result.render (r : Result) : ByteArray := Id.run do
  let n := r.observations.size
  let mut out := s!"run: {n} observation{if n == 1 then "" else "s"} from {r.runs} run{if r.runs == 1 then "" else "s"} ({match r.seed with
    | some n => s!"seed {n}"
    | none => if r.complete then "complete" else "truncated"})\n".toUTF8
  out := out ++ (match r.freeFloat with
    | some loc => s!"floating: free {renderLoc loc}\n"
    | none => "floating: forced\n").toUTF8
  for h : i in [0:n] do
    let o := r.observations[i]
    out := out ++ s!"observation {i + 1}: {o.outcome.render}\nstdout {o.stdout.size}\n".toUTF8
    out := out ++ o.stdout ++ "\n".toUTF8
  return out

/-- The exit status of `lean-cfront --run`. -/
def Result.exitCode (r : Result) : UInt32 :=
  if r.observations.size != 1 then 121
  else match r.observations[0]!.outcome with
    | .exit n => n.toUInt32
    | .ub .. => 122
    | .unsupported .. => 123
    | .outOfFuel _ => 124
    | .abort _ => 125

end LeanCFrontend.Interp
