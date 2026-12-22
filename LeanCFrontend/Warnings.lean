/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend.GccWarningNames

/-!
# Warning options

GCC's options that control warnings by name (#473): `-WNAME`, `-Wno-NAME`,
`-Werror=NAME` and `-Wno-error=NAME`, in the order given, with `-Werror`,
`-Wno-error` and `-pedantic-errors`. A name the frontend supports
(`WarningName`) is carried out as GCC 14 carries it out; every other name
GCC knows is refused where it could change whether GCC accepts the program
(`WarningOption.refusal`), and a name GCC does not know is an error, as in
GCC. docs/INTERFACE.md, *Warning options*, is the contract.

The rules were found black-box with GCC 14 (`gcc14-gcc`):
- each option applies in order: `-WNAME` and `-Werror=NAME` enable the
  warning, `-Wno-NAME` disables it; `-Werror=NAME` makes it an error and
  `-Wno-error=NAME` a warning again, whatever came before, and neither is
  undone by `-Wno-NAME` (`-Werror=X -Wno-X -WX` is an error);
- an explicit `-Werror=NAME` or `-Wno-error=NAME` decides the kind whatever
  `-fpermissive` says, before or after it; without either, the kind is the
  diagnostic's own: an error for the four warnings that GCC 14 makes errors
  (unless `-fpermissive`), a warning otherwise;
- `-w`, and a system header, suppress a diagnostic unless it is an error
  both by its own kind and by the options: so a warning that `-Werror=NAME`
  makes an error is suppressed, and an error that GCC 14 makes by default
  is not (`WarningState.outcome`).
-/

namespace LeanCFrontend

/-- A warning option of the command line. `Options.warnings` keeps them in
the order given, which GCC's meaning depends on. -/
inductive WarningOption where
  /-- `-WNAME`; `-W` alone, GCC's `-Wextra`, is `NAME` empty. -/
  | enable (name : String)
  /-- `-Wno-NAME`. -/
  | disable (name : String)
  /-- `-Werror=NAME`. -/
  | error (name : String)
  /-- `-Wno-error=NAME`. -/
  | noError (name : String)
  /-- `-Werror`. -/
  | allErrors
  /-- `-Wno-error`. -/
  | noAllErrors
  /-- `-pedantic-errors`. -/
  | pedanticErrors
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

namespace WarningOption

/-- The option as written on the command line. -/
def spelling : WarningOption → String
  | .enable n => "-W" ++ n
  | .disable n => "-Wno-" ++ n
  | .error n => "-Werror=" ++ n
  | .noError n => "-Wno-error=" ++ n
  | .allErrors => "-Werror"
  | .noAllErrors => "-Wno-error"
  | .pedanticErrors => "-pedantic-errors"

instance : ToString WarningOption := ⟨spelling⟩

/-- The warning option a command-line argument is, if it is one: every
argument that starts with `-W`, but GCC's `-Wa,`, `-Wl,` and `-Wp,`, which
pass options to other programs, and `-pedantic-errors`. -/
def parse? (a : String) : Option WarningOption :=
  if a == "-pedantic-errors" then some .pedanticErrors
  else if a == "-Werror" then some .allErrors
  else if a == "-Wno-error" then some .noAllErrors
  else if !a.startsWith "-W" then none
  else if a.startsWith "-Wa," || a.startsWith "-Wl," || a.startsWith "-Wp," then none
  else if a.startsWith "-Werror=" then some (.error (a.drop 8).toString)
  else if a.startsWith "-Wno-error=" then some (.noError (a.drop 11).toString)
  else if a.startsWith "-Wno-" then some (.disable (a.drop 5).toString)
  else some (.enable (a.drop 2).toString)

end WarningOption

/-- The GCC warnings the frontend supports: it gives the diagnostics each
controls where GCC 14 gives them, so that `-Werror=NAME`, `-Wno-error=NAME`,
`-WNAME` and `-Wno-NAME` have GCC's meaning (docs/INTERFACE.md, *Warning
options*, lists the diagnostics of each). -/
inductive WarningName where
  | implicitFunctionDeclaration
  | implicitInt
  | intConversion
  | incompatiblePointerTypes
  | pointerSign
  | deprecatedDeclarations
  deriving DecidableEq, Repr, Inhabited, BEq, Hashable

namespace WarningName

def all : List WarningName :=
  [.implicitFunctionDeclaration, .implicitInt, .intConversion, .incompatiblePointerTypes,
   .pointerSign, .deprecatedDeclarations]

/-- The name, as in `-WNAME`. -/
def gccName : WarningName → String
  | .implicitFunctionDeclaration => "implicit-function-declaration"
  | .implicitInt => "implicit-int"
  | .intConversion => "int-conversion"
  | .incompatiblePointerTypes => "incompatible-pointer-types"
  | .pointerSign => "pointer-sign"
  | .deprecatedDeclarations => "deprecated-declarations"

/-- The diagnostics it controls (docs/INTERFACE.md, *Warning options*, says
which occurrences of each). -/
def diagnosticIds : WarningName → List String
  | .implicitFunctionDeclaration => ["decl.implicit-function"]
  | .implicitInt => ["decl.implicit-int"]
  | .intConversion => ["conv.int-to-pointer", "conv.pointer-to-int"]
  | .incompatiblePointerTypes => ["conv.incompatible-pointer"]
  | .pointerSign => ["conv.char-pointer-sign", "conv.incompatible-pointer"]
  | .deprecatedDeclarations => ["warn.deprecated"]

def ofGccName? (n : String) : Option WarningName := all.find? (·.gccName == n)

end WarningName

/-- What the warning options in effect say about one warning: whether it is
enabled, and whether `-Werror=NAME` (`some true`) or `-Wno-error=NAME`
(`some false`) came last, if either did. -/
structure WarningState where
  enabled : Bool := true
  asError : Option Bool := none
  deriving DecidableEq, Repr, Inhabited, BEq

/-- GCC's spelling of `-Werror=implicit-function-declaration`. -/
def errorImplicitFunctionDeclaration : String := "error-implicit-function-declaration"

/-- The state of the warning `n` after the options `os`, in order. Every
warning the frontend supports is enabled by default (GCC 14 does not enable
`-Wpointer-sign` by default, but the frontend reports
`conv.char-pointer-sign` in every mode, as PLAN.md says; that changes only
warnings). -/
def warningState (os : Array WarningOption) (n : WarningName) : WarningState :=
  os.foldl (init := {}) fun st o =>
    match o with
    | .enable m =>
      if m == n.gccName then { st with enabled := true }
      else if m == errorImplicitFunctionDeclaration && n == .implicitFunctionDeclaration then
        { enabled := true, asError := some true }
      else st
    | .disable m => if m == n.gccName then { st with enabled := false } else st
    | .error m => if m == n.gccName then { enabled := true, asError := some true } else st
    | .noError m => if m == n.gccName then { st with asError := some false } else st
    | _ => st

/-- The diagnostic a site that the warning gives, in the state `st`: none
(`none`), a warning (`some false`) or an error (`some true`). `baseError`:
the diagnostic is an error without warning options (one of the four that
GCC 14 makes errors, without `-fpermissive`); `quiet`: warnings are not
reported there (`-w`, or a system header). -/
def WarningState.outcome (st : WarningState) (baseError quiet : Bool) : Option Bool :=
  if !st.enabled then none
  else
    let err := st.asError.getD baseError
    if quiet && !(baseError && err) then none else some err

/-- The more severe of two outcomes (`WarningState.outcome`). -/
def WarningState.worse : Option Bool → Option Bool → Option Bool
  | some true, _ | _, some true => some true
  | some false, _ | _, some false => some false
  | none, none => none

/-! ## Names the frontend refuses -/

/-- The GCC warning names whose `-Wno-NAME` GCC 14 carries out in a way the
frontend cannot (black-box tests, `scripts/gcc-warning-names.sh` and
docs/INTERFACE.md, *Warning options*): `all` and `implicit` disable
`-Wimplicit-function-declaration` and `-Wimplicit-int` where they are not
set explicitly, and `return-mismatch` and
`declaration-missing-parameter-type` are errors by default in GCC 14 that
`-Wno-NAME` and `-Wno-error=NAME` make GCC accept, which the frontend
rejects in every mode. -/
def refusedDisable : List String :=
  ["all", "implicit", "return-mismatch", "declaration-missing-parameter-type"]

/-- The names whose `-Wno-error=NAME` the frontend refuses: those of
`refusedDisable` that are errors by default in GCC 14. -/
def refusedNoError : List String := ["return-mismatch", "declaration-missing-parameter-type"]

/-- The names whose `-WNAME` the frontend refuses: `system-headers`, which
reports warnings, and so the errors `-Werror=NAME` makes of them, in system
headers, where the frontend does not report them. -/
def refusedEnable : List String := ["system-headers"]

/-- GCC's warning option named `n`, if there is one. -/
def gccWarning? (n : String) : Option GccWarning := gccWarnings.find? (·.name == n)

/-- The option that takes a value which `n`, `NAME=VALUE` (or for
`-Wlarger-than-`, `NAME-VALUE`), names, with the value. -/
def gccValueWarning? (n : String) : Option (GccWarning × String) :=
  match n.splitOn "=" with
  | base :: v :: rest =>
    (gccWarning? (base ++ "=")).map fun w => (w, "=".intercalate (v :: rest))
  | _ =>
    if n.startsWith "larger-than-" then
      (gccWarning? "larger-than-").map fun w => (w, (n.drop 12).toString)
    else none

/-- Whether `v` is a value GCC accepts for an option whose value has the
form `a`. A size must be written in decimal digits, without a unit (GCC
also accepts units, which the frontend refuses). -/
def GccWarningArg.accepts (a : GccWarningArg) (v : String) : Bool :=
  match a with
  | .none => false
  | .range lo hi => match v.toNat? with
    | some k => lo ≤ k && k ≤ hi && v.all Char.isDigit
    | Option.none => false
  | .choice ws => ws.contains v
  | .size => !v.isEmpty && v.all Char.isDigit
  | .other => false

/-- The identifier of the error for a warning option GCC rejects. -/
def unknownWarningId : String := "option.unknown-warning"

/-- The identifier of the error for a warning option GCC accepts but the
frontend cannot carry out faithfully. -/
def unsupportedWarningId : String := "option.unsupported-warning"

/-- Why the frontend refuses the warning option `o`, if it does: the
diagnostic's identifier (`option.unknown-warning` where GCC rejects the
option too, `option.unsupported-warning` where GCC accepts it but the
frontend cannot carry it out faithfully) and its message. docs/INTERFACE.md,
*Warning options*, gives the rules. -/
def WarningOption.refusal (o : WarningOption) : Option (String × String) :=
  let unknown (m : String) := some (unknownWarningId, m)
  let unsupported (m : String) := some (unsupportedWarningId, m)
  let noOption (n : String) := unknown s!"'{o}': no option '-W{n}'"
  let unrecognized := unknown s!"unrecognized command-line option '{o}'"
  let notSupported (n : String) :=
    unsupported s!"'{o}' is not supported: the frontend does not give GCC's -W{n} diagnostics (lean-cfront --warning-names lists the names it supports)"
  match o with
  | .allErrors =>
    unsupported "'-Werror' is not supported: it makes every warning an error, and the frontend gives only some of GCC's warnings (use -Werror=NAME with the names lean-cfront --warning-names lists)"
  | .pedanticErrors =>
    unsupported "'-pedantic-errors' is not supported: it makes an error of every pedantic warning, which the frontend does not give (docs/INTERFACE.md, Warning options)"
  | .noAllErrors => none
  | .error n =>
    if n.isEmpty then unknown "missing argument to '-Werror='"
    else if (WarningName.ofGccName? n).isSome then none
    else match gccWarning? n with
      | some w => if w.forC && w.arg == .none then notSupported n else
        if w.forC then noOption n else none
      | none => match gccValueWarning? n with
        | some (w, _) => if w.forC then notSupported n else none
        | none => noOption n
  | .noError n =>
    if n.isEmpty then unknown "missing argument to '-Wno-error='"
    else if (WarningName.ofGccName? n).isSome then none
    else if refusedNoError.contains n then
      unsupported s!"'{o}' is not supported: GCC 14 makes -W{n} an error by default, which the frontend cannot make a warning"
    else if n == errorImplicitFunctionDeclaration then notSupported n
    else match gccWarning? n with
      | some _ => none
      | none => if (gccValueWarning? n).isSome then none else noOption n
  | .disable n =>
    if n.isEmpty then unrecognized
    else if (WarningName.ofGccName? n).isSome then none
    else if refusedDisable.contains n then
      if refusedNoError.contains n then
        unsupported s!"'{o}' is not supported: GCC 14 makes -W{n} an error by default, which the frontend cannot disable"
      else
        unsupported s!"'{o}' is not supported: it disables -Wimplicit-function-declaration and -Wimplicit-int where no option names them, which the frontend does not do"
    -- GCC rejects the negative form of these (`-Wno-error-implicit-function-declaration`,
    -- `-Wno-larger-than-`, `-Wno-format=2`, `-Wno-no-larger-than`).
    else if n == errorImplicitFunctionDeclaration || n.startsWith "larger-than-" then unrecognized
    else if (gccValueWarning? n).isSome then unrecognized
    else if n.startsWith "no-" && (gccWarning? n).isSome then unrecognized
    -- Every other `-Wno-NAME`, even of a name GCC does not know, GCC accepts
    -- without a diagnostic.
    else none
  | .enable n =>
    if n.isEmpty || (WarningName.ofGccName? n).isSome || n == errorImplicitFunctionDeclaration then none
    else if refusedEnable.contains n then
      unsupported s!"'{o}' is not supported: it reports warnings in system headers, where the frontend does not report them"
    else match gccWarning? n with
      | some w => if w.arg == .none then none else unrecognized
      | none => match gccValueWarning? n with
        | some (w, v) =>
          if w.arg == .other then
            unsupported s!"'{o}' is not supported: the frontend does not check the values of -W{w.name}"
          else if w.arg.accepts v then none
          else if w.arg == .size && !v.isEmpty && v.front.isDigit then
            unsupported s!"'{o}' is not supported: the frontend accepts only a size written in decimal digits"
          else unknown s!"invalid argument '{v}' to '-W{w.name}'"
        | none => unrecognized

/-- The errors for the warning options `os` that the frontend refuses
(`WarningOption.refusal`), as `(id, message)`, in order. -/
def warningRefusals (os : Array WarningOption) : Array (String × String) :=
  os.filterMap (·.refusal)

/-- The supported warning names with the diagnostics each controls, one per
line, the name first (`lean-cfront --warning-names`). -/
def warningNamesText : String :=
  String.join (WarningName.all.map fun n => " ".intercalate (n.gccName :: n.diagnosticIds) ++ "\n")

end LeanCFrontend
