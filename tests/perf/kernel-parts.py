# Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
# Released under the Apache License 2.0, see the file LICENSE.
"""The modules of the compositional proof of tests/perf/kernel-wt.sh (issue
#269): one module per part (the facts about the program, and each chunk of
CHUNK objects and of CHUNK functions), each a `decide +kernel` on the
frozen literal of Consumer/Lit.lean, and Consumer/Parts/All.lean, which
assembles `WellTyped` from them (`Check.wellTyped_of_parts`).

Usage: kernel-parts.py CONSUMER_DIR CHUNK GLOBALS FUNCTIONS SHARED_GLOBALS SHARED_FUNCTIONS

The counts are the program's (an upper bound is enough: a chunk past the
end is empty, and each list ends with a `decide` of its size). Writes the
part modules' names, in order, to CONSUMER_DIR/parts.list.
"""
import os
import sys

HEADER = """import Consumer.Lit
open LeanCFrontend LeanCFrontend.Check
set_option maxHeartbeats 0
"""


def main():
    root, chunk = sys.argv[1], int(sys.argv[2])
    counts = [int(x) for x in sys.argv[3:7]]
    kinds = [("G", "Globals", "globals"), ("F", "Functions", "functions"),
             ("SG", "SharedGlobals", "sharedGlobals"), ("SF", "SharedFunctions", "sharedFunctions")]
    os.makedirs(os.path.join(root, "Consumer", "Parts"), exist_ok=True)
    mods = ["Facts"]
    with open(os.path.join(root, "Consumer", "Parts", "Facts.lean"), "w") as f:
        f.write(HEADER + "theorem facts : checkProgramFacts .x86_64_linux lit.elaborated.program = true := by\n"
                "  decide +kernel\n")
    proofs = []
    for (tag, name, field), n in zip(kinds, counts):
        steps = []
        for k, i in enumerate(range(0, n, chunk)):
            mod = f"{tag}{k}"
            mods.append(mod)
            steps.append(mod)
            with open(os.path.join(root, "Consumer", "Parts", mod + ".lean"), "w") as f:
                f.write(HEADER + f"theorem part : check{name}From .x86_64_linux lit.elaborated.program {i} {chunk} = true := by\n"
                        "  decide +kernel\n")
        lower = name[0].lower() + name[1:]
        proof = f"({lower}From_done (i := {len(steps) * chunk}) (by decide +kernel))"
        for mod in reversed(steps):
            proof = f"({lower}From_step Consumer.Parts.{mod}.part {proof})"
        proofs.append(proof)
    # Each part's theorem is `part` in its own namespace.
    for mod in mods:
        path = os.path.join(root, "Consumer", "Parts", mod + ".lean")
        text = open(path).read()
        text = text.replace("theorem ", f"namespace Consumer.Parts.{mod}\ntheorem ", 1) + f"end Consumer.Parts.{mod}\n"
        open(path, "w").write(text)
    with open(os.path.join(root, "Consumer", "Parts", "All.lean"), "w") as f:
        f.write("".join(f"import Consumer.Parts.{m}\n" for m in mods))
        f.write("open LeanCFrontend LeanCFrontend.Check\nset_option maxHeartbeats 0\n")
        f.write("theorem wt : WellTyped .x86_64_linux lit.elaborated.program :=\n")
        f.write("  wellTyped_of_parts Consumer.Parts.Facts.facts\n    " + "\n    ".join(proofs) + "\n")
    with open(os.path.join(root, "parts.list"), "w") as f:
        f.write("\n".join(mods) + "\n")


if __name__ == "__main__":
    main()
