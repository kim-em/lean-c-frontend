/-
Copyright (c) 2026 the lean-c-frontend contributors. All rights reserved.
Released under the Apache License 2.0, see the file LICENSE.
-/
import LeanCFrontend

/-!
# Compile-time tests: preprocessing needs a checked environment

`ExternalCpp.CheckedEnv` can only come from `ExternalCpp.checkTarget`, and
`preprocessFile`, `parseFile` and `ExternalCpp.run` accept nothing else, so a
library caller cannot preprocess with an environment whose ABI was never
checked. Each `#check_failure` below makes this module fail to build if the
term it is given elaborates.
-/

namespace LeanCFrontendTests.CheckedEnv
open LeanCFrontend

#guard_msgs (drop info) in
#check_failure (⟨default, Target.x86_64_linux⟩ : ExternalCpp.CheckedEnv)

#guard_msgs (drop info) in
#check_failure ({ env := default, target := Target.x86_64_linux } : ExternalCpp.CheckedEnv)

#guard_msgs (drop info) in
#check_failure ExternalCpp.CheckedEnv.mk

#guard_msgs (drop info) in
#check_failure fun (e : ExternalCpp.CppEnv) => preprocessFile e {} "f.c"

#guard_msgs (drop info) in
#check_failure fun (e : ExternalCpp.CppEnv) => parseFile e {} "f.c"

#guard_msgs (drop info) in
#check_failure fun (e : ExternalCpp.CppEnv) => ExternalCpp.run e {} "f.c"

end LeanCFrontendTests.CheckedEnv
