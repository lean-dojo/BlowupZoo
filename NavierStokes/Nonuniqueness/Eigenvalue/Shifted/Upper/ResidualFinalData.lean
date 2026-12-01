/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Data.Nat.Basic
public import CAS.Numerics.Json

/-!
# The parameters of the final residual Gram enclosure of the upper family

For every pair `a ≤ b < 25` (slot `b(b+1)/2 + a`): the parameters `t`, `t'` of the Cauchy-Schwarz
splits at the scale `2^24` (`finalTLits`, `finalTpLits`) and the entry error (`finalErrLits`) at
`2^120`; for every field the a priori bound of the diagonal split form (`finalDiagLits`) at `2^120`.
They are read from `Computation/Shifted/Data/Upper/residual-final.json`, written by
`Computation/Shifted/residual-final.py`; the checks of `ResidualCertificate` decide whether they are
valid.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

/-- The parameters `t` of the pairs at the scale `2^24`. -/
def finalTLits : List ℕ :=
  json_data% (include_str "../../../Computation/Shifted/Data/Upper/residual-final.json") "t"

/-- The parameters `t'` of the pairs at the scale `2^24`. -/
def finalTpLits : List ℕ :=
  json_data% (include_str "../../../Computation/Shifted/Data/Upper/residual-final.json") "tp"

/-- The a priori bounds of the diagonal split forms at the scale `2^120`. -/
def finalDiagLits : List ℕ :=
  json_data% (include_str "../../../Computation/Shifted/Data/Upper/residual-final.json") "diag"

/-- The entry errors of the pairs at the scale `2^120`. -/
def finalErrLits : List ℕ :=
  json_data% (include_str "../../../Computation/Shifted/Data/Upper/residual-final.json") "err"

end NavierStokes.Nonuniqueness.Shifted.Upper
