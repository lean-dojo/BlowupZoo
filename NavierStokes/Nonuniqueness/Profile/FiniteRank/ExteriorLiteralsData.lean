/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.ExteriorProgram
public import CAS.Numerics.CompactRows

/-!
# The literals of the exterior program

The moments `J_n` (`n ≤ 600`) and `μ_e` (`e ≤ 300`) rounded to `2^-56`, packed as in
`ExteriorLiterals`, one row of `hex_rows%` each; written by
`Computation/FiniteRankCertificates/generate-exterior-energy.py`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank

open CAS.Numerics

/-- The row of the literal `jSym`. -/
def exteriorRowJSym : Binary64WordTree 1 :=
  hex_rows% 66 601 (include_str "Data/exterior-jsym.hex")

/-- The row of the literal `jPos`. -/
def exteriorRowJPos : Binary64WordTree 1 :=
  hex_rows% 66 601 (include_str "Data/exterior-jpos.hex")

/-- The row of the literal `muSym`. -/
def exteriorRowMuSym : Binary64WordTree 1 :=
  hex_rows% 92 299 (include_str "Data/exterior-musym.hex")

/-- The row of the literal `muPos`. -/
def exteriorRowMuPos : Binary64WordTree 1 :=
  hex_rows% 92 301 (include_str "Data/exterior-mupos.hex")

/-- The row of the literal `muNeg`. -/
def exteriorRowMuNeg : Binary64WordTree 1 :=
  hex_rows% 92 301 (include_str "Data/exterior-muneg.hex")

/-- The literals of the exterior program. -/
def exteriorLiterals : ExteriorLiterals where
  jSym := exteriorRowJSym.getNat 0
  jPos := exteriorRowJPos.getNat 0
  muSym := exteriorRowMuSym.getNat 0
  muPos := exteriorRowMuPos.getNat 0
  muNeg := exteriorRowMuNeg.getNat 0

end NavierStokes.Nonuniqueness.FiniteRank
