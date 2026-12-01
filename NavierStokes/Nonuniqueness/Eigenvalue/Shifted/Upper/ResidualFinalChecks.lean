/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualGrams
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.ResidualFinalData
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualGramFinal

/-!
# The final checks of the residual Gram enclosure of the upper family

The Gram enclosures of the upper family with the final parameters (`ResidualFinalData`) as a
`Shifted.ResidualCertificate family`, and the kernel checks of its diagonal bounds and entry errors
(`residualCertificate_checked`). Written by `Computation/Shifted/residual-final.py`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Shifted.Upper

/-- **The residual certificate of the family.** -/
def residualCertificate : ResidualCertificate family :=
  { residualGrams with
    tLits := finalTLits
    tpLits := finalTpLits
    diagLits := finalDiagLits
    errLits := finalErrLits }

/-- The final parameters pass their rational checks. -/
theorem residualCertificate_checked : residualCertificate.Checked :=
  ⟨by decide +kernel, by decide +kernel⟩

end NavierStokes.Nonuniqueness.Shifted.Upper
