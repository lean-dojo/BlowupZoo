/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyPotentialSharp
import PDE.Analysis.MeasureTheory.Integral

/-!
# The charges of the model errors on the resolved modes: the pointwise comparison

When the given field is replaced by its model on a cell, the charge on the remainder of a resolved
mode has to be covered by the box pair penalty of the leaf.
`Breakdown.CertCell.Assembly.epsResolvedStage_holds_of` proves this comparison, the proposition
`EpsResolvedStageHolds`, from the regularity statement `Internal.Sharp.SharpRegularStatement`. At
each point it is `Breakdown.CertCell.Assembly.Internal.EpsResolved.splitCharge_le_boxPair`: a charge
`splitCharge a b c` with `a`, `b`, `c` at most `boxPairCurl`, `boxPairStrain` and `boxPairVelocity`
of a mode is at most its `boxPairPenalty`. `NavierStokes.Unforced.CertCell.AssemblyPotentialEps`
applies the theorem.

## Motivation

When the given field is replaced by its model on a cell, the error is charged to the two
modes of each coupling. The charge on the remainder of a resolved mode has to be covered by
the box pair penalty of the leaf, which the sharp stage keeps for this purpose. This module
proves the comparison. It serves the cell layer (question `unforced`), in the potential stage
of the assembly.

## The idea

The remainder of a resolved mode is its true profile minus the part given by the state of
the cell. The charges are `epsPartnerCharge` and `longPartnerCharge`: each is a combination
`σ |curl ∇u|² + c_s |∇u|² + c_v |u|²` (`splitCharge`) with nonnegative coefficients built
from the error bounds of the model and two lengths. The conditions `eps_box` say that the
three coefficients of the sum of the two charges are at most the constants `boxPairCurl`,
`boxPairStrain`, `boxPairVelocity` of the leaf. So at each point the sum of the charges is at
most the box pair penalty. The remainder is square integrable on the cell by the regularity
statement of the sharp stage, so the inequality can be integrated with the weight `r`.

## Main results

* **all** `Breakdown.CertCell.Assembly.epsResolvedStage_holds_of`: the regularity statement
  `Internal.Sharp.SharpRegularStatement` gives the proposition `EpsResolvedStageHolds`.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.EpsResolved.splitCharge_le_boxPair`: if
  `a ≤ boxPairCurl ι`, `b ≤ boxPairStrain ι` and `c ≤ boxPairVelocity ι`, then
  `splitCharge a b c` of a mode is at most `boxPairPenalty ι` of its gradient and velocity.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.EpsResolved.splitCharge_nonneg_aux`: for
  nonnegative coefficients `splitCharge` is nonnegative.

There is one further lemma, `cnormSq_nonneg_aux`.

## Relations

The proposition `Breakdown.CertCell.Assembly.EpsResolvedStageHolds` is stated in
`NavierStokes.Unforced.CertCell.AssemblyPotentialParts`, the regularity statement
`Breakdown.CertCell.Assembly.Internal.Sharp.SharpRegularStatement` in
`NavierStokes.Unforced.CertCell.AssemblyPotentialSharp`.
`NavierStokes.Unforced.CertCell.AssemblyPotentialEps` applies the theorem to the proof of the
regularity statement.

The module uses the shared lemmas `PDE.Analysis.setIntegral_add_le_of_nonneg` of
`PDE.Analysis.MeasureTheory.Integral`.

## What stays open

The regularity of the remainders is a hypothesis of the theorem, and the inequalities
`eps_box` are fields of `PotentialConditions`. A cell system supplies the latter.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

open CellCert.CellAnalysis CellCert.CellFormula CellCalculus

namespace Internal

namespace EpsResolved

/-- For nonnegative coefficients `splitCharge` is nonnegative. -/
theorem splitCharge_nonneg_aux (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (U : Fin 12 → ℂ) :
    0 ≤ splitCharge a b c (velOf U) (gradOf U) := by
  unfold splitCharge
  exact add_nonneg (add_nonneg (mul_nonneg ha (cnorm_nonneg _)) (mul_nonneg hb (cnorm_nonneg _)))
    (mul_nonneg hc (cnorm_nonneg _))

/-- If `a ≤ T.boxPairCurl ι`, `b ≤ T.boxPairStrain ι`, `c ≤ T.boxPairVelocity ι`, then
`splitCharge a b c` of a vector `U` is at most `T.boxPairPenalty ι` of `U`. Here `T` are leaf
values, and the two sides take the velocity and gradient parts of `U`: `splitCharge a b c (velOf U)
(gradOf U) ≤ T.boxPairPenalty ι (strainOfVec U) (velOf U)`. -/
theorem splitCharge_le_boxPair (T : LeafValues) (ι : ℤ × ℤ) (a b c : ℝ)
    (h1 : a ≤ T.boxPairCurl ι) (h2 : b ≤ T.boxPairStrain ι) (h3 : c ≤ T.boxPairVelocity ι) (U : Fin 12 → ℂ) :
    splitCharge a b c (velOf U) (gradOf U) ≤ T.boxPairPenalty ι (strainOfVec U) (velOf U) := by
  unfold splitCharge LeafValues.boxPairPenalty
  rw [curlSq_strainOfVec, sumSq_strainOfVec, vecSq_velOf]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right h1 (cnorm_nonneg _))
    (mul_le_mul_of_nonneg_right h2 (cnorm_nonneg _))) (mul_le_mul_of_nonneg_right h3 (cnorm_nonneg _))

end EpsResolved

end Internal

open Internal.EpsResolved in
/-- The regularity statement `Internal.Sharp.SharpRegularStatement` of the sharp stage implies the
proposition `EpsResolvedStageHolds`. The conclusion says that on every cell, for a cell tuple, the
sum of the charges `epsPartnerCharge` and `longPartnerCharge` of the model errors on the remainders
of the resolved modes is at most the box pair penalty `boxPairAmount` of the leaf. It holds under
`CellStatesIn`, `AssemblyRegular`, `TrueFieldRegular`, `PotentialConditions` and `LowTailSplit`, and
the hypothesis supplies the summability and integrability of the terms of the sharp stage. -/
theorem epsResolvedStage_holds_of (hReg : Internal.Sharp.SharpRegularStatement) : EpsResolvedStageHolds := by
  intro k C nE nM D R A P states hstates hAR hTF hchk hLT K q v G H g κ F Pg ht ζ η
  obtain ⟨-, hloc, -⟩ := hReg D R A P states hAR hTF hchk hLT K q v G H g κ F Pg ht ζ η
  have hK : IsCellBox (D.mesh.box K) := hchk.mesh_valid.box_valid K
  have hS : MeasurableSet (D.mesh.box K).rect := measurableSet_Icc.prod measurableSet_Icc
  have h0 : ∀ p ∈ (D.mesh.box K).rect, 0 ≤ p.1 := fun p hp => hK.r_order.1.trans hp.1.1
  obtain ⟨hεS, hεG⟩ := hchk.eps_nonneg K
  obtain ⟨hlS, hlG, hlB⟩ := hchk.long_pos K
  have hℓ := hchk.length_pos K
  have hℓe := hchk.eps_length_pos K
  have hk : (0 : ℝ) ≤ 3 / (2 * Real.sqrt 2) := by positivity
  unfold formAmount labelFormAmount boxPairAmount
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ι hι => ?_
  have hfac : 0 ≤ longFactor (P.potential K) ι := by
    unfold longFactor
    split_ifs
    · exact hlB.le
    · exact add_nonneg zero_le_one (one_div_pos.2 hlB).le
  obtain ⟨e1, e2, e3⟩ := hchk.eps_box K ι hι
  set X := otherProfiles D R K (P.potential K) (cellState D.mesh K (R.layouts K) v G H Pg κ ζ η) v G with hX
  have hr : ∀ p, restrictTo (D.mesh.resolved K : Set (ℤ × ℤ)) X ι p = X ι p := fun p => by
    simp [restrictTo, hι]
  simp only [hr]
  refine setIntegral_add_le_of_nonneg hS (fun p hp => ?_) (fun p hp => ?_) (fun p hp => ?_) (hloc ι hι).2.1
  · refine mul_nonneg (h0 p hp) ?_
    unfold epsPartnerCharge
    exact splitCharge_nonneg_aux _ _ _ hεS (mul_nonneg (mul_nonneg hk hεG) hℓe.le)
      (div_nonneg (mul_nonneg hk hεG) hℓ.le) (X ι p)
  · refine mul_nonneg (h0 p hp) ?_
    unfold longPartnerCharge
    exact mul_nonneg hfac (splitCharge_nonneg_aux _ _ _ hlS (mul_nonneg (mul_nonneg hk hlG) hℓe.le)
      (div_nonneg (mul_nonneg hk hlG) hℓ.le) (X ι p))
  · have hpt := mul_le_mul_of_nonneg_left (splitCharge_le_boxPair (R.leaves K) ι _ _ _ e1 e2 e3 (X ι p)) (h0 p hp)
    refine le_trans (le_of_eq ?_) hpt
    unfold epsPartnerCharge longPartnerCharge splitCharge
    ring

end Assembly

end CertCell

end Breakdown
