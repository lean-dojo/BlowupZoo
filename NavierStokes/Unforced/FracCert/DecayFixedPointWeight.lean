/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.WeakRegular
public import NavierStokes.Unforced.FracCert.WeakSymbolL1
public import NavierStokes.Unforced.FracCert.InverseSquare
public import NavierStokes.Unforced.Weak.VelocityWeakGradient
public import PDE.Analysis.Complex.Definitions

/-!
# The velocity of an element with all moments is square integrable with the weight (1+|y|)⁻²

## Motivation

The fixed point identity `V = T(V ⊗ V)` is proved by showing that the difference of the two
sides, divided by `1+|y|`, is square integrable and orthogonal to enough test fields. This
module gives the weighted bound for `V`, the proposition `VelocityInverseWeightStatement`.
It serves the analogue with fractional dissipation of the step "a weak profile is a profile"
(question `unforced`).

## The idea

The velocity of an element `U` of `Freq.X` is in `L⁶`, and the fields `partialX j U` are
the columns of a weak gradient that is square integrable. Hardy's inequality
`∫ |v|²/|y|² ≤ 4 ∫ |∇v|²` applies. The field `physField (symbolX U)` is continuous and
equals the velocity almost everywhere, and `(1+|y|)⁻² ≤ |y|⁻²`.

## Main results

* **all** `Breakdown.FracCert.profileInverseWeight`: the proposition
  `VelocityInverseWeightStatement`: for every `U` with all moments,
  `(1+|y|)⁻¹ physField (symbolX U)` is square integrable. No hypothesis.
* **definition** `Breakdown.FracCert.DecayWeightInternal.gradOf`: the field of linear maps
  whose value on the unit vector `eⱼ` is `partialX j U`
  (`Breakdown.FracCert.DecayWeightInternal.gradOf_apply`).
* **all** `Breakdown.FracCert.DecayWeightInternal.gradOf_weak`,
  `Breakdown.FracCert.DecayWeightInternal.gradOf_entrySq`: `gradOf U` is the weak gradient
  of the velocity of `U`, and the sum of the squares of its entries is integrable.

## Relations

`Breakdown.FracCert.VelocityInverseWeightStatement` is defined in
`NavierStokes.Unforced.FracCert.WeakRegularParts`. The proof uses Hardy's inequality
`Breakdown.SteadyCert.inverseSquareBound`, `Breakdown.FracCert.symbolL1OfMoments` and
`Breakdown.WeakProfile.velocityWeakGradient_holds`. `NavierStokes.Unforced.FracCert.Main`
passes the result to `Breakdown.FracCert.fixedPointAnnulus_of` and
`Breakdown.FracCert.profileFixedPoint_of_annulus`.

## What stays open

Nothing: the statement is proved without hypotheses.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.FracCert

open Breakdown.Freq Breakdown.SmoothFlow Breakdown.SteadyCert

namespace DecayWeightInternal

def gradOf (U : X) (y : Space) : Space →L[ℝ] Space :=
  ∑ j : Fin 3, ContinuousLinearMap.smulRightL ℝ ℝ ℝ Space Space (EuclideanSpace.proj (𝕜 := ℝ) j)
    ((partialX j U : Space → Space) y)

theorem gradOf_apply (U : X) (y : Space) (j : Fin 3) :
    gradOf U y (unitVector j) = (partialX j U : Space → Space) y := by
  simp [gradOf, unitVector, PiLp.single_apply]

theorem gradOf_entrySq (U : X) : Integrable (fun y => entrySq (gradOf U y)) := by
  have t : ∀ i : Fin 3, Integrable (fun y => ‖(partialX i U : Space → Space) y‖ ^ 2) := fun i =>
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).1 (Lp.memLp _)
  have e : (fun y => entrySq (gradOf U y)) = fun y => ∑ i : Fin 3, ‖(partialX i U : Space → Space) y‖ ^ 2 := by
    funext y
    simp only [entrySq, gradOf_apply]
  rw [e]
  exact integrable_finsetSum _ fun i _ => t i

theorem gradOf_weak (U : X) : IsWeakGradientOf (velocity U : Space → Space) (gradOf U) := by
  intro φ hφ j
  have h := WeakProfile.velocityWeakGradient_holds U φ hφ j
  simp_rw [gradOf_apply]
  rw [h, neg_neg]

end DecayWeightInternal

open DecayWeightInternal in
theorem profileInverseWeight : VelocityInverseWeightStatement := by
  intro U hM
  have hv6 : MemLp (velocity U : Space → Space) 6 volume := Lp.memLp _
  obtain ⟨hI, -⟩ := inverseSquareBound _ (gradOf U) (Lp.aestronglyMeasurable _) hv6 (gradOf_entrySq U)
    (gradOf_weak U)
  have hae : physField (symbolX U) =ᵐ[volume] (velocity U : Space → Space) := ((symbolL1OfMoments U hM).2).symm
  have hc : Continuous (physField (symbolX U)) := by
    have h0 := (symbolL1OfMoments U hM).1 0
    simp only [pow_zero, one_mul] at h0
    exact WeakRegularInternal.continuous_physField_of
      ((integrable_norm_iff (aesm_symbolX U)).1 h0)
  have hcs : Continuous (fun y : Space => (1 + ‖y‖)⁻¹ • physField (symbolX U) y) :=
    ((continuous_const.add continuous_norm : Continuous fun y : Space => (1 : ℝ) + ‖y‖).inv₀
      (fun y => (add_pos_of_pos_of_nonneg one_pos (norm_nonneg y)).ne')).smul hc
  rw [memLp_two_iff_integrable_sq_norm hcs.aestronglyMeasurable]
  have h0 : ∀ᵐ y ∂(volume : Measure Space), y ≠ 0 := by
    rw [ae_iff]
    simp
  refine hI.mono' (hcs.norm.pow 2).aestronglyMeasurable ?_
  filter_upwards [hae, h0] with y hy hy0
  have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy0
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_smul, norm_inv,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + ‖y‖), hy, mul_pow, inv_pow, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (pow_le_pow_left₀ hy'.le (by linarith) 2)

end Breakdown.FracCert
