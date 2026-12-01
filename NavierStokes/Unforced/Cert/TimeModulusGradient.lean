/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.FreePerturbation
public import NavierStokes.Unforced.Cert.HalfOrderGraphMem
public import NavierStokes.Unforced.Cert.TimeModulusSliceBound
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.ENNReal.Basic
public import PDE.Analysis.Lp.Functions
public import PDE.Analysis.MeasureTheory.Lintegral

/-!
# From a time shift of the velocity to a time shift of the gradient

A bound for the time shift of the velocity of a reading on a ball gives one for its gradient on a
smaller ball. The main result is `Breakdown.Cert.Internal.TimeModulus.gradient_shift_bound`: if
`∫ |v(σ + δ) - v(σ)|² ≤ X²` over a period and `B_{R+1}`, then for each column of `G` the same
integral over `B_R` is at most `C (X ‖secondCLM u‖ + X²)`. Here `C` depends only on `R > 0`, for
every reading `(v, G, H)` of `u`. `Breakdown.Cert.timeModulusHolds_of` uses it.

## Motivation

The transport identity controls how the velocity of a perturbation changes under a shift of
the time. The compactness argument needs the same for the gradient. This module derives the
bound for the gradient from the bound for the velocity and the norm of the second
derivative. It is a part of the time modulus, which feeds the local compactness in the
fixed point of a certificate (question `unforced`), in the chains certificate and cell.

## The idea

For one slice `(x, k)` an interpolation inequality holds on balls:
`∫_{B_R} |∂ⱼv|² ≤ M ((∫_{B_{R+1}} |v|²)^(1/2) ‖k‖ + ∫_{B_{R+1}} |v|²)`. Apply it to the
difference of the slices at the times `σ + δ` and `σ`, which is again an element of `XBar`.
The second part of this difference has `L²` norm over the period at most `2 ‖secondCLM u‖`.
Integrate over the period and use the inequality of Cauchy and Schwarz in the time.

## Main results

* **all** `Breakdown.Cert.Internal.TimeModulus.gradient_shift_bound`: for `R > 0` there is
  `C ≥ 0` such that, for every reading `(v, G, H)` of `u` in `XX`, every `δ`, every `X ≥ 0`
  and every `j`: if the integral of `|v(σ + δ) - v(σ)|²` over a period and the ball of radius
  `R + 1` is at most `X²`, then the integral of the squared difference of the column `j` of
  `G` over a period and the ball of radius `R` is at most `C (X ‖secondCLM u‖ + X²)`.
* **definition** `Breakdown.Cert.Internal.TimeModulus.GradientShift.shiftDiff`,
  `Breakdown.Cert.Internal.TimeModulus.GradientShift.shiftBallEnergy`,
  `Breakdown.Cert.Internal.TimeModulus.GradientShift.shiftSecondNorm`: the difference of the
  slices of `u` at `σ + δ` and `σ`; the integral of `|v(σ + δ) - v(σ)|²` over a ball; the
  norm of the second part of the difference.
* **all** `Breakdown.Cert.Internal.TimeModulus.GradientShift.pointwise_shift_bound`: the
  inequality at almost every time, for a reading and a constant `M` of the slice inequality.
* **all** `Breakdown.Cert.Internal.TimeModulus.GradientShift.second_shift_lintegral`: the
  integral over a period of `shiftSecondNorm²` is at most `(2 ‖secondCLM u‖)²`.
* **all** `Breakdown.Cert.Internal.TimeModulus.GradientShift.slice_diff_velocity`,
  `Breakdown.Cert.Internal.TimeModulus.GradientShift.slice_diff_column`: at almost every time
  the differences of the velocity and of a gradient column of a reading are the velocity and
  the partial derivative of `shiftDiff`.

Thirteen further lemmas are steps of these proofs.

## Relations

The slice inequality, for all `x`, `k` in `X` with `IsHalfSspOf x k`, is
`Breakdown.Cert.Internal.TimeModulus.SliceBound.slice_local_bound_holds` of
`NavierStokes.Unforced.Cert.TimeModulusSliceBound`; the module also uses
`Breakdown.Cert.halfSsp_of_xbar`. The result is used by `Breakdown.Cert.timeModulusHolds_of`
in `NavierStokes.Unforced.Cert.TimeModulus`, the only importer.

The module uses the shared lemmas `PDE.Analysis.lintegral_le_of_le_rpow_mul_add` of
`PDE.Analysis.MeasureTheory.Lintegral`.

## What stays open

Nothing: the bound is proved for every reading. The bound `X²` of the shift of the velocity
is a hypothesis of the statement; `NavierStokes.Unforced.Cert.TimeModulusTransport` supplies
it.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal Topology
open MeasureTheory Filter

noncomputable section

namespace Breakdown.Cert

open Freq

namespace Internal.TimeModulus

namespace GradientShift

theorem ae_shift_circle {p : UnitAddCircle → Prop} (h : ∀ᵐ t : UnitAddCircle, p t) (a : UnitAddCircle) :
    ∀ᵐ t : UnitAddCircle, p (t + a) :=
  (measurePreserving_add_right volume a).quasiMeasurePreserving.ae h

def shiftDiff (u : XX) (δ σ : ℝ) : XBar :=
  (u : UnitAddCircle → XBar) ((σ + δ : ℝ) : UnitAddCircle) - (u : UnitAddCircle → XBar) (σ : UnitAddCircle)

def shiftBallEnergy (v : VelField) (δ r σ : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in Metric.closedBall (0 : Space) r, ENNReal.ofReal (‖v (σ + δ) y - v σ y‖ ^ 2)

def shiftSecondNorm (u : XX) (δ σ : ℝ) : ℝ≥0∞ := ‖secondPart (shiftDiff u δ σ)‖ₑ

theorem velocity_shiftDiff_ae (u : XX) (δ σ : ℝ) :
    (velocity (gradPart (shiftDiff u δ σ)) : Space → Space) =ᵐ[volume]
      fun y => (velocity (gradPart ((u : UnitAddCircle → XBar) ((σ + δ : ℝ) : UnitAddCircle))) : Space → Space) y -
        (velocity (gradPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))) : Space → Space) y := by
  have e : velocity (gradPart (shiftDiff u δ σ)) =
      velocity (gradPart ((u : UnitAddCircle → XBar) ((σ + δ : ℝ) : UnitAddCircle))) -
        velocity (gradPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))) :=
    (congrArg velocity (gradPart.map_sub _ _)).trans (velocity.map_sub _ _)
  exact Filter.EventuallyEq.trans (Filter.Eventually.of_forall fun y =>
    congrFun (congrArg (fun w : L6R => (w : Space → Space)) e) y) (Lp.coeFn_sub _ _)

theorem partialX_shiftDiff_ae (j : Fin 3) (u : XX) (δ σ : ℝ) :
    (partialX j (gradPart (shiftDiff u δ σ)) : Space → Space) =ᵐ[volume]
      fun y => (partialX j (gradPart ((u : UnitAddCircle → XBar) ((σ + δ : ℝ) : UnitAddCircle))) : Space → Space) y -
        (partialX j (gradPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))) : Space → Space) y := by
  have e : partialX j (gradPart (shiftDiff u δ σ)) =
      partialX j (gradPart ((u : UnitAddCircle → XBar) ((σ + δ : ℝ) : UnitAddCircle))) -
        partialX j (gradPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))) :=
    (congrArg (partialX j) (gradPart.map_sub _ _)).trans ((partialX j).map_sub _ _)
  exact Filter.EventuallyEq.trans (Filter.Eventually.of_forall fun y =>
    congrFun (congrArg (fun w : L2R => (w : Space → Space)) e) y) (Lp.coeFn_sub _ _)

theorem slice_diff_velocity {u : XX} {v : VelField}
    (hv : ∀ᵐ σ : ℝ, v σ =ᵐ[volume] (velocity (gradPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))) : Space → Space))
    (δ : ℝ) :
    ∀ᵐ σ : ℝ, (fun y => v (σ + δ) y - v σ y) =ᵐ[volume]
        (velocity (gradPart (shiftDiff u δ σ)) : Space → Space) := by
  filter_upwards [hv, (MeasureTheory.eventually_add_right_iff MeasureTheory.volume δ).mpr hv] with σ a1 a2
  filter_upwards [a1, a2, velocity_shiftDiff_ae u δ σ] with y e1 e2 e3
  exact (congrArg₂ (fun a b : Space => a - b) e2 e1).trans e3.symm

theorem slice_diff_column {u : XX} {v : VelField} {G : GradField}
    (hv : ∀ᵐ σ : ℝ, v σ =ᵐ[volume] (velocity (gradPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))) : Space → Space))
    (hw : ∀ᵐ σ : ℝ, IsWeakGradient (v σ) (G σ)) (δ : ℝ) (j : Fin 3) :
    ∀ᵐ σ : ℝ, (fun y => gradColumn G j (σ + δ) y - gradColumn G j σ y) =ᵐ[volume]
        (partialX j (gradPart (shiftDiff u δ σ)) : Space → Space) := by
  filter_upwards [hv, (MeasureTheory.eventually_add_right_iff MeasureTheory.volume δ).mpr hv, hw, (MeasureTheory.eventually_add_right_iff MeasureTheory.volume δ).mpr hw] with σ a1 a2 b1 b2
  filter_upwards [Internal.FreePerturbation.column_ae_eq_partialX _ b1 a1 j,
    Internal.FreePerturbation.column_ae_eq_partialX _ b2 a2 j,
    partialX_shiftDiff_ae j u δ σ] with y e1 e2 e3
  exact (congrArg₂ (fun a b : Space => a - b) e2 e1).trans e3.symm

theorem shift_sub_norm_le (δ : ℝ) (s : HH) : ‖shiftLp δ s - s‖ ≤ 2 * ‖s‖ := by
  calc ‖shiftLp δ s - s‖ ≤ ‖shiftLp δ s‖ + ‖s‖ := norm_sub_le _ _
    _ = 2 * ‖s‖ := by rw [Breakdown.Cert.GradInv.Internal.norm_shiftLp]; ring

theorem shift_sub_ae (u : XX) (δ : ℝ) :
    ∀ᵐ σ : ℝ, ((shiftLp δ (secondCLM u) - secondCLM u : HH) : UnitAddCircle → HBar) (σ : UnitAddCircle) =
      secondPart (shiftDiff u δ σ) := by
  have hsa : ∀ᵐ t : UnitAddCircle, (secondCLM u : UnitAddCircle → HBar) t = secondPart ((u : UnitAddCircle → XBar) t) :=
    ContinuousLinearMap.coeFn_compLpL _ u
  have hsh : (shiftLp δ (secondCLM u) : UnitAddCircle → HBar) =ᵐ[volume]
      fun t => (secondCLM u : UnitAddCircle → HBar) (t + (δ : UnitAddCircle)) :=
    Lp.coeFn_compMeasurePreserving (secondCLM u) (measurePreserving_add_right volume (δ : UnitAddCircle))
  have hpt : ∀ᵐ t : UnitAddCircle, ((shiftLp δ (secondCLM u) - secondCLM u : HH) : UnitAddCircle → HBar) t =
      secondPart ((u : UnitAddCircle → XBar) (t + (δ : UnitAddCircle))) - secondPart ((u : UnitAddCircle → XBar) t) := by
    filter_upwards [Lp.coeFn_sub (shiftLp δ (secondCLM u)) (secondCLM u), hsh, hsa,
      ae_shift_circle hsa (δ : UnitAddCircle)] with t e1 e2 e3 e4
    exact e1.trans (congrArg₂ (fun a b : HBar => a - b) (e2.trans e4) e3)
  filter_upwards [(ae_coe_iff _).1 hpt] with σ hσ
  have e : ((σ + δ : ℝ) : UnitAddCircle) = (σ : UnitAddCircle) + (δ : UnitAddCircle) := rfl
  exact hσ.trans ((congrArg (fun t => secondPart ((u : UnitAddCircle → XBar) t) -
    secondPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))) e.symm).trans (secondPart.map_sub _ _).symm)

/-- For `u` in `XX` and every `δ`, the integral over a period of `shiftSecondNorm u δ σ ^ 2` in `σ`
is at most `(2 ‖secondCLM u‖)²`. Here `shiftSecondNorm u δ σ` is the norm of the second part of the
difference of the slices of `u` at `σ + δ` and `σ`. -/
theorem second_shift_lintegral (u : XX) (δ : ℝ) :
    ∫⁻ σ in Set.Icc (0 : ℝ) 1, shiftSecondNorm u δ σ ^ (2 : ℝ) ≤
      ENNReal.ofReal ((2 * ‖secondCLM u‖) ^ 2) := by
  have hm : AEMeasurable (fun t : UnitAddCircle =>
      ‖((shiftLp δ (secondCLM u) - secondCLM u : HH) : UnitAddCircle → HBar) t‖ₑ ^ 2) volume :=
    (Lp.aestronglyMeasurable _).eNorm.pow_const 2
  calc ∫⁻ σ in Set.Icc (0 : ℝ) 1, shiftSecondNorm u δ σ ^ (2 : ℝ)
      = ∫⁻ σ in Set.Icc (0 : ℝ) 1,
          ‖((shiftLp δ (secondCLM u) - secondCLM u : HH) : UnitAddCircle → HBar) (σ : UnitAddCircle)‖ₑ ^ 2 := by
        refine lintegral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [shift_sub_ae u δ] with σ hσ
        rw [hσ, shiftSecondNorm, ENNReal.rpow_two]
    _ = ∫⁻ t, ‖((shiftLp δ (secondCLM u) - secondCLM u : HH) : UnitAddCircle → HBar) t‖ₑ ^ 2 :=
        lintegral_Icc_coe_addCircle
          (fun t => ‖((shiftLp δ (secondCLM u) - secondCLM u : HH) : UnitAddCircle → HBar) t‖ₑ ^ 2)
    _ = ‖(shiftLp δ (secondCLM u) - secondCLM u : HH)‖ₑ ^ 2 :=
        lintegral_enorm_sq_Lp _
    _ ≤ _ := enorm_sq_le_of_norm_le (shift_sub_norm_le δ _)

theorem second_shift_aemeasurable (u : XX) (δ : ℝ) :
    AEMeasurable (shiftSecondNorm u δ) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have g : AEMeasurable (fun t : UnitAddCircle =>
      ‖((shiftLp δ (secondCLM u) - secondCLM u : HH) : UnitAddCircle → HBar) t‖ₑ) volume :=
    (Lp.aestronglyMeasurable _).eNorm
  have hmeas : Measurable fun σ : ℝ => g.mk _ (σ : UnitAddCircle) :=
    g.measurable_mk.comp (AddCircle.continuous_mk' (1 : ℝ)).measurable
  refine ⟨fun σ : ℝ => g.mk _ (σ : UnitAddCircle), hmeas, ae_restrict_of_ae ?_⟩
  filter_upwards [shift_sub_ae u δ, (ae_coe_iff _).1 g.ae_eq_mk] with σ h1 h2
  exact (congrArg (fun z : HBar => ‖z‖ₑ) h1.symm).trans h2

theorem velocity_diff_aemeasurable {u : XX} {v : VelField} {G : GradField} {H : SecondField}
    (hr : IsReadingOf u v G H) (δ r : ℝ) :
    AEMeasurable (shiftBallEnergy v δ r) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  have hmp : MeasurePreserving (fun z : ℝ × Space => (z.1 + δ, z.2)) volume volume :=
    (measurePreserving_add_right volume δ).prod (MeasurePreserving.id volume)
  have h1 : AEStronglyMeasurable (fun z : ℝ × Space => v (z.1 + δ) z.2) volume :=
    hr.measurable_velocity.comp_measurePreserving hmp
  have hF : AEStronglyMeasurable (fun z : ℝ × Space => v (z.1 + δ) z.2 - v z.1 z.2) volume :=
    h1.sub hr.measurable_velocity
  have e : (volume : Measure ℝ).prod ((volume : Measure Space).restrict (Metric.closedBall (0 : Space) r)) =
      ((volume : Measure ℝ).prod volume).restrict (Set.univ ×ˢ Metric.closedBall (0 : Space) r) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hf : AEMeasurable (fun z : ℝ × Space => ENNReal.ofReal (‖v (z.1 + δ) z.2 - v z.1 z.2‖ ^ 2))
      ((volume : Measure ℝ).prod ((volume : Measure Space).restrict (Metric.closedBall (0 : Space) r))) := by
    rw [e]
    exact (hF.restrict.norm.aemeasurable.pow_const 2).ennreal_ofReal
  exact hf.lintegral_prod_right'.restrict

/-- For a reading `(v, G, H)` of `u` and almost every `σ`, the integral over `B_R` of
`|G_j(σ + δ) - G_j(σ)|²` is at most `M (√E * shiftSecondNorm u δ σ + E)`. Here `G_j` is the column
`j` of `G`, `E` is `shiftBallEnergy v δ (R + 1) σ`, and `M` is a constant of the slice inequality.
That is, `∫_{B_R} |partialX j x|² ≤ M ((∫_{B_{R+1}} |velocity x|²)^(1/2) ‖k‖ + ∫_{B_{R+1}} |velocity
x|²)` whenever `IsHalfSspOf x k`. -/
theorem pointwise_shift_bound {u : XX} {v : VelField} {G : GradField} {H : SecondField}
    (hr : IsReadingOf u v G H) {R M : ℝ} (δ : ℝ) (j : Fin 3)
    (hMb : ∀ x k : Freq.X, IsHalfSspOf x k → ∀ j : Fin 3,
      ∫⁻ y in Metric.closedBall (0 : Space) R, ‖(partialX j x : Space → Space) y‖ₑ ^ 2 ≤
        ENNReal.ofReal M * ((∫⁻ y in Metric.closedBall (0 : Space) (R + 1),
          ‖(velocity x : Space → Space) y‖ₑ ^ 2) ^ (1 / 2 : ℝ) * ‖k‖ₑ +
          ∫⁻ y in Metric.closedBall (0 : Space) (R + 1), ‖(velocity x : Space → Space) y‖ₑ ^ 2)) :
    ∀ᵐ σ : ℝ, ∫⁻ y in Metric.closedBall (0 : Space) R,
      ENNReal.ofReal (‖gradColumn G j (σ + δ) y - gradColumn G j σ y‖ ^ 2) ≤
        ENNReal.ofReal M * (shiftBallEnergy v δ (R + 1) σ ^ (1 / 2 : ℝ) * shiftSecondNorm u δ σ +
          shiftBallEnergy v δ (R + 1) σ) := by
  filter_upwards [slice_diff_velocity hr.velocity_eq δ,
    slice_diff_column hr.velocity_eq hr.weak_gradient δ j] with σ h1 h2
  have eY : shiftBallEnergy v δ (R + 1) σ = ∫⁻ y in Metric.closedBall (0 : Space) (R + 1),
      ‖(velocity (gradPart (shiftDiff u δ σ)) : Space → Space) y‖ₑ ^ 2 := by
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [h1] with y hy
    exact (congrArg (fun w : Space => ENNReal.ofReal (‖w‖ ^ 2)) hy).trans (ofReal_norm_sq_eq_eNorm_sq _)
  have eA : ∫⁻ y in Metric.closedBall (0 : Space) R,
      ENNReal.ofReal (‖gradColumn G j (σ + δ) y - gradColumn G j σ y‖ ^ 2) =
      ∫⁻ y in Metric.closedBall (0 : Space) R,
        ‖(partialX j (gradPart (shiftDiff u δ σ)) : Space → Space) y‖ₑ ^ 2 := by
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [h2] with y hy
    exact (congrArg (fun w : Space => ENNReal.ofReal (‖w‖ ^ 2)) hy).trans (ofReal_norm_sq_eq_eNorm_sq _)
  refine eA.trans_le ((hMb _ _ (halfSsp_of_xbar (shiftDiff u δ σ)) j).trans_eq ?_)
  exact congrArg (fun Z => ENNReal.ofReal M * (Z ^ (1 / 2 : ℝ) * ‖secondPart (shiftDiff u δ σ)‖ₑ + Z)) eY.symm

end GradientShift

open GradientShift in
/-- A time shift bound for the velocity on `B_{R+1}` gives one for each gradient column on `B_R`.
For `R > 0` there is `C ≥ 0` such that, for every reading `(v, G, H)` of `u`, all `δ`, `j` and
`X ≥ 0`: if `∫ |v(σ + δ) - v(σ)|² ≤ X²` over a period and `B_{R+1}`, then the same integral for the
column `j` of `G` over `B_R` is at most `C (X ‖secondCLM u‖ + X²)`. The proof takes `C = 2M` with
`M` from `slice_local_bound_holds`, applies that inequality to the difference of the slices
(`pointwise_shift_bound`), and integrates over the period. -/
theorem gradient_shift_bound (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : XX) (v : VelField) (G : GradField) (H : SecondField),
      IsReadingOf u v G H → ∀ (δ X : ℝ) (j : Fin 3), 0 ≤ X →
        periodBallLIntegral (R + 1) (fun σ y => ‖v (σ + δ) y - v σ y‖ ^ 2) ≤ ENNReal.ofReal (X ^ 2) →
        periodBallLIntegral R (fun σ y => ‖gradColumn G j (σ + δ) y - gradColumn G j σ y‖ ^ 2) ≤
          ENNReal.ofReal (C * (X * ‖secondCLM u‖ + X ^ 2)) := by
  choose M hM hMb using Breakdown.Cert.Internal.TimeModulus.SliceBound.slice_local_bound_holds R hR
  refine ⟨2 * M, by positivity, fun u v G H hr δ X j hX hY => ?_⟩
  exact lintegral_le_of_le_rpow_mul_add hM hX (norm_nonneg _) (velocity_diff_aemeasurable hr δ (R + 1))
    (second_shift_aemeasurable u δ) (pointwise_shift_bound hr δ j hMb) hY (second_shift_lintegral u δ)

end Internal.TimeModulus

end Breakdown.Cert
