/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.FreePerturbation
public import NavierStokes.Unforced.Cert.TimeModulusGradient
public import NavierStokes.Unforced.Cert.TimeModulusTransport
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.ENNReal.Basic
public import PDE.Analysis.Lp.Functions
public import PDE.Analysis.MeasureTheory.Lintegral
public import PDE.Analysis.Scalar.Inequalities
public import PDE.Analysis.Scalar.Powers
public import PDE.Analysis.Topology.Limits

/-!
# A modulus of continuity in time for the solutions of the free problem

A time shift by `δ` changes the velocity and the gradient of `freeInv P f` little in `L²` on balls.
`Breakdown.Cert.timeModulusHolds_of` derives from six node propositions a bound `rate(δ) ‖f‖` for
this change, with `rate(δ) → 0` as `δ → 0⁺`, uniform in `f` and in the period `P ∈ [a, b]`, `a > 0`.
The change is measured for `δ ∈ (0, 1]` by `periodBallNorm R`, on the velocity and gradient columns
of `readingOf (freeInv P f)`. `Breakdown.certificate_orbit_proved` passes it to the assembly, as a
hypothesis of `LocalCompactnessHolds`.

## Motivation

The compactness criterion by translations needs that a shift of the time by `δ` changes a
field little in `L²` of a period times a ball, uniformly for bounded right sides and for
periods in a compact interval. This module proves it for the velocity and the gradient of
`freeInv P f`. It feeds the local compactness of the step "the linear problem is
invertible" of the fixed point of a certificate (question `unforced`), in the chains
certificate and cell.

## The idea

A solution of the free problem is a perturbation with a transport term `g`, `‖g‖ ≤ 2‖f‖`:
weakly, `(1/P) ∂_σ v = g - ½ v - ½ (y·∇)v`. On a ball the right side is square integrable, so
`‖v(· + δ) - v‖² ≤ C δ M²` on a period times the ball, where `M` bounds `g`, `∇v` and `v` on
the ball. All three are at most a multiple of `‖f‖`; for `v` this uses the `L⁶` bound and
the inequality of Hölder on the ball. So the velocity has the rate `√(Cδ)` times a constant.
For the gradient, an interpolation inequality on balls bounds the shift of `∇v` on the ball
of radius `R` by `C (X ‖Δv‖ + X²)`, with `X²` a bound of the shift of `v` on the ball of
radius `R + 1`. This gives the rate `√(C (s + s²))` for the gradient, `s` being the rate of
the velocity.

## Main results

* **all** `Breakdown.Cert.timeModulusHolds_of`: from `FreeInvHolds`, `ReadingExistsHolds`,
  `ProjectionHolds`, `PropagatorBoundHolds`, `GradInvHolds` and `GraphClosedHolds`, the
  proposition `TimeModulusHolds`. For `a > 0`, `b` and `R > 0` there is a function `rate`
  with `rate(δ) → 0` as `δ → 0⁺` such that, for all `P ∈ [a, b]`, `f` in `HH` and
  `δ ∈ (0, 1]`, with `(v, G, H) = readingOf (freeInv P f)`: the norms over a period and the
  ball of radius `R` of `v(σ + δ) - v(σ)` and of the same difference for each column of `G`
  are at most `rate(δ) ‖f‖`.
* **all** `Breakdown.Cert.Internal.TimeModulus.velocity_shift_bound`: the part for the
  velocity, with the rate `√(Cδ) (2 + 2c)`.
* **all** `Breakdown.Cert.Internal.TimeModulus.perturbation_bound`: a reading `(v, G, H)` of
  `freeInv P f` has a field `g` with `IsPerturbation ∅ P v G H g` and `∫₀¹∫ |g|² ≤ (2‖f‖)²`.
* **all** `Breakdown.Cert.Internal.TimeModulus.local_velocity_le`,
  `Breakdown.Cert.Internal.TimeModulus.local_velocity_bound`: for a reading of `u`, the
  integral of `|v|²` over a period and the ball of radius `R` is at most
  `(‖velocity‖ · ballFactor R · ‖gradCLM u‖)²`.
* **all** `Breakdown.Cert.Internal.TimeModulus.gradient_energy_bound`: for a reading of `u`,
  `∫₀¹∫ matSq G ≤ ‖gradCLM u‖²`.
* **all** `Breakdown.Cert.grad_le_of_freeInv` (in `NavierStokes.Unforced.Cert.Nodes`),
  `Breakdown.Cert.Internal.TimeModulus.second_le_of_freeInv`: from `FreeInvHolds`, `‖gradCLM
  (freeInv P f)‖ ≤ 2‖f‖` and `‖secondCLM (freeInv P f)‖ ≤ ‖f‖`.
* **definition** `Breakdown.Cert.Internal.TimeModulus.ballFactor`: the volume of the ball of
  radius `R` to the power `1/2 - 1/6`.

The other 26 public declarations are steps of these proofs.

## Relations

The module joins `Breakdown.Cert.Internal.TimeModulus.transport_shift_bound` of
`NavierStokes.Unforced.Cert.TimeModulusTransport` and
`Breakdown.Cert.Internal.TimeModulus.gradient_shift_bound` of
`NavierStokes.Unforced.Cert.TimeModulusGradient`. The transport term of a free solution comes
from `NavierStokes.Unforced.Cert.FreePerturbation`. `NavierStokes.Unforced.Cert.Main` and
`NavierStokes.Unforced.Cert.ExtendedMain` pass the result to
`Breakdown.Cert.localCompactnessHolds_of`.

## What stays open

The six propositions are hypotheses here; other modules prove them. The rate depends on `a`,
`b` and `R` only, not on `P` or `f`.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal Topology
open MeasureTheory Filter

noncomputable section

namespace Breakdown.Cert

open Freq

namespace Internal.TimeModulus

theorem periodBallNorm_le_of_lintegral_le {R c : ℝ} {F : ℝ → Space → Space}
    (h : periodBallLIntegral R (fun σ y => ‖F σ y‖ ^ 2) ≤ ENNReal.ofReal (c ^ 2)) (hc : 0 ≤ c) :
    periodBallNorm R F ≤ c := by
  unfold periodBallNorm
  have h' : (periodBallLIntegral R (fun σ y => ‖F σ y‖ ^ 2)).toReal ≤ c ^ 2 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rwa [ENNReal.toReal_ofReal (sq_nonneg c)] at this
  calc Real.sqrt _ ≤ Real.sqrt (c ^ 2) := Real.sqrt_le_sqrt h'
    _ = c := Real.sqrt_sq hc

theorem second_le_of_freeInv (h1 : FreeInvHolds) {P : ℝ} (hP : 0 < P) (f : HH) :
    ‖secondCLM (freeInv P f)‖ ≤ ‖f‖ :=
  le_of_sq_add_le (norm_nonneg _) ((h1 P hP).2 f)

theorem toPhysH_opNorm_le : ‖toPhysH‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by rw [norm_toPhysH, one_mul]

theorem transportCurve_norm_le (f : HH) (u : XX) :
    ‖Internal.FreePerturbation.transportCurve f u‖ ≤ ‖f‖ + ‖secondCLM u‖ := by
  unfold Internal.FreePerturbation.transportCurve
  refine (norm_sub_le _ _).trans (add_le_add ?_ (le_of_eq ?_))
  · calc _ ≤ ‖ContinuousLinearMap.compLpL 2 (volume : Measure UnitAddCircle) toPhysH‖ * ‖f‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right
          ((ContinuousLinearMap.norm_compLpL_le _).trans toPhysH_opNorm_le) (norm_nonneg _)
      _ = ‖f‖ := one_mul _
  · have h2 : ∀ᵐ t, (secondCLM u : UnitAddCircle → HBar) t = secondPart ((u : UnitAddCircle → XBar) t) :=
      ContinuousLinearMap.coeFn_compLpL _ u
    refine norm_Lp_eq_of_ae_norm_eq _ _ ?_
    filter_upwards [ContinuousLinearMap.coeFn_compLpL (toPhysH.comp secondPart) u, h2] with t h1 h2
    exact (congrArg norm h1).trans ((norm_toPhysH _).trans (congrArg norm h2).symm)

theorem periodLIntegral_eq_of_slices {ι : Type*} [Fintype ι] {F : Type*} [NormedAddCommGroup F]
    (c : ι → Lp (α := UnitAddCircle) (Lp (α := Space) F 2) 2) (q : ℝ → Space → ℝ)
    (h : ∀ᵐ σ : ℝ, ∀ᵐ y, q σ y = ∑ i, ‖((c i (σ : UnitAddCircle) : Lp (α := Space) F 2) : Space → F) y‖ ^ 2) :
    periodLIntegral q = ∑ i, ‖c i‖ₑ ^ 2 := by
  have hin : ∀ᵐ σ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∫⁻ y, ENNReal.ofReal (q σ y) = ∑ i, ‖c i (σ : UnitAddCircle)‖ₑ ^ 2 := by
    refine ae_restrict_of_ae ?_
    filter_upwards [h] with σ hσ
    rw [← Internal.FreePerturbation.lintegral_sum_slices]
    exact lintegral_congr_ae (hσ.mono fun y hy => congrArg ENNReal.ofReal hy)
  unfold periodLIntegral
  rw [lintegral_congr_ae hin]
  have hm : ∀ i, AEMeasurable (fun t : UnitAddCircle => ‖c i t‖ₑ ^ 2) volume := fun i =>
    (Lp.aestronglyMeasurable (c i)).eNorm.pow_const 2
  have hs : AEMeasurable (fun t : UnitAddCircle => ∑ i, ‖c i t‖ₑ ^ 2) volume :=
    Finset.aemeasurable_fun_sum _ fun i _ => hm i
  refine (lintegral_Icc_coe_addCircle (fun t : UnitAddCircle => ∑ i, ‖c i t‖ₑ ^ 2)).trans ?_
  rw [lintegral_finsetSum' _ fun i _ => hm i]
  exact Finset.sum_congr rfl fun i _ => lintegral_enorm_sq_Lp (c i)

theorem transportPart_periodLIntegral {f : HH} {u : XX} {g : ℝ → Space → Space}
    (hg : Internal.FreePerturbation.IsTransportPart f u g) :
    periodLIntegral (fun σ y => ‖g σ y‖ ^ 2) = ‖Internal.FreePerturbation.transportCurve f u‖ₑ ^ 2 := by
  have h := periodLIntegral_eq_of_slices (fun _ : Unit => Internal.FreePerturbation.transportCurve f u)
    (fun σ y => ‖g σ y‖ ^ 2) (by
      filter_upwards [hg.2.2] with σ h1
      filter_upwards [h1] with y hy
      simp only [hy, Finset.univ_unique, Finset.sum_singleton])
  simpa using h

/-- If five node propositions hold, a reading `(v, G, H)` of `freeInv P f`, `P > 0`, has a field `g`
with `IsPerturbation ∅ P v G H g` and `∫₀¹∫ |g|² ≤ (2‖f‖)²`. The five are `FreeInvHolds`,
`ProjectionHolds`, `PropagatorBoundHolds`, `GradInvHolds` and `GraphClosedHolds`. -/
theorem perturbation_bound (h1 : FreeInvHolds) (h4 : ProjectionHolds) (hB : PropagatorBoundHolds)
    (hG : GradInvHolds) (hGr : GraphClosedHolds) {P : ℝ} (hP : 0 < P) (f : HH)
    (v : VelField) (G : GradField) (H : SecondField) (hr : IsReadingOf (freeInv P f) v G H) :
    ∃ g, IsPerturbation ∅ P v G H g ∧
      periodLIntegral (fun σ y => ‖g σ y‖ ^ 2) ≤ ENNReal.ofReal ((2 * ‖f‖) ^ 2) := by
  choose g hg using Internal.FreePerturbation.exists_transportPart f (freeInv P f)
  refine ⟨g, ⟨hr.measurable_velocity, hr.measurable_gradient, hr.measurable_second, hg.1,
    hr.periodic_velocity, hr.periodic_gradient, hr.periodic_second, hg.2.1, hr.weak_gradient,
    hr.weak_second, Internal.FreePerturbation.divergence_free_of_reading hr,
    Internal.FreePerturbation.sixth_power_of_reading hr,
    Internal.FreePerturbation.gradient_finite_of_reading hr,
    Internal.FreePerturbation.sumSecondPartials_finite_of_reading hr,
    Internal.FreePerturbation.derivative_finite_of_transportPart hg,
    fun φ hφ => Internal.FreePerturbation.transport_of_reading h1 h4 hB hG hGr hP f hr hg φ hφ,
    fun γ hγ => by simp at hγ⟩, ?_⟩
  rw [transportPart_periodLIntegral hg]
  refine enorm_sq_le_of_norm_le ((transportCurve_norm_le f _).trans ?_)
  have := second_le_of_freeInv h1 hP f
  linarith

/-- The volume of the ball of radius `R` to the power `1/2 - 1/6`. -/
def ballFactor (R : ℝ) : ℝ≥0∞ :=
  volume (Metric.closedBall (0 : Space) R) ^ (1 / (2 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal)

theorem ballFactor_ne_top (R : ℝ) : ballFactor R ≠ ⊤ := by
  unfold ballFactor
  refine ENNReal.rpow_ne_top_of_nonneg ?_ (measure_closedBall_lt_top).ne
  norm_num

theorem ball_lintegral_le (w : L6R) (R : ℝ) :
    ∫⁻ y in Metric.closedBall (0 : Space) R, ‖(w : Space → Space) y‖ₑ ^ 2 ≤ (‖w‖ₑ * ballFactor R) ^ 2 := by
  rw [← sq_eLpNorm_two _ _ (Lp.aestronglyMeasurable w).restrict]
  refine pow_le_pow_left₀ (by simp) ?_ 2
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 2) (q := 6) (by norm_num)
    (Lp.aestronglyMeasurable w).restrict).trans ?_
  rw [Measure.restrict_apply_univ]
  exact mul_le_mul' ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans_eq (Lp.eNorm_def w).symm) le_rfl

theorem slice_velocity_le (x : X) (R : ℝ) :
    ∫⁻ y in Metric.closedBall (0 : Space) R, ‖(velocity x : Space → Space) y‖ₑ ^ 2 ≤
      (‖velocity‖ₑ * ballFactor R) ^ 2 * ‖x‖ₑ ^ 2 := by
  refine (ball_lintegral_le _ R).trans ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by simp) ?_ 2
  rw [mul_right_comm]
  exact mul_le_mul' (ContinuousLinearMap.le_opENorm_of_le velocity le_rfl) le_rfl

theorem velocity_ball_slice {x : X} {w : Space → Space} (h : w =ᵐ[volume] (velocity x : Space → Space))
    (R : ℝ) : ∫⁻ y in Metric.closedBall (0 : Space) R, ENNReal.ofReal (‖w y‖ ^ 2) ≤
      (‖velocity‖ₑ * ballFactor R) ^ 2 * ‖x‖ₑ ^ 2 := by
  refine le_trans (le_of_eq ?_) (slice_velocity_le x R)
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [h] with y hy
  exact (congrArg (fun a : Space => ENNReal.ofReal (‖a‖ ^ 2)) hy).trans (ofReal_norm_sq_eq_eNorm_sq _)

theorem period_const_mul_le {E : Type*} [NormedAddCommGroup E] {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (q : ℝ → ℝ≥0∞) (w : Lp (α := UnitAddCircle) E 2)
    (hin : ∀ᵐ σ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), q σ ≤ A * ‖w (σ : UnitAddCircle)‖ₑ ^ 2) :
    ∫⁻ σ in Set.Icc (0 : ℝ) 1, q σ ≤ A * ‖w‖ₑ ^ 2 := by
  refine (lintegral_mono_ae hin).trans (le_of_eq ?_)
  rw [lintegral_const_mul' _ _ hA]
  have hm : AEMeasurable (fun t : UnitAddCircle => ‖w t‖ₑ ^ 2) volume :=
    (Lp.aestronglyMeasurable _).eNorm.pow_const 2
  rw [lintegral_Icc_coe_addCircle (fun t : UnitAddCircle => ‖w t‖ₑ ^ 2),
    lintegral_enorm_sq_Lp]

theorem local_velocity_le (R : ℝ) (u : XX) (v : VelField) (G : GradField) (H : SecondField)
    (hr : IsReadingOf u v G H) :
    periodBallLIntegral R (fun σ y => ‖v σ y‖ ^ 2) ≤
      ENNReal.ofReal ((‖velocity‖ * (ballFactor R).toReal * ‖gradCLM u‖) ^ 2) := by
  have hg : ∀ᵐ t : UnitAddCircle, (gradCLM u : UnitAddCircle → HBar) t = gradPart ((u : UnitAddCircle → XBar) t) :=
    ContinuousLinearMap.coeFn_compLpL _ u
  have hg' := (ae_coe_iff _).1 hg
  have hin : ∀ᵐ σ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∫⁻ y in Metric.closedBall (0 : Space) R, ENNReal.ofReal (‖v σ y‖ ^ 2) ≤
        (‖velocity‖ₑ * ballFactor R) ^ 2 * ‖(gradCLM u : UnitAddCircle → HBar) (σ : UnitAddCircle)‖ₑ ^ 2 := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hr.velocity_eq, hg'] with σ h1 h2
    exact (velocity_ball_slice h1 R).trans_eq
      (congrArg (fun z : X => (‖velocity‖ₑ * ballFactor R) ^ 2 * ‖z‖ₑ ^ 2) h2.symm)
  exact (period_const_mul_le (ENNReal.pow_ne_top (ENNReal.mul_ne_top eNorm_ne_top (ballFactor_ne_top R)))
    _ (gradCLM u) hin).trans_eq (enorm_mul_sq_mul_enorm_sq (ballFactor_ne_top R) velocity (gradCLM u))

theorem local_velocity_bound (R : ℝ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (u : XX) (v : VelField) (G : GradField) (H : SecondField),
      IsReadingOf u v G H →
        periodBallLIntegral R (fun σ y => ‖v σ y‖ ^ 2) ≤ ENNReal.ofReal ((c * ‖gradCLM u‖) ^ 2) :=
  ⟨‖velocity‖ * (ballFactor R).toReal, mul_nonneg (norm_nonneg _) ENNReal.toReal_nonneg,
    fun u v G H hr => local_velocity_le R u v G H hr⟩

theorem sum_enorm_partialX_sq (z : X) : ∑ i : Fin 3, ‖partialX i z‖ₑ ^ 2 = ‖z‖ₑ ^ 2 := by
  rw [← ofReal_sum_norm_sq (fun i => partialX i z),
    Internal.SliceFields.sum_norm_partialX_sq, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem sum_enorm_column_le (u : XX) :
    ∑ i : Fin 3, ‖ContinuousLinearMap.compLpL 2 volume ((partialX i).comp gradPart) u‖ₑ ^ 2 ≤
      ENNReal.ofReal (‖gradCLM u‖ ^ 2) := by
  have hm : ∀ i : Fin 3, AEMeasurable (fun t : UnitAddCircle =>
      ‖ContinuousLinearMap.compLpL 2 volume ((partialX i).comp gradPart) u t‖ₑ ^ 2) volume := fun i =>
    (Lp.aestronglyMeasurable _).eNorm.pow_const 2
  have hc' : ∀ i : Fin 3, ∀ᵐ t : UnitAddCircle,
      ContinuousLinearMap.compLpL 2 volume ((partialX i).comp gradPart) u t =
        partialX i (gradPart ((u : UnitAddCircle → XBar) t)) := fun i =>
    ContinuousLinearMap.coeFn_compLpL _ u
  have hg : ∀ᵐ t : UnitAddCircle, (gradCLM u : UnitAddCircle → HBar) t = gradPart ((u : UnitAddCircle → XBar) t) :=
    ContinuousLinearMap.coeFn_compLpL _ u
  calc ∑ i : Fin 3, ‖ContinuousLinearMap.compLpL 2 volume ((partialX i).comp gradPart) u‖ₑ ^ 2
      = ∑ i : Fin 3, ∫⁻ t, ‖ContinuousLinearMap.compLpL 2 volume ((partialX i).comp gradPart) u t‖ₑ ^ 2 :=
        Finset.sum_congr rfl fun i _ => (lintegral_enorm_sq_Lp _).symm
    _ = ∫⁻ t, ∑ i : Fin 3, ‖ContinuousLinearMap.compLpL 2 volume ((partialX i).comp gradPart) u t‖ₑ ^ 2 :=
        (lintegral_finsetSum' _ fun i _ => hm i).symm
    _ = ∫⁻ t, ‖(gradCLM u : UnitAddCircle → HBar) t‖ₑ ^ 2 := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_all_iff.2 hc', hg] with t h3 h4
        calc ∑ i : Fin 3, ‖ContinuousLinearMap.compLpL 2 volume ((partialX i).comp gradPart) u t‖ₑ ^ 2
            = ∑ i : Fin 3, ‖partialX i (gradPart ((u : UnitAddCircle → XBar) t))‖ₑ ^ 2 :=
              Finset.sum_congr rfl fun i _ => congrArg (fun x => ‖x‖ₑ ^ 2) (h3 i)
          _ = ‖gradPart ((u : UnitAddCircle → XBar) t)‖ₑ ^ 2 := sum_enorm_partialX_sq _
          _ = ‖(gradCLM u : UnitAddCircle → HBar) t‖ₑ ^ 2 := congrArg (fun x => ‖x‖ₑ ^ 2) h4.symm
    _ = ‖gradCLM u‖ₑ ^ 2 := lintegral_enorm_sq_Lp _
    _ ≤ _ := enorm_sq_le_of_norm_le le_rfl

/-- For a reading `(v, G, H)` of `u`, `∫₀¹∫ matSq G ≤ ‖gradCLM u‖²`, the integral over a period and
`ℝ³`. -/
theorem gradient_energy_bound (u : XX) (v : VelField) (G : GradField) (H : SecondField)
    (hr : IsReadingOf u v G H) :
    periodLIntegral (fun σ y => matSq (G σ y)) ≤ ENNReal.ofReal (‖gradCLM u‖ ^ 2) := by
  refine le_of_eq_of_le (periodLIntegral_eq_of_slices
    (fun i : Fin 3 => ContinuousLinearMap.compLpL 2 volume ((partialX i).comp gradPart) u) _ ?_)
    (sum_enorm_column_le u)
  have hc : ∀ i : Fin 3, ∀ᵐ σ : ℝ,
      (ContinuousLinearMap.compLpL 2 volume ((partialX i).comp gradPart) u (σ : UnitAddCircle) : L2R) =
        partialX i (gradPart ((u : UnitAddCircle → XBar) (σ : UnitAddCircle))) := fun i =>
    (ae_coe_iff _).1 (ContinuousLinearMap.coeFn_compLpL _ u)
  filter_upwards [hr.velocity_eq, hr.weak_gradient, ae_all_iff.2 hc] with σ h1 h2 h3
  filter_upwards [ae_all_iff.2 (Internal.FreePerturbation.column_ae_eq_partialX _ h2 h1)] with y hy
  simp only [matSq, hy, h3]

/-- From six node propositions, a time shift by `δ` changes the velocity of `freeInv P f` on a ball
by at most `rate(δ) ‖f‖`. Precisely, for `a > 0` and `R > 0` there is `rate ≥ 0` with `rate(δ) → 0`
as `δ → 0⁺` such that, for `P ∈ [a, b]`, `f` in `HH` and `δ ∈ (0, 1]`, the velocity `v` of
`readingOf (freeInv P f)` has `∫₀¹∫_{B_R} |v(σ + δ) - v(σ)|² ≤ (rate(δ) ‖f‖)²`. The proof makes the
reading a perturbation by `perturbation_bound`, bounds its fields in `L²` by `(2 + 2c) ‖f‖`, and
applies `transport_shift_bound`, which gives `rate(δ) = √(Cδ) (2 + 2c)`. -/
theorem velocity_shift_bound (h1 : FreeInvHolds) (h3 : ReadingExistsHolds) (h4 : ProjectionHolds)
    (hB : PropagatorBoundHolds) (hG : GradInvHolds) (hGr : GraphClosedHolds) (a b R : ℝ) (ha : 0 < a) (hR : 0 < R) :
    ∃ rate : ℝ → ℝ, Tendsto rate (𝓝[>] 0) (𝓝 0) ∧ (∀ δ, 0 ≤ rate δ) ∧
      ∀ P ∈ Set.Icc a b, ∀ f : HH, ∀ δ ∈ Set.Ioc (0 : ℝ) 1,
        periodBallLIntegral R (fun σ y => ‖(readingOf (freeInv P f)).1 (σ + δ) y
          - (readingOf (freeInv P f)).1 σ y‖ ^ 2) ≤ ENNReal.ofReal ((rate δ * ‖f‖) ^ 2) := by
  choose c hc hcb using local_velocity_bound R
  choose C hC hCb using transport_shift_bound b R hR
  refine ⟨fun δ => Real.sqrt (C * δ) * (2 + 2 * c), ?_, fun δ => by positivity, ?_⟩
  · have h0 : Tendsto (fun δ : ℝ => C * δ) (𝓝[>] 0) (𝓝 (C * 0)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul C
    have := (h0.sqrt).mul_const (2 + 2 * c)
    simpa using this
  · intro P hP f δ hδ
    have hPpos : 0 < P := lt_of_lt_of_le ha hP.1
    have hread := isReadingOf_readingOf h3 (freeInv P f)
    choose g hg hgb using perturbation_bound h1 h4 hB hG hGr hPpos f _ _ _ hread
    have hgr := grad_le_of_freeInv h1 hPpos f
    have hgn := norm_nonneg (gradCLM (freeInv P f))
    have hva := mul_le_two_add_two_mul_mul hc (norm_nonneg f) hgr
    have hM := hva.1
    have e1 := hva.2.1
    have e2 := hva.2.2
    have hb := hCb P hPpos hP.2 _ _ _ g hg ((2 + 2 * c) * ‖f‖) hM
      (le_trans hgb (ofReal_sq_le_ofReal_sq (mul_nonneg zero_le_two (norm_nonneg f)) e1))
      (le_trans (gradient_energy_bound _ _ _ _ hread)
        (ofReal_sq_le_ofReal_sq hgn (le_trans hgr e1)))
      (le_trans (hcb _ _ _ _ hread) (ofReal_sq_le_ofReal_sq (mul_nonneg hc hgn) e2)) δ hδ
    refine le_trans hb (le_of_eq ?_)
    rw [mul_sq_eq_sqrt_mul_sq hC hδ.1.le]

end Internal.TimeModulus

open Internal.TimeModulus in
/-- From six node propositions, the velocity and the gradient of `freeInv P f` have a modulus of
continuity in time on balls. This is `TimeModulusHolds`: for `a > 0` and `R > 0` there is `rate`
with `rate(δ) → 0` as `δ → 0⁺` such that, for `P ∈ [a, b]`, `f` in `HH` and `δ ∈ (0, 1]`, a shift by
`δ` changes `v` and each column of `G` by at most `rate(δ) ‖f‖` in `periodBallNorm R`, where
`(v, G, H) = readingOf (freeInv P f)`. The proof takes the rates of `velocity_shift_bound` for the
radii `R` and `R + 1` and bounds the columns by `gradient_shift_bound`. -/
theorem timeModulusHolds_of (h1 : FreeInvHolds) (h3 : ReadingExistsHolds) (h4 : ProjectionHolds)
    (hB : PropagatorBoundHolds) (hG : GradInvHolds) (hGr : GraphClosedHolds) : TimeModulusHolds := by
  intro a b R ha hR
  choose r hr hr0 hrb using velocity_shift_bound h1 h3 h4 hB hG hGr a b R ha hR
  choose s hs hs0 hsb using velocity_shift_bound h1 h3 h4 hB hG hGr a b (R + 1) ha (by linarith)
  choose C hC hCb using gradient_shift_bound R hR
  refine ⟨fun δ => max (r δ) (Real.sqrt (C * (s δ + s δ ^ 2))), tendsto_max_sqrt_mul_add_sq_zero C hr hs, ?_⟩
  intro P hP f δ hδ
  have hPpos : 0 < P := lt_of_lt_of_le ha hP.1
  refine ⟨?_, fun j => ?_⟩
  · exact periodBallNorm_le_of_lintegral_le
      (le_trans (hrb P hP f δ hδ) (ofReal_mul_sq_le_ofReal_mul_sq (hr0 δ) (norm_nonneg f) (le_max_left _ _)))
      (mul_nonneg (le_trans (hr0 δ) (le_max_left _ _)) (norm_nonneg f))
  · have hcol := hCb _ _ _ _ (isReadingOf_readingOf h3 (freeInv P f)) δ (s δ * ‖f‖) j
      (mul_nonneg (hs0 δ) (norm_nonneg f)) (hsb P hP f δ hδ)
    exact periodBallNorm_le_of_lintegral_le
      (le_trans hcol (ENNReal.ofReal_le_ofReal (mul_add_le_sq_of_sqrt_le hC (hs0 δ) (norm_nonneg f)
        (second_le_of_freeInv h1 hPpos f) (le_max_right _ _))))
      (mul_nonneg (le_trans (Real.sqrt_nonneg _) (le_max_right _ _)) (norm_nonneg f))

end Breakdown.Cert
