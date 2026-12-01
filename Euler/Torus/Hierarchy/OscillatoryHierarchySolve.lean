/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/OscillatoryHierarchySolve.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Affine.Propagation
public import Euler.Torus.Amplification.ReferenceComparison
public import Euler.Torus.Phase.Calculus
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# The transverse equation at one label and phase: the projected system and its pressure

With the pressure eliminated, the transverse equation at one label and phase is the linear system
`∂ₜV = -(Id - 2 P_κ) M V + (Id - P_κ) f`, with `P_κ` the projection onto `κ`. By
`TorusEuler.oscillatory_transverse_of_initial`, if `κ ≠ 0` and `∂ₜκ = -Mᵀκ` on an interval, a
solution with `κ·V = 0` at one time has `κ·V = 0` at every time. The pressure
`TorusEuler.oscillatoryPhasePressure` is the mean-zero phase primitive of `(κ·f - 2 κ·M V)/|κ|²`.
`Euler.Torus.Hierarchy.OscillatoryJointRegularity` solves the system smoothly in label and phase.

## Motivation

How does the transverse equation `∂ₜV + M V + κ ∂ₛp = f`, `κ·V = 0`, become an ordinary
differential equation, and what is its pressure? This module holds the algebra of the forced
transverse equation and of its pressure, equations (5.15) to (5.17) of the paper (Section 5.4):
the projection onto the plane perpendicular to the wave vector, the phase derivative of the
pressure, and the pressure itself. Every oscillatory correction of the expansion of Section 5.5
solves this equation.

## The idea

Along a particle path the wave vector solves `∂ₜκ = -Mᵀκ`. Differentiating the constraint
`κ·V = 0` and inserting the equation gives `|κ|² ∂ₛp = κ·f - 2 κ·M V`, equation (5.16). Putting
this back, the equation becomes `∂ₜV = -(Id - 2 P_κ) M V + (Id - P_κ) f`, equation (5.17), where
`P_κ` is the orthogonal projection onto `κ`. The first term is the operator of the seed equation
and the second is the source projected onto the plane perpendicular to `κ`. Conversely, a
solution of (5.17) that is perpendicular to `κ` at one time stays perpendicular, because `κ·V`
has derivative zero. The pressure is the primitive in the phase with mean zero of the right side
of (5.16) divided by `|κ|²`. It has period one when `f` and `V` have period one and mean zero in
the phase.

## Main results

* **definition** `TorusEuler.oscillatoryTransverseProjection`: the projection `Id - P_κ` onto the
  plane perpendicular to `κ`.
* **definition** `TorusEuler.oscillatoryPressureSlope`: the number `(κ·f - 2 κ·M V)/|κ|²`, the
  phase derivative of the pressure in (5.16).
* **lemma** `TorusEuler.affineWaveAmplitudeOperator_add_transverseProjection`: for all `M`, `κ`,
  `f` and `V`, the right side of (5.17) equals `f - M V - (∂ₛp) κ` with `∂ₛp` given by (5.16).
* **lemma** `TorusEuler.oscillatory_transverse_of_initial`: on an interval of times on which
  `κ ≠ 0` and `∂ₜκ = -Mᵀκ`, a solution `V` of (5.17) with `κ·V = 0` at one time has `κ·V = 0` at
  every time of the interval, its ends included.
* **definition** `TorusEuler.oscillatoryPhasePressure`: the pressure, the primitive in the phase
  with mean zero of the slope.
* **lemma** `TorusEuler.oscillatoryPhasePressure_spec`: if `f` and `V` are continuous in the
  phase with period one and mean zero, then the pressure has mean zero and period one, and its
  derivative in the phase is the slope.

## Relations

The operator `-(Id - 2 P_κ) M` is `TorusEuler.affineWaveAmplitudeOperator`
(`Euler.Torus.Affine.Propagation`), the operator of the amplitude equation of an exact wave
(Lemma 2.1) and of the seed equation (3.2). The primitive is `TorusEuler.phasePrimitive`
(`Euler.Torus.Phase.Calculus`), and the uniqueness of solutions of a linear equation is
`TorusEuler.linearODE_unique_of_mem` (`Euler.Torus.Affine.LinearFlow`).

`Euler.Torus.Hierarchy.OscillatoryJointRegularity` solves the equation with smooth dependence
on label and phase, and `Euler.Torus.Hierarchy.OscillatorySolveSymmetries` gives the symmetries
and the support of the solution. `Euler.Torus.Hierarchy.LinearRelayBounds` and
`Euler.Torus.Hierarchy.OscillatoryDerivativeEstimates` bound the pressure, and
`Euler.Torus.Hierarchy.TwistedSolves` makes the solution a solver of the expansion. The
projection also defines the seed at the labels of the envelope, equation (5.4), in
`Euler.Torus.Amplification.LocalizedSeed`. The identity (5.16) as a consequence of the
constraint is `TorusEuler.transversePressureIdentity` (`Euler.Torus.Hierarchy.TransversePressure`).

## What stays open

Everything here is at one label and, except for the pressure, at one phase. The existence of
the solution, its smoothness in label and phase, its period and its mean in the phase are proved
in `Euler.Torus.Hierarchy.OscillatoryJointRegularity`, and no estimate is proved here. The lemma
on the pressure assumes that `f` and `V` have period one and mean zero in the phase.
-/

@[expose] public section

open Set MeasureTheory
open scoped InnerProductSpace BoundedContinuousFunction

namespace TorusEuler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The forcing projection onto the plane perpendicular to the wave vector. It is `Id - P_κ`
with `P_κ = κ ⊗ κ / |κ|²`, the coefficient of the source in equation (5.17). The same projection
defines the seed at the labels of the envelope from the seed at the origin, equation (5.4). -/
noncomputable def oscillatoryTransverseProjection (κ : E) : E →L[ℝ] E :=
  ContinuousLinearMap.id ℝ E - (‖κ‖ ^ 2)⁻¹ • InnerProductSpace.rankOne ℝ κ κ

/-- The projection in formulas: `(Id - P_κ) f = f - (κ·f / |κ|²) κ`. -/
theorem oscillatoryTransverseProjection_apply (κ f : E) :
    oscillatoryTransverseProjection κ f = f - (⟪κ, f⟫_ℝ / ‖κ‖ ^ 2) • κ := by
  simp only [oscillatoryTransverseProjection, sub_apply, ContinuousLinearMap.id_apply,
    smul_apply, InnerProductSpace.rankOne_apply, smul_smul, div_eq_inv_mul]

/-- For `κ ≠ 0` the projected vector `(Id - P_κ) f` is perpendicular to `κ`. -/
theorem inner_oscillatoryTransverseProjection (κ f : E) (hκ : κ ≠ 0) :
    ⟪κ, oscillatoryTransverseProjection κ f⟫_ℝ = 0 := by
  rw [oscillatoryTransverseProjection_apply, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hκ)), sub_self]

/-- For `κ ≠ 0` the projection `Id - P_κ` does not increase the norm of a vector. -/
theorem norm_oscillatoryTransverseProjection_le (κ f : E) (hκ : κ ≠ 0) :
    ‖oscillatoryTransverseProjection κ f‖ ≤ ‖f‖ := by
  let p := oscillatoryTransverseProjection κ f
  let q := (⟪κ, f⟫_ℝ / ‖κ‖ ^ 2) • κ
  have hsum : p + q = f := by
    dsimp only [p, q]
    rw [oscillatoryTransverseProjection_apply, sub_add_cancel]
  have hp : ⟪κ, p⟫_ℝ = 0 := inner_oscillatoryTransverseProjection κ f hκ
  rw [real_inner_comm] at hp
  have hortho : ⟪p, q⟫_ℝ = 0 := by
    dsimp only [q]
    rw [real_inner_smul_right, hp, mul_zero]
  have hnorm := norm_add_sq_eq_norm_sq_add_norm_sq_real hortho
  rw [hsum] at hnorm
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg ‖q‖]) (norm_nonneg f)

/-- The projection `Id - P_κ(t)` is continuous in the time on a set where the wave vector `κ` is
continuous and does not vanish. -/
theorem continuousOn_oscillatoryTransverseProjection {κ : ℝ → E} {J : Set ℝ}
    (hκ : ContinuousOn κ J) (hκ₀ : ∀ t ∈ J, κ t ≠ 0) :
    ContinuousOn (fun t => oscillatoryTransverseProjection (κ t)) J := by
  have hInner := (innerSL ℝ (E := E)).continuous.comp_continuousOn hκ
  have hRank : ContinuousOn (fun t => InnerProductSpace.rankOne ℝ (κ t) (κ t)) J :=
    (isBoundedBilinearMap_smulRight (𝕜 := ℝ) (E := E) (F := E)).continuous
      |>.comp_continuousOn (hInner.prodMk hκ)
  have hScale := (hκ.norm.pow 2).inv₀
    (fun t ht => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hκ₀ t ht)))
  exact continuousOn_const.sub (hScale.smul hRank)

/-- The phase derivative of the oscillatory pressure in (5.16). It is the number
`(κ·f - 2 κ·M V)/|κ|²`, for a wave vector `κ`, a source `f` and a velocity `V` at one label and
phase. The pressure is its primitive in the phase, and the term `-(∂ₛp) κ` of the equation keeps
`V` perpendicular to `κ`. -/
noncomputable def oscillatoryPressureSlope (M : E →L[ℝ] E) (κ f V : E) : ℝ :=
  (⟪κ, f⟫_ℝ - 2 * ⟪κ, M V⟫_ℝ) / ‖κ‖ ^ 2

/-- The two forms of the transverse equation agree: for all `M`, `κ`, `f` and `V`, the right
side `-(Id - 2 P_κ) M V + (Id - P_κ) f` of (5.17) equals `f - M V - (∂ₛp) κ`, where `∂ₛp` is the
slope `oscillatoryPressureSlope M κ f V` of (5.16). So a solution of the system (5.17) solves the
momentum equation (5.15) with this pressure. The proof expands the two projections. -/
theorem affineWaveAmplitudeOperator_add_transverseProjection
    (M : E →L[ℝ] E) (κ f V : E) :
    affineWaveAmplitudeOperator M κ V + oscillatoryTransverseProjection κ f =
      f - M V - oscillatoryPressureSlope M κ f V • κ := by
  rw [affineWaveAmplitudeOperator_apply, oscillatoryTransverseProjection_apply,
    oscillatoryPressureSlope, sub_div, sub_smul]
  abel

variable [CompleteSpace E]

private theorem hasDerivWithinAt_oscillatoryPairing_zero
    {M : E →L[ℝ] E} {κ V : ℝ → E} {J : Set ℝ} {t : ℝ} {f : E}
    (hκ₀ : κ t ≠ 0) (hκ : HasDerivWithinAt κ (-(M.adjoint (κ t))) J t)
    (hV : HasDerivWithinAt V
      (affineWaveAmplitudeOperator M (κ t) (V t) + oscillatoryTransverseProjection (κ t) f) J t) :
    HasDerivWithinAt (fun r => ⟪κ r, V r⟫_ℝ) 0 J t := by
  refine (hκ.inner ℝ hV).congr_deriv ?_
  rw [inner_neg_left, M.adjoint_inner_left, inner_add_right,
    inner_oscillatoryTransverseProjection _ _ hκ₀, add_zero, affineWaveAmplitudeOperator_apply,
    inner_add_right, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hκ₀))]
  ring

/-- A solution of (5.17) with transverse initial data remains transverse on the
entire interval, including the endpoints. Statement: let `J` be an interval of times that
contains `t₀`, on which `κ ≠ 0` and `κ` has the derivative `-Mᵀκ`, and let `V` solve (5.17) on
`J`, all derivatives taken within `J`. If `κ·V = 0` at `t₀`, then `κ·V = 0` on all of `J`. This
gives the constraint of the transverse equation (5.15) for the solution that starts from zero.
The proof shows that `κ·V` has derivative zero within `J` and applies the uniqueness of
solutions of a linear equation. -/
theorem oscillatory_transverse_of_initial {M : ℝ → E →L[ℝ] E} {κ V f : ℝ → E}
    {J : Set ℝ} {t₀ : ℝ} (hJ : J.OrdConnected) (ht₀ : t₀ ∈ J)
    (hκ₀ : ∀ t ∈ J, κ t ≠ 0)
    (hκ : ∀ t ∈ J, HasDerivWithinAt κ (-((M t).adjoint (κ t))) J t)
    (hV : ∀ t ∈ J, HasDerivWithinAt V
      (affineWaveAmplitudeOperator (M t) (κ t) (V t) +
        oscillatoryTransverseProjection (κ t) (f t)) J t)
    (hV₀ : ⟪κ t₀, V t₀⟫_ℝ = 0) :
    ∀ t ∈ J, ⟪κ t, V t⟫_ℝ = 0 := by
  have heq : EqOn (fun t => ⟪κ t, V t⟫_ℝ) (fun _ => (0 : ℝ)) J :=
    linearODE_unique_of_mem (A := fun _ => 0) hJ ht₀ continuousOn_const
      (fun t ht => by simpa only [zero_apply] using
        hasDerivWithinAt_oscillatoryPairing_zero (hκ₀ t ht) (hκ t ht) (hV t ht))
      (fun t _ => by simpa only [zero_apply] using hasDerivWithinAt_const t J (0 : ℝ)) hV₀
  exact heq

/-- The phase pressure is the primitive on the unit period normalized to zero mean. The
function that is integrated is the slope `(κ·f(s) - 2 κ·M V(s))/|κ|²` of (5.16), for profiles
`f` and `V` of the phase `s` at one time and label. -/
noncomputable def oscillatoryPhasePressure (M : E →L[ℝ] E) (κ : E) (f V : ℝ → E) : ℝ → ℝ :=
  phasePrimitive (fun s => oscillatoryPressureSlope M κ (f s) (V s))

private theorem oscillatory_slope_phase_properties (M : E →L[ℝ] E) (κ : E)
    {f V : ℝ → E} (hf : Continuous f) (hV : Continuous V)
    (hfper : Function.Periodic f 1) (hVper : Function.Periodic V 1)
    (hfmean : phaseMean f = 0) (hVmean : phaseMean V = 0) :
    let q (s : ℝ) := oscillatoryPressureSlope M κ (f s) (V s)
    Continuous q ∧ Function.Periodic q 1 ∧ phaseMean q = 0 := by
  let A := ((‖κ‖ ^ 2)⁻¹ : ℝ) • innerSL ℝ κ
  let B := (2 : ℝ) • A.comp M
  have hEq : (fun s => oscillatoryPressureSlope M κ (f s) (V s)) =
      fun s => A (f s) - B (V s) := by
    funext s
    simp only [oscillatoryPressureSlope, A, B, smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  dsimp only
  rw [hEq]
  have hcF : Continuous (fun s => A (f s)) := A.continuous.comp hf
  have hcV : Continuous (fun s => B (V s)) := B.continuous.comp hV
  refine ⟨hcF.sub hcV, fun s => by simp only [hfper s, hVper s], ?_⟩
  rw [phaseMean_sub hcF hcV]
  have hf' : phaseMean (fun s => A (f s)) = A (phaseMean f) :=
    A.intervalIntegral_comp_comm (hf.intervalIntegrable 0 1)
  have hV' : phaseMean (fun s => B (V s)) = B (phaseMean V) :=
    B.intervalIntegral_comp_comm (hV.intervalIntegrable 0 1)
  simp only [hf', hV', hfmean, hVmean, map_zero, sub_self]

/-- If the source `f` and the velocity `V` are continuous functions of the phase with period one
and mean zero, then the pressure `oscillatoryPhasePressure M κ f V` has mean zero and period
one, and its derivative at each phase `s` is the slope `(κ·f(s) - 2 κ·M V(s))/|κ|²`. These are
the three properties of the pressure in the transverse equation (5.15), and the later modules
use them through this lemma. The proof notes that the slope is continuous, periodic and of mean
zero, and applies the properties of the primitive with mean zero. -/
theorem oscillatoryPhasePressure_spec (M : E →L[ℝ] E) (κ : E) {f V : ℝ → E}
    (hf : Continuous f) (hV : Continuous V)
    (hfper : Function.Periodic f 1) (hVper : Function.Periodic V 1)
    (hfmean : phaseMean f = 0) (hVmean : phaseMean V = 0) :
    let p := oscillatoryPhasePressure M κ f V
    phaseMean p = 0 ∧ Function.Periodic p 1 ∧
      ∀ s, HasDerivAt p (oscillatoryPressureSlope M κ (f s) (V s)) s := by
  obtain ⟨hc, hper, hmean⟩ := oscillatory_slope_phase_properties M κ hf hV hfper hVper hfmean hVmean
  exact ⟨phaseMean_phasePrimitive hc, periodic_phasePrimitive hc hper hmean,
    fun s => hasDerivAt_phasePrimitive hc s⟩

end TorusEuler
