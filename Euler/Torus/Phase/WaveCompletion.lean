/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/WaveCompletion.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Limit.CurlProjection
public import Euler.Torus.Phase.Calculus

/-!
# The potential `Q[V]` of the divergence correction, at a fixed time and label

The divergence correction of a wave is the curl of a potential, and we define this potential in the
phase variable alone: for a vector `κ` and a profile `V`, `wavePotential κ V` is the primitive of
mean zero of `-(κ × V)/|κ|²`. `TorusEuler.wavePotential_fast_curl` shows that
`Q = wavePotential κ V` satisfies `κ × ∂ₛQ(s) = V(s)` for `κ ≠ 0` and a continuous `V` with
`κ·V(s) = 0` at every phase. `Euler.Torus.Hierarchy.ConcreteCompletion` and
`Euler.Torus.Hierarchy.TwistedCompletion` build the correction of each oscillation from this
potential.

## Motivation

A localized wave is not divergence free, because its amplitude and its cutoff vary from particle to
particle. Subsection 3.1 of the paper corrects this by a curl. For a profile `V` with `κ·V = 0` and
phase average zero it takes the potential `Q[V] = -∂_s⁻¹(κ × V)/|κ|²` and the divergence correction
`C[V] = d × Q[V]`, equation (3.5), and it states the two identities (3.6): `V + C[V] = d̃ × Q[V]`
and `κ·C[V] = -∂_s⁻¹(d·V)`. This module proves the part of (3.5) and (3.6) that concerns the phase
variable alone. The potential is periodic and of mean zero, its fast curl `κ × ∂ₛQ[V]` is `V`, and
the component of the correction along `κ` is determined by its phase derivative and its mean. Every
oscillation of the expansion of Section 5 is completed in this way.

## The idea

For `κ ≠ 0` and a vector `v` perpendicular to `κ`, the triple product gives `κ × (κ × v) = -|κ|² v`.
So `q = -(κ × v)/|κ|²` solves `κ × q = v`. The potential is the periodic primitive of mean zero, in
the phase, of `-(κ × V(s))/|κ|²`; its phase derivative has this property at every phase, so
`κ × ∂ₛQ = V`. The primitive is periodic because `κ × V` has mean zero when `V` has. For the second
identity, the divergence of a curl vanishes, which leaves `∂ₛ(κ·C) = -d·V`. A periodic function of
mean zero is the primitive of mean zero of its derivative, hence `κ·C = -∂_s⁻¹(d·V)`.

## Main results

* **definition** `TorusEuler.wavePotential`: for a vector `κ` and a profile `V(s)` in `ℝ³`, the
  potential `Q[V] = ∂_s⁻¹(-(κ × V)/|κ|²)` of (3.5), at a fixed time and label.
* **lemma** `TorusEuler.cross3_neg_inv_norm_sq_smul`: for `κ ≠ 0` and `v` perpendicular to `κ`,
  `κ × (-(κ × v)/|κ|²) = v`.
* **lemma** `TorusEuler.periodic_wavePotential`: for a continuous profile of period one and of mean
  zero, the potential has period one. It has mean zero for every continuous profile
  (`TorusEuler.phaseMean_wavePotential`).
* **lemma** `TorusEuler.wavePotential_fast_curl`: for `κ ≠ 0` and a continuous profile with
  `κ·V(s) = 0` at every phase, `κ × ∂ₛQ[V](s) = V(s)`.
* **lemma** `TorusEuler.waveCorrection_longitudinal`: if `s ↦ κ·C(s)` has the derivative `-divV(s)`,
  with `divV` continuous, and phase average zero, then `κ·C(s) = -∂_s⁻¹(divV)(s)`.
* **lemma** `TorusEuler.waveCorrection_longitudinal_of_mean_zero`: the same conclusion when the
  profile `C` is continuous with phase average zero.

## Relations

The module uses the cross product `cross3` of `Euler.Torus.Limit.CurlProjection` and the primitive
`phasePrimitive` with `phasePrimitive_deriv`, `periodic_phasePrimitive` and
`hasDerivAt_phasePrimitive` of `Euler.Torus.Phase.Calculus`.
`Euler.Torus.Hierarchy.ConcreteCompletion` and `Euler.Torus.Hierarchy.TwistedCompletion` build the
completion of each oscillation from `wavePotential`, and `Euler.Torus.Flow.WaveDivergence` uses it
for the divergence of the completed wave. `Euler.Torus.Hierarchy.SourceAssembly` and
`Euler.Torus.Hierarchy.ChildFlowDeformation` use `waveCorrection_longitudinal_of_mean_zero`; its
conclusion is the hypothesis of `phaseMean_fastSource` in `Euler.Torus.Phase.Source`.

## What stays open

Everything here is at a fixed time and label: `κ` is a fixed vector and `V` a function of the phase.
The label derivative `d`, the curl `C[V] = d × Q[V]`, the first identity of (3.6), and the fact that
the phase derivative of `κ·C[V]` is `-d·V` are supplied in the folders `Flow` and `Hierarchy`, where
the profiles depend on the label. The last fact is the hypothesis `hderiv` of
`waveCorrection_longitudinal`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace TorusEuler

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

noncomputable section

/-- The cross product with a fixed vector `κ` on the left, `v ↦ κ × v`, as a continuous linear map
of `ℝ³`. -/
def cross3Left (κ : ℝ³) : ℝ³ →L[ℝ] ℝ³ :=
  let coordinates := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  coordinates.symm.toContinuousLinearMap.comp
    ((crossProduct κ.ofLp).toContinuousLinearMap.comp coordinates.toContinuousLinearMap)

/-- The linear map `cross3Left κ` applied to `v` is the cross product `κ × v`. -/
theorem cross3Left_apply (κ v : ℝ³) : cross3Left κ v = cross3 κ v :=
  rfl

/-- The oriented vector triple product on the Euclidean space used for the wave. -/
theorem cross3_cross3 (κ u v : ℝ³) :
    cross3 κ (cross3 u v) = ⟪κ, v⟫_ℝ • u - ⟪u, κ⟫_ℝ • v := by
  apply WithLp.ofLp_injective
  simp only [cross3, WithLp.ofLp_toLp, WithLp.ofLp_sub, WithLp.ofLp_smul,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [dotProduct_comm v.ofLp κ.ofLp, dotProduct_comm κ.ofLp u.ofLp]
  exact cross_cross_eq_smul_sub_smul' κ.ofLp u.ofLp v.ofLp

/-- The normalized negative cross product is a right inverse of the fast curl on transverse vectors:
for `κ ≠ 0` and `v` with `κ·v = 0`, `κ × (-(κ × v)/|κ|²) = v`. This is the algebra of the potential
(3.5) of the paper. It follows from the vector triple product `κ × (κ × v) = (κ·v) κ - |κ|² v`. -/
theorem cross3_neg_inv_norm_sq_smul {κ v : ℝ³} (hκ : κ ≠ 0) (htrans : ⟪κ, v⟫_ℝ = 0) :
    cross3 κ ((-(‖κ‖ ^ 2)⁻¹) • cross3 κ v) = v := by
  have hnorm : ‖κ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hκ)
  rw [← cross3Left_apply, map_smul, cross3Left_apply, cross3_cross3, htrans,
    real_inner_self_eq_norm_sq, zero_smul, zero_sub, smul_neg, ← neg_smul, neg_neg,
    smul_smul, inv_mul_cancel₀ hnorm, one_smul]

/-- The normalized periodic potential of the transverse profile in (3.5): for a vector `κ` and a
profile `V` of the phase with values in `ℝ³`, `wavePotential κ V = ∂_s⁻¹(-(κ × V)/|κ|²)`, the
potential `Q[V]` of the paper at a fixed time and label. When `κ·V = 0` its fast curl `κ × ∂ₛQ[V]`
is `V` (`wavePotential_fast_curl`). The divergence correction of every oscillation of the expansion
is the curl in the labels of this potential. -/
def wavePotential (κ : ℝ³) (V : ℝ → ℝ³) : ℝ → ℝ³ :=
  phasePrimitive (fun s => (-(‖κ‖ ^ 2)⁻¹) • cross3 κ (V s))

private theorem continuous_wavePotential_profile (κ : ℝ³) {V : ℝ → ℝ³} (hV : Continuous V) :
    Continuous (fun s => (-(‖κ‖ ^ 2)⁻¹) • cross3 κ (V s)) := by
  change Continuous (fun s => (-(‖κ‖ ^ 2)⁻¹) • cross3Left κ (V s))
  exact ((cross3Left κ).continuous.comp hV).const_smul (-(‖κ‖ ^ 2)⁻¹)

/-- The potential of a continuous profile has phase average zero. -/
theorem phaseMean_wavePotential (κ : ℝ³) {V : ℝ → ℝ³} (hV : Continuous V) :
    phaseMean (wavePotential κ V) = 0 :=
  phaseMean_phasePrimitive (continuous_wavePotential_profile κ hV)

/-- The potential of a continuous profile of period one and of phase average zero has period one. So
`Q[V]` is again a profile, as (3.5) of the paper requires. The function `κ × V` has mean zero when
`V` has, and the primitive of mean zero of such a function is periodic. -/
theorem periodic_wavePotential (κ : ℝ³) {V : ℝ → ℝ³} (hV : Continuous V)
    (hperiodic : Function.Periodic V 1) (hmean : phaseMean V = 0) :
    Function.Periodic (wavePotential κ V) 1 := by
  apply periodic_phasePrimitive (continuous_wavePotential_profile κ hV)
  · intro s
    simp only [hperiodic s]
  · rw [phaseMean_const_smul]
    have hcross : phaseMean (fun s => cross3 κ (V s)) = cross3 κ (phaseMean V) := by
      simpa only [phaseMean, Function.comp_apply, cross3Left_apply] using
        (cross3Left κ).intervalIntegral_comp_comm (hV.intervalIntegrable 0 1)
    rw [hcross, hmean, ← cross3Left_apply, map_zero, smul_zero]

/-- The phase derivative of the potential of a continuous profile `V` at `s` is
`-(κ × V(s))/|κ|²`. -/
theorem hasDerivAt_wavePotential (κ : ℝ³) {V : ℝ → ℝ³} (hV : Continuous V) (s : ℝ) :
    HasDerivAt (wavePotential κ V) ((-(‖κ‖ ^ 2)⁻¹) • cross3 κ (V s)) s :=
  hasDerivAt_phasePrimitive (continuous_wavePotential_profile κ hV) s

/-- The fast curl of the potential recovers the transverse oscillation in (3.5): for `κ ≠ 0` and a
continuous profile `V` with `κ·V(s) = 0` at every phase, `κ × ∂ₛQ[V](s) = V(s)` for all `s`. So the
fast part of the curl of the potential is the oscillation itself. This is the first step towards
`V + C[V] = d̃ × Q[V]` in (3.6) of the paper, and `Euler.Torus.Hierarchy.ConcreteCompletion` uses
it. The proof differentiates the primitive and applies `cross3_neg_inv_norm_sq_smul`. -/
theorem wavePotential_fast_curl {κ : ℝ³} {V : ℝ → ℝ³} (hκ : κ ≠ 0) (hV : Continuous V)
    (htrans : ∀ s, ⟪κ, V s⟫_ℝ = 0) (s : ℝ) :
    cross3 κ (deriv (wavePotential κ V) s) = V s := by
  rw [(hasDerivAt_wavePotential κ hV s).deriv]
  exact cross3_neg_inv_norm_sq_smul hκ (htrans s)

/-- Recover the longitudinal component in (3.6) from its phase derivative and zero phase mean. Let
`C` be a profile such that `s ↦ κ·C(s)` has the derivative `-divV(s)` at every phase, with `divV`
continuous, and has phase average zero. Then `κ·C(s) = -∂_s⁻¹(divV)(s)` for all `s`. With `C = C[V]`
and `divV = d·V` this is the second identity of (3.6) of the paper. It gives the part of the
correction that moves the phase of another oscillation. It follows from `phasePrimitive_deriv`: a
function of mean zero is the primitive of mean zero of its derivative. -/
theorem waveCorrection_longitudinal {κ : ℝ³} {C : ℝ → ℝ³} {divV : ℝ → ℝ}
    (hderiv : ∀ s, HasDerivAt (fun r => ⟪κ, C r⟫_ℝ) (-divV s) s)
    (hdiv : Continuous divV) (hmean : phaseMean (fun s => ⟪κ, C s⟫_ℝ) = 0) (s : ℝ) :
    ⟪κ, C s⟫_ℝ = -phasePrimitive divV s := by
  have hneg : ∀ s, HasDerivAt (fun r => -⟪κ, C r⟫_ℝ) (divV s) s :=
    fun s => by simpa only [neg_neg] using (hderiv s).fun_neg
  have hmean_neg : phaseMean (fun r => -⟪κ, C r⟫_ℝ) = 0 := by
    rw [phaseMean, intervalIntegral.integral_neg, ← phaseMean, hmean, neg_zero]
  have hprimitive := congrFun (phasePrimitive_deriv hneg hdiv) s
  simpa only [phaseOscillation, hmean_neg, sub_zero, neg_neg] using
    (congrArg Neg.neg hprimitive).symm

/-- A zero-mean continuous correction has a zero-mean longitudinal component: the conclusion of
`waveCorrection_longitudinal` holds when the profile `C` itself is continuous with phase average
zero, in the place of its component along `κ`. `Euler.Torus.Hierarchy.SourceAssembly` and
`Euler.Torus.Hierarchy.ChildFlowDeformation` use the identity in this form. -/
theorem waveCorrection_longitudinal_of_mean_zero {κ : ℝ³} {C : ℝ → ℝ³} {divV : ℝ → ℝ}
    (hderiv : ∀ s, HasDerivAt (fun r => ⟪κ, C r⟫_ℝ) (-divV s) s)
    (hdiv : Continuous divV) (hC : Continuous C) (hmean : phaseMean C = 0) (s : ℝ) :
    ⟪κ, C s⟫_ℝ = -phasePrimitive divV s := by
  apply waveCorrection_longitudinal hderiv hdiv
  change (∫ r in (0 : ℝ)..1, (innerSL ℝ κ) (C r)) = 0
  rw [(innerSL ℝ κ).intervalIntegral_comp_comm (hC.intervalIntegrable 0 1),
    ← phaseMean, hmean, map_zero]

end

end TorusEuler
