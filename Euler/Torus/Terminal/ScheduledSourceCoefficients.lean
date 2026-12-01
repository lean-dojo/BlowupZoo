/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalScheduledSourceCoefficients.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.TwistedSlowSourceBounds
public import Euler.Torus.Terminal.CoefficientTimeNorms
public import Euler.Torus.Terminal.ScheduledParentCoefficients

/-!
# The coefficients of the sources and the residual of the parent in the time norms

The sources of a scheduled step contain the rows of the inverse flow Jacobian over the length `ℓ`,
the wave vector over the length `h` and the parent residual along the flow.
`TorusEuler.ScheduledEulerConstruction.scheduledTimeSourceCoefficientBounds` bounds their norms with
time derivatives if `ScheduledParentCoefficientTimeBounds j q E C` holds and the radius exponent `a`
is at least `16`. With `D = μ⁹` for the parent frequency `μ` and the new frequency `λ`, the bounds
are constants times `D^(a+E)`, `D^E λ^(3/2)` and `D^E λ^(-5/2)`, the last at one time order less.
`TorusEuler.ScheduledEulerConstruction.exists_scheduledProfileBounds` uses them.

## Motivation

The sources of each level of the expansion of step `j` are sums of products `(Z·d)Z'`, with a
derivative in the label, and `(Z·κ)∂ₛY`, with a derivative in the phase, and at level two the
residual of the parent along the flow, `R_U∘X`. The paper bounds the products in (5.39) and the
residual in (5.10). In the norms of Appendix D a label derivative is measured with the length `ℓ`
and a phase derivative with the length `h`, so the two products have the coefficients `ℓ⁻¹` times
the rows of the inverse Jacobian `G` of the flow, and `h⁻¹κ`. How large are these coefficients,
and `R_U∘X`, in the norms `J_q` of the auxiliary note on terminal smoothness? The note uses the
answer in Section 2, in its paragraph on the sources and the expansion: the time derivatives of
the divergence term fall on the fields and on the coefficients of the parent only, and the
residual keeps its factor `λ^(-5/2)` through the time order `q - 1`. This module proves the three
bounds for every step of a scheduled construction. The module serves the auxiliary theorem on
terminal smoothness, not Theorem 1.1.

## The idea

Each of the three profiles is independent of the phase, and at each time and label it is a fixed
linear function of a field for which the bounds of the parent coefficients are known: the label
derivative of order `m` of each time derivative is at most `C m · amplitude · D^(16 m)`, with
`D = μ⁹`. The norm of order `m` is a finite sum of suprema of derivatives in which every label
derivative carries the factor `ℓ`. Since `ℓ D^16 ≤ 1` when the radius exponent `a` is at least
`16`, the powers `D^(16 m)` are absorbed, and since the slab has length at most one the weights
`Tⁱ/i!` of `J_q` are at most one. What remains is the amplitude times a constant that counts the
terms. The amplitude is `ℓ⁻¹ D^E = D^(a + E)` for the rows of `G`. It is `D^E λ^(3/2)` for the wave
vector, because `κ = λ (κ/λ)` and `h⁻¹ = λ^(1/2)`. It is `D^E λ^(-5/2)` for the residual, which is
controlled through the time order `q` only, one less than the coefficients.

## Main results

* **lemma**
  `TorusEuler.HierarchyTwistedProfile.scaledCoframeRowProfile_unweighted_timeJetSeminorm_le`: let
  `G` be a matrix profile on a slab of length `0 < T ≤ 1` whose value at `(t, a, s)` is `f t a`,
  with `f` smooth on the closed slab and with the bound `TerminalMixedJetBound 0 T q p D A C f`.
  If `0 ≤ ℓ` and `ℓ D^p ≤ 1`, then for every order `n` and every `i` the unweighted norm `J_q` of
  order `n` of `ℓ⁻¹` times the row `i` of `G` is at most
  `terminalLabelTimeSeminormCost C q n · ℓ⁻¹ A`.
* **family** `TorusEuler.ScheduledEulerConstruction.scheduledTimeSourceCoefficientBounds`: for
  every scheduled construction with radius exponent `a ≥ 16` and every step `j` that satisfies
  `ScheduledParentCoefficientTimeBounds j q E C`, at every order `m`: the three scaled rows of
  the inverse Jacobian are at most `terminalLabelTimeSeminormCost C (q + 1) m · D^(a + E)` and the
  scaled wave vector `h⁻¹κ` is at most `terminalLabelTimeSeminormCost C (q + 1) m · D^E λ^(3/2)`
  in the unweighted `J_{q+1}`, and the residual of the parent along the flow is at most
  `terminalLabelTimeSeminormCost C q m · D^E λ^(-5/2)` in the unweighted `J_q`. Here
  `D = λ_{j+1}⁹` and `λ = λ_{j+2}`.

## Relations

The passage from the pointwise bounds `TorusEuler.TerminalMixedJetBound` to the norms of profiles
is `TorusEuler.HierarchyTwistedProfile.unweighted_timeJetSeminorm_le_of_labelMixedJetBound`
(`Euler.Torus.Terminal.CoefficientTimeNorms`), and the cases of the wave vector and of the
residual are
`TorusEuler.HierarchyTwistedProfile.scaledPhaseCoefficientProfile_unweighted_timeJetSeminorm_le`
and `TorusEuler.InductiveEulerStage.OnSlab.residualProfile_unweighted_timeJetSeminorm_le` of the
same module. The profiles are `TorusEuler.HierarchyTwistedProfile.scaledCoframeRowProfile`
(`Euler.Torus.Hierarchy.TwistedSlowSourceBounds`) and
`TorusEuler.HierarchyTwistedProfile.scaledPhaseCoefficientProfile`
(`Euler.Torus.Hierarchy.TwistedFastSourceBounds`). The hypothesis is
`TorusEuler.ScheduledEulerConstruction.ScheduledParentCoefficientTimeBounds`. The three bounds
are the first hypotheses of
`TorusEuler.ScheduledEulerConstruction.scheduledMixedProfileBounds_of_rows`, and
`TorusEuler.ScheduledEulerConstruction.exists_scheduledProfileBounds` supplies them from here.

## What stays open

The bounds for the coefficients of the parent are a hypothesis, proved in
`Euler.Torus.Terminal.ScheduledParentCoefficients` from the time bounds of the parent. The
products themselves are not estimated here: the bounds for the sources of each level in the time
norms are in `Euler.Torus.Terminal.HierarchySourceTime`. The residual is bounded through the time
order `q` only, which is all that the mean solve needs.
-/

@[expose] public section

open ContinuousLinearMap Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler.HierarchyTwistedProfile

noncomputable section

variable {T : ℝ} {k : Vec3}

set_option maxHeartbeats 1400000 in
/-- A scaled row of the inverse coframe has the same derivative slope as
the coframe, with the expected single inverse label width.

Let `G` be a matrix profile on a slab of length `0 < T ≤ 1` whose value at each time `t`, label
`a` and phase is `f t a`, where `f` is smooth on the closed slab and satisfies
`TerminalMixedJetBound 0 T q p D A C f`: its label derivatives of order `m` of its time derivatives
of order at most `q` are at most `C m · A · D^(p m)`. If `0 ≤ ℓ`, `0 ≤ D`, `0 ≤ A`, the constants
`C m` are nonnegative and `ℓ D^p ≤ 1`, then for every order `n` and every `i` the unweighted norm
`J_q` of order `n` of the profile `ℓ⁻¹ (G ·)_i` is at most
`terminalLabelTimeSeminormCost C q n · ℓ⁻¹ A`.

This gives the coefficient of a label derivative in the sources of the expansion, with the
inverse Jacobian of the flow of the parent as `G`. The proof moves the linear map
`B ↦ ℓ⁻¹ (B ·)_i`, of norm at most `ℓ⁻¹`, through the pointwise bounds and applies the passage
from pointwise bounds to norms of profiles. -/
theorem scaledCoframeRowProfile_unweighted_timeJetSeminorm_le
    {f : ℝ → Vec3 → Vec3 →L[ℝ] Vec3} {ell h D A : ℝ}
    {q p : ℕ} {C : ℕ → ℝ} (hT : 0 < T) (hT₁ : T ≤ 1)
    (hell : 0 ≤ ell) (hD : 0 ≤ D) (hA : 0 ≤ A) (hScale : ell * D ^ p ≤ 1)
    (G : HierarchyTwistedProfile T k (Vec3 →L[ℝ] Vec3))
    (hVal : ∀ x ∈ hierarchyProfileSlab T, G.val.val.val x = f x.1 x.2.1)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hRaw : TerminalMixedJetBound 0 T q p D A C f)
    (hC : ∀ n, 0 ≤ C n) (n : ℕ) (i : Fin 3) :
    timeJetSeminorm hT q (unweightedSeminorm False ell h n hT) (scaledCoframeRowProfile ell G i) ≤
      terminalLabelTimeSeminormCost C q n * (ell⁻¹ * A) := by
  let Q : Vec3 →L[ℝ] ℝ := EuclideanSpace.proj i
  let L : (Vec3 →L[ℝ] Vec3) →L[ℝ] (Vec3 →L[ℝ] ℝ) := ell⁻¹ • compL ℝ Vec3 Vec3 ℝ Q
  have hInv : 0 ≤ ell⁻¹ := inv_nonneg.mpr hell
  have hQ : ‖Q‖ ≤ 1 := Q.opNorm_le_bound zero_le_one fun y => by
    change ‖y i‖ ≤ 1 * ‖y‖
    rw [one_mul]
    exact PiLp.norm_apply_le y i
  have hL : ‖L‖ ≤ ell⁻¹ := L.opNorm_le_bound hInv fun B => by
    change ‖ell⁻¹ • Q.comp B‖ ≤ ell⁻¹ * ‖B‖
    rw [norm_smul, Real.norm_of_nonneg hInv]
    apply mul_le_mul_of_nonneg_left _ hInv
    calc
      _ ≤ ‖Q‖ * ‖B‖ := Q.opNorm_comp_le B
      _ ≤ 1 * ‖B‖ := mul_le_mul_of_nonneg_right hQ (norm_nonneg B)
      _ = _ := one_mul _
  let g (t : ℝ) (x : Vec3) := L (f t x)
  have hg : TerminalMixedJetBound 0 T q p D (ell⁻¹ * A) C g := by
    have h := hRaw.apply_clm hT hf L
    intro j hj m t ht x
    refine (h j hj m t ht x).trans ?_
    calc
      _ ≤ (ell⁻¹ * C m) * A * D ^ (p * m) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL (hC m)) hA)
          (pow_nonneg hD _)
      _ = _ := by ring
  have hRow (z : HierarchyProfilePoint) (hz : z ∈ hierarchyProfileSlab T) :
      (scaledCoframeRowProfile ell G i).val.val.val z = g z.1 z.2.1 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [scaledCoframeRowProfile_apply ell G i hz, hVal z hz]
    rfl
  exact unweighted_timeJetSeminorm_le_of_labelMixedJetBound hT hT₁ hell hD
    (mul_nonneg hInv hA) hScale _ hRow hg hC n

end

end TorusEuler.HierarchyTwistedProfile

namespace TorusEuler.ScheduledEulerConstruction

open HierarchyTwistedProfile

noncomputable section

variable {P : InductiveEulerParameters} (c : ScheduledEulerConstruction P) (j q E : ℕ)

set_option maxHeartbeats 2500000 in
/-- The selected actual stage supplies the slow row, fast phase coefficient
and transported old residual used in the mixed hierarchy. The old residual
only uses time orders through `q`.

Let `c` be a scheduled construction with radius exponent `a ≥ 16` and let step `j` satisfy
`ScheduledParentCoefficientTimeBounds j q E C` with nonnegative constants `C`. Write `D = λ_{j+1}⁹`
and `λ = λ_{j+2}`, and let `ℓ` and `h` be the label length and the phase length of the step. Then
at every order `m`, in the unweighted norms of the auxiliary note: the three rows of the inverse
Jacobian of the flow of the parent divided by `ℓ` are at most
`terminalLabelTimeSeminormCost C (q + 1) m · D^(a + E)` in `J_{q+1}`, the wave vector divided by
`h` is at most `terminalLabelTimeSeminormCost C (q + 1) m · D^E · λ^(3/2)` in `J_{q+1}`, and the
residual of the parent along the flow is at most
`terminalLabelTimeSeminormCost C q m · D^E · λ^(-5/2)` in `J_q`.

These are the bounds for the coefficients of the quadratic sources and for the residual that the
induction over the levels takes as hypotheses (`scheduledMixedProfileBounds_of_rows`). The proof
identifies each profile with a field along the flow of the parent, takes its pointwise bounds
from the hypothesis and passes to the norms; `ℓ⁻¹ = D^a` gives the first exponent. -/
theorem scheduledTimeSourceCoefficientBounds {C : ℕ → ℝ} (hC : ∀ m, 0 ≤ C m)
    (hRadius : 16 ≤ c.radiusExponent) (raw : c.ScheduledParentCoefficientTimeBounds j q E C) :
    let d := (c.selectedStep j).selected
    let D := P.frequency (j + 1) ^ (9 : ℕ)
    let freq := P.frequency (j + 2)
    let U : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E],
      ℕ → ℕ → Seminorm ℝ (HierarchyTwistedProfile (c.construction.slab (j+2)) d.carrier E) :=
      fun r n => timeJetSeminorm d.time_pos r (unweightedSeminorm False d.radius d.width n d.time_pos)
    ∀ m, (∀ i : Fin 3, U (q+1) m (scaledCoframeRowProfile d.radius d.parent.geometry.inverse i) ≤
        terminalLabelTimeSeminormCost C (q+1) m * D ^ (c.radiusExponent + E)) ∧
      U (q+1) m (scaledPhaseCoefficientProfile d.width d.parent.geometry.covector) ≤
        terminalLabelTimeSeminormCost C (q+1) m * D ^ E * freq ^ (3 / 2 : ℝ) ∧
      U q m d.approximation.parentResidual ≤
        terminalLabelTimeSeminormCost C q m * D ^ E * freq ^ (-5 / 2 : ℝ) := by
  intro d D freq U m
  let tip := c.construction.tip j
  let geom := d.parent.geometry
  have hD : 1 ≤ D := one_le_two.trans d.parent_scale_ge_two
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hf : 0 < freq := zero_lt_one.trans_le d.child_frequency_ge_one
  have hS : d.radius * D ^ (16 : ℕ) ≤ 1 := d.radius_mul_parent_power hRadius
  have hell : 0 ≤ d.radius := d.regularity.envelope_pos.le
  have hA : 0 ≤ D ^ E := pow_nonneg hD₀ _
  have hUf (t : ℝ) (_ : t ∈ Icc 0 (c.construction.slab (j+2))) :
      SpatiallyPeriodic (tip.parent.velocity t) := tip.parent.periodic_velocity t
  let f (t : ℝ) (x : Vec3) := fderiv ℝ (tip.parent.flow t 0) (tip.parent.flow 0 t x)
  have hF : ContDiffOn ℝ ∞ (Function.uncurry f)
      (Icc 0 (c.construction.slab (j+2)) ×ˢ (univ : Set Vec3)) :=
    d.parent.deformationOn.flow.contDiffOn_inverseLabelDerivative d.time_pos d.parent.smooth_velocity hUf
  have hG (x : HierarchyProfilePoint) (hx : x ∈ hierarchyProfileSlab (c.construction.slab (j+2))) :
      geom.inverse.val.val.val x = f x.1 x.2.1 := geom.inverse_value x hx
  constructor
  -- the three scaled rows of the inverse Jacobian; `ℓ⁻¹` is the power `D ^ a`
  · intro i
    have h := scaledCoframeRowProfile_unweighted_timeJetSeminorm_le (h := d.width) d.time_pos d.time_le_one
      hell hD₀ hA hS geom.inverse hG hF raw.inverse hC m i
    have hradius : d.radius⁻¹ = D ^ c.radiusExponent := d.radius_inv
    rw [hradius, ← pow_add] at h
    exact h
  constructor
  -- the scaled wave vector
  · let κ₀ (t : ℝ) (x : Vec3) := labelWaveVector tip.parent.flow 0 x d.carrier t
    have hκ (x : HierarchyProfilePoint) (hx : x ∈ hierarchyProfileSlab (c.construction.slab (j+2))) :
        geom.covector.val.val.val x = κ₀ x.1 x.2.1 := geom.covector_value x hx
    exact scaledPhaseCoefficientProfile_unweighted_timeJetSeminorm_le d.time_pos d.time_le_one
      hell hD₀ hA hS hf rfl geom.covector hκ raw.covector hC m
  -- the residual of the parent along the flow, which is the residual profile of the expansion
  · have hResEq : d.approximation.parentResidual = d.parent.residualProfile := by
      apply HierarchyTwistedProfile.ext
      intro x hx
      rw [d.approximation.parentResidual_value x hx, d.parent.residualProfile_value x hx,
        d.parent.momentum_same x.1 hx.1]
    rw [hResEq]
    have h := d.parent.residualProfile_unweighted_timeJetSeminorm_le (h := d.width) d.time_le_one hell hD₀
      (mul_nonneg hA (Real.rpow_nonneg hf.le _)) hS raw.residual hC m
    rw [show (-(5 / 2 : ℝ)) = (-5 / 2 : ℝ) by ring] at h
    rw [mul_assoc]
    exact h

end

end TorusEuler.ScheduledEulerConstruction
