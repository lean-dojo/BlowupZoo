/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PhysicalGrowthPropagator.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Amplification.PhysicalAmplificationCrossing

/-!
# No transverse amplitude outgrows the growing wave

Every solution `b` of the amplitude equation that is perpendicular to the wave vector satisfies
`|b(v)|/|a(v)| ≤ 252 e S |b(u)|/|a(u)|` for `u ≤ v`, where `a` is the growing wave.
`TorusEuler.MovingWaveVector.AmplificationWindow.exists_growth_bound_threshold` proves this on a
window with `C₀ T^C₀ δ ≤ ε`, for `C₀ ≥ N` with a threshold `N ≥ 240`.
`TorusEuler.MovingWaveVector.PhysicalAmplification.exists_physical_growth_bound_threshold` is the
same bound in the time `t` for the wave of a `GrowingCrossing` record, and
`Euler.Torus.Amplification.LocalizedAmplitudeComparison` uses it. The plane
`TorusEuler.transversePlane` of the vectors perpendicular to `k` is used in 9 other modules.

## Motivation

Can another solution of the amplitude equation grow faster than the wave that the construction
launches? The corrections of Section 5 of the paper solve the same equation with a force, so
their size depends on the answer. Lemma 2.5 gives it: the map `Φ(τ₂, τ₁)` that carries every
amplitude vector from `τ₁` to `τ₂ ≥ τ₁` maps the plane perpendicular to `k(τ₁)` onto the plane
perpendicular to `k(τ₂)`, and `‖Φ(τ₂, τ₁)‖ ≤ C S |𝐚(τ₂)|/|𝐚(τ₁)|` for the growing wave `𝐚`.
Section 6.2 restates the bound as the first inequality of (6.7), which is the first of the two
conditions (5.5) of a step. This module proves the arbitrary-start central growth bound in
Lemma 2.5 and §6, with `C = 252 e`: on the normalized window, and in physical time for the
growing wave that a later step selects together with its crossing.

## The idea

In the coordinates `(U, V)` the amplitude equation is the reference system (2.6) plus the error
`𝓔` of Lemma 2.3. In the variables `h = V/v_g` and `l = (U - Y V)/(s v_g)` the reference system
is triangular, and its propagator has norm at most `2` from every starting time, by (2.8). The
error enters through the integral `D` of `(1 + |Y|)² ‖𝓔‖ / s` over the interval, which is at
most `4 T³ sup ‖𝓔‖`. Under the smallness condition (2.5) this is at most `1/4`, so the error
multiplies the bound by `e^(2D) ≤ 2`. Going from `(h, l)` back to the vector costs the factor
`S`, since the component of an amplitude along `E₁` is `-U/S`. This gives
`|b(v)| ≤ 126 S e^(2D) (v_g(v)/v_g(u)) |b(u)|` for every transverse solution `b` and `u ≤ v`.
The growing wave stays within the factors `e^(±ε)` of `v_g`, by (2.9), so
`v_g(v)/v_g(u) ≤ e |𝐚(v)|/|𝐚(u)|`. A positive multiple of the growing wave has the same ratio.
No exponential of the length `T` of the window appears.

## Main results

* **definition** `TorusEuler.transversePlane`: the plane of the vectors perpendicular to a wave
  vector `k`, as a subspace.
* **all** `TorusEuler.exists_affineWave_transverse_equiv_Icc`: for every continuous path of
  operators `D` on `[l, r]` in a real Hilbert space and every nonvanishing solution `k` of
  `k' = -Dᵀ k` there, the transport of amplitudes from a time `s` to a time `t` of `[l, r]` is a
  continuous linear bijection of the plane perpendicular to `k(s)` onto the plane perpendicular to
  `k(t)`, with a continuous inverse.
* **family** `TorusEuler.MovingWaveVector.AmplificationWindow.exists_growth_bound_threshold`: there
  is an absolute `N ≥ 240` such that, for every natural number `C₀ ≥ N` and every window with
  `C₀ T^C₀ δ ≤ ε`: if `k` starts at `scale E₃` with `scale ≠ 0`, the amplitude vector `𝐚` starts at
  `c (-E₁/S + E₂)` with `c > 0` and does not vanish, and `b` is any solution of the amplitude
  equation perpendicular to `k` on `[0, T]`, then `|b(v)|/|𝐚(v)| ≤ 252 e S |b(u)|/|𝐚(u)|` for
  `0 ≤ u ≤ v ≤ T`.
* **family**
  `TorusEuler.MovingWaveVector.PhysicalAmplification.exists_physical_growth_bound_threshold`: there
  is an absolute `N ≥ 240` such that, for every `C₀ ≥ N`, all data `w` with `C₀ ε ≤ 1` and
  `C₀ T^C₀ δ ≤ ε`, `T ≥ 2`, `scale ≠ 0`, and every record
  `TorusEuler.MovingWaveVector.PhysicalAmplification.GrowingCrossing` of `w`: every solution `b` of
  the amplitude equation over the gradient of `w` on the slab `[t₀, t₀ + T/r]` that is perpendicular
  to the wave vector of the record satisfies `|b(v)|/|𝐚(v)| ≤ 252 e S |b(u)|/|𝐚(u)|` for `u ≤ v` in
  the slab, where `𝐚` is the amplitude of the record.
* **lemma** `TorusEuler.ReferenceAmplitude.exp_integrated_growing_error_Icc_le`: for `η = C T^p δ`
  with `64 C T^(p+3) δ + 40 T⁴ δ ≤ ε ≤ 1/2`, `T ≥ 2` and a continuous `Y` with `|Y| ≤ 1`, the
  integral `D` of `(1 + |Y|)² η / s` over any interval `[a, t]` of `[0, T]` satisfies `e^(2D) ≤ 2`.

## Relations

The normalized bound combines `TorusEuler.ReferenceComparison.norm_movingAmplitude_le_from`
(`Euler.Torus.Amplification.GrowingAmplitudePropagator`), which is the estimate with the factor
`126 S e^(2D)`, with `TorusEuler.MovingWaveVector.AmplificationWindow.matrixError_polynomial_bound`
and `TorusEuler.MovingWaveVector.AmplificationWindow.raw_amplitude_equations`
(`Euler.Torus.Amplification.Assembly`),
`TorusEuler.ReferenceAmplitude.log_growing_physical_norm_of_raw_matrix` and
`TorusEuler.ReferenceAmplitude.integrated_growing_error_le`
(`Euler.Torus.Amplification.GrowingAmplitudeBudget`), which give (2.9) and the bound for `D`, and
`TorusEuler.ReferenceRiccati.riccati_abs_le_one`. The physical bound is the normalized one after the
change of clock of `Euler.Torus.Amplification.TimeRescaling`. The transport of the transverse plane
uses `TorusEuler.linearODE_exists_Icc_of_mem` and `TorusEuler.linearODE_unique_of_mem` (folder
`Affine`).

`TorusEuler.MovingWaveVector.PhysicalAmplification.exists_localized_center_estimates_threshold`
(`Euler.Torus.Amplification.LocalizedAmplitudeComparison`) joins
`TorusEuler.MovingWaveVector.PhysicalAmplification.exists_physical_growth_bound_threshold` with the
lower bound for the first coupling, and
`TorusEuler.LocalizedAmplitude.exists_laterWave_centerWaveOn_threshold`
(`Euler.Torus.Amplification.LocalizedSeed`) states the result as the two conditions (5.5), for every
`𝖣` that bounds `252 e S` and `2/(νε)`. `TorusEuler.PaperAffine.finiteComparison`
(`Euler.Torus.Paper.AffineStatements`) uses
`TorusEuler.MovingWaveVector.AmplificationWindow.exists_growth_bound_threshold` and
`TorusEuler.exists_affineWave_transverse_equiv_Icc` for Lemma 2.5 in the form of the paper.
`TorusEuler.transversePlane` is the space in which the folder `Hierarchy` solves the transverse
equation.

## What stays open

The threshold `N` is not computed, and the constant `252 e` is not optimized. The bound is for
`u ≤ v` only: it controls growth forward in time. The window, or the data in physical time, and the
smallness condition are hypotheses. The second condition of (5.5), `ν₊ ≥ νε/2`, is not proved here;
it is the field `first_coupling_lower` of
`TorusEuler.MovingWaveVector.PhysicalAmplification.GrowingCrossing`.
-/

@[expose] public section

open Set MeasureTheory
open scoped InnerProductSpace

namespace TorusEuler

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The real linear plane transverse to a wave vector: the subspace of the vectors `v` with
`k·v = 0`. The amplitude vectors of a wave with the wave vector `k` lie in it, and the
transverse equation of Section 5.4 of the paper is solved in it. -/
noncomputable def transversePlane (k : E) : Submodule ℝ E := (innerSL ℝ k).ker

/-- A vector lies in the transverse plane of `k` exactly when it is perpendicular to `k`. -/
@[simp] theorem mem_transversePlane {k v : E} :
    v ∈ transversePlane k ↔ ⟪k, v⟫_ℝ = 0 := Iff.rfl

private theorem affineWave_perp_of_mem_Icc [CompleteSpace E] {D : ℝ → E →L[ℝ] E} {k b : ℝ → E}
    {l r s : ℝ} (hs : s ∈ Icc l r)
    (hk₀ : ∀ q ∈ Icc l r, k q ≠ 0)
    (hk : ∀ q ∈ Icc l r, HasDerivWithinAt k (-((D q).adjoint (k q))) (Icc l r) q)
    (hb : ∀ q ∈ Icc l r, HasDerivWithinAt b
      (affineWaveAmplitudeOperator (D q) (k q) (b q)) (Icc l r) q)
    (hinit : ⟪k s, b s⟫_ℝ = 0) :
    ∀ q ∈ Icc l r, ⟪k q, b q⟫_ℝ = 0 := by
  have hd (q : ℝ) (hq : q ∈ Icc l r) :
      HasDerivWithinAt (fun u => ⟪k u, b u⟫_ℝ) 0 (Icc l r) q :=
    hasDerivWithinAt_affineWavePairing_zero (hk₀ q hq) (hk q hq)
      (by simpa only [affineWaveAmplitudeOperator_apply] using hb q hq)
  exact linearODE_unique_of_mem (A := fun _ => 0) ordConnected_Icc hs continuousOn_const
    (by simpa only [zero_apply] using hd)
    (fun q _ => by simpa only [zero_apply] using hasDerivWithinAt_const q (Icc l r) (0 : ℝ)) hinit

/-- On a closed slab, affine amplitude transport is a continuous linear equivalence
from the initial transverse plane onto the final transverse plane. Precisely: let `D` be a
continuous path of operators on `[l, r]` in a real Hilbert space, let `k` solve `k' = -Dᵀ k`
on `[l, r]` without vanishing, and let `s` and `t` be times of `[l, r]`. Then there is a
continuous linear bijection `Φ`, with continuous inverse, of the plane perpendicular to `k s`
onto the plane perpendicular to `k t`, such that every `v` of the first plane is the value at
`s` of a solution `b` of the amplitude equation that is perpendicular to `k` on `[l, r]` and has
`b t = Φ v`. This is the map `Φ(τ₂, τ₁)` of Lemma 2.5 and its first property. The proof takes
the fundamental solutions of the linear amplitude equation normalized at `s` and at `t`, shows
that they preserve perpendicularity to `k`, and identifies them as inverse to each other by
uniqueness. -/
theorem exists_affineWave_transverse_equiv_Icc [CompleteSpace E] {D : ℝ → E →L[ℝ] E} {k : ℝ → E}
    {l r s t : ℝ} (hs : s ∈ Icc l r) (ht : t ∈ Icc l r) (hD : ContinuousOn D (Icc l r))
    (hk₀ : ∀ q ∈ Icc l r, k q ≠ 0)
    (hk : ∀ q ∈ Icc l r, HasDerivWithinAt k (-((D q).adjoint (k q))) (Icc l r) q) :
    ∃ Φ : transversePlane (k s) ≃L[ℝ] transversePlane (k t),
      ∀ v : transversePlane (k s), ∃ b : ℝ → E,
        b s = (v : E) ∧ b t = (Φ v : E) ∧
        (∀ q ∈ Icc l r, HasDerivWithinAt b
          (affineWaveAmplitudeOperator (D q) (k q) (b q)) (Icc l r) q) ∧
        ∀ q ∈ Icc l r, ⟪k q, b q⟫_ℝ = 0 := by
  let A (q : ℝ) := affineWaveAmplitudeOperator (D q) (k q)
  have hA : ContinuousOn A (Icc l r) :=
    continuousOn_affineWaveAmplitudeOperator hD (HasDerivWithinAt.continuousOn hk) hk₀
  -- a fundamental solution of the amplitude equation, normalized at any time of the slab
  have hFundamental (u : ℝ) (hu : u ∈ Icc l r) :
      ∃ F : ℝ → E →L[ℝ] E, F u = ContinuousLinearMap.id ℝ E ∧
        ∀ q ∈ Icc l r, HasDerivWithinAt F ((A q).comp (F q)) (Icc l r) q := by
    obtain ⟨F, hFu, hF⟩ := linearODE_exists_Icc_of_mem hu
      ((ContinuousLinearMap.compL ℝ E E E).continuous.comp_continuousOn hA)
      (ContinuousLinearMap.id ℝ E)
    exact ⟨F, hFu, fun q hq => by
      simpa only [Function.comp_apply, ContinuousLinearMap.compL_apply] using hF q hq⟩
  obtain ⟨F, hFs, hF⟩ := hFundamental s hs
  obtain ⟨G, hGt, hG⟩ := hFundamental t ht
  have hEvaluate (P : ℝ → E →L[ℝ] E)
      (hP : ∀ q ∈ Icc l r, HasDerivWithinAt P ((A q).comp (P q)) (Icc l r) q)
      (v : E) (q : ℝ) (hq : q ∈ Icc l r) :
      HasDerivWithinAt (fun u => P u v) (A q (P q v)) (Icc l r) q := by
    simpa only [ContinuousLinearMap.comp_apply, map_zero, add_zero] using
      (hP q hq).clm_apply (hasDerivWithinAt_const q (Icc l r) v)
  -- solutions that start perpendicular to the wave vector stay perpendicular to it
  have hFperp (v : E) (hv : v ∈ transversePlane (k s)) (q : ℝ) (hq : q ∈ Icc l r) :
      F q v ∈ transversePlane (k q) := by
    rw [mem_transversePlane] at hv ⊢
    exact affineWave_perp_of_mem_Icc hs hk₀ hk (hEvaluate F hF v)
      (by simpa only [hFs, ContinuousLinearMap.id_apply] using hv) q hq
  have hGperp (v : E) (hv : v ∈ transversePlane (k t)) :
      G s v ∈ transversePlane (k s) := by
    rw [mem_transversePlane] at hv ⊢
    exact affineWave_perp_of_mem_Icc ht hk₀ hk (hEvaluate G hG v)
      (by simpa only [hGt, ContinuousLinearMap.id_apply] using hv) s hs
  -- the transport from `s` to `t` and the transport back, between the two transverse planes
  let f := (F t).restrict fun v hv => hFperp v hv t ht
  let g := (G s).restrict hGperp
  -- by uniqueness for linear equations they are inverse to each other
  have hLeft : Function.LeftInverse g f := by
    intro v
    apply Subtype.ext
    change G s (F t v) = (v : E)
    have h := linearODE_unique_of_mem ordConnected_Icc ht hA
      (hEvaluate G hG (F t v)) (hEvaluate F hF (v : E))
      (by rw [hGt, ContinuousLinearMap.id_apply]) hs
    simpa only [hFs, ContinuousLinearMap.id_apply] using h
  have hRight : Function.RightInverse g f := by
    intro v
    apply Subtype.ext
    change F t (G s v) = (v : E)
    have h := linearODE_unique_of_mem ordConnected_Icc hs hA
      (hEvaluate F hF (G s v)) (hEvaluate G hG (v : E))
      (by rw [hFs, ContinuousLinearMap.id_apply]) ht
    simpa only [hGt, ContinuousLinearMap.id_apply] using h
  refine ⟨ContinuousLinearEquiv.ofContinuousLinearMap f g (ContinuousLinearMap.ext hRight)
    (ContinuousLinearMap.ext hLeft), fun v =>
    ⟨fun q => F q v, by simp only [hFs, ContinuousLinearMap.id_apply], rfl,
      hEvaluate F hF (v : E), ?_⟩⟩
  exact fun q hq => mem_transversePlane.mp (hFperp v v.property q hq)

end TorusEuler

namespace TorusEuler.ReferenceAmplitude

open ReferenceRiccati (s s_pos hasDerivAt_s)

/-- The normalized error budget on a forward subinterval is bounded by the budget
from time zero up to the same endpoint. -/
theorem integrated_growing_error_Icc_le {ε T a t η : ℝ} {Y : ℝ → ℝ}
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hT : 2 ≤ T)
    (ha : a ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hat : a ≤ t) (hη : 0 ≤ η)
    (hYc : ContinuousOn Y (Icc 0 T)) (hYb : ∀ r ∈ Icc 0 T, |Y r| ≤ 1) :
    let D := ∫ r in a..t, ((1 + |Y r|) ^ 2 / s ε r) * η
    0 ≤ D ∧ D ≤ 4 * T ^ 3 * η := by
  let ω (r : ℝ) := ((1 + |Y r|) ^ 2 / s ε r) * η
  change 0 ≤ (∫ r in a..t, ω r) ∧ (∫ r in a..t, ω r) ≤ _
  have hω₀ (r : ℝ) : 0 ≤ ω r :=
    mul_nonneg (div_nonneg (sq_nonneg _) (s_pos ε r).le) hη
  have hs : Continuous (s ε) :=
    continuous_iff_continuousAt.2 fun r => (hasDerivAt_s ε r).continuousAt
  have hω : ContinuousOn ω (Icc 0 T) :=
    ((((continuousOn_const.add hYc.abs).pow 2).div hs.continuousOn
      (fun r _ => (s_pos ε r).ne')).mul continuousOn_const)
  have hprefix₀ : 0 ≤ (∫ r in 0..a, ω r) :=
    intervalIntegral.integral_nonneg_of_forall ha.1 hω₀
  have hsplit : (∫ r in 0..a, ω r) + (∫ r in a..t, ω r) = ∫ r in 0..t, ω r :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hω.mono (Icc_subset_Icc_right ha.2)).intervalIntegrable_of_Icc ha.1)
      ((hω.mono (Icc_subset_Icc ha.1 ht.2)).intervalIntegrable_of_Icc hat)
  have hprefix := (integrated_growing_error_le hε hε₁ hT ht hη hYc hYb).2
  change (∫ r in 0..t, ω r) ≤ _ at hprefix
  rw [← hsplit] at hprefix
  exact ⟨intervalIntegral.integral_nonneg_of_forall hat hω₀, by linarith only [hprefix₀, hprefix]⟩

/-- The polynomial smallness budget bounds the arbitrary-start exponential
amplification factor uniformly on the normalized slab. Precisely: let `0 ≤ ε ≤ 1/2`, `T ≥ 2`,
`C ≥ 0`, `δ ≥ 0` and `64 * C * T ^ (p + 3) * δ + 40 * T ^ 4 * δ ≤ ε`, and let `Y` be continuous
on `[0, T]` with `|Y| ≤ 1`. For `a ≤ t` in `[0, T]` let `D` be the integral over `[a, t]` of
`(1 + |Y|)² / s` times `η = C * T ^ p * δ`. Then `exp (2 * D) ≤ 2`. Here `η` is the bound for
the error matrix of Lemma 2.3, and `exp (2 * D)` is the factor by which the error can enlarge
the propagator of the reference system. The proof bounds `D` by `4 T³ η ≤ 1/4`. -/
theorem exp_integrated_growing_error_Icc_le {ε T a t C δ : ℝ} {Y : ℝ → ℝ} {p : ℕ}
    (hε : 0 ≤ ε) (hε₁ : ε ≤ 1 / 2) (hT : 2 ≤ T)
    (ha : a ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hat : a ≤ t) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hsmall : 64 * C * T ^ (p + 3) * δ + 40 * T ^ 4 * δ ≤ ε)
    (hYc : ContinuousOn Y (Icc 0 T)) (hYb : ∀ r ∈ Icc 0 T, |Y r| ≤ 1) :
    let η := C * T ^ p * δ
    let D := ∫ r in a..t, ((1 + |Y r|) ^ 2 / s ε r) * η
    Real.exp (2 * D) ≤ 2 := by
  let η := C * T ^ p * δ
  let D := ∫ r in a..t, ((1 + |Y r|) ^ 2 / s ε r) * η
  have hT₀ : 0 ≤ T := by linarith
  have hη : 0 ≤ η := by unfold η; positivity
  obtain ⟨hD₀, hbudgetRaw⟩ := integrated_growing_error_Icc_le hε (hε₁.trans (by norm_num))
    hT ha ht hat hη hYc hYb
  change 0 ≤ D at hD₀
  change D ≤ 4 * T ^ 3 * η at hbudgetRaw
  have hbudget : D ≤ 4 * C * T ^ (p + 3) * δ := by
    convert hbudgetRaw using 1
    rw [pow_add]
    unfold η
    ring
  have hD : D ≤ 1 / 4 := by
    nlinarith only [hbudget, hsmall, hε₁, show 0 ≤ 40 * T ^ 4 * δ by positivity]
  have hexp := Real.abs_exp_sub_one_le (x := 2 * D)
    (by rw [abs_of_nonneg (by positivity)]; linarith)
  change Real.exp (2 * D) ≤ 2
  rw [abs_of_nonneg (by positivity : 0 ≤ 2 * D)] at hexp
  linarith [(abs_le.mp hexp).2]

end TorusEuler.ReferenceAmplitude

namespace TorusEuler.MovingWaveVector.AmplificationWindow

open MovingAmplitude ReferenceAmplitude ReferenceComparison ReferencePropagator
open ReferenceRiccati (rhs s referenceV referenceV_pos)

private theorem window_sq_le_shear {T ε S δ : ℝ} (w : AmplificationWindow T ε S δ) :
    T ^ 2 ≤ S := by
  have hT : 1 ≤ T := by linarith [w.timeLower]
  have hS : 0 < S := by linarith [w.shearLower]
  have hpow : T ^ 2 ≤ T ^ 6 := pow_le_pow_right₀ hT (by decide)
  have hδ : 0 ≤ δ := w.errorNonnegative
  have hnum : 2 * δ * T ^ 2 ≤ 1 := by
    nlinarith only [w.smallness, mul_le_mul_of_nonneg_left hpow hδ,
      show 0 ≤ δ * T ^ 6 by positivity]
  have hInv : T ^ 2 * S⁻¹ ≤ 1 :=
    (mul_le_mul_of_nonneg_left w.inverseShear (sq_nonneg T)).trans (by nlinarith only [hnum])
  rw [← div_eq_mul_inv] at hInv
  exact (div_le_one₀ hS).mp hInv

private theorem referenceV_ratio_le {ε u v : ℝ} {Y : ℝ → ℝ} {a : ℝ → Space}
    (hε : 2 * ε ≤ 1) (hu : 0 < ‖a u‖)
    (hlo : Real.exp (-ε) * referenceV Y v ≤ ‖a v‖)
    (hhi : ‖a u‖ ≤ Real.exp ε * referenceV Y u) :
    referenceV Y v / referenceV Y u ≤ Real.exp 1 * (‖a v‖ / ‖a u‖) := by
  have hgv : referenceV Y v ≤ Real.exp ε * ‖a v‖ := by
    have h := mul_le_mul_of_nonneg_left hlo (Real.exp_pos ε).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h
  rw [← mul_div_assoc, div_le_div_iff₀ (referenceV_pos Y u) hu]
  calc
    _ ≤ (Real.exp ε * ‖a v‖) * (Real.exp ε * referenceV Y u) :=
      mul_le_mul hgv hhi (norm_nonneg _) (by positivity)
    _ = Real.exp (ε + ε) * ‖a v‖ * referenceV Y u := by rw [Real.exp_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hε]))
        (norm_nonneg _)) (referenceV_pos Y u).le

/-- On the actual normalized affine system, every transverse solution is
bounded in norm relative to the growing solution, including for an
arbitrary initial time in the closed slab. The growing seed may already
have been rescaled by a positive constant. Precisely: there is an absolute natural number
`N ≥ 240` such that for every `C₀ ≥ N` and every window with `C₀ T^C₀ δ ≤ ε` the following
holds. Let `k` solve the wave vector equation over the gradient of the window from
`k 0 = scale • E₃`, `scale ≠ 0`; let `a` solve the amplitude equation from
`a 0 = c • (-E₁/S + E₂)`, `c > 0`, nonzero and perpendicular to `k`; let `b` be any solution of
the amplitude equation that is perpendicular to `k` on `[0, T]`; and let `Y` solve the Riccati
equation (2.7) from `Y 0 = 1`. Then `‖b v‖ / ‖a v‖ ≤ 252 e S ‖b u‖ / ‖a u‖` for
`0 ≤ u ≤ v ≤ T`. This is the bound for the map `Φ(τ₂, τ₁)` of Lemma 2.5, and the first of the
two conditions (5.5) rests on it. The proof writes `a` and `b` in the coordinates `(U, V)`,
applies `norm_movingAmplitude_le_from` to `b` and (2.9) to `a`, and bounds the factor of the
integrated error by two. -/
theorem exists_growth_bound_threshold :
    ∃ N : ℕ, 240 ≤ N ∧ ∀ {T ε S δ scale c : ℝ} {C₀ : ℕ}, N ≤ C₀ →
      ∀ (w : AmplificationWindow T ε S δ), scale ≠ 0 → 0 < c →
      (C₀ : ℝ) * T ^ C₀ * δ ≤ ε →
      ∀ {k a b : ℝ → Space} {Y : ℝ → ℝ},
        k 0 = scale • w.basis 0 2 →
        a 0 = c • ((-S⁻¹) • w.basis 0 0 + w.basis 0 1) →
        (∀ t ∈ Icc 0 T,
          HasDerivWithinAt k (-((w.gradient t).adjoint (k t))) (Icc 0 T) t) →
        (∀ t ∈ Icc 0 T,
          HasDerivWithinAt a (affineWaveAmplitudeOperator (w.gradient t) (k t) (a t)) (Icc 0 T) t) →
        (∀ t ∈ Icc 0 T,
          HasDerivWithinAt b (affineWaveAmplitudeOperator (w.gradient t) (k t) (b t)) (Icc 0 T) t) →
        (∀ t ∈ Icc 0 T, a t ≠ 0 ∧ ⟪k t, a t⟫_ℝ = 0) →
        (∀ t ∈ Icc 0 T, ⟪k t, b t⟫_ℝ = 0) →
        Y 0 = 1 → (∀ t ∈ Ici 0, HasDerivWithinAt Y (rhs ε t (Y t)) (Ici 0) t) →
        ∀ {u v : ℝ}, u ∈ Icc 0 T → v ∈ Icc u T →
          ‖b v‖ / ‖a v‖ ≤ 252 * Real.exp 1 * S * (‖b u‖ / ‖a u‖) := by
  -- the polynomial bound for the error matrix of Lemma 2.3 fixes the threshold `N`
  obtain ⟨C, hC, p, hmatrix⟩ := matrixError_polynomial_bound
  let L := 64 * C + 40
  let N := 240 + (p + 3) + Nat.ceil L
  refine ⟨N, by unfold N; omega, ?_⟩
  intro T ε S δ scale c C₀ hN w hscale hc hsmall k a b Y hk₀ ha₀ hk ha hb hA hB hY₀ hY u v hu hv
  have hC₀ : L ≤ (C₀ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show Nat.ceil L ≤ C₀ by unfold N at hN; omega))
  have hBudget := growing_budget_of_polynomial_smallness w.timeLower hC w.errorNonnegative
    (show p + 3 ≤ C₀ by unfold N at hN; omega) (show 4 ≤ C₀ by unfold N at hN; omega)
    hC₀ hsmall
  have hε₁ := w.ratioSmall.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hYb (t : ℝ) (ht : t ∈ Icc 0 T) : |Y t| ≤ 1 :=
    ReferenceRiccati.riccati_abs_le_one w.ratioPositive hε₁ hY₀ hY t ht.1
  have hYw (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt Y (rhs ε t (Y t)) (Icc 0 T) t :=
    (hY t ht.1).mono Icc_subset_Ici_self
  have ht₀ : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, by linarith [w.timeLower]⟩
  -- undo the rescaling: `A` starts in the growing direction, with `(U, V) = (1, 1)`
  let A (t : ℝ) := c⁻¹ • a t
  have hA₀ : A 0 = (-S⁻¹) • w.basis 0 0 + w.basis 0 1 := by
    change c⁻¹ • a 0 = _
    rw [ha₀, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  have hAder (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt A (affineWaveAmplitudeOperator (w.gradient t) (k t) (A t)) (Icc 0 T) t := by
    simpa only [A, map_smul] using (ha t ht).fun_const_smul c⁻¹
  have hAperp (t : ℝ) (ht : t ∈ Icc 0 T) : ⟪k t, A t⟫_ℝ = 0 := by
    change ⟪k t, c⁻¹ • a t⟫_ℝ = 0
    rw [real_inner_smul_right, (hA t ht).2, mul_zero]
  have hApos (t : ℝ) (ht : t ∈ Icc 0 T) : 0 < ‖A t‖ :=
    norm_pos_iff.mpr (smul_ne_zero (inv_ne_zero hc.ne') (hA t ht).1)
  obtain ⟨hU₀, hV₀⟩ := growing_components (w.orthonormal_basis ht₀)
    (by linarith [w.shearLower]) hA₀
  -- `A` and `b` solve the reference system plus the same error matrix
  have hAeq (t : ℝ) (ht : t ∈ Icc 0 T) :=
    w.raw_amplitude_equations hscale hk₀ hk hAder ht (hAperp t ht)
  have hBeq (t : ℝ) (ht : t ∈ Icc 0 T) :=
    w.raw_amplitude_equations hscale hk₀ hk hb ht (hB t ht)
  have hR := w.continuousOn_matrixError hscale hk₀ hk
  have hRη := hmatrix w hscale hk₀ hk
  -- the bound (2.9) for the growing wave
  have hlog (t : ℝ) (ht : t ∈ Icc 0 T) : |Real.log (‖A t‖ / referenceV Y t)| ≤ ε := by
    obtain ⟨hZ, _, hX, hQ, _⟩ := w.wave_geometry hscale hk₀ hk ht
    exact log_growing_physical_norm_of_raw_matrix w.ratioPositive hε₁ w.timeLower hC
      w.errorNonnegative hBudget w.shearLower w.inverseShear hscale hY₀ hYb hYw hR hRη
      hU₀ hV₀ (fun r hr => (hAeq r hr).1) (fun r hr => (hAeq r hr).2)
      ht (w.orthonormal_basis ht) (hAperp t ht) hX hQ hZ
  have hvT : v ∈ Icc 0 T := ⟨hu.1.trans hv.1, hv.2⟩
  have hsub : Icc u T ⊆ Icc 0 T := Icc_subset_Icc_left hu.1
  have hsub' : Icc u v ⊆ Icc 0 T := Icc_subset_Icc hu.1 hv.2
  have hTS := window_sq_le_shear w
  have hTpow : T ≤ T ^ 2 := by nlinarith [w.timeLower, sq_nonneg (T - 1)]
  -- the bounds for the wave vector on `[u, v]`
  have hGeom (r : ℝ) (hr : r ∈ Icc u v) :
      Orthonormal ℝ (w.basis r) ∧ ⟪k r, b r⟫_ℝ = 0 ∧
        |X w.basis k scale r| ≤ S ∧ |Q w.basis k scale S r| ≤ S ∧
        1 / 2 ≤ Z w.basis k scale r ∧ Z w.basis k scale r ≤ 3 / 2 ∧
        |Y r| ≤ 1 ∧ |X w.basis k scale r - ReferenceRiccati.x ε r| ≤ 1 / 2 := by
    have hrT := hsub' hr
    obtain ⟨hZ₀, hZ₁, hX, hQ, _⟩ := w.wave_geometry hscale hk₀ hk hrT
    obtain ⟨hclose, hsmall⟩ := w.wave_comparison hscale hk₀ hk hrT
    have hXclose : |X w.basis k scale r - ReferenceRiccati.x ε r| ≤ 1 / 2 := by
      linarith only [hclose, hsmall, abs_nonneg (Q w.basis k scale S r + ε * r),
        abs_nonneg (Z w.basis k scale r - 1)]
    exact ⟨w.orthonormal_basis hrT, hB r hrT, hX.trans hTS, hQ.trans (hTpow.trans hTS),
      hZ₀, hZ₁, hYb r hrT, hXclose⟩
  let η := C * T ^ p * δ
  let D := ∫ r in u..v, ((1 + |Y r|) ^ 2 / s ε r) * η
  -- every transverse solution, measured against the reference amplitude `v_g`
  have hGrow : ‖b v‖ ≤ 126 * S * Real.exp (2 * D) *
      (referenceV Y v / referenceV Y u) * ‖b u‖ :=
    norm_movingAmplitude_le_from w.ratioPositive hY₀ hYw hu hv hscale w.shearLower
      hGeom (hR.mono hsub) continuousOn_const (fun r hr => hRη r (hsub hr))
      (fun r hr => (hBeq r hr).1) (fun r hr => (hBeq r hr).2)
  -- the factor from the integrated error is at most two
  have hE : Real.exp (2 * D) ≤ 2 :=
    exp_integrated_growing_error_Icc_le w.ratioPositive.le w.ratioSmall w.timeLower hu hvT hv.1 hC
      w.errorNonnegative hBudget (HasDerivWithinAt.continuousOn hYw) hYb
  -- replace the ratio of the reference amplitude by the ratio of the growing wave
  have hCompare (t : ℝ) (ht : t ∈ Icc 0 T) :
      Real.exp (-ε) * referenceV Y t ≤ ‖A t‖ ∧
        ‖A t‖ ≤ Real.exp ε * referenceV Y t :=
    reference_comparison_of_growing_log_bound (A := fun r => ‖A r‖) (Y := Y)
      (t := t) (hApos t ht) (hlog t ht)
  have hG := referenceV_ratio_le (Y := Y) (a := A)
    (by linarith only [w.ratioSmall]) (hApos u hu) (hCompare v hvT).1 (hCompare u hu).2
  have hRatio : ‖A v‖ / ‖A u‖ = ‖a v‖ / ‖a u‖ := by
    simp only [A, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
    exact mul_div_mul_left _ _ (inv_ne_zero hc.ne')
  rw [hRatio] at hG
  have hbound : ‖b v‖ ≤ 252 * Real.exp 1 * S * (‖a v‖ / ‖a u‖) * ‖b u‖ := by
    calc
      _ ≤ _ := hGrow
      _ ≤ 126 * S * 2 * (Real.exp 1 * (‖a v‖ / ‖a u‖)) * ‖b u‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul_of_nonneg_left hE (by linarith [w.shearLower])) hG
            (div_nonneg (referenceV_pos Y v).le (referenceV_pos Y u).le)
            (by linarith [w.shearLower])) (norm_nonneg _)
      _ = _ := by ring
  have hv₀ := norm_pos_iff.mpr (hA v hvT).1
  have hu₀ := norm_pos_iff.mpr (hA u hu).1
  apply (div_le_iff₀ hv₀).mpr
  refine hbound.trans_eq ?_
  field_simp [hu₀.ne']

end TorusEuler.MovingWaveVector.AmplificationWindow

namespace TorusEuler.MovingWaveVector.PhysicalAmplification

variable {I : Set ℝ} {t₀ : ℝ} (w : PhysicalAmplification I t₀)

private theorem normalized_physical_paths
    {T : ℝ} {C₀ : ℕ} {k a : ℝ → Space}
    (hT : 2 ≤ T) (hC₀ : 240 ≤ C₀) (hclock : MapsTo w.clock (Icc 0 T) I)
    (hsmallε : (C₀ : ℝ) * w.ratio ≤ 1) (hsmallδ : (C₀ : ℝ) * T ^ C₀ * w.errorSize ≤ w.ratio)
    (hk : ∀ t ∈ w.activeSlab T,
      HasDerivWithinAt k (-((w.gradient t).adjoint (k t))) (w.activeSlab T) t)
    (ha : ∀ t ∈ w.activeSlab T,
      HasDerivWithinAt a (affineWaveAmplitudeOperator (w.gradient t) (k t) (a t)) (w.activeSlab T) t) :
    let W := w.toNormalized hT hC₀ hclock hsmallε hsmallδ
    let K := k ∘ w.clock
    let A := a ∘ w.clock
    (∀ t ∈ Icc 0 T, HasDerivWithinAt K (-((W.gradient t).adjoint (K t))) (Icc 0 T) t) ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt A (affineWaveAmplitudeOperator (W.gradient t) (K t) (A t))
        (Icc 0 T) t) := by
  have hmap : MapsTo w.clock (Icc 0 T) (w.activeSlab T) :=
    mapsTo_amplificationTime_Icc w.rate_pos
  have h (t : ℝ) (ht : t ∈ Icc 0 T) := normalized_affineWave_derivatives
    (D := w.gradient (w.clock t)) hmap (hk _ (hmap ht))
    (by simpa only [affineWaveAmplitudeOperator_apply, clock] using ha _ (hmap ht))
  dsimp only
  constructor
  · intro t ht
    rw [w.toNormalized_gradient_eq hT hC₀ hclock hsmallε hsmallδ ht]
    exact (h t ht).1
  · intro t ht
    rw [w.toNormalized_gradient_eq hT hC₀ hclock hsmallε hsmallδ ht, affineWaveAmplitudeOperator_apply]
    exact (h t ht).2

/-- The normalized comparison supplies the arbitrary-start estimate on the
same physical affine path as the peak-normalized crossing. Precisely: there is an absolute
natural number `N ≥ 240` such that for every `C₀ ≥ N` the following holds. Let `w` be data of an
amplification with `C₀ ε ≤ 1` and `C₀ T^C₀ δ ≤ ε`, `T ≥ 2`, `scale ≠ 0`, and let `d` be a record
`GrowingCrossing` of `w`. Then every solution `b` of the amplitude equation over the gradient of
`w` on the slab `[t₀, t₀ + T/r]` that is perpendicular to the wave vector of `d` satisfies
`‖b v‖ / ‖d.amplitude v‖ ≤ 252 e S ‖b u‖ / ‖d.amplitude u‖` for `u ≤ v` in the slab. This is
the first inequality of (6.7), with the constant `C = 252 e`;
`exists_localized_center_estimates_threshold` turns it into the first of the conditions (5.5).
The proof reads the wave of the record and `b` in normalized time and applies
`AmplificationWindow.exists_growth_bound_threshold`. -/
theorem exists_physical_growth_bound_threshold :
    ∃ N : ℕ, 240 ≤ N ∧
      ∀ {I : Set ℝ} {t₀ T scale Ustar next : ℝ} {C₀ : ℕ}, N ≤ C₀ →
        ∀ (w : PhysicalAmplification I t₀) (d : w.GrowingCrossing T scale Ustar next),
          2 ≤ T → scale ≠ 0 → (C₀ : ℝ) * w.ratio ≤ 1 →
          (C₀ : ℝ) * T ^ C₀ * w.errorSize ≤ w.ratio →
          ∀ (b : ℝ → Space),
            (∀ t ∈ w.activeSlab T, HasDerivWithinAt b
              (affineWaveAmplitudeOperator (w.gradient t) (d.waveVector t) (b t))
              (w.activeSlab T) t) →
            (∀ t ∈ w.activeSlab T, ⟪d.waveVector t, b t⟫_ℝ = 0) →
            ∀ {u v : ℝ}, u ∈ w.activeSlab T → v ∈ w.activeSlab T → u ≤ v →
              ‖b v‖ / ‖d.amplitude v‖ ≤ 252 * Real.exp 1 * w.shear * (‖b u‖ / ‖d.amplitude u‖) := by
  obtain ⟨N, hN, hnorm⟩ := AmplificationWindow.exists_growth_bound_threshold
  refine ⟨N, hN, ?_⟩
  intro I t₀ T scale Ustar next C₀ hNC w d hT hscale hsmallε hsmallδ b hb hB u v hu hv huv
  have hC₀ := hN.trans hNC
  have hmap : MapsTo w.clock (Icc 0 T) (w.activeSlab T) :=
    mapsTo_amplificationTime_Icc w.rate_pos
  have hclock : MapsTo w.clock (Icc 0 T) I := fun t ht => d.slab_in_window (hmap ht)
  -- the wave of the record and the solution `b`, read in normalized time
  let W := w.toNormalized hT hC₀ hclock hsmallε hsmallδ
  let K := d.waveVector ∘ w.clock
  let A := d.amplitude ∘ w.clock
  let B := b ∘ w.clock
  have hBasis₀ : W.basis 0 = w.basis t₀ := by
    funext i
    simp only [W, toNormalized, AmplificationWindow.basis, frame, clock_zero]
  have hK₀ : K 0 = scale • W.basis 0 2 := by
    simpa only [K, Function.comp_apply, clock_zero, hBasis₀] using d.initial_waveVector
  have hA₀ : A 0 = d.seedFactor • ((-w.shear⁻¹) • W.basis 0 0 + W.basis 0 1) := by
    simpa only [A, Function.comp_apply, clock_zero, hBasis₀] using d.initial_amplitude
  obtain ⟨hK, hA⟩ := w.normalized_physical_paths hT hC₀ hclock hsmallε hsmallδ
    d.waveVector_derivative d.amplitude_derivative
  have hBder := (w.normalized_physical_paths hT hC₀ hclock hsmallε hsmallδ d.waveVector_derivative hb).2
  have hAperp (r : ℝ) (hr : r ∈ Icc 0 T) : A r ≠ 0 ∧ ⟪K r, A r⟫_ℝ = 0 :=
    (d.transverse _ (hmap hr)).2
  have hBperp (r : ℝ) (hr : r ∈ Icc 0 T) : ⟪K r, B r⟫_ℝ = 0 := hB _ (hmap hr)
  have hIn : MapsTo w.elapsed (w.activeSlab T) (Icc 0 T) :=
    mapsTo_inverse_amplificationTime_Icc w.rate_pos
  have hu' := hIn hu
  have hv' : w.elapsed v ∈ Icc (w.elapsed u) T :=
    ⟨w.strictMono_elapsed.monotone huv, (hIn hv).2⟩
  -- the normalized bound at the two normalized times
  have h := hnorm hNC W hscale d.seedFactor_pos hsmallδ hK₀ hA₀ hK hA hBder hAperp hBperp
    d.reference_initial d.reference_derivative hu' hv'
  simpa only [A, B, Function.comp_apply, clock_elapsed] using h



end TorusEuler.MovingWaveVector.PhysicalAmplification
