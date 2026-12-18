/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.OnePointComponents
public import BoussinesqBlowup.Boundary.Stability.HolderEstimate
public import PDE.Analysis.Calculus.BallCutoff

/-!
# The Hölder components of the inner estimate

## Motivation

The three Hölder components of the Euler energy are differences at pairs of points, and one
point of a pair may lie far outside the region where the solution lives. Along which paths do
these components solve a damped equation with the Boussinesq dampings, and what is the forcing?
(step 4 of the Euler outline, the equations of the Hölder components along characteristics;
question `bb-steps`)

## The idea

The three Hölder components `(W₁ⱼ ψⱼ(x) - W₁ⱼ ψⱼ(z)) gⱼ(x - z)` of `E_{4,m}` live on all pairs of
distinct points of the open quadrant, also beyond the agreement disc of the particle field, where
an arbitrary particle field has no quantitative control. They are followed along the paired
characteristics of a cut-off field `v_ζ(t, x) = w(x) + ζ(C_l(t) x) (v(t, x) - w(x))`, equal to the
particle field `v` on `|x| ≤ 1 / (1024 C_l)` (which contains the active region `|x| ≤ 2 S(t)`)
and to a Lipschitz far field `w` tangent to the faces (the dilation `c̄_l x`, or the numerical
transport `b_N` if it is Lipschitz) beyond `1 / (512 C_l)`, inside the disc `|x| < 1 / (256 C_l)`
of the velocity estimates. The choice of `w` is left to the forcing bound of the exterior pairs.
Along `v_ζ` the material derivative of `W₁` is still `T^E`, since `W₁` vanishes near the points
where `v_ζ ≠ v`, and the Boussinesq two-point form (`FrozenProfile.solvesAlongPaths_holder_table`)
applies with the perturbative velocity `U = v_ζ - b_N` and the forcing `T^E - d^N W₁`.

## Main results

* `cutoffField` (definition): the cut-off field `w(x) + ζ(C(t) x)(v(t, x) - w(x))`;
  `IsRescaledParticleField.exists_isTangentLipschitzField_cutoffField`: it is a tangent
  Lipschitz field on the closed quadrant over every compact interval of the life span (all
  particle fields, ball cutoffs and Lipschitz far fields tangent to the faces).
* `SplitHistory.holderVelocity`, `SplitHistory.holderTendency`, `SplitHistory.twoPointForcing`
  (definitions): `U = v_ζ - b_N`, `R = T^E - d^N W₁` and the Boussinesq two-point forcing with
  them.
* `SplitHistory.IsSupportedHistory.hasFDerivWithinAt_remainder_cutoff`: `D_{v_ζ} W₁ = T^E` at the
  times of `(0, T₀)` and the points of the open quadrant (all supported histories).
* `SplitHistory.IsBootstrapHistory.solvesAlongPaths_holder`: the Hölder components solve their
  two-point equations on `[ε, T₀]` for every `ε > 0`, with the Boussinesq dampings and
  `twoPointForcing` (all bootstrap histories, with `P.Spec` and the bundle).
* `SplitHistory.twoPointForcing_congr_stream`: the forcing does not depend on the stream of the
  bad term; `SplitHistory.IsSupportedHistory.twoPointForcing_eq_zero`: it vanishes on the pairs
  beyond `2 S(t)`.
* `SplitHistory.IsTwoPointBound` (definition) and
  `SplitHistory.IsBootstrapHistory.isComponentEstimate_holder`: the component estimate of a
  Hölder component from the bound of its forcing on all pairs (all bootstrap histories).

## Relations

The particle field is `IsRescaledParticleField` (`RescaledParticleField.lean`); the tendency
`T^E` and the derivative of `W₁` along the particle field are in `RemainderTendency.lean`; the
component estimates `SplitHistory.IsComponentEstimate` are in `InnerEstimate.lean`; the
Boussinesq two-point form is in `BoussinesqBlowup/Boundary/Stability/HolderEstimate.lean`.

`innerEstimate_of_forcingBounds` (`InnerBootstrap.lean`) uses
`SplitHistory.IsBootstrapHistory.isComponentEstimate_holder` for the three Hölder components.
`TwoPointBounds.lean` proves the bound `SplitHistory.IsTwoPointBound` from the comparisons
`TwoPointComparisons`, and `VelocityDifference.lean` estimates `SplitHistory.holderVelocity`.

## What stays open

The bound of the two-point forcing is the hypothesis `SplitHistory.IsTwoPointBound` of the
component estimate; `TwoPointBounds.lean` and `InnerInputs.lean` prove it. The cutoff `ζ` and the
far field `w` are parameters; `exists_bootstrapEstimates` chooses them.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Lemma 2.4, Sections 6.4.8 and 6.5.
-/

@[expose] public noncomputable section

namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup PDE.Hyperbolic.Transport PDE.Analysis
open Boussinesq.HalfPlane (lifeSpan Icc_subset_lifeSpan)
open scoped NNReal ENNReal Topology

set_option linter.missingDocs true

/-- **The cut-off field** `w(x) + ζ(C(t) x) (v(t, x) - w(x))` of a field `v` with the far field
`w`, a scale `C` and a cutoff `ζ`. -/
def cutoffField (v : ℝ → ℝ^2 → ℝ^2) (scale : ℝ → ℝ) (w : ℝ^2 → ℝ^2) (ζ : ℝ^2 → ℝ) (t : ℝ)
    (x : ℝ^2) : ℝ^2 :=
  w x + ζ (scale t • x) • (v t x - w x)

/-- Where the cutoff is `1` the cut-off field is the field. -/
theorem cutoffField_eq {v : ℝ → ℝ^2 → ℝ^2} {scale : ℝ → ℝ} {w : ℝ^2 → ℝ^2} {ζ : ℝ^2 → ℝ}
    {t : ℝ} {x : ℝ^2} (hζ : ζ (scale t • x) = 1) : cutoffField v scale w ζ t x = v t x := by
  simp [cutoffField, hζ]

variable {sol : VorticityStreamFields} {scale cl : ℝ → ℝ} {T : ℝ≥0∞} {v : ℝ → ℝ^2 → ℝ^2}

/-- **The cut-off particle field is a tangent Lipschitz field** on the closed quadrant over every
interval `[a, b]` of the life span with `0 ≤ a`, for a continuous positive scale, a ball cutoff
`ζ` vanishing outside the ball of radius `r > 0` and a Lipschitz far field `w` tangent to the
faces of the closed quadrant: near the support it is the particle field, far away `w`, and the
transition is controlled by the Lipschitz bounds and the size `|v(t, 0) - w(0)|`, uniformly on
the compact interval. -/
theorem IsRescaledParticleField.exists_isTangentLipschitzField_cutoffField
    (hv : IsRescaledParticleField sol scale cl T v) {a b : ℝ} (ha : 0 ≤ a) (hb : b ∈ lifeSpan T)
    (hscale : ContinuousOn scale (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 < scale t)
    {ζ : ℝ^2 → ℝ} {r₁ r : ℝ} (hζ : IsBallCutoff ζ r₁ r) (hr : 0 < r) {w : ℝ^2 → ℝ^2}
    {K₀ : ℝ≥0} (hwL : LipschitzWith K₀ w) (hw₀ : ∀ x : ℝ^2, 0 ≤ x 1 → x 0 = 0 → w x 0 = 0)
    (hw₁ : ∀ x : ℝ^2, x 1 = 0 → w x 1 = 0) :
    ∃ K : ℝ≥0, IsTangentLipschitzField univ (cutoffField v scale w ζ) a b K := by
  obtain ⟨Kv, hKv⟩ := hv.lipschitz b hb
  obtain ⟨Kζ, hKζ⟩ := hζ.lipschitz
  have hsub : Icc a b ⊆ Icc 0 b := Icc_subset_Icc_left ha
  have hlife : ∀ t ∈ Icc a b, t ∈ lifeSpan T := fun t ht ↦
    Boussinesq.HalfPlane.Icc_subset_lifeSpan hb (hsub ht)
  -- `v - w` is Lipschitz with `Kv + K₀`
  set Kw : ℝ≥0 := Kv + K₀ with hKw
  have hw : ∀ t ∈ Icc a b, LipschitzWith Kw (fun x ↦ v t x - w x) := fun t ht ↦
    (hKv.lipschitzWith t (hsub ht)).sub hwL
  -- a uniform bound of `C(t) |v(t, 0) - w(0)|`
  have hcont0 : ContinuousOn (fun t ↦ scale t * ‖v t 0 - w 0‖) (Icc a b) := by
    have h1 : ContinuousOn (fun t ↦ v t 0) (Icc a b) :=
      (hKv.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht ↦ ⟨hsub ht, mem_univ _⟩)
    exact hscale.mul (h1.sub continuousOn_const).norm
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont0
  set K' : ℝ := K₀ + (Kζ * |M| + Kζ * Kw * r + Kw) with hK'
  have hK'0 : 0 ≤ K' := by positivity
  refine ⟨K'.toNNReal, ⟨fun x _ ↦ ?_, fun t ht ↦ ?_, fun t ht x hx j _ hxj ↦ ?_⟩⟩
  · -- continuity in time
    have h1 : ContinuousOn (fun t ↦ v t x) (Icc a b) :=
      hKv.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht ↦ ⟨hsub ht, mem_univ _⟩
    have h2 : ContinuousOn (fun t ↦ ζ (scale t • x)) (Icc a b) :=
      hζ.continuous.comp_continuousOn (hscale.smul continuousOn_const)
    exact continuousOn_const.add (h2.smul (h1.sub continuousOn_const))
  · -- the Lipschitz bound
    have hc := hpos t ht
    have hζt : LipschitzWith (Kζ * ‖scale t‖₊) (fun x : ℝ^2 ↦ ζ (scale t • x)) :=
      hKζ.comp (lipschitzWith_smul (scale t))
    have hnorm : ‖scale t‖ = scale t := by rw [Real.norm_eq_abs, abs_of_pos hc]
    have hζ1 : ∀ y, |ζ (scale t • y)| ≤ 1 := fun y ↦ by
      rw [abs_of_nonneg (hζ.nonneg _)]
      exact hζ.le_one _
    have hζR : ∀ y : ℝ^2, r / scale t ≤ ‖y‖ → ζ (scale t • y) = 0 := fun y hy ↦ by
      refine hζ.eq_zero _ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
      rw [div_le_iff₀ hc] at hy
      linarith
    have hB : ∀ y : ℝ^2, ‖y‖ < r / scale t →
        ‖v t y - w y‖ ≤ ‖v t 0 - w 0‖ + Kw * (r / scale t) := fun y hy ↦ by
      have h1 := (hw t ht).norm_sub_le y 0
      simp only [sub_zero] at h1
      have h2 : ‖v t y - w y‖ ≤ ‖v t 0 - w 0‖ + Kw * ‖y‖ := by
        have := norm_sub_norm_le (v t y - w y) (v t 0 - w 0)
        linarith
      have h3 : (Kw : ℝ) * ‖y‖ ≤ Kw * (r / scale t) :=
        mul_le_mul_of_nonneg_left hy.le Kw.val_nonneg
      linarith
    have hprod := lipschitzWith_smul_of_eq_zero hζt hζ1 hζR (hw t ht) hB (by positivity)
    have hsum := hwL.add hprod
    have hle : (K₀ : ℝ) + ((Kζ * ‖scale t‖₊ *
        (‖v t 0 - w 0‖ + Kw * (r / scale t)) + Kw).toNNReal : ℝ) ≤ K' := by
      rw [Real.coe_toNNReal _ (by positivity)]
      have hM' := hM t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hM'
      have e1 : (Kζ : ℝ) * ‖scale t‖ * (‖v t 0 - w 0‖ + Kw * (r / scale t)) =
          Kζ * scale t * (‖v t 0 - w 0‖ + Kw * (r / scale t)) := by
        rw [hnorm]
      have e2 : (Kζ : ℝ) * scale t * (‖v t 0 - w 0‖ + Kw * (r / scale t)) =
          Kζ * (scale t * ‖v t 0 - w 0‖) + Kζ * Kw * r := by
        field_simp
      have e3 : (Kζ : ℝ) * (scale t * ‖v t 0 - w 0‖) ≤ Kζ * |M| :=
        mul_le_mul_of_nonneg_left (hM'.trans (le_abs_self M)) Kζ.val_nonneg
      simp only [coe_nnNorm] at e1 ⊢
      rw [hK']
      linarith
    exact (hsum.weaken (by
      rw [← NNReal.coe_le_coe, NNReal.coe_add]
      exact hle.trans (Real.le_coe_toNNReal K'))).lipschitzOnWith
  · -- tangency
    have hx1 : 0 ≤ x 1 := hx 1 (mem_univ _)
    have hvj : v t x j = 0 ∧ w x j = 0 := by
      fin_cases j
      · exact ⟨hv.tangent_axis t (hlife t ht) x hx1 hxj, hw₀ x hx1 hxj⟩
      · exact ⟨hv.tangent_wall t (hlife t ht) x hxj, hw₁ x hxj⟩
    simp [cutoffField, hvj.1, hvj.2]

namespace SplitHistory

variable (S : SplitHistory) (P : FrozenProfile) (D : FiniteRankData) (B : Budgets D)
  (χ : ℝ → ℝ) (ν : ℝ)

/-- The perturbative velocity `U = V_ζ - b_N` of the two-point equations: the cut-off transport
field `V_ζ = w + ζ(C_l x)(V - w)`, `V = c_l x + u_tot`, minus the numerical transport
`b_N = c̄_l x + ū^N`. On the closed quadrant `V_ζ` is the cut-off particle field. -/
def holderVelocity (ζ : ℝ^2 → ℝ) (w : ℝ^2 → ℝ^2) (t : ℝ) (x : ℝ^2) : ℝ^2 :=
  cutoffField (transportField S.sol S.scale S.cl) S.scale w ζ t x - P.numericalTransport x

/-- The forcing `R_j = T^E_j - d^N_j W₁ⱼ` of `∂ₜW₁ⱼ + v_ζ·∇W₁ⱼ = d^N_j W₁ⱼ + R_j`. -/
def holderTendency (j : Fin 3) (y : ℝ^2) (t : ℝ) : ℝ :=
  (S.remainderTendency P D χ ν t).component j y -
    P.numericalRate j y * (S.remainder t).component j y

/-- **The forcing of a Hölder component**: the Boussinesq two-point forcing (Part I, Lemma 2.4 in
the form of (D.16)) with the perturbative velocity `U = v_ζ - b_N`, the forcing
`R = T^E - d^N W₁` and a stream `ψ₁` for the bad term (the forcing does not depend on it: the
bad term enters with both signs). -/
def twoPointForcing (ζ : ℝ^2 → ℝ) (w : ℝ^2 → ℝ^2) (ψ₁ : ℝ → ℝ^2 → ℝ) (j : Fin 3)
    (q : ℝ^2 × ℝ^2) (t : ℝ) : ℝ :=
  P.holderForcing D.approx j (B.stability.holderBase j q.1 q.2) (S.holderVelocity P ζ w t)
    (S.remainder t) (ψ₁ t) (fun y ↦ S.holderTendency P D χ ν j y t) q.1 q.2

variable {S P D B χ ν}

/-- On the closed upper half-plane the cut-off particle field is the cut-off transport field,
for a cutoff vanishing outside the ball of radius `1/8`: where the cutoff is nonzero the point is
in the agreement disc of the particle field. -/
theorem cutoffField_eq_transport {T : ℝ≥0∞} {v : ℝ → ℝ^2 → ℝ^2}
    (hv : IsRescaledParticleField S.sol S.scale S.cl T v) {ζ : ℝ^2 → ℝ} {r₁ r : ℝ}
    (hζ : IsBallCutoff ζ r₁ r) (hr : r ≤ 1 / 8) {t : ℝ} (ht : t ∈ lifeSpan T)
    (hc : 0 < S.scale t) {x : ℝ^2} (hx : 0 ≤ x 1) (w : ℝ^2 → ℝ^2) :
    cutoffField v S.scale w ζ t x =
      cutoffField (transportField S.sol S.scale S.cl) S.scale w ζ t x := by
  by_cases hxr : r ≤ ‖S.scale t • x‖
  · simp [cutoffField, hζ.eq_zero _ hxr]
  · have hx8 : ‖x‖ < 1 / (8 * S.scale t) := by
      rw [not_le, norm_smul, Real.norm_eq_abs, abs_of_pos hc] at hxr
      rw [lt_div_iff₀ (by positivity)]
      nlinarith
    simp [cutoffField, hv.eq_transportField t ht x hx hx8]

/-- A tangent Lipschitz field is one for every field equal to it on the closed orthant. -/
private theorem isTangentLipschitzField_congr {w w' : ℝ → ℝ^2 → ℝ^2} {a b : ℝ} {K : ℝ≥0}
    (hw : IsTangentLipschitzField univ w a b K)
    (heq : ∀ t ∈ Icc a b, ∀ x ∈ closedOrthant (univ : Set (Fin 2)), w' t x = w t x) :
    IsTangentLipschitzField univ w' a b K where
  continuousOn x hx := (hw.continuousOn x hx).congr fun t ht ↦ heq t ht x hx
  lipschitzOnWith t ht x hx y hy := by
    rw [heq t ht x hx, heq t ht y hy]
    exact hw.lipschitzOnWith t ht hx hy
  tangent t ht x hx j hj hxj := by rw [heq t ht x hx]; exact hw.tangent t ht x hx j hj hxj

/-- **The derivative of `W₁` along the cut-off particle field**: at every time `t ∈ (0, T₀)` and
every point of the open quadrant, the joint derivative `L` of `D_v W₁ = T^E` also gives
`L(v_ζ(t, x), 1) = T^E(t, x)` for a cutoff `ζ` equal to `1` on the ball of radius `1/1024`: either
`v_ζ = v` at `x`, or `|x| > 1 / (1024 C_l) > 2 S(t)` and `W₁` vanishes near `x`. -/
theorem IsSupportedHistory.hasFDerivWithinAt_remainder_cutoff {ν₂ δ : ℝ}
    (h : S.IsSupportedHistory P D χ ν ν₂ δ) (hP : P.Spec) {sd : ℝ} {b : SpaceTimeBudget D}
    (hb : SpaceTimeCertificates P D sd b) (hν : 4 * b.support < ν) (hν0 : 0 < ν)
    (hF : S.HasFiniteRankEvolution P D χ ν) {S₀ : ℝ} {k : ℕ} {α : ℝ≥0} {ω₀ θ₀ : ℝ^2 → ℝ}
    {T : ℝ≥0∞} (hA : S.IsAdmissible P χ ν S₀ k α ω₀ θ₀ T) (hT : S.horizon ∈ lifeSpan T)
    {v : ℝ → ℝ^2 → ℝ^2} (hv : IsRescaledParticleField S.sol S.scale S.cl T v)
    {ζ : ℝ^2 → ℝ} {r : ℝ} (hζ : IsBallCutoff ζ (1 / 1024) r) (w : ℝ^2 → ℝ^2) {t : ℝ}
    (ht : t ∈ Ioo 0 S.horizon) {x : ℝ^2} (hx : x ∈ quadrant) (j : Fin 3) :
    ∃ L : ℝ^2 × ℝ →L[ℝ] ℝ,
      HasFDerivWithinAt (fun q : ℝ^2 × ℝ ↦ (S.remainder q.2).component j q.1) L
        (quadrant ×ˢ Ici t) (x, t) ∧
      L (cutoffField v S.scale w ζ t x, 1) =
        (S.remainderTendency P D χ ν t).component j x := by
  obtain ⟨L, hL, hLv⟩ := h.hasFDerivWithinAt_remainder hP hb hν hν0 hF hA hT hv ht hx j
  refine ⟨L, hL, ?_⟩
  have htI : t ∈ Icc 0 S.horizon := Ioo_subset_Icc_self ht
  have hc := hA.solution.scale_pos t (Icc_subset_lifeSpan hT htI)
  by_cases hxr : ‖S.scale t • x‖ ≤ 1 / 1024
  · rw [cutoffField_eq (hζ.eq_one _ hxr), hLv]
  · -- beyond `1 / (1024 C_l)` the component vanishes near `x`
    have hxS : 2 * S.support t < ‖x‖ := by
      have hs : S.scale t * (1 + S.support t) < 1 / 4 ^ 6 :=
        (h.support t htI).trans_le ((min_le_right _ _).trans (min_le_right _ _))
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, not_le] at hxr
      nlinarith
    have hopen : IsOpen {y : ℝ^2 | 0 < y 1 ∧ 2 * S.support t < ‖y‖} :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (1 : Fin 2) :
        ℝ^2 →L[ℝ] ℝ).continuous).inter (isOpen_lt continuous_const continuous_norm)
    have hzero : (S.remainder t).component j =ᶠ[𝓝 x] 0 := by
      filter_upwards [hopen.mem_nhds ⟨hx.2, hxS⟩] with y hy
      exact h.remainder_eq_zero hb hν hν0 htI hy.1 hy.2 j
    -- the spatial part of `L` is the derivative of the time slice
    have hsl : HasFDerivAt (fun y ↦ (S.remainder t).component j y)
        (L.comp ((ContinuousLinearMap.id ℝ (ℝ^2)).prod 0)) x := by
      have hg : HasFDerivAt (fun y : ℝ^2 ↦ (y, t)) ((ContinuousLinearMap.id ℝ (ℝ^2)).prod 0) x :=
        (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
      have hmaps : MapsTo (fun y : ℝ^2 ↦ (y, t)) quadrant (quadrant ×ˢ Ici t) :=
        fun y hy ↦ ⟨hy, mem_Ici.2 le_rfl⟩
      exact (hL.comp x hg.hasFDerivWithinAt hmaps).hasFDerivAt (isOpen_quadrant.mem_nhds hx)
    have hL0 : ∀ w : ℝ^2, L (w, 0) = 0 := fun w ↦ by
      have h1 := hsl.fderiv
      rw [hzero.fderiv_eq] at h1
      have h2 := congrArg (fun A : ℝ^2 →L[ℝ] ℝ ↦ A w) h1
      simpa using h2.symm
    have hsplit : ((cutoffField v S.scale w ζ t x, (1 : ℝ)) : ℝ^2 × ℝ) =
        (cutoffField v S.scale w ζ t x - v t x, 0) + (v t x, 1) := by
      ext <;> simp
    rw [hsplit, map_add, hL0, zero_add, hLv]

/-- **The Hölder components solve their two-point equations** along the paired characteristics
of the cut-off particle field, on `[ε, T₀]` for every `ε > 0`, with the Boussinesq dampings
`-holderDampingCoefficient` at the base points of the tables and the forcing `twoPointForcing`
(for any stream `ψ₁` of the bad term). This is the equation that the bootstrap needs for the
Hölder components. Proof: the cut-off particle field is a tangent Lipschitz field, so its paired
characteristics exist; along them `W₁` has the tendency `T^E`
(`hasFDerivWithinAt_remainder_cutoff`), and the Boussinesq two-point form applies. -/
theorem IsBootstrapHistory.solvesAlongPaths_holder {ν₂ δ : ℝ}
    (h : S.IsBootstrapHistory P D χ ν ν₂ δ) (hP : P.Spec) (C : Certificates P D B)
    (hν : 4 * B.spaceTime.support < ν) (hν0 : 0 < ν) {S₀ : ℝ} {k : ℕ} {α : ℝ≥0} {ω₀ θ₀ : ℝ^2 → ℝ}
    {T : ℝ≥0∞} (hA : S.IsAdmissible P χ ν S₀ k α ω₀ θ₀ T) (hT : S.horizon ∈ lifeSpan T)
    {v : ℝ → ℝ^2 → ℝ^2} (hv : IsRescaledParticleField S.sol S.scale S.cl T v)
    {ζ : ℝ^2 → ℝ} {r : ℝ} (hζ : IsBallCutoff ζ (1 / 1024) r) (hr : 0 < r) (hr8 : r ≤ 1 / 8)
    {w : ℝ^2 → ℝ^2} {K₀ : ℝ≥0} (hwL : LipschitzWith K₀ w)
    (hw₀ : ∀ x : ℝ^2, 0 ≤ x 1 → x 0 = 0 → w x 0 = 0) (hw₁ : ∀ x : ℝ^2, x 1 = 0 → w x 1 = 0)
    (ψ₁ : ℝ → ℝ^2 → ℝ) (j : Fin 3) {ε : ℝ} (hε : 0 < ε) :
    SolvesAlongPaths (EnergyComponent.holder j).domain (P.componentDamping D B (.holder j))
      (S.twoPointForcing P D B χ ν ζ w ψ₁ j)
      (fun q t ↦ (EnergyComponent.holder j).value (S.remainder t) (S.perturbation P χ ν t) q)
      ε S.horizon := by
  have hs := h.toIsSupportedHistory
  have hb := C.spaceTime
  have hF := hs.hasFiniteRankEvolution C
  obtain ⟨R, hfield, -, -, -⟩ := C.separated.exists_separated
  have hsol := hA.solution
  have hlife : Icc ε S.horizon ⊆ lifeSpan T :=
    (Icc_subset_Icc_left hε.le).trans (Icc_subset_lifeSpan hT)
  have hscale : ContinuousOn S.scale (Icc ε S.horizon) := fun t ht ↦
    (hsol.scale_hasDerivAt t (hlife ht)).continuousAt.continuousWithinAt
  obtain ⟨K, hK⟩ := hv.exists_isTangentLipschitzField_cutoffField hε.le hT hscale
    (fun t ht ↦ hsol.scale_pos t (hlife ht)) hζ hr hwL hw₀ hw₁
  have hK' := hK.comp_add_const ε
  rw [sub_self] at hK'
  have hK'' : IsTangentLipschitzField univ
      (fun t x ↦ P.numericalTransport x + S.holderVelocity P ζ w (t + ε) x) 0 (S.horizon - ε)
        K :=
    isTangentLipschitzField_congr hK' fun t ht x hx ↦ by
      have htε : t + ε ∈ Icc ε S.horizon := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hx1 : 0 ≤ x 1 := hx 1 (mem_univ _)
      simp only [holderVelocity, add_sub_cancel]
      exact (cutoffField_eq_transport hv hζ hr8 (hlife htε) (hsol.scale_pos _ (hlife htε)) hx1
        w).symm
  refine SolvesAlongPaths.of_comp_add_const (s := ε) ?_
  rw [sub_self]
  have hI : ∀ t ∈ Ico 0 (S.horizon - ε), t + ε ∈ Ioo 0 S.horizon := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hex : ∀ (p : ℝ^2) (t : ℝ), ∃ L : ℝ^2 × ℝ →L[ℝ] ℝ, t + ε ∈ Ioo 0 S.horizon →
      p ∈ quadrant → HasFDerivWithinAt (fun q : ℝ^2 × ℝ ↦ (S.remainder q.2).component j q.1) L
        (quadrant ×ˢ Ici (t + ε)) (p, t + ε) ∧
      L (cutoffField v S.scale w ζ (t + ε) p, 1) =
        (S.remainderTendency P D χ ν (t + ε)).component j p := by
    intro p t
    by_cases hpt : t + ε ∈ Ioo 0 S.horizon ∧ p ∈ quadrant
    · obtain ⟨L, hL⟩ :=
        hs.hasFDerivWithinAt_remainder_cutoff hP hb hν hν0 hF hA hT hv hζ w hpt.1 hpt.2 j
      exact ⟨L, fun _ _ ↦ hL⟩
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ hpt⟩
  choose L hL using hex
  have hshift' : ∀ (p : ℝ^2) (t : ℝ), HasFDerivAt (fun q : ℝ^2 × ℝ ↦ (q.1, q.2 + ε))
      (ContinuousLinearMap.id ℝ (ℝ^2 × ℝ)) (p, t) := fun p t ↦ by
    have h1 := (hasFDerivAt_id (𝕜 := ℝ) (p, t)).add
      (hasFDerivAt_const (((0 : ℝ^2), ε) : ℝ^2 × ℝ) (p, t))
    convert h1 using 1
    · funext q
      ext <;> simp
    · ext <;> simp
  have hmaps : ∀ t : ℝ, MapsTo (fun q : ℝ^2 × ℝ ↦ (q.1, q.2 + ε)) (quadrant ×ˢ Ici t)
      (quadrant ×ˢ Ici (t + ε)) := fun t q hq ↦ by
    have h2 : t ≤ q.2 := hq.2
    exact ⟨hq.1, by simp only [mem_Ici]; linarith⟩
  exact P.solvesAlongPaths_holder_table B.stability D.approx
    (W₁ := fun τ ↦ S.remainder (τ + ε)) (W := fun τ ↦ S.perturbation P χ ν (τ + ε))
    (ψ₁ := fun τ ↦ ψ₁ (τ + ε)) (U := fun τ ↦ S.holderVelocity P ζ w (τ + ε))
    (R := fun y τ ↦ S.holderTendency P D χ ν j y (τ + ε)) (f' := fun p t ↦ L p t) hK''
    (((hs.continuousOn_remainder hP R hfield j).mono
      (prod_mono (fun x (hx : x ∈ quadrant) ↦ hx.2) subset_rfl)).comp
      ((continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn)
      fun q hq ↦ by
        obtain ⟨h1, h2, h3⟩ := hq
        exact ⟨h1, by change 0 ≤ q.2 + ε; linarith, by change q.2 + ε ≤ S.horizon; linarith⟩)
    (fun t ht p hp ↦ by
      have h1 := ((hL p t (hI t ht) hp).1.comp (p, t) (hshift' p t).hasFDerivWithinAt
        (hmaps t))
      rw [ContinuousLinearMap.comp_id] at h1
      exact h1)
    fun t ht p hp ↦ by
      have h2 := (hL p t (hI t ht) hp).2
      have htε : t + ε ∈ Icc ε S.horizon := ⟨by linarith [ht.1], by linarith [ht.2.le]⟩
      rw [show P.numericalTransport p + S.holderVelocity P ζ w (t + ε) p =
        cutoffField v S.scale w ζ (t + ε) p by
          simp only [holderVelocity, add_sub_cancel]
          exact (cutoffField_eq_transport hv hζ hr8 (hlife htε) (hsol.scale_pos _ (hlife htε))
            hp.2.le w).symm, h2]
      simp only [holderTendency]
      ring

/-- The two-point forcing does not depend on the stream of the bad term: the bad term enters the
linear and the nonlinear part with opposite signs. -/
theorem twoPointForcing_congr_stream (ζ : ℝ^2 → ℝ) (w : ℝ^2 → ℝ^2) (ψ₁ ψ₁' : ℝ → ℝ^2 → ℝ)
    (j : Fin 3) (q : ℝ^2 × ℝ^2) (t : ℝ) :
    S.twoPointForcing P D B χ ν ζ w ψ₁ j q t = S.twoPointForcing P D B χ ν ζ w ψ₁' j q t := by
  simp only [twoPointForcing, FrozenProfile.holderForcing, FrozenProfile.linearHolderForcing,
    FrozenProfile.holderNonlinearForcing]
  ring

/-- **The two-point forcing vanishes on the pairs beyond `2 S(t)`**: at every time of `[0, T₀]`,
if both points of a pair of the open quadrant lie beyond `2 S(t)`, the weighted components and the
forcings `T^E - d^N W₁` vanish at both points, and the bad term cancels. For these pairs the bound
of the forcing is the nonnegativity of the budget plus the error. -/
theorem IsSupportedHistory.twoPointForcing_eq_zero {ν₂ δ : ℝ}
    (h : S.IsSupportedHistory P D χ ν ν₂ δ) {sd : ℝ} {b : SpaceTimeBudget D}
    (hb : SpaceTimeCertificates P D sd b) (hν : 4 * b.support < ν) (hν0 : 0 < ν)
    (ζ : ℝ^2 → ℝ) (w : ℝ^2 → ℝ^2) (ψ₁ : ℝ → ℝ^2 → ℝ) (j : Fin 3) {t : ℝ}
    (ht : t ∈ Icc 0 S.horizon) {q : ℝ^2 × ℝ^2} (hq : q ∈ (EnergyComponent.holder j).domain)
    (hx : 2 * S.support t < ‖q.1‖) (hz : 2 * S.support t < ‖q.2‖) :
    S.twoPointForcing P D B χ ν ζ w ψ₁ j q t = 0 := by
  have hW : ∀ y ∈ quadrant, 2 * S.support t < ‖y‖ → (S.remainder t).component j y = 0 :=
    fun y hy hyS ↦ h.remainder_eq_zero hb hν hν0 ht hy.2 hyS j
  have hR : ∀ y ∈ quadrant, 2 * S.support t < ‖y‖ → S.holderTendency P D χ ν j y t = 0 :=
    fun y hy hyS ↦ by
      rw [holderTendency, h.remainderTendency_eq_zero hb hν hν0 ht hy.2 hyS j, hW y hy hyS]
      ring
  have h1 := hW q.1 hq.1 hx
  have h2 := hW q.2 hq.2.1 hz
  have h3 := hR q.1 hq.1 hx
  have h4 := hR q.2 hq.2.1 hz
  simp only [twoPointForcing, FrozenProfile.holderForcing, FrozenProfile.linearHolderForcing,
    FrozenProfile.holderNonlinearForcing, h1, h2, h3, h4]
  split_ifs <;> simp only [h1, h2, zero_mul, mul_zero, sub_zero, zero_sub, add_zero] <;> ring

variable (S P D B χ ν) in
/-- **The bound of the forcing of a Hölder component** with error `e`: at every time of
`[0, T₀]` at which the bootstrap premise holds, at every pair of distinct points of the open
quadrant, `μ_{h,j} |twoPointForcing| ≤ holderBudget + e`. -/
def IsTwoPointBound (ζ : ℝ^2 → ℝ) (w : ℝ^2 → ℝ^2) (ψ₁ : ℝ → ℝ^2 → ℝ) (j : Fin 3) (e : ℝ) :
    Prop :=
  ∀ t ∈ Icc 0 S.horizon, S.IsInnerPremise P B χ ν t → ∀ q ∈ (EnergyComponent.holder j).domain,
    (holderScale j : ℝ) * |S.twoPointForcing P D B χ ν ζ w ψ₁ j q t| ≤
      B.stability.holderBudget j q.1 q.2 + e

/-- A two-point bound with error `e` holds with every larger error. -/
theorem IsTwoPointBound.mono {ζ : ℝ^2 → ℝ} {w : ℝ^2 → ℝ^2} {ψ₁ : ℝ → ℝ^2 → ℝ} {j : Fin 3}
    {e e' : ℝ} (h : S.IsTwoPointBound P D B χ ν ζ w ψ₁ j e) (he : e ≤ e') :
    S.IsTwoPointBound P D B χ ν ζ w ψ₁ j e' := fun t ht hp q hq ↦
  (h t ht hp q hq).trans (add_le_add le_rfl he)

/-- **The Hölder components of the inner estimate**: from the bound of the two-point forcing with
error `e ≥ 0`, the component `EnergyComponent.holder j` has an estimate with error `e`, the
Boussinesq damping and the forcing `twoPointForcing`. -/
theorem IsBootstrapHistory.isComponentEstimate_holder {ν₂ δ : ℝ}
    (h : S.IsBootstrapHistory P D χ ν ν₂ δ) (hP : P.Spec) (C : Certificates P D B)
    (hν : 4 * B.spaceTime.support < ν) (hν0 : 0 < ν)
    {ζ : ℝ^2 → ℝ} {r : ℝ} (hζ : IsBallCutoff ζ (1 / 1024) r) (hr : 0 < r) (hr8 : r ≤ 1 / 8)
    {w : ℝ^2 → ℝ^2} {K₀ : ℝ≥0} (hwL : LipschitzWith K₀ w)
    (hw₀ : ∀ x : ℝ^2, 0 ≤ x 1 → x 0 = 0 → w x 0 = 0) (hw₁ : ∀ x : ℝ^2, x 1 = 0 → w x 1 = 0)
    (ψ₁ : ℝ → ℝ^2 → ℝ) (j : Fin 3) {e : ℝ} (he : 0 ≤ e)
    (hbound : S.IsTwoPointBound P D B χ ν ζ w ψ₁ j e) :
    S.IsComponentEstimate P B χ ν (.holder j) (P.componentDamping D B (.holder j))
      (S.twoPointForcing P D B χ ν ζ w ψ₁ j) e := by
  obtain ⟨_, _, _, _, _, T, hA, hT⟩ := h.admissible
  obtain ⟨v, hv⟩ := hA.particleField
  exact ⟨fun ε hε _ ↦ h.solvesAlongPaths_holder hP C hν hν0 hA hT hv hζ hr hr8 hwL
      hw₀ hw₁ ψ₁ j hε, fun t _ _ p _ ↦ sub_le_self _ he, fun t ht hp q hq ↦ hbound t ht hp q hq⟩

end SplitHistory

end Euler.BoundaryBlowup
