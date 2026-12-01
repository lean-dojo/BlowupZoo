/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Upstream.PDEAtlas.Analysis.Calculus.Bogovskii.Chain

/-!
# Bogovskii's operator on a shell

## Motivation

On the shell `R r₁ < |x| < R r₂` of `ℝⁿ`, can one solve `div w = g` for smooth `g` of mean zero
with `w` supported in the same shell and `‖w‖_q ≤ C R ‖g‖_q`, with `C` independent of `R`?

## The idea

A shell is not star-shaped, but a cap of it is. Cut the shell by the half-space `⟪x, u⟫ > c` for a
unit vector `u`. If `c > r₁² / t`, the cap is star-shaped about a small ball around `t u`: a
segment from that ball to a point of the cap stays in the half-space and in the outer ball, both
convex, and it stays outside the inner ball because its two ends have inner product at least
`r₁²`. The `2n` axis directions `±eᵢ` give caps that cover the shell as soon as `c < r₁ / √n`,
because some coordinate of `x` is at least `|x| / √n` in absolute value. Both conditions on `c`
can be met when `√n r₁ < r₂`. Consecutive directions in the order
`e₀, …, e_{n-1}, -e₀, …, -e_{n-1}` are orthogonal, so the caps overlap around the midpoints, and
the chain construction of `BogovskiiChain` applies. The factor `R` comes from the dilation.

## Main results

* `starConvex_shellCap` (all real inner product spaces): a cap of a shell is star-shaped about
  every point of a small ball around `t u`.
* `nonempty_bogovskiiChain_shell` (all `n ≥ 2`, all shells with `√n r₁ < r₂`): the shell has a
  chain of star-shaped pieces.
* `exists_bogovskii_shell` (the same family, all `R > 0`, all `1 ≤ q ≤ ∞`): an operator `B R` on
  the shell `R r₁ < |x| < R r₂` with `B R g` smooth, supported in the shell, `∇· (B R g) = g` for
  `g` of mean zero, and `‖B R g‖_q ≤ C R ‖g‖_q`.

## Relations

Uses `BogovskiiChain.scaled` and its four properties. The shell `R < |x| < 2R` of `ℝ³` that
localizes the datum of Hou, Wang and Yang is the instance `n = 3`, `r₁ = 1`, `r₂ = 2`
(`√3 < 2`); `NavierStokes.Nonuniqueness.Exact.exists_bogovskii_annulus` states it. The planar
annulus of `BoussinesqBlowup.Lit.BogovskiiAnnulus` treats every `r₁ < r₂` in the plane with
finer caps.

## What stays open

Thin shells, `r₂ ≤ √n r₁`, need more directions than the `2n` axis directions. The planar file
does this for `n = 2`; the general case is not written.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff ENNReal NNReal

namespace BoussinesqBlowup.Lit.CalderonZygmund

/-! ## Shells and caps -/

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The open shell `r₁ < |x| < r₂`. -/
def shell (r₁ r₂ : ℝ) : Set E := {x | r₁ < ‖x‖ ∧ ‖x‖ < r₂}

/-- The cap of the shell `r₁ < |x| < r₂` beyond the hyperplane `⟪x, u⟫ = c`. -/
def shellCap (r₁ r₂ c : ℝ) (u : E) : Set E := {x | r₁ < ‖x‖ ∧ ‖x‖ < r₂ ∧ c < inner ℝ x u}

/-- A cap of the shell lies in the shell. -/
theorem shellCap_subset_shell (r₁ r₂ c : ℝ) (u : E) : shellCap r₁ r₂ c u ⊆ shell r₁ r₂ :=
  fun _ hx ↦ ⟨hx.1, hx.2.1⟩

/-- The shell `R r₁ < |x| < R r₂` is the dilation by `R` of the shell `r₁ < |x| < r₂`. -/
theorem preimage_inv_smul_shell {R : ℝ} (hR : 0 < R) (r₁ r₂ : ℝ) :
    (fun x : E ↦ R⁻¹ • x) ⁻¹' shell r₁ r₂ = shell (R * r₁) (R * r₂) := by
  ext x
  simp only [shell, mem_preimage, mem_ofPred_eq, norm_smul, norm_inv, Real.norm_of_nonneg hR.le]
  rw [lt_inv_mul_iff₀ hR, inv_mul_lt_iff₀ hR]

/-- A segment avoids the inner ball: if `p` and `x` lie outside the closed ball of radius `r` and
`r² ≤ ⟪p, x⟫`, then so does every point of the segment from `p` to `x`. -/
theorem norm_gt_of_mem_segment {r : ℝ} (hr : 0 ≤ r) {p x : E} (hp : r < ‖p‖) (hx : r < ‖x‖)
    (hpx : r ^ 2 ≤ inner ℝ p x) {y : E} (hy : y ∈ segment ℝ p x) : r < ‖y‖ := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy
  have hn : ‖a • p + b • x‖ ^ 2 = a ^ 2 * ‖p‖ ^ 2 + 2 * (a * b) * inner ℝ p x +
      b ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    ring
  have hp2 : r ^ 2 < ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
  have hx2 : r ^ 2 < ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have key : r ^ 2 < ‖a • p + b • x‖ ^ 2 := by
    rw [hn]
    rcases ha.eq_or_lt with h0 | ha'
    · subst h0
      have hb1 : b = 1 := by linarith
      subst hb1
      nlinarith
    · have hb1 : b = 1 - a := by linarith
      subst hb1
      nlinarith [mul_pos (pow_pos ha' 2) (sub_pos.2 hp2),
        mul_nonneg (mul_nonneg ha hb) (sub_nonneg.2 hpx),
        mul_nonneg (sq_nonneg (1 - a)) (sub_nonneg.2 hx2.le)]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) key

/-- A ball of radius `ε` around `t w` lies in the cap of direction `u`, when `w` and `u` are unit
vectors with `⟪w, u⟫ ≥ κ`, the ball fits between the two spheres, and `c < t κ - ε`. -/
theorem closedBall_subset_shellCap {r₁ r₂ c t ε κ : ℝ} {u w : E} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hwu : κ ≤ inner ℝ w u) (ht : 0 < t) (h1 : r₁ < t - ε) (h2 : t + ε < r₂)
    (h3 : c < t * κ - ε) : closedBall (t • w) ε ⊆ shellCap r₁ r₂ c u := by
  intro p hp
  rw [mem_closedBall, dist_eq_norm] at hp
  have htw : ‖t • w‖ = t := by rw [norm_smul, hw, mul_one, Real.norm_of_nonneg ht.le]
  have h1' : t - ‖p‖ ≤ ‖p - t • w‖ := by
    have h := norm_sub_norm_le (t • w) p
    rwa [htw, norm_sub_rev] at h
  have h2' : ‖p‖ ≤ t + ‖p - t • w‖ := by
    have h := norm_add_le (t • w) (p - t • w)
    rwa [add_sub_cancel, htw] at h
  have h3' : inner ℝ p u = t * inner ℝ w u + inner ℝ (p - t • w) u := by
    rw [← real_inner_smul_left, ← inner_add_left, add_sub_cancel]
  have h4 : |inner ℝ (p - t • w) u| ≤ ‖p - t • w‖ * ‖u‖ := abs_real_inner_le_norm _ _
  rw [hu, mul_one] at h4
  have h5 := neg_le_of_abs_le h4
  have h6 := mul_le_mul_of_nonneg_left hwu ht.le
  exact ⟨by linarith, by linarith, by rw [h3']; linarith⟩

/-- **A cap of a shell is star-shaped.** If the closed ball of radius `ε` around `t u` lies in the
cap of direction `u` and `r₁² + ε r₂ ≤ t c`, then the cap is star-shaped about every point of
that ball. -/
theorem starConvex_shellCap {r₁ r₂ c t ε : ℝ} {u p : E} (hr₁ : 0 < r₁) (hε : 0 ≤ ε) (ht : 0 < t)
    (hball : closedBall (t • u) ε ⊆ shellCap r₁ r₂ c u) (hkey : r₁ ^ 2 + ε * r₂ ≤ t * c)
    (hp : p ∈ closedBall (t • u) ε) : StarConvex ℝ p (shellCap r₁ r₂ c u) := by
  intro x hx a b ha hb hab
  obtain ⟨hp1, hp2, hp3⟩ := hball hp
  obtain ⟨hx1, hx2, hx3⟩ := hx
  rw [mem_closedBall, dist_eq_norm] at hp
  have hdec : inner ℝ p x = t * inner ℝ x u + inner ℝ (p - t • u) x := by
    rw [real_inner_comm u x, ← real_inner_smul_left, ← inner_add_left, add_sub_cancel]
  have hcs : |inner ℝ (p - t • u) x| ≤ ‖p - t • u‖ * ‖x‖ := abs_real_inner_le_norm _ _
  have hpx : r₁ ^ 2 ≤ inner ℝ p x := by
    rw [hdec]
    have h5 := neg_le_of_abs_le hcs
    nlinarith [norm_nonneg x, mul_le_mul hp hx2.le (norm_nonneg _) hε,
      mul_le_mul_of_nonneg_left hx3.le ht.le]
  have hlin : IsLinearMap ℝ (fun x : E ↦ inner ℝ x u) :=
    ⟨fun x y ↦ inner_add_left x y u, fun a x ↦ real_inner_smul_left x u a⟩
  refine ⟨?_, ?_, ?_⟩
  · exact norm_gt_of_mem_segment hr₁.le hp1 hx1 hpx ⟨a, b, ha, hb, hab, rfl⟩
  · exact mem_ball_zero_iff.1 ((convex_ball (0 : E) r₂) (mem_ball_zero_iff.2 hp2)
      (mem_ball_zero_iff.2 hx2) ha hb hab)
  · exact (convex_halfSpace_gt hlin c) hp3 hx3 ha hb hab

end Geometry

/-! ## The parameters of the caps -/

/-- The radius `t` of the centres, the height `c` of the caps and the radius `ε` of the bumps.
Here `s` stands for `√n` and `μ` for the inner product `1/√2` of a midpoint with its two
directions. -/
theorem exists_shell_parameters {r₁ r₂ s μ : ℝ} (hr₁ : 0 < r₁) (hs : 1 ≤ s) (hμ : 0 < μ)
    (hsμ : 1 ≤ s * μ) (hr : s * r₁ < r₂) :
    ∃ c t ε : ℝ, 0 < ε ∧ 0 < t ∧ c * s < r₁ ∧ r₁ < t - ε ∧ t + ε < r₂ ∧ c < t * μ - ε ∧
      r₁ ^ 2 + ε * r₂ ≤ t * c := by
  have hs0 : 0 < s := by linarith
  have hsr : r₁ ≤ s * r₁ := by nlinarith
  obtain ⟨t, ht1, ht2⟩ : ∃ t, s * r₁ < t ∧ t < r₂ := ⟨(s * r₁ + r₂) / 2, by linarith, by linarith⟩
  have ht0 : 0 < t := by linarith
  have hr₂ : 0 < r₂ := by linarith
  obtain ⟨c, hc⟩ : ∃ c, c = r₁ * (t + s * r₁) / (2 * s * t) := ⟨_, rfl⟩
  have hcs : c * s = r₁ * (t + s * r₁) / (2 * t) := by
    rw [hc]
    field_simp
  have hcs' : c * s < r₁ := by
    rw [hcs, div_lt_iff₀ (by positivity)]
    nlinarith
  have htc : t * c = r₁ ^ 2 + r₁ * (t - s * r₁) / (2 * s) := by
    rw [hc]
    field_simp
    ring
  have hgap : 0 < r₁ * (t - s * r₁) / (2 * s) := by
    have := sub_pos.2 ht1
    positivity
  have hcμ : c < t * μ := by
    have h1 : r₁ ≤ r₁ * (s * μ) := le_mul_of_one_le_right hr₁.le hsμ
    have h2 : s * r₁ * μ < t * μ := mul_lt_mul_of_pos_right ht1 hμ
    have h3 : t * μ ≤ t * μ * s := le_mul_of_one_le_right (by positivity) hs
    exact lt_of_mul_lt_mul_right (by nlinarith) hs0.le
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (min ((t - r₁) / 2) ((r₂ - t) / 2))
    (min ((t * μ - c) / 2) (r₁ * (t - s * r₁) / (2 * s) / r₂)) := ⟨_, rfl⟩
  have e1 : ε ≤ (t - r₁) / 2 := hε ▸ (min_le_left _ _).trans (min_le_left _ _)
  have e2 : ε ≤ (r₂ - t) / 2 := hε ▸ (min_le_left _ _).trans (min_le_right _ _)
  have e3 : ε ≤ (t * μ - c) / 2 := hε ▸ (min_le_right _ _).trans (min_le_left _ _)
  have e4 : ε ≤ r₁ * (t - s * r₁) / (2 * s) / r₂ :=
    hε ▸ (min_le_right _ _).trans (min_le_right _ _)
  have e0 : 0 < ε :=
    hε ▸ lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by positivity))
  have e4' := (le_div_iff₀ hr₂).1 e4
  exact ⟨c, t, ε, e0, ht0, hcs', by linarith, by linarith, by linarith, by rw [htc]; linarith⟩

/-! ## The axis directions of `ℝⁿ` -/

section Axis

variable (n : ℕ) [NeZero n]

/-- The axis directions `e₀, …, e_{n-1}, -e₀, …, -e_{n-1}` of `ℝⁿ`: the index is read modulo `n`
and the sign is `+` for `k < n`. -/
def axisDir (k : ℕ) : En n :=
  (if k < n then (1 : ℝ) else -1) • EuclideanSpace.single (Fin.ofNat n k) (1 : ℝ)

/-- The unit vector halfway between two consecutive axis directions. -/
def axisMid (k : ℕ) : En n :=
  (√2 : ℝ)⁻¹ • (axisDir n k + axisDir n (k + 1))

/-- The axis directions are unit vectors. -/
theorem norm_axisDir (k : ℕ) : ‖axisDir n k‖ = 1 := by
  unfold axisDir
  rw [norm_smul, PiLp.norm_single]
  split_ifs <;> simp

/-- The inner product with an axis direction is a coordinate, up to the sign. -/
theorem inner_axisDir (x : En n) (k : ℕ) :
    inner ℝ x (axisDir n k) = (if k < n then (1 : ℝ) else -1) * x (Fin.ofNat n k) := by
  unfold axisDir
  rw [real_inner_smul_right, EuclideanSpace.inner_single_right]
  simp

/-- Some axis direction sees at least the fraction `1/√n` of the norm. -/
theorem exists_norm_le_sqrt_mul_inner_axisDir (x : En n) :
    ∃ k < 2 * n, ‖x‖ ≤ √(n : ℝ) * inner ℝ x (axisDir n k) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨i, hi⟩ : ∃ i : Fin n, ‖x‖ ^ 2 ≤ n * x i ^ 2 := by
    by_contra h
    push Not at h
    have hsum : ∑ i : Fin n, (n : ℝ) * x i ^ 2 < ∑ _i : Fin n, ‖x‖ ^ 2 :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i _ ↦ h i
    rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    exact lt_irrefl _ hsum
  have hsq : ‖x‖ ≤ √(n : ℝ) * |x i| := by
    rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_sq (abs_nonneg (x i)),
      ← Real.sqrt_mul (Nat.cast_nonneg n), sq_abs]
    exact Real.sqrt_le_sqrt hi
  have hi' : Fin.ofNat n i = i := Fin.ext (by simp)
  have hi'' : Fin.ofNat n (n + i) = i := Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
  rcases le_total 0 (x i) with h0 | h0
  · refine ⟨i, by omega, ?_⟩
    rw [inner_axisDir, ite_eq_left i.isLt, one_mul, hi']
    rwa [abs_of_nonneg h0] at hsq
  · refine ⟨n + i, by omega, ?_⟩
    rw [inner_axisDir, ite_eq_right (by omega), hi'', neg_one_mul]
    rwa [abs_of_nonpos h0] at hsq

variable {n}

/-- Consecutive axis directions are orthogonal, in dimension at least two. -/
theorem inner_axisDir_succ (hn : 2 ≤ n) (k : ℕ) :
    inner ℝ (axisDir n k) (axisDir n (k + 1)) = 0 := by
  have hne : Fin.ofNat n (k + 1) ≠ Fin.ofNat n k := fun h ↦ by
    have hmod : k ≡ k + 1 [MOD n] := by
      have := congrArg Fin.val h
      simp only [Fin.val_ofNat] at this
      exact this.symm
    have hdvd := (Nat.modEq_iff_dvd' (Nat.le_succ k)).1 hmod
    rw [show k.succ - k = 1 by omega] at hdvd
    have := Nat.le_of_dvd one_pos hdvd
    omega
  have h0 : (axisDir n k) (Fin.ofNat n (k + 1)) = 0 := by
    unfold axisDir
    rw [PiLp.smul_apply, PiLp.single_eq_of_ne 2 hne, smul_zero]
  rw [inner_axisDir, h0, mul_zero]

/-- The direction halfway between two consecutive axis directions is a unit vector. -/
theorem norm_axisMid (hn : 2 ≤ n) (k : ℕ) : ‖axisMid n k‖ = 1 := by
  have h2 : ‖axisDir n k + axisDir n (k + 1)‖ = √2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real, inner_axisDir_succ hn, norm_axisDir,
      norm_axisDir]
    norm_num
  rw [axisMid, norm_smul, h2, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
    inv_mul_cancel₀ (by positivity)]

/-- The halfway direction makes the angle `π/4` with the first axis direction. -/
theorem inner_axisMid_left (hn : 2 ≤ n) (k : ℕ) :
    inner ℝ (axisMid n k) (axisDir n k) = (√2 : ℝ)⁻¹ := by
  have h := inner_axisDir_succ hn k
  rw [real_inner_comm] at h
  rw [axisMid, real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, norm_axisDir, h]
  norm_num

/-- The halfway direction makes the angle `π/4` with the second axis direction. -/
theorem inner_axisMid_right (hn : 2 ≤ n) (k : ℕ) :
    inner ℝ (axisMid n k) (axisDir n (k + 1)) = (√2 : ℝ)⁻¹ := by
  rw [axisMid, real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, norm_axisDir,
    inner_axisDir_succ hn]
  norm_num

end Axis

/-! ## Bumps and partitions of unity -/

variable {n : ℕ}

/-- A smooth bump of mass one supported in the closed ball of radius `ε` around `c`. -/
theorem exists_bump_integral_one (c : En n) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : En n → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ closedBall c ε ∧
      ∫ x, φ x = 1 := by
  let f : ContDiffBump c := ⟨ε / 2, ε, by positivity, by linarith⟩
  exact ⟨f.normed volume, f.contDiff_normed, f.hasCompactSupport_normed,
    by rw [f.tsupport_normed_eq], f.integral_normed⟩

/-- A smooth partition of unity on a compact set, subordinate to a finite open cover indexed by
`k < N`, with values in `[0, 1]`. The functions with `k ≥ N` vanish. -/
theorem exists_smooth_partition {K : Set (En n)} (hK : IsCompact K) (N : ℕ) (U : ℕ → Set (En n))
    (hU : ∀ k, IsOpen (U k)) (hcov : K ⊆ ⋃ k ∈ Finset.range N, U k) :
    ∃ χ : ℕ → En n → ℝ, (∀ k, ContDiff ℝ ∞ (χ k) ∧ tsupport (χ k) ⊆ U k ∧ ∀ x, |χ k x| ≤ 1) ∧
      ∀ x ∈ K, ∑ k ∈ Finset.range N, χ k x = 1 := by
  classical
  have hcov' : K ⊆ ⋃ i : Fin N, U i.val := fun x hx ↦ by
    obtain ⟨k, hk, hkx⟩ := mem_iUnion₂.1 (hcov hx)
    exact mem_iUnion.2 ⟨⟨k, Finset.mem_range.1 hk⟩, hkx⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (modelWithCornersSelf ℝ (En n))
    hK.isClosed (fun i : Fin N ↦ U i.val) (fun i ↦ hU i.val) hcov'
  refine ⟨fun k ↦ if h : k < N then (f ⟨k, h⟩ : En n → ℝ) else 0, fun k ↦ ?_, fun x hx ↦ ?_⟩
  · by_cases h : k < N
    · simp only [dite_eq_left h]
      exact ⟨contMDiff_iff_contDiff.1 (f ⟨k, h⟩).contMDiff, hf ⟨k, h⟩, fun x ↦
        abs_le.2 ⟨by linarith [f.nonneg ⟨k, h⟩ x], f.le_one ⟨k, h⟩ x⟩⟩
    · simp only [dite_eq_right h]
      refine ⟨contDiff_const, ?_, fun x ↦ by simp⟩
      rw [tsupport_zero]
      exact empty_subset _
  · have h1 := f.sum_eq_one hx
    rw [finsum_eq_sum_of_fintype] at h1
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (if h : k < N then (f ⟨k, h⟩ : En n → ℝ) else 0) x) N,
      ← h1]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [dite_eq_left i.isLt]

/-! ## The chain of a shell and its operator -/

/-- **A shell with `√n r₁ < r₂` is a chain of star-shaped caps**, in dimension `n ≥ 2`: the
`2n` caps in the axis directions, with the bumps at the centres `t u_k` and at the midpoints. -/
theorem nonempty_bogovskiiChain_shell (hn : 2 ≤ n) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr : √(n : ℝ) * r₁ < r₂) : Nonempty (BogovskiiChain (shell r₁ r₂ : Set (En n))) := by
  have : NeZero n := ⟨by omega⟩
  have hs1 : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast (by omega : 1 ≤ n))
  have hμ : (0 : ℝ) < (√2)⁻¹ := by positivity
  have hsμ : 1 ≤ √(n : ℝ) * (√2)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hμ1 : (√2 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 one_le_two)
  obtain ⟨c, t, ε, hε, ht, hcs, h1, h2, h3, hkey⟩ := exists_shell_parameters hr₁ hs1 hμ hsμ hr
  have h3' : c < t * 1 - ε := by nlinarith
  have hball (k : ℕ) : closedBall (t • axisDir n k) ε ⊆ shellCap r₁ r₂ c (axisDir n k) :=
    closedBall_subset_shellCap (norm_axisDir n k) (norm_axisDir n k)
      (by rw [real_inner_self_eq_norm_sq, norm_axisDir]; norm_num) ht h1 h2 h3'
  have hmidL (k : ℕ) : closedBall (t • axisMid n k) ε ⊆ shellCap r₁ r₂ c (axisDir n k) :=
    closedBall_subset_shellCap (norm_axisDir n k) (norm_axisMid hn k)
      (inner_axisMid_left hn k).ge ht h1 h2 h3
  have hmidR (k : ℕ) : closedBall (t • axisMid n k) ε ⊆ shellCap r₁ r₂ c (axisDir n (k + 1)) :=
    closedBall_subset_shellCap (norm_axisDir n (k + 1)) (norm_axisMid hn k)
      (inner_axisMid_right hn k).ge ht h1 h2 h3
  choose φ hφ using fun k : ℕ ↦ exists_bump_integral_one (t • axisDir n k) hε
  choose θ hθ using fun k : ℕ ↦ exists_bump_integral_one (t • axisMid n k) hε
  have hK : IsCompact {x : En n | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂} :=
    Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const))
      ((Metric.isBounded_closedBall (x := (0 : En n)) (r := r₂)).subset
        fun x hx ↦ mem_closedBall_zero_iff.2 hx.2)
  have hU (k : ℕ) : IsOpen {x : En n | c < inner ℝ x (axisDir n k)} :=
    isOpen_lt continuous_const (continuous_id.inner continuous_const)
  have hcov : {x : En n | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂} ⊆
      ⋃ k ∈ Finset.range (2 * n), {x : En n | c < inner ℝ x (axisDir n k)} := fun x hx ↦ by
    obtain ⟨k, hk, hkx⟩ := exists_norm_le_sqrt_mul_inner_axisDir n x
    refine mem_iUnion₂.2 ⟨k, Finset.mem_range.2 hk, ?_⟩
    have hlt : c * √(n : ℝ) < inner ℝ x (axisDir n k) * √(n : ℝ) := by linarith [hx.1]
    exact lt_of_mul_lt_mul_right hlt (Real.sqrt_nonneg _)
  obtain ⟨χ, hχ, hχsum⟩ := exists_smooth_partition hK (2 * n) _ hU hcov
  refine ⟨{
    N := 2 * n, D := fun k ↦ shellCap r₁ r₂ c (axisDir n k), φ := φ, θ := θ, χ := χ,
    radius := r₂
    subset_closedBall := fun x hx ↦ mem_closedBall_zero_iff.2 hx.2.le
    D_subset := fun k _ ↦ shellCap_subset_shell _ _ _ _
    D_star := fun k _ w hw ↦
      starConvex_shellCap hr₁ hε.le ht (hball k) hkey ((hφ k).2.2.1 hw)
    φ_smooth := fun k ↦ (hφ k).1
    φ_compact := fun k ↦ (hφ k).2.1
    φ_integral := fun k _ ↦ (hφ k).2.2.2
    θ_smooth := fun k ↦ (hθ k).1
    θ_compact := fun k ↦ (hθ k).2.1
    θ_integral := fun k ↦ (hθ k).2.2.2
    θ_subset := fun k _ ↦ (hθ k).2.2.1.trans (hmidL k)
    θ_subset_succ := fun k _ ↦ ?_
    χ_smooth := fun k ↦ (hχ k).1
    χ_abs_le := fun k ↦ (hχ k).2.2
    χ_subset := fun k _ x hx ↦ ⟨hx.2.1, hx.2.2, (hχ k).2.1 hx.1⟩
    χ_sum := fun x hx ↦ hχsum x ⟨hx.1.le, hx.2.le⟩ }⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact (hθ 0).2.2.1.trans (hmidL 0)
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    exact (hθ j).2.2.1.trans (hmidR j)

/-- **Bogovskii's operator on the shells `R r₁ < |x| < R r₂`**, for `n ≥ 2` and `√n r₁ < r₂`.
There is a family `B R` such that, for every `R > 0` and every smooth `g` that lives in the shell,
`B R g` is smooth with compact support in the shell and, if `g` has mean zero, `∇· (B R g) = g`.
For every `1 ≤ q ≤ ∞` there is `C`, independent of `R`, with `‖B R g‖_q ≤ C R ‖g‖_q`. -/
theorem exists_bogovskii_shell (hn : 2 ≤ n) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr : √(n : ℝ) * r₁ < r₂) :
    ∃ B : ℝ → (En n → ℝ) → En n → En n,
      (∀ R : ℝ, 0 < R → ∀ g : En n → ℝ, ContDiff ℝ ∞ g →
        tsupport g ⊆ shell (R * r₁) (R * r₂) →
          ContDiff ℝ ∞ (B R g) ∧ HasCompactSupport (B R g) ∧
            tsupport (B R g) ⊆ shell (R * r₁) (R * r₂) ∧
            ((∫ x, g x = 0) → ∀ x, PDE.divergence (B R g) x = g x)) ∧
      ∀ q : ℝ≥0∞, 1 ≤ q → ∃ C : ℝ≥0, ∀ R : ℝ, 0 < R → ∀ g : En n → ℝ, ContDiff ℝ ∞ g →
        tsupport g ⊆ shell (R * r₁) (R * r₂) →
          eLpNorm (B R g) q volume ≤ C * ENNReal.ofReal R * eLpNorm g q volume := by
  obtain ⟨d⟩ := nonempty_bogovskiiChain_shell hn hr₁ hr
  refine ⟨d.scaled, fun R hR g hg hgΩ ↦ ?_, fun q hq ↦ ?_⟩
  · rw [← preimage_inv_smul_shell hR] at hgΩ ⊢
    exact ⟨d.contDiff_scaled hR hg hgΩ, (d.tsupport_scaled_subset hR hg hgΩ).1,
      (d.tsupport_scaled_subset hR hg hgΩ).2, d.divergence_scaled hR hg hgΩ⟩
  · obtain ⟨C, hC⟩ := d.exists_eLpNorm_scaled_le q hq
    exact ⟨C, fun R hR g hg hgΩ ↦ hC R hR g hg (by rwa [preimage_inv_smul_shell hR])⟩

end BoussinesqBlowup.Lit.CalderonZygmund
