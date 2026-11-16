/-
Copyright (c) 2026 Robert Joseph George. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.ODE.Gronwall

/-!
# Forced comparison for a normalized two-component system

The system `r' = α (s-r) + f`, `s' = β (r-s) + g`, with `α, β ≥ 0`,
obeys a maximum-norm differential inequality whose only source is
`max |f| |g|`. The potentially large coefficients do not enter the bound.

The proof treats all four signed components directly and uses one-sided
slopes. It never assumes differentiability of a maximum at a tie.
-/

@[expose] public section

noncomputable section

namespace Euler.PacketComparison

open Set Filter Real
open scoped Topology

/-- The maximum norm of two real components. -/
def size (r s : ℝ → ℝ) (t : ℝ) : ℝ := max |r t| |s t|

theorem size_nonneg (r s : ℝ → ℝ) (t : ℝ) : 0 ≤ size r s t :=
  (abs_nonneg _).trans (le_max_left _ _)

private theorem eventually_lt_affine_of_hasDerivAt
    {u : ℝ → ℝ} {x M d e : ℝ}
    (hu : HasDerivAt u d x) (hux : u x ≤ M) (hd : u x = M → d < e) :
    ∀ᶠ y in 𝓝[>] x, u y < M + e * (y - x) := by
  rcases hux.lt_or_eq with hlt | heq
  · have hc : ContinuousAt (fun y ↦ u y - e * (y - x)) x :=
      hu.continuousAt.sub (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))
    have hev : ∀ᶠ y in 𝓝 x, u y - e * (y - x) < M :=
      hc (Iio_mem_nhds (by simpa using hlt))
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with y hy
    linarith
  · have hev : ∀ᶠ y in 𝓝[>] x, slope u x y < e :=
      ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl x)).mp
        (hu.hasDerivWithinAt : HasDerivWithinAt u d (Ioi x) x))
        (Iio_mem_nhds (hd heq))
    filter_upwards [hev, self_mem_nhdsWithin] with y hy hxy
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hxy)] at hy
    linarith

/-- At every point, the upper right slope of the normalized maximum norm is
at most the maximum norm of the forcing. -/
theorem size_slope_le_forcing
    {r s : ℝ → ℝ} {x α β f g : ℝ}
    (hr : HasDerivAt r (α * (s x - r x) + f) x)
    (hs : HasDerivAt s (β * (r x - s x) + g) x)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ∀ e, max |f| |g| < e →
      ∀ᶠ y in 𝓝[>] x, slope (size r s) x y < e := by
  intro e he
  let M := size r s x
  have hrM : r x ≤ M := (le_abs_self _).trans (le_max_left _ _)
  have hnrM : -r x ≤ M := (neg_le_abs _).trans (le_max_left _ _)
  have hsM : s x ≤ M := (le_abs_self _).trans (le_max_right _ _)
  have hnsM : -s x ≤ M := (neg_le_abs _).trans (le_max_right _ _)
  have hf : f < e := ((le_abs_self _).trans (le_max_left _ _)).trans_lt he
  have hnf : -f < e := ((neg_le_abs _).trans (le_max_left _ _)).trans_lt he
  have hg : g < e := ((le_abs_self _).trans (le_max_right _ _)).trans_lt he
  have hng : -g < e := ((neg_le_abs _).trans (le_max_right _ _)).trans_lt he
  have her := eventually_lt_affine_of_hasDerivAt (e := e) hr hrM (by
    intro heq
    have hsign : α * (s x - r x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hα (by linarith)
    linarith)
  have henr := eventually_lt_affine_of_hasDerivAt (e := e) hr.neg hnrM (by
    intro heq
    simp only [Pi.neg_apply] at heq
    have hsign : 0 ≤ α * (s x - r x) :=
      mul_nonneg hα (by linarith)
    linarith)
  have hes := eventually_lt_affine_of_hasDerivAt (e := e) hs hsM (by
    intro heq
    have hsign : β * (r x - s x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hβ (by linarith)
    linarith)
  have hens := eventually_lt_affine_of_hasDerivAt (e := e) hs.neg hnsM (by
    intro heq
    simp only [Pi.neg_apply] at heq
    have hsign : 0 ≤ β * (r x - s x) :=
      mul_nonneg hβ (by linarith)
    linarith)
  filter_upwards [her, henr, hes, hens, self_mem_nhdsWithin] with y hyr hynr hys hyns hxy
  simp only [Pi.neg_apply] at hynr hyns
  have hrabs : |r y| < M + e * (y - x) := abs_lt.mpr ⟨by linarith, hyr⟩
  have hsabs : |s y| < M + e * (y - x) := abs_lt.mpr ⟨by linarith, hys⟩
  have hb : size r s y < M + e * (y - x) := max_lt hrabs hsabs
  rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hxy)]
  change size r s y - M < e * (y - x)
  linarith

/-- Comparison with a differentiable scalar barrier. No differentiability
of `size r s` is required. -/
theorem size_le_barrier
    {r s α β f g B B' : ℝ → ℝ} {a b : ℝ}
    (hr : ∀ t ∈ Icc a b, HasDerivAt r (α t * (s t - r t) + f t) t)
    (hs : ∀ t ∈ Icc a b, HasDerivAt s (β t * (r t - s t) + g t) t)
    (hα : ∀ t ∈ Icc a b, 0 ≤ α t)
    (hβ : ∀ t ∈ Icc a b, 0 ≤ β t)
    (hB : ∀ t ∈ Icc a b, HasDerivAt B (B' t) t)
    (hinit : size r s a ≤ B a)
    (hforce : ∀ t ∈ Icc a b, max |f t| |g t| ≤ B' t) :
    ∀ t ∈ Icc a b, size r s t ≤ B t := by
  have hc : ContinuousOn (size r s) (Icc a b) :=
    (HasDerivAt.continuousOn hr).abs.sup (HasDerivAt.continuousOn hs).abs
  intro t ht
  apply image_le_of_liminf_slope_right_le_deriv_boundary hc hinit
    (HasDerivAt.continuousOn hB)
    (fun x hx ↦ (hB x (Ico_subset_Icc_self hx)).hasDerivWithinAt) ?_ ht
  intro x hx e he
  have hx' := Ico_subset_Icc_self hx
  exact (size_slope_le_forcing (hr x hx') (hs x hx') (hα x hx') (hβ x hx') e
    ((hforce x hx').trans_lt he)).frequently

/-- A relative forcing of size `K` gives growth at most `exp (K (t-a))`,
independently of the size of the cooperative coefficients. -/
theorem size_le_exp
    {r s α β f g : ℝ → ℝ} {a b K : ℝ}
    (hr : ∀ t ∈ Icc a b, HasDerivAt r (α t * (s t - r t) + f t) t)
    (hs : ∀ t ∈ Icc a b, HasDerivAt s (β t * (r t - s t) + g t) t)
    (hα : ∀ t ∈ Icc a b, 0 ≤ α t)
    (hβ : ∀ t ∈ Icc a b, 0 ≤ β t)
    (hforce : ∀ t ∈ Icc a b, max |f t| |g t| ≤ K * size r s t) :
    ∀ t ∈ Icc a b, size r s t ≤ exp (K * (t-a)) * size r s a := by
  have hc : ContinuousOn (size r s) (Icc a b) :=
    (HasDerivAt.continuousOn hr).abs.sup (HasDerivAt.continuousOn hs).abs
  have hbound := le_gronwallBound_of_liminf_deriv_right_le
    (f' := fun t ↦ max |f t| |g t|) (K := K) (ε := 0) hc
    (fun x hx e he ↦ by
      have hx' := Ico_subset_Icc_self hx
      simpa only [slope_def_field, div_eq_mul_inv, mul_comm] using
        (size_slope_le_forcing (hr x hx') (hs x hx') (hα x hx') (hβ x hx') e he).frequently)
    (le_refl (size r s a)) (fun x hx ↦ by simpa using hforce x (Ico_subset_Icc_self hx))
  intro t ht
  simpa [gronwallBound_ε0, mul_comm] using hbound t ht

/-- Difference from an unforced trajectory. The initial error is propagated
without loss, and forcing contributes exactly the exponential increment. -/
theorem difference_size_le_exp
    {r s u v α β f g : ℝ → ℝ} {a b K : ℝ}
    (hr : ∀ t ∈ Icc a b, HasDerivAt r (α t * (s t - r t) + f t) t)
    (hs : ∀ t ∈ Icc a b, HasDerivAt s (β t * (r t - s t) + g t) t)
    (hu : ∀ t ∈ Icc a b, HasDerivAt u (α t * (v t - u t)) t)
    (hv : ∀ t ∈ Icc a b, HasDerivAt v (β t * (u t - v t)) t)
    (hα : ∀ t ∈ Icc a b, 0 ≤ α t)
    (hβ : ∀ t ∈ Icc a b, 0 ≤ β t)
    (hK : 0 ≤ K)
    (hforce : ∀ t ∈ Icc a b, max |f t| |g t| ≤ K * size r s t) :
    ∀ t ∈ Icc a b,
      size (fun t ↦ r t - u t) (fun t ↦ s t - v t) t ≤
        size (fun t ↦ r t - u t) (fun t ↦ s t - v t) a +
          (exp (K * (t-a)) - 1) * size r s a := by
  have hgrowth := size_le_exp hr hs hα hβ hforce
  refine size_le_barrier (α := α) (β := β) (f := f) (g := g)
    (B' := fun t ↦ K * (exp (K * (t-a)) * size r s a))
    (fun t ht ↦ ((hr t ht).sub (hu t ht)).congr_deriv (by ring))
    (fun t ht ↦ ((hs t ht).sub (hv t ht)).congr_deriv (by ring))
    hα hβ ?_ ?_ ?_
  · intro t ht
    have hd : HasDerivAt (fun x ↦ exp (K * (x-a))) (K * exp (K * (t-a))) t := by
      convert (((hasDerivAt_id t).sub_const a).const_mul K).exp using 1 <;>
        simp only [id_eq, mul_one]; ring
    exact ((((hd.sub_const 1).mul_const (size r s a)).const_add
      (size (fun t ↦ r t - u t) (fun t ↦ s t - v t) a))).congr_deriv (by ring)
  · simp [size]
  · intro t ht
    exact (hforce t ht).trans (mul_le_mul_of_nonneg_left (hgrowth t ht) hK)

end Euler.PacketComparison
