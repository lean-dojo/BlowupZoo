/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import Mathlib.Analysis.ODE.Gronwall

/-!
# The maximum norm of a planar linear system with a dominant diagonal

General; to move to PDEAtlas.

Let `x` and `y` solve `x' = b y - a x + f`, `y' = c x - d y + g` on `[t₀, t₁]`, with coefficients
that depend on time and satisfy `|b| ≤ a` and `|c| ≤ d`. Then the maximum norm `max |x| |y|` grows
only through the forcing: if `max |f| |g| ≤ K max |x| |y| + ε`, it is at most Grönwall's bound for
`K` and `ε` (`maxNorm_le_gronwallBound`). The coefficients `a`, `b`, `c`, `d` do not enter the
bound, and no continuity of them is assumed. This holds for all real functions with these
properties.

The maximum of two differentiable functions need not be differentiable where they are equal, so
the proof bounds the right slopes of the maximum norm (`eventually_slope_maxNorm_lt`) and applies
Mathlib's Grönwall inequality for such slopes.
-/

@[expose] public section

noncomputable section

namespace PDE.Analysis.ODE

open Set Filter Real
open scoped Topology

/-- The maximum norm `max |x t| |y t|` of two real functions at time `t`. -/
def maxNorm (x y : ℝ → ℝ) (t : ℝ) : ℝ := max |x t| |y t|

/-- If `u` has derivative `d` at `t`, `u t ≤ M`, and `d < e` when `u t = M`, then
`u τ < M + e (τ - t)` for `τ` to the right of `t` and near `t`. -/
private theorem eventually_lt_affine {u : ℝ → ℝ} {t M d e : ℝ}
    (hu : HasDerivAt u d t) (hut : u t ≤ M) (hd : u t = M → d < e) :
    ∀ᶠ τ in 𝓝[>] t, u τ < M + e * (τ - t) := by
  rcases hut.lt_or_eq with hlt | heq
  · have hc : ContinuousAt (fun τ ↦ u τ - e * (τ - t)) t :=
      hu.continuousAt.sub (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))
    have hev : ∀ᶠ τ in 𝓝 t, u τ - e * (τ - t) < M := hc (Iio_mem_nhds (by simpa using hlt))
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds] with τ hτ
    linarith
  · filter_upwards [((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp
      (hu.hasDerivWithinAt : HasDerivWithinAt u d (Ioi t) t)) (Iio_mem_nhds (hd heq)),
      self_mem_nhdsWithin] with τ hτ htτ
    have h : slope u t τ < e := hτ
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr htτ)] at h
    linarith

/-- At a point where `x' = b y - a x + f` and `y' = c x - d y + g` with `|b| ≤ a` and `|c| ≤ d`,
the right slopes of the maximum norm near that point are below every `e > max |f| |g|`. -/
theorem eventually_slope_maxNorm_lt {x y : ℝ → ℝ} {t a b c d f g e : ℝ}
    (hx : HasDerivAt x (b * y t - a * x t + f) t) (hy : HasDerivAt y (c * x t - d * y t + g) t)
    (hb : |b| ≤ a) (hc : |c| ≤ d) (he : max |f| |g| < e) :
    ∀ᶠ τ in 𝓝[>] t, slope (maxNorm x y) t τ < e := by
  have hxM : |x t| ≤ maxNorm x y t := le_max_left _ _
  have hyM : |y t| ≤ maxNorm x y t := le_max_right _ _
  have hf := abs_lt.mp ((le_max_left _ _).trans_lt he)
  have hg := abs_lt.mp ((le_max_right _ _).trans_lt he)
  have hby := abs_le.mp ((abs_mul b (y t)).le.trans
    (mul_le_mul hb hyM (abs_nonneg _) ((abs_nonneg b).trans hb)))
  have hcx := abs_le.mp ((abs_mul c (x t)).le.trans
    (mul_le_mul hc hxM (abs_nonneg _) ((abs_nonneg c).trans hc)))
  have h₁ := eventually_lt_affine (e := e) hx ((le_abs_self _).trans hxM) fun h ↦ by
    rw [h]; linarith
  have h₂ := eventually_lt_affine (e := e) hx.neg ((neg_le_abs _).trans hxM) fun h ↦ by
    rw [show x t = -maxNorm x y t from neg_eq_iff_eq_neg.mp h]; linarith
  have h₃ := eventually_lt_affine (e := e) hy ((le_abs_self _).trans hyM) fun h ↦ by
    rw [h]; linarith
  have h₄ := eventually_lt_affine (e := e) hy.neg ((neg_le_abs _).trans hyM) fun h ↦ by
    rw [show y t = -maxNorm x y t from neg_eq_iff_eq_neg.mp h]; linarith
  filter_upwards [h₁, h₂, h₃, h₄, self_mem_nhdsWithin] with τ k₁ k₂ k₃ k₄ hτ
  simp only [Pi.neg_apply] at k₂ k₄
  rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hτ)]
  linarith [show maxNorm x y τ < maxNorm x y t + e * (τ - t) from
    max_lt (abs_lt.mpr ⟨by linarith, k₁⟩) (abs_lt.mpr ⟨by linarith, k₃⟩)]

/-- **Grönwall's inequality for the maximum norm.** Let `x' = b y - a x + f` and
`y' = c x - d y + g` on `[t₀, t₁]` with `|b| ≤ a` and `|c| ≤ d`. If the maximum norm is at most
`δ` at `t₀` and `max |f| |g| ≤ K max |x| |y| + ε` on `[t₀, t₁]`, then the maximum norm is at most
`gronwallBound δ K ε (t - t₀)` on `[t₀, t₁]`. For `ε = 0` this is `δ exp (K (t - t₀))`, and for
`K = 0` it is `δ + ε (t - t₀)`. -/
theorem maxNorm_le_gronwallBound {x y a b c d f g : ℝ → ℝ} {t₀ t₁ δ K ε : ℝ}
    (hx : ∀ t ∈ Icc t₀ t₁, HasDerivAt x (b t * y t - a t * x t + f t) t)
    (hy : ∀ t ∈ Icc t₀ t₁, HasDerivAt y (c t * x t - d t * y t + g t) t)
    (hb : ∀ t ∈ Icc t₀ t₁, |b t| ≤ a t) (hc : ∀ t ∈ Icc t₀ t₁, |c t| ≤ d t)
    (h₀ : maxNorm x y t₀ ≤ δ)
    (hfg : ∀ t ∈ Icc t₀ t₁, max |f t| |g t| ≤ K * maxNorm x y t + ε) :
    ∀ t ∈ Icc t₀ t₁, maxNorm x y t ≤ gronwallBound δ K ε (t - t₀) :=
  le_gronwallBound_of_liminf_deriv_right_le (f' := fun t ↦ max |f t| |g t|)
    ((HasDerivAt.continuousOn hx).abs.sup (HasDerivAt.continuousOn hy).abs)
    (fun t ht e he ↦ by
      have ht' := Ico_subset_Icc_self ht
      simpa only [slope_def_field, div_eq_inv_mul] using
        (eventually_slope_maxNorm_lt (hx t ht') (hy t ht') (hb t ht') (hc t ht') he).frequently)
    h₀ fun t ht ↦ hfg t (Ico_subset_Icc_self ht)

end PDE.Analysis.ODE
