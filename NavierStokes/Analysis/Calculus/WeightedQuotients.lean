/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Core.Calculus.IteratedDeriv
public import CAS.CEGA
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Square roots and signed quotients from weighted derivative bounds

Let `g > 0` and `r` be smooth functions whose derivatives are bounded by a flat weight `w` times a
polynomial in the scales. Suppose also that `w / g` is polynomially bounded. Then `√g` and the
signed quotient `r / (2√g)` satisfy the same kind of bound with the weight `√w`. The pointwise
estimate normalizes by the constant `w (x)` at the point, `g ↦ w(x)⁻¹ g`. Only the jets of `g` and
`r` are differentiated, so the quotient by the variable weight needs no regularity. Jets of
`t ↦ t^p` come from the explicit coefficients `rpowCoeff p n = p (p - 1) ⋯ (p - n + 1)`. Composition
with `f` uses the Faà di Bruno bound, with the constant `orderBound p n`. These bounds give the
covariance square roots of Section 7.3.

## Main definitions

* `rpowCoeff`: the falling-factorial coefficients of the derivatives of `t ↦ t^p`.
* `orderBound`: the Faà di Bruno constant through order `n`.

## Main results

* `sqrt_jet_bound`: the jets of `√g` are bounded with the weight `√w`.
* `rpow_comp_jets_bound`: the jets of `f^p` up to order `n`.
* `signed_rescale_eventually`: the normalized form of the signed quotient near a point.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 7.5, Step 3: the bounds for `a_σ = √y_σ`; the quotients `δa_σ` of
  equation (7.31).
-/

public section

noncomputable section

open Set Filter
open scoped Topology ContDiff BigOperators

namespace NavierStokes.WeightedQuotients

/-- The falling-factorial coefficients `p (p - 1) ⋯ (p - n + 1)` of the derivatives of `t ↦ t^p`. -/
noncomputable def rpowCoeff (p : ℝ) (n : ℕ) : ℝ := (descPochhammer ℝ n).eval p

/-- A bound, uniform in the orders `≤ n`, for the absolute values of the power coefficients. -/
def coeffBound (p : ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (n + 1), |rpowCoeff p k|) + 1

/-- The coefficient bound is nonnegative. -/
private theorem coeffBound_nonneg (p : ℝ) (n : ℕ) : 0 ≤ coeffBound p n := by cas

/-- If `t^p ≤ B` and `t⁻¹ ≤ B` with `B ≥ 1`, then the jets of `t ↦ t^p` of order `≤ n` at `t` are at
most `coeffBound p n · B^{n+1}`. -/
theorem rpow_jet_bound (p : ℝ) {B t : ℝ} (hB : 1 ≤ B) (ht : 0 < t)
    (hp : t ^ p ≤ B) (hi : t⁻¹ ≤ B) {i n : ℕ} (hin : i ≤ n) :
    ‖iteratedFDeriv ℝ i (fun t : ℝ ↦ t ^ p) t‖ ≤ coeffBound p n * B ^ (n + 1) := by
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  have hpow : (t⁻¹) ^ i ≤ B ^ i := by gcongr
  have hmain : t ^ (p - (i : ℝ)) ≤ B * B ^ i := by
    rw [Real.rpow_sub ht, Real.rpow_natCast, div_eq_mul_inv, ← inv_pow]
    exact mul_le_mul hp hpow (pow_nonneg (inv_nonneg.mpr ht.le) _) hB0
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
    Real.iter_deriv_rpow_const, ← rpowCoeff,
    Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _)]
  calc
    _ ≤ coeffBound p n * (B * B ^ i) :=
      mul_le_mul ((Finset.single_le_sum (fun k _ ↦ abs_nonneg (rpowCoeff p k))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hin))).trans (le_add_of_nonneg_right zero_le_one))
        hmain (Real.rpow_pos_of_pos ht _).le
        (coeffBound_nonneg p n)
    _ = coeffBound p n * B ^ (i + 1) := by rw [pow_succ]; ring
    _ ≤ coeffBound p n * B ^ (n + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (Nat.add_le_add_right hin 1))
        (coeffBound_nonneg p n)

/-- For `0 ≤ t ≤ B` and `B ≥ 1`, `√t ≤ B`. -/
private theorem sqrt_le_of_bounds {B t : ℝ} (hB : 1 ≤ B) (ht : 0 ≤ t) (hu : t ≤ B) :
    Real.sqrt t ≤ B := by
  have hs := Real.sq_sqrt ht
  have hsn := Real.sqrt_nonneg t
  nlinarith

/-- For `t⁻¹ ≤ B` and `B ≥ 1`, `t^{-1/2} ≤ B`. -/
theorem neg_half_power_bound {B t : ℝ} (hB : 1 ≤ B) (ht : 0 < t) (hi : t⁻¹ ≤ B) :
    t ^ (-(1 / 2 : ℝ)) ≤ B := by
  rw [Real.rpow_neg ht.le, ← Real.inv_rpow ht.le, ← Real.sqrt_eq_rpow]
  exact sqrt_le_of_bounds hB (inv_nonneg.mpr ht.le) hi

section Frechet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Jets of `f^p` for a positive smooth `f`, given bounds on `f`, `f⁻¹`, `f^p` and the jets of
`f`. -/
private theorem rpow_comp_jet_bound {f : E → ℝ} {s : Set E} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (hfpos : ∀ x ∈ s, 0 < f x)
    {x : E} (hx : x ∈ s) (p : ℝ) (n : ℕ) {B : ℝ} (hB : 1 ≤ B)
    (hp : f x ^ p ≤ B) (hi : (f x)⁻¹ ≤ B)
    (hjet : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i f x‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (fun y ↦ f y ^ p) x‖ ≤
      n.factorial * coeffBound p n * B ^ (2 * n + 1) := by
  have hg : ContDiffOn ℝ ∞ (fun t : ℝ ↦ t ^ p) (Ioi 0) := by cas
  have h := norm_iteratedFDerivWithin_comp_le hg hf (Core.natCast_le_infty n)
    isOpen_Ioi.uniqueDiffOn hs.uniqueDiffOn hfpos hx
    (fun i hin ↦ by
      rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi (hfpos x hx)]
      exact rpow_jet_bound p hB (hfpos x hx) hp hi hin)
    (fun i h1 hin ↦ by
      rw [iteratedFDerivWithin_of_isOpen i hs hx]
      exact (hjet i h1 hin).trans (by simpa only [pow_one] using pow_le_pow_right₀ hB h1))
  rw [iteratedFDerivWithin_of_isOpen n hs hx] at h
  convert! h using 1
  rw [show 2 * n + 1 = (n + 1) + n by omega, pow_add]
  ring

/-- The jets of `c f` are `|c|` times those of `f`. -/
theorem norm_jet_const_mul {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ ∞ f x)
    (c : ℝ) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y ↦ c * f y) x‖ = |c| * ‖iteratedFDeriv ℝ n f x‖ := by
  have he : iteratedFDeriv ℝ n (fun y ↦ c * f y) x = c • iteratedFDeriv ℝ n f x := by
    simpa only [smul_eq_mul] using
      iteratedFDeriv_const_smul_apply' (a := c) (hf.of_le (Core.natCast_le_infty n))
  rw [he]
  exact norm_smul c (iteratedFDeriv ℝ n f x)

/-- The multiplier here is a fixed scalar at the point being estimated. -/
def normalizeAt (w : ℝ) (f : E → ℝ) : E → ℝ := fun y ↦ w⁻¹ * f y

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Normalization by a positive constant preserves positivity. -/
private theorem normalized_pos {g : E → ℝ} {s : Set E} {w : ℝ} (hw : 0 < w)
    (hg : ∀ x ∈ s, 0 < g x) {x : E} (hx : x ∈ s) : 0 < normalizeAt w g x :=
  mul_pos (inv_pos.mpr hw) (hg x hx)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Two-sided bounds `w / B ≤ g ≤ w B` become `B⁻¹ ≤ w⁻¹ g ≤ B` after normalization. -/
theorem normalized_bounds {g : E → ℝ} {s : Set E} {w B : ℝ} (hw : 0 < w) (hB : 1 ≤ B)
    (hg : ∀ x ∈ s, 0 < g x) {x : E} (hx : x ∈ s)
    (hlo : w / B ≤ g x) (hhi : g x ≤ w * B) :
    normalizeAt w g x ≤ B ∧ (normalizeAt w g x)⁻¹ ≤ B := by
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  constructor
  · have h := mul_le_mul_of_nonneg_left hhi (inv_pos.mpr hw).le
    simpa only [normalizeAt, ← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul] using h
  · apply (inv_le_iff_one_le_mul₀ (normalized_pos hw hg hx)).2
    have hm := (div_le_iff₀ hBpos).mp hlo
    have h := mul_le_mul_of_nonneg_left hm (inv_pos.mpr hw).le
    simpa only [normalizeAt, mul_left_comm, mul_comm, inv_mul_cancel₀ hw.ne',
      mul_inv_cancel₀ hw.ne', mul_assoc, one_mul] using h

/-- Jets of `g^p`, estimated through the normalized function `w⁻¹ g`, so that only the jets of `g`
enter. -/
private theorem rescaled_rpow_jet_bound {g : E → ℝ} {s : Set E} (hs : IsOpen s)
    (hg : ContDiffOn ℝ ∞ g s) (hpos : ∀ x ∈ s, 0 < g x) {x : E} (hx : x ∈ s)
    {w B : ℝ} (hw : 0 < w) (hB : 1 ≤ B) (p : ℝ) (n : ℕ)
    (hpow : (normalizeAt w g x) ^ p ≤ B) (hinv : (normalizeAt w g x)⁻¹ ≤ B)
    (hjet : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g x‖ ≤ w * B) :
    ‖iteratedFDeriv ℝ n (fun y ↦ g y ^ p) x‖ ≤
      w ^ p * (n.factorial * coeffBound p n) * B ^ (2 * n + 1) := by
  have hf : ContDiffOn ℝ ∞ (normalizeAt w g) s := contDiffOn_const.mul hg
  have hfp : ∀ y ∈ s, 0 < normalizeAt w g y := fun y hy ↦ normalized_pos hw hpos hy
  -- Normalizing by the constant `w` turns the jet bounds `w B` into `B`.
  have hb := rpow_comp_jet_bound hs hf hfp hx p n hB hpow hinv fun i _ hin ↦ by
    change ‖iteratedFDeriv ℝ i (fun y ↦ w⁻¹ * g y) x‖ ≤ B
    rw [norm_jet_const_mul (hg.contDiffAt (hs.mem_nhds hx)),
      abs_of_pos (inv_pos.mpr hw), inv_mul_le_iff₀ hw]
    exact hjet i hin
  have he : (fun y ↦ g y ^ p) =ᶠ[𝓝 x] (fun y ↦ w ^ p * (normalizeAt w g y) ^ p) := by
    filter_upwards [hs.mem_nhds hx] with y hy
    rw [← Real.mul_rpow hw.le (hfp y hy).le]
    simp only [normalizeAt, ← mul_assoc, mul_inv_cancel₀ hw.ne', one_mul]
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds,
    norm_jet_const_mul ((hf.contDiffAt (hs.mem_nhds hx)).rpow_const_of_ne (hfp x hx).ne'),
    abs_of_pos (Real.rpow_pos_of_pos hw p)]
  exact (mul_le_mul_of_nonneg_left hb (Real.rpow_pos_of_pos hw p).le).trans_eq (by ring)

/-- Square-root estimates retain exactly the square root of the small weight. -/
theorem sqrt_jet_bound {g : E → ℝ} {s : Set E} (hs : IsOpen s)
    (hg : ContDiffOn ℝ ∞ g s) (hpos : ∀ x ∈ s, 0 < g x) {x : E} (hx : x ∈ s)
    {w B : ℝ} (hw : 0 < w) (hB : 1 ≤ B) (n : ℕ)
    (hlo : w / B ≤ g x) (hjet : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g x‖ ≤ w * B) :
    ‖iteratedFDeriv ℝ n (fun y ↦ Real.sqrt (g y)) x‖ ≤
      Real.sqrt w * (n.factorial * coeffBound (1 / 2) n) * B ^ (2 * n + 1) := by
  have hhi : g x ≤ w * B := by
    have h0 := hjet 0 (Nat.zero_le n)
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_of_pos (hpos x hx)] using h0
  obtain ⟨hu, hi⟩ := normalized_bounds hw hB hpos hx hlo hhi
  have h := rescaled_rpow_jet_bound hs hg hpos hx hw hB (1 / 2) n
    (by rw [← Real.sqrt_eq_rpow]; exact sqrt_le_of_bounds hB (normalized_pos hw hpos hx).le hu)
    hi hjet
  simpa only [← Real.sqrt_eq_rpow] using h

/-- The Faà di Bruno constant for `t ↦ t^p` through order `n`. -/
def orderBound (p : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), k.factorial * coeffBound p k

/-- The Faà di Bruno constant is nonnegative. -/
theorem orderBound_nonneg (p : ℝ) (n : ℕ) : 0 ≤ orderBound p n :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (coeffBound_nonneg p k)

/-- Each term `i! · coeffBound p i` with `i ≤ n` is at most `orderBound p n`. -/
theorem orderBound_le (p : ℝ) {i n : ℕ} (hi : i ≤ n) :
    i.factorial * coeffBound p i ≤ orderBound p n :=
  Finset.single_le_sum (f := fun k ↦ (k.factorial : ℝ) * coeffBound p k)
    (fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (coeffBound_nonneg p k))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

/-- Jets of order `≤ n` of `f^p`, bounded with the uniform constant `orderBound p n`. -/
theorem rpow_comp_jets_bound {f : E → ℝ} {s : Set E} (hs : IsOpen s)
    (hf : ContDiffOn ℝ ∞ f s) (hfpos : ∀ x ∈ s, 0 < f x)
    {x : E} (hx : x ∈ s) (p : ℝ) (n : ℕ) {B : ℝ} (hB : 1 ≤ B)
    (hp : f x ^ p ≤ B) (hi : (f x)⁻¹ ≤ B)
    (hjet : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ B) {i : ℕ} (hin : i ≤ n) :
    ‖iteratedFDeriv ℝ i (fun y ↦ f y ^ p) x‖ ≤ orderBound p n * B ^ (2 * n + 1) := by
  have h := rpow_comp_jet_bound hs hf hfpos hx p i hB hp hi
    (fun k _ hk ↦ hjet k (hk.trans hin))
  apply h.trans
  exact mul_le_mul (orderBound_le p hin)
    (pow_le_pow_right₀ hB (by omega)) (pow_nonneg (zero_le_one.trans hB) _)
    (orderBound_nonneg p n)

omit [NormedSpace ℝ E] in
/-- Near a point of `s`, `r / (2√g) = (√w / 2) · (w⁻¹ r) (w⁻¹ g)^{-1/2}`. -/
theorem signed_rescale_eventually {g r : E → ℝ} {s : Set E} (hs : IsOpen s)
    (hpos : ∀ x ∈ s, 0 < g x) {x : E} (hx : x ∈ s) {w : ℝ} (hw : 0 < w) :
    (fun y ↦ r y / (2 * Real.sqrt (g y))) =ᶠ[𝓝 x]
      (fun y ↦ (Real.sqrt w / 2) *
        (normalizeAt w r y * (normalizeAt w g y) ^ (-(1 / 2 : ℝ)))) := by
  filter_upwards [hs.mem_nhds hx] with y hy
  have hG := normalized_pos hw hpos hy
  have hsq : Real.sqrt (g y) = Real.sqrt w * Real.sqrt (normalizeAt w g y) := by
    rw [← Real.sqrt_mul hw.le]
    congr 1
    simp only [normalizeAt, ← mul_assoc, mul_inv_cancel₀ hw.ne', one_mul]
  have hR : r y = w * normalizeAt w r y := by cas
  rw [Real.rpow_neg hG.le, ← Real.sqrt_eq_rpow]
  have hwroot := Real.sq_sqrt hw.le
  calc
    _ = (Real.sqrt w) ^ 2 * normalizeAt w r y /
        (2 * (Real.sqrt w * Real.sqrt (normalizeAt w g y))) := by rw [hwroot, ← hR, ← hsq]
    _ = _ := by grind

end Frechet

end NavierStokes.WeightedQuotients
