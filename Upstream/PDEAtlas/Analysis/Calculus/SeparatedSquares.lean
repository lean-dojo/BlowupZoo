module

public import PDE.Analysis.Calculus.CoordinatePaths
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Separated increments with distinct coordinate derivative bounds

## Motivation
How much does each coordinate derivative contribute to a separated scalar increment?

## The idea
Join two off-square points along coordinate legs and apply Cauchy–Schwarz to their two costs.
If one point is near the origin, use its height and the radial growth bound at the other.

## Main results
* `abs_sub_le_of_moving_small_square` (all): use the common switch of both numerical tables.
* `abs_sub_le_of_separated_squares_coord` (all): the gradient price is the Euclidean norm
  of the two directional caps, without first replacing either cap by their maximum.

## Relations
Uses `abs_sub_le_of_partialDeriv_le_offSquare` and the squared Euclidean norm. The uniform-cap
case is `Boussinesq.BoundaryBlowup.abs_sub_le_of_separated_squares`.

## What stays open
Applications must establish the caps on the indicated squares in the positive quadrant.
-/

@[expose] public noncomputable section

namespace PDE.Analysis

open Real

/-- The norm price of distinct coordinate caps along two off-square legs. -/
theorem abs_sub_le_of_offSquare_coord_caps {f : ℝ^2 → ℝ} {s : ℝ} {A : Fin 2 → ℝ}
    (hf : ∀ y : ℝ^2, 0 < y 0 → 0 < y 1 → (s ≤ y 0 ∨ s ≤ y 1) → DifferentiableAt ℝ f y)
    (hA : ∀ y : ℝ^2, 0 < y 0 → 0 < y 1 → (s ≤ y 0 ∨ s ≤ y 1) → ∀ i, |(∂[i] f) y| ≤ A i)
    {x z : ℝ^2} (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hz0 : 0 < z 0) (hz1 : 0 < z 1)
    (hx : s ≤ x 0 ∨ s ≤ x 1) (hz : s ≤ z 0 ∨ s ≤ z 1) :
    |f x - f z| ≤ √(A 0 ^ 2 + A 1 ^ 2) * ‖x - z‖ := by
  have path := abs_sub_le_of_partialDeriv_le_offSquare hf (fun y h0 h1 hy ↦ hA y h0 h1 hy 0)
    (fun y h0 h1 hy ↦ hA y h0 h1 hy 1) hx0 hx1 hz0 hz1 hx hz
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ A (fun i ↦ |(x - z) i|)
  simp only [Fin.sum_univ_two, sq_abs, PiLp.sub_apply] at cs
  refine path.trans (le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) ?_)
  rw [mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  exact cs

/-- A radial height at the far endpoint pays a price per unit separation. The diagonal
of the near square must fit the extra fraction of the gap paid by the multiplier. -/
theorem abs_le_gap_of_radial_partner {p q : ℝ^2} {s ρ factor value height : ℝ}
    (hp0 : 0 < p 0) (hp1 : 0 < p 1) (hs0 : p 0 < s) (hs1 : p 1 < s)
    (hq0 : 0 < q 0) (hd : ρ ≤ ‖p - q‖) (hf : 1 ≤ factor)
    (hs : √2 * s ≤ (factor - 1) * ρ) (radial : |value| ≤ height * ‖q‖) :
    |value| ≤ (factor * height) * ‖p - q‖ := by
  have hspos := hp0.trans hs0
  have hp : ‖p‖ ≤ √2 * s := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, mul_pow, Real.sq_sqrt (by norm_num)]
    linarith [pow_le_pow_left₀ hp0.le hs0.le 2, pow_le_pow_left₀ hp1.le hs1.le 2]
  have hq : 0 < ‖q‖ := hq0.trans_le ((le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le q 0))
  have hv := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans radial) hq
  have tri := norm_sub_norm_le q p
  rw [norm_sub_rev q p] at tri
  have hn : ‖q‖ ≤ factor * ‖p - q‖ := by
    nlinarith only [tri, hp, hs, mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hf)]
  exact radial.trans ((mul_le_mul_of_nonneg_left hn hv).trans_eq (by ring))

/-- Use a directional derivative on two exterior legs. At an interior endpoint only
its own height and the price of its opposite endpoint per unit gap are needed. -/
theorem abs_sub_le_of_switch_prices {f : ℝ^2 → ℝ} {s ρ B W price : ℝ} {A : Fin 2 → ℝ}
    (hρ : 0 < ρ)
    (hf : ∀ y : ℝ^2, 0 < y 0 → 0 < y 1 → (s ≤ y 0 ∨ s ≤ y 1) → DifferentiableAt ℝ f y)
    (hA : ∀ y : ℝ^2, 0 < y 0 → 0 < y 1 → (s ≤ y 0 ∨ s ≤ y 1) → ∀ i, |(∂[i] f) y| ≤ A i)
    (hB : ∀ y : ℝ^2, 0 < y 0 → 0 < y 1 → y 0 ≤ s → y 1 ≤ s → |f y| ≤ B)
    {x z : ℝ^2} (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hz0 : 0 < z 0) (hz1 : 0 < z 1)
    (hd : ρ ≤ ‖x - z‖) (cap : max (√(A 0 ^ 2 + A 1 ^ 2)) (B / ρ + W) ≤ price)
    (forward : x 0 < s → x 1 < s → |f z| ≤ W * ‖x - z‖ ∨ |f x - f z| ≤ price * ‖x - z‖)
    (backward : z 0 < s → z 1 < s → |f x| ≤ W * ‖z - x‖ ∨ |f z - f x| ≤ price * ‖z - x‖) :
    |f x - f z| ≤ price * ‖x - z‖ := by
  have near {p q : ℝ^2} (hp : |f p| ≤ B) (sep : ρ ≤ ‖p - q‖)
      (obs : |f q| ≤ W * ‖p - q‖ ∨ |f p - f q| ≤ price * ‖p - q‖) :
      |f p - f q| ≤ price * ‖p - q‖ := by
    refine obs.elim (fun hq ↦ ?_) id
    have height : B ≤ B / ρ * ‖p - q‖ := calc
      B = B / ρ * ρ := (div_mul_cancel₀ _ hρ.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left sep (div_nonneg ((abs_nonneg _).trans hp) hρ.le)
    exact (abs_sub _ _).trans (((add_le_add (hp.trans height) hq).trans_eq
      (add_mul _ _ _).symm).trans
        (mul_le_mul_of_nonneg_right (max_le_iff.mp cap).2 (norm_nonneg _)))
  by_cases hx : s ≤ x 0 ∨ s ≤ x 1
  · by_cases hz : s ≤ z 0 ∨ s ≤ z 1
    · exact (abs_sub_le_of_offSquare_coord_caps hf hA hx0 hx1 hz0 hz1 hx hz).trans
        (mul_le_mul_of_nonneg_right (max_le_iff.mp cap).1 (norm_nonneg _))
    · push Not at hz
      rw [abs_sub_comm, norm_sub_rev]
      exact near (hB z hz0 hz1 hz.1.le hz.2.le) (by rwa [norm_sub_rev]) (backward hz.1 hz.2)
  · push Not at hx
    exact near (hB x hx0 hx1 hx.1.le hx.2.le) hd (forward hx.1 hx.2)

/-- A separated partner cannot lie inside a masked rectangle whose joint dimensions fit.
Equality at either last discarded knot can use its retained neighbour. -/
theorem partner_mem_rectangle_exterior {s ρ u v : ℝ} {p q : ℝ^2}
    (hρ : 0 ≤ ρ) (guard : max s u ^ 2 + max s v ^ 2 ≤ ρ ^ 2)
    (hp0 : 0 < p 0) (hp1 : 0 < p 1) (hs0 : p 0 < s) (hs1 : p 1 < s)
    (hq0 : 0 < q 0) (hq1 : 0 < q 1) (hd : ρ ≤ ‖p - q‖) : u ≤ q 0 ∨ v ≤ q 1 := by
  by_contra! h
  have leg {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (hxs : x < s) (hyt : y < t) :
      (x - y) ^ 2 < max s t ^ 2 := by
    have hxp := hxs.trans_le (le_max_left s t)
    have hyp := hyt.trans_le (le_max_right s t)
    rw [sq_lt_sq, abs_of_pos (hx.trans hxp), abs_lt]
    constructor <;> linarith
  have bad := (add_lt_add (leg hp0 hq0 hs0 h.1) (leg hp1 hq1 hs1 h.2)).trans_le guard
  have good := pow_le_pow_left₀ hρ hd 2
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at good
  exact (not_lt_of_ge (by simpa only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using good)) bad

/-- The square ratio at the printed large cutoff suffices for every eligible partner. -/
theorem abs_sub_le_of_moving_small_square {f : ℝ^2 → ℝ} {s ρ B V : ℝ} {A : Fin 2 → ℝ}
    (hρ : 0 < ρ) (hs : 0 ≤ s) (hsρ : s ≤ ρ / √2)
    (hf : ∀ y : ℝ^2, 0 < y 0 → 0 < y 1 → (s ≤ y 0 ∨ s ≤ y 1) → DifferentiableAt ℝ f y)
    (hA : ∀ y : ℝ^2, 0 < y 0 → 0 < y 1 → (s ≤ y 0 ∨ s ≤ y 1) → ∀ i, |(∂[i] f) y| ≤ A i)
    (hB : ∀ y : ℝ^2, 0 < y 0 → 0 < y 1 → y 0 ≤ s → y 1 ≤ s → |f y| ≤ B)
    (hV : ∀ y : ℝ^2, 0 < y 0 → 0 < y 1 → (ρ / √2 ≤ y 0 ∨ ρ / √2 ≤ y 1) → |f y| ≤ V * ‖y‖)
    {x z : ℝ^2} (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hz0 : 0 < z 0) (hz1 : 0 < z 1)
    (hsep : ρ ≤ ‖x - z‖) : |f x - f z| ≤ max (√(A 0 ^ 2 + A 1 ^ 2))
      (B / ρ + (1 + √2 * s / ρ) * V) * ‖x - z‖ := by
  let factor := 1 + √2 * s / ρ
  have hf₁ : 1 ≤ factor := le_add_of_nonneg_right (by positivity)
  have hside : √2 * s ≤ (factor - 1) * ρ := by
    dsimp only [factor]
    rw [add_sub_cancel_left, div_mul_cancel₀ _ hρ.ne']
  have partner {p q : ℝ^2} (hp0 : 0 < p 0) (hp1 : 0 < p 1) (hq0 : 0 < q 0) (hq1 : 0 < q 1)
      (hd : ρ ≤ ‖p - q‖) (hs0 : p 0 < s) (hs1 : p 1 < s) : |f q| ≤ (factor * V) * ‖p - q‖ := by
    apply abs_le_gap_of_radial_partner hp0 hp1 hs0 hs1 hq0 hd hf₁ hside
    apply hV q hq0 hq1
    refine partner_mem_rectangle_exterior hρ.le ?_ hp0 hp1 hs0 hs1 hq0 hq1 hd
    rw [max_eq_right hsρ, div_pow, Real.sq_sqrt (by norm_num)]
    linarith
  exact abs_sub_le_of_switch_prices hρ hf hA hB hx0 hx1 hz0 hz1 hsep le_rfl
    (fun h0 h1 ↦ Or.inl (partner hx0 hx1 hz0 hz1 hsep h0 h1))
    (fun h0 h1 ↦ Or.inl (partner hz0 hz1 hx0 hx1 (by rwa [norm_sub_rev]) h0 h1))

/-- Distinct directional derivative bounds on the outer square give their Euclidean combined
price. Inside, charge the near height once and the radial growth of the opposite endpoint. -/
theorem abs_sub_le_of_separated_squares_coord {f : ℝ^2 → ℝ} {ρ B V : ℝ} {A : Fin 2 → ℝ} (hρ : 0 < ρ)
    (hf : ∀ y : ℝ^2, 0 < y 0 → 0 < y 1 → (ρ / (2 * √2) ≤ y 0 ∨ ρ / (2 * √2) ≤ y 1) →
      DifferentiableAt ℝ f y)
    (hA : ∀ y : ℝ^2, 0 < y 0 → 0 < y 1 → (ρ / (2 * √2) ≤ y 0 ∨ ρ / (2 * √2) ≤ y 1) →
      ∀ i : Fin 2, |(∂[i] f) y| ≤ A i)
    (hB : ∀ y : ℝ^2, 0 < y 0 → 0 < y 1 → y 0 ≤ ρ / (2 * √2) → y 1 ≤ ρ / (2 * √2) → |f y| ≤ B)
    (hV : ∀ y : ℝ^2, 0 < y 0 → 0 < y 1 → (ρ / √2 ≤ y 0 ∨ ρ / √2 ≤ y 1) → |f y| ≤ V * ‖y‖)
    {x z : ℝ^2} (hx0 : 0 < x 0) (hx1 : 0 < x 1) (hz0 : 0 < z 0) (hz1 : 0 < z 1)
    (hxz : ρ ≤ ‖x - z‖) :
    |f x - f z| ≤ max (√((A 0) ^ 2 + (A 1) ^ 2)) (B / ρ + 3 / 2 * V) * ‖x - z‖ := by
  have hsqrt : (0 : ℝ) < √2 := by positivity
  have hcut : ρ / (2 * √2) ≤ ρ / √2 := by
    rw [div_mul_eq_div_div_swap]; linarith [show 0 ≤ ρ / √2 by positivity]
  have hprice : 1 + √2 * (ρ / (2 * √2)) / ρ = 3 / 2 := by
    field_simp [hsqrt.ne', hρ.ne']; ring
  simpa only [hprice] using abs_sub_le_of_moving_small_square hρ (by positivity) hcut
    hf hA hB hV hx0 hx1 hz0 hz1 hxz

end PDE.Analysis
