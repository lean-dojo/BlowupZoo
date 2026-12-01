/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FluidCompensationNode
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import NavierStokes.Nonuniqueness.Analysis.Arctan

/-!
# The radial nodes of the gradient certificate

A node is given by naturals `P, N` with `P ^ 2 + N ^ 2 > 0`; its compactified radius `β` has
`cos 2β = (P ^ 2 - N ^ 2) / (P ^ 2 + N ^ 2)` and `sin 2β = 2 P N / (P ^ 2 + N ^ 2)`. This holds
for `β = arctan (N / P)` (`P > 0`, the nodes `r = 22 N / P` inside the ball) and for
`β = π / 2 - arctan (P / N)` (`N > 0`, the nodes `22 / r = P / N` outside), so both families have
rational doubled angles (`cos_two_mul_arctan_div`, `sin_two_mul_arctan_div`,
`cos_two_mul_pi_div_two_sub_arctan_div`, `sin_two_mul_pi_div_two_sub_arctan_div`).

`fluidBetaBase P N` rounds `2 ^ 48 (cos 2β, sin 2β)` to the nearest integers, biased by `2 ^ 50`
(`fluidBetaBase_approx`), and the slots of `fluidBetaCos P N` are the rounded powers, within `4 j`
of `2 ^ 48 cos (2 j β)` (`fluidBetaCos_approx`).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics

private theorem cos_two_mul_arctan (x : ℝ) :
    Real.cos (2 * Real.arctan x) = (1 - x ^ 2) / (1 + x ^ 2) := by
  have h1 : (0 : ℝ) < 1 + x ^ 2 := by positivity
  rw [Real.cos_two_mul, Real.cos_sq_arctan]
  field_simp
  ring

/-- For positive denominator, the double arctangent has cosine `(P² - N²)/(P² + N²)`. -/
theorem cos_two_mul_arctan_div {P N : ℕ} (hP : 0 < P) :
    Real.cos (2 * Real.arctan ((N : ℝ) / P)) =
      ((P : ℝ) ^ 2 - (N : ℝ) ^ 2) / ((P : ℝ) ^ 2 + (N : ℝ) ^ 2) := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  rw [cos_two_mul_arctan]
  field_simp

/-- For positive denominator, the double arctangent has sine `2PN/(P² + N²)`. -/
theorem sin_two_mul_arctan_div {P N : ℕ} (hP : 0 < P) :
    Real.sin (2 * Real.arctan ((N : ℝ) / P)) =
      2 * (P : ℝ) * N / ((P : ℝ) ^ 2 + (N : ℝ) ^ 2) := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  rw [Real.sin_two_mul_arctan]
  field_simp

/-- Using the complementary arctangent with positive `N` gives the same rational double-angle
cosine. -/
theorem cos_two_mul_pi_div_two_sub_arctan_div {P N : ℕ} (hN : 0 < N) :
    Real.cos (2 * (Real.pi / 2 - Real.arctan ((P : ℝ) / N))) =
      ((P : ℝ) ^ 2 - (N : ℝ) ^ 2) / ((P : ℝ) ^ 2 + (N : ℝ) ^ 2) := by
  rw [show 2 * (Real.pi / 2 - Real.arctan ((P : ℝ) / N)) =
      Real.pi - 2 * Real.arctan ((P : ℝ) / N) by ring, Real.cos_pi_sub,
    cos_two_mul_arctan_div hN, add_comm ((N : ℝ) ^ 2)]
  ring

/-- Using the complementary arctangent with positive `N` gives the same rational double-angle
sine. -/
theorem sin_two_mul_pi_div_two_sub_arctan_div {P N : ℕ} (hN : 0 < N) :
    Real.sin (2 * (Real.pi / 2 - Real.arctan ((P : ℝ) / N))) =
      2 * (P : ℝ) * N / ((P : ℝ) ^ 2 + (N : ℝ) ^ 2) := by
  rw [show 2 * (Real.pi / 2 - Real.arctan ((P : ℝ) / N)) =
      Real.pi - 2 * Real.arctan ((P : ℝ) / N) by ring, Real.sin_pi_sub,
    sin_two_mul_arctan_div hN, add_comm ((N : ℝ) ^ 2)]
  ring

private theorem fluidBetaBase_eq (P N : ℕ) : fluidBetaBase P N =
    ((2 ^ 49 * (P * P) + (P * P + N * N) + 2 * (P * P + N * N) * 2 ^ 50 - 2 ^ 49 * (N * N)) /
        (2 * (P * P + N * N)),
      (2 ^ 49 * (2 * (P * N)) + (P * P + N * N) + 2 * (P * P + N * N) * 2 ^ 50) /
        (2 * (P * P + N * N))) := rfl

/-- `q = ⌊a / d⌋` in real numbers: `q d ≤ a < q d + d`. -/
private theorem natCast_div_bounds (a d : ℕ) (hd : 0 < d) :
    ((a / d : ℕ) : ℝ) * d ≤ a ∧ (a : ℝ) < ((a / d : ℕ) : ℝ) * d + d := by
  constructor
  · exact_mod_cast Nat.div_mul_le_self a d
  · exact_mod_cast Nat.lt_div_mul_add hd

/-- The rounding of `2 ^ 50 + 2 ^ 48 t`, `t = T / D`: if `2 D q ≤ 2 ^ 49 T + D + 2 ^ 51 D <
2 D q + 2 D`, then `q` is within `1` of `2 ^ 50 + 2 ^ 48 t`. -/
private theorem abs_round_le {q D T t : ℝ} (hD : 0 < D) (ht : t * D = T)
    (h1 : q * (2 * D) ≤ 2 ^ 49 * T + D + 2 * D * 2 ^ 50)
    (h2 : 2 ^ 49 * T + D + 2 * D * 2 ^ 50 < q * (2 * D) + 2 * D) :
    |q - 2 ^ 50 - 2 ^ 48 * t| ≤ 1 := by
  have key : (2 * D) * (q - 2 ^ 50 - 2 ^ 48 * t) =
      q * (2 * D) - (2 ^ 49 * T + D + 2 * D * 2 ^ 50) + D := by
    rw [← ht]
    ring
  have h2D : 0 < 2 * D := by linarith
  rw [abs_le]
  constructor
  · refine le_of_mul_le_mul_left ?_ h2D
    rw [key]
    linarith
  · refine le_of_mul_le_mul_left ?_ h2D
    rw [key]
    linarith

/-- The rounded base of a node: within `1` of `2 ^ 48 (cos 2β, sin 2β)`, biased by `2 ^ 50`. -/
theorem fluidBetaBase_approx {P N : ℕ} (hD : 0 < P ^ 2 + N ^ 2) {β : ℝ}
    (hc : Real.cos (2 * β) = ((P : ℝ) ^ 2 - (N : ℝ) ^ 2) / ((P : ℝ) ^ 2 + (N : ℝ) ^ 2))
    (hs : Real.sin (2 * β) = 2 * (P : ℝ) * N / ((P : ℝ) ^ 2 + (N : ℝ) ^ 2)) :
    |((fluidBetaBase P N).1 : ℝ) - 2 ^ 50 - 2 ^ 48 * Real.cos (2 * β)| ≤ 1 ∧
      |((fluidBetaBase P N).2 : ℝ) - 2 ^ 50 - 2 ^ 48 * Real.sin (2 * β)| ≤ 1 := by
  have hDn : 0 < P * P + N * N := by simpa [sq] using hD
  have hDr : (0 : ℝ) < (P : ℝ) ^ 2 + (N : ℝ) ^ 2 := by exact_mod_cast hD
  have hcD : Real.cos (2 * β) * ((P : ℝ) ^ 2 + (N : ℝ) ^ 2) = (P : ℝ) ^ 2 - (N : ℝ) ^ 2 := by
    rw [hc, div_mul_cancel₀ _ hDr.ne']
  have hsD : Real.sin (2 * β) * ((P : ℝ) ^ 2 + (N : ℝ) ^ 2) = 2 * (P : ℝ) * N := by
    rw [hs, div_mul_cancel₀ _ hDr.ne']
  have hle : 2 ^ 49 * (N * N) ≤
      2 ^ 49 * (P * P) + (P * P + N * N) + 2 * (P * P + N * N) * 2 ^ 50 := by
    have : ((2 ^ 49 * (N * N) : ℕ) : ℝ) ≤
        ((2 ^ 49 * (P * P) + (P * P + N * N) + 2 * (P * P + N * N) * 2 ^ 50 : ℕ) : ℝ) := by
      push_cast
      nlinarith [sq_nonneg (P : ℝ), sq_nonneg (N : ℝ)]
    exact_mod_cast this
  have h2D : 0 < 2 * (P * P + N * N) := by omega
  obtain ⟨a1, a2⟩ := natCast_div_bounds
    (2 ^ 49 * (P * P) + (P * P + N * N) + 2 * (P * P + N * N) * 2 ^ 50 - 2 ^ 49 * (N * N))
    (2 * (P * P + N * N)) h2D
  obtain ⟨b1, b2⟩ := natCast_div_bounds
    (2 ^ 49 * (2 * (P * N)) + (P * P + N * N) + 2 * (P * P + N * N) * 2 ^ 50)
    (2 * (P * P + N * N)) h2D
  rw [Nat.cast_sub hle] at a1 a2
  push_cast at a1 a2 b1 b2
  rw [fluidBetaBase_eq]
  constructor
  · refine abs_round_le hDr hcD ?_ ?_
    · linear_combination a1
    · linear_combination a2
  · refine abs_round_le hDr hsD ?_ ?_
    · linear_combination b1
    · linear_combination b2

/-- The cosines of a node: slot `j` of `fluidBetaCos P N` is within `4 j` of
`2 ^ 48 cos (2 j β)`, biased by `2 ^ 50`, for `j ≤ 1202`. -/
theorem fluidBetaCos_approx {P N : ℕ} (hD : 0 < P ^ 2 + N ^ 2) {β : ℝ}
    (hc : Real.cos (2 * β) = ((P : ℝ) ^ 2 - (N : ℝ) ^ 2) / ((P : ℝ) ^ 2 + (N : ℝ) ^ 2))
    (hs : Real.sin (2 * β) = 2 * (P : ℝ) * N / ((P : ℝ) ^ 2 + (N : ℝ) ^ 2)) {j : ℕ}
    (hj : j ≤ 1202) :
    |((slot 52 j (fluidBetaCos P N) : ℕ) : ℝ) - 2 ^ 50 - 2 ^ 48 * Real.cos (j * (2 * β))| ≤
      4 * (j : ℝ) ∧
      slot 52 j (fluidBetaCos P N) < 2 ^ 51 := by
  obtain ⟨hU, hV⟩ := fluidBetaBase_approx hD hc hs
  have hb : (2 : ℕ) ^ 50 = 2 ^ (48 + 2) := rfl
  have hbr : (((2 : ℕ) ^ 50 : ℕ) : ℝ) = 2 ^ 50 := by norm_num
  rw [← hbr] at hU hV
  have h48 : (2 : ℕ) ^ 48 = 281474976710656 := by norm_num
  have happ : ∀ k : ℕ, k < 1203 → _ := fun k hk ↦
    rotationIterate_approx hb hU hV (k := k) (by omega)
  have hfit : ∀ k < 1203, (rotationIterate 48 (2 ^ 50) (fluidBetaBase P N).1
      (fluidBetaBase P N).2 k).1 < 2 ^ 52 ∧ (rotationIterate 48 (2 ^ 50) (fluidBetaBase P N).1
      (fluidBetaBase P N).2 k).2 < 2 ^ 52 := fun k hk ↦
    ⟨(happ k hk).2.2.1.trans (by norm_num), (happ k hk).2.2.2.trans (by norm_num)⟩
  unfold fluidBetaCos
  rw [slot_rotationRows_fst hfit (by omega)]
  obtain ⟨h1, -, h3, -⟩ := happ j (by omega)
  rw [hbr] at h1
  exact ⟨h1, h3.trans_eq (by norm_num)⟩

end NavierStokes.SpectralProfile
