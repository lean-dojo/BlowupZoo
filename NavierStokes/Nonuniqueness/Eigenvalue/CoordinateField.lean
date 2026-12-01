/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Eigenvalue.ResidualField

/-!
# The determinant sign of the frozen fields from the ball cross integrals

For fields `A j` with the weights `σ j = c κ_j`, `c ≥ 0`, the coordinate matrix is
`Λ_ij = c κ_i κ_j L_ij` with the ball cross integrals `L_ij = ∫_{B(0,32)} ⟪Q ψ̄_i, A_j⟫` of the
compensated fields against the velocities of the fields
(`NavierStokes.Nonuniqueness.Ball.QGram.CrossKernel`), since `F_i(φ⁰_j) = σ_j ∫ ⟪g_i, A_j⟫` and
`g_i = κ_i 1_{B(0,32)} Q ψ̄_i`. So an enclosure `Lc` of the cross integrals `L` and the fit of
`c κ κ Lc` over the ranges `[c ampKLo, c ampKHi]` of the products of the scaled dual weights enclose
the entries of `1 + Λ` (`abs_coordinate_sub_le_of_ball`), and a passing `detSignCheck` for the
numerators `X₀` gives `det (1 + Λ) < 0` (`det_neg_of_ball`), or `det (1 + Λ) > 0` when `X₀` encloses
`-(1 + Λ)` (`det_pos_of_ball`); the fit is checked on the rational centres by `ballFitOk`. For the
frozen odd fields with the weights `κ_j` this is the `det_neg` field of
`EigenvalueCertificates frozenOddFields oddDualWeight` (`frozen_det_neg_of_ball`).
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open PDE.Analysis.Operator
open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.FiniteRank
open scoped Sobolev RealInnerProductSpace Matrix

namespace NavierStokes.Nonuniqueness.Eigenvalue

open NavierStokes.Selfsimilar CAS.Numerics NavierStokes.Nonuniqueness.Determinant

/-- The product of two inverse-square-root capture weights lies in the certified rational
interval used to enclose the coordinate matrix. -/
theorem oddDualWeight_mul_mem (a b : Fin 25) :
    ((ampKLo a b : ℚ) : ℝ) ≤ oddDualWeight a * oddDualWeight b ∧
      oddDualWeight a * oddDualWeight b ≤ ((ampKHi a b : ℚ) : ℝ) := by
  obtain ⟨ha1, ha2⟩ := oddDualWeight_mem a
  obtain ⟨hb1, hb2⟩ := oddDualWeight_mem b
  have hsa : (0 : ℝ) < ampSLo a := by exact_mod_cast (ampSqrt_bounds a).2.2
  have hsb : (0 : ℝ) < ampSLo b := by exact_mod_cast (ampSqrt_bounds b).2.2
  have hk := oddDualWeight_mul_le a b
  have h0a : 0 ≤ oddDualWeight a := le_trans (by positivity) ha1
  have h0b : 0 ≤ oddDualWeight b := le_trans (by positivity) hb1
  refine ⟨?_, (le_abs_self _).trans hk⟩
  have e : ((ampKLo a b : ℚ) : ℝ) = (2 : ℝ) ^ 40 / ampSHi a * ((2 : ℝ) ^ 40 / ampSHi b) := by
    unfold ampKLo; push_cast; field_simp
  rw [e]
  exact mul_le_mul ha1 hb1 (by positivity) h0a

/-- **The entries of the coordinate matrix from the ball cross integrals.** For the weights
`σ j = c κ_j`, `c ≥ 0`, an enclosure `Lc` of the ball cross integrals of radius `εL` and the fit of
`c κ_i κ_j Lc` to `T - 1` over the ranges `[c ampKLo, c ampKHi]` of the products of the weights
put the entries of `1 + Λ` within `ε` of `T`. -/
theorem abs_coordinate_sub_le_of_ball (A : Fin 25 → OddCoefficients 300 150) {c : ℚ} (hc : 0 ≤ c)
    {σ : Fin 25 → ℝ} (hσ : ∀ j, σ j = c * oddDualWeight j) {Lc T : Fin 25 → Fin 25 → ℝ}
    {εL ε : ℝ}
    (hL : ∀ i j, |(∫ x in Metric.ball (0 : ℝ^3) 32,
        ⟪Determinant.compensatedOddEigenfunction publishedCompensation i x,
          (A j).cartesianVelocity x⟫) - Lc i j| ≤ εL)
    (hfit : ∀ i j, max |((c * ampKLo i j : ℚ) : ℝ) * Lc i j - (T i j - (if i = j then 1 else 0))|
      |((c * ampKHi i j : ℚ) : ℝ) * Lc i j - (T i j - (if i = j then 1 else 0))| +
        ((c * ampKHi i j : ℚ) : ℝ) * εL ≤ ε) (i j : Fin 25) :
    |σ j * (∫ x, ⟪oddDualField i x, (A j).cartesianVelocity x⟫) + (if i = j then 1 else 0) -
      T i j| ≤ ε := by
  obtain ⟨hk1, hk2⟩ := oddDualWeight_mul_mem i j
  have hc' : (0 : ℝ) ≤ c := by exact_mod_cast hc
  have hK0 : 0 ≤ oddDualWeight i * oddDualWeight j :=
    le_trans (by unfold ampKLo; positivity) hk1
  have hl : ((c * ampKLo i j : ℚ) : ℝ) ≤ c * (oddDualWeight i * oddDualWeight j) := by
    push_cast
    exact mul_le_mul_of_nonneg_left hk1 hc'
  have hh : c * (oddDualWeight i * oddDualWeight j) ≤ ((c * ampKHi i j : ℚ) : ℝ) := by
    push_cast
    exact mul_le_mul_of_nonneg_left hk2 hc'
  rw [hσ j, oddDualField, integral_inner_ballDual_left]
  set Λ := ∫ x in Metric.ball (0 : ℝ^3) 32,
      ⟪Determinant.compensatedOddEigenfunction publishedCompensation i x,
    (A j).cartesianVelocity x⟫
  set q := T i j - (if i = j then 1 else 0)
  have e : c * oddDualWeight j * (oddDualWeight i * Λ) + (if i = j then 1 else 0) - T i j =
      ((c * (oddDualWeight i * oddDualWeight j)) * Lc i j - q) +
        (c * (oddDualWeight i * oddDualWeight j)) * (Λ - Lc i j) := by
    simp only [q]; ring
  rw [e]
  have hmax := abs_mul_sub_le_max (c := Lc i j) (q := q) hl hh
  have hKL : |(c * (oddDualWeight i * oddDualWeight j)) * (Λ - Lc i j)| ≤
      ((c * ampKHi i j : ℚ) : ℝ) * εL := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hc' hK0)]
    exact mul_le_mul hh (hL i j) (abs_nonneg _) (le_trans (mul_nonneg hc' hK0) hh)
  exact (abs_add_le _ _).trans ((add_le_add hmax hKL).trans (hfit i j))

variable (A : Fin 25 → OddCoefficients 300 150) (hA : ∀ j, (A j).scale = frozenCandidate.scale)
  {c : ℚ} (hc : 0 ≤ c) {σ : Fin 25 → ℝ} (hσ : ∀ j, σ j = c * oddDualWeight j)

include hc hσ in
/-- **The negative determinant from the ball cross integrals.** -/
theorem det_neg_of_ball {X₀ Lf U Pf : Fin 25 → Fin 25 → ℤ} {a b c' : ℕ} {f p ε : ℚ}
    (hcheck : detSignCheck X₀ Lf U Pf a b c' f p ε = true) {Lc : Fin 25 → Fin 25 → ℝ} {εL : ℝ}
    (hL : ∀ i j, |(∫ x in Metric.ball (0 : ℝ^3) 32,
        ⟪Determinant.compensatedOddEigenfunction publishedCompensation i x,
          (A j).cartesianVelocity x⟫) - Lc i j| ≤ εL)
    (hfit : ∀ i j, max |((c * ampKLo i j : ℚ) : ℝ) * Lc i j - ((X₀ i j : ℝ) / 2 ^ a -
        (if i = j then 1 else 0))| |((c * ampKHi i j : ℚ) : ℝ) * Lc i j - ((X₀ i j : ℝ) / 2 ^ a -
          (if i = j then 1 else 0))| + ((c * ampKHi i j : ℚ) : ℝ) * εL ≤ (ε : ℝ)) :
    (1 + Determinant.coordinateMatrix oddTests energyWeight_pos oddDualField memLp_oddDualField
      (determinantField A hA σ)).det < 0 :=
  det_neg_of_enclosures A hA σ hcheck (abs_coordinate_sub_le_of_ball A hc hσ hL hfit)

include hc hσ in
/-- **The positive determinant from the ball cross integrals**, with the numerators `X₀` of
`-(1 + Λ)`. -/
theorem det_pos_of_ball {X₀ Lf U Pf : Fin 25 → Fin 25 → ℤ} {a b c' : ℕ} {f p ε : ℚ}
    (hcheck : detSignCheck X₀ Lf U Pf a b c' f p ε = true) {Lc : Fin 25 → Fin 25 → ℝ} {εL : ℝ}
    (hL : ∀ i j, |(∫ x in Metric.ball (0 : ℝ^3) 32,
        ⟪Determinant.compensatedOddEigenfunction publishedCompensation i x,
          (A j).cartesianVelocity x⟫) - Lc i j| ≤ εL)
    (hfit : ∀ i j, max |((c * ampKLo i j : ℚ) : ℝ) * Lc i j - (-((X₀ i j : ℝ) / 2 ^ a) -
        (if i = j then 1 else 0))| |((c * ampKHi i j : ℚ) : ℝ) * Lc i j - (-((X₀ i j : ℝ) / 2 ^ a) -
          (if i = j then 1 else 0))| + ((c * ampKHi i j : ℚ) : ℝ) * εL ≤ (ε : ℝ)) :
    0 < (1 + Determinant.coordinateMatrix oddTests energyWeight_pos oddDualField
      memLp_oddDualField (determinantField A hA σ)).det :=
  det_pos_of_enclosures A hA σ hcheck fun i j ↦ by
    have h := abs_coordinate_sub_le_of_ball A hc hσ hL hfit i j
    rwa [show ∀ x y : ℝ, -x - y = -(x - -y) from fun x y ↦ by ring, abs_neg]

/-- The fit of the numerators `X₀` at `2^-a` of `1 + Λ` to the centres `Lc` of the ball cross
integrals over the ranges `[c ampKLo, c ampKHi]` of the products of the weights, with the radius
`εL` of the centres, within `ε`. -/
def ballFitOk (X₀ : Fin 25 → Fin 25 → ℤ) (a : ℕ) (Lc : Fin 25 → Fin 25 → ℚ) (c εL ε : ℚ) : Bool :=
  (List.finRange 25).all fun i ↦ (List.finRange 25).all fun j ↦
    decide (max |c * ampKLo i j * Lc i j - ((X₀ i j : ℚ) / 2 ^ a - (if i = j then 1 else 0))|
        |c * ampKHi i j * Lc i j - ((X₀ i j : ℚ) / 2 ^ a - (if i = j then 1 else 0))| +
      c * ampKHi i j * εL ≤ ε)

/-- A passing fit check gives the fit of the enclosures of `det_neg_of_ball` and
`det_pos_of_ball`. -/
theorem ballFitOk_spec {X₀ : Fin 25 → Fin 25 → ℤ} {a : ℕ} {Lc : Fin 25 → Fin 25 → ℚ}
    {c εL ε : ℚ} (h : ballFitOk X₀ a Lc c εL ε = true) (i j : Fin 25) :
    max |((c * ampKLo i j : ℚ) : ℝ) * (Lc i j : ℝ) - ((X₀ i j : ℝ) / 2 ^ a -
        (if i = j then 1 else 0))| |((c * ampKHi i j : ℚ) : ℝ) * (Lc i j : ℝ) -
          ((X₀ i j : ℝ) / 2 ^ a - (if i = j then 1 else 0))| +
      ((c * ampKHi i j : ℚ) : ℝ) * (εL : ℝ) ≤ (ε : ℝ) := by
  unfold ballFitOk at h
  rw [List.all_eq_true] at h
  have h2 := h i (List.mem_finRange i)
  rw [List.all_eq_true] at h2
  have h3 := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true (h2 j (List.mem_finRange j)))
  push_cast at h3 ⊢
  split_ifs at h3 ⊢ <;> simpa using h3

/-- **The determinant field of the frozen odd fields from the ball cross integrals.** -/
theorem frozen_det_neg_of_ball {X₀ Lf U Pf : Fin 25 → Fin 25 → ℤ} {a b c' : ℕ} {f p ε : ℚ}
    (hcheck : detSignCheck X₀ Lf U Pf a b c' f p ε = true)
    {Lc : Fin 25 → Fin 25 → ℝ} {εL : ℝ}
    (hL : ∀ i j, |(∫ x in Metric.ball (0 : ℝ^3) 32,
        ⟪Determinant.compensatedOddEigenfunction publishedCompensation i x,
          (frozenOddFields j).cartesianVelocity x⟫) - Lc i j| ≤ εL)
    (hfit : ∀ i j, max |((ampKLo i j : ℚ) : ℝ) * Lc i j - ((X₀ i j : ℝ) / 2 ^ a -
        (if i = j then 1 else 0))| |((ampKHi i j : ℚ) : ℝ) * Lc i j - ((X₀ i j : ℝ) / 2 ^ a -
          (if i = j then 1 else 0))| + ((ampKHi i j : ℚ) : ℝ) * εL ≤ (ε : ℝ)) :
    (1 + Determinant.coordinateMatrix oddTests energyWeight_pos oddDualField memLp_oddDualField
      (determinantField frozenOddFields frozenOddFields_scale_eq oddDualWeight)).det < 0 :=
  det_neg_of_ball frozenOddFields frozenOddFields_scale_eq zero_le_one
    (fun j ↦ by rw [Rat.cast_one, one_mul]) hcheck hL fun i j ↦ by
      simpa only [one_mul] using hfit i j

end NavierStokes.Nonuniqueness.Eigenvalue
