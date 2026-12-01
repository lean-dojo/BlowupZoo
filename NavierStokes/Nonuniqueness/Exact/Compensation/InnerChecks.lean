/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Compensation.InnerPrograms

/-!
# What the tests of (4.71) inside the ball say about the stored numbers

## Motivation

The certificate of the bound (4.71) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 42) inside
the ball runs `innerRow` of `Compensation/InnerPrograms.lean` in the kernel and gets `true`.
What does a passing test say about the integers in the slots, before any analysis?

## The idea

The programs work on natural numbers with biases and offsets. Here the biases are removed. The
coefficients of the model of a cell are `2^520` plus the integer combinations `coefInt` of the
signed slots. At a point with the coordinates `r = R / Dr - 2`, `s = S / Ds - 2` these
combinations against the six monomials add up to `Dr² Ds²` times eight times the model: the
bilinear interpolant of the four corner slots plus `r (r - 1) B₀ / 8 + s (s - 1) B₁ / 8` with
the sums `B₀`, `B₁` of the second differences. A passing test at a point is Sylvester's
criterion for the integer matrix of the six entries plus the shift, so its form is bounded
below. The tests of a cell are inequalities between integers.

## Main results

* `coefInt` (definition), `cast_cellCoef` (all slots below `2^512`): the coefficients without
  the offset.
* `coefInt_poly`, `coefInt_poly_div`, `sum_mul_monomial` (all integers, all points): the
  coefficients against the monomials are the model.
* `entryValue_sub_pointBias`, `entryValue_div_eq` (all slots at most twice the bias): the value
  of an entry at a point without its bias, and over the scale.
* `firstNode`, `lastNode`, `lineCoord`, `nodeCoord` (definitions): the angular nodes of a cell
  and the coordinates of a line and of a node that the tests use. `lineTest_spec` (all bands):
  what a passing test on a line gives.
* `pointTest_spec` (all coefficients, monomials and slots): the form of the six values at a
  point is at least minus the shift.
* `devLe_spec`, `CellBounds`, `cellEntryCheck_spec` (all readers): the tests of a cell.
* `InnerRowFacts`, `innerRow_spec` (all bands and rows): what a passing row gives, test by
  test.

## Relations

`quadForm_nonneg_of_sylvester3SlotCheck`, `cast_biasedAbs`, `natAll_spec`, `chunkSlot_eq`
(SymLean). The analysis is in `ExactCert/Strain/`: `InnerPoints.lean` reads a tested point
(`le_form_model_add_of_point`), `Inner.lean` takes `InnerRowFacts` (`cell_lower`), and
`InnerFinal.lean` applies `innerRow_spec` to the tests that the kernel has run.

## What stays open

Nothing here; the statements are about integers only.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Compensation

open CAS.Numerics NavierStokes.SpectralProfile Finset

/-! ### The coefficients of the model -/

/-- The value of `pick6` at each of the six indices. -/
theorem pick6_eq {α : Type} (a₀ a₁ a₂ a₃ a₄ a₅ : α) :
    pick6 a₀ a₁ a₂ a₃ a₄ a₅ 0 = a₀ ∧ pick6 a₀ a₁ a₂ a₃ a₄ a₅ 1 = a₁ ∧
      pick6 a₀ a₁ a₂ a₃ a₄ a₅ 2 = a₂ ∧ pick6 a₀ a₁ a₂ a₃ a₄ a₅ 3 = a₃ ∧
      pick6 a₀ a₁ a₂ a₃ a₄ a₅ 4 = a₄ ∧ pick6 a₀ a₁ a₂ a₃ a₄ a₅ 5 = a₅ :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The coefficients of the model of an entry on a cell, as integers.** From the signed slots
`x₀₀, x₁₀, x₀₁, x₁₁` of the corners, their sum `g`, and the sums `u`, `v` of the neighbours
across and along the rows: with `B₀ = u - g` and `B₁ = v - g`, eight times the model at the
point `(r' - 2, s' - 2)` is `c₀ + c₁ r' + c₂ s' + c₃ r' s' + c₄ r'² + c₅ s'²`. -/
def coefInt (x₀₀ x₁₀ x₀₁ x₁₁ g u v : ℤ) (a : ℕ) : ℤ :=
  pick6 (72 * x₀₀ + 32 * x₁₁ + 6 * (u + v) - 48 * (x₁₀ + x₀₁) - 12 * g)
    (24 * x₁₀ + 16 * x₀₁ + 5 * g - (24 * x₀₀ + 16 * x₁₁ + 5 * u))
    (24 * x₀₁ + 16 * x₁₀ + 5 * g - (24 * x₀₀ + 16 * x₁₁ + 5 * v))
    (8 * (x₁₁ + x₀₀) - 8 * (x₁₀ + x₀₁)) (u - g) (v - g) a

/-- **The stored coefficients are the integer coefficients plus the offset.** For corner slots
at most `2 b` with the bias `b`, sums `u`, `v` of four such slots and an offset `off ≥ 288 b`,
the coefficient `a` of `cellCoef` is `off` plus `coefInt` of the signed values, plus `8 b` for
`a = 0`. No subtraction of natural numbers is cut off. -/
theorem cast_cellCoef {off b x₀₀ x₁₀ x₀₁ x₁₁ g u v : ℕ} (hoff : 288 * b ≤ off)
    (h₀₀ : x₀₀ ≤ 2 * b) (h₁₀ : x₁₀ ≤ 2 * b) (h₀₁ : x₀₁ ≤ 2 * b) (h₁₁ : x₁₁ ≤ 2 * b)
    (hg : g = x₀₀ + x₁₀ + x₀₁ + x₁₁) (hu : u ≤ 8 * b) (hv : v ≤ 8 * b) {a : ℕ} (ha : a < 6) :
    ((cellCoef off x₀₀ x₁₀ x₀₁ x₁₁ g u v a : ℕ) : ℤ) =
      off + coefInt ((x₀₀ : ℤ) - b) ((x₁₀ : ℤ) - b) ((x₀₁ : ℤ) - b) ((x₁₁ : ℤ) - b)
        ((g : ℤ) - 4 * b) ((u : ℤ) - 4 * b) ((v : ℤ) - 4 * b) a +
        (if a = 0 then 8 * (b : ℤ) else 0) := by
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := pick6_eq
    (72 * ((x₀₀ : ℤ) - b) + 32 * ((x₁₁ : ℤ) - b) + 6 * (((u : ℤ) - 4 * b) + ((v : ℤ) - 4 * b)) -
      48 * (((x₁₀ : ℤ) - b) + ((x₀₁ : ℤ) - b)) - 12 * ((g : ℤ) - 4 * b))
    (24 * ((x₁₀ : ℤ) - b) + 16 * ((x₀₁ : ℤ) - b) + 5 * ((g : ℤ) - 4 * b) -
      (24 * ((x₀₀ : ℤ) - b) + 16 * ((x₁₁ : ℤ) - b) + 5 * ((u : ℤ) - 4 * b)))
    (24 * ((x₀₁ : ℤ) - b) + 16 * ((x₁₀ : ℤ) - b) + 5 * ((g : ℤ) - 4 * b) -
      (24 * ((x₀₀ : ℤ) - b) + 16 * ((x₁₁ : ℤ) - b) + 5 * ((v : ℤ) - 4 * b)))
    (8 * (((x₁₁ : ℤ) - b) + ((x₀₀ : ℤ) - b)) - 8 * (((x₁₀ : ℤ) - b) + ((x₀₁ : ℤ) - b)))
    (((u : ℤ) - 4 * b) - ((g : ℤ) - 4 * b)) (((v : ℤ) - 4 * b) - ((g : ℤ) - 4 * b))
  obtain ⟨q0, q1, q2, q3, q4, q5⟩ := pick6_eq
    (off + (72 * x₀₀ + 32 * x₁₁) + 6 * (u + v) - (48 * (x₁₀ + x₀₁) + 12 * g))
    (off + (24 * x₁₀ + 16 * x₀₁) + 5 * g - (24 * x₀₀ + 16 * x₁₁ + 5 * u))
    (off + (24 * x₀₁ + 16 * x₁₀) + 5 * g - (24 * x₀₀ + 16 * x₁₁ + 5 * v))
    (off + 8 * (x₁₁ + x₀₀) - 8 * (x₁₀ + x₀₁)) (off + u - g) (off + v - g)
  have e : cellCoef off x₀₀ x₁₀ x₀₁ x₁₁ g u v a =
      pick6 (off + (72 * x₀₀ + 32 * x₁₁) + 6 * (u + v) - (48 * (x₁₀ + x₀₁) + 12 * g))
        (off + (24 * x₁₀ + 16 * x₀₁) + 5 * g - (24 * x₀₀ + 16 * x₁₁ + 5 * u))
        (off + (24 * x₀₁ + 16 * x₁₀) + 5 * g - (24 * x₀₀ + 16 * x₁₁ + 5 * v))
        (off + 8 * (x₁₁ + x₀₀) - 8 * (x₁₀ + x₀₁)) (off + u - g) (off + v - g) a := rfl
  rw [e]
  unfold coefInt
  interval_cases a
  · rw [q0, p0, ite_eq_left rfl]
    omega
  · rw [q1, p1, ite_eq_right (by norm_num)]
    omega
  · rw [q2, p2, ite_eq_right (by norm_num)]
    omega
  · rw [q3, p3, ite_eq_right (by norm_num)]
    omega
  · rw [q4, p4, ite_eq_right (by norm_num)]
    omega
  · rw [q5, p5, ite_eq_right (by norm_num)]
    omega

/-- **The coefficients as a polynomial in the coordinates.** For real `r`, `s` the six
coefficients against `1, r + 2, s + 2, (r + 2)(s + 2), (r + 2)², (s + 2)²` add up to
`8 ((1 - r)(1 - s) x₀₀ + r (1 - s) x₁₀ + (1 - r) s x₀₁ + r s x₁₁) + r (r - 1) (u - g)` plus
`s (s - 1) (v - g)`, with `g` the sum of the four corner values: eight times the model. -/
theorem coefInt_poly (x₀₀ x₁₀ x₀₁ x₁₁ u v : ℤ) (r s : ℝ) :
    (coefInt x₀₀ x₁₀ x₀₁ x₁₁ (x₀₀ + x₁₀ + x₀₁ + x₁₁) u v 0 : ℝ) +
        coefInt x₀₀ x₁₀ x₀₁ x₁₁ (x₀₀ + x₁₀ + x₀₁ + x₁₁) u v 1 * (r + 2) +
        coefInt x₀₀ x₁₀ x₀₁ x₁₁ (x₀₀ + x₁₀ + x₀₁ + x₁₁) u v 2 * (s + 2) +
        coefInt x₀₀ x₁₀ x₀₁ x₁₁ (x₀₀ + x₁₀ + x₀₁ + x₁₁) u v 3 * ((r + 2) * (s + 2)) +
        coefInt x₀₀ x₁₀ x₀₁ x₁₁ (x₀₀ + x₁₀ + x₀₁ + x₁₁) u v 4 * (r + 2) ^ 2 +
        coefInt x₀₀ x₁₀ x₀₁ x₁₁ (x₀₀ + x₁₀ + x₀₁ + x₁₁) u v 5 * (s + 2) ^ 2 =
      8 * ((1 - r) * (1 - s) * x₀₀ + r * (1 - s) * x₁₀ + (1 - r) * s * x₀₁ + r * s * x₁₁) +
        r * (r - 1) * (u - (x₀₀ + x₁₀ + x₀₁ + x₁₁)) +
        s * (s - 1) * (v - (x₀₀ + x₁₀ + x₀₁ + x₁₁)) := by
  obtain ⟨p0, p1, p2, p3, p4, p5⟩ := pick6_eq
    (72 * x₀₀ + 32 * x₁₁ + 6 * (u + v) - 48 * (x₁₀ + x₀₁) - 12 * (x₀₀ + x₁₀ + x₀₁ + x₁₁))
    (24 * x₁₀ + 16 * x₀₁ + 5 * (x₀₀ + x₁₀ + x₀₁ + x₁₁) - (24 * x₀₀ + 16 * x₁₁ + 5 * u))
    (24 * x₀₁ + 16 * x₁₀ + 5 * (x₀₀ + x₁₀ + x₀₁ + x₁₁) - (24 * x₀₀ + 16 * x₁₁ + 5 * v))
    (8 * (x₁₁ + x₀₀) - 8 * (x₁₀ + x₀₁)) (u - (x₀₀ + x₁₀ + x₀₁ + x₁₁))
    (v - (x₀₀ + x₁₀ + x₀₁ + x₁₁))
  unfold coefInt
  rw [p0, p1, p2, p3, p4, p5]
  push_cast
  ring

/-- **The polynomial of the coefficients of a cell is eight times the model of its slots.** For
the coefficients `c` of the signed slots (bias `b`) of a cell and a scale `K ≠ 0`, the
polynomial at `(r + 2, s + 2)` is `8 K` times the bilinear interpolant of the four corner
values `(x - b) / K`, plus `r (r - 1) (u - g) + s (s - 1) (v - g)`. -/
theorem coefInt_poly_div {x₀₀ x₁₀ x₀₁ x₁₁ g u v : ℕ} (hg : g = x₀₀ + x₁₀ + x₀₁ + x₁₁) (b : ℕ)
    {K : ℝ} (hK : K ≠ 0) (r s : ℝ) (c : ℕ → ℤ)
    (hc : c = coefInt ((x₀₀ : ℤ) - b) ((x₁₀ : ℤ) - b) ((x₀₁ : ℤ) - b) ((x₁₁ : ℤ) - b)
      ((g : ℤ) - 4 * b) ((u : ℤ) - 4 * b) ((v : ℤ) - 4 * b)) :
    (c 0 : ℝ) + c 1 * (r + 2) + c 2 * (s + 2) + c 3 * ((r + 2) * (s + 2)) +
        c 4 * (r + 2) ^ 2 + c 5 * (s + 2) ^ 2 =
      8 * (K * ((1 - r) * (1 - s) * (((x₀₀ : ℝ) - b) / K) +
          r * (1 - s) * (((x₁₀ : ℝ) - b) / K) + (1 - r) * s * (((x₀₁ : ℝ) - b) / K) +
          r * s * (((x₁₁ : ℝ) - b) / K))) +
        r * (r - 1) * (((u : ℤ) - g : ℤ) : ℝ) + s * (s - 1) * (((v : ℤ) - g : ℤ) : ℝ) := by
  have hgI : ((g : ℤ) - 4 * b) =
      ((x₀₀ : ℤ) - b) + ((x₁₀ : ℤ) - b) + ((x₀₁ : ℤ) - b) + ((x₁₁ : ℤ) - b) := by
    rw [hg]
    push_cast
    ring
  rw [hc, hgI, coefInt_poly, hg]
  push_cast
  field_simp
  ring

/-- **Six coefficients against the monomials of a point.** For any coefficients `c` and a point
with the natural coordinates `R`, `S` on the scales `Dr`, `Ds`, the sum `∑ₐ cₐ mₐ` is
`Dr² Ds²` times the polynomial `c₀ + c₁ r' + c₂ s' + c₃ r' s' + c₄ r'² + c₅ s'²` at
`r' = R / Dr`, `s' = S / Ds`. -/
theorem sum_mul_monomial (c : ℕ → ℤ) {Dr Ds : ℕ} (hDr : 0 < Dr) (hDs : 0 < Ds) (R S : ℕ) :
    ((∑ a ∈ range 6, c a * (monomial Dr Ds R S a : ℤ) : ℤ) : ℝ) =
      (Dr : ℝ) ^ 2 * (Ds : ℝ) ^ 2 *
        (c 0 + c 1 * ((R : ℝ) / Dr) + c 2 * ((S : ℝ) / Ds) +
          c 3 * ((R : ℝ) / Dr * ((S : ℝ) / Ds)) + c 4 * ((R : ℝ) / Dr) ^ 2 +
          c 5 * ((S : ℝ) / Ds) ^ 2) := by
  have hDr' : (Dr : ℝ) ≠ 0 := (Nat.cast_pos.mpr hDr).ne'
  have hDs' : (Ds : ℝ) ≠ 0 := (Nat.cast_pos.mpr hDs).ne'
  obtain ⟨m0, m1, m2, m3, m4, m5⟩ := pick6_eq
    (Nat.mul (Nat.mul Dr Dr) (Nat.mul Ds Ds)) (Nat.mul (Nat.mul R Dr) (Nat.mul Ds Ds))
    (Nat.mul (Nat.mul S Ds) (Nat.mul Dr Dr)) (Nat.mul (Nat.mul R S) (Nat.mul Dr Ds))
    (Nat.mul (Nat.mul R R) (Nat.mul Ds Ds)) (Nat.mul (Nat.mul S S) (Nat.mul Dr Dr))
  simp only [sum_range_succ, sum_range_zero, zero_add]
  unfold monomial
  rw [m0, m1, m2, m3, m4, m5]
  simp only [Nat.mul_eq]
  push_cast
  field_simp

/-- The offset of the coefficients is at least `288` times the bias of the slots of `G`. -/
theorem cellOffset_ge : 288 * slotBias 512 ≤ cellOffset := by cega

/-- **The value of an entry at a point without its bias.** For corner slots at most twice the
bias and sums `u`, `v` of four such slots, the value of the entry minus the bias of the point
is `∑ₐ cₐ mₐ + Z (V - 2²⁵⁵)`, with the integer coefficients `c` of the signed slots and the
signed slot of `Q`. -/
theorem entryValue_sub_pointBias {x₀₀ x₁₀ x₀₁ x₁₁ g u v : ℕ} (h₀₀ : x₀₀ ≤ 2 * slotBias 512)
    (h₁₀ : x₁₀ ≤ 2 * slotBias 512) (h₀₁ : x₀₁ ≤ 2 * slotBias 512)
    (h₁₁ : x₁₁ ≤ 2 * slotBias 512) (hg : g = x₀₀ + x₁₀ + x₀₁ + x₁₁)
    (hu : u ≤ 8 * slotBias 512) (hv : v ≤ 8 * slotBias 512) (m : ℕ → ℕ) (V : ℕ) :
    ((entryValue (cellCoef cellOffset x₀₀ x₁₀ x₀₁ x₁₁ g u v) m (pointScale m) V : ℕ) : ℤ) -
        (pointBias m : ℤ) =
      ∑ a ∈ range 6,
          coefInt ((x₀₀ : ℤ) - slotBias 512) ((x₁₀ : ℤ) - slotBias 512)
            ((x₀₁ : ℤ) - slotBias 512) ((x₁₁ : ℤ) - slotBias 512)
            ((g : ℤ) - 4 * slotBias 512) ((u : ℤ) - 4 * slotBias 512)
            ((v : ℤ) - 4 * slotBias 512) a * (m a : ℤ) +
        (pointScale m : ℤ) * ((V : ℤ) - slotBias 256) := by
  have c := fun (a : ℕ) (ha : a < 6) ↦
    cast_cellCoef cellOffset_ge h₀₀ h₁₀ h₀₁ h₁₁ hg hu hv ha
  have c0 := c 0 (by norm_num)
  have c1 := c 1 (by norm_num)
  have c2 := c 2 (by norm_num)
  have c3 := c 3 (by norm_num)
  have c4 := c 4 (by norm_num)
  have c5 := c 5 (by norm_num)
  rw [ite_eq_left rfl] at c0
  rw [ite_eq_right (by norm_num)] at c1 c2 c3 c4 c5
  have e1 : ((entryValue (cellCoef cellOffset x₀₀ x₁₀ x₀₁ x₁₁ g u v) m (pointScale m) V :
      ℕ) : ℤ) =
      (cellCoef cellOffset x₀₀ x₁₀ x₀₁ x₁₁ g u v 0 : ℤ) * m 0 +
        (cellCoef cellOffset x₀₀ x₁₀ x₀₁ x₁₁ g u v 1 : ℤ) * m 1 +
        ((cellCoef cellOffset x₀₀ x₁₀ x₀₁ x₁₁ g u v 2 : ℤ) * m 2 +
          (cellCoef cellOffset x₀₀ x₁₀ x₀₁ x₁₁ g u v 3 : ℤ) * m 3) +
        ((cellCoef cellOffset x₀₀ x₁₀ x₀₁ x₁₁ g u v 4 : ℤ) * m 4 +
          (cellCoef cellOffset x₀₀ x₁₀ x₀₁ x₁₁ g u v 5 : ℤ) * m 5 +
          (pointScale m : ℤ) * V) := by
    unfold entryValue
    simp only [Nat.add_eq, Nat.mul_eq]
    push_cast
    ring
  have e2 : ((pointBias m : ℕ) : ℤ) =
      (cellOffset : ℤ) * ((m 0 : ℤ) + m 1 + (m 2 + m 3) + (m 4 + m 5)) +
        8 * (slotBias 512 : ℤ) * m 0 + (pointScale m : ℤ) * slotBias 256 := by
    unfold pointBias monomialSum
    simp only [Nat.add_eq, Nat.mul_eq]
    push_cast
    ring
  rw [e1, e2, c0, c1, c2, c3, c4, c5]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  ring

/-- The division of a value at a point by its scale, in real numbers: if the value is
`m₀ p + 8 m₀ (44 P) w` and the scale is `8 m₀ · 44 P Q`, the quotient is
`p / (8 · 44 P Q) + w / Q`. -/
theorem div_pointScale_eq {x m₀ p w P Q : ℝ} (hx : x = m₀ * p + 8 * m₀ * (44 * P) * w)
    (hm₀ : m₀ ≠ 0) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    x / (8 * m₀ * (44 * (P * Q))) = p / (8 * (44 * (P * Q))) + w / Q := by
  rw [hx]
  field_simp

/-- **The value of an entry at a point, on the scale of the entries.** For corner slots at
most twice the bias and sums `u`, `v` of four such slots, the value of the entry at the point
with the coordinates `R / Dr`, `S / Ds`, without the bias of the point and over
`8 Dr² Ds² · 44 · 2^430`, is the polynomial of the integer coefficients at the coordinates over
`8 · 44 · 2^430`, plus the signed slot of `Q` over `2²⁰⁸`. -/
theorem entryValue_div_eq {x₀₀ x₁₀ x₀₁ x₁₁ g u v : ℕ} (h₀₀ : x₀₀ ≤ 2 * slotBias 512)
    (h₁₀ : x₁₀ ≤ 2 * slotBias 512) (h₀₁ : x₀₁ ≤ 2 * slotBias 512)
    (h₁₁ : x₁₁ ≤ 2 * slotBias 512) (hg : g = x₀₀ + x₁₀ + x₀₁ + x₁₁)
    (hu : u ≤ 8 * slotBias 512) (hv : v ≤ 8 * slotBias 512) {Dr Ds : ℕ} (hDr : 0 < Dr)
    (hDs : 0 < Ds) (R S V : ℕ) (c : ℕ → ℤ)
    (hc : c = coefInt ((x₀₀ : ℤ) - slotBias 512) ((x₁₀ : ℤ) - slotBias 512)
      ((x₀₁ : ℤ) - slotBias 512) ((x₁₁ : ℤ) - slotBias 512) ((g : ℤ) - 4 * slotBias 512)
      ((u : ℤ) - 4 * slotBias 512) ((v : ℤ) - 4 * slotBias 512)) :
    (((entryValue (cellCoef cellOffset x₀₀ x₁₀ x₀₁ x₁₁ g u v) (monomial Dr Ds R S)
          (pointScale (monomial Dr Ds R S)) V : ℕ) : ℝ) -
        (pointBias (monomial Dr Ds R S) : ℝ)) /
        (8 * (monomial Dr Ds R S 0 : ℝ) * (44 * 2 ^ 430)) =
      ((c 0 : ℝ) + c 1 * ((R : ℝ) / Dr) + c 2 * ((S : ℝ) / Ds) +
          c 3 * ((R : ℝ) / Dr * ((S : ℝ) / Ds)) + c 4 * ((R : ℝ) / Dr) ^ 2 +
          c 5 * ((S : ℝ) / Ds) ^ 2) / (8 * (44 * 2 ^ 430)) +
        ((V : ℝ) - (slotBias 256 : ℝ)) / 2 ^ 208 := by
  have hval := entryValue_sub_pointBias h₀₀ h₁₀ h₀₁ h₁₁ hg hu hv (monomial Dr Ds R S) V
  rw [← hc] at hval
  -- the two natural numbers with the offset `2^520` inside become variables
  generalize entryValue (cellCoef cellOffset x₀₀ x₁₀ x₀₁ x₁₁ g u v) (monomial Dr Ds R S)
    (pointScale (monomial Dr Ds R S)) V = EV at hval ⊢
  generalize pointBias (monomial Dr Ds R S) = PB at hval ⊢
  -- the power `2^222` of the scale of `Q` stays a variable, so that no tactic evaluates it
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = Nat.pow 2 222 := ⟨_, rfl⟩
  have hqR : (q : ℝ) = 2 ^ 222 := by
    rw [hq, show Nat.pow 2 222 = 2 ^ 222 from rfl, Nat.cast_pow, Nat.cast_ofNat]
  have hm0 : ((monomial Dr Ds R S 0 : ℕ) : ℝ) = (Dr : ℝ) ^ 2 * (Ds : ℝ) ^ 2 := by
    change ((Nat.mul (Nat.mul Dr Dr) (Nat.mul Ds Ds) : ℕ) : ℝ) = _
    simp only [Nat.mul_eq]
    push_cast
    ring
  have hPS : pointScale (monomial Dr Ds R S) = 8 * monomial Dr Ds R S 0 * (44 * q) := by
    rw [hq]
    rfl
  have hDr' : (Dr : ℝ) ≠ 0 := (Nat.cast_pos.mpr hDr).ne'
  have hDs' : (Ds : ℝ) ≠ 0 := (Nat.cast_pos.mpr hDs).ne'
  have key : (EV : ℝ) - (PB : ℝ) =
      (Dr : ℝ) ^ 2 * (Ds : ℝ) ^ 2 *
          ((c 0 : ℝ) + c 1 * ((R : ℝ) / Dr) + c 2 * ((S : ℝ) / Ds) +
            c 3 * ((R : ℝ) / Dr * ((S : ℝ) / Ds)) + c 4 * ((R : ℝ) / Dr) ^ 2 +
            c 5 * ((S : ℝ) / Ds) ^ 2) +
        8 * ((Dr : ℝ) ^ 2 * (Ds : ℝ) ^ 2) * (44 * (q : ℝ)) *
          ((V : ℝ) - (slotBias 256 : ℝ)) := by
    rw [← sum_mul_monomial c hDr hDs R S, ← hm0]
    have e : (8 * ((monomial Dr Ds R S 0 : ℕ) : ℝ) * (44 * (q : ℝ))) =
        ((pointScale (monomial Dr Ds R S) : ℕ) : ℝ) := by
      rw [hPS]
      push_cast
      ring
    rw [e]
    have hcast := congrArg (Int.cast : ℤ → ℝ) hval
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast] at hcast
    exact hcast
  have h430 : (44 * 2 ^ 430 : ℝ) = 44 * ((q : ℝ) * 2 ^ 208) := by
    rw [hqR, show (430 : ℕ) = 222 + 208 by norm_num, pow_add]
  rw [hm0, h430]
  exact div_pointScale_eq key (mul_ne_zero (pow_ne_zero 2 hDr') (pow_ne_zero 2 hDs'))
    (by rw [hqR]; positivity) (by positivity)

/-! ### The test at a point -/

/-- **A passing test at a point.** If `pointTest σ coef m (v 0) … (v 5)` passes, the form of the
six values `entryValue (coef e) m (pointScale m) (v e) - pointBias m` is at least
`-8 m₀ σ |w|²`. -/
theorem pointTest_spec {σ : ℕ} {coef : ℕ → ℕ → ℕ} {m : ℕ → ℕ} {v : Fin 6 → ℕ}
    (h : pointTest σ coef m (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) = true) (w : Fin 3 → ℝ) :
    -((8 * m 0 * σ : ℕ) : ℝ) * ∑ i, w i ^ 2 ≤
      ∑ e : Fin 6, symmetricSixWeight w e *
        (((entryValue (coef e) m (pointScale m) (v e) : ℕ) : ℝ) - (pointBias m : ℝ)) := by
  have key := quadForm_nonneg_of_sylvester3SlotCheck h w
  simp only [Fin.sum_univ_three, Fin.sum_univ_six, symmetricSixWeight, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val, Matrix.empty_val', Nat.add_eq,
    Nat.mul_eq, Nat.cast_add, Nat.cast_mul, Fin.val_zero, Fin.val_one, Fin.val_two,
    Fin.isValue] at key ⊢
  have e3 : ((3 : Fin 6) : ℕ) = 3 := rfl
  have e4 : ((4 : Fin 6) : ℕ) = 4 := rfl
  have e5 : ((5 : Fin 6) : ℕ) = 5 := rfl
  rw [e3, e4, e5, ← sub_nonneg]
  convert key using 1
  push_cast
  ring

/-! ### The tests of a cell -/

/-- The test of a deviation, as integers: `|4 (a + c - 2 m) - (u - g)| ≤ H`. -/
theorem devLe_spec {H a m c g u : ℕ} (h : devLe H a m c g u = true) :
    |4 * ((a : ℤ) + c - 2 * m) - ((u : ℤ) - g)| ≤ H := by
  have h1 : biasedAbs (8 * m + u) (4 * (a + c) + g) ≤ H := Nat.le_of_ble_eq_true h
  have h2 := cast_biasedAbs (8 * m + u) (4 * (a + c) + g)
  push_cast at h2
  have e : 4 * ((a : ℤ) + c - 2 * m) - ((u : ℤ) - g) = 4 * ((a : ℤ) + c) + g - (8 * m + u) := by
    ring
  rw [e, ← h2]
  exact_mod_cast h1

/-- **What the tests of a cell give for one entry**, for readers `rA`, `rJ`, `rC`, `rD` of the
rows below the cell, of its two rows, and above it (a reader takes the node index plus `2`).
The fields are inequalities between the natural numbers as integers; equal biases cancel in
each. -/
structure CellBounds (Hβ Hθ Cβ Cθ L : ℕ) (rA rJ rC rD : ℕ → ℕ) (n : ℕ) : Prop where
  /-- The second difference across the rows at the corner `(j, n)` against the mean. -/
  beta₀₀ : |4 * ((rA (n + 2) : ℤ) + rC (n + 2) - 2 * rJ (n + 2)) -
    ((cornerSum rA rD n : ℤ) - cornerSum rJ rC n)| ≤ (Hβ : ℤ)
  /-- The same at the corner `(j + 1, n)`. -/
  beta₁₀ : |4 * ((rJ (n + 2) : ℤ) + rD (n + 2) - 2 * rC (n + 2)) -
    ((cornerSum rA rD n : ℤ) - cornerSum rJ rC n)| ≤ (Hβ : ℤ)
  /-- The same at the corner `(j, n + 1)`. -/
  beta₀₁ : |4 * ((rA (n + 3) : ℤ) + rC (n + 3) - 2 * rJ (n + 3)) -
    ((cornerSum rA rD n : ℤ) - cornerSum rJ rC n)| ≤ (Hβ : ℤ)
  /-- The same at the corner `(j + 1, n + 1)`. -/
  beta₁₁ : |4 * ((rJ (n + 3) : ℤ) + rD (n + 3) - 2 * rC (n + 3)) -
    ((cornerSum rA rD n : ℤ) - cornerSum rJ rC n)| ≤ (Hβ : ℤ)
  /-- The second difference along the rows at the corner `(j, n)` against the mean. -/
  theta₀₀ : |4 * ((rJ (n + 1) : ℤ) + rJ (n + 3) - 2 * rJ (n + 2)) -
    ((thetaSum rJ rC n : ℤ) - cornerSum rJ rC n)| ≤ (Hθ : ℤ)
  /-- The same at the corner `(j, n + 1)`. -/
  theta₀₁ : |4 * ((rJ (n + 2) : ℤ) + rJ (n + 4) - 2 * rJ (n + 3)) -
    ((thetaSum rJ rC n : ℤ) - cornerSum rJ rC n)| ≤ (Hθ : ℤ)
  /-- The same at the corner `(j + 1, n)`. -/
  theta₁₀ : |4 * ((rC (n + 1) : ℤ) + rC (n + 3) - 2 * rC (n + 2)) -
    ((thetaSum rJ rC n : ℤ) - cornerSum rJ rC n)| ≤ (Hθ : ℤ)
  /-- The same at the corner `(j + 1, n + 1)`. -/
  theta₁₁ : |4 * ((rC (n + 2) : ℤ) + rC (n + 4) - 2 * rC (n + 3)) -
    ((thetaSum rJ rC n : ℤ) - cornerSum rJ rC n)| ≤ (Hθ : ℤ)
  /-- The sum of the four second differences across the rows. -/
  curvβ : |(cornerSum rA rD n : ℤ) - cornerSum rJ rC n| ≤ (Cβ : ℤ)
  /-- The sum of the four second differences along the rows. -/
  curvθ : |(thetaSum rJ rC n : ℤ) - cornerSum rJ rC n| ≤ (Cθ : ℤ)
  /-- The derivative of the model in `r`. -/
  slope : |(cellCoefAt rA rJ rC rD n 1 : ℤ) - (cellOffset : ℤ)| +
    5 * |(cellCoefAt rA rJ rC rD n 3 : ℤ) - (cellOffset : ℤ)| +
    11 * |(cellCoefAt rA rJ rC rD n 4 : ℤ) - (cellOffset : ℤ)| ≤ (L : ℤ)

/-- **A passing test of a cell for one entry** gives the bounds of `CellBounds`. -/
theorem cellEntryCheck_spec {Hβ Hθ Cβ Cθ L : ℕ} {rA rJ rC rD : ℕ → ℕ} {n : ℕ}
    (h : cellEntryCheck Hβ Hθ Cβ Cθ L rA rJ rC rD n = true) :
    CellBounds Hβ Hθ Cβ Cθ L rA rJ rC rD n := by
  unfold cellEntryCheck at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, t1⟩, t2⟩, t3⟩, t4⟩, c1⟩, c2⟩, s⟩ := h
  have hc : ∀ {x y H : ℕ}, Nat.ble (biasedAbs x y) H = true → |(y : ℤ) - x| ≤ H := by
    intro x y H hxy
    rw [← cast_biasedAbs]
    exact_mod_cast Nat.le_of_ble_eq_true hxy
  refine ⟨devLe_spec b1, devLe_spec b2, devLe_spec b3, devLe_spec b4, devLe_spec t1,
    devLe_spec t2, devLe_spec t3, devLe_spec t4, hc c1, hc c2, ?_⟩
  have hs : biasedAbs cellOffset (cellCoefAt rA rJ rC rD n 1) +
      (5 * biasedAbs cellOffset (cellCoefAt rA rJ rC rD n 3) +
        11 * biasedAbs cellOffset (cellCoefAt rA rJ rC rD n 4)) ≤ L := Nat.le_of_ble_eq_true s
  have e1 := cast_biasedAbs cellOffset (cellCoefAt rA rJ rC rD n 1)
  have e3 := cast_biasedAbs cellOffset (cellCoefAt rA rJ rC rD n 3)
  have e4 := cast_biasedAbs cellOffset (cellCoefAt rA rJ rC rD n 4)
  have hs' := (Nat.cast_le (α := ℤ)).mpr hs
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, e1, e3, e4] at hs'
  rw [← add_assoc] at hs'
  exact hs'

/-! ### The tests of a row -/

/-- The first angular node of the cell `n` in a mesh of `nθ` cells against `P`:
`⌊nθ n / P⌋`. -/
def firstNode (nθ P n : ℕ) : ℕ := nθ * n / P

/-- The last angular node of the cell `n`: `⌈nθ (n + 1) / P⌉`. -/
def lastNode (nθ P n : ℕ) : ℕ := (nθ * (n + 1) + (P - 1)) / P

/-- The coordinate `R` of a line with the stored number `ρ` in the row `j`:
`ρ + 2 · 2^p - j 2^p`. -/
def lineCoord (p j ρ : ℕ) : ℕ := ρ + 2 * 2 ^ p - j * 2 ^ p

/-- The coordinate `S` of the angular node `k` in the cell `n`: `P k + 2 nθ - nθ n`. -/
def nodeCoord (nθ P n k : ℕ) : ℕ := P * k + 2 * nθ - nθ * n

/-- **What a passing row gives.** The facts about the lines, and for every cell
`n₀ ≤ n < n₀ + cnt`: the bounds of the cell for the six entries, at most five angular nodes, and
on every line and at every angular node of the cell the coordinates in their ranges and the
form of the six values at the point. -/
structure InnerRowFacts (B : InnerBand) (P p j count : ℕ) (line hint : ℕ → ℕ)
    (n₀ cnt A J C D : ℕ) : Prop where
  /-- The first line lies at or below the row `j`, with `16` units to spare, or it is the line
  `0` of the row `0`. -/
  first : hint 0 + 16 ≤ j * 2 ^ p ∨ (j = 0 ∧ line 0 = 0 ∧ hint 0 = 0)
  /-- The last line lies at or above the row `j + 1`, with `16` units to spare. -/
  final : (j + 1) * 2 ^ p + 16 ≤ hint (count - 1)
  /-- The first line is at least the lower bound of the band. -/
  lower : B.firstLine ≤ line 0
  /-- The last line is at most the upper bound of the band. -/
  upper : line (count - 1) ≤ B.lastLine
  /-- The lines increase. -/
  mono : ∀ q < count - 1, line q < line (q + 1)
  /-- Two consecutive lines are at most `B.width` apart. -/
  gap : ∀ q < count - 1, hint (q + 1) - hint q + 32 ≤ B.width
  /-- The tests of the cells. -/
  cell : ∀ n, n₀ ≤ n → n < n₀ + cnt → ∀ e < 6, CellBounds (B.devBeta e) (B.devTheta e)
    (B.curvBeta e) (B.curvTheta e) B.slope (rowRead P A e) (rowRead P J e) (rowRead P C e)
    (rowRead P D e) n
  /-- The coordinate of a line lies in `[0, 5]`: the subtraction is not cut off, and
  `R ≤ 5 · 2^p`. -/
  coord : 0 < cnt → ∀ q < count, j * 2 ^ p ≤ hint q + 2 * 2 ^ p ∧
    lineCoord p j (hint q) ≤ 5 * 2 ^ p
  /-- The coordinate of an angular node of a cell lies in `[0, 5]`: the subtraction is not cut
  off, and `S ≤ 5 nθ`. -/
  node : 0 < count → ∀ n, n₀ ≤ n → n < n₀ + cnt → ∀ k, firstNode B.cells P n ≤ k →
    k ≤ lastNode B.cells P n →
      B.cells * n ≤ P * k + 2 * B.cells ∧ nodeCoord B.cells P n k ≤ 5 * B.cells
  /-- The test at every point of every cell. -/
  point : ∀ n, n₀ ≤ n → n < n₀ + cnt → ∀ q < count, ∀ k, firstNode B.cells P n ≤ k →
    k ≤ lastNode B.cells P n → ∀ w : Fin 3 → ℝ,
      -((8 * monomial (2 ^ p) B.cells (lineCoord p j (hint q)) (nodeCoord B.cells P n k) 0 *
          B.shift : ℕ) : ℝ) * ∑ i, w i ^ 2 ≤
        ∑ e : Fin 6, symmetricSixWeight w e *
          (((entryValue
              (cellCoefAt (rowRead P A e) (rowRead P J e) (rowRead P C e) (rowRead P D e) n)
              (monomial (2 ^ p) B.cells (lineCoord p j (hint q)) (nodeCoord B.cells P n k))
              (pointScale
                (monomial (2 ^ p) B.cells (lineCoord p j (hint q)) (nodeCoord B.cells P n k)))
              (slot 256 k (B.setup.value e (line q))) : ℕ) : ℝ) -
            (pointBias
              (monomial (2 ^ p) B.cells (lineCoord p j (hint q)) (nodeCoord B.cells P n k)) : ℝ))

/-- **A passing test on a line for a cell.** The coordinate of the line lies in `[0, 5]` (the
subtraction is not cut off, and `R ≤ 5 · 2^p`), and at every angular node `k` of the cell,
among the first five, the coordinate of the node lies in `[0, 5]` (`S ≤ 5 nθ`) and the test at
the point passes. -/
theorem lineTest_spec {B : InnerBand} {P p j : ℕ} {coef : ℕ → ℕ → ℕ} {n I ρ : ℕ}
    (h : lineTest B P p j coef n I ρ = true) :
    (j * 2 ^ p ≤ ρ + 2 * 2 ^ p ∧ lineCoord p j ρ ≤ 5 * 2 ^ p) ∧
      ∀ k, firstNode B.cells P n ≤ k → k ≤ lastNode B.cells P n →
        k ≤ firstNode B.cells P n + 4 →
          (B.cells * n ≤ P * k + 2 * B.cells ∧ nodeCoord B.cells P n k ≤ 5 * B.cells) ∧
            pointTest B.shift coef
              (monomial (2 ^ p) B.cells (lineCoord p j ρ) (nodeCoord B.cells P n k))
              (slot 256 k (B.setup.value 0 I)) (slot 256 k (B.setup.value 1 I))
              (slot 256 k (B.setup.value 2 I)) (slot 256 k (B.setup.value 3 I))
              (slot 256 k (B.setup.value 4 I)) (slot 256 k (B.setup.value 5 I)) = true := by
  unfold lineTest at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2⟩, fun k hk₀ hk₁ hk₄ ↦ ?_⟩
  have hd := natAll_spec h3 (j := k - firstNode B.cells P n) (by omega)
  have hk : Nat.add (Nat.div (Nat.mul B.cells n) P) (k - firstNode B.cells P n) = k := by
    change firstNode B.cells P n + (k - firstNode B.cells P n) = k
    omega
  rw [hk, Bool.or_eq_true] at hd
  rcases hd with hlt | hok
  · exact absurd (Nat.blt_eq.mp hlt) (not_lt.mpr hk₁)
  · simp only [Bool.and_eq_true] at hok
    obtain ⟨⟨g1, g2⟩, g3⟩ := hok
    simp only [chunkSlot_eq (by norm_num : 0 < 64)] at g3
    exact ⟨⟨Nat.le_of_ble_eq_true g1, Nat.le_of_ble_eq_true g2⟩, g3⟩

/-- **A passing row.** If `innerRow` passes, the facts of `InnerRowFacts` hold. -/
theorem innerRow_spec {B : InnerBand} {P p j count : ℕ} {line hint : ℕ → ℕ}
    {n₀ cnt A J C D : ℕ} (h : innerRow B P p j count line hint n₀ cnt A J C D = true) :
    InnerRowFacts B P p j count line hint n₀ cnt A J C D := by
  unfold innerRow at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h3'⟩, h4⟩, h5⟩ := h
  -- the tests of a cell of the range
  have hcell : ∀ n, n₀ ≤ n → n < n₀ + cnt →
      ((natAll 6 fun e ↦ cellEntryCheck (B.devBeta e) (B.devTheta e) (B.curvBeta e)
          (B.curvTheta e) B.slope (rowRead P A e) (rowRead P J e) (rowRead P C e)
          (rowRead P D e) n) = true ∧ lastNode B.cells P n ≤ firstNode B.cells P n + 4) ∧
        ∀ q < count, lineTest B P p j
          (fun e ↦ cellCoefAt (rowRead P A e) (rowRead P J e) (rowRead P C e) (rowRead P D e) n)
          n (line q) (hint q) = true := fun n hn₀ hn ↦ by
    have hi := natAll_spec h5 (j := n - n₀) (by omega)
    rw [natLet_eq, show Nat.add n₀ (n - n₀) = n by change n₀ + (n - n₀) = n; omega] at hi
    simp only [Bool.and_eq_true] at hi
    exact ⟨⟨hi.1.1, Nat.le_of_ble_eq_true hi.1.2⟩, fun q hq ↦ natAll_spec hi.2 hq⟩
  refine ⟨?_, Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h3, Nat.le_of_ble_eq_true h3',
    fun q hq ↦ Nat.blt_eq.mp (Bool.and_eq_true_iff.mp (natAll_spec h4 hq)).1,
    fun q hq ↦ Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp (natAll_spec h4 hq)).2,
    fun n hn₀ hn e he ↦ cellEntryCheck_spec (natAll_spec (hcell n hn₀ hn).1.1 he),
    fun hcnt q hq ↦ (lineTest_spec ((hcell n₀ le_rfl (by omega)).2 q hq)).1,
    fun hcount n hn₀ hn k hk₀ hk₁ ↦
      ((lineTest_spec ((hcell n hn₀ hn).2 0 hcount)).2 k hk₀ hk₁
        (hk₁.trans (hcell n hn₀ hn).1.2)).1,
    fun n hn₀ hn q hq k hk₀ hk₁ w ↦ ?_⟩
  · rw [Bool.or_eq_true] at h1
    rcases h1 with h1 | h1
    · exact Or.inl (Nat.le_of_ble_eq_true h1)
    · simp only [Bool.and_eq_true, Nat.beq_eq] at h1
      exact Or.inr ⟨h1.1.1, h1.1.2, h1.2⟩
  · exact pointTest_spec (v := fun e ↦ slot 256 k (B.setup.value e (line q)))
      ((lineTest_spec ((hcell n hn₀ hn).2 q hq)).2 k hk₀ hk₁
        (hk₁.trans (hcell n hn₀ hn).1.2)).2 w

end NavierStokes.Nonuniqueness.Exact.Compensation
