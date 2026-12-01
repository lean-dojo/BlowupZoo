/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FluidCompensationValues
public import NavierStokes.Nonuniqueness.Profile.GradientMomentBounds
import CAS.Numerics.TwoStageRows

/-!
# The symmetric gradient at the nodes

The angular rows of a node (`signedSlot_fluidNodeH`) are shifted to `2 ^ 48` times the angular
coefficients (`fluidNodeX`), converted with the rounded conversion tables to the angular modes
(`fluidNodeY`) and evaluated with the stored trigonometric rows (`fluidNodeG`). With the rounding
bounds of `abs_conversion_evaluation_sub_le` and the identities of the symmetric gradient with
replaced modes, slot `κ` of row `e` is within explicit bounds of `22 · 2 ^ 96` times entry `e` of
the symmetric gradient with replaced modes (`fluidNodeG_zero_approx` and its companions).
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset CompactifiedTrig
  Nonuniqueness

/-! ### Two conversion blocks -/

/-- The rounding bound of a conversion with two blocks of `n` coefficients. -/
theorem abs_conversion_evaluation_sub_le_two {n q : ℕ} (x₁ x₂ : Fin n → ℝ) (X₁ X₂ : Fin n → ℤ)
    (c₁ c₂ : Fin n → Fin q → ℝ) (C₁ C₂ : Fin n → Fin q → ℤ) (Y : Fin q → ℤ) (t : Fin q → ℝ)
    (hX₁ : ∀ l, |(X₁ l : ℝ) - 2 ^ 48 * x₁ l| ≤ 1) (hX₂ : ∀ l, |(X₂ l : ℝ) - 2 ^ 48 * x₂ l| ≤ 1)
    (hXb₁ : ∀ l, |(X₁ l : ℝ)| ≤ 2 ^ 61) (hXb₂ : ∀ l, |(X₂ l : ℝ)| ≤ 2 ^ 61)
    (hC₁ : ∀ l j, |(C₁ l j : ℝ) - 2 ^ 80 * c₁ l j| ≤ 1 / 2)
    (hC₂ : ∀ l j, |(C₂ l j : ℝ) - 2 ^ 80 * c₂ l j| ≤ 1 / 2)
    (hc₁ : ∀ l j, |c₁ l j| ≤ 2 ^ 10) (hc₂ : ∀ l j, |c₂ l j| ≤ 2 ^ 10)
    (hY : ∀ j, (Y j : ℝ) ≤ (∑ l, (X₁ l : ℝ) * C₁ l j + ∑ l, (X₂ l : ℝ) * C₂ l j) / 2 ^ 80 ∧
      (∑ l, (X₁ l : ℝ) * C₁ l j + ∑ l, (X₂ l : ℝ) * C₂ l j) / 2 ^ 80 < Y j + 1)
    (ht : ∀ j, |t j| ≤ 2) :
    |(∑ j, (Y j : ℝ) * (2 ^ 48 * t j)) / 2 ^ 96 -
        ∑ j, (∑ l, x₁ l * c₁ l j + ∑ l, x₂ l * c₂ l j) * t j| ≤
      (q : ℝ) * 2 * (1 / 2 ^ 48 + ((n + n : ℕ) : ℝ) *
        ((2 ^ 10 + 1) / 2 ^ 48 + (2 ^ 13 + 1) / 2 ^ 81)) := by
  have h := abs_conversion_evaluation_sub_le (n := n + n) (q := q) (Fin.append x₁ x₂)
    (Fin.append X₁ X₂) (fun l j ↦ Fin.append (c₁ · j) (c₂ · j) l)
    (fun l j ↦ Fin.append (C₁ · j) (C₂ · j) l) Y t
    (fun l ↦ Fin.addCases
      (fun i ↦ by simpa only [Fin.append_left] using hX₁ i)
      (fun i ↦ by simpa only [Fin.append_right] using hX₂ i) l)
    (fun l ↦ Fin.addCases
      (fun i ↦ by simpa only [Fin.append_left] using hXb₁ i)
      (fun i ↦ by simpa only [Fin.append_right] using hXb₂ i) l)
    (fun l j ↦ Fin.addCases
      (fun i ↦ by simpa only [Fin.append_left] using hC₁ i j)
      (fun i ↦ by simpa only [Fin.append_right] using hC₂ i j) l)
    (fun l j ↦ Fin.addCases
      (fun i ↦ by simpa only [Fin.append_left] using hc₁ i j)
      (fun i ↦ by simpa only [Fin.append_right] using hc₂ i j) l)
    (fun j ↦ by simpa only [Fin.sum_univ_add, Fin.append_left, Fin.append_right] using hY j) ht
  simpa only [Fin.sum_univ_add, Fin.append_left, Fin.append_right] using h

/-! ### The rows of the node program -/

/-- Conversion row 0 combines 150 shifted radial coefficients into 151 output slots,
using 160-bit slots and bias `2^93`. -/
theorem fluidYOf_zero (H₀ H₁ H₂ H₃ H₅ : ℕ) : fluidYOf H₀ H₁ H₂ H₃ H₅ 0 =
    packedRowCombination 160 151 150 (2 ^ 93) (fun l ↦ fluidShift 138 l H₀) fluidConvYRowAt := by
  rw [fluidYOf, show Nat.beq 0 0 = true from rfl, Bool.cond_true]

/-- Conversion row 1 joins two 150-mode blocks, using the radial-derivative and polar
conversion tables in its 151 output slots. -/
theorem fluidYOf_one (H₀ H₁ H₂ H₃ H₅ : ℕ) : fluidYOf H₀ H₁ H₂ H₃ H₅ 1 =
    packedRowCombination 160 151 300 (2 ^ 93)
      (fun l ↦ cond (Nat.blt l 150) (fluidShift 138 l H₁) (fluidShift 138 (Nat.sub l 150) H₂))
      (fun l ↦ cond (Nat.blt l 150) (fluidConvDYRowAt l) (fluidConvPolRowAt (Nat.sub l 150))) := by
  rw [fluidYOf, show Nat.beq 1 0 = false from rfl, Bool.cond_false,
    show Nat.beq 1 1 = true from rfl, Bool.cond_true]

/-- Conversion row 3 joins the polar-derivative and radial conversion blocks in
151 output slots, keeping their original order. -/
theorem fluidYOf_three (H₀ H₁ H₂ H₃ H₅ : ℕ) : fluidYOf H₀ H₁ H₂ H₃ H₅ 3 =
    packedRowCombination 160 151 300 (2 ^ 93)
      (fun l ↦ cond (Nat.blt l 150) (fluidShift 138 l H₃) (fluidShift 138 (Nat.sub l 150) H₁))
      (fun l ↦ cond (Nat.blt l 150) (fluidConvDPolRowAt l) (fluidConvYRowAt (Nat.sub l 150))) := by
  rw [fluidYOf, show Nat.beq 3 0 = false from rfl, Bool.cond_false,
    show Nat.beq 3 1 = false from rfl, Bool.cond_false,
    show Nat.beq 3 3 = true from rfl, Bool.cond_true]

/-- Conversion row 4 uses the swirl-derivative table and 150 input and output modes. -/
theorem fluidYOf_four (H₀ H₁ H₂ H₃ H₅ : ℕ) : fluidYOf H₀ H₁ H₂ H₃ H₅ 4 =
    packedRowCombination 160 150 150 (2 ^ 93) (fun l ↦ fluidShift 138 l H₅)
      fluidConvSwDRowAt := by
  rw [fluidYOf, show Nat.beq 4 0 = false from rfl, Bool.cond_false,
    show Nat.beq 4 1 = false from rfl, Bool.cond_false,
    show Nat.beq 4 3 = false from rfl, Bool.cond_false,
    show Nat.beq 4 4 = true from rfl, Bool.cond_true]

/-- Conversion row 5 joins the radial and cosine-weighted polar quotient conversion
blocks in 151 output slots. -/
theorem fluidYOf_five (H₀ H₁ H₂ H₃ H₅ : ℕ) : fluidYOf H₀ H₁ H₂ H₃ H₅ 5 =
    packedRowCombination 160 151 300 (2 ^ 93)
      (fun l ↦ cond (Nat.blt l 150) (fluidShift 138 l H₁) (fluidShift 138 (Nat.sub l 150) H₃))
      (fun l ↦ cond (Nat.blt l 150) (fluidConvYRowAt l)
        (fluidConvCPolSRowAt (Nat.sub l 150))) := by
  rw [fluidYOf, show Nat.beq 5 0 = false from rfl, Bool.cond_false,
    show Nat.beq 5 1 = false from rfl, Bool.cond_false,
    show Nat.beq 5 3 = false from rfl, Bool.cond_false,
    show Nat.beq 5 4 = false from rfl, Bool.cond_false]

/-- Rows `0`, `3` and `5` of the symmetric gradient evaluate the cosines of `2 j θ`. -/
theorem fluidGOf_cos (Y H₄ e : ℕ) (h1 : e ≠ 1) (h2 : e ≠ 2) (h4 : e ≠ 4) : fluidGOf Y H₄ e =
    packedRowCombination 128 2051 151 (2 ^ 79) (fun j ↦ fluidYShift j Y)
      (fun j ↦ fluidTrigCosRowAt (Nat.mul 2 j)) := by
  rw [fluidGOf, show Nat.beq e 2 = false from beq_false_of_ne h2, Bool.cond_false,
    show Nat.beq e 4 = false from beq_false_of_ne h4, Bool.cond_false,
    show Nat.beq e 1 = false from beq_false_of_ne h1, Bool.cond_false]

/-- Gradient row 1 evaluates the 151 even-frequency sine modes into 2051 angular nodes
using 128-bit slots. -/
theorem fluidGOf_one (Y H₄ : ℕ) : fluidGOf Y H₄ 1 =
    packedRowCombination 128 2051 151 (2 ^ 79) (fun j ↦ fluidYShift j Y)
      (fun j ↦ fluidTrigSinRowAt (Nat.mul 2 j)) := by
  rw [fluidGOf, show Nat.beq 1 2 = false from rfl, Bool.cond_false,
    show Nat.beq 1 4 = false from rfl, Bool.cond_false,
    show Nat.beq 1 1 = true from rfl, Bool.cond_true]

/-- Gradient row 2 evaluates 150 odd-frequency sine modes directly from the shifted
input row, with bias `2^92`. -/
theorem fluidGOf_two (Y H₄ : ℕ) : fluidGOf Y H₄ 2 =
    packedRowCombination 128 2051 150 (2 ^ 92) (fun l ↦ fluidShift 139 l H₄)
      (fun l ↦ fluidTrigSinRowAt (Nat.add (Nat.mul 2 l) 1)) := by
  rw [fluidGOf, show Nat.beq 2 2 = true from rfl, Bool.cond_true]

/-- Gradient row 4 evaluates the 150 odd-frequency cosine modes of its converted row. -/
theorem fluidGOf_four (Y H₄ : ℕ) : fluidGOf Y H₄ 4 =
    packedRowCombination 128 2051 150 (2 ^ 79) (fun k ↦ fluidYShift k Y)
      (fun k ↦ fluidTrigCosRowAt (Nat.add (Nat.mul 2 k) 1)) := by
  rw [fluidGOf, show Nat.beq 4 2 = false from rfl, Bool.cond_false,
    show Nat.beq 4 4 = true from rfl, Bool.cond_true]

/-! ### Scaled coefficients and the guard -/

/-- The angular coefficient `l` of row `h` of a node scaled to `2 ^ 48`. -/
def fluidNodeX (P N h l : ℕ) : ℤ := (fluidShift 138 l (fluidNodeH P N h) : ℤ) - 2 ^ 93

/-- Half the swirl coefficient `l` of a node scaled to `2 ^ 48`. -/
def fluidNodeXs (P N l : ℕ) : ℤ := (fluidShift 139 l (fluidNodeH P N 4) : ℤ) - 2 ^ 92

/-- The mode coefficient `j` of entry `e` of a node scaled to `2 ^ 48`. -/
def fluidNodeYv (P N e j : ℕ) : ℤ := (fluidYShift j (fluidNodeY P N e) : ℤ) - 2 ^ 79

/-- The Boolean proximity test implies an integer distance at most `2^g` from the bias. -/
theorem fluidWithin_spec {b g x : ℕ} (h : fluidWithin b g x = true) :
    |(x : ℤ) - b| ≤ 2 ^ g := by
  simp only [fluidWithin, Bool.and_eq_true, Nat.ble_eq, Nat.sub_eq, Nat.add_eq] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : (b : ℤ) ≤ x + 2 ^ g := by exact_mod_cast Nat.sub_le_iff_le_add.mp h1
  have h2' : (x : ℤ) ≤ ((b + 2 ^ g : ℕ) : ℤ) := by exact_mod_cast h2
  push_cast at h1' h2'
  rw [abs_le]
  constructor <;> linarith

/-- The node guard bounds input coefficients by `2^61` and converted coefficients
by `2^60`, with the separate half-scaled input row and the 150/151-mode output ranges. -/
theorem fluidNodeGuard_spec {P N : ℕ} (hg : fluidNodeGuard P N = true) :
    (∀ h, h < 6 → h ≠ 4 → ∀ l < 150, |fluidNodeX P N h l| ≤ 2 ^ 61) ∧
      (∀ l < 150, |fluidNodeXs P N l| ≤ 2 ^ 61) ∧
      (∀ e, e < 6 → e ≠ 2 → e ≠ 4 → ∀ j < 151, |fluidNodeYv P N e j| ≤ 2 ^ 60) ∧
      (∀ j < 150, |fluidNodeYv P N 4 j| ≤ 2 ^ 60) := by
  simp only [fluidNodeGuard, fluidGuardOf, Bool.and_eq_true] at hg
  obtain ⟨⟨hH, hY⟩, hY₄⟩ := hg
  refine ⟨fun h hh h4 l hl ↦ ?_, fun l hl ↦ ?_, fun e he e2 e4 j hj ↦ ?_, fun j hj ↦ ?_⟩
  · have := natAll_spec hH hl
    simp only [Bool.and_eq_true] at this
    obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, -⟩, h5⟩ := this
    unfold fluidNodeX
    have key : ∀ x : ℕ, fluidWithin (2 ^ 93) 61 x = true → |(x : ℤ) - 2 ^ 93| ≤ 2 ^ 61 :=
      fun x hx ↦ by simpa using fluidWithin_spec hx
    interval_cases h
    · exact key _ h0
    · exact key _ h1
    · exact key _ h2
    · exact key _ h3
    · exact absurd rfl h4
    · exact key _ h5
  · have := natAll_spec hH hl
    simp only [Bool.and_eq_true] at this
    unfold fluidNodeXs
    simpa using fluidWithin_spec this.1.2
  · have := natAll_spec hY hj
    simp only [Bool.and_eq_true] at this
    obtain ⟨⟨⟨h0, h1⟩, h3⟩, h5⟩ := this
    unfold fluidNodeYv
    have key : ∀ x : ℕ, fluidWithin (2 ^ 79) 60 x = true → |(x : ℤ) - 2 ^ 79| ≤ 2 ^ 60 :=
      fun x hx ↦ by simpa using fluidWithin_spec hx
    interval_cases e
    · exact key _ h0
    · exact key _ h1
    · exact absurd rfl e2
    · exact key _ h3
    · exact absurd rfl e4
    · exact key _ h5
  · have := natAll_spec hY₄ hj
    unfold fluidNodeYv
    simpa using fluidWithin_spec this

/-! ### Packed sums of the conversion and the evaluation -/

/-- A conversion combination of `n ≤ 300` coefficients within `2 ^ 61` of the bias `2 ^ 93` and
rows of `151` slots of at most `2 ^ 89` has the exact sums as slots. -/
theorem cast_signedSlot_conversion {q n : ℕ} (hn : n ≤ 300) {s rows : ℕ → ℕ}
    (hrows : ∀ l < n, rows l < 2 ^ (160 * q)) (hs : ∀ l < n, |(s l : ℤ) - 2 ^ 93| ≤ 2 ^ 61)
    (hr : ∀ l < n, ∀ j < q, (signedSlot 160 j (rows l)).natAbs ≤ 2 ^ 89) {j : ℕ} (hj : j < q) :
    (signedSlot 160 j (packedRowCombination 160 q n (2 ^ 93) s rows) : ℝ) =
      ∑ l : Fin n, (((s l : ℤ) - 2 ^ 93 : ℤ) : ℝ) * (signedSlot 160 j (rows l) : ℝ) := by
  have hw : 2 * n * 2 ^ 61 * 2 ^ 89 < 2 ^ 160 := by
    calc 2 * n * 2 ^ 61 * 2 ^ 89 ≤ 2 * 300 * 2 ^ 61 * 2 ^ 89 := by gcongr
      _ < 2 ^ 160 := by norm_num
  have hs' : ∀ l < n, ((s l : ℤ) - ((2 ^ 93 : ℕ) : ℤ)).natAbs ≤ 2 ^ 61 := by
    intro l hl
    rw [← Int.ofNat_le, Int.natCast_natAbs]
    push_cast
    exact hs l hl
  rw [signedSlot_firstStage hrows hs' hr hw hj, Int.cast_sum,
    ← Fin.sum_univ_eq_sum_range]
  push_cast
  rfl

/-- An evaluation combination of `q ≤ 151` coefficients within `2 ^ 60` of the bias `b` and rows
of `2051` slots of at most `2 ^ 50` has the exact sums as slots. -/
theorem cast_signedSlot_evaluation {q b κ : ℕ} (_hq : q ≤ 151) {s rows : ℕ → ℕ}
    (hrows : ∀ j < q, rows j < 2 ^ (128 * 2051)) (hs : ∀ j < q, |(s j : ℤ) - b| ≤ 2 ^ 61)
    (hr : ∀ j < q, ∀ k < 2051, (signedSlot 128 k (rows j)).natAbs ≤ 2 ^ 50) (hκ : κ < 2051) :
    (signedSlot 128 κ (packedRowCombination 128 2051 q b s rows) : ℝ) =
      ∑ j : Fin q, (((s j : ℤ) - b : ℤ) : ℝ) * (signedSlot 128 κ (rows j) : ℝ) := by
  have hw : 2 * q * 2 ^ 61 * 2 ^ 50 < 2 ^ 128 := by
    calc 2 * q * 2 ^ 61 * 2 ^ 50 ≤ 2 * 151 * 2 ^ 61 * 2 ^ 50 := by gcongr
      _ < 2 ^ 128 := by norm_num
  have hs' : ∀ j < q, ((s j : ℤ) - (b : ℤ)).natAbs ≤ 2 ^ 61 := by
    intro j hj
    rw [← Int.ofNat_le, Int.natCast_natAbs]
    push_cast
    exact hs j hj
  rw [signedSlot_firstStage hrows hs' hr hw hκ, Int.cast_sum,
    ← Fin.sum_univ_eq_sum_range]
  push_cast
  rfl

/-- A conversion combination of two blocks of `150` coefficients, selected by `l < 150`. -/
theorem cast_signedSlot_conversion_cond {q : ℕ} {s₁ s₂ r₁ r₂ : ℕ → ℕ}
    (hrows₁ : ∀ l < 150, r₁ l < 2 ^ (160 * q)) (hrows₂ : ∀ l < 150, r₂ l < 2 ^ (160 * q))
    (hs₁ : ∀ l < 150, |(s₁ l : ℤ) - 2 ^ 93| ≤ 2 ^ 61)
    (hs₂ : ∀ l < 150, |(s₂ l : ℤ) - 2 ^ 93| ≤ 2 ^ 61)
    (hr₁ : ∀ l < 150, ∀ j < q, (signedSlot 160 j (r₁ l)).natAbs ≤ 2 ^ 89)
    (hr₂ : ∀ l < 150, ∀ j < q, (signedSlot 160 j (r₂ l)).natAbs ≤ 2 ^ 89) {j : ℕ} (hj : j < q) :
    (signedSlot 160 j (packedRowCombination 160 q 300 (2 ^ 93)
        (fun l ↦ cond (Nat.blt l 150) (s₁ l) (s₂ (Nat.sub l 150)))
        (fun l ↦ cond (Nat.blt l 150) (r₁ l) (r₂ (Nat.sub l 150)))) : ℝ) =
      ∑ l : Fin 150, (((s₁ l : ℤ) - 2 ^ 93 : ℤ) : ℝ) * (signedSlot 160 j (r₁ l) : ℝ) +
        ∑ l : Fin 150, (((s₂ l : ℤ) - 2 ^ 93 : ℤ) : ℝ) * (signedSlot 160 j (r₂ l) : ℝ) := by
  have hlo : ∀ l < 150, Nat.blt l 150 = true := fun l hl ↦ Nat.blt_eq.mpr hl
  have hhi : ∀ l, 150 ≤ l → Nat.blt l 150 = false := fun l hl ↦
    Bool.eq_false_iff.mpr fun h ↦ by rw [Nat.blt_eq] at h; omega
  have hsub : ∀ l, Nat.sub (150 + l) 150 = l := fun l ↦ by rw [Nat.sub_eq]; omega
  have hw : 2 * 300 * 2 ^ 61 * 2 ^ 89 < 2 ^ 160 := by norm_num
  rw [signedSlot_firstStage (ρ := 2 ^ 61) (d := 2 ^ 89) (fun l hl ↦ ?_)
    (fun l hl ↦ ?_) (fun l hl k hk ↦ ?_) hw hj]
  · have e := Finset.sum_range_add (fun l ↦ ((cond (Nat.blt l 150) (s₁ l) (s₂ (Nat.sub l 150)) :
      ℕ) - ((2 ^ 93 : ℕ) : ℤ)) * signedSlot 160 j (cond (Nat.blt l 150) (r₁ l)
        (r₂ (Nat.sub l 150)))) 150 150
    rw [show 150 + 150 = 300 from rfl] at e
    rw [e, Int.cast_add, Int.cast_sum, Int.cast_sum, ← Fin.sum_univ_eq_sum_range,
      ← Fin.sum_univ_eq_sum_range (fun l ↦ ((((cond (Nat.blt (150 + l) 150) (s₁ (150 + l))
        (s₂ (Nat.sub (150 + l) 150)) : ℕ) - ((2 ^ 93 : ℕ) : ℤ)) * signedSlot 160 j
          (cond (Nat.blt (150 + l) 150) (r₁ (150 + l)) (r₂ (Nat.sub (150 + l) 150))) : ℤ) : ℝ))]
    congr 1
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hlo l l.isLt, Bool.cond_true, Bool.cond_true]
      push_cast
      rfl
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hhi _ (by omega), Bool.cond_false, Bool.cond_false, hsub]
      push_cast
      rfl
  · by_cases h : l < 150
    · rw [hlo l h, Bool.cond_true]; exact hrows₁ l h
    · rw [hhi l (by omega), Bool.cond_false]; exact hrows₂ _ (by rw [Nat.sub_eq]; omega)
  · rw [← Int.ofNat_le, Int.natCast_natAbs]
    push_cast
    by_cases h : l < 150
    · rw [hlo l h, Bool.cond_true]; exact hs₁ l h
    · rw [hhi l (by omega), Bool.cond_false]; exact hs₂ _ (by rw [Nat.sub_eq]; omega)
  · by_cases h : l < 150
    · rw [hlo l h, Bool.cond_true]; exact hr₁ l h k hk
    · rw [hhi l (by omega), Bool.cond_false]; exact hr₂ _ (by rw [Nat.sub_eq]; omega) k hk

/-! ### The stored rows by table -/

/-- Conversion selector 0 uses the radial angular-conversion row. -/
theorem fluidConvRowAt_zero (l : ℕ) : fluidConvRowAt 0 l = fluidConvYRowAt l := by
  rw [fluidConvRowAt, show Nat.beq 0 0 = true from rfl, Bool.cond_true]

/-- Conversion selector 1 uses the differentiated radial angular-conversion row. -/
theorem fluidConvRowAt_one (l : ℕ) : fluidConvRowAt 1 l = fluidConvDYRowAt l := by
  rw [fluidConvRowAt, show Nat.beq 1 0 = false from rfl, Bool.cond_false,
    show Nat.beq 1 1 = true from rfl, Bool.cond_true]

/-- Conversion selector 2 uses the polar angular-conversion row. -/
theorem fluidConvRowAt_two (l : ℕ) : fluidConvRowAt 2 l = fluidConvPolRowAt l := by
  rw [fluidConvRowAt, show Nat.beq 2 0 = false from rfl, Bool.cond_false,
    show Nat.beq 2 1 = false from rfl, Bool.cond_false,
    show Nat.beq 2 2 = true from rfl, Bool.cond_true]

/-- Conversion selector 3 uses the differentiated polar angular-conversion row. -/
theorem fluidConvRowAt_three (l : ℕ) : fluidConvRowAt 3 l = fluidConvDPolRowAt l := by
  rw [fluidConvRowAt, show Nat.beq 3 0 = false from rfl, Bool.cond_false,
    show Nat.beq 3 1 = false from rfl, Bool.cond_false,
    show Nat.beq 3 2 = false from rfl, Bool.cond_false,
    show Nat.beq 3 3 = true from rfl, Bool.cond_true]

/-- Conversion selector 4 uses the cosine-weighted polar quotient row. -/
theorem fluidConvRowAt_four (l : ℕ) : fluidConvRowAt 4 l = fluidConvCPolSRowAt l := by
  rw [fluidConvRowAt, show Nat.beq 4 0 = false from rfl, Bool.cond_false,
    show Nat.beq 4 1 = false from rfl, Bool.cond_false,
    show Nat.beq 4 2 = false from rfl, Bool.cond_false,
    show Nat.beq 4 3 = false from rfl, Bool.cond_false,
    show Nat.beq 4 4 = true from rfl, Bool.cond_true]

/-- Conversion selector 5 uses the differentiated swirl angular-conversion row. -/
theorem fluidConvRowAt_five (l : ℕ) : fluidConvRowAt 5 l = fluidConvSwDRowAt l := by
  rw [fluidConvRowAt, show Nat.beq 5 0 = false from rfl, Bool.cond_false,
    show Nat.beq 5 1 = false from rfl, Bool.cond_false,
    show Nat.beq 5 2 = false from rfl, Bool.cond_false,
    show Nat.beq 5 3 = false from rfl, Bool.cond_false,
    show Nat.beq 5 4 = false from rfl, Bool.cond_false]

/-! ### The angular modes -/

/-- The decoded cosine row, cast to the reals, is `2 ^ 48` times the replaced angular
mode at its node. -/
theorem cast_signedSlot_fluidTrigCosRowAt
    (hrows : ∀ k < 303, fluidTrigRowsCheck k = true) {k κ : ℕ} (hk : k < 303) (hκ : κ < 2051) :
    (signedSlot 128 κ (fluidTrigCosRowAt k) : ℝ) =
      2 ^ 48 * fluidThetaModes κ (fluidAngularNode κ) 0 k := by
  rw [(signedSlot_fluidTrigCosRowAt hrows hk hκ).1]
  simp only [fluidThetaModes, show k ≤ 304 by omega, ↓reduceIte, Int.cast_sub, Int.cast_natCast,
    Int.cast_pow, Int.cast_ofNat]
  field_simp

/-- The decoded sine row, cast to the reals, is `2 ^ 48` times the replaced angular
mode at its node. -/
theorem cast_signedSlot_fluidTrigSinRowAt
    (hrows : ∀ k < 303, fluidTrigRowsCheck k = true) {k κ : ℕ} (hk : k < 302) (hκ : κ < 2051) :
    (signedSlot 128 κ (fluidTrigSinRowAt k) : ℝ) =
      2 ^ 48 * fluidThetaModes κ (fluidAngularNode κ) 1 k := by
  rw [(signedSlot_fluidTrigSinRowAt hrows hk hκ).1]
  simp only [fluidThetaModes, show k ≤ 304 by omega, show ¬ ((1 : Fin 2) = 0) by decide,
    ↓reduceIte, Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
  field_simp

/-- A decoded checked cosine row has absolute integer value at most `2 ^ 50`. -/
theorem natAbs_signedSlot_fluidTrigCosRowAt_le (hθ : fluidThetaCheck = true)
    (hrows : ∀ k < 303, fluidTrigRowsCheck k = true) {k κ : ℕ} (hk : k < 303) (hκ : κ < 2051) :
    (signedSlot 128 κ (fluidTrigCosRowAt k)).natAbs ≤ 2 ^ 50 := by
  rw [(signedSlot_fluidTrigCosRowAt hrows hk hκ).1]
  have h := (fluidThetaCos_approx hθ (k := (k * (κ + 8191)) % 8192) (Nat.mod_lt _ (by norm_num))).2
  omega

/-- A decoded checked sine row has absolute integer value at most `2 ^ 50`. -/
theorem natAbs_signedSlot_fluidTrigSinRowAt_le (hθ : fluidThetaCheck = true)
    (hrows : ∀ k < 303, fluidTrigRowsCheck k = true) {k κ : ℕ} (hk : k < 302) (hκ : κ < 2051) :
    (signedSlot 128 κ (fluidTrigSinRowAt k)).natAbs ≤ 2 ^ 50 := by
  rw [(signedSlot_fluidTrigSinRowAt hrows hk hκ).1]
  have h := (fluidThetaSin_approx hθ (k := (k * (κ + 8191)) % 8192) (Nat.mod_lt _ (by norm_num))).2
  omega

/-- Replaced angular modes of frequency at most `304` have absolute value at most `2`. -/
theorem abs_fluidThetaModes_le (hθ : fluidThetaCheck = true) {κ : ℕ} (j : Fin 2)
    {k : ℕ} (hk : k ≤ 304) : |fluidThetaModes κ (fluidAngularNode κ) j k| ≤ 2 := by
  have h := fluidThetaModes_approx (κ := κ) hθ j ⟨k, by omega⟩
  have h1 := abs_trigMode_le_one j ((k : ℕ) * fluidAngularNode κ)
  have h2 := abs_sub_abs_le_abs_sub (fluidThetaModes κ (fluidAngularNode κ) j k)
    (trigMode j ((k : ℕ) * fluidAngularNode κ))
  have h3 : (1 : ℝ) / 2 ^ 33 ≤ 1 := by norm_num
  linarith

/-! ### Coefficient norms -/

/-- Every stored zeroth-order gradient coefficient-moment bound is at most 24. -/
theorem gradientMomentBound_zero_zero_le (i j : Fin 3) :
    (gradientMomentBound i j 0 0 : ℝ) ≤ 24 := by
  have h : gradientMomentBound i j 0 0 ≤ 24 := by
    fin_cases i <;> fin_cases j <;> norm_num [gradientMomentBound]
  exact_mod_cast h

/-- Each exact fluid gradient table has coefficient ℓ¹ norm at most 24. -/
theorem l1Norm_fluidGradientTable_le (i j : Fin 3) :
    (fluidGradientTable fluidRadialArray fluidSwirlArray i j).l1Norm ≤ 24 := by
  rw [← frozenCandidate_gradientTrig_l1Norm]
  have h := gradientMoment_le i j (a := 0) (b := 0) (by norm_num)
  have e : (frozenCandidate.gradientTrig i j).l1Norm = gradientMoment i j 0 0 := by
    change _ = (frozenCandidate.gradientTrig i j).moment 0 0
    simpa using l1Norm_iterate_dβ_dθ (frozenCandidate.gradientTrig i j) 0 0
  rw [e]
  exact h.trans (gradientMomentBound_zero_zero_le i j)

/-! ### The values of a node -/

section Node

variable (F : FluidTableFacts) {P N : ℕ} {β : ℝ} (hD : 0 < P ^ 2 + N ^ 2)
  (hc : Real.cos (2 * β) = ((P : ℝ) ^ 2 - (N : ℝ) ^ 2) / ((P : ℝ) ^ 2 + (N : ℝ) ^ 2))
  (hs : Real.sin (2 * β) = 2 * (P : ℝ) * N / ((P : ℝ) ^ 2 + (N : ℝ) ^ 2))
  (hg : fluidNodeGuard P N = true)

include F hD hc hs in
/-- Each shifted input coefficient differs from its mode-replaced real value at
scale `2^48` by at most one. -/
theorem fluidNodeX_approx {h l : ℕ} (hh : h < 6) (hl : l < 150) :
    |(fluidNodeX P N h l : ℝ) - 2 ^ 48 * fluidStageValue fluidRadialArray fluidSwirlArray
      (fluidBetaModes P N β) h ⟨l, hl⟩| ≤ 1 := by
  have h1 := signedSlot_fluidNodeH F hD hc hs hh hl
  obtain ⟨f1, f2⟩ := slotShift_floor (w := 232) (e := 138) (by norm_num) l (fluidNodeH P N h)
  rw [h1, show 232 - 1 - 138 = 93 from rfl] at f1 f2
  unfold fluidNodeX fluidShift
  push_cast at f1 f2 ⊢
  rw [abs_le]
  constructor <;> linarith

include F hD hc hs in
/-- The separately shifted swirl input approximates half of stage row 4 at scale
`2^48`, with error at most one. -/
theorem fluidNodeXs_approx {l : ℕ} (hl : l < 150) :
    |(fluidNodeXs P N l : ℝ) - 2 ^ 48 * (fluidStageValue fluidRadialArray fluidSwirlArray
      (fluidBetaModes P N β) 4 ⟨l, hl⟩ / 2)| ≤ 1 := by
  have h1 := signedSlot_fluidNodeH F hD hc hs (h := 4) (by norm_num) hl
  obtain ⟨f1, f2⟩ := slotShift_floor (w := 232) (e := 139) (by norm_num) l (fluidNodeH P N 4)
  rw [h1, show 232 - 1 - 139 = 92 from rfl] at f1 f2
  unfold fluidNodeXs fluidShift
  push_cast at f1 f2 ⊢
  rw [abs_le]
  constructor <;> linarith

/-- A decoded converted coefficient is the floor of its signed 160-bit slot divided
by `2^80`; this is the exact rounding interval used in the conversion estimate. -/
theorem fluidNodeYv_floor (e j : ℕ) :
    (fluidNodeYv P N e j : ℝ) ≤ (signedSlot 160 j (fluidNodeY P N e) : ℝ) / 2 ^ 80 ∧
      (signedSlot 160 j (fluidNodeY P N e) : ℝ) / 2 ^ 80 < fluidNodeYv P N e j + 1 := by
  obtain ⟨f1, f2⟩ := slotShift_floor (w := 160) (e := 80) (by norm_num) j (fluidNodeY P N e)
  rw [show 160 - 1 - 80 = 79 from rfl] at f1 f2
  unfold fluidNodeYv fluidYShift
  push_cast at f1 f2
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
  exact ⟨f1, f2⟩

include F hg in
/-- The signed slot of conversion row 0 is exactly the 150-term integer
radial-conversion sum, viewed in the reals. -/
theorem cast_signedSlot_fluidNodeY_zero {j : ℕ} (hj : j < 151) :
    (signedSlot 160 j (fluidNodeY P N 0) : ℝ) =
      ∑ l : Fin 150, (fluidNodeX P N 0 l : ℝ) * (signedSlot 160 j (fluidConvYRowAt l) : ℝ) := by
  obtain ⟨hX, -, -, -⟩ := fluidNodeGuard_spec hg
  have hT := fun l (hl : l < 150) (k : ℕ) (hk : k < 151) ↦
    signedSlot_fluidConvRowAt F.conv F.binom (t := 0) (by norm_num) hl (j := k) (by simpa using hk)
  simp only [fluidConvRowAt_zero, show ¬ (0 : ℕ) = 5 by norm_num, ↓reduceIte] at hT
  rw [fluidNodeY, fluidYOf_zero, cast_signedSlot_conversion (q := 151) (n := 150)
    (by norm_num) (fun l hl ↦ (hT l hl 0 (by norm_num)).2.2.1)
    (fun l hl ↦ hX 0 (by norm_num) (by norm_num) l hl) (fun l hl k hk ↦ (hT l hl k hk).2.2.2) hj]
  rfl

include F hg in
/-- Cosine gradient rows decode exactly as 151 converted coefficients times the
stored even-frequency cosine modes at scale `2^48`. -/
theorem cast_signedSlot_fluidNodeG_cos {e κ : ℕ} (h1 : e ≠ 1) (h2 : e ≠ 2) (h4 : e ≠ 4)
    (he : e < 6) (hκ : κ < 2051) :
    (signedSlot 128 κ (fluidNodeG P N e) : ℝ) = ∑ j : Fin 151, (fluidNodeYv P N e j : ℝ) *
      (2 ^ 48 * fluidThetaModes κ (fluidAngularNode κ) 0 (2 * j)) := by
  obtain ⟨-, -, hY, -⟩ := fluidNodeGuard_spec hg
  rw [fluidNodeG, ite_eq_right h2, fluidGOf_cos _ _ _ h1 h2 h4,
    cast_signedSlot_evaluation (q := 151)
    le_rfl (fun j hj ↦ (signedSlot_fluidTrigCosRowAt F.trig
      (k := Nat.mul 2 j) (by rw [Nat.mul_eq]; omega) (κ := 0) (by norm_num)).2)
    (fun j hj ↦ ?_) (fun j hj k hk ↦ natAbs_signedSlot_fluidTrigCosRowAt_le F.theta F.trig
      (by rw [Nat.mul_eq]; omega) hk) hκ]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cast_signedSlot_fluidTrigCosRowAt F.trig (by rw [Nat.mul_eq]; omega) hκ,
      Nat.mul_eq]
    rfl
  · have := hY e he h2 h4 j hj
    unfold fluidNodeYv at this
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact this.trans (by norm_num)

include F hg in
/-- The signed slot of conversion row 4 is exactly the 150-term swirl-derivative
conversion sum, viewed in the reals. -/
theorem cast_signedSlot_fluidNodeY_four {j : ℕ} (hj : j < 150) :
    (signedSlot 160 j (fluidNodeY P N 4) : ℝ) =
      ∑ l : Fin 150, (fluidNodeX P N 5 l : ℝ) * (signedSlot 160 j (fluidConvSwDRowAt l) : ℝ) := by
  obtain ⟨hX, -, -, -⟩ := fluidNodeGuard_spec hg
  have hT := fun l (hl : l < 150) (k : ℕ) (hk : k < 150) ↦
    signedSlot_fluidConvRowAt F.conv F.binom (t := 5) (by norm_num) hl (j := k) (by simpa using hk)
  simp only [fluidConvRowAt_five, ↓reduceIte] at hT
  rw [fluidNodeY, fluidYOf_four, cast_signedSlot_conversion (q := 150) (n := 150)
    (by norm_num) (fun l hl ↦ (hT l hl 0 (by norm_num)).2.2.1)
    (fun l hl ↦ hX 5 (by norm_num) (by norm_num) l hl) (fun l hl k hk ↦ (hT l hl k hk).2.2.2) hj]
  rfl

/-- The conversion row facts of table `t ≠ 5`. -/
private theorem conv_facts (F : FluidTableFacts) {t : ℕ} (ht : t < 5) {l : ℕ} (hl : l < 150)
    {k : ℕ} (hk : k < 151) :
    |(signedSlot 160 k (fluidConvRowAt t l) : ℝ) - 2 ^ 80 * fluidConvValue t l k| ≤ 1 / 2 ∧
      |fluidConvValue t l k| ≤ 2 ^ 10 ∧ fluidConvRowAt t l < 2 ^ (160 * 151) ∧
      (signedSlot 160 k (fluidConvRowAt t l)).natAbs ≤ 2 ^ 89 := by
  have h := signedSlot_fluidConvRowAt F.conv F.binom (t := t) (by omega) hl (j := k)
    (by rw [ite_eq_right (by omega)]; exact hk)
  rwa [ite_eq_right (by omega)] at h

include F hg in
/-- Conversion row 1 decodes as the sum of its radial-derivative and polar blocks,
each containing 150 input coefficients. -/
theorem cast_signedSlot_fluidNodeY_one {j : ℕ} (hj : j < 151) :
    (signedSlot 160 j (fluidNodeY P N 1) : ℝ) =
      ∑ l : Fin 150, (fluidNodeX P N 1 l : ℝ) * (signedSlot 160 j (fluidConvRowAt 1 l) : ℝ) +
        ∑ l : Fin 150, (fluidNodeX P N 2 l : ℝ) * (signedSlot 160 j (fluidConvRowAt 2 l) : ℝ) := by
  obtain ⟨hX, -, -, -⟩ := fluidNodeGuard_spec hg
  rw [fluidNodeY, fluidYOf_one, cast_signedSlot_conversion_cond (s₁ := fun l ↦ fluidShift 138 l
    (fluidNodeH P N 1)) (s₂ := fun l ↦ fluidShift 138 l (fluidNodeH P N 2))
    (r₁ := fluidConvDYRowAt) (r₂ := fluidConvPolRowAt)
    (fun l hl ↦ by simpa only [fluidConvRowAt_one] using (conv_facts F (t := 1) (by norm_num) hl
      (k := 0) (by norm_num)).2.2.1)
    (fun l hl ↦ by simpa only [fluidConvRowAt_two] using (conv_facts F (t := 2) (by norm_num) hl
      (k := 0) (by norm_num)).2.2.1)
    (fun l hl ↦ hX 1 (by norm_num) (by norm_num) l hl)
    (fun l hl ↦ hX 2 (by norm_num) (by norm_num) l hl)
    (fun l hl k hk ↦ by simpa only [fluidConvRowAt_one] using
          (conv_facts F (t := 1) (by norm_num) hl hk).2.2.2)
    (fun l hl k hk ↦ by simpa only [fluidConvRowAt_two] using
          (conv_facts F (t := 2) (by norm_num) hl hk).2.2.2) hj]
  simp only [fluidConvRowAt_one, fluidConvRowAt_two]
  rfl

include F hg in
/-- Conversion row 3 decodes as the polar-derivative block plus the radial block,
each containing 150 input coefficients. -/
theorem cast_signedSlot_fluidNodeY_three {j : ℕ} (hj : j < 151) :
    (signedSlot 160 j (fluidNodeY P N 3) : ℝ) =
      ∑ l : Fin 150, (fluidNodeX P N 3 l : ℝ) * (signedSlot 160 j (fluidConvRowAt 3 l) : ℝ) +
        ∑ l : Fin 150, (fluidNodeX P N 1 l : ℝ) * (signedSlot 160 j (fluidConvRowAt 0 l) : ℝ) := by
  obtain ⟨hX, -, -, -⟩ := fluidNodeGuard_spec hg
  rw [fluidNodeY, fluidYOf_three, cast_signedSlot_conversion_cond (s₁ := fun l ↦ fluidShift 138 l
    (fluidNodeH P N 3)) (s₂ := fun l ↦ fluidShift 138 l (fluidNodeH P N 1))
    (r₁ := fluidConvDPolRowAt) (r₂ := fluidConvYRowAt)
    (fun l hl ↦ by simpa only [fluidConvRowAt_three] using (conv_facts F (t := 3) (by norm_num) hl
      (k := 0) (by norm_num)).2.2.1)
    (fun l hl ↦ by simpa only [fluidConvRowAt_zero] using (conv_facts F (t := 0) (by norm_num) hl
      (k := 0) (by norm_num)).2.2.1)
    (fun l hl ↦ hX 3 (by norm_num) (by norm_num) l hl)
    (fun l hl ↦ hX 1 (by norm_num) (by norm_num) l hl)
    (fun l hl k hk ↦ by simpa only [fluidConvRowAt_three] using (conv_facts F (t := 3) (by norm_num)
      hl hk).2.2.2)
    (fun l hl k hk ↦ by simpa only [fluidConvRowAt_zero] using
          (conv_facts F (t := 0) (by norm_num) hl hk).2.2.2) hj]
  simp only [fluidConvRowAt_three, fluidConvRowAt_zero]
  rfl

include F hg in
/-- Conversion row 5 decodes as the radial block plus the cosine-weighted polar
quotient block, each containing 150 input coefficients. -/
theorem cast_signedSlot_fluidNodeY_five {j : ℕ} (hj : j < 151) :
    (signedSlot 160 j (fluidNodeY P N 5) : ℝ) =
      ∑ l : Fin 150, (fluidNodeX P N 1 l : ℝ) * (signedSlot 160 j (fluidConvRowAt 0 l) : ℝ) +
        ∑ l : Fin 150, (fluidNodeX P N 3 l : ℝ) * (signedSlot 160 j (fluidConvRowAt 4 l) : ℝ) := by
  obtain ⟨hX, -, -, -⟩ := fluidNodeGuard_spec hg
  rw [fluidNodeY, fluidYOf_five, cast_signedSlot_conversion_cond (s₁ := fun l ↦ fluidShift 138 l
    (fluidNodeH P N 1)) (s₂ := fun l ↦ fluidShift 138 l (fluidNodeH P N 3))
    (r₁ := fluidConvYRowAt) (r₂ := fluidConvCPolSRowAt)
    (fun l hl ↦ by simpa only [fluidConvRowAt_zero] using (conv_facts F (t := 0) (by norm_num) hl
      (k := 0) (by norm_num)).2.2.1)
    (fun l hl ↦ by simpa only [fluidConvRowAt_four] using (conv_facts F (t := 4) (by norm_num) hl
      (k := 0) (by norm_num)).2.2.1)
    (fun l hl ↦ hX 1 (by norm_num) (by norm_num) l hl)
    (fun l hl ↦ hX 3 (by norm_num) (by norm_num) l hl)
    (fun l hl k hk ↦ by simpa only [fluidConvRowAt_zero] using
          (conv_facts F (t := 0) (by norm_num) hl hk).2.2.2)
    (fun l hl k hk ↦ by simpa only [fluidConvRowAt_four] using
          (conv_facts F (t := 4) (by norm_num) hl hk).2.2.2) hj]
  simp only [fluidConvRowAt_zero, fluidConvRowAt_four]
  rfl

include F hg in
/-- Gradient row 1 decodes as 151 converted coefficients times the stored
even-frequency sine modes at scale `2^48`. -/
theorem cast_signedSlot_fluidNodeG_one {κ : ℕ} (hκ : κ < 2051) :
    (signedSlot 128 κ (fluidNodeG P N 1) : ℝ) = ∑ j : Fin 151, (fluidNodeYv P N 1 j : ℝ) *
      (2 ^ 48 * fluidThetaModes κ (fluidAngularNode κ) 1 (2 * j)) := by
  obtain ⟨-, -, hY, -⟩ := fluidNodeGuard_spec hg
  rw [fluidNodeG, ite_eq_right (by norm_num), fluidGOf_one, cast_signedSlot_evaluation (q := 151)
    le_rfl (fun j hj ↦ (signedSlot_fluidTrigSinRowAt F.trig
      (k := Nat.mul 2 j) (by rw [Nat.mul_eq]; omega) (κ := 0) (by norm_num)).2)
    (fun j hj ↦ ?_) (fun j hj k hk ↦ natAbs_signedSlot_fluidTrigSinRowAt_le F.theta F.trig
      (by rw [Nat.mul_eq]; omega) hk) hκ]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cast_signedSlot_fluidTrigSinRowAt F.trig (by rw [Nat.mul_eq]; omega) hκ,
      Nat.mul_eq]
    rfl
  · have := hY 1 (by norm_num) (by norm_num) (by norm_num) j hj
    unfold fluidNodeYv at this
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact this.trans (by norm_num)

include F hg in
/-- Gradient row 2 decodes as 150 half-scaled swirl input coefficients times
the stored odd-frequency sine modes at scale `2^48`. -/
theorem cast_signedSlot_fluidNodeG_two {κ : ℕ} (hκ : κ < 2051) :
    (signedSlot 128 κ (fluidNodeG P N 2) : ℝ) = ∑ l : Fin 150, (fluidNodeXs P N l : ℝ) *
      (2 ^ 48 * fluidThetaModes κ (fluidAngularNode κ) 1 (2 * l + 1)) := by
  obtain ⟨-, hX, -, -⟩ := fluidNodeGuard_spec hg
  rw [fluidNodeG, fluidGOf_two, cast_signedSlot_evaluation (q := 150)
    (by norm_num) (fun j hj ↦ (signedSlot_fluidTrigSinRowAt F.trig
      (k := Nat.add (Nat.mul 2 j) 1) (by rw [Nat.add_eq, Nat.mul_eq]; omega) (κ := 0)
        (by norm_num)).2)
    (fun j hj ↦ ?_) (fun j hj k hk ↦ natAbs_signedSlot_fluidTrigSinRowAt_le F.theta F.trig
      (by rw [Nat.add_eq, Nat.mul_eq]; omega) hk) hκ]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cast_signedSlot_fluidTrigSinRowAt F.trig (by rw [Nat.add_eq, Nat.mul_eq]; omega)
      hκ, Nat.add_eq, Nat.mul_eq]
    rfl
  · have := hX j hj
    unfold fluidNodeXs at this
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact this

include F hg in
/-- Gradient row 4 decodes as 150 converted coefficients times the stored
odd-frequency cosine modes at scale `2^48`. -/
theorem cast_signedSlot_fluidNodeG_four {κ : ℕ} (hκ : κ < 2051) :
    (signedSlot 128 κ (fluidNodeG P N 4) : ℝ) = ∑ k : Fin 150, (fluidNodeYv P N 4 k : ℝ) *
      (2 ^ 48 * fluidThetaModes κ (fluidAngularNode κ) 0 (2 * k + 1)) := by
  obtain ⟨-, -, -, hY⟩ := fluidNodeGuard_spec hg
  rw [fluidNodeG, ite_eq_right (by norm_num), fluidGOf_four, cast_signedSlot_evaluation (q := 150)
    (by norm_num) (fun j hj ↦ (signedSlot_fluidTrigCosRowAt F.trig
      (k := Nat.add (Nat.mul 2 j) 1) (by rw [Nat.add_eq, Nat.mul_eq]; omega) (κ := 0)
        (by norm_num)).2)
    (fun j hj ↦ ?_) (fun j hj k hk ↦ natAbs_signedSlot_fluidTrigCosRowAt_le F.theta F.trig
      (by rw [Nat.add_eq, Nat.mul_eq]; omega) hk) hκ]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cast_signedSlot_fluidTrigCosRowAt F.trig (by rw [Nat.add_eq, Nat.mul_eq]; omega)
      hκ, Nat.add_eq, Nat.mul_eq]
    rfl
  · have := hY j hj
    unfold fluidNodeYv at this
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact this.trans (by norm_num)

/-! ### Entries with replaced modes -/

/-- The rounding bound of a conversion of `n` coefficients to `q` modes. -/
def fluidRoundingBound (n q : ℕ) : ℝ :=
  q * 2 * (1 / 2 ^ 48 + n * ((2 ^ 10 + 1) / 2 ^ 48 + (2 ^ 13 + 1) / 2 ^ 81))

include F hD hc hs hg in
/-- After division by `2^96`, node row 0 approximates 22 times gradient entry `(0,0)`
with replaced modes, within the 150-by-151 conversion rounding bound. -/
theorem fluidNodeG_zero_approx {κ : ℕ} (hκ : κ < 2051) :
    |(signedSlot 128 κ (fluidNodeG P N 0) : ℝ) / 2 ^ 96 -
      22 * (fluidGradientTable fluidRadialArray fluidSwirlArray 0 0).approxEval
        (fluidBetaModes P N β) (fluidThetaModes κ (fluidAngularNode κ))| ≤
      fluidRoundingBound 150 151 := by
  obtain ⟨hX, -, -, -⟩ := fluidNodeGuard_spec hg
  rw [fluidSymmetricGradient_eq_zero, cast_signedSlot_fluidNodeG_cos F hg (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hκ]
  have h := abs_conversion_evaluation_sub_le (n := 150) (q := 151)
    (fun l ↦ fluidStageValue fluidRadialArray fluidSwirlArray (fluidBetaModes P N β) 0 l)
    (fun l ↦ fluidNodeX P N 0 l) (fun l j ↦ fluidConvValue 0 l j)
    (fun l j ↦ signedSlot 160 j (fluidConvRowAt 0 l)) (fun j ↦ fluidNodeYv P N 0 j)
    (fun j ↦ fluidThetaModes κ (fluidAngularNode κ) 0 (2 * j))
    (fun l ↦ fluidNodeX_approx F hD hc hs (by norm_num) l.isLt)
    (fun l ↦ by exact_mod_cast hX 0 (by norm_num) (by norm_num) l l.isLt)
    (fun l j ↦ (conv_facts F (t := 0) (by norm_num) l.isLt j.isLt).1)
    (fun l j ↦ (conv_facts F (t := 0) (by norm_num) l.isLt j.isLt).2.1)
    (fun j ↦ by
      have e := cast_signedSlot_fluidNodeY_zero F hg j.isLt
      simp only [← fluidConvRowAt_zero] at e
      rw [← e]
      exact fluidNodeYv_floor _ _)
    (fun j ↦ abs_fluidThetaModes_le (κ := κ) F.theta 0 (by omega))
  refine h.trans (le_of_eq ?_)
  simp only [fluidRoundingBound]

include F hD hc hs hg in
/-- After division by `2^96`, node row 1 approximates 22 times the symmetrized
`(0,1)` gradient entry with replaced modes, within the 300-by-151 rounding bound. -/
theorem fluidNodeG_one_approx {κ : ℕ} (hκ : κ < 2051) :
    |(signedSlot 128 κ (fluidNodeG P N 1) : ℝ) / 2 ^ 96 -
      22 * (((fluidGradientTable fluidRadialArray fluidSwirlArray 0 1).approxEval
        (fluidBetaModes P N β) (fluidThetaModes κ (fluidAngularNode κ)) +
        (fluidGradientTable fluidRadialArray fluidSwirlArray 1 0).approxEval
        (fluidBetaModes P N β) (fluidThetaModes κ (fluidAngularNode κ))) / 2)| ≤
      fluidRoundingBound 300 151 := by
  obtain ⟨hX, -, -, -⟩ := fluidNodeGuard_spec hg
  rw [fluidSymmetricGradient_eq_one, cast_signedSlot_fluidNodeG_one F hg hκ]
  have h := abs_conversion_evaluation_sub_le_two (n := 150) (q := 151)
    (fun l ↦ fluidStageValue fluidRadialArray fluidSwirlArray (fluidBetaModes P N β) 1 l)
    (fun l ↦ fluidStageValue fluidRadialArray fluidSwirlArray (fluidBetaModes P N β) 2 l)
    (fun l ↦ fluidNodeX P N 1 l) (fun l ↦ fluidNodeX P N 2 l)
    (fun l j ↦ fluidConvValue 1 l j) (fun l j ↦ fluidConvValue 2 l j)
    (fun l j ↦ signedSlot 160 j (fluidConvRowAt 1 l))
    (fun l j ↦ signedSlot 160 j (fluidConvRowAt 2 l)) (fun j ↦ fluidNodeYv P N 1 j)
    (fun j ↦ fluidThetaModes κ (fluidAngularNode κ) 1 (2 * j))
    (fun l ↦ fluidNodeX_approx F hD hc hs (by norm_num) l.isLt)
    (fun l ↦ fluidNodeX_approx F hD hc hs (by norm_num) l.isLt)
    (fun l ↦ by exact_mod_cast hX 1 (by norm_num) (by norm_num) l l.isLt)
    (fun l ↦ by exact_mod_cast hX 2 (by norm_num) (by norm_num) l l.isLt)
    (fun l j ↦ (conv_facts F (t := 1) (by norm_num) l.isLt j.isLt).1)
    (fun l j ↦ (conv_facts F (t := 2) (by norm_num) l.isLt j.isLt).1)
    (fun l j ↦ (conv_facts F (t := 1) (by norm_num) l.isLt j.isLt).2.1)
    (fun l j ↦ (conv_facts F (t := 2) (by norm_num) l.isLt j.isLt).2.1)
    (fun j ↦ by rw [← cast_signedSlot_fluidNodeY_one F hg j.isLt]; exact fluidNodeYv_floor _ _)
    (fun j ↦ abs_fluidThetaModes_le (κ := κ) F.theta 1 (by omega))
  refine h.trans (le_of_eq ?_)
  simp only [fluidRoundingBound]

include F hD hc hs hg in
/-- After division by `2^96`, node row 2 approximates 22 times the symmetrized
`(0,2)` gradient entry with replaced modes, within `300 / 2^48`. -/
theorem fluidNodeG_two_approx {κ : ℕ} (hκ : κ < 2051) :
    |(signedSlot 128 κ (fluidNodeG P N 2) : ℝ) / 2 ^ 96 -
      22 * (((fluidGradientTable fluidRadialArray fluidSwirlArray 0 2).approxEval
        (fluidBetaModes P N β) (fluidThetaModes κ (fluidAngularNode κ)) +
        (fluidGradientTable fluidRadialArray fluidSwirlArray 2 0).approxEval
        (fluidBetaModes P N β) (fluidThetaModes κ (fluidAngularNode κ))) / 2)| ≤
      150 * 2 / 2 ^ 48 := by
  obtain ⟨-, hX, -, -⟩ := fluidNodeGuard_spec hg
  rw [fluidSymmetricGradient_eq_two, cast_signedSlot_fluidNodeG_two F hg hκ]
  have h := abs_evaluation_sub_le (n := 150)
    (fun l ↦ fluidStageValue fluidRadialArray fluidSwirlArray (fluidBetaModes P N β) 4 l / 2)
    (fun l ↦ fluidNodeXs P N l)
    (fun l ↦ fluidThetaModes κ (fluidAngularNode κ) 1 (2 * l + 1))
    (fun l ↦ fluidNodeXs_approx F hD hc hs l.isLt)
    (fun l ↦ abs_fluidThetaModes_le (κ := κ) F.theta 1 (by omega))
  refine h.trans (le_of_eq ?_)
  push_cast
  ring

include F hD hc hs hg in
/-- After division by `2^96`, node row 3 approximates 22 times gradient entry `(1,1)`
with replaced modes, within the 300-by-151 conversion rounding bound. -/
theorem fluidNodeG_three_approx {κ : ℕ} (hκ : κ < 2051) :
    |(signedSlot 128 κ (fluidNodeG P N 3) : ℝ) / 2 ^ 96 -
      22 * (fluidGradientTable fluidRadialArray fluidSwirlArray 1 1).approxEval
        (fluidBetaModes P N β) (fluidThetaModes κ (fluidAngularNode κ))| ≤
      fluidRoundingBound 300 151 := by
  obtain ⟨hX, -, -, -⟩ := fluidNodeGuard_spec hg
  rw [fluidSymmetricGradient_eq_three, cast_signedSlot_fluidNodeG_cos F hg (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hκ]
  have h := abs_conversion_evaluation_sub_le_two (n := 150) (q := 151)
    (fun l ↦ fluidStageValue fluidRadialArray fluidSwirlArray (fluidBetaModes P N β) 3 l)
    (fun l ↦ fluidStageValue fluidRadialArray fluidSwirlArray (fluidBetaModes P N β) 1 l)
    (fun l ↦ fluidNodeX P N 3 l) (fun l ↦ fluidNodeX P N 1 l)
    (fun l j ↦ fluidConvValue 3 l j) (fun l j ↦ fluidConvValue 0 l j)
    (fun l j ↦ signedSlot 160 j (fluidConvRowAt 3 l))
    (fun l j ↦ signedSlot 160 j (fluidConvRowAt 0 l)) (fun j ↦ fluidNodeYv P N 3 j)
    (fun j ↦ fluidThetaModes κ (fluidAngularNode κ) 0 (2 * j))
    (fun l ↦ fluidNodeX_approx F hD hc hs (by norm_num) l.isLt)
    (fun l ↦ fluidNodeX_approx F hD hc hs (by norm_num) l.isLt)
    (fun l ↦ by exact_mod_cast hX 3 (by norm_num) (by norm_num) l l.isLt)
    (fun l ↦ by exact_mod_cast hX 1 (by norm_num) (by norm_num) l l.isLt)
    (fun l j ↦ (conv_facts F (t := 3) (by norm_num) l.isLt j.isLt).1)
    (fun l j ↦ (conv_facts F (t := 0) (by norm_num) l.isLt j.isLt).1)
    (fun l j ↦ (conv_facts F (t := 3) (by norm_num) l.isLt j.isLt).2.1)
    (fun l j ↦ (conv_facts F (t := 0) (by norm_num) l.isLt j.isLt).2.1)
    (fun j ↦ by rw [← cast_signedSlot_fluidNodeY_three F hg j.isLt]; exact fluidNodeYv_floor _ _)
    (fun j ↦ abs_fluidThetaModes_le (κ := κ) F.theta 0 (by omega))
  refine h.trans (le_of_eq ?_)
  simp only [fluidRoundingBound]

include F hD hc hs hg in
/-- After division by `2^96`, node row 4 approximates 22 times the symmetrized
`(1,2)` gradient entry with replaced modes, within the 150-by-150 rounding bound. -/
theorem fluidNodeG_four_approx {κ : ℕ} (hκ : κ < 2051) :
    |(signedSlot 128 κ (fluidNodeG P N 4) : ℝ) / 2 ^ 96 -
      22 * (((fluidGradientTable fluidRadialArray fluidSwirlArray 1 2).approxEval
        (fluidBetaModes P N β) (fluidThetaModes κ (fluidAngularNode κ)) +
        (fluidGradientTable fluidRadialArray fluidSwirlArray 2 1).approxEval
        (fluidBetaModes P N β) (fluidThetaModes κ (fluidAngularNode κ))) / 2)| ≤
      fluidRoundingBound 150 150 := by
  obtain ⟨hX, -, -, -⟩ := fluidNodeGuard_spec hg
  have hT := fun (l : Fin 150) (k : Fin 150) ↦
    signedSlot_fluidConvRowAt F.conv F.binom (t := 5) (by norm_num) l.isLt (j := k)
      (by simp)
  rw [fluidSymmetricGradient_eq_four, cast_signedSlot_fluidNodeG_four F hg hκ]
  have h := abs_conversion_evaluation_sub_le (n := 150) (q := 150)
    (fun l ↦ fluidStageValue fluidRadialArray fluidSwirlArray (fluidBetaModes P N β) 5 l)
    (fun l ↦ fluidNodeX P N 5 l) (fun l k ↦ fluidConvValue 5 l k)
    (fun l k ↦ signedSlot 160 k (fluidConvRowAt 5 l)) (fun k ↦ fluidNodeYv P N 4 k)
    (fun k ↦ fluidThetaModes κ (fluidAngularNode κ) 0 (2 * k + 1))
    (fun l ↦ fluidNodeX_approx F hD hc hs (by norm_num) l.isLt)
    (fun l ↦ by exact_mod_cast hX 5 (by norm_num) (by norm_num) l l.isLt)
    (fun l k ↦ (hT l k).1) (fun l k ↦ (hT l k).2.1)
    (fun k ↦ by
      have e := cast_signedSlot_fluidNodeY_four F hg k.isLt
      simp only [← fluidConvRowAt_five] at e
      rw [← e]
      exact fluidNodeYv_floor _ _)
    (fun k ↦ abs_fluidThetaModes_le (κ := κ) F.theta 0 (by omega))
  refine h.trans (le_of_eq ?_)
  simp only [fluidRoundingBound]

include F hD hc hs hg in
/-- After division by `2^96`, node row 5 approximates 22 times gradient entry `(2,2)`
with replaced modes, within the 300-by-151 conversion rounding bound. -/
theorem fluidNodeG_five_approx {κ : ℕ} (hκ : κ < 2051) :
    |(signedSlot 128 κ (fluidNodeG P N 5) : ℝ) / 2 ^ 96 -
      22 * (fluidGradientTable fluidRadialArray fluidSwirlArray 2 2).approxEval
        (fluidBetaModes P N β) (fluidThetaModes κ (fluidAngularNode κ))| ≤
      fluidRoundingBound 300 151 := by
  obtain ⟨hX, -, -, -⟩ := fluidNodeGuard_spec hg
  rw [fluidSymmetricGradient_eq_five, cast_signedSlot_fluidNodeG_cos F hg (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hκ]
  have h := abs_conversion_evaluation_sub_le_two (n := 150) (q := 151)
    (fun l ↦ fluidStageValue fluidRadialArray fluidSwirlArray (fluidBetaModes P N β) 1 l)
    (fun l ↦ fluidStageValue fluidRadialArray fluidSwirlArray (fluidBetaModes P N β) 3 l)
    (fun l ↦ fluidNodeX P N 1 l) (fun l ↦ fluidNodeX P N 3 l)
    (fun l j ↦ fluidConvValue 0 l j) (fun l j ↦ fluidConvValue 4 l j)
    (fun l j ↦ signedSlot 160 j (fluidConvRowAt 0 l))
    (fun l j ↦ signedSlot 160 j (fluidConvRowAt 4 l)) (fun j ↦ fluidNodeYv P N 5 j)
    (fun j ↦ fluidThetaModes κ (fluidAngularNode κ) 0 (2 * j))
    (fun l ↦ fluidNodeX_approx F hD hc hs (by norm_num) l.isLt)
    (fun l ↦ fluidNodeX_approx F hD hc hs (by norm_num) l.isLt)
    (fun l ↦ by exact_mod_cast hX 1 (by norm_num) (by norm_num) l l.isLt)
    (fun l ↦ by exact_mod_cast hX 3 (by norm_num) (by norm_num) l l.isLt)
    (fun l j ↦ (conv_facts F (t := 0) (by norm_num) l.isLt j.isLt).1)
    (fun l j ↦ (conv_facts F (t := 4) (by norm_num) l.isLt j.isLt).1)
    (fun l j ↦ (conv_facts F (t := 0) (by norm_num) l.isLt j.isLt).2.1)
    (fun l j ↦ (conv_facts F (t := 4) (by norm_num) l.isLt j.isLt).2.1)
    (fun j ↦ by rw [← cast_signedSlot_fluidNodeY_five F hg j.isLt]; exact fluidNodeYv_floor _ _)
    (fun j ↦ abs_fluidThetaModes_le (κ := κ) F.theta 0 (by omega))
  refine h.trans (le_of_eq ?_)
  simp only [fluidRoundingBound]

include hD hc hs in
/-- The exact gradient table and its evaluation on replaced modes differ by the mode errors
times the table coefficient bound, at every angular node. -/
theorem abs_fluidGradientTable_sub_approxEval (hθ : fluidThetaCheck = true) {κ : ℕ}
    (i j : Fin 3) :
    |(fluidGradientTable fluidRadialArray fluidSwirlArray i j).eval β (fluidAngularNode κ) -
      (fluidGradientTable fluidRadialArray fluidSwirlArray i j).approxEval (fluidBetaModes P N β)
        (fluidThetaModes κ (fluidAngularNode κ))| ≤
      24 * (1 / 2 ^ 35 + 1 / 2 ^ 33 + 1 / 2 ^ 35 * (1 / 2 ^ 33)) := by
  refine (abs_eval_sub_approxEval_le _ β (fluidAngularNode κ) _ _
    (fun i k ↦ fluidBetaModes_approx hD hc hs i k)
    (fun j l ↦ fluidThetaModes_approx (κ := κ) hθ j l)).trans ?_
  gcongr
  exact l1Norm_fluidGradientTable_le i j

include F hD hc hs hg in
/-- **The symmetric gradient at a node.** Slot `κ` of row `e` of the node is within
`22 · 16 · 2 ^ (-28)` of `22 · 2 ^ 96` times entry `e` of the symmetric gradient at the node and
the angular node `(κ - 1) π / 4096`. -/
theorem fluidNodeG_approx {κ : ℕ} (hκ : κ < 2051) (e : Fin 6) :
    |(signedSlot 128 κ (fluidNodeG P N e) : ℝ) / 2 ^ 96 -
      22 * fluidSymGrad e β (fluidAngularNode κ)| ≤ 22 * (16 / 2 ^ 28) := by
  have hE := fun i j ↦ abs_fluidGradientTable_sub_approxEval (κ := κ) hD hc hs F.theta i j
  have hR : fluidRoundingBound 300 151 + 22 * (24 * (1 / 2 ^ 35 + 1 / 2 ^ 33 +
      1 / 2 ^ 35 * (1 / 2 ^ 33))) ≤ 22 * (16 / 2 ^ 28) := by
    norm_num [fluidRoundingBound]
  have hR1 : fluidRoundingBound 150 151 ≤ fluidRoundingBound 300 151 := by
    norm_num [fluidRoundingBound]
  have hR2 : fluidRoundingBound 150 150 ≤ fluidRoundingBound 300 151 := by
    norm_num [fluidRoundingBound]
  have hR3 : (150 * 2 / 2 ^ 48 : ℝ) ≤ fluidRoundingBound 300 151 := by
    norm_num [fluidRoundingBound]
  fin_cases e <;> simp only [fluidSymGrad, fluidSixPair, frozenCandidate_gradientTrig_eval,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  · have h1 := fluidNodeG_zero_approx F hD hc hs hg hκ
    have h2 := hE 0 0
    rw [abs_le] at h1 h2 ⊢
    constructor <;> nlinarith
  · have h1 := fluidNodeG_one_approx F hD hc hs hg hκ
    have h2 := hE 0 1
    have h3 := hE 1 0
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> nlinarith
  · have h1 := fluidNodeG_two_approx F hD hc hs hg hκ
    have h2 := hE 0 2
    have h3 := hE 2 0
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> nlinarith
  · have h1 := fluidNodeG_three_approx F hD hc hs hg hκ
    have h2 := hE 1 1
    rw [abs_le] at h1 h2 ⊢
    constructor <;> nlinarith
  · have h1 := fluidNodeG_four_approx F hD hc hs hg hκ
    have h2 := hE 1 2
    have h3 := hE 2 1
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> nlinarith
  · have h1 := fluidNodeG_five_approx F hD hc hs hg hκ
    have h2 := hE 2 2
    rw [abs_le] at h1 h2 ⊢
    constructor <;> nlinarith

end Node

end NavierStokes.SpectralProfile
