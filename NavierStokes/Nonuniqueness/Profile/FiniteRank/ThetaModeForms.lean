/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.FactorModes
public import NavierStokes.Nonuniqueness.Profile.AngularConversionRows

/-!
# The angular parts as combinations of single modes

Each angular part of `FactorModes` is `∑_k (κ_{lk} / den) c_k Θ ι (f k)` with integers `κ` and
`c`: the radial and polar parts through the conversion numerators over `2^(4L)`
(`radialPart_eq_modes` and its variants, frequencies `2k`), the swirl parts through the identity
(`swirlPart_eq_modes`, frequencies `2k + 1`), and the swirl quotient by `sin θ` through the
weights `swirlQuotientCoeff l s` (`1` at `s = 0`, `2` for `1 ≤ s ≤ l`) at the frequencies `2s`
(`swirlDivSinPart_eq_modes`). These are the forms read by the three-stage rows: the conversion
rows hold `κ`, the node rows the modes `f k`, the stage-three factors `c`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset
open NavierStokes.SpectralProfile (evenAngularConversion conversionNumerator
  evenAngularConversion_eq_conversionNumerator)

variable {L : ℕ} (Θ : Fin 2 → ℕ → ℝ)

private theorem sum_conv_eq (l : Fin L) (g : ℕ → ℝ) :
    ∑ j : Fin (L + 1), (evenAngularConversion L l j : ℝ) * g j =
      ∑ k ∈ range (L + 1), ((conversionNumerator L l k : ℤ) : ℝ) / 2 ^ (4 * L) * g k := by
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ ((conversionNumerator L l k : ℤ) : ℝ) /
    2 ^ (4 * L) * g k)]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [evenAngularConversion_eq_conversionNumerator]
  push_cast
  ring

/-- The radial angular factor is the even cosine series with conversion numerators at scale
`2^(4L)`. -/
theorem radialPart_eq_modes (l : Fin L) : radialPart L Θ l = ∑ k ∈ range (L + 1),
    ((conversionNumerator L l k : ℤ) : ℝ) / 2 ^ (4 * L) * ((1 : ℤ) : ℝ) * Θ 0 (2 * k) := by
  rw [radialPart, sum_conv_eq l (fun k ↦ Θ 0 (2 * k))]
  exact sum_congr rfl fun k _ ↦ by push_cast; ring

/-- The radial θ derivative is the even sine series with multiplier `-2k` on each converted mode. -/
theorem radialDθPart_eq_modes (l : Fin L) : radialDθPart L Θ l = ∑ k ∈ range (L + 1),
    ((conversionNumerator L l k : ℤ) : ℝ) / 2 ^ (4 * L) * ((-(2 * k : ℤ) : ℤ) : ℝ) *
      Θ 1 (2 * k) := by
  rw [radialDθPart, sum_conv_eq l (fun k ↦ -(2 * (k : ℝ)) * Θ 1 (2 * k))]
  exact sum_congr rfl fun k _ ↦ by push_cast; ring

/-- The polar angular factor is the even sine series with multiplier `2k` on each converted mode. -/
theorem polarPart_eq_modes (l : Fin L) : polarPart L Θ l = ∑ k ∈ range (L + 1),
    ((conversionNumerator L l k : ℤ) : ℝ) / 2 ^ (4 * L) * ((2 * k : ℤ) : ℝ) * Θ 1 (2 * k) := by
  have : polarPart L Θ l = ∑ j : Fin (L + 1), (evenAngularConversion L l j : ℝ) *
      (2 * (j : ℝ) * Θ 1 (2 * j)) := sum_congr rfl fun j _ ↦ by ring
  rw [this, sum_conv_eq l (fun k ↦ 2 * (k : ℝ) * Θ 1 (2 * k))]
  exact sum_congr rfl fun k _ ↦ by push_cast; ring

/-- The polar θ derivative is the even cosine series with multiplier `4k²` on each converted
mode. -/
theorem polarDθPart_eq_modes (l : Fin L) : polarDθPart L Θ l = ∑ k ∈ range (L + 1),
    ((conversionNumerator L l k : ℤ) : ℝ) / 2 ^ (4 * L) * ((4 * k ^ 2 : ℤ) : ℝ) *
      Θ 0 (2 * k) := by
  have : polarDθPart L Θ l = ∑ j : Fin (L + 1), (evenAngularConversion L l j : ℝ) *
      (4 * (j : ℝ) ^ 2 * Θ 0 (2 * j)) := sum_congr rfl fun j _ ↦ by ring
  rw [this, sum_conv_eq l (fun k ↦ 4 * (k : ℝ) ^ 2 * Θ 0 (2 * k))]
  exact sum_congr rfl fun k _ ↦ by push_cast; ring

/-- The identity coefficients of the swirl modes. -/
def swirlIdentityCoeff (l k : ℕ) : ℤ := if k = l then 1 else 0

/-- The swirl angular factor is the odd-frequency sine series selected by the identity
coefficients. -/
theorem swirlPart_eq_modes (l : Fin L) : swirlPart Θ l = ∑ k ∈ range L,
    ((swirlIdentityCoeff l k : ℤ) : ℝ) / 1 * ((1 : ℤ) : ℝ) * Θ 1 (2 * k + 1) := by
  rw [swirlPart, sum_eq_single (l : ℕ) (fun k _ hk ↦ by simp [swirlIdentityCoeff, hk])
    (fun h ↦ absurd (mem_range.mpr l.isLt) h)]
  simp [swirlIdentityCoeff]

/-- The swirl θ derivative is the odd cosine series weighted by `2k + 1`. -/
theorem swirlDθPart_eq_modes (l : Fin L) : swirlDθPart Θ l = ∑ k ∈ range L,
    ((swirlIdentityCoeff l k : ℤ) : ℝ) / 1 * ((2 * k + 1 : ℤ) : ℝ) * Θ 0 (2 * k + 1) := by
  rw [swirlDθPart, sum_eq_single (l : ℕ) (fun k _ hk ↦ by simp [swirlIdentityCoeff, hk])
    (fun h ↦ absurd (mem_range.mpr l.isLt) h)]
  simp [swirlIdentityCoeff]

/-- The coefficient of `cos (2sθ)` in `sin ((2l+1)θ) / sin θ`. -/
def swirlQuotientCoeff (l s : ℕ) : ℤ := if s ≤ l then (if s = 0 then 1 else 2) else 0

private theorem sum_range_trigQuotientWeight_odd' (l : ℕ) (g : ℕ → ℝ) :
    ∑ n ∈ range (2 * l + 1), (trigQuotientWeight n (2 * l + 1) : ℝ) * g n =
      ∑ s ∈ range (l + 1), ((if s = 0 then 1 else 2 : ℤ) : ℝ) * g (2 * s) := by
  induction l with
  | zero => simp [trigQuotientWeight]
  | succ l ih =>
    rw [show 2 * (l + 1) + 1 = 2 * l + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_succ (fun s ↦ ((if s = 0 then 1 else 2 : ℤ) : ℝ) * g (2 * s)) (l + 1)]
    have heq : ∀ n ∈ range (2 * l + 1), (trigQuotientWeight n (2 * l + 1 + 1 + 1) : ℝ) * g n =
        (trigQuotientWeight n (2 * l + 1) : ℝ) * g n := by
      intro n hn
      have hn' := mem_range.mp hn
      congr 2
      unfold trigQuotientWeight
      congr 1
      apply propext
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩
    rw [sum_congr rfl heq, ih]
    have h1 : trigQuotientWeight (2 * l + 1) (2 * l + 1 + 1 + 1) = 0 := by
      unfold trigQuotientWeight; split_ifs with h <;> omega
    have h2 : trigQuotientWeight (2 * l + 1 + 1) (2 * l + 1 + 1 + 1) = 2 := by
      have c1 : 2 * l + 1 + 1 < 2 * l + 1 + 1 + 1 ∧ (2 * l + 1 + 1 + 1 - (2 * l + 1 + 1)) % 2 = 1 :=
        ⟨by omega, by omega⟩
      have c2 : ¬ (2 * l + 1 + 1 = 0) := by omega
      simp only [trigQuotientWeight, c1, c2, and_self, ↓reduceIte]
    rw [h1, h2]
    simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_ofNat, Nat.add_one_ne_zero,
      ↓reduceIte]
    rw [show 2 * (l + 1) = 2 * l + 1 + 1 by ring]

/-- The sine-divided swirl angular factor is the even cosine series with integer quotient
coefficients. -/
theorem swirlDivSinPart_eq_modes (l : Fin L) : swirlDivSinPart Θ l = ∑ s ∈ range L,
    ((swirlQuotientCoeff l s : ℤ) : ℝ) / 1 * ((1 : ℤ) : ℝ) * Θ 0 (2 * s) := by
  rw [swirlDivSinPart, sum_range_trigQuotientWeight_odd']
  have hl : (l : ℕ) + 1 ≤ L := l.isLt
  rw [← sum_range_add_sum_Ico _ hl]
  have hz : ∑ s ∈ Ico ((l : ℕ) + 1) L, ((swirlQuotientCoeff l s : ℤ) : ℝ) / 1 * ((1 : ℤ) : ℝ) *
      Θ 0 (2 * s) = 0 :=
    sum_eq_zero fun s hs ↦ by
      have : ¬ s ≤ l := by have := (mem_Ico.mp hs).1; omega
      simp [swirlQuotientCoeff, this]
  rw [hz, add_zero]
  refine sum_congr rfl fun s hs ↦ ?_
  have : s ≤ l := Nat.lt_succ_iff.mp (mem_range.mp hs)
  simp [swirlQuotientCoeff, this]

end NavierStokes.Nonuniqueness.FiniteRank
