/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.InteractionFactors
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.InteractionRows

/-!
# The row checks of the interaction energy of a family of decaying fields

For every `β` node `a ≤ N` one check (`interactionShardCheck`, compiled as
`interactionShardCheckFast`) computes the ten factor rows of every field (`interactionFactorRow`),
bounds their slots by powers of two (`signedGuardCheck`) and compares the weighted node sum of the
row with a stored bound (`interactionRowCheck`). The words of `sin β` and `cos β` at the nodes are
within `2^-62` of their values (`abs_sin_sub_sinWord`, `abs_cos_sub_cosWord`), and `interactionE`
lists the errors of the seventeen variables: the word errors and `factorError`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset MeasureTheory

variable {M L : ℕ}

/-- The word of `sin (a π / (2N))`, offset `2^63`. -/
def sinWord (N lit a : ℕ) : ℕ := slot 64 (2 * (a % (4 * N)) + 1) lit

/-- The word of `cos (a π / (2N))`, offset `2^63`. -/
def cosWord (N lit a : ℕ) : ℕ := slot 64 (2 * (a % (4 * N))) lit

/-- The checks of one `β` row for given factor rows `F j k`: the row sum of the interaction and
the guard bounds `g k` of every factor row. -/
def interactionShardCheckOf (n N P litN litP w₂ : ℕ) (weight g : ℕ → ℕ)
    (a b₀ cnt bound : ℕ) (F : ℕ → ℕ → ℕ) : Bool :=
  interactionRowCheck n w₂ (sinWord N litN a) (cosWord N litN a) (cosWord P litP) weight F
      b₀ cnt bound &&
    natAll n fun j ↦ natAll 10 fun k ↦ signedGuardCheck w₂ (g k) (P + 1) (F j k)

/-- The check of the nodes `b₀ ≤ b < b₀ + cnt` of the `β` row `a`: the row sum of the
interaction and the guard bounds `g k` of every factor row (`interactionFactorRow`). -/
def interactionShardCheck (n N M L P litN litP w₁ w₂ : ℕ) (rad pol sw : ℕ → ℕ → ℕ)
    (Θ : ℕ → ℕ → ℕ) (weight g : ℕ → ℕ) (a b₀ cnt bound : ℕ) : Bool :=
  interactionShardCheckOf n N P litN litP w₂ weight g a b₀ cnt bound
    fun j k ↦ interactionFactorRow N M L litN a w₁ w₂ P (rad j) (pol j) (sw j) Θ k

/-- The checks with the factor rows read from an array where it has them. The array enters as
an argument, so that compiled code computes every factor row once. -/
@[noinline] def interactionShardCheckArr (n N P litN litP w₂ : ℕ) (weight g : ℕ → ℕ)
    (a b₀ cnt bound : ℕ) (F : ℕ → ℕ → ℕ) (rows : Array ℕ) : Bool :=
  interactionShardCheckOf n N P litN litP w₂ weight g a b₀ cnt bound
    fun j k ↦ if j < n ∧ k < 10 then rows.getD (10 * j + k) 0 else F j k

/-- The check of the `β` row `a` with the factor rows computed once into an array. -/
def interactionShardCheckFast (n N M L P litN litP w₁ w₂ : ℕ) (rad pol sw : ℕ → ℕ → ℕ)
    (Θ : ℕ → ℕ → ℕ) (weight g : ℕ → ℕ) (a b₀ cnt bound : ℕ) : Bool :=
  interactionShardCheckArr n N P litN litP w₂ weight g a b₀ cnt bound
    (fun j k ↦ interactionFactorRow N M L litN a w₁ w₂ P (rad j) (pol j) (sw j) Θ k)
    (Array.ofFn (n := 10 * n) fun i ↦
      interactionFactorRow N M L litN a w₁ w₂ P (rad (i / 10)) (pol (i / 10)) (sw (i / 10)) Θ
        (i % 10))

/-- The array-based interaction shard checker equals the original checker, enabling the compiled
implementation. -/
@[csimp] theorem interactionShardCheck_eq_fast :
    @interactionShardCheck = @interactionShardCheckFast := by
  funext n N M L P litN litP w₁ w₂ rad pol sw Θ weight g a b₀ cnt bound
  unfold interactionShardCheck interactionShardCheckFast interactionShardCheckArr
  congr 1
  funext j k
  split_ifs with h
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    have hi : 10 * j + k < 10 * n := by omega
    simp only [hi, ↓reduceDIte, Option.getD_some]
    have h1 : (10 * j + k) / 10 = j := by omega
    have h2 : (10 * j + k) % 10 = k := by omega
    rw [h1, h2]
  · rfl

/-- The errors of the seventeen variables: `2^-62` for the words, `ef` for the factors. -/
def interactionE (ef : ℕ → ℝ) (v : ℕ) : ℝ :=
  if v < 3 then 1 / 2 ^ 62 else if v < 7 then ef (transportIndex (v - 3)) else
    if v < 17 then ef (v - 7) else 0

/-! ### The words -/

/-- A sound sine word, decoded with bias `2^63` and scale `2^62`, approximates the exact mesh sine
within `2^-62`. -/
theorem abs_sin_sub_sinWord {N lit : ℕ} (hN : 0 < N) (h : WordsSound N lit) (a : ℕ) :
    |Real.sin ((a : ℝ) * Real.pi / (2 * N)) - (((sinWord N lit a : ℤ) - 2 ^ 63 : ℤ) : ℝ) / 2 ^ 62|
      ≤ 1 / 2 ^ 62 := by
  have := abs_wordModes_sub_le hN h a 1 1
  simp only [trigMode_one, Nat.cast_one, one_mul, wordModes, Fin.isValue, Fin.val_one,
    signedSlot, slotBias_succ 63] at this
  simpa [sinWord] using this

/-- A sound cosine word, decoded with bias `2^63` and scale `2^62`, approximates the exact mesh
cosine within `2^-62`. -/
theorem abs_cos_sub_cosWord {N lit : ℕ} (hN : 0 < N) (h : WordsSound N lit) (a : ℕ) :
    |Real.cos ((a : ℝ) * Real.pi / (2 * N)) - (((cosWord N lit a : ℤ) - 2 ^ 63 : ℤ) : ℝ) / 2 ^ 62|
      ≤ 1 / 2 ^ 62 := by
  have := abs_wordModes_sub_le hN h a 0 1
  simp only [trigMode_zero, Nat.cast_one, one_mul, wordModes, Fin.isValue, Fin.val_zero,
    signedSlot, slotBias_succ 63, add_zero] at this
  simpa [cosWord] using this

/-! ### The interaction energy from the row checks -/

end NavierStokes.Nonuniqueness.FiniteRank
