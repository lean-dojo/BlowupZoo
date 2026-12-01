/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Separable
public import PDE.Analysis.SpecialFunctions.Trigonometric.QuotientWeightParity
public import CAS.Numerics.PackedPrefix
public import CAS.Numerics.TrigTableWords

/-!
# The radial mode values at a `β` node from a stored table

For a stored table of `4N + 1` sine and cosine entries in one literal of `64`-bit offset words,
the modes at the node `β_j = j π / (2N)` are replaced by `A j i k = (word - 2^63) / 2^62`, the
stored entry of index `k j` modulo `4N` (`betaModesOf`). Those are within `2 ^ -62` of the exact
modes whenever the stored table equals `trigTable N 62` (`abs_betaModesOf_sub_le`). The first
stage of the separable evaluation needs, for each radial index `m`, the mode values of the six
`β` operations of the residual factors at the frequency `2m + 1`: the sine and the cosine, the
first and second derivatives and the quotient by `sin β`. They are natural numbers with the
common bias `betaBias M = 2^63 (2M+1)^2` (`betaCoefSin` and its companions; the quotient reads
packed prefix sums, `betaQuotientPrefix`), equal to `2 ^ 62` times the transformed modes
(`betaCoefSin_sub` and its companions).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset

variable (N M lit : ℕ)

/-- The stored word of `cos` (`i = 0`) or `sin` (`i = 1`) of frequency `k` at the node `j`. -/
def betaWord (i k j : ℕ) : ℕ := slot 64 (2 * (k * j % (4 * N)) + i) lit

/-- The mode values at the node `j` read from the stored words. -/
noncomputable def betaModesOf (j : ℕ) : Fin 2 → ℕ → ℝ :=
  fun i k ↦ ((betaWord N lit i k j : ℝ) - 2 ^ 63) / 2 ^ 62

/-- The common bias of the first-stage coefficients. -/
def betaBias : ℕ := 2 ^ 63 * (2 * M + 1) ^ 2

/-- Biased `2^62 sin ((2m+1) β_j)`. -/
def betaCoefSin (j m : ℕ) : ℕ := betaBias M - 2 ^ 63 + betaWord N lit 1 (2 * m + 1) j

/-- Biased `2^62 (2m+1) cos ((2m+1) β_j)`. -/
def betaCoefDCos (j m : ℕ) : ℕ :=
  betaBias M + (2 * m + 1) * betaWord N lit 0 (2 * m + 1) j - (2 * m + 1) * 2 ^ 63

/-- Biased `-2^62 (2m+1)^2 sin ((2m+1) β_j)`. -/
def betaCoefDDSin (j m : ℕ) : ℕ :=
  betaBias M + (2 * m + 1) ^ 2 * 2 ^ 63 - (2 * m + 1) ^ 2 * betaWord N lit 1 (2 * m + 1) j

/-- Biased `2^62 cos ((2m+1) β_j)`. -/
def betaCoefCos (j m : ℕ) : ℕ := betaBias M - 2 ^ 63 + betaWord N lit 0 (2 * m + 1) j

/-- Biased `-2^62 (2m+1) sin ((2m+1) β_j)`. -/
def betaCoefDSinNeg (j m : ℕ) : ℕ :=
  betaBias M + (2 * m + 1) * 2 ^ 63 - (2 * m + 1) * betaWord N lit 1 (2 * m + 1) j

/-- The prefix sums `word_0 + 2 Σ_{1 ≤ i ≤ m} word_{2i}` of the cosine words at the node `j`, in
slots of `80` bits. -/
def betaQuotientPrefix (j : ℕ) : ℕ :=
  prefixPack 80 (M + 1) fun i ↦ cond (Nat.beq i 0) (betaWord N lit 0 0 j)
    (Nat.mul 2 (betaWord N lit 0 (2 * i) j))

/-- Biased `2^62 sin ((2m+1) β_j) / sin β_j` with replaced modes. -/
def betaCoefQ (j m : ℕ) : ℕ :=
  betaBias M + slot 80 m (betaQuotientPrefix N M lit j) - (2 * m + 1) * 2 ^ 63

variable {N M lit}

/-- Every extracted β word fits 64 bits. -/
theorem betaWord_lt (i k j : ℕ) : betaWord N lit i k j < 2 ^ 64 := slot_lt 64 _ _

/-- The stored modes are within `2 ^ -62` of the exact modes. -/
theorem abs_betaModesOf_sub_le (hN : 0 < N) {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (h : ∀ k, pairedWordEntry words k = trigTable N 62 k) (j : ℕ) (i : Fin 2) (k : ℕ) :
    |betaModesOf N lit j i k - trigMode i (k * (j * Real.pi / (2 * N)))| ≤ 1 / 2 ^ 62 := by
  have hA := pairedWordEntry_trigTable_sound_mul hN h k j
  rw [hlit] at hA
  simp only [pairedWordEntry, Binary64WordTree.get_ofPacked, offsetWordValue] at hA
  have hc := hA.abs_div_sub_cos_le
  have hs := hA.abs_div_sub_sin_le
  fin_cases i
  · simp only [betaModesOf, betaWord, Fin.zero_eta, Fin.isValue, trigMode_zero]
    push_cast at hc
    convert hc using 3
    · norm_num
  · simp only [betaModesOf, betaWord, Fin.mk_one, Fin.isValue, trigMode, one_ne_zero, ↓reduceIte]
    push_cast at hs
    convert hs using 3
    · norm_num

private theorem two_pow_63_mul_le_betaBias {m M : ℕ} (hm : m ≤ M) :
    (2 * m + 1) ^ 2 * 2 ^ 63 ≤ betaBias M := by
  rw [betaBias, mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)

private theorem odd_mul_two_pow_63_le_betaBias {m M : ℕ} (hm : m ≤ M) :
    (2 * m + 1) * 2 ^ 63 ≤ betaBias M :=
  le_trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _))
    (two_pow_63_mul_le_betaBias hm)

/-- Subtracting the common β bias decodes the odd-frequency sine coefficient at scale `2^62`. -/
theorem betaCoefSin_sub (m j : ℕ) :
    (betaCoefSin N M lit j m : ℝ) - betaBias M = 2 ^ 62 * betaModesOf N lit j 1 (2 * m + 1) := by
  have h1 : 2 ^ 63 ≤ betaBias M :=
    le_trans (by simp) (odd_mul_two_pow_63_le_betaBias (m := 0) (Nat.zero_le M))
  rw [betaCoefSin, Nat.cast_add, Nat.cast_sub h1, betaModesOf]
  push_cast [Fin.val_zero, Fin.val_one]
  ring

/-- Subtracting the common β bias decodes the odd-frequency cosine coefficient at scale `2^62`. -/
theorem betaCoefCos_sub (m j : ℕ) :
    (betaCoefCos N M lit j m : ℝ) - betaBias M = 2 ^ 62 * betaModesOf N lit j 0 (2 * m + 1) := by
  have h1 : 2 ^ 63 ≤ betaBias M :=
    le_trans (by simp) (odd_mul_two_pow_63_le_betaBias (m := 0) (Nat.zero_le M))
  rw [betaCoefCos, Nat.cast_add, Nat.cast_sub h1, betaModesOf]
  push_cast [Fin.val_zero, Fin.val_one]
  ring

/-- Within the radial degree bound, subtracting the β bias gives the differentiated cosine
coefficient at scale `2^62`. -/
theorem betaCoefDCos_sub {m : ℕ} (hm : m ≤ M) (j : ℕ) :
    (betaCoefDCos N M lit j m : ℝ) - betaBias M =
      2 ^ 62 * derivModes (betaModesOf N lit j) 1 (2 * m + 1) := by
  have h1 := odd_mul_two_pow_63_le_betaBias hm
  rw [betaCoefDCos, Nat.cast_sub (by nlinarith), derivModes_one, betaModesOf]
  push_cast [Fin.val_zero, Fin.val_one]
  ring

/-- Within the radial degree bound, subtracting the β bias gives the differentiated sine coefficient
at scale `2^62`, including its negative sign. -/
theorem betaCoefDSinNeg_sub {m : ℕ} (hm : m ≤ M) (j : ℕ) :
    (betaCoefDSinNeg N M lit j m : ℝ) - betaBias M =
      2 ^ 62 * derivModes (betaModesOf N lit j) 0 (2 * m + 1) := by
  have h1 := odd_mul_two_pow_63_le_betaBias hm
  have hw := betaWord_lt (N := N) (lit := lit) 1 (2 * m + 1) j
  rw [betaCoefDSinNeg, Nat.cast_sub (by nlinarith), derivModes_zero, betaModesOf]
  push_cast [Fin.val_zero, Fin.val_one]
  ring

/-- Within the radial degree bound, subtracting the β bias gives the second sine derivative
coefficient at scale `2^62`. -/
theorem betaCoefDDSin_sub {m : ℕ} (hm : m ≤ M) (j : ℕ) :
    (betaCoefDDSin N M lit j m : ℝ) - betaBias M =
      2 ^ 62 * derivModes (derivModes (betaModesOf N lit j)) 1 (2 * m + 1) := by
  have h1 := two_pow_63_mul_le_betaBias hm
  have hw := betaWord_lt (N := N) (lit := lit) 1 (2 * m + 1) j
  rw [betaCoefDDSin, Nat.cast_sub (by nlinarith), derivModes_one, derivModes_zero, betaModesOf]
  push_cast [Fin.val_zero, Fin.val_one]
  ring

/-- For `M < 2^14`, the biased quotient coefficient decodes to the algebraic sine-divided odd mode
at scale `2^62`. -/
theorem betaCoefQ_sub (hM : M < 2 ^ 14) {m : ℕ} (hm : m ≤ M) (j : ℕ) :
    (betaCoefQ N M lit j m : ℝ) - betaBias M =
      2 ^ 62 * divSinModes (betaModesOf N lit j) 1 (2 * m + 1) := by
  set f : ℕ → ℕ := fun i ↦ cond (Nat.beq i 0) (betaWord N lit 0 0 j)
    (Nat.mul 2 (betaWord N lit 0 (2 * i) j))
  have hf : ∀ i, f i ≤ 2 * 2 ^ 64 := fun i ↦ by
    simp only [f]
    cases Nat.beq i 0
    · simp only [Bool.cond_false, Nat.mul_eq]
      exact Nat.mul_le_mul_left _ (betaWord_lt _ _ _).le
    · simp only [Bool.cond_true]
      exact le_trans (betaWord_lt _ _ _).le (by omega)
  have hsum : ∀ i ≤ M, ∑ k ∈ range (i + 1), f k < 2 ^ 80 := by
    intro i hi
    calc ∑ k ∈ range (i + 1), f k ≤ ∑ _k ∈ range (i + 1), 2 * 2 ^ 64 := sum_le_sum fun k _ ↦ hf k
      _ = (i + 1) * (2 * 2 ^ 64) := by rw [sum_const, card_range, smul_eq_mul]
      _ < 2 ^ 80 := by
        have : i + 1 ≤ 2 ^ 14 := by omega
        calc (i + 1) * (2 * 2 ^ 64) ≤ 2 ^ 14 * (2 * 2 ^ 64) := Nat.mul_le_mul_right _ this
          _ < 2 ^ 80 := by norm_num
  have hslot : slot 80 m (betaQuotientPrefix N M lit j) = ∑ k ∈ range (m + 1), f k :=
    slot_prefixPack (fun i hi ↦ hsum i (by omega)) (by omega)
  have hf0 : f 0 = betaWord N lit 0 0 j := rfl
  have hfs : ∀ s, f (s + 1) = 2 * betaWord N lit 0 (2 * (s + 1)) j := fun s ↦ rfl
  have h1 := odd_mul_two_pow_63_le_betaBias hm
  rw [betaCoefQ, hslot, Nat.cast_sub (by nlinarith)]
  simp only [divSinModes, Fin.isValue, one_ne_zero, ↓reduceIte]
  rw [sum_range_trigQuotientWeight_odd, sum_range_succ', hf0, betaModesOf]
  push_cast
  simp only [hfs, Nat.cast_mul, Nat.cast_ofNat, betaModesOf, Fin.val_zero]
  have e : ∀ s ∈ range m, (2 : ℝ) ^ 62 *
      (2 * ((((betaWord N lit 0 (2 * s + 2) j : ℕ) : ℝ) - 2 ^ 63) / 2 ^ 62)) =
        2 * ((betaWord N lit 0 (2 * (s + 1)) j : ℕ) : ℝ) - 2 * 2 ^ 63 := by
    intro s _
    rw [show 2 * s + 2 = 2 * (s + 1) by ring]
    ring
  rw [mul_add, mul_sum, sum_congr rfl e, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  ring

/-- The quotient coefficient from a computed prefix row. -/
def betaCoefQOfPrefix (M P m : ℕ) : ℕ := betaBias M + slot 80 m P - (2 * m + 1) * 2 ^ 63

/-- `betaCoefQ` with the prefix row computed once for all `m`, for compiled code. -/
def betaCoefQFast (N M lit j : ℕ) : ℕ → ℕ := betaCoefQOfPrefix M (betaQuotientPrefix N M lit j)

/-- Compiled code evaluates `betaCoefQ` as `betaCoefQFast`; proofs and kernel checks are
unchanged. -/
@[csimp] theorem betaCoefQ_eq_betaCoefQFast : @betaCoefQ = @betaCoefQFast := rfl

end NavierStokes.SpectralProfile
