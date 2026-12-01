/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FluidCompensationIdentities
public import NavierStokes.Nonuniqueness.Profile.FluidCompensationModeRows
public import NavierStokes.Nonuniqueness.Profile.FluidCompensationModes
public import CAS.Numerics.ThreeStageRounding
public import CAS.Numerics.SeparableRows
import CAS.Numerics.TwoStageRows

/-!
# The gradient values at a node

Given the certified facts of the stored tables (`FluidTableFacts`) and the guard of a node, slot
`κ` of the row `fluidNodeG P N e` is within `22 · 2 ^ (-24)` of `22 · 2 ^ 96` times entry `e` of the
symmetric part of the gradient tables at the node and the angular node `(κ - 1) π / 4096`
(`fluidNodeG_approx`), provided the coefficient norms of the gradient tables are at most the
moment bounds `fluidMomentBound i j 0`.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset CompactifiedTrig
  Nonuniqueness

/-! ### Packed combinations of the node program -/

/-! ### The facts of the tables and the rows of a node -/

/-- The finite facts of the stored tables, proved by the certificate modules. -/
structure FluidTableFacts : Prop where
  /-- Each of the 1200 radial rows agrees with its 150 binary64 source words on the 2^136 grid,
  with signed 232-bit numerators of magnitude at most 2^140. -/
  radial : ∀ m < 1200,
    fluidDataRowCheck (fluidRadialRowAt m) (refinedRadialWordRows.getNat m) = true
  /-- Each of the 1200 swirl rows agrees with its 150 binary64 source words on the 2^136 grid,
  with signed 232-bit numerators of magnitude at most 2^140. -/
  swirl : ∀ m < 1200,
    fluidDataRowCheck (fluidSwirlRowAt m) (refinedSwirlWordRows.getNat m) = true
  /-- The stored 52-bit cosine and sine arrays equal the 8192 strict rounded rotation powers at
  precision 48 and bias 2^50. -/
  theta : fluidThetaCheck = true
  /-- All 303 stored cosine rows, and the first 302 sine rows, equal their rounded-row
  constructions. -/
  trig : ∀ k < 303, fluidTrigRowsCheck k = true
  /-- For l < 150, the six conversion rows equal their integer constructions and have signed
  160-bit numerators bounded by 2^89: 151 slots in the first five rows and 150 in the swirl
  derivative row. -/
  conv : ∀ l < 150, fluidConversionCheck l = true
  /-- For n < 303, the 640-bit slot n stores exactly the central binomial coefficient (2*n
  choose n). -/
  binom : ∀ n < 303, slot 640 n centralBinomLiteral = PDE.Analysis.centralBinomRec n

/-- The angular rows of the node `(P, N)`. -/
def fluidNodeH (P N h : ℕ) : ℕ :=
  fluidHOf (fluidModeRows (fluidBetaCos P N)).1 (fluidModeRows (fluidBetaCos P N)).2.1
    (fluidModeRows (fluidBetaCos P N)).2.2 h

/-- The mode rows of the node. -/
def fluidNodeY (P N e : ℕ) : ℕ :=
  fluidYOf (fluidNodeH P N 0) (fluidNodeH P N 1) (fluidNodeH P N 2) (fluidNodeH P N 3)
    (fluidNodeH P N 5) e

/-- The rows of the symmetric gradient at the node (row `2` does not read its mode row). -/
def fluidNodeG (P N e : ℕ) : ℕ :=
  fluidGOf (fluidNodeY P N (if e = 2 then 0 else e)) (fluidNodeH P N 4) e

/-- The guard of the node. -/
def fluidNodeGuard (P N : ℕ) : Bool :=
  fluidGuardOf (fluidNodeH P N 0) (fluidNodeH P N 1) (fluidNodeH P N 2) (fluidNodeH P N 3)
    (fluidNodeH P N 4) (fluidNodeH P N 5) (fluidNodeY P N 0) (fluidNodeY P N 1) (fluidNodeY P N 3)
    (fluidNodeY P N 4) (fluidNodeY P N 5)

/-- The shared-intermediate node test equals the node guard conjoined with the test of its six
computed compensation entries. -/
theorem fluidNodeWith_eq (P N : ℕ) (test : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) :
    fluidNodeWith P N test = (fluidNodeGuard P N && test (fluidNodeG P N 0) (fluidNodeG P N 1)
      (fluidNodeG P N 2) (fluidNodeG P N 3) (fluidNodeG P N 4) (fluidNodeG P N 5)) := by
  simp only [fluidNodeWith, fluidNodeGuard, fluidNodeG, fluidNodeY, fluidNodeH, Nat.reduceEqDiff,
    ↓reduceIte]

/-! ### The refined arrays -/

/-- The refined radial coefficients. -/
def fluidRadialArray : Fin 1200 → Fin 150 → ℚ := publishedCoefficient refinedRadialWords

/-- The refined swirl coefficients. -/
def fluidSwirlArray : Fin 1200 → Fin 150 → ℚ := publishedCoefficient refinedSwirlWords

/-- The refined velocity table is built from the fluid radial and swirl arrays and the overwritten
radial polar stencil. -/
theorem refinedVelocityTable_eq :
    refinedVelocityTable = velocityTables fluidRadialArray (polarOverwrite fluidRadialArray)
      fluidSwirlArray := rfl

/-- Every frozen-candidate gradient entry evaluates to the corresponding fluid-gradient table. -/
theorem frozenCandidate_gradientTrig_eval (i j : Fin 3) (β θ : ℝ) :
    (frozenCandidate.gradientTrig i j).eval β θ =
      (fluidGradientTable fluidRadialArray fluidSwirlArray i j).eval β θ := by
  rw [frozenCandidate_gradientTrig, eval_map _ (fun _ ↦ rfl), fluidGradientTable,
    refinedVelocityTable_eq]

/-- Every frozen-candidate gradient entry has the same coefficient ℓ¹ norm as the corresponding
fluid-gradient table. -/
theorem frozenCandidate_gradientTrig_l1Norm (i j : Fin 3) :
    (frozenCandidate.gradientTrig i j).l1Norm =
      (fluidGradientTable fluidRadialArray fluidSwirlArray i j).l1Norm := by
  rw [frozenCandidate_gradientTrig, fluidGradientTable, refinedVelocityTable_eq]
  simp [l1Norm, TrigPoly2.map]

/-! ### Symmetric gradient -/

/-- The index pairs of the six entries of a symmetric matrix in source order. -/
def fluidSixPair : Fin 6 → Fin 3 × Fin 3 := ![(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]

/-- Entry `e` of the symmetric part of the frame matrix of the velocity derivative. -/
def fluidSymGrad (e : Fin 6) (β θ : ℝ) : ℝ :=
  ((frozenCandidate.gradientTrig (fluidSixPair e).1 (fluidSixPair e).2).eval β θ +
    (frozenCandidate.gradientTrig (fluidSixPair e).2 (fluidSixPair e).1).eval β θ) / 2


/-! ### The coefficient rows of a node -/

/-- Through index 1201, the integer squared-cosine mode program equals its replaced-mode expression
at scale `4 * 2^48`. -/
theorem fluidModeZ_eq {P N : ℕ} {β : ℝ} {i : ℕ} (hi : i ≤ 1201) :
    (fluidModeZ (fluidBetaCos P N) i : ℝ) =
      4 * 2 ^ 48 * CompactifiedTrig.gradientZ (fluidBetaModes P N β) i := by
  rw [CompactifiedTrig.gradientZ_eq]
  have hA : ∀ k ≤ 1202, fluidBetaModes P N β 0 (2 * k) =
      (((slot 52 k (fluidBetaCos P N) : ℕ) : ℝ) - 2 ^ 50) / 2 ^ 48 := by
    intro k hk
    simp only [fluidBetaModes, show (2 * k) % 2 = 0 by omega,
      show 2 * k ≤ 2404 by omega, and_self, ↓reduceIte, show 2 * k / 2 = k by omega]
  rw [show 2 * i + 2 = 2 * (i + 1) by ring, hA _ (by omega), hA _ (by omega),
    hA _ (by unfold Nat.dist; omega), fluidModeZ]
  push_cast
  field_simp
  ring

/-- Through radial index 1200, the integer radial gradient-mode program equals its replaced-mode
expression at scale `4 * 2^48`. -/
theorem fluidModeRadial_eq {P N : ℕ} {β : ℝ} {m : ℕ} (hm : m ≤ 1200) :
    (fluidModeRadial (fluidBetaCos P N) m : ℝ) =
      4 * 2 ^ 48 * CompactifiedTrig.gradientRadialMode (fluidBetaModes P N β) m := by
  rw [fluidModeRadial, CompactifiedTrig.gradientRadialMode]
  push_cast
  rw [fluidModeZ_eq (by omega), fluidModeZ_eq (by omega)]
  ring

/-- Through radial index 1200, the integer quotient gradient-mode program equals its replaced-mode
expression at scale `4 * 2^48`. -/
theorem fluidModeQuotient_eq {P N : ℕ} {β : ℝ} {m : ℕ} (hm : m ≤ 1200) :
    (fluidModeQuotient (fluidBetaCos P N) m : ℝ) =
      4 * 2 ^ 48 * CompactifiedTrig.gradientQuotientMode (fluidBetaModes P N β) m := by
  rw [fluidModeQuotient, CompactifiedTrig.gradientQuotientMode]
  push_cast
  rw [fluidModeZ_eq (by omega), mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [fluidModeZ_eq (by have := Finset.mem_range.mp hi; omega)]
  ring


section Node

variable {P N : ℕ} {β : ℝ} (hD : 0 < P ^ 2 + N ^ 2)
  (hc : Real.cos (2 * β) = ((P : ℝ) ^ 2 - (N : ℝ) ^ 2) / ((P : ℝ) ^ 2 + (N : ℝ) ^ 2))
  (hs : Real.sin (2 * β) = 2 * (P : ℝ) * N / ((P : ℝ) ^ 2 + (N : ℝ) ^ 2))
include hD hc hs

/-- The first 1203 cosine slots, decoded with bias `2^50`, have magnitude at most `2^48 + 2^13`. -/
theorem fluidBetaCos_bounds {j : ℕ} (hj : j ≤ 1202) :
    (slot 52 j (fluidBetaCos P N) : ℤ) - 2 ^ 50 ≤ 2 ^ 48 + 2 ^ 13 ∧
      (2 : ℤ) ^ 50 - slot 52 j (fluidBetaCos P N) ≤ 2 ^ 48 + 2 ^ 13 := by
  obtain ⟨h, -⟩ := fluidBetaCos_approx hD hc hs hj
  have hcos := Real.abs_cos_le_one (j * (2 * β))
  have hjr : (j : ℝ) ≤ 1202 := by exact_mod_cast hj
  rw [abs_le] at h hcos
  have h1 : ((slot 52 j (fluidBetaCos P N) : ℕ) : ℝ) ≤ ((2 ^ 50 + 2 ^ 48 + 2 ^ 13 : ℕ) : ℝ) := by
    push_cast
    nlinarith
  have h2 : ((2 ^ 50 - 2 ^ 48 - 2 ^ 13 : ℕ) : ℝ) ≤ ((slot 52 j (fluidBetaCos P N) : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by norm_num), Nat.cast_sub (by norm_num)]
    push_cast
    nlinarith
  have h1' := Nat.cast_le.mp h1
  have h2' := Nat.cast_le.mp h2
  constructor <;> omega

end Node

/-! ### The angular rows of a node -/

/-- Stage 0 combines 1200 radial rows with radial derivative words, using coefficient bias `2^63`
and row width 232. -/
theorem fluidHOf_zero (R Q D : ℕ) : fluidHOf R Q D 0 =
    packedRowCombination 232 150 1200 (2 ^ 63) (fun m ↦ slot 64 m R) fluidRadialRowAt := by
  rw [fluidHOf,
    show Nat.beq 0 0 = true from rfl, Bool.cond_true]

/-- Stage 1 combines 1200 radial rows with quotient words using coefficient bias `2^63`. -/
theorem fluidHOf_one (R Q D : ℕ) : fluidHOf R Q D 1 =
    packedRowCombination 232 150 1200 (2 ^ 63) (fun m ↦ slot 64 m Q) fluidRadialRowAt := by
  rw [fluidHOf,
    show Nat.beq 1 0 = false from rfl, Bool.cond_false,
    show Nat.beq 1 1 = true from rfl, Bool.cond_true]

/-- Stage 2 combines 1201 divergence rows with the radial-minus-quotient mode words using
coefficient bias `2^63`. -/
theorem fluidHOf_two (R Q D : ℕ) : fluidHOf R Q D 2 =
    packedRowCombination 232 150 1201 (2 ^ 63) (fun m ↦ slot 64 m D) fluidDivergenceRow := by
  rw [fluidHOf,
    show Nat.beq 2 0 = false from rfl, Bool.cond_false,
    show Nat.beq 2 1 = false from rfl, Bool.cond_false,
    show Nat.beq 2 2 = true from rfl, Bool.cond_true]

/-- Stage 3 combines 1201 divergence rows with quotient words using coefficient bias `2^63`. -/
theorem fluidHOf_three (R Q D : ℕ) : fluidHOf R Q D 3 =
    packedRowCombination 232 150 1201 (2 ^ 63) (fun m ↦ slot 64 m Q) fluidDivergenceRow := by
  rw [fluidHOf,
    show Nat.beq 3 0 = false from rfl, Bool.cond_false,
    show Nat.beq 3 1 = false from rfl, Bool.cond_false,
    show Nat.beq 3 2 = false from rfl, Bool.cond_false,
    show Nat.beq 3 3 = true from rfl, Bool.cond_true]

/-- Stage 4 combines 1200 swirl rows with the radial-minus-quotient mode words using coefficient
bias `2^63`. -/
theorem fluidHOf_four (R Q D : ℕ) : fluidHOf R Q D 4 =
    packedRowCombination 232 150 1200 (2 ^ 63) (fun m ↦ slot 64 m D) fluidSwirlRowAt := by
  rw [fluidHOf,
    show Nat.beq 4 0 = false from rfl, Bool.cond_false,
    show Nat.beq 4 1 = false from rfl, Bool.cond_false,
    show Nat.beq 4 2 = false from rfl, Bool.cond_false,
    show Nat.beq 4 3 = false from rfl, Bool.cond_false,
    show Nat.beq 4 4 = true from rfl, Bool.cond_true]

/-- Stage 5 combines 1200 swirl rows with quotient words using coefficient bias `2^63`. -/
theorem fluidHOf_five (R Q D : ℕ) : fluidHOf R Q D 5 =
    packedRowCombination 232 150 1200 (2 ^ 63) (fun m ↦ slot 64 m Q) fluidSwirlRowAt := by
  rw [fluidHOf,
    show Nat.beq 5 0 = false from rfl, Bool.cond_false,
    show Nat.beq 5 1 = false from rfl, Bool.cond_false,
    show Nat.beq 5 2 = false from rfl, Bool.cond_false,
    show Nat.beq 5 3 = false from rfl, Bool.cond_false,
    show Nat.beq 5 4 = false from rfl, Bool.cond_false]

private theorem slot_sub_bias_eq (m R : ℕ) :
    ((slot 64 m R : ℕ) : ℤ) - ((2 ^ 63 : ℕ) : ℤ) = signedSlot 64 m R := by
  rw [signedSlot, slotBias_eq]
  norm_num

/-- A packed sum of coefficients `2 ^ 50 U m` and row slots `2 ^ 136 X m` is `2 ^ 186` times the
sum of the products. -/
private theorem cast_stage_sum {n : ℕ} (u x : ℕ → ℤ) (X U : Fin n → ℝ)
    (hu : ∀ m : Fin n, (u m : ℝ) = 2 ^ 50 * U m) (hx : ∀ m : Fin n, (x m : ℝ) = 2 ^ 136 * X m) :
    ((∑ m ∈ range n, u m * x m : ℤ) : ℝ) = 2 ^ 186 * ∑ m : Fin n, X m * U m := by
  rw [Int.cast_sum, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Int.cast_mul, hu, hx]
  ring

/-- The zero-extended radial numerator equals `2^136` times the real fluid radial coefficient,
including indices outside the 1200-row support. -/
theorem fluidRadialNumerator_eq {k l : ℕ} (hl : l < 150)
    (hcert : ∀ m < 1200, fluidDataRowCheck (fluidRadialRowAt m) (refinedRadialWordRows.getNat m) =
      true) :
    (fluidRadialNumerator k l : ℝ) =
      2 ^ 136 * radialExtend (fun k ↦ (fluidRadialArray k ⟨l, hl⟩ : ℝ)) k := by
  unfold fluidRadialNumerator radialExtend
  split_ifs with hk
  · dsimp only
    rw [fluidRadialArray, refinedRadial_eq_slot hcert ⟨k, hk⟩ ⟨l, hl⟩]
    field_simp
  · simp

section Stage

variable (F : FluidTableFacts) {P N : ℕ} {β : ℝ} (hD : 0 < P ^ 2 + N ^ 2)
  (hc : Real.cos (2 * β) = ((P : ℝ) ^ 2 - (N : ℝ) ^ 2) / ((P : ℝ) ^ 2 + (N : ℝ) ^ 2))
  (hs : Real.sin (2 * β) = 2 * (P : ℝ) * N / ((P : ℝ) ^ 2 + (N : ℝ) ^ 2))
include F hD hc hs

/-- Slot `l` of the angular row `h` of a node is `2 ^ 186` times the angular coefficient of the
replaced modes. -/
theorem signedSlot_fluidNodeH {h l : ℕ} (hh : h < 6) (hl : l < 150) :
    (signedSlot 232 l (fluidNodeH P N h) : ℝ) =
      2 ^ 186 * fluidStageValue fluidRadialArray fluidSwirlArray (fluidBetaModes P N β) h
        ⟨l, hl⟩ := by
  have hcb := fun j (hj : j ≤ 1202) ↦ fluidBetaCos_bounds hD hc hs (j := j) hj
  have hrow := fun m (hm : m ≤ 1200) ↦ signedSlot_fluidModeRows hcb hm
  have hbd := fun m (hm : m ≤ 1200) ↦ abs_fluidModes_lt hcb hm
  -- the coefficients
  have hR (m : ℕ) (hm : m ≤ 1200) :
      (((slot 64 m (fluidModeRows (fluidBetaCos P N)).1 : ℕ) : ℤ) - ((2 ^ 63 : ℕ) : ℤ)).natAbs ≤
        2 ^ 63 ∧
        (((slot 64 m (fluidModeRows (fluidBetaCos P N)).2.1 : ℕ) : ℤ) - ((2 ^ 63 : ℕ) : ℤ)).natAbs ≤
          2 ^ 63 ∧
        (((slot 64 m (fluidModeRows (fluidBetaCos P N)).2.2 : ℕ) : ℤ) - ((2 ^ 63 : ℕ) : ℤ)).natAbs ≤
          2 ^ 63 := by
    obtain ⟨h1, h2, h3⟩ := hrow m hm
    obtain ⟨b1, b2⟩ := hbd m hm
    rw [abs_lt] at b1 b2
    simp only [slot_sub_bias_eq, h1, h2, h3]
    refine ⟨?_, ?_, ?_⟩
    all_goals
      rw [← Int.ofNat_le, Int.natCast_natAbs, abs_le]
      push_cast
      constructor <;> linarith
  have hRv (m : Fin 1201) :
      ((((slot 64 m (fluidModeRows (fluidBetaCos P N)).1 : ℕ) : ℤ) - ((2 ^ 63 : ℕ) : ℤ) : ℤ) : ℝ) =
        2 ^ 50 * gradientRadialMode (fluidBetaModes P N β) m ∧
      ((((slot 64 m (fluidModeRows (fluidBetaCos P N)).2.1 : ℕ) : ℤ) -
        ((2 ^ 63 : ℕ) : ℤ) : ℤ) : ℝ) =
        2 ^ 50 * gradientQuotientMode (fluidBetaModes P N β) m ∧
      ((((slot 64 m (fluidModeRows (fluidBetaCos P N)).2.2 : ℕ) : ℤ) -
        ((2 ^ 63 : ℕ) : ℤ) : ℤ) : ℝ) =
        2 ^ 50 * (gradientRadialMode (fluidBetaModes P N β) m -
          gradientQuotientMode (fluidBetaModes P N β) m) := by
    have hm : (m : ℕ) ≤ 1200 := by omega
    obtain ⟨h1, h2, h3⟩ := hrow m hm
    simp only [slot_sub_bias_eq, h1, h2, h3]
    push_cast
    rw [fluidModeRadial_eq hm, fluidModeQuotient_eq hm]
    refine ⟨by ring, by ring, by ring⟩
  -- the data rows
  have hdata (m : ℕ) (hm : m < 1200) :
      fluidRadialRowAt m < 2 ^ (232 * 150) ∧ fluidSwirlRowAt m < 2 ^ (232 * 150) ∧
        ∀ k < 150, (signedSlot 232 k (fluidRadialRowAt m)).natAbs ≤ 2 ^ 152 ∧
          (signedSlot 232 k (fluidSwirlRowAt m)).natAbs ≤ 2 ^ 152 := by
    obtain ⟨r1, b1⟩ := fluidDataRow_bounds (F.radial m hm)
    obtain ⟨r2, b2⟩ := fluidDataRow_bounds (F.swirl m hm)
    refine ⟨r1, r2, fun k hk ↦ ⟨?_, ?_⟩⟩ <;>
    · rw [← Int.ofNat_le, Int.natCast_natAbs]
      first
        | exact (b1 k hk).trans (by norm_num)
        | exact (b2 k hk).trans (by norm_num)
  have hdiv (m : ℕ) (hm : m < 1201) :
      fluidDivergenceRow m < 2 ^ (232 * 150) ∧
        ∀ k < 150, (signedSlot 232 k (fluidDivergenceRow m)).natAbs ≤ 2 ^ 152 := by
    obtain ⟨r1, b1⟩ := fluidDivergenceRow_bounds F.radial (m := m) (by omega)
    refine ⟨r1, fun k hk ↦ ?_⟩
    rw [← Int.ofNat_le, Int.natCast_natAbs]
    exact b1 k hk
  have hrad (m : Fin 1200) : ((signedSlot 232 l (fluidRadialRowAt m) : ℤ) : ℝ) =
      2 ^ 136 * (fluidRadialArray m ⟨l, hl⟩ : ℝ) := by
    rw [fluidRadialArray, refinedRadial_eq_slot F.radial m ⟨l, hl⟩]
    field_simp
  have hswi (m : Fin 1200) : ((signedSlot 232 l (fluidSwirlRowAt m) : ℤ) : ℝ) =
      2 ^ 136 * (fluidSwirlArray m ⟨l, hl⟩ : ℝ) := by
    rw [fluidSwirlArray, refinedSwirl_eq_slot F.swirl m ⟨l, hl⟩]
    field_simp
  have hdv (m : Fin 1201) : ((signedSlot 232 l (fluidDivergenceRow m) : ℤ) : ℝ) =
      2 ^ 136 * fluidDivergenceValue fluidRadialArray m ⟨l, hl⟩ := by
    rw [signedSlot_fluidDivergenceRow F.radial (by omega) hl]
    push_cast
    rw [fluidRadialNumerator_eq hl F.radial, fluidRadialNumerator_eq hl F.radial,
      fluidRadialNumerator_eq hl F.radial, fluidDivergenceValue]
    ring
  have hw : 2 * 1201 * 2 ^ 63 * 2 ^ 152 < 2 ^ 232 := by norm_num
  have hw' : 2 * 1200 * 2 ^ 63 * 2 ^ 152 < 2 ^ 232 := by norm_num
  interval_cases h
  · rw [fluidNodeH, fluidHOf_zero, signedSlot_firstStage
      (fun m hm ↦ (hdata m hm).1) (fun m hm ↦ (hR m (by omega)).1)
      (fun m hm k hk ↦ ((hdata m hm).2.2 k hk).1) hw' hl,
      cast_stage_sum
        (fun m ↦ ((slot 64 m (fluidModeRows (fluidBetaCos P N)).1 : ℕ) : ℤ) -
          ((2 ^ 63 : ℕ) : ℤ))
        (fun m ↦ signedSlot 232 l (fluidRadialRowAt m))
        (fun m ↦ ((fluidRadialArray m ⟨l, hl⟩ : ℚ) : ℝ))
        (fun m : Fin 1200 ↦ gradientRadialMode (fluidBetaModes P N β) m)
        (fun m ↦ (hRv ⟨m.1, by omega⟩).1) hrad]
    simp [fluidStageValue]
  · rw [fluidNodeH, fluidHOf_one, signedSlot_firstStage
      (fun m hm ↦ (hdata m hm).1) (fun m hm ↦ (hR m (by omega)).2.1)
      (fun m hm k hk ↦ ((hdata m hm).2.2 k hk).1) hw' hl,
      cast_stage_sum
        (fun m ↦ ((slot 64 m (fluidModeRows (fluidBetaCos P N)).2.1 : ℕ) : ℤ) -
          ((2 ^ 63 : ℕ) : ℤ))
        (fun m ↦ signedSlot 232 l (fluidRadialRowAt m))
        (fun m ↦ ((fluidRadialArray m ⟨l, hl⟩ : ℚ) : ℝ))
        (fun m : Fin 1200 ↦ gradientQuotientMode (fluidBetaModes P N β) m)
        (fun m ↦ (hRv ⟨m.1, by omega⟩).2.1) hrad]
    simp [fluidStageValue]
  · rw [fluidNodeH, fluidHOf_two, signedSlot_firstStage
      (fun m hm ↦ (hdiv m hm).1) (fun m hm ↦ (hR m (by omega)).2.2)
      (fun m hm k hk ↦ (hdiv m hm).2 k hk) hw hl,
      cast_stage_sum
        (fun m ↦ ((slot 64 m (fluidModeRows (fluidBetaCos P N)).2.2 : ℕ) : ℤ) -
          ((2 ^ 63 : ℕ) : ℤ))
        (fun m ↦ signedSlot 232 l (fluidDivergenceRow m))
        (fun m : Fin 1201 ↦ fluidDivergenceValue fluidRadialArray m ⟨l, hl⟩)
        (fun m : Fin 1201 ↦ (gradientRadialMode (fluidBetaModes P N β) m -
          gradientQuotientMode (fluidBetaModes P N β) m))
        (fun m ↦ (hRv m).2.2) hdv]
    simp [fluidStageValue]
  · rw [fluidNodeH, fluidHOf_three, signedSlot_firstStage
      (fun m hm ↦ (hdiv m hm).1) (fun m hm ↦ (hR m (by omega)).2.1)
      (fun m hm k hk ↦ (hdiv m hm).2 k hk) hw hl,
      cast_stage_sum
        (fun m ↦ ((slot 64 m (fluidModeRows (fluidBetaCos P N)).2.1 : ℕ) : ℤ) -
          ((2 ^ 63 : ℕ) : ℤ))
        (fun m ↦ signedSlot 232 l (fluidDivergenceRow m))
        (fun m : Fin 1201 ↦ fluidDivergenceValue fluidRadialArray m ⟨l, hl⟩)
        (fun m : Fin 1201 ↦ gradientQuotientMode (fluidBetaModes P N β) m)
        (fun m ↦ (hRv m).2.1) hdv]
    simp [fluidStageValue]
  · rw [fluidNodeH, fluidHOf_four, signedSlot_firstStage
      (fun m hm ↦ (hdata m hm).2.1) (fun m hm ↦ (hR m (by omega)).2.2)
      (fun m hm k hk ↦ ((hdata m hm).2.2 k hk).2) hw' hl,
      cast_stage_sum
        (fun m ↦ ((slot 64 m (fluidModeRows (fluidBetaCos P N)).2.2 : ℕ) : ℤ) -
          ((2 ^ 63 : ℕ) : ℤ))
        (fun m ↦ signedSlot 232 l (fluidSwirlRowAt m))
        (fun m ↦ ((fluidSwirlArray m ⟨l, hl⟩ : ℚ) : ℝ))
        (fun m : Fin 1200 ↦ (gradientRadialMode (fluidBetaModes P N β) m -
          gradientQuotientMode (fluidBetaModes P N β) m))
        (fun m ↦ (hRv ⟨m.1, by omega⟩).2.2) hswi]
    simp [fluidStageValue]
  · rw [fluidNodeH, fluidHOf_five, signedSlot_firstStage
      (fun m hm ↦ (hdata m hm).2.1) (fun m hm ↦ (hR m (by omega)).2.1)
      (fun m hm k hk ↦ ((hdata m hm).2.2 k hk).2) hw' hl,
      cast_stage_sum
        (fun m ↦ ((slot 64 m (fluidModeRows (fluidBetaCos P N)).2.1 : ℕ) : ℤ) -
          ((2 ^ 63 : ℕ) : ℤ))
        (fun m ↦ signedSlot 232 l (fluidSwirlRowAt m))
        (fun m ↦ ((fluidSwirlArray m ⟨l, hl⟩ : ℚ) : ℝ))
        (fun m : Fin 1200 ↦ gradientQuotientMode (fluidBetaModes P N β) m)
        (fun m ↦ (hRv ⟨m.1, by omega⟩).2.1) hswi]
    simp [fluidStageValue]

end Stage

end NavierStokes.SpectralProfile
