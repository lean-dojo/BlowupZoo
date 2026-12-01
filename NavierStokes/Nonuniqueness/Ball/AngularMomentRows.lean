/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.AngularMoments

/-!
# Fixed-point angular integrals for all angular modes by packed products

A run of collected terms has frequencies `f k = 2 k + c`, and the angular mode `Θₙ` has frequency
`2 n + e`, so the moments at `f k ± (2 n + e)` are correlations of the run weights with one row of
moments: `∑ₖ wₖ μ(2 (k + n) + c + e)` and `∑ₖ wₖ μ(2 (k - n) + c - e)`. With the moments biased
to `[0, 2 ^ (w + 2)]` (`biasedCosMoment`) and the moment row reversed, one natural-number product
per run and sign gives these sums for every `n < L` as slots (`runPlus_eq`, `runMinus_eq`), once
the slot width `Wd` holds the weight sum times `2 ^ (w + 2)`. `angularMomentRatPacked` assembles
them in the shape of `angularMomentRat` and agrees with it for all `n < L`
(`angularMomentRatPacked_eq`); `angularMomentRatFast` forms the run weights as products of the
packed angular coefficient rows (`angularMomentRatFast_eq`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open Finset PDE.Analysis PDE.Analysis.SpecialFunctions PDE.Fluid.Stokes.Ball
open CAS.Numerics

/-- The fixed-point cosine moment lies between `-2^(w+1)` and `2^(w+1)`. -/
theorem cosMomentFixed_mem (w : ℕ) (F : ℤ) :
    -(2 ^ (w + 1) : ℤ) ≤ cosMomentFixed w F ∧ cosMomentFixed w F ≤ 2 ^ (w + 1) := by
  unfold cosMomentFixed
  split_ifs with h0 hodd
  · constructor <;> nlinarith [pow_pos (show (0 : ℤ) < 2 by norm_num) (w + 1)]
  · constructor <;> nlinarith [pow_pos (show (0 : ℤ) < 2 by norm_num) (w + 1)]
  · have hn : 2 ≤ F.natAbs := by
      have := Int.natAbs_pos.mpr h0
      omega
    have hd : 2 ≤ F.natAbs ^ 2 - 1 := by
      have : 4 ≤ F.natAbs ^ 2 := by nlinarith
      omega
    have hN : 1 ≤ 2 ^ (w + 1) := Nat.one_le_two_pow
    have hle : (2 ^ (w + 1) + (F.natAbs ^ 2 - 1) / 2) / (F.natAbs ^ 2 - 1) ≤ 2 ^ (w + 1) := by
      apply Nat.div_le_of_le_mul
      set d := F.natAbs ^ 2 - 1
      set N := 2 ^ (w + 1)
      have h3 : d / 2 ≤ d - 1 := by omega
      have h4 : (d - 1) * 1 ≤ (d - 1) * N := Nat.mul_le_mul_left _ hN
      have h5 : d * N = N + (d - 1) * N := by
        conv_lhs => rw [show d = 1 + (d - 1) by omega]
        ring
      rw [h5]
      generalize (d - 1) * N = P at h4
      omega
    constructor
    · have : (((2 ^ (w + 1) + (F.natAbs ^ 2 - 1) / 2) / (F.natAbs ^ 2 - 1) : ℕ) : ℤ) ≤
          2 ^ (w + 1) := by exact_mod_cast hle
      linarith
    · have : (0 : ℤ) ≤ (((2 ^ (w + 1) + (F.natAbs ^ 2 - 1) / 2) / (F.natAbs ^ 2 - 1) : ℕ) : ℤ) :=
        Nat.cast_nonneg _
      nlinarith [pow_pos (show (0 : ℤ) < 2 by norm_num) (w + 1)]

/-- `cosMomentFixed w F + 2 ^ (w + 1)`, a natural number at most `2 ^ (w + 2)`. -/
def biasedCosMoment (w : ℕ) (F : ℤ) : ℕ := (cosMomentFixed w F + 2 ^ (w + 1)).toNat

/-- The nonnegative cosine-moment word represents `cosMomentFixed` with bias `2^(w+1)`. -/
theorem biasedCosMoment_eq (w : ℕ) (F : ℤ) :
    (biasedCosMoment w F : ℤ) = cosMomentFixed w F + 2 ^ (w + 1) := by
  unfold biasedCosMoment
  have := (cosMomentFixed_mem w F).1
  omega

/-- The biased cosine-moment word is at most `2^(w+2)`. -/
theorem biasedCosMoment_le (w : ℕ) (F : ℤ) : biasedCosMoment w F ≤ 2 ^ (w + 2) := by
  have h := biasedCosMoment_eq w F
  have := (cosMomentFixed_mem w F).2
  have h2 : (2 : ℤ) ^ (w + 2) = 2 * 2 ^ (w + 1) := by ring
  have : (biasedCosMoment w F : ℤ) ≤ 2 ^ (w + 2) := by linarith
  exact_mod_cast this

/-- The row of biased moments at the sum frequencies `2 t + d`. -/
def plusMomentRow (w : ℕ) (d : ℤ) (t : ℕ) : ℕ := biasedCosMoment w (2 * t + d)

/-- The row of biased moments at the difference frequencies `2 (u - (L - 1)) + d`. -/
def minusMomentRow (w : ℕ) (d : ℤ) (L u : ℕ) : ℕ :=
  biasedCosMoment w (2 * ((u : ℤ) - (L - 1)) + d)

/-- The product of the weights with a reversed moment row. -/
def runProduct (Wd N L : ℕ) (wt row : ℕ → ℕ) : ℕ :=
  packSlots Wd N wt * packSlots Wd (N + L) (fun j ↦ row (N + L - 1 - j))

/-- `∑ₖ wₖ μ(2 (k + n) + d)` from slot `N + L - 1 - n` of one product. -/
def runPlus (w Wd N L : ℕ) (wt : ℕ → ℕ) (d : ℤ) (n : ℕ) : ℤ :=
  (slot Wd (N + L - 1 - n) (runProduct Wd N L wt (plusMomentRow w d)) : ℤ) -
    2 ^ (w + 1) * scaledWeight N wt

/-- `∑ₖ wₖ μ(2 (k - n) + d)` from slot `N + L - 1 - (L - 1 - n)` of one product. -/
def runMinus (w Wd N L : ℕ) (wt : ℕ → ℕ) (d : ℤ) (n : ℕ) : ℤ :=
  (slot Wd (N + L - 1 - (L - 1 - n)) (runProduct Wd N L wt (minusMomentRow w d L)) : ℤ) -
    2 ^ (w + 1) * scaledWeight N wt

/-- With the convolution fit bound, the reversed product slot recovers the weighted length-`N`
window sum at offset `n`. -/
theorem slot_runProduct {w Wd N L : ℕ} {wt row : ℕ → ℕ} (hrow : ∀ t, row t ≤ 2 ^ (w + 2))
    (hW : scaledWeight N wt * 2 ^ (w + 2) < 2 ^ Wd) {n : ℕ} (hn : n < L) :
    slot Wd (N + L - 1 - n) (runProduct Wd N L wt row) = ∑ k ∈ range N, wt k * row (k + n) := by
  unfold runProduct
  rw [slot_packSlots_mul (fun q _ ↦ (packedConvolution_le _ _ _ _ _ (fun j ↦ hrow _) q).trans_lt
    hW) (by omega)]
  exact packedConvolution_reverse_right_eq N (N + L) wt row (by omega)

/-- The packed plus-frequency run equals the sum of fixed-point cosine moments at frequencies
`2(k+n) + d`. -/
theorem runPlus_eq {w Wd N L : ℕ} {wt : ℕ → ℕ} (d : ℤ)
    (hW : scaledWeight N wt * 2 ^ (w + 2) < 2 ^ Wd) {n : ℕ} (hn : n < L) :
    runPlus w Wd N L wt d n =
      ∑ k ∈ range N, (wt k : ℤ) * cosMomentFixed w (2 * ((k + n : ℕ) : ℤ) + d) := by
  unfold runPlus
  rw [slot_runProduct (row := plusMomentRow w d) (fun t ↦ biasedCosMoment_le w _) hW hn,
    scaledWeight]
  push_cast
  simp only [plusMomentRow, biasedCosMoment_eq, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  push_cast
  ring

/-- The packed minus-frequency run equals the sum of fixed-point cosine moments at signed
frequencies `2(k-n) + d`. -/
theorem runMinus_eq {w Wd N L : ℕ} {wt : ℕ → ℕ} (d : ℤ)
    (hW : scaledWeight N wt * 2 ^ (w + 2) < 2 ^ Wd) {n : ℕ} (hn : n < L) :
    runMinus w Wd N L wt d n =
      ∑ k ∈ range N, (wt k : ℤ) * cosMomentFixed w (2 * ((k : ℤ) - n) + d) := by
  unfold runMinus
  rw [slot_runProduct (row := minusMomentRow w d L) (fun t ↦ biasedCosMoment_le w _) hW
    (show L - 1 - n < L by omega), scaledWeight]
  push_cast
  simp only [minusMomentRow, biasedCosMoment_eq, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  have e : (((k + (L - 1 - n) : ℕ) : ℤ) - ((L : ℤ) - 1)) = (k : ℤ) - n := by omega
  rw [e]
  ring

/-- The frequency offset of the angular mode of each stored entry. -/
def modeOffset (slot : Fin 6) : ℤ := ![0, 2, 1, 0, 2, 0] slot

/-- Whether the angular mode of each stored entry is a sine. -/
def modeIsSin (slot : Fin 6) : Bool := ![false, true, true, false, true, false] slot

/-- Each compensation angular mode term has coefficient one, frequency `2n + modeOffset` and its
slot-specific sine/cosine kind. -/
theorem compensationModeTerm_eq (slot : Fin 6) (n : ℕ) :
    compensationModeTerm slot n = ⟨1, 2 * n + modeOffset slot, modeIsSin slot⟩ := by
  fin_cases slot <;> simp [compensationModeTerm, modeOffset, modeIsSin]

/-- The packed form of `scaledRatFixed` for a run with frequencies `2 k + c`. -/
def scaledRatPacked (w Wd N L : ℕ) (wt : ℕ → ℕ) (c : ℤ) (s : Bool) (slot : Fin 6) (n : ℕ) :
    ℤ :=
  match s, modeIsSin slot with
  | false, false => runMinus w Wd N L wt (c - modeOffset slot) n +
      runPlus w Wd N L wt (c + modeOffset slot) n
  | true, true => runMinus w Wd N L wt (c - modeOffset slot) n -
      runPlus w Wd N L wt (c + modeOffset slot) n
  | _, _ => 0

/-- For a frequency progression of step two, the packed rational-moment program agrees with the
termwise fixed-point program under the slot-fit bound. -/
theorem scaledRatPacked_eq {w Wd N L : ℕ} {wt : ℕ → ℕ} {f : ℕ → ℤ} (hf : ∀ k, f k = 2 * k + f 0)
    (s : Bool) (slot : Fin 6) (hW : scaledWeight N wt * 2 ^ (w + 2) < 2 ^ Wd) {n : ℕ}
    (hn : n < L) :
    scaledRatPacked w Wd N L wt (f 0) s slot n =
      scaledRatFixed w N wt f s (compensationModeTerm slot n) := by
  rw [compensationModeTerm_eq, scaledRatFixed]
  have hm (k : ℕ) :
      f k - (2 * n + modeOffset slot) = 2 * ((k : ℤ) - n) + (f 0 - modeOffset slot) := by
    rw [hf k]; ring
  have hp (k : ℕ) : f k + (2 * n + modeOffset slot) =
      2 * ((k + n : ℕ) : ℤ) + (f 0 + modeOffset slot) := by
    rw [hf k]; push_cast; ring
  unfold scaledRatPacked
  dsimp only
  generalize modeIsSin slot = s'
  cases s <;> cases s' <;>
    simp only [pairRatFixed, hm, hp, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib,
      mul_zero, sum_const_zero, runMinus_eq _ hW hn, runPlus_eq _ hW hn]

/-- The product-to-sum plus frequencies form an arithmetic progression of step two. -/
theorem plusFreq_spec (a b k : ℕ) : plusFreq a b k = 2 * k + plusFreq a b 0 := by
  unfold plusFreq
  push_cast
  ring

/-- The reindexed product-to-sum minus frequencies form an arithmetic progression of step two. -/
theorem minusFreq_spec (J' a b k : ℕ) : minusFreq J' a b k = 2 * k + minusFreq J' a b 0 := by
  unfold minusFreq
  push_cast
  ring

/-- `angularMomentRat` with every run evaluated by two packed products. -/
def angularMomentRatPacked (w Wd L : ℕ) (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ)
    (i j : Fin 3) (n : ℕ) : ℤ :=
  collectedAngularSum Neg.neg
    (fun J J' u v f s ↦ scaledRatPacked w Wd (J + J') L (packedConvolution J J' u v) (f 0) s
      (compensationSlot i j) n) k l k' l' i j

/-- The packed angular rational-moment program equals the specified moment for each active
compensation mode when its weighted digits fit. -/
theorem angularMomentRatPacked_eq {w Wd L : ℕ} (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ)
    (i j : Fin 3) (hW : angularMomentWeight k l k' l' i j * 2 ^ (w + 2) < 2 ^ Wd) {n : ℕ}
    (hn : n < L) :
    angularMomentRatPacked w Wd L k l k' l' i j n = angularMomentRat w k l k' l' i j n := by
  have hw₁ {x y : ℕ} (h : (x + y) * 2 ^ (w + 2) < 2 ^ Wd) : x * 2 ^ (w + 2) < 2 ^ Wd :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) h
  have hw₂ {x y : ℕ} (h : (x + y) * 2 ^ (w + 2) < 2 ^ Wd) : y * 2 ^ (w + 2) < 2 ^ Wd :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) h
  rcases angularFactorKind_cases k i with h₁ | h₁ | h₁ <;>
    rcases angularFactorKind_cases k' j with h₂ | h₂ | h₂ <;>
    simp only [angularMomentWeight, collectedAngularSum, h₁, h₂, id] at hW <;>
    simp only [angularMomentRatPacked, angularMomentRat, collectedAngularSum, h₁, h₂] <;>
    first
    | rw [scaledRatPacked_eq (plusFreq_spec _ _) _ _ (hw₁ hW) hn,
        scaledRatPacked_eq (minusFreq_spec _ _ _) _ _ (hw₂ hW) hn]
    | rw [scaledRatPacked_eq (minusFreq_spec _ _ _) _ _ (hw₁ hW) hn,
        scaledRatPacked_eq (plusFreq_spec _ _) _ _ (hw₂ hW) hn]

/-! ### The form evaluated in the kernel

The run weights `packedConvolution J J' u v` are never formed: their packed row is the product of
the packed factors (`packSlots_mul_packSlots`), and their sum is the product of the sums of the
factors (`sum_packedConvolution`). -/

/-- `runProduct` of the weights `packedConvolution J J' u v`, from the packed factors. -/
def runProductFast (Wd J J' L : ℕ) (u v row : ℕ → ℕ) : ℕ :=
  packSlots Wd J u * packSlots Wd J' v *
    packSlots Wd (J + J' + L) (fun j ↦ row (J + J' + L - 1 - j))

/-- Factoring the coefficient convolution gives exactly the fast packed window-product program. -/
theorem runProduct_conv (Wd J J' L : ℕ) (u v row : ℕ → ℕ) :
    runProduct Wd (J + J') L (packedConvolution J J' u v) row =
      runProductFast Wd J J' L u v row := by
  unfold runProduct runProductFast
  rw [packSlots_mul_packSlots Wd J J' u v]

/-- The weight sum `(∑ u) (∑ v)` of a run. -/
def weightFast (J J' : ℕ) (u v : ℕ → ℕ) : ℕ := natSum J u * natSum J' v

/-- The coefficient weight of a convolution equals the factored fast weight program. -/
theorem scaledWeight_conv (J J' : ℕ) (u v : ℕ → ℕ) :
    scaledWeight (J + J') (packedConvolution J J' u v) = weightFast J J' u v := by
  rw [scaledWeight, sum_packedConvolution, weightFast, natSum_eq_sum, natSum_eq_sum]

/-- `runPlus` from the packed factors. -/
def runPlusFast (w Wd J J' L : ℕ) (u v : ℕ → ℕ) (d : ℤ) (n : ℕ) : ℤ :=
  (slot Wd (J + J' + L - 1 - n) (runProductFast Wd J J' L u v (plusMomentRow w d)) : ℤ) -
    2 ^ (w + 1) * weightFast J J' u v

/-- `runMinus` from the packed factors. -/
def runMinusFast (w Wd J J' L : ℕ) (u v : ℕ → ℕ) (d : ℤ) (n : ℕ) : ℤ :=
  (slot Wd (J + J' + L - 1 - (L - 1 - n)) (runProductFast Wd J J' L u v (minusMomentRow w d L)) :
    ℤ) - 2 ^ (w + 1) * weightFast J J' u v

/-- `scaledRatPacked` from the packed factors. -/
def scaledRatFast (w Wd L J J' : ℕ) (u v : ℕ → ℕ) (c : ℤ) (s : Bool) (slot : Fin 6) (n : ℕ) :
    ℤ :=
  match s, modeIsSin slot with
  | false, false => runMinusFast w Wd J J' L u v (c - modeOffset slot) n +
      runPlusFast w Wd J J' L u v (c + modeOffset slot) n
  | true, true => runMinusFast w Wd J J' L u v (c - modeOffset slot) n -
      runPlusFast w Wd J J' L u v (c + modeOffset slot) n
  | _, _ => 0

/-- The factored fast rational-moment program equals the packed program using the explicit
coefficient convolution. -/
theorem scaledRatFast_eq (w Wd L J J' : ℕ) (u v : ℕ → ℕ) (c : ℤ) (s : Bool) (slot : Fin 6)
    (n : ℕ) : scaledRatFast w Wd L J J' u v c s slot n =
      scaledRatPacked w Wd (J + J') L (packedConvolution J J' u v) c s slot n := by
  have hp (d : ℤ) : runPlusFast w Wd J J' L u v d n =
      runPlus w Wd (J + J') L (packedConvolution J J' u v) d n := by
    unfold runPlusFast runPlus
    rw [runProduct_conv, scaledWeight_conv]
  have hm (d : ℤ) : runMinusFast w Wd J J' L u v d n =
      runMinus w Wd (J + J') L (packedConvolution J J' u v) d n := by
    unfold runMinusFast runMinus
    rw [runProduct_conv, scaledWeight_conv]
  unfold scaledRatFast scaledRatPacked
  simp only [hp, hm]

/-- `angularMomentRat` from the packed angular coefficient rows: per run, three packed rows,
two products and one slot per angular mode. -/
def angularMomentRatFast (w Wd L : ℕ) (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ)
    (i j : Fin 3) (n : ℕ) : ℤ :=
  collectedAngularSum Neg.neg
    (fun J J' u v f s ↦ scaledRatFast w Wd L J J' u v (f 0) s (compensationSlot i j) n)
    k l k' l' i j

/-- Under the weighted slot-fit bound, the fast angular rational-moment program equals its
specification at every active mode index. -/
theorem angularMomentRatFast_eq {w Wd L : ℕ} (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ)
    (i j : Fin 3) (hW : angularMomentWeight k l k' l' i j * 2 ^ (w + 2) < 2 ^ Wd) {n : ℕ}
    (hn : n < L) :
    angularMomentRatFast w Wd L k l k' l' i j n = angularMomentRat w k l k' l' i j n := by
  rw [← angularMomentRatPacked_eq k l k' l' i j hW hn]
  unfold angularMomentRatFast angularMomentRatPacked
  simp only [scaledRatFast_eq]

end NavierStokes.Nonuniqueness.Ball
