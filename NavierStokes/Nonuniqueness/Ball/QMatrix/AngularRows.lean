/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QMatrix.PairNodes
public import CAS.Numerics.PairPolynomial

/-!
# The angular values of a block pair in natural-number arithmetic

`angularModeFixed` is the rounded sum of signed run values. Here every run value is a pair of
natural numbers, its positive and negative part (`ratRunPair`, `piRunPair`; pairs add
componentwise and negate by swapping), so that the angular value plus `2 ^ 63` is one natural
division (`angularModeNat`); the run values read slots of the products of packed rows, and the
`π` parts read at most two weights at offsets fixed by the run (`pickDown`, `pickUp`). For values
below `2 ^ 63` in absolute value, `angularModeNat` is `angularModeFixed + 2 ^ 63`
(`angularModeNat_eq`), and `angularModeRowNat` packs them like `angularModeRow`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open Finset CAS.Numerics PDE.Fluid.Stokes.Ball PDE.Analysis

/-- The value of a componentwise sum is the sum of the represented integers. -/
theorem pairValue_add (x y : ℕ × ℕ) : pairValue (x + y) = pairValue x + pairValue y := by
  simp only [pairValue, Prod.fst_add, Prod.snd_add]; push_cast; ring

/-- Swapping the two natural components negates the represented integer. -/
theorem pairValue_swap (x : ℕ × ℕ) : pairValue x.swap = -pairValue x := by
  simp only [pairValue, Prod.fst_swap, Prod.snd_swap]; ring

/-- The zero pair represents the zero integer. -/
theorem pairValue_zero : pairValue (0 : ℕ × ℕ) = 0 := by simp [pairValue]

/-- `collectedAngularSum` commutes with the value of pairs. -/
theorem pairValue_collectedAngularSum (P : ℕ → ℕ → (ℕ → ℕ) → (ℕ → ℕ) → (ℕ → ℤ) → Bool → ℕ × ℕ)
    (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) :
    pairValue (collectedAngularSum Prod.swap P k l k' l' i j) =
      collectedAngularSum Neg.neg (fun J J' u v f s ↦ pairValue (P J J' u v f s))
        k l k' l' i j := by
  rcases angularFactorKind_cases k i with h₁ | h₁ | h₁ <;>
    rcases angularFactorKind_cases k' j with h₂ | h₂ | h₂ <;>
    simp only [collectedAngularSum, h₁, h₂, pairValue_add, pairValue_swap, pairValue_zero]

/-! ### Moment rows as windows of one table

The reversed moment rows of all runs are windows of one table of the biased moments at the even
frequencies, reversed (`momentTableRev`), or constant rows for odd frequencies. -/

/-- The biased moments `biasedCosMoment w (2 (511 - t))`, `t < 1024`, in `500`-bit slots. -/
def momentTableRev (w : ℕ) : ℕ := packSlots 500 1024 fun t ↦ biasedCosMoment w (2 * (511 - (t : ℤ)))

/-- Slots `s₀, …, s₀ + M - 1` of `momentTableRev w`. -/
def momentWindow (w s₀ M : ℕ) : ℕ :=
  momentTableRev w / 2 ^ (500 * s₀) % 2 ^ (500 * M)

set_option exponentiation.threshold 600 in
/-- A cosine moment with its signed bias fits a 500-bit digit when the working precision leaves at
least three bits below that width. -/
theorem biasedCosMoment_lt {w : ℕ} (hw : w + 2 < 500) (F : ℤ) : biasedCosMoment w F < 2 ^ 500 :=
  (biasedCosMoment_le w F).trans_lt (Nat.pow_lt_pow_right (by norm_num) hw)

/-- Odd-frequency cosine moments vanish, so their biased representation is the constant `2^(w+1)`,
independent of the frequency magnitude. -/
theorem biasedCosMoment_odd (w : ℕ) {F : ℤ} (hF : F % 2 ≠ 0) :
    biasedCosMoment w F = 2 ^ (w + 1) := by
  have h := biasedCosMoment_eq w F
  have hc : cosMomentFixed w F = 0 := by
    unfold cosMomentFixed
    have h0 : F ≠ 0 := by rintro rfl; simp at hF
    have h1 : F.natAbs % 2 = 1 := by omega
    simp [h0, h1]
  rw [hc, zero_add] at h
  exact_mod_cast h

/-- A window wholly inside the 1,024-entry reversed moment table recovers the corresponding 500-bit
biased even-frequency moments, including an empty window. -/
theorem momentWindow_eq {w : ℕ} (hw : w + 2 < 500) {s₀ M : ℕ} (h : s₀ + M ≤ 1024) :
    momentWindow w s₀ M =
      packSlots 500 M fun j ↦ biasedCosMoment w (2 * (511 - ((s₀ + j : ℕ) : ℤ))) := by
  have hlt : momentWindow w s₀ M < 2 ^ (500 * M) := Nat.mod_lt _ (by positivity)
  rw [← packSlots_slot hlt]
  unfold packSlots
  rw [natSum_eq_sum, natSum_eq_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  congr 1
  change slot 500 j (momentWindow w s₀ M) = _
  unfold momentWindow
  rw [slot_mod_two_pow hj, slot_div_two_pow, momentTableRev,
    slot_packed_eq (fun t _ ↦ biasedCosMoment_lt hw _), add_comm j s₀]
  simp only [show s₀ + j < 1024 by omega, ↓reduceIte]

/-- The reversed row `j ↦ plusMomentRow w d (M - 1 - j)`, from the table when possible. -/
def plusRowRev (w : ℕ) (d : ℤ) (M : ℕ) : ℕ :=
  if d % 2 = 0 ∧ 0 ≤ 512 - (M : ℤ) - d / 2 ∧ 512 - d / 2 ≤ 1024 then
    momentWindow w (512 - (M : ℤ) - d / 2).toNat M
  else if d % 2 ≠ 0 then constSlots 500 M (2 ^ (w + 1))
  else packSlots 500 M fun j ↦ plusMomentRow w d (M - 1 - j)

/-- The reversed row `j ↦ minusMomentRow w d L (M - 1 - j)`, from the table when possible. -/
def minusRowRev (w : ℕ) (d : ℤ) (L M : ℕ) : ℕ :=
  if d % 2 = 0 ∧ 0 ≤ 511 - (M : ℤ) + L - d / 2 ∧ 511 + (L : ℤ) - d / 2 ≤ 1024 then
    momentWindow w (511 - (M : ℤ) + L - d / 2).toNat M
  else if d % 2 ≠ 0 then constSlots 500 M (2 ^ (w + 1))
  else packSlots 500 M fun j ↦ minusMomentRow w d L (M - 1 - j)

/-- The cached reversed sum-frequency row agrees with direct packing whenever the moment precision
fits: table windows, constant odd-frequency rows and out-of-table fallbacks all have the same
coefficients. -/
theorem plusRowRev_eq {w : ℕ} (hw : w + 2 < 500) (d : ℤ) (M : ℕ) :
    plusRowRev w d M = packSlots 500 M fun j ↦ plusMomentRow w d (M - 1 - j) := by
  unfold plusRowRev
  split_ifs with h₁ h₂
  · rw [momentWindow_eq hw (by omega)]
    rw [packSlots_eq_sum, packSlots_eq_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    unfold plusMomentRow
    congr 2
    push_cast
    omega
  · rw [constSlots_eq (by norm_num), packSlots_eq_sum, packSlots_eq_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    unfold plusMomentRow
    rw [biasedCosMoment_odd w (by omega)]
  · rfl

/-- The cached reversed difference-frequency row agrees with direct packing, including its parity
and out-of-table branches, when the moment precision fits 500 bits. -/
theorem minusRowRev_eq {w : ℕ} (hw : w + 2 < 500) (d : ℤ) (L M : ℕ) :
    minusRowRev w d L M = packSlots 500 M fun j ↦ minusMomentRow w d L (M - 1 - j) := by
  unfold minusRowRev
  split_ifs with h₁ h₂
  · rw [momentWindow_eq hw (by omega)]
    rw [packSlots_eq_sum, packSlots_eq_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    unfold minusMomentRow
    congr 2
    push_cast
    omega
  · rw [constSlots_eq (by norm_num), packSlots_eq_sum, packSlots_eq_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    unfold minusMomentRow
    rw [biasedCosMoment_odd w (by omega)]
  · rfl

/-- The product of the packed factors of the run weights with a reversed moment row. -/
def runProductRev (J J' : ℕ) (u v : ℕ → ℕ) (rowRev : ℕ) : ℕ :=
  Nat.mul (Nat.mul (packSlots 500 J u) (packSlots 500 J' v)) rowRev

/-- The sum-frequency product can be computed from the cached reversed moment row without changing
its natural polynomial product; no coefficient carry bound is asserted here. -/
theorem runProductFast_plus {w : ℕ} (hw : w + 2 < 500) (J J' L : ℕ) (u v : ℕ → ℕ) (d : ℤ) :
    runProductFast 500 J J' L u v (plusMomentRow w d) =
      runProductRev J J' u v (plusRowRev w d (J + J' + L)) := by
  rw [runProductRev, plusRowRev_eq hw, runProductFast]
  rfl

/-- The difference-frequency product can be computed from the cached reversed moment row without
changing its natural polynomial product, for arbitrary factor lengths. -/
theorem runProductFast_minus {w : ℕ} (hw : w + 2 < 500) (J J' L : ℕ) (u v : ℕ → ℕ) (d : ℤ) :
    runProductFast 500 J J' L u v (minusMomentRow w d L) =
      runProductRev J J' u v (minusRowRev w d L (J + J' + L)) := by
  rw [runProductRev, minusRowRev_eq hw, runProductFast]
  rfl

/-- The rational part of a run against the angular mode `n` of `slot`, as a pair. -/
def ratRunPair (w L J J' : ℕ) (u v : ℕ → ℕ) (c : ℤ) (s : Bool) (slot : Fin 6) (n : ℕ) :
    ℕ × ℕ :=
  match s, modeIsSin slot with
  | false, false =>
    (Nat.add
      (CAS.Numerics.slot 500 (J + J' + L - 1 - (L - 1 - n))
        (runProductRev J J' u v (minusRowRev w (c - modeOffset slot) L (J + J' + L))))
      (CAS.Numerics.slot 500 (J + J' + L - 1 - n)
        (runProductRev J J' u v (plusRowRev w (c + modeOffset slot) (J + J' + L)))),
      Nat.mul 2 (Nat.mul (2 ^ (w + 1)) (weightFast J J' u v)))
  | true, true =>
    (Nat.add
      (CAS.Numerics.slot 500 (J + J' + L - 1 - (L - 1 - n))
        (runProductRev J J' u v (minusRowRev w (c - modeOffset slot) L (J + J' + L))))
      (Nat.mul (2 ^ (w + 1)) (weightFast J J' u v)),
      Nat.add
      (CAS.Numerics.slot 500 (J + J' + L - 1 - n)
        (runProductRev J J' u v (plusRowRev w (c + modeOffset slot) (J + J' + L))))
      (Nat.mul (2 ^ (w + 1)) (weightFast J J' u v)))
  | _, _ => (0, 0)

/-- Subtracting the two natural components of the rational run representation recovers the signed
rational run value, including the bias correction and every cosine/sine case. -/
theorem pairValue_ratRunPair {w : ℕ} (hw : w + 2 < 500) (L J J' : ℕ) (u v : ℕ → ℕ) (c : ℤ)
    (s : Bool) (slot : Fin 6) (n : ℕ) : pairValue (ratRunPair w L J J' u v c s slot n) =
      scaledRatFast w 500 L J J' u v c s slot n := by
  unfold ratRunPair scaledRatFast runMinusFast runPlusFast
  rw [runProductFast_plus hw, runProductFast_minus hw]
  generalize modeIsSin slot = s'
  cases s <;> cases s' <;> simp only [pairValue, Nat.add_eq, Nat.mul_eq] <;> push_cast <;> ring

/-- `pickWeight N wt (D₀ - 2 n)` with the conditions on `D₀` taken once. -/
def pickDown (N : ℕ) (wt : ℕ → ℕ) (D₀ : ℤ) (n : ℕ) : ℕ :=
  if D₀ % 2 = 0 ∧ 0 ≤ D₀ then
    (if n ≤ (D₀ / 2).toNat ∧ (D₀ / 2).toNat - n < N then wt ((D₀ / 2).toNat - n) else 0)
  else 0

/-- `pickWeight N wt (D₀ + 2 n)` with the conditions on `D₀` taken once. -/
def pickUp (N : ℕ) (wt : ℕ → ℕ) (D₀ : ℤ) (n : ℕ) : ℕ :=
  if D₀ % 2 = 0 then
    (if 0 ≤ D₀ then (if (D₀ / 2).toNat + n < N then wt ((D₀ / 2).toNat + n) else 0)
      else (if (-D₀ / 2).toNat ≤ n ∧ n - (-D₀ / 2).toNat < N then wt (n - (-D₀ / 2).toNat)
        else 0))
  else 0

/-- The downward sparse lookup selects the weight at frequency `D₀-2*n`, returning zero for odd,
negative or out-of-support frequencies. -/
theorem pickDown_eq (N : ℕ) (wt : ℕ → ℕ) (D₀ : ℤ) (n : ℕ) :
    (pickDown N wt D₀ n : ℤ) = pickWeight N wt (D₀ - 2 * n) := by
  unfold pickDown pickWeight
  by_cases h : D₀ % 2 = 0 ∧ 0 ≤ D₀
  · simp only [h, and_self, ↓reduceIte]
    by_cases h2 : n ≤ (D₀ / 2).toNat ∧ (D₀ / 2).toNat - n < N
    · have h3 : 0 ≤ D₀ - 2 * n ∧ (D₀ - 2 * n) % 2 = 0 ∧ (D₀ - 2 * n) / 2 < N := by omega
      simp only [h2, h3, and_self, ↓reduceIte]
      congr 2
      omega
    · have h3 : ¬ (0 ≤ D₀ - 2 * n ∧ (D₀ - 2 * n) % 2 = 0 ∧ (D₀ - 2 * n) / 2 < N) := by omega
      simp only [h2, h3, ↓reduceIte, Nat.cast_zero]
  · have h3 : ¬ (0 ≤ D₀ - 2 * n ∧ (D₀ - 2 * n) % 2 = 0 ∧ (D₀ - 2 * n) / 2 < N) := by omega
    simp only [h, h3, ↓reduceIte, Nat.cast_zero]

/-- The upward sparse lookup selects the weight at frequency `D₀+2*n`, including negative starting
offsets that later enter the supported nonnegative even frequencies. -/
theorem pickUp_eq (N : ℕ) (wt : ℕ → ℕ) (D₀ : ℤ) (n : ℕ) :
    (pickUp N wt D₀ n : ℤ) = pickWeight N wt (D₀ + 2 * n) := by
  unfold pickUp pickWeight
  by_cases h : D₀ % 2 = 0
  · simp only [h, ↓reduceIte]
    by_cases h0 : 0 ≤ D₀
    · simp only [h0, ↓reduceIte]
      by_cases h2 : (D₀ / 2).toNat + n < N
      · have h3 : 0 ≤ D₀ + 2 * n ∧ (D₀ + 2 * n) % 2 = 0 ∧ (D₀ + 2 * n) / 2 < N := by omega
        simp only [h2, h3, and_self, ↓reduceIte]
        congr 2
        omega
      · have h3 : ¬ (0 ≤ D₀ + 2 * n ∧ (D₀ + 2 * n) % 2 = 0 ∧ (D₀ + 2 * n) / 2 < N) := by omega
        simp only [h2, h3, ↓reduceIte, Nat.cast_zero]
    · simp only [h0, ↓reduceIte]
      by_cases h2 : (-D₀ / 2).toNat ≤ n ∧ n - (-D₀ / 2).toNat < N
      · have h3 : 0 ≤ D₀ + 2 * n ∧ (D₀ + 2 * n) % 2 = 0 ∧ (D₀ + 2 * n) / 2 < N := by omega
        simp only [h2, h3, and_self, ↓reduceIte]
        congr 2
        omega
      · have h3 : ¬ (0 ≤ D₀ + 2 * n ∧ (D₀ + 2 * n) % 2 = 0 ∧ (D₀ + 2 * n) / 2 < N) := by omega
        simp only [h2, h3, ↓reduceIte, Nat.cast_zero]
  · have h3 : ¬ (0 ≤ D₀ + 2 * n ∧ (D₀ + 2 * n) % 2 = 0 ∧ (D₀ + 2 * n) / 2 < N) := by omega
    simp only [h, h3, ↓reduceIte, Nat.cast_zero]

/-- The `π` part of a run against the angular mode `n` of `slot`, as a pair. -/
def piRunPair (Wd J J' : ℕ) (u v : ℕ → ℕ) (c : ℤ) (s : Bool) (slot : Fin 6) (n : ℕ) :
    ℕ × ℕ :=
  match s, modeIsSin slot with
  | false, true =>
    (Nat.add (pickDown (J + J') (weightSlot Wd J J' u v) (1 - c - modeOffset slot) n)
        (pickUp (J + J') (weightSlot Wd J J' u v) (-1 - c + modeOffset slot) n),
      Nat.add (pickDown (J + J') (weightSlot Wd J J' u v) (-1 - c - modeOffset slot) n)
        (pickUp (J + J') (weightSlot Wd J J' u v) (1 - c + modeOffset slot) n))
  | true, false =>
    (Nat.add (pickDown (J + J') (weightSlot Wd J J' u v) (1 - c - modeOffset slot) n)
        (pickUp (J + J') (weightSlot Wd J J' u v) (1 - c + modeOffset slot) n),
      Nat.add (pickDown (J + J') (weightSlot Wd J J' u v) (-1 - c - modeOffset slot) n)
        (pickUp (J + J') (weightSlot Wd J J' u v) (-1 - c + modeOffset slot) n))
  | _, _ => (0, 0)

/-- The natural positive/negative sparse representation recovers the signed coefficient multiplying
π in a run, with the product-to-sum signs of its two types. -/
theorem pairValue_piRunPair (Wd J J' : ℕ) (u v : ℕ → ℕ) (c : ℤ) (s : Bool) (slot : Fin 6)
    (n : ℕ) : pairValue (piRunPair Wd J J' u v c s slot n) =
      scaledPiSparse (J + J') (weightSlot Wd J J' u v) c s slot n := by
  unfold piRunPair scaledPiSparse sinPiSum
  generalize modeIsSin slot = s'
  cases s <;> cases s' <;> simp only [pairValue, Nat.add_eq] <;> push_cast <;>
    simp only [pickDown_eq, pickUp_eq] <;> ring_nf

/-- The rational part of the angular value of mode `n`, as a pair. -/
def angularRatPair (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) (n : ℕ) :
    ℕ × ℕ :=
  collectedAngularSum Prod.swap
    (fun J J' u v f s ↦ ratRunPair 72 150 J J' u v (f 0) s (compensationSlot i j) n)
    k l k' l' i j

/-- The `π` part of the angular value of mode `n`, as a pair. -/
def angularPiPair (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) (n : ℕ) :
    ℕ × ℕ :=
  collectedAngularSum Prod.swap
    (fun J J' u v f s ↦ piRunPair 500 J J' u v (f 0) s (compensationSlot i j) n)
    k l k' l' i j

/-- The positive part of `angularMomentRatFast + piFixed 71 * angularMomentPiFast`. -/
def angularModePos (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) (n : ℕ) : ℕ :=
  Nat.add (angularRatPair k l k' l' i j n).1
    (Nat.mul (piFixed 71).toNat (angularPiPair k l k' l' i j n).1)

/-- The negative part of `angularMomentRatFast + piFixed 71 * angularMomentPiFast`. -/
def angularModeNeg (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) (n : ℕ) : ℕ :=
  Nat.add (angularRatPair k l k' l' i j n).2
    (Nat.mul (piFixed 71).toNat (angularPiPair k l k' l' i j n).2)

/-- The angular value of mode `n` plus `2 ^ 63`: one natural division. -/
def angularModeNat (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) (n : ℕ) : ℕ :=
  Nat.div
    (Nat.sub (Nat.add (Nat.add (angularModePos k l k' l' i j n) (2 ^ (19 + 2 * (l + l'))))
        (2 ^ (83 + 2 * (l + l'))))
      (angularModeNeg k l k' l' i j n))
    (2 ^ (20 + 2 * (l + l')))

/-- The angular value of mode `n` lies strictly between `-2 ^ 63` and `2 ^ 63 - 1`. -/
def angularModeNatCheck (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) (n : ℕ) :
    Bool :=
  Nat.blt (Nat.add (angularModeNeg k l k' l' i j n) (2 ^ (20 + 2 * (l + l'))))
      (Nat.add (Nat.add (angularModePos k l k' l' i j n) (2 ^ (19 + 2 * (l + l'))))
        (2 ^ (83 + 2 * (l + l')))) &&
    Nat.blt (angularModeNat k l k' l' i j n) (2 ^ 64 - 1)

private theorem piFixed_pos : 0 < piFixed 71 := by decide +kernel

/-- The signed angular value is obtained by rounding the difference of its natural positive and
negative parts by `20+2*(l+l')` bits. This identity holds before the signed-range guard is
applied. -/
theorem angularModeFixed_eq_pairs (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3)
    (n : ℕ) : angularModeFixed k l k' l' i j n = roundShift (20 + 2 * (l + l'))
      ((angularModePos k l k' l' i j n : ℤ) - angularModeNeg k l k' l' i j n) := by
  have hr : angularMomentRatFast 72 500 150 k l k' l' i j n =
      pairValue (angularRatPair k l k' l' i j n) := by
    rw [angularRatPair, pairValue_collectedAngularSum]
    unfold angularMomentRatFast
    simp only [pairValue_ratRunPair (by norm_num : 72 + 2 < 500)]
  have hp : angularMomentPiFast 500 k l k' l' i j n =
      pairValue (angularPiPair k l k' l' i j n) := by
    rw [angularPiPair, pairValue_collectedAngularSum]
    unfold angularMomentPiFast
    simp only [pairValue_piRunPair]
  have hpi : ((piFixed 71).toNat : ℤ) = piFixed 71 := Int.toNat_of_nonneg piFixed_pos.le
  unfold angularModeFixed angularModePos angularModeNeg
  rw [hr, hp]
  simp only [pairValue, Nat.add_eq, Nat.mul_eq]
  push_cast
  rw [hpi]
  ring_nf

/-- A passing check gives the angular value below `2 ^ 63` and `angularModeNat` equal to it plus
`2 ^ 63`. -/
theorem angularModeNat_eq {k : ModeKind} {l : ℕ} {k' : ModeKind} {l' : ℕ} {i j : Fin 3} {n : ℕ}
    (h : angularModeNatCheck k l k' l' i j n = true) :
    (angularModeFixed k l k' l' i j n).natAbs < 2 ^ 63 ∧
      angularModeNat k l k' l' i j n = (angularModeFixed k l k' l' i j n + 2 ^ 63).toNat := by
  have hval := angularModeFixed_eq_pairs k l k' l' i j n
  unfold angularModeNatCheck at h
  have hN : angularModeNat k l k' l' i j n = (angularModePos k l k' l' i j n +
      2 ^ (19 + 2 * (l + l')) + 2 ^ (83 + 2 * (l + l')) - angularModeNeg k l k' l' i j n) /
        2 ^ (20 + 2 * (l + l')) := rfl
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.add_eq] at h
  obtain ⟨h₁, h₂⟩ := h
  generalize angularModePos k l k' l' i j n = P at h₁ h₂ hN hval
  generalize angularModeNeg k l k' l' i j n = Q at h₁ h₂ hN hval
  generalize hgdef : 20 + 2 * (l + l') = g at h₁ hN hval
  have hg1 : 19 + 2 * (l + l') = g - 1 := by omega
  have hg2 : 83 + 2 * (l + l') = 63 + g := by omega
  rw [hg1, hg2] at h₁ hN
  have hpow : (2 : ℕ) ^ g = 2 * 2 ^ (g - 1) := by rw [← pow_succ']; congr 1; omega
  rw [pow_add] at h₁ hN
  generalize hG : (2 : ℕ) ^ g = G at h₁ hN hpow
  generalize hG1 : (2 : ℕ) ^ (g - 1) = G1 at h₁ hN hpow
  have hGpos : 0 < G := by rw [← hG]; positivity
  rw [hval]
  unfold roundShift
  rw [hG1, hG]
  set X : ℤ := (P : ℤ) - Q + (G1 : ℤ) with hX
  have hsub : ((P + G1 + 2 ^ 63 * G - Q : ℕ) : ℤ) = X + 2 ^ 63 * G := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hdivN : (((P + G1 + 2 ^ 63 * G - Q) / G : ℕ) : ℤ) = X / G + 2 ^ 63 := by
    have hG0 : (G : ℤ) ≠ 0 := by exact_mod_cast hGpos.ne'
    rw [Int.natCast_ediv, hsub, mul_comm, Int.add_mul_ediv_left _ _ hG0]
  have hGz : (0 : ℤ) < G := by exact_mod_cast hGpos
  have hlo : -2 ^ 63 < X / G := by
    have h1 : (G : ℤ) - 2 ^ 63 * G < X := by
      have : ((Q + G : ℕ) : ℤ) < ((P + G1 + 2 ^ 63 * G : ℕ) : ℤ) := by exact_mod_cast h₁
      push_cast at this
      linarith
    have h3 := Int.lt_ediv_add_one_mul_self X hGz
    by_contra hc
    push Not at hc
    have : (X / G + 1) * G ≤ (1 - 2 ^ 63) * G := by
      apply mul_le_mul_of_nonneg_right (by linarith) hGz.le
    nlinarith
  have hhi : X / G < 2 ^ 63 := by
    have : (((P + G1 + 2 ^ 63 * G - Q) / G : ℕ) : ℤ) < 2 ^ 64 - 1 := by
      rw [hN] at h₂
      have : (P + G1 + 2 ^ 63 * G - Q) / G < 2 ^ 64 - 1 := h₂
      have h4 : (((P + G1 + 2 ^ 63 * G - Q) / G : ℕ) : ℤ) < ((2 ^ 64 - 1 : ℕ) : ℤ) := by
        exact_mod_cast this
      simpa using h4
    rw [hdivN] at this
    linarith
  refine ⟨by omega, ?_⟩
  rw [hN]
  rw [← hdivN, Int.toNat_natCast]

/-- The `150` angular values plus `2 ^ 63`, reversed, in `136`-bit slots, from `angularModeNat`. -/
def angularModeRowNat (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) : ℕ :=
  packSlots 136 150 fun q ↦ angularModeNat k l k' l' i j (149 - q)

/-- All `150` checks of a block pair and frame slot pair. -/
def angularRowCheck (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) : Bool :=
  natAll 150 fun n ↦ angularModeNatCheck k l k' l' i j n

/-- When all 150 angular checks pass, natural arithmetic packs exactly the original signed angular
row, in reversed frequency order and with its 64-bit bias. -/
theorem angularModeRowNat_eq {k : ModeKind} {l : ℕ} {k' : ModeKind} {l' : ℕ} {i j : Fin 3}
    (h : angularRowCheck k l k' l' i j = true) :
    angularModeRowNat k l k' l' i j = angularModeRow k l k' l' i j := by
  unfold angularModeRowNat angularModeRow
  rw [packSlots_eq_sum, packSlots_eq_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [Finset.mem_range] at hq
  rw [(angularModeNat_eq (natAll_eq_true.mp h (149 - q) (by omega))).2]

/-! ### Evaluation with shared run data

The products of a run do not depend on the angular mode. `angRuns` lists the signed runs of a
block pair and frame slot pair with their products computed once (`AngRun`); `angularRowShared`
evaluates all `150` angular values from them and equals `angularModeRowNat`
(`angularRowShared_eq`). -/

/-- The table of `momentTableRev 72` as a constant. -/
def momentTable72 : ℕ := momentTableRev 72

/-- `plusRowRev 72` reading the constant table. -/
def plusRowRev72 (d : ℤ) (M : ℕ) : ℕ :=
  if d % 2 = 0 ∧ 0 ≤ 512 - (M : ℤ) - d / 2 ∧ 512 - d / 2 ≤ 1024 then
    momentTable72 / 2 ^ (500 * (512 - (M : ℤ) - d / 2).toNat) % 2 ^ (500 * M)
  else if d % 2 ≠ 0 then constSlots 500 M (2 ^ (72 + 1))
  else packSlots 500 M fun j ↦ plusMomentRow 72 d (M - 1 - j)

/-- `minusRowRev 72` reading the constant table. -/
def minusRowRev72 (d : ℤ) (L M : ℕ) : ℕ :=
  if d % 2 = 0 ∧ 0 ≤ 511 - (M : ℤ) + L - d / 2 ∧ 511 + (L : ℤ) - d / 2 ≤ 1024 then
    momentTable72 / 2 ^ (500 * (511 - (M : ℤ) + L - d / 2).toNat) % 2 ^ (500 * M)
  else if d % 2 ≠ 0 then constSlots 500 M (2 ^ (72 + 1))
  else packSlots 500 M fun j ↦ minusMomentRow 72 d L (M - 1 - j)

/-- Using the constant 72-bit moment table gives exactly the same reversed sum-frequency row as the
general table construction. -/
theorem plusRowRev72_eq (d : ℤ) (M : ℕ) : plusRowRev72 d M = plusRowRev 72 d M := rfl

/-- Using the constant 72-bit moment table gives exactly the same reversed difference-frequency row
as the general table construction. -/
theorem minusRowRev72_eq (d : ℤ) (L M : ℕ) : minusRowRev72 d L M = minusRowRev 72 d L M := rfl

/-- The data of one run of a block pair: its sign, length, the two products with the reversed
moment rows, the bias of the moments times the weight sum, the packed weights and the frequency
offset and kind of the run. -/
structure AngRun where
  /-- The sign of the run: `true` if it is added, `false` if it is subtracted. -/
  sign : Bool
  /-- The length `N = J + J'` of the run. -/
  N : ℕ
  /-- The product of the packed run weights with the reversed minus moment row. -/
  pm : ℕ
  /-- The product of the packed run weights with the reversed plus moment row. -/
  pp : ℕ
  /-- The bias `2 ^ (72 + 1)` of the moments times the weight sum of the run. -/
  bw : ℕ
  /-- The packed weights of the run, the product of its two packed factors. -/
  wts : ℕ
  /-- The frequency offset of the run (`f 0` in `angRun`). -/
  c : ℤ
  /-- The kind of the run: `true` when exactly one of its factors comes from `angularSinCoeff`. -/
  s : Bool

/-- The run data of the run with weights `packedConvolution J J' u v`. -/
def angRun (sign : Bool) (slot : Fin 6) (J J' : ℕ) (u v : ℕ → ℕ) (f : ℕ → ℤ) (s : Bool) :
    AngRun :=
  ⟨sign, J + J',
    runProductRev J J' u v (minusRowRev72 (f 0 - modeOffset slot) 150 (J + J' + 150)),
    runProductRev J J' u v (plusRowRev72 (f 0 + modeOffset slot) (J + J' + 150)),
    Nat.mul (2 ^ (72 + 1)) (weightFast J J' u v),
    Nat.mul (packSlots 500 J u) (packSlots 500 J' v), f 0, s⟩

/-- The signed runs of a block pair and frame slot pair, in the order and with the signs of
`collectedAngularSum`. -/
def angRuns (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) : List AngRun :=
  match angularFactorKind k i, angularFactorKind k' j with
  | 0, 0 =>
    [angRun true (compensationSlot i j) (l / 2 + 1) (l' / 2 + 1) (angularCoeff l)
        (angularCoeff l') (plusFreq (l % 2) (l' % 2)) false,
      angRun true (compensationSlot i j) (l / 2 + 1) (l' / 2 + 1) (angularCoeff l)
        (reverseCoeffs (l' / 2 + 1) (angularCoeff l')) (minusFreq (l' / 2 + 1) (l % 2) (l' % 2))
        false]
  | 0, 1 =>
    [angRun false (compensationSlot i j) (l / 2 + 1) (l' / 2 + 1) (angularCoeff l)
        (angularSinCoeff l') (plusFreq (l % 2) (l' % 2)) true,
      angRun true (compensationSlot i j) (l / 2 + 1) (l' / 2 + 1) (angularCoeff l)
        (reverseCoeffs (l' / 2 + 1) (angularSinCoeff l')) (minusFreq (l' / 2 + 1) (l % 2) (l' % 2))
        true]
  | 1, 0 =>
    [angRun false (compensationSlot i j) (l' / 2 + 1) (l / 2 + 1) (angularCoeff l')
        (angularSinCoeff l) (plusFreq (l' % 2) (l % 2)) true,
      angRun true (compensationSlot i j) (l' / 2 + 1) (l / 2 + 1) (angularCoeff l')
        (reverseCoeffs (l / 2 + 1) (angularSinCoeff l)) (minusFreq (l / 2 + 1) (l' % 2) (l % 2))
        true]
  | 1, 1 =>
    [angRun true (compensationSlot i j) (l / 2 + 1) (l' / 2 + 1) (angularSinCoeff l)
        (reverseCoeffs (l' / 2 + 1) (angularSinCoeff l')) (minusFreq (l' / 2 + 1) (l % 2) (l' % 2))
        false,
      angRun false (compensationSlot i j) (l / 2 + 1) (l' / 2 + 1) (angularSinCoeff l)
        (angularSinCoeff l') (plusFreq (l % 2) (l' % 2)) false]
  | _, _ => []

/-- The rational part of a run against angular mode `n`, as a pair. -/
def runRat (slot : Fin 6) (r : AngRun) (n : ℕ) : ℕ × ℕ :=
  match r.s, modeIsSin slot with
  | false, false =>
    (Nat.add (CAS.Numerics.slot 500 (r.N + 150 - 1 - (150 - 1 - n)) r.pm)
      (CAS.Numerics.slot 500 (r.N + 150 - 1 - n) r.pp), Nat.mul 2 r.bw)
  | true, true =>
    (Nat.add (CAS.Numerics.slot 500 (r.N + 150 - 1 - (150 - 1 - n)) r.pm) r.bw,
      Nat.add (CAS.Numerics.slot 500 (r.N + 150 - 1 - n) r.pp) r.bw)
  | _, _ => (0, 0)

/-- The `π` part of a run against angular mode `n`, as a pair. -/
def runPi (slot : Fin 6) (r : AngRun) (n : ℕ) : ℕ × ℕ :=
  match r.s, modeIsSin slot with
  | false, true =>
    (Nat.add (pickDown r.N (fun k ↦ CAS.Numerics.slot 500 k r.wts)
          (1 - r.c - modeOffset slot) n)
        (pickUp r.N (fun k ↦ CAS.Numerics.slot 500 k r.wts)
          (-1 - r.c + modeOffset slot) n),
      Nat.add (pickDown r.N (fun k ↦ CAS.Numerics.slot 500 k r.wts)
          (-1 - r.c - modeOffset slot) n)
        (pickUp r.N (fun k ↦ CAS.Numerics.slot 500 k r.wts)
          (1 - r.c + modeOffset slot) n))
  | true, false =>
    (Nat.add (pickDown r.N (fun k ↦ CAS.Numerics.slot 500 k r.wts)
          (1 - r.c - modeOffset slot) n)
        (pickUp r.N (fun k ↦ CAS.Numerics.slot 500 k r.wts)
          (1 - r.c + modeOffset slot) n),
      Nat.add (pickDown r.N (fun k ↦ CAS.Numerics.slot 500 k r.wts)
          (-1 - r.c - modeOffset slot) n)
        (pickUp r.N (fun k ↦ CAS.Numerics.slot 500 k r.wts)
          (-1 - r.c + modeOffset slot) n))
  | _, _ => (0, 0)

/-- A pair with its sign applied. -/
def signedPair (b : Bool) (x : ℕ × ℕ) : ℕ × ℕ := if b then x else x.swap

/-- The sum of the signed parts of a list of at most two runs against angular mode `n`. -/
def runsSum (part : AngRun → ℕ → ℕ × ℕ) (rs : List AngRun) (n : ℕ) : ℕ × ℕ :=
  match rs with
  | [r₁, r₂] => signedPair r₁.sign (part r₁ n) + signedPair r₂.sign (part r₂ n)
  | _ => 0

/-- The angular value of mode `n` plus `2 ^ 63` from the runs. -/
def tValue (slot : Fin 6) (g : ℕ) (rs : List AngRun) (n : ℕ) : ℕ :=
  Nat.div
    (Nat.sub
      (Nat.add (Nat.add (Nat.add (runsSum (runRat slot) rs n).1
        (Nat.mul (piFixed 71).toNat (runsSum (runPi slot) rs n).1)) (2 ^ (g - 1))) (2 ^ (63 + g)))
      (Nat.add (runsSum (runRat slot) rs n).2
        (Nat.mul (piFixed 71).toNat (runsSum (runPi slot) rs n).2)))
    (2 ^ g)

/-- The `150` angular values plus `2 ^ 63`, reversed, in `136`-bit slots, from shared runs. -/
def angularRowShared (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) : ℕ :=
  let rs := angRuns k l k' l' i j
  packSlots 136 150 fun q ↦ tValue (compensationSlot i j) (20 + 2 * (l + l')) rs (149 - q)

/-- The checks of `angularRowCheck` from shared runs. -/
def angularRowSharedCheck (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) : Bool :=
  let rs := angRuns k l k' l' i j
  natAll 150 fun n ↦
    Nat.blt (Nat.add (Nat.add (runsSum (runRat (compensationSlot i j)) rs n).2
        (Nat.mul (piFixed 71).toNat (runsSum (runPi (compensationSlot i j)) rs n).2))
        (2 ^ (20 + 2 * (l + l'))))
      (Nat.add (Nat.add (Nat.add (runsSum (runRat (compensationSlot i j)) rs n).1
        (Nat.mul (piFixed 71).toNat (runsSum (runPi (compensationSlot i j)) rs n).1))
        (2 ^ (19 + 2 * (l + l')))) (2 ^ (83 + 2 * (l + l')))) &&
    Nat.blt (tValue (compensationSlot i j) (20 + 2 * (l + l')) rs n) (2 ^ 64 - 1)

/-- The signed sum of the shared rational run data is the collected angular rational pair, including
inactive frame components represented by the empty run list. -/
theorem runsSum_rat (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) (n : ℕ) :
    runsSum (runRat (compensationSlot i j)) (angRuns k l k' l' i j) n =
      angularRatPair k l k' l' i j n := by
  rcases angularFactorKind_cases k i with h₁ | h₁ | h₁ <;>
    rcases angularFactorKind_cases k' j with h₂ | h₂ | h₂ <;>
    simp only [angRuns, angularRatPair, collectedAngularSum, h₁, h₂, runsSum, signedPair] <;>
    rfl

/-- The signed sum of the shared sparse π-run data is the collected angular π-pair, including
inactive frame components. -/
theorem runsSum_pi (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) (n : ℕ) :
    runsSum (runPi (compensationSlot i j)) (angRuns k l k' l' i j) n =
      angularPiPair k l k' l' i j n := by
  rcases angularFactorKind_cases k i with h₁ | h₁ | h₁ <;>
    rcases angularFactorKind_cases k' j with h₂ | h₂ | h₂ <;>
    simp only [angRuns, angularPiPair, collectedAngularSum, h₁, h₂, runsSum, signedPair] <;>
    rfl

/-- Evaluating the shared runs at the degree-dependent shift gives the original biased natural
angular value, including its half-up rounding offset. -/
theorem tValue_eq (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) (n : ℕ) :
    tValue (compensationSlot i j) (20 + 2 * (l + l')) (angRuns k l k' l' i j) n =
      angularModeNat k l k' l' i j n := by
  unfold tValue angularModeNat angularModePos angularModeNeg
  rw [runsSum_rat, runsSum_pi, show 20 + 2 * (l + l') - 1 = 19 + 2 * (l + l') by omega,
    show 63 + (20 + 2 * (l + l')) = 83 + 2 * (l + l') by omega]

/-- Sharing the frequency-independent run products across all 150 output frequencies preserves the
entire reversed angular row. -/
theorem angularRowShared_eq (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) :
    angularRowShared k l k' l' i j = angularModeRowNat k l k' l' i j := by
  unfold angularRowShared angularModeRowNat
  simp only [tValue_eq]

/-- The shared-run checks are exactly the original 150 angular signed-range checks, so caching
products changes neither acceptance nor failure. -/
theorem angularRowSharedCheck_eq (k : ModeKind) (l : ℕ) (k' : ModeKind) (l' : ℕ) (i j : Fin 3) :
    angularRowSharedCheck k l k' l' i j = angularRowCheck k l k' l' i j := by
  unfold angularRowSharedCheck angularRowCheck angularModeNatCheck angularModePos angularModeNeg
  simp only [runsSum_rat, runsSum_pi, tValue_eq]

end NavierStokes.Nonuniqueness.Ball
