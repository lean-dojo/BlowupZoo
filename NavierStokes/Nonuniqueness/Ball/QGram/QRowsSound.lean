/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Kernel
public import NavierStokes.Nonuniqueness.Ball.QTables.GRowSound

/-!
# The compensation-entry rows of the Gram kernel

At a node `t = u π / (2 v)` the six rows `gramQRows (fun s rev ↦ qMatrix64 s rev) u v` are signed
packed rows of the explicit coefficients `qHat u v s` (`gramQRows_eq`).

* The rotation of the kernel is `rotationStep` (`rotStep_eq`), so slot `m` of `rhoPacked w` holds
  `cos ((2m + 1) t)` or `sin ((2m + 2) t)` from `rotationPower`, rounded to the grid `2 ^ (-48)`
  and biased by `2 ^ 127` (`rhoPacked_eq`, `rhoPacked_signed`).
* The coefficient matrix `qMatrix64 s rev` holds the grid numerators of the coefficients, rounded
  from `2 ^ (-128)` to `2 ^ (-64)`, at the slots `302 n + 300 - m` (`qMatrix64_eq`).
* One product with the radial values puts `∑ₘ ρₘ qₘₙ` at the slots `302 n + 300`. The mask keeps
  these slots, and the remainder modulo `2 ^ (128 · 300) - 1` moves slot `302 n + 300` to slot
  `2 n`: with `X = 2 ^ 128`, `X ^ (302 n + 300) = X ^ (2 n) (X ^ 300) ^ (n + 1)` and
  `X ^ 300 ≡ 1`, while every kept slot lies below `2 ^ 128` after biasing, so the folded sum is
  already reduced (`gFromMatrix_eq`).
* The doubled two-sided row puts coefficient `n` at the slots `300 + f` and `300 - f` of the
  frequency `f = 2 n + freqOffset s`, with the sign `-1` at `300 - f` for sine entries
  (`qTwoSidedZ_eq`).

The rows are symmetric for the cosine entries and antisymmetric for the sine entries under
`x ↦ 600 - x` (`qHat_reflect`), vanish past slot `600` (`qHat_eq_zero`) and have entries of
absolute value at most `2 ^ 65` without any guard (`abs_qHat_le`, `zFits_qHat`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics NavierStokes.SpectralProfile Finset

/-! ### Rounding -/

/-- A positive-bit signed shift has rounding error at most half an integer, including for negative
inputs. This is the error incurred when lowering a fixed-point precision by `g` bits. -/
theorem abs_zShift_sub_le (g : ℕ) (hg : 1 ≤ g) (c : ℤ) :
    |(zShift g c : ℝ) - c / 2 ^ g| ≤ 1 / 2 := by
  rw [zShift_eq_roundShift]
  exact abs_roundShift_sub_le g hg c

/-- An integer of absolute value at most `A 2 ^ g` rounds to at most `A + 1`. -/
theorem abs_zShift_le {g : ℕ} (hg : 1 ≤ g) {c A : ℤ} (h : |c| ≤ A * 2 ^ g) :
    |zShift g c| ≤ A + 1 := by
  have h1 := abs_zShift_sub_le g hg c
  have hpos : (0 : ℝ) < 2 ^ g := by positivity
  have h2 : |(c : ℝ) / 2 ^ g| ≤ A := by
    rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    exact_mod_cast h
  have h3 : |(zShift g c : ℝ)| ≤ A + 1 := by
    have := abs_sub_abs_le_abs_sub (zShift g c : ℝ) (c / 2 ^ g)
    linarith
  exact_mod_cast h3

/-! ### The radial modes -/

/-- The kernel rotation step uses the same signed rounding convention as `rotationStep`, so its
iterates can use the radial rotation error estimates. -/
theorem rotStep_eq (p : ℕ) (w z : ℤ × ℤ) : rotStep p w z = rotationStep p w z := by
  unfold rotStep rotationStep
  rw [zShift_eq_roundShift, zShift_eq_roundShift]
  rfl

/-- The rounded value of `cos ((2m + 1) t)` in `rhoPacked w`, on the grid `2 ^ (-48)`. -/
def rhoCos (w : ℤ × ℤ) (m : ℕ) : ℤ := zShift 24 (rotationPower 72 w (2 * m + 1)).1

/-- The rounded value of `sin ((2m + 2) t)` in `rhoPacked w`, on the grid `2 ^ (-48)`. -/
def rhoSin (w : ℤ × ℤ) (m : ℕ) : ℤ := zShift 24 (rotationPower 72 w (2 * m + 2)).2

/-- A loop `Nat.rec` follows an invariant that holds at `0` and is kept by every step. -/
theorem nat_rec_eq {α : Type*} (init : α) (step : ℕ → α → α) (inv : ℕ → α)
    (h0 : init = inv 0) (hs : ∀ k, step k (inv k) = inv (k + 1)) (k : ℕ) :
    Nat.rec (motive := fun _ ↦ α) init step k = inv k := by
  induction k with
  | zero => exact h0
  | succ k ih => exact (congrArg (step k) ih).trans (hs k)

/-- The primitive integer expression for a biased radial digit is exactly the natural coercion of `x
+ 2^127`; the equality does not require the biased value to be nonnegative. -/
theorem toNat_add_pow127 (x : ℤ) :
    Int.toNat (Int.add x (Int.ofNat (Nat.pow 2 127))) = (x + 2 ^ 127).toNat := by
  rw [Int.add_def, Int.ofNat_eq_natCast, Nat.pow_eq, Nat.cast_pow, Nat.cast_ofNat]

/-- **The radial rows.** The two components of `rhoPacked w` are the biased rounded values of
`(z_{2m+1}).1` and `(z_{2m+2}).2`, `z_k = rotationPower 72 w k`, in the slots `m < 300` of width
`128`. -/
theorem rhoPacked_eq (w : ℤ × ℤ) :
    rhoPacked w = (packSlots 128 300 fun m ↦ (rhoCos w m + 2 ^ 127).toNat,
      packSlots 128 300 fun m ↦ (rhoSin w m + 2 ^ 127).toNat) := by
  have key : ∀ k, (Nat.rec (motive := fun _ ↦ (ℤ × ℤ) × ℕ × ℕ)
      ((Int.ofNat (Nat.pow 2 72), 0), 0, 0)
      (fun m st ↦
        let z1 := rotStep 72 w st.1
        let z2 := rotStep 72 w z1
        (z2, Nat.add st.2.1 (Nat.shiftLeft (Int.toNat (Int.add (zShift 24 z1.1)
            (Int.ofNat (Nat.pow 2 127)))) (Nat.mul 128 m)),
          Nat.add st.2.2 (Nat.shiftLeft (Int.toNat (Int.add (zShift 24 z2.2)
            (Int.ofNat (Nat.pow 2 127)))) (Nat.mul 128 m)))) k) =
      (rotationPower 72 w (2 * k),
        packSlots 128 k (fun m ↦ Int.toNat (Int.add (zShift 24 (rotationPower 72 w (2 * m + 1)).1)
          (Int.ofNat (Nat.pow 2 127)))),
        packSlots 128 k (fun m ↦ Int.toNat (Int.add (zShift 24 (rotationPower 72 w (2 * m + 2)).2)
          (Int.ofNat (Nat.pow 2 127))))) := by
    intro k
    refine nat_rec_eq _ _ (fun k ↦ (rotationPower 72 w (2 * k),
        packSlots 128 k (fun m ↦ Int.toNat (Int.add (zShift 24 (rotationPower 72 w (2 * m + 1)).1)
          (Int.ofNat (Nat.pow 2 127)))),
        packSlots 128 k (fun m ↦ Int.toNat (Int.add (zShift 24 (rotationPower 72 w (2 * m + 2)).2)
          (Int.ofNat (Nat.pow 2 127)))))) ?_ (fun k ↦ ?_) k
    · rfl
    dsimp only
    have h1 : rotStep 72 w (rotationPower 72 w (2 * k)) = rotationPower 72 w (2 * k + 1) := by
      rw [rotStep_eq]
      rfl
    have h2 : rotStep 72 w (rotationPower 72 w (2 * k + 1)) =
        rotationPower 72 w (2 * (k + 1)) := by
      rw [rotStep_eq, show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
      rfl
    rw [h1, h2]
    rfl
  unfold rhoPacked
  rw [key 300]
  simp only [toNat_add_pow127]
  rfl

/-- For 300 coefficients bounded by `2^126`, subtracting the 128-bit row bias recovers their signed
polynomial packing. The bound ensures that conversion to natural biased digits loses no
information. -/
theorem zBias_sub_packSlots (c : ℕ → ℤ) (h : ∀ m < 300, |c m| ≤ 2 ^ 126) :
    Int.sub (Int.ofNat (packSlots 128 300 fun m ↦ (c m + 2 ^ 127).toNat)) (zBias 128 300) =
      zPack 128 300 c := by
  have hf : ZFits 128 300 c := zFits_of_abs_le (g := 126) (by norm_num) h
  have h' := zPack_add_zBias (W := 128) (n := 300) (by norm_num) hf
  rw [show (128 - 1 : ℕ) = 127 from rfl] at h'
  rw [Int.Internal.Linear.sub_fold, Int.ofNat_eq_natCast, ← h']
  ring

/-- **The signed radial rows.** -/
theorem rhoPacked_signed {w : ℤ × ℤ} (hc : ∀ m < 300, |rhoCos w m| ≤ 2 ^ 126)
    (hs : ∀ m < 300, |rhoSin w m| ≤ 2 ^ 126) :
    Int.sub (Int.ofNat (rhoPacked w).1) (zBias 128 300) = zPack 128 300 (rhoCos w) ∧
      Int.sub (Int.ofNat (rhoPacked w).2) (zBias 128 300) = zPack 128 300 (rhoSin w) := by
  have h1 : (rhoPacked w).1 = packSlots 128 300 fun m ↦ (rhoCos w m + 2 ^ 127).toNat := by
    rw [rhoPacked_eq]
  have h2 : (rhoPacked w).2 = packSlots 128 300 fun m ↦ (rhoSin w m + 2 ^ 127).toNat := by
    rw [rhoPacked_eq]
  rw [h1, h2]
  exact ⟨zBias_sub_packSlots (rhoCos w) hc, zBias_sub_packSlots (rhoSin w) hs⟩

/-- The powers of the rotation `trigPi v 72 u` up to `600` stay within `2 ^ 72 + 2400`. -/
theorem abs_rotationPower_trigPi_le {u v : ℕ} (hv : 0 < v) {k : ℕ} (hk : k ≤ 600) :
    |(rotationPower 72 (trigPi v 72 u) k).1| ≤ 2 ^ 72 + 2400 ∧
      |(rotationPower 72 (trigPi v 72 u) k).2| ≤ 2 ^ 72 + 2400 := by
  obtain ⟨h1, h2⟩ := rotationPower_sound (p := 72) (k := k) (by norm_num)
    (trigPi_sound v 72 hv u) (le_trans (by omega : 8 * k ≤ 4800) (by norm_num))
  have hk' : (4 * k : ℝ) ≤ 2400 := by exact_mod_cast (by omega : 4 * k ≤ 2400)
  have hc := abs_le.mp (Real.abs_cos_le_one ((k : ℝ) * (u * Real.pi / (2 * v))))
  have hs := abs_le.mp (Real.abs_sin_le_one ((k : ℝ) * (u * Real.pi / (2 * v))))
  rw [abs_le] at h1 h2
  constructor
  · have : |((rotationPower 72 (trigPi v 72 u) k).1 : ℝ)| ≤ 2 ^ 72 + 2400 := by
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2, hc.1, hc.2]
    exact_mod_cast this
  · have : |((rotationPower 72 (trigPi v 72 u) k).2 : ℝ)| ≤ 2 ^ 72 + 2400 := by
      rw [abs_le]
      constructor <;> linarith [h2.1, h2.2, hs.1, hs.2]
    exact_mod_cast this

/-- Each of the first 300 odd cosine modes, computed by the 72-bit rotation and rounded to 48-bit
precision, has numerator at most `2^49` in absolute value when the node denominator is positive. -/
theorem abs_rhoCos_trigPi_le {u v : ℕ} (hv : 0 < v) {m : ℕ} (hm : m < 300) :
    |rhoCos (trigPi v 72 u) m| ≤ 2 ^ 49 := by
  have h := (abs_rotationPower_trigPi_le (u := u) hv (k := 2 * m + 1) (by omega)).1
  have := abs_zShift_le (g := 24) (A := 2 ^ 48 + 1) (by norm_num) (h.trans (by norm_num))
  unfold rhoCos
  exact this.trans (by norm_num)

/-- Each of the first 300 positive even sine modes, computed by the 72-bit rotation and rounded to
48-bit precision, has numerator at most `2^49` in absolute value when the node denominator is
positive. -/
theorem abs_rhoSin_trigPi_le {u v : ℕ} (hv : 0 < v) {m : ℕ} (hm : m < 300) :
    |rhoSin (trigPi v 72 u) m| ≤ 2 ^ 49 := by
  have h := (abs_rotationPower_trigPi_le (u := u) hv (k := 2 * m + 2) (by omega)).2
  have := abs_zShift_le (g := 24) (A := 2 ^ 48 + 1) (by norm_num) (h.trans (by norm_num))
  unfold rhoSin
  exact this.trans (by norm_num)

/-! ### The coefficient matrix -/

/-- Coefficient `(m, n)` of entry `s` rounded from the grid `2 ^ (-128)` to `2 ^ (-64)`. -/
def qRound (s : Fin 6) (m n : ℕ) : ℤ := zShift 64 (qNum s m n)

/-- The column held at the slots `302 y + 1, …, 302 y + 300` of `qMatrix64 s rev`. -/
def qCol (rev : Bool) (y : ℕ) : ℕ := if rev then 149 - y else y

/-- Reversing an angular coefficient row selects column `149 - y`, with natural subtraction outside
the 150-column range. -/
theorem qCol_true (y : ℕ) : qCol true y = 149 - y := rfl

/-- The coefficients of `qMatrix64 s rev`: slot `302 y + 300 - m` holds coefficient
`(m, qCol rev y)`. -/
def qMatrixCoeff (s : Fin 6) (rev : Bool) (x : ℕ) : ℤ :=
  if x % 302 ≠ 0 ∧ x % 302 ≤ 300 ∧ x / 302 < 150 then
    qRound s (300 - x % 302) (qCol rev (x / 302)) else 0

/-- Every compensation coefficient numerator is bounded by `2^128`, including the zero extension
outside the 300 by 150 coefficient rectangle. -/
theorem abs_qNum_le (s : Fin 6) (m n : ℕ) : |qNum s m n| ≤ 2 ^ 128 := by
  unfold qNum
  split_ifs
  · exact abs_compensationNumerator_le _ _ _
  · simp

/-- Rounding a compensation numerator from 128 to 64 fractional bits gives magnitude at most `2^64 +
1`; the extra unit absorbs rounding at the endpoints. -/
theorem abs_qRound_le (s : Fin 6) (m n : ℕ) : |qRound s m n| ≤ 2 ^ 64 + 1 :=
  abs_zShift_le (by norm_num) ((abs_qNum_le s m n).trans (by norm_num))

/-- Every slot coefficient of either orientation of a compensation matrix fits the common bound
`2^65`, including its separating and out-of-range zero slots. -/
theorem abs_qMatrixCoeff_le (s : Fin 6) (rev : Bool) (x : ℕ) : |qMatrixCoeff s rev x| ≤ 2 ^ 65 := by
  unfold qMatrixCoeff
  split_ifs
  · exact (abs_qRound_le _ _ _).trans (by norm_num)
  · simp

/-- Column `n < 150` packs its 300 rounded radial coefficients in reverse order at 128-bit positions
`300 - m`. The empty slot at position zero separates adjacent column convolutions. -/
theorem qColumn64_eq (s : Fin 6) {n : ℕ} (hn : n < 150) :
    qColumn64 s n = ∑ m ∈ range 300, qRound s m n * 2 ^ (128 * (300 - m)) := by
  unfold qColumn64
  rw [zSum_eq]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [mem_range] at hm
  rw [zUp_eq]
  unfold qRound qNum
  rw [dite_eq_left ⟨hm, hn⟩, compensationNumerator_eq_signedSlot]

/-- A 302-slot block with zero endpoints can be summed by its 300 interior slots in reverse order;
no subtraction or cancellation in the coefficient monoid is needed. -/
theorem sum_range_302_reflect {M : Type*} [AddCommMonoid M] (F : ℕ → M) :
    ∑ x ∈ range 302, (if x ≠ 0 ∧ x ≤ 300 then F x else 0) = ∑ m ∈ range 300, F (300 - m) := by
  rw [sum_range_succ (n := 301), ite_eq_right (by norm_num), add_zero]
  conv_lhs => rw [← sum_range_reflect]
  rw [sum_range_succ (n := 300), ite_eq_right (by norm_num), add_zero]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [mem_range] at hm
  rw [ite_eq_left (by omega)]

/-- **The coefficient matrix.** -/
theorem qMatrix64_eq (s : Fin 6) (rev : Bool) :
    qMatrix64 s rev = zPack 128 45300 (qMatrixCoeff s rev) := by
  have hL : ∀ n ∈ range 150, zUp 128 (302 * (if rev then 149 - n else n)) (qColumn64 s n) =
      ∑ m ∈ range 300, qRound s m n * 2 ^ (128 * (302 * qCol rev n + (300 - m))) := by
    intro n hn
    rw [zUp_eq, qColumn64_eq s (mem_range.mp hn), sum_mul]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [mul_assoc, ← pow_add, Nat.mul_add, Nat.add_comm (128 * (300 - m))]
    rfl
  have hR : ∀ y ∈ range 150, ∑ x ∈ range 302,
      qMatrixCoeff s rev (x + 302 * y) * 2 ^ (128 * (x + 302 * y)) =
      ∑ m ∈ range 300, qRound s m (qCol rev y) * 2 ^ (128 * (302 * y + (300 - m))) := by
    intro y hy
    rw [mem_range] at hy
    have hc : ∀ x ∈ range 302, qMatrixCoeff s rev (x + 302 * y) * 2 ^ (128 * (x + 302 * y)) =
        if x ≠ 0 ∧ x ≤ 300 then qRound s (300 - x) (qCol rev y) * 2 ^ (128 * (x + 302 * y))
        else 0 := by
      intro x hx
      rw [mem_range] at hx
      unfold qMatrixCoeff
      rw [show (x + 302 * y) % 302 = x by omega, show (x + 302 * y) / 302 = y by omega]
      by_cases h : x ≠ 0 ∧ x ≤ 300
      · rw [ite_eq_left ⟨h.1, h.2, hy⟩, ite_eq_left h]
      · rw [ite_eq_right (fun h' ↦ h ⟨h'.1, h'.2.1⟩), ite_eq_right h, zero_mul]
    rw [sum_congr rfl hc, sum_range_302_reflect]
    refine sum_congr rfl fun m hm ↦ ?_
    rw [mem_range] at hm
    rw [show 300 - (300 - m) = m by omega, Nat.add_comm (300 - m)]
  unfold qMatrix64 zPack
  rw [zSum_eq, sum_congr rfl hL, show (45300 : ℕ) = 302 * 150 from rfl, sum_range_mul_eq,
    sum_congr rfl hR]
  cases rev
  · rfl
  · conv_rhs => rw [← sum_range_reflect]
    refine sum_congr rfl fun n hn ↦ ?_
    rw [mem_range] at hn
    rw [qCol_true, qCol_true, show 149 - (150 - 1 - n) = n by omega,
      show 150 - 1 - n = 149 - n by omega]

/-! ### One product and the fold -/

/-- Selecting slot 300 in each 302-slot block of the convolution leaves exactly the 150 column
totals. The final 300 positions of the 45,600-slot range contribute zero. -/
theorem sum_target (a b : ℕ → ℕ) :
    ∑ q ∈ range 45600, (if q % 302 = 300 ∧ q / 302 < 150 then a q else 0) * b q =
      ∑ n ∈ range 150, a (302 * n + 300) * b (302 * n + 300) := by
  rw [← sum_range_add_sum_Ico _ (show 45300 ≤ 45600 by norm_num)]
  have h0 : ∑ q ∈ Ico 45300 45600, (if q % 302 = 300 ∧ q / 302 < 150 then a q else 0) * b q =
      0 := sum_eq_zero fun q hq ↦ by
    rw [mem_Ico] at hq
    rw [ite_eq_right (by omega), zero_mul]
  rw [h0, add_zero, show (45300 : ℕ) = 302 * 150 from rfl, sum_range_mul_eq]
  refine sum_congr rfl fun y hy ↦ ?_
  rw [mem_range] at hy
  rw [sum_eq_single 300]
  · rw [ite_eq_left (by omega), show 300 + 302 * y = 302 * y + 300 by ring]
  · intro x hx hx300
    rw [mem_range] at hx
    rw [ite_eq_right (by omega), zero_mul]
  · intro h
    exact absurd (mem_range.mpr (by norm_num)) h

/-- The matrix-product mask keeps all 128 bits at the 150 target positions `302*n + 300` and clears
every other position in the 45,600-slot product. -/
theorem gTargetMask_eq : gTargetMask = packSlots 128 45600 fun q ↦
    if q % 302 = 300 ∧ q / 302 < 150 then 2 ^ 128 - 1 else 0 := by
  rw [packSlots_eq_sum, sum_target (fun _ ↦ 2 ^ 128 - 1) (fun q ↦ 2 ^ (128 * q))]
  unfold gTargetMask
  rw [natSum_eq_sum]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [slotMask_eq]
  exact Nat.shiftLeft_eq _ _

/-- **The fold.** Slots `(L + 2) n + L` of width `W` move to the slots `2 n` modulo
`2 ^ (W L) - 1`, as long as `2 N ≤ L` and every entry lies below `2 ^ W`. -/
theorem sum_mod_fold {W S L N E M : ℕ} (hW : 0 < W) (hS : S = L + 2) (hE : E = W * L)
    (hM : M = Nat.sub (Nat.shiftLeft 1 E) 1) (hN : 0 < N) (hNL : 2 * N ≤ L) (y : ℕ → ℕ)
    (hy : ∀ n < N, y n < 2 ^ W) :
    Nat.mod (∑ n ∈ range N, y n * 2 ^ (W * (S * n + L))) M =
      ∑ n ∈ range N, y n * 2 ^ (W * 2 * n) := by
  subst hS hM hE
  rw [show Nat.sub (Nat.shiftLeft 1 (W * L)) 1 = 2 ^ (W * L) - 1 from
    congrArg (fun x ↦ x - 1) (Nat.one_shiftLeft (W * L))]
  change (∑ n ∈ range N, y n * 2 ^ (W * ((L + 2) * n + L))) % (2 ^ (W * L) - 1) = _
  have hB1 : 1 ≤ 2 ^ (W * L) := Nat.one_le_two_pow
  have hmod : 2 ^ (W * L) ≡ 1 [MOD 2 ^ (W * L) - 1] :=
    ((Nat.modEq_iff_dvd' hB1).mpr dvd_rfl).symm
  have hterm : ∀ n, y n * 2 ^ (W * ((L + 2) * n + L)) % (2 ^ (W * L) - 1) =
      y n * 2 ^ (W * 2 * n) % (2 ^ (W * L) - 1) := by
    intro n
    have e : y n * 2 ^ (W * ((L + 2) * n + L)) =
        y n * 2 ^ (W * 2 * n) * (2 ^ (W * L)) ^ (n + 1) := by
      rw [mul_assoc (y n), ← pow_mul, ← pow_add]
      congr 2
      ring
    rw [e]
    have := (hmod.pow (n + 1)).mul_left (y n * 2 ^ (W * 2 * n))
    rw [one_pow, mul_one] at this
    exact this
  have hlt : ∑ n ∈ range N, y n * 2 ^ (W * 2 * n) < 2 ^ (W * L) - 1 := by
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [sum_range_succ]
    have hlow : ∑ n ∈ range N', y n * 2 ^ (W * 2 * n) < 2 ^ (W * 2 * N') := by
      rw [← packSlots_eq_sum]
      exact packSlots_lt fun k hk ↦ lt_of_lt_of_le (hy k (by omega))
        (Nat.pow_le_pow_right (by norm_num) (by omega))
    have htop : y N' + 1 ≤ 2 ^ W := hy N' (by omega)
    have hexp : W * 2 * N' + W < W * L := by nlinarith
    have hpow : 2 ^ (W * 2 * N' + W) < 2 ^ (W * L) := Nat.pow_lt_pow_right (by norm_num) hexp
    have hsum : ∑ n ∈ range N', y n * 2 ^ (W * 2 * n) + y N' * 2 ^ (W * 2 * N') <
        2 ^ (W * 2 * N' + W) := by
      calc ∑ n ∈ range N', y n * 2 ^ (W * 2 * n) + y N' * 2 ^ (W * 2 * N')
          < 2 ^ (W * 2 * N') + y N' * 2 ^ (W * 2 * N') := Nat.add_lt_add_right hlow _
        _ = (y N' + 1) * 2 ^ (W * 2 * N') := by ring
        _ ≤ 2 ^ W * 2 ^ (W * 2 * N') := Nat.mul_le_mul_right _ htop
        _ = 2 ^ (W * 2 * N' + W) := by rw [← pow_add, Nat.add_comm]
    exact lt_of_lt_of_le hsum (Nat.le_sub_one_of_lt hpow)
  rw [Finset.sum_nat_mod, sum_congr rfl fun n _ ↦ hterm n, ← Finset.sum_nat_mod,
    Nat.mod_eq_of_lt hlt]

/-- **One product with a coefficient matrix.** For radial values `r` and a matrix `qc` of
bounded entries, `gFromMatrix` keeps the slots `302 n + 300` of the product, moves them to the
even slots `2 n` and rounds them from `2 ^ (-112)` to `2 ^ (-52)`. -/
theorem gFromMatrix_eq {r qc : ℕ → ℤ} (hr : ∀ m < 300, |r m| ≤ 2 ^ 49)
    (hq : ∀ j < 45300, |qc j| ≤ 2 ^ 65) :
    gFromMatrix (zPack 128 300 r) (zPack 128 45300 qc) =
      zPack 128 300 fun x ↦
        if x % 2 = 0 then zShift 60 (zConv 300 45300 r qc (302 * (x / 2) + 300)) else 0 := by
  obtain ⟨C, hC⟩ : ∃ C, zConv 300 45300 r qc = C := ⟨_, rfl⟩
  rw [hC]
  have hconv : ∀ y, |C y| ≤ 2 ^ 123 := fun y ↦ by
    rw [← hC]
    exact (abs_zConv_le (by positivity) hr hq y).trans (by norm_num)
  have hfit : ZFits 128 45600 C := zFits_of_abs_le (g := 123) (by norm_num) fun y _ ↦ hconv y
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℕ, (fun q ↦ (C q + 2 ^ (128 - 1)).toNat) = Y := ⟨_, rfl⟩
  have hYlt : ∀ q < 45600, Y q < 2 ^ 128 := fun q hq ↦ by
    rw [← hY]
    exact toNat_slots_lt (by norm_num) hfit q hq
  have hYcast : ∀ q < 45600, (Y q : ℤ) = C q + 2 ^ 127 := fun q hq ↦ by
    rw [← hY]
    simp only
    rw [Int.toNat_of_nonneg (by linarith [(hfit q hq).1])]
  have hP : Int.toNat (Int.add (Int.mul (zPack 128 300 r) (zPack 128 45300 qc))
      (zBias 128 45600)) = packSlots 128 45600 Y := by
    have e : Int.mul (zPack 128 300 r) (zPack 128 45300 qc) = zPack 128 45600 C := by
      rw [← hC]
      exact zPack_mul 128 300 45300 r qc
    rw [e, ← hY]
    exact zPack_biased_toNat (by norm_num) hfit
  have hland : Nat.land (packSlots 128 45600 Y) gTargetMask =
      ∑ n ∈ range 150, Y (302 * n + 300) * 2 ^ (128 * (302 * n + 300)) := by
    rw [gTargetMask_eq, land_packSlots_mask hYlt, packSlots_eq_sum]
    exact sum_target Y (fun q ↦ 2 ^ (128 * q))
  have hmod : Nat.mod (∑ n ∈ range 150, Y (302 * n + 300) * 2 ^ (128 * (302 * n + 300)))
      (Nat.sub (Nat.shiftLeft 1 38400) 1) =
        ∑ n ∈ range 150, Y (302 * n + 300) * 2 ^ (128 * 2 * n) := by
    exact sum_mod_fold (W := 128) (S := 302) (L := 300) (N := 150) (E := 38400) (by norm_num)
      (by norm_num) (by norm_num) rfl (by norm_num) (by norm_num)
      (fun n ↦ Y (302 * n + 300)) (fun n hn ↦ hYlt _ (by omega))
  have hbias : evenBias = ∑ n ∈ range 150, 2 ^ 127 * 2 ^ (128 * 2 * n) := by
    unfold evenBias
    rw [natSum_eq_sum]
    refine sum_congr rfl fun n _ ↦ ?_
    exact Nat.shiftLeft_eq _ _
  have hsub : Int.sub (Int.ofNat (∑ n ∈ range 150, Y (302 * n + 300) * 2 ^ (128 * 2 * n)))
      (Int.ofNat evenBias) = zPack 128 300 fun x ↦
        if x % 2 = 0 then C (302 * (x / 2) + 300) else 0 := by
    have hs : zPack 128 300 (fun x ↦ if x % 2 = 0 then C (302 * (x / 2) + 300) else 0) =
        ∑ k ∈ range 150, C (302 * k + 300) * 2 ^ (128 * 2 * k) :=
      zPack_sparse 128 2 150 (by norm_num) (fun k ↦ C (302 * k + 300))
    rw [hs, hbias, Int.Internal.Linear.sub_fold, Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]
    push_cast
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun n hn ↦ ?_
    rw [mem_range] at hn
    rw [hYcast _ (by omega)]
    ring
  have e1 : gFromMatrix (zPack 128 300 r) (zPack 128 45300 qc) = zRound 128 300 60
      (Int.sub (Int.ofNat (Nat.mod (Nat.land (Int.toNat (Int.add
        (Int.mul (zPack 128 300 r) (zPack 128 45300 qc)) (zBias 128 45600))) gTargetMask)
          (Nat.sub (Nat.shiftLeft 1 38400) 1))) (Int.ofNat evenBias)) := rfl
  rw [e1, hP, hland, hmod, hsub, zRound_zPack (by norm_num) ?_]
  · refine zPack_congr fun x _ ↦ ?_
    split_ifs
    · rw [zShift_eq]
    · norm_num
  · intro q _
    split_ifs
    · have := abs_le.mp (hconv (302 * (q / 2) + 300))
      constructor <;> norm_num <;> linarith [this.1, this.2]
    · norm_num

/-- Slot `302 n + 300` of the product with the coefficient matrix. -/
theorem zConv_qMatrixCoeff (s : Fin 6) (rev : Bool) (r : ℕ → ℤ) {n : ℕ} (hn : n < 150) :
    zConv 300 45300 r (qMatrixCoeff s rev) (302 * n + 300) =
      ∑ m ∈ range 300, r m * qRound s m (qCol rev n) := by
  unfold zConv
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mem_range] at hi
  have hcond : ∀ j, (i + j = 302 * n + 300) ↔ (302 * n + 300 - i = j) := fun j ↦ by omega
  simp_rw [hcond]
  rw [sum_ite_eq, ite_eq_left (mem_range.mpr (by omega))]
  unfold qMatrixCoeff
  rw [ite_eq_left (by omega), show 300 - (302 * n + 300 - i) % 302 = i by omega,
    show (302 * n + 300 - i) / 302 = n by omega]

/-- Entries `g n` at the even slots `2 n`, `n < 150`. -/
def evenRow (g : ℕ → ℤ) (x : ℕ) : ℤ := if x % 2 = 0 ∧ x / 2 < 150 then g (x / 2) else 0

/-- **The coefficients of an entry.** -/
theorem gFromMatrix_qMatrix64 (s : Fin 6) (rev : Bool) {r : ℕ → ℤ}
    (hr : ∀ m < 300, |r m| ≤ 2 ^ 49) :
    gFromMatrix (zPack 128 300 r) (qMatrix64 s rev) = zPack 128 300
      (evenRow fun n ↦ zShift 60 (∑ m ∈ range 300, r m * qRound s m (qCol rev n))) := by
  rw [qMatrix64_eq, gFromMatrix_eq hr fun j _ ↦ abs_qMatrixCoeff_le s rev j]
  refine zPack_congr fun x hx ↦ ?_
  unfold evenRow
  by_cases h : x % 2 = 0
  · rw [ite_eq_left h, ite_eq_left ⟨h, by omega⟩, zConv_qMatrixCoeff s rev r (by omega)]
  · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h h'.1)]

/-! ### The doubled two-sided rows -/

/-- A row moved up by `k` slots. -/
def shiftRow (k : ℕ) (c : ℕ → ℤ) (q : ℕ) : ℤ := if k ≤ q then c (q - k) else 0

/-- The doubled two-sided row of `601` slots with coefficient `g n` of the frequency
`f = 2 n + f0` at slot `300 + f`, and `g n` (cosines) or `-g n` (sines) at slot `300 - f`. -/
def twoSidedRow (isSin : Bool) (f0 : ℕ) (g : ℕ → ℤ) (x : ℕ) : ℤ :=
  shiftRow (300 + f0) (evenRow g) x +
    (if isSin then -1 else 1) * shiftRow (2 - f0) (evenRow fun n ↦ g (149 - n)) x

/-- An even-slot row supported at `0, 2, ..., 298` vanishes from slot 299 onward, including its last
odd slot. -/
theorem evenRow_eq_zero (g : ℕ → ℤ) {x : ℕ} (hx : 299 ≤ x) : evenRow g x = 0 := by
  unfold evenRow
  rw [ite_eq_right (by omega)]

/-- A shift by at most 302 slots of a 150-entry even row has the same signed packing in its natural
`300 + k` length and in the common 601-slot length. The extra positions are zero. -/
theorem zPack_shiftRow_evenRow (g : ℕ → ℤ) {k : ℕ} (hk : k ≤ 302) :
    zPack 128 (300 + k) (fun q ↦ if k ≤ q then evenRow g (q - k) else 0) =
      zPack 128 601 (shiftRow k (evenRow g)) := by
  have hz : ∀ q, 300 + k ≤ q ∨ 601 ≤ q → shiftRow k (evenRow g) q = 0 := by
    intro q hq
    unfold shiftRow
    split_ifs with h
    · exact evenRow_eq_zero g (by omega)
    · rfl
  change zPack 128 (300 + k) (shiftRow k (evenRow g)) = _
  rcases le_total (300 + k) 601 with h | h
  · exact (zPack_extend h fun q hq _ ↦ hz q (Or.inl hq)).symm
  · exact zPack_extend h fun q hq _ ↦ hz q (Or.inr hq)

/-- All six compensation entries have angular frequency offset at most two, so their shifted
positive and negative frequency rows fit the common 601-slot support. -/
theorem freqOffset_le (s : Fin 6) : freqOffset s ≤ 2 := by
  unfold freqOffset
  split_ifs <;> norm_num

/-- **The doubled two-sided row of an entry.** -/
theorem qTwoSidedZ_eq (s : Fin 6) (g : ℕ → ℤ) :
    qTwoSidedZ s (zPack 128 300 (evenRow g)) (zPack 128 300 (evenRow fun n ↦ g (149 - n))) =
      zPack 128 601 (twoSidedRow (entryIsSin s) (freqOffset s) g) := by
  have hf := freqOffset_le s
  have hG := zPack_shiftRow_evenRow g (k := 300 + freqOffset s) (by omega)
  have hR := zPack_shiftRow_evenRow (fun n ↦ g (149 - n)) (k := 2 - freqOffset s) (by omega)
  unfold qTwoSidedZ twoSidedRow
  rw [zUp_zPack, zUp_zPack, hG, hR]
  cases entryIsSin s
  · simp only [Bool.false_eq_true, ↓reduceIte, Int.add_def]
    rw [zPack_add]
    exact zPack_congr fun x _ ↦ by ring
  · simp only [↓reduceIte, Int.Internal.Linear.sub_fold]
    rw [zPack_sub]
    exact zPack_congr fun x _ ↦ by ring

/-! ### The rows of the kernel -/

/-- The rounded radial mode `m` of entry `s` at `t = u π / (2 v)`, on the grid `2 ^ (-48)`. -/
def rhoVal (u v : ℕ) (s : Fin 6) (m : ℕ) : ℤ := zShift 24 (compensationModeApprox 72 s m u v)

/-- Coefficient `n` of the angular modes of entry `s` at `t = u π / (2 v)`: the rounded radial
modes against the rounded coefficients, rounded to the grid `2 ^ (-52)`. -/
def gCoeff (u v : ℕ) (s : Fin 6) (n : ℕ) : ℤ :=
  zShift 60 (∑ m ∈ range 300, rhoVal u v s m * qRound s m n)

/-- The coefficients of row `s` of `gramQRows` at `t = u π / (2 v)`: `601` slots on the grid
`2 ^ (-52)`, the doubled two-sided row of `gCoeff u v s`. -/
def qHat (u v : ℕ) (s : Fin 6) : ℕ → ℤ := twoSidedRow (entryIsSin s) (freqOffset s) (gCoeff u v s)

/-- Applying both column orientations to a bounded radial row and combining the results produces the
signed 601-slot packing of `qHat`. The radial row must agree with the entry modes at every
index; its magnitude bound is needed only below 300. -/
theorem qTwoSidedZ_gFromMatrix {u v : ℕ} (s : Fin 6) {r : ℕ → ℤ}
    (hr : ∀ m < 300, |r m| ≤ 2 ^ 49) (hrv : ∀ m, r m = rhoVal u v s m) :
    qTwoSidedZ s (gFromMatrix (zPack 128 300 r) (qMatrix64 s false))
        (gFromMatrix (zPack 128 300 r) (qMatrix64 s true)) = zPack 128 601 (qHat u v s) := by
  rw [gFromMatrix_qMatrix64 s false hr, gFromMatrix_qMatrix64 s true hr]
  obtain rfl : r = rhoVal u v s := funext hrv
  exact qTwoSidedZ_eq s (gCoeff u v s)

/-- Entries 0, 1 and 3 use the odd cosine radial modes of the common rotation. This is an exact
identity of rounded numerators, independent of node validity. -/
theorem rhoCos_eq_rhoVal (u v : ℕ) {s : Fin 6} (hs : s = 0 ∨ s = 1 ∨ s = 3) (m : ℕ) :
    rhoCos (trigPi v 72 u) m = rhoVal u v s m := by
  simp only [rhoVal, rhoCos, compensationModeApprox, compensationModeFrequency, ite_eq_left hs]

/-- Entries 2, 4 and 5 use the positive even sine radial modes of the common rotation. This is an
exact identity of rounded numerators, independent of node validity. -/
theorem rhoSin_eq_rhoVal (u v : ℕ) {s : Fin 6} (hs : ¬(s = 0 ∨ s = 1 ∨ s = 3)) (m : ℕ) :
    rhoSin (trigPi v 72 u) m = rhoVal u v s m := by
  simp only [rhoVal, rhoSin, compensationModeApprox, compensationModeFrequency, ite_eq_right hs]

/-- **The compensation-entry rows of the Gram kernel.** At `t = u π / (2 v)`, `v > 0`, row `s`
of `gramQRows` is the signed packed row of `601` slots of the coefficients `qHat u v s`. -/
theorem gramQRows_eq {u v : ℕ} (hv : 0 < v) :
    gramQRows (fun s rev ↦ qMatrix64 s rev) u v =
      ⟨zPack 128 601 (qHat u v 0), zPack 128 601 (qHat u v 1), zPack 128 601 (qHat u v 2),
        zPack 128 601 (qHat u v 3), zPack 128 601 (qHat u v 4), zPack 128 601 (qHat u v 5)⟩ := by
  have hc : ∀ m < 300, |rhoCos (trigPi v 72 u) m| ≤ 2 ^ 49 := fun m hm ↦
    abs_rhoCos_trigPi_le hv hm
  have hs : ∀ m < 300, |rhoSin (trigPi v 72 u) m| ≤ 2 ^ 49 := fun m hm ↦
    abs_rhoSin_trigPi_le hv hm
  obtain ⟨hρc, hρs⟩ := rhoPacked_signed (fun m hm ↦ (hc m hm).trans (by norm_num))
    (fun m hm ↦ (hs m hm).trans (by norm_num))
  unfold gramQRows
  dsimp only
  rw [hρc, hρs, qTwoSidedZ_gFromMatrix 0 hc (rhoCos_eq_rhoVal u v (by decide)),
    qTwoSidedZ_gFromMatrix 1 hc (rhoCos_eq_rhoVal u v (by decide)),
    qTwoSidedZ_gFromMatrix 2 hs (rhoSin_eq_rhoVal u v (by decide)),
    qTwoSidedZ_gFromMatrix 3 hc (rhoCos_eq_rhoVal u v (by decide)),
    qTwoSidedZ_gFromMatrix 4 hs (rhoSin_eq_rhoVal u v (by decide)),
    qTwoSidedZ_gFromMatrix 5 hs (rhoSin_eq_rhoVal u v (by decide))]

/-- Row `s` of `gramQRows` is the signed packed row of `qHat u v s`. -/
theorem gramQRows_get {u v : ℕ} (hv : 0 < v) (s : Fin 6) :
    (gramQRows (fun s rev ↦ qMatrix64 s rev) u v).get s = zPack 128 601 (qHat u v s) := by
  rw [gramQRows_eq hv]
  fin_cases s <;> simp [Six.get]

/-! ### Symmetry and size of the rows -/

/-- The two halves of a doubled two-sided row trade places under `x ↦ 600 - x`. -/
theorem shiftRow_evenRow_reflect {f0 : ℕ} (hf0 : f0 ≤ 2) (g : ℕ → ℤ) {q : ℕ} (hq : q ≤ 600) :
    shiftRow (300 + f0) (evenRow g) (600 - q) =
      shiftRow (2 - f0) (evenRow fun n ↦ g (149 - n)) q := by
  unfold shiftRow evenRow
  split_ifs <;> first | rfl | omega | (congr 1; omega)

/-- **Symmetry.** The doubled two-sided row is symmetric for cosines and antisymmetric for
sines: `x ↦ 600 - x` multiplies it by `-1` for sines and `1` for cosines. -/
theorem twoSidedRow_reflect (isSin : Bool) {f0 : ℕ} (hf0 : f0 ≤ 2) (g : ℕ → ℤ) {q : ℕ}
    (hq : q ≤ 600) :
    twoSidedRow isSin f0 g (600 - q) = (if isSin then -1 else 1) * twoSidedRow isSin f0 g q := by
  have h1 := shiftRow_evenRow_reflect hf0 g hq
  have h2 := shiftRow_evenRow_reflect hf0 g (show 600 - q ≤ 600 by omega)
  rw [show 600 - (600 - q) = q by omega] at h2
  unfold twoSidedRow
  rw [h1, ← h2]
  cases isSin <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

/-- The rows vanish past slot `600`. -/
theorem twoSidedRow_eq_zero (isSin : Bool) {f0 : ℕ} (hf0 : f0 ≤ 2) (g : ℕ → ℤ) {x : ℕ}
    (hx : 601 ≤ x) : twoSidedRow isSin f0 g x = 0 := by
  unfold twoSidedRow shiftRow
  rw [ite_eq_left (show 300 + f0 ≤ x by omega), ite_eq_left (show 2 - f0 ≤ x by omega),
    evenRow_eq_zero _ (show 299 ≤ x - (300 + f0) by omega),
    evenRow_eq_zero _ (show 299 ≤ x - (2 - f0) by omega)]
  ring

/-- A doubled two-sided row has magnitude at most twice the bound on its one-sided coefficients. The
estimate allows overlap of the two shifted rows and holds for any frequency offset. -/
theorem abs_twoSidedRow_le (isSin : Bool) (f0 : ℕ) {g : ℕ → ℤ} {G : ℤ} (hG : 0 ≤ G)
    (hg : ∀ n, |g n| ≤ G) (x : ℕ) : |twoSidedRow isSin f0 g x| ≤ 2 * G := by
  have hrow : ∀ (k : ℕ) (c : ℕ → ℤ), (∀ n, |c n| ≤ G) → |shiftRow k (evenRow c) x| ≤ G := by
    intro k c hc
    unfold shiftRow evenRow
    split_ifs
    · exact hc _
    · simpa using hG
    · simpa using hG
  have hσ : |(if isSin then (-1 : ℤ) else 1)| = 1 := by cases isSin <;> simp
  unfold twoSidedRow
  calc _ ≤ |shiftRow (300 + f0) (evenRow g) x| +
        |(if isSin then (-1 : ℤ) else 1) * shiftRow (2 - f0) (evenRow fun n ↦ g (149 - n)) x| :=
        abs_add_le _ _
    _ ≤ G + G := by
        rw [abs_mul, hσ, one_mul]
        exact add_le_add (hrow _ _ hg) (hrow _ _ fun n ↦ hg _)
    _ = 2 * G := by ring

/-- For a positive node denominator, every entry uses radial numerators bounded by `2^49` through
mode 299, uniformly across the cosine and sine families. -/
theorem abs_rhoVal_le {u v : ℕ} (hv : 0 < v) (s : Fin 6) {m : ℕ} (hm : m < 300) :
    |rhoVal u v s m| ≤ 2 ^ 49 := by
  by_cases hs : s = 0 ∨ s = 1 ∨ s = 3
  · rw [← rhoCos_eq_rhoVal u v hs]
    exact abs_rhoCos_trigPi_le hv hm
  · rw [← rhoSin_eq_rhoVal u v hs]
    exact abs_rhoSin_trigPi_le hv hm

/-- The 300-term radial contraction, rounded to 52 fractional bits, has numerator bounded by `2^64`
in every angular column. No row checker hypothesis is required. -/
theorem abs_gCoeff_le {u v : ℕ} (hv : 0 < v) (s : Fin 6) (n : ℕ) : |gCoeff u v s n| ≤ 2 ^ 64 := by
  have hS : |∑ m ∈ range 300, rhoVal u v s m * qRound s m n| ≤ 2 ^ 63 * 2 ^ 60 := by
    calc _ ≤ ∑ m ∈ range 300, |rhoVal u v s m * qRound s m n| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ range 300, (2 ^ 49 * 2 ^ 65 : ℤ) := sum_le_sum fun m hm ↦ by
          rw [abs_mul]
          exact mul_le_mul (abs_rhoVal_le hv s (mem_range.mp hm))
            ((abs_qRound_le s m n).trans (by norm_num)) (abs_nonneg _) (by positivity)
      _ ≤ 2 ^ 63 * 2 ^ 60 := by
          rw [sum_const, card_range, nsmul_eq_mul]
          norm_num
  unfold gCoeff
  exact (abs_zShift_le (by norm_num) hS).trans (by norm_num)

/-- **Size of the rows.** Without any guard, every coefficient of the rows is at most `2 ^ 65`
in absolute value. -/
theorem abs_qHat_le {u v : ℕ} (hv : 0 < v) (s : Fin 6) (x : ℕ) : |qHat u v s x| ≤ 2 ^ 65 :=
  (abs_twoSidedRow_le _ _ (by norm_num) (abs_gCoeff_le hv s) x).trans (by norm_num)

/-- For a positive node denominator, all 601 doubled compensation coefficients fit the signed
128-bit slot format. This supplies the packing precondition before any sharper row guard is
checked. -/
theorem zFits_qHat {u v : ℕ} (hv : 0 < v) (s : Fin 6) : ZFits 128 601 (qHat u v s) :=
  zFits_of_abs_le (g := 65) (by norm_num) fun x _ ↦ abs_qHat_le hv s x

/-- The rows of the entries vanish past slot `600`. -/
theorem qHat_eq_zero (u v : ℕ) (s : Fin 6) {x : ℕ} (hx : 601 ≤ x) : qHat u v s x = 0 :=
  twoSidedRow_eq_zero _ (freqOffset_le s) _ hx

/-- **Symmetry of the rows.** `qHat u v s (600 - q) = ± qHat u v s q`, with `-` for the sine
entries. -/
theorem qHat_reflect (u v : ℕ) (s : Fin 6) {q : ℕ} (hq : q ≤ 600) :
    qHat u v s (600 - q) = (if entryIsSin s then -1 else 1) * qHat u v s q :=
  twoSidedRow_reflect _ (freqOffset_le s) _ hq

end NavierStokes.Nonuniqueness.Ball
