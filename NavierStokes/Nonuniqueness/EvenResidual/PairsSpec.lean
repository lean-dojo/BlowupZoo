/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.RowsSpec
public import NavierStokes.Nonuniqueness.EvenResidual.Moments
import Mathlib.Tactic.GCongr
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring.RingNF

/-!
# The pairings of the even kernel as integer arithmetic

The reduced pressure series rounded by `2^68` have the slots `evYVal + cp` (`slot_evPressYOf`);
the rounded rows are spread from slots of width `Wp` to slots of width `Wo = 192`
(`slot_evSpreadQ`), the pressure rows widened into the layout of the even residual rows
(`slot_evPressYwOf`), and the moment kernels at `2^56` applied (`slot_laurentApply_evMoment`:
the slots `2^114 + 2^56 y_v - ∑_u n_{v + q - 1 - u} y_u`). A pairing of two such rows is the sum
`∑_t ξ_t u_{q-1-t}` offset by `2^190` (`cast_evGramN`), and the velocity, pressure and mixed
values and the squared norms are the signed combinations of the component pairings
(`cast_evVelPairOf`, `cast_evPressPairOf`, `cast_evMixPairOf`, `cast_evVelNormOf`,
`cast_evPressNormOf`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics Finset NavierStokes.Nonuniqueness.Determinant

variable (R : ResidualRows)

/-- The roundings of the reduced pressure rows and the parameters of the pairings. -/
structure EvPParamSpec : Prop where
  /-- Reduced pressure series are rounded to the pairing scale by division by `2^68`. -/
  kp : R.kp = 68
  /-- The packed reduced-pressure rounding uses intermediate offset `2^92`. -/
  βp : R.βp = 2 ^ 92
  /-- Rounded reduced-pressure coefficients are stored with offset `2^55`. -/
  cp : R.cp = 2 ^ 55
  /-- Even residual and pressure pairings use slots of width 192. -/
  Wo : R.Wo = 192
  /-- The central moment in the even pairing kernels is `2^56`. -/
  c0 : R.c0 = 2 ^ 56
  /-- Moment application to a residual row uses output offset `2^114`. -/
  dR : R.dR = 2 ^ 114
  /-- Moment application to a widened pressure row uses output offset `2^114`. -/
  dM : R.dM = 2 ^ 114
  /-- Moment application to a pressure row uses output offset `2^114`. -/
  dP : R.dP = 2 ^ 114

variable {R}

/-! ### Reduced pressure rows -/

variable (R) in
/-- The coefficient `t` of a reduced pressure row rounded to the pairing scale. -/
def evYVal (fs t : ℕ) : ℤ := ((slot R.Wp (t + 1) fs : ℤ) - slotBias R.K.W + 2 ^ 67) / 2 ^ 68

/-- **The reduced pressure rows.** With the spread series within `2^122` of the bias, the slots
of `evPressYOf` are `evYVal + cp`. -/
theorem slot_evPressYOf (hR : R.RParamSpec) (hP : EvPParamSpec R) {fs : ℕ}
    (hfs : fs < 2 ^ (R.Wp * 302))
    (hslot : ∀ l < 302, |(slot R.Wp l fs : ℤ) - slotBias R.K.W| ≤ 2 ^ 122) :
    evPressYOf R fs < 2 ^ (R.Wp * 301) ∧
      ∀ t < 301, (slot R.Wp t (evPressYOf R fs) : ℤ) = evYVal R fs t + R.cp := by
  have hb : (slotBias R.K.W : ℤ) = 2 ^ 159 := by rw [hR.W, slotBias_succ 159]; norm_num
  have hy : ∀ l < 302, slot R.Wp l fs < 2 ^ R.K.W := by
    intro l hl
    have h := abs_le.mp (hslot l hl)
    rw [hb] at h
    have : (slot R.Wp l fs : ℤ) < 2 ^ 160 := by linarith [h.2]
    rw [hR.W]; exact_mod_cast this
  have h := slot_roundRow_sub (W := R.Wp) (w := R.K.W) (m := 302) (k := R.kp) (β := R.βp)
    (c := R.cp) (by rw [hR.W]; norm_num) (by rw [hP.kp]; norm_num)
    (by rw [hP.kp, hR.Wp]; norm_num) hfs hy (by rw [hR.W, hP.βp, hP.kp]; norm_num)
    (by rw [hR.W, hP.βp, hP.kp, hR.Wp]; norm_num) (by rw [hP.cp, hP.βp]; norm_num)
    (fun l hl ↦ by
      have h1 := abs_le.mp (hslot l hl)
      rw [hb] at h1
      rw [hP.kp, hP.cp, hR.W, abs_le]
      push_cast
      constructor
      · rw [Int.le_ediv_iff_mul_le (by norm_num)]; linarith [h1.1]
      · exact (Int.ediv_le_iff_le_mul (by norm_num)).mpr (by linarith [h1.2]))
  obtain ⟨hlt, hs⟩ := h
  set X := packedRoundComb R.Wp R.K.W 302 R.kp R.βp [(1, 0, fs)] -
    constSlots R.Wp 302 (R.βp - R.cp)
  have hshift : evPressYOf R fs = X >>> R.Wp := rfl
  refine ⟨?_, fun t ht ↦ ?_⟩
  · rw [hshift, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    rwa [show R.Wp * 301 + R.Wp = R.Wp * 302 by ring]
  · rw [hshift, Nat.shiftRight_eq_div_pow, show 2 ^ R.Wp = 2 ^ (R.Wp * 1) by rw [Nat.mul_one],
      slot_div_two_pow, hs (t + 1) (by omega), evYVal, hP.kp, hR.W, slotBias_succ 159]
    push_cast
    rfl

/-! ### Rows in the pairing slots -/

/-- The rounded rows keep their slots in the slots of width `Wo`. -/
theorem slot_evSpreadQ (hR : R.RParamSpec) (hP : EvPParamSpec R) {n x : ℕ} (hn : n ≤ 1024)
    (hx : x < 2 ^ (R.Wp * n)) :
    evSpreadQ R x < 2 ^ (R.Wo * n) ∧ ∀ t < n, slot R.Wo t (evSpreadQ R x) = slot R.Wp t x := by
  have hW : R.Wp ≤ R.Wo := by rw [hR.Wp, hP.Wo]; norm_num
  exact ⟨ResidualKernel.spread_lt hW hn hx, fun t ht ↦ ResidualKernel.slot_spread hW hn hx ht⟩

/-- The spread reduced pressure row `y` (`301` coefficients) in the slots `150` to `450` of a row
of `601` slots, the offset `cp` elsewhere. -/
theorem slot_evPressYwOf (hP : EvPParamSpec R) {y : ℕ} (hy : y < 2 ^ (R.Wo * 301)) :
    evPressYwOf R y < 2 ^ (R.Wo * 601) ∧ ∀ t < 601,
      slot R.Wo t (evPressYwOf R y) =
        if 150 ≤ t ∧ t < 451 then slot R.Wo (t - 150) y else R.cp := by
  have hW : 0 < R.Wo := by rw [hP.Wo]; norm_num
  have hcp : R.cp < 2 ^ R.Wo := by rw [hP.cp, hP.Wo]; norm_num
  have e : evPressYwOf R y = evCstQ R 150 R.cp +
      (y + evCstQ R 150 R.cp * 2 ^ (R.Wo * 301)) * 2 ^ (R.Wo * 150) := by
    unfold evPressYwOf
    rw [show R.Wo * 451 = R.Wo * 301 + R.Wo * 150 by ring, pow_add]
    simp only [Nat.add_eq, Nat.mul_eq]
    ring
  have hc := ResidualRows.constSlots_lt (n := 150) hW hcp
  refine ⟨?_, fun t ht ↦ ?_⟩
  · rw [e, show R.Wo * 601 = R.Wo * 150 + R.Wo * 451 by ring]
    unfold evCstQ
    exact lt_two_pow_add_mul hc (by
      rw [show R.Wo * 451 = R.Wo * 301 + R.Wo * 150 by ring]
      exact lt_two_pow_add_mul hy hc)
  · rw [e]
    unfold evCstQ
    rw [slot_add_mul_pow hc]
    by_cases h1 : t < 150
    · rw [ite_eq_left h1, ite_eq_right (by omega)]
      exact ResidualRows.slot_constSlots hW hcp h1
    · rw [ite_eq_right h1, slot_add_mul_pow hy]
      by_cases h2 : t - 150 < 301
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]
        exact ResidualRows.slot_constSlots hW hcp (by omega)

/-! ### Applied rows -/

/-- Each rounded moment numerator is at most its scale `2^56`, including the zero-denominator case
handled by natural division. -/
theorem evMomentNat_le (k : ℕ) : evMomentNat k ≤ 2 ^ 56 := by
  unfold evMomentNat
  change (2 * 2 ^ 56 + (4 * k ^ 2 - 1)) / (2 * (4 * k ^ 2 - 1)) ≤ 2 ^ 56
  rcases Nat.eq_zero_or_pos (4 * k ^ 2 - 1) with h | h
  · rw [h]; simp
  · have hk : 3 ≤ 4 * k ^ 2 - 1 := by
      have : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp at h
        · exact hk
      have : 4 ≤ 4 * k ^ 2 := by nlinarith
      omega
    exact Nat.div_le_of_le_mul (by nlinarith)

/-- Every coefficient of a centered even moment row is at most `2^56`; the central coefficient is
zero and the other entries use the rounded moment numerator. -/
theorem evMomentEntry_le (q s : ℕ) : evMomentEntry q s ≤ 2 ^ 56 := by
  unfold evMomentEntry
  simp only
  cases Nat.blt 0 _
  · exact Nat.zero_le _
  · exact evMomentNat_le _

/-- **The applied rows.** A row with slots `c + y` (`|y| < 2^56`) applied by the packed kernel
`evMomentRow W q` with the constant row `momentCst` has the slots
`2^114 + 2^56 y_v - ∑_u n_{v + q - 1 - u} y_u`, when the kernel sums to less than `2^56`. -/
theorem slot_laurentApply_evMoment {W q c Y : ℕ} {y : ℕ → ℤ} (hW : W = 192)
    (hq' : 2 * q - 1 ≤ 1203) (hc : c ≤ 2 ^ 55)
    (hsum : ∑ s ∈ range (2 * q - 1), evMomentEntry q s < 2 ^ 56)
    (hY : Y < 2 ^ (W * q)) (hys : ∀ t < q, (slot W t Y : ℤ) = y t + c)
    (hyb : ∀ t < q, |y t| < 2 ^ 56) :
    laurentApply W q (2 ^ 56) (evMomentRow W q)
        (momentCst W q (2 ^ 56) (evMomentRow W q) c (2 ^ 114)) Y < 2 ^ (W * q) ∧
      ∀ v < q, (slot W v (laurentApply W q (2 ^ 56) (evMomentRow W q)
        (momentCst W q (2 ^ 56) (evMomentRow W q) c (2 ^ 114)) Y) : ℤ) =
        2 ^ 114 + 2 ^ 56 * y v - ∑ u ∈ range q, (evMomentEntry q (v + (q - 1) - u) : ℤ) * y u := by
  have hW0 : 0 < W := by rw [hW]; norm_num
  set n := evMomentEntry q
  set yn : ℕ → ℕ := fun t ↦ slot W t Y
  have hyn : ∀ t < q, yn t ≤ 2 ^ 57 := fun t ht ↦ by
    have h1 := hys t ht
    have h2 := abs_lt.mp (hyb t ht)
    have : (yn t : ℤ) ≤ 2 ^ 57 := by
      simp only [yn]; rw [h1]; have : (c : ℤ) ≤ 2 ^ 55 := by exact_mod_cast hc
      linarith
    exact_mod_cast this
  have hnb : ∀ s < 2 * q - 1, n s ≤ 2 ^ 56 := fun s _ ↦ evMomentEntry_le q s
  have hWfit : (2 * q - 1) * 2 ^ 56 * 2 ^ 57 < 2 ^ W := by
    rw [hW]; calc (2 * q - 1) * 2 ^ 56 * 2 ^ 57 ≤ 1203 * 2 ^ 56 * 2 ^ 57 := by gcongr
      _ < 2 ^ 192 := by norm_num
  have hYp : Y = packSlots W q yn := (packSlots_slot hY).symm
  have hc56 : 2 ^ 56 * c ≤ 2 ^ 114 := by
    calc 2 ^ 56 * c ≤ 2 ^ 56 * 2 ^ 55 := by gcongr
      _ ≤ 2 ^ 114 := by norm_num
  have hcwin : laurentWindow W q (evMomentRow W q) (constSlots W q c) =
      packSlots W q fun v ↦ ∑ u ∈ range q, n (v + (q - 1) - u) * c := by
    rw [evMomentRow, constSlots_eq hW0]
    exact laurentWindow_eq hnb (fun _ _ ↦ hc) (by
      calc (2 * q - 1) * 2 ^ 56 * 2 ^ 55 ≤ (2 * q - 1) * 2 ^ 56 * 2 ^ 57 := by gcongr; omega
        _ < 2 ^ W := hWfit)
  have hcst : momentCst W q (2 ^ 56) (evMomentRow W q) c (2 ^ 114) =
      packSlots W q fun v ↦ 2 ^ 114 + ∑ u ∈ range q, n (v + (q - 1) - u) * c - 2 ^ 56 * c := by
    unfold momentCst
    rw [Nat.add_eq, Nat.sub_eq, hcwin, constSlots_eq hW0, constSlots_eq hW0, packSlots_add,
      packSlots_sub]
    intro v _
    omega
  have hwinsum : ∀ v < q, (∑ u ∈ range q, (n (v + (q - 1) - u) : ℤ)) < 2 ^ 56 := fun v hv ↦ by
    have := (ResidualRows.window_sum_le q n hv).trans_lt hsum
    exact_mod_cast this
  have habs : ∀ v < q, |∑ u ∈ range q, (n (v + (q - 1) - u) : ℤ) * y u| ≤
      (∑ u ∈ range q, (n (v + (q - 1) - u) : ℤ)) * 2 ^ 56 := fun v _ ↦ by
    rw [sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u hu ↦ ?_)
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hyb u (mem_range.mp hu)).le (Int.natCast_nonneg _)
  have hle : ∀ v < q, ∑ u ∈ range q, n (v + (q - 1) - u) * yn u ≤
      2 ^ 56 * yn v + (2 ^ 114 + ∑ u ∈ range q, n (v + (q - 1) - u) * c - 2 ^ 56 * c) := by
    intro v hv
    have hc56' : 2 ^ 56 * c ≤ 2 ^ 114 + ∑ u ∈ range q, n (v + (q - 1) - u) * c := by omega
    have key : (∑ u ∈ range q, (n (v + (q - 1) - u) : ℤ) * y u) ≤ 2 ^ 56 * y v + 2 ^ 114 := by
      have h2 := abs_lt.mp (hyb v hv)
      have h3 := hwinsum v hv
      have h4 : (∑ u ∈ range q, (n (v + (q - 1) - u) : ℤ)) * 2 ^ 56 ≤ 2 ^ 56 * 2 ^ 56 := by
        nlinarith
      linarith [(abs_le.mp (habs v hv)).2]
    have e1 : ((∑ u ∈ range q, n (v + (q - 1) - u) * yn u : ℕ) : ℤ) =
        ∑ u ∈ range q, (n (v + (q - 1) - u) : ℤ) * y u +
          c * ∑ u ∈ range q, (n (v + (q - 1) - u) : ℤ) := by
      push_cast
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun u hu ↦ by
        simp only [yn]; rw [hys u (mem_range.mp hu)]; ring
    have : ((∑ u ∈ range q, n (v + (q - 1) - u) * yn u : ℕ) : ℤ) ≤
        ((2 ^ 56 * yn v + (2 ^ 114 + ∑ u ∈ range q, n (v + (q - 1) - u) * c - 2 ^ 56 * c) : ℕ) :
          ℤ) := by
      rw [e1, Nat.cast_add, Nat.cast_sub hc56']
      push_cast
      simp only [yn]
      rw [hys v hv, ← sum_mul]
      linarith
    exact_mod_cast this
  have happ := laurentApply_eq (W := W) (q := q) (a := 2 ^ 56) (b := 2 ^ 57) (c0 := 2 ^ 56)
    (n := n) (y := yn) hnb hyn hWfit hle
  have hval : ∀ v < q, ((2 ^ 56 * yn v + (2 ^ 114 + ∑ u ∈ range q, n (v + (q - 1) - u) * c -
      2 ^ 56 * c) - ∑ u ∈ range q, n (v + (q - 1) - u) * yn u : ℕ) : ℤ) =
      2 ^ 114 + 2 ^ 56 * y v - ∑ u ∈ range q, (n (v + (q - 1) - u) : ℤ) * y u := by
    intro v hv
    have hc56' : 2 ^ 56 * c ≤ 2 ^ 114 + ∑ u ∈ range q, n (v + (q - 1) - u) * c := by omega
    rw [Nat.cast_sub (hle v hv), Nat.cast_add, Nat.cast_sub hc56']
    push_cast
    simp only [yn]
    rw [hys v hv]
    have : ∑ u ∈ range q, (n (v + (q - 1) - u) : ℤ) * (slot W u Y : ℤ) =
        ∑ u ∈ range q, (n (v + (q - 1) - u) : ℤ) * y u +
          c * ∑ u ∈ range q, (n (v + (q - 1) - u) : ℤ) := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun u hu ↦ by rw [hys u (mem_range.mp hu)]; ring
    rw [this, ← sum_mul]
    ring
  have hrange : ∀ v < q, 2 ^ 114 + 2 ^ 56 * y v -
      ∑ u ∈ range q, (n (v + (q - 1) - u) : ℤ) * y u < 2 ^ W := by
    intro v hv
    have h2 := abs_lt.mp (hyb v hv)
    have h3 := hwinsum v hv
    have h4 : (∑ u ∈ range q, (n (v + (q - 1) - u) : ℤ)) * 2 ^ 56 ≤ 2 ^ 56 * 2 ^ 56 := by
      nlinarith
    rw [hW]
    linarith [(abs_le.mp (habs v hv)).1]
  rw [hcst, hYp, show evMomentRow W q = packSlots W (2 * q - 1) n from rfl, happ]
  have hlt : ∀ v < q, 2 ^ 56 * yn v + (2 ^ 114 + ∑ u ∈ range q, n (v + (q - 1) - u) * c -
      2 ^ 56 * c) - ∑ u ∈ range q, n (v + (q - 1) - u) * yn u < 2 ^ W := fun v hv ↦ by
    have := hrange v hv
    rw [← hval v hv] at this
    exact_mod_cast this
  refine ⟨packSlots_lt hlt, fun v hv ↦ ?_⟩
  rw [slot_packed_eq hlt, ite_eq_left hv, hval v hv]

/-! ### Pairings -/

/-- **The pairing of two rows.** For rows with slots `c + ξ_t` (at most `A`) and `d + u_v` (at
most `B`) of width `Wo`, `evGramN` is `∑_t ξ_t u_{q-1-t} + 2^(Wo-2)` when that sum is at most
`2^(Wo-2)` in absolute value. -/
theorem cast_evGramN {q c d A B X U : ℕ} {ξ u : ℕ → ℤ}
    (hX : X < 2 ^ (R.Wo * q)) (hU : U < 2 ^ (R.Wo * q))
    (hξ : ∀ t < q, (slot R.Wo t X : ℤ) = c + ξ t) (hu : ∀ v < q, (slot R.Wo v U : ℤ) = d + u v)
    (hA : ∀ t < q, slot R.Wo t X ≤ A) (hB : ∀ v < q, slot R.Wo v U ≤ B)
    (hW : q * A * B < 2 ^ R.Wo) (hWA : q * A * 1 < 2 ^ R.Wo) (hWB : q * B * 1 < 2 ^ R.Wo)
    (hs : |∑ t ∈ range q, ξ t * u (q - 1 - t)| ≤ 2 ^ (R.Wo - 2)) :
    (evGramN R q c d X U : ℤ) = ∑ t ∈ range q, ξ t * u (q - 1 - t) + 2 ^ (R.Wo - 2) := by
  have hval := laurentGramValue_eq (W := R.Wo) (q := q) (c := c) (d := d) (A := A) (B := B)
    (x := fun t ↦ slot R.Wo t X) (u' := fun v ↦ slot R.Wo v U) ξ u hA hB hW hWA hWB hξ hu
  rw [packSlots_slot hX, packSlots_slot hU] at hval
  unfold laurentGramValue at hval
  unfold evGramN
  have hnn : 0 ≤ ((laurentPairSlot R.Wo q X U : ℕ) : ℤ) + q * c * d + 2 ^ (R.Wo - 2) -
      (d * laurentRowSum R.Wo q X + c * laurentRowSum R.Wo q U : ℕ) := by
    push_cast; linarith [(abs_le.mp hs).1]
  rw [Nat.sub_eq, Nat.cast_sub (by
    have : ((d * laurentRowSum R.Wo q X + c * laurentRowSum R.Wo q U : ℕ) : ℤ) ≤
        ((laurentPairSlot R.Wo q X U + q * c * d + 2 ^ (R.Wo - 2) : ℕ) : ℤ) := by
      push_cast at hnn ⊢; linarith
    exact_mod_cast this)]
  simp only [Nat.add_eq, Nat.mul_eq]
  push_cast
  linarith

/-- The velocity pairing from the three component pairings. -/
theorem cast_evVelPairOf (hP : EvPParamSpec R) {xi u : ℕ → ℕ} {G : ℕ → ℤ}
    (hG : ∀ k < 3, (evGramN R (evRLen k) R.cr R.dR (xi k) (u k) : ℤ) = G k + 2 ^ (R.Wo - 2))
    (hb : ∀ k < 3, |G k| ≤ 2 ^ 187) :
    (evVelPairOf R xi u : ℤ) = G 0 - G 1 - G 2 + 2 ^ (R.Wo - 2) := by
  have h0 := hG 0 (by norm_num); have h1 := hG 1 (by norm_num); have h2 := hG 2 (by norm_num)
  change (evGramN R 601 R.cr R.dR (xi 0) (u 0) : ℤ) = _ at h0
  change (evGramN R 601 R.cr R.dR (xi 1) (u 1) : ℤ) = _ at h1
  change (evGramN R 602 R.cr R.dR (xi 2) (u 2) : ℤ) = _ at h2
  have b0 := abs_le.mp (hb 0 (by norm_num)); have b1 := abs_le.mp (hb 1 (by norm_num))
  have b2 := abs_le.mp (hb 2 (by norm_num))
  unfold evVelPairOf
  rw [Nat.sub_eq, Nat.add_eq, Nat.add_eq]
  rw [hP.Wo] at h0 h1 h2 ⊢
  rw [Nat.cast_sub (by
    have : ((evGramN R 601 R.cr R.dR (xi 1) (u 1) + evGramN R 602 R.cr R.dR (xi 2) (u 2) : ℕ) :
        ℤ) ≤ ((evGramN R 601 R.cr R.dR (xi 0) (u 0) + 2 ^ (192 - 1) : ℕ) : ℤ) := by
      push_cast; rw [h0, h1, h2]; norm_num; linarith
    exact_mod_cast this)]
  push_cast
  rw [h0, h1, h2]
  norm_num
  ring

/-- The pressure pairing from the two component pairings. -/
theorem cast_evPressPairOf (hP : EvPParamSpec R) {y v : ℕ → ℕ} {G : ℕ → ℤ}
    (hG : ∀ k < 2, (evGramN R 301 R.cp R.dP (y k) (v k) : ℤ) = G k + 2 ^ (R.Wo - 2))
    (hb : ∀ k < 2, |G k| ≤ 2 ^ 187) :
    (evPressPairOf R y v : ℤ) = G 0 - G 1 + 2 ^ (R.Wo - 2) := by
  have h0 := hG 0 (by norm_num); have h1 := hG 1 (by norm_num)
  have b0 := abs_le.mp (hb 0 (by norm_num)); have b1 := abs_le.mp (hb 1 (by norm_num))
  unfold evPressPairOf
  rw [Nat.sub_eq, Nat.add_eq]
  rw [hP.Wo] at h0 h1 ⊢
  rw [Nat.cast_sub (by
    have : ((evGramN R 301 R.cp R.dP (y 1) (v 1) : ℕ) : ℤ) ≤
        ((evGramN R 301 R.cp R.dP (y 0) (v 0) + 2 ^ (192 - 2) : ℕ) : ℤ) := by
      push_cast; rw [h0, h1]; norm_num; linarith
    exact_mod_cast this)]
  push_cast
  rw [h0, h1]
  ring

/-- The mixed pairing from the two component pairings. -/
theorem cast_evMixPairOf (hP : EvPParamSpec R) {xi vw : ℕ → ℕ} {G : ℕ → ℤ}
    (hG : ∀ k < 2, (evGramN R 601 R.cr R.dM (xi k) (vw k) : ℤ) = G k + 2 ^ (R.Wo - 2))
    (hb : ∀ k < 2, |G k| ≤ 2 ^ 187) :
    (evMixPairOf R xi vw : ℤ) = G 0 - G 1 + 2 ^ (R.Wo - 2) := by
  have h0 := hG 0 (by norm_num); have h1 := hG 1 (by norm_num)
  have b0 := abs_le.mp (hb 0 (by norm_num)); have b1 := abs_le.mp (hb 1 (by norm_num))
  unfold evMixPairOf
  rw [Nat.sub_eq, Nat.add_eq]
  rw [hP.Wo] at h0 h1 ⊢
  rw [Nat.cast_sub (by
    have : ((evGramN R 601 R.cr R.dM (xi 1) (vw 1) : ℕ) : ℤ) ≤
        ((evGramN R 601 R.cr R.dM (xi 0) (vw 0) + 2 ^ (192 - 2) : ℕ) : ℤ) := by
      push_cast; rw [h0, h1]; norm_num; linarith
    exact_mod_cast this)]
  push_cast
  rw [h0, h1]
  ring

/-- The squared norm of the residual rows from the three component pairings. -/
theorem cast_evVelNormOf (hP : EvPParamSpec R) {xi : ℕ → ℕ} {G : ℕ → ℤ}
    (hG : ∀ k < 3, (evGramN R (evRLen k) R.cr R.cr (xi k) (xi k) : ℤ) = G k + 2 ^ (R.Wo - 2))
    (hb : ∀ k < 3, |G k| ≤ 2 ^ 187) :
    (evVelNormOf R xi : ℤ) = G 0 - G 1 - G 2 + 2 ^ (R.Wo - 2) := by
  have h0 := hG 0 (by norm_num); have h1 := hG 1 (by norm_num); have h2 := hG 2 (by norm_num)
  change (evGramN R 601 R.cr R.cr (xi 0) (xi 0) : ℤ) = _ at h0
  change (evGramN R 601 R.cr R.cr (xi 1) (xi 1) : ℤ) = _ at h1
  change (evGramN R 602 R.cr R.cr (xi 2) (xi 2) : ℤ) = _ at h2
  have b0 := abs_le.mp (hb 0 (by norm_num)); have b1 := abs_le.mp (hb 1 (by norm_num))
  have b2 := abs_le.mp (hb 2 (by norm_num))
  unfold evVelNormOf
  rw [Nat.sub_eq, Nat.add_eq, Nat.add_eq]
  rw [hP.Wo] at h0 h1 h2 ⊢
  rw [Nat.cast_sub (by
    have : ((evGramN R 601 R.cr R.cr (xi 1) (xi 1) + evGramN R 602 R.cr R.cr (xi 2) (xi 2) : ℕ) :
        ℤ) ≤ ((evGramN R 601 R.cr R.cr (xi 0) (xi 0) + 2 ^ (192 - 1) : ℕ) : ℤ) := by
      push_cast; rw [h0, h1, h2]; norm_num; linarith
    exact_mod_cast this)]
  push_cast
  rw [h0, h1, h2]
  norm_num
  ring

/-- The squared norm of the pressure rows from the two component pairings. -/
theorem cast_evPressNormOf (hP : EvPParamSpec R) {y : ℕ → ℕ} {G : ℕ → ℤ}
    (hG : ∀ k < 2, (evGramN R 301 R.cp R.cp (y k) (y k) : ℤ) = G k + 2 ^ (R.Wo - 2))
    (hb : ∀ k < 2, |G k| ≤ 2 ^ 187) :
    (evPressNormOf R y : ℤ) = G 0 - G 1 + 2 ^ (R.Wo - 2) := by
  have h0 := hG 0 (by norm_num); have h1 := hG 1 (by norm_num)
  have b0 := abs_le.mp (hb 0 (by norm_num)); have b1 := abs_le.mp (hb 1 (by norm_num))
  unfold evPressNormOf
  rw [Nat.sub_eq, Nat.add_eq]
  rw [hP.Wo] at h0 h1 ⊢
  rw [Nat.cast_sub (by
    have : ((evGramN R 301 R.cp R.cp (y 1) (y 1) : ℕ) : ℤ) ≤
        ((evGramN R 301 R.cp R.cp (y 0) (y 0) + 2 ^ (192 - 2) : ℕ) : ℤ) := by
      push_cast; rw [h0, h1]; norm_num; linarith
    exact_mod_cast this)]
  push_cast
  rw [h0, h1]
  ring

end NavierStokes.Nonuniqueness.EvenResidual
