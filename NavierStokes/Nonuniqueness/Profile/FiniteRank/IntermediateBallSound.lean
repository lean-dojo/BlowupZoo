/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateBallNodes
public import CAS.Numerics.PackedLinearAlgebra
public import NavierStokes.Nonuniqueness.Determinant.ResidualKernelSpec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import PDE.Analysis.Scalar.ElementaryBounds

/-!
# The intermediate fields at the nodes of the ball rule: the angles and the modes

At the node `r = 32 u / v` (`0 < u`, `0 < v`) the compactified radius is
`β = arctan (r / 22) = arctan (16u / (11v))` (`ballNodeBeta`), with the rational
`cos 2β = (121 v² - 256 u²) / D` and `sin 2β = 352 u v / D`, `D = 121 v² + 256 u²`
(`cos_two_mul_ballNodeBeta`, `sin_two_mul_ballNodeBeta`), and the weight
`cos² β / sin β = 121 v² / (16 u √D)` (`cos_sq_div_sin_ballNodeBeta`). The biased base
`ballNodeCos`, `ballNodeSin` of the rotation is within one unit of `2^100 (cos 2β, sin 2β)`
(`abs_ballNodeCos_sub_le`, `abs_ballNodeSin_sub_le`), so slot `m` of the mode row is within `4m`
of `2^100 cos 2mβ`, biased by `2^102` (`abs_slot_ballModeRows_sub_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open CAS.Numerics

variable {u v : ℕ}

/-- The compactified radius `arctan (r / 22)` of the node `r = 32 u / v`. -/
def ballNodeBeta (u v : ℕ) : ℝ := Real.arctan (16 * u / (11 * v))

/-- `D = 121 v² + 256 u²` as a real number. -/
theorem ballNodeDen_cast (u v : ℕ) :
    (ballNodeDen u v : ℝ) = 121 * (v : ℝ) ^ 2 + 256 * (u : ℝ) ^ 2 := by
  simp only [ballNodeDen, Nat.add_eq, Nat.mul_eq]; push_cast; ring

private theorem one_add_sq_t (hv : 0 < v) :
    1 + (16 * (u : ℝ) / (11 * v)) ^ 2 =
      (121 * (v : ℝ) ^ 2 + 256 * (u : ℝ) ^ 2) / (121 * v ^ 2) := by
  have : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  field_simp
  ring

/-- The double compactified rational node has cosine `(121v² - 256u²) / (121v² + 256u²)` for
positive denominator `v`. -/
theorem cos_two_mul_ballNodeBeta (hv : 0 < v) :
    Real.cos (2 * ballNodeBeta u v) =
      (121 * (v : ℝ) ^ 2 - 256 * (u : ℝ) ^ 2) / (121 * v ^ 2 + 256 * u ^ 2) := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  have hD : (121 * (v : ℝ) ^ 2 + 256 * (u : ℝ) ^ 2) ≠ 0 := by positivity
  rw [ballNodeBeta, Real.cos_two_mul, Real.cos_sq_arctan, one_add_sq_t hv]
  field_simp
  ring

/-- The double compactified rational node has sine `352uv / (121v² + 256u²)` for positive
denominator `v`. -/
theorem sin_two_mul_ballNodeBeta (hv : 0 < v) :
    Real.sin (2 * ballNodeBeta u v) = 352 * u * v / (121 * (v : ℝ) ^ 2 + 256 * (u : ℝ) ^ 2) := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  have hD : (121 * (v : ℝ) ^ 2 + 256 * (u : ℝ) ^ 2) ≠ 0 := by positivity
  rw [ballNodeBeta, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have h1 : 0 < 1 + (16 * (u : ℝ) / (11 * v)) ^ 2 := by positivity
  have hs := Real.sq_sqrt h1.le
  have hs0 : Real.sqrt (1 + (16 * (u : ℝ) / (11 * v)) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  rw [show 2 * (16 * (u : ℝ) / (11 * v) / Real.sqrt (1 + (16 * u / (11 * v)) ^ 2)) *
      (1 / Real.sqrt (1 + (16 * u / (11 * v)) ^ 2)) =
      2 * (16 * (u : ℝ) / (11 * v)) / (Real.sqrt (1 + (16 * u / (11 * v)) ^ 2)) ^ 2 by
    field_simp, hs, one_add_sq_t hv]
  field_simp
  ring

/-- `cos² β / sin β = 121 v² / (16 u √D)`. -/
theorem cos_sq_div_sin_ballNodeBeta (hu : 0 < u) (hv : 0 < v) :
    Real.cos (ballNodeBeta u v) ^ 2 / Real.sin (ballNodeBeta u v) =
      121 * (v : ℝ) ^ 2 / (16 * u * Real.sqrt (121 * (v : ℝ) ^ 2 + 256 * (u : ℝ) ^ 2)) := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have hsq : Real.sqrt (1 + (16 * (u : ℝ) / (11 * v)) ^ 2) =
      Real.sqrt (121 * (v : ℝ) ^ 2 + 256 * (u : ℝ) ^ 2) / (11 * v) := by
    rw [one_add_sq_t hv, Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ 121 * v ^ 2),
      show (121 : ℝ) * v ^ 2 = (11 * v) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hD : 0 < Real.sqrt (121 * (v : ℝ) ^ 2 + 256 * (u : ℝ) ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hD2 := Real.sq_sqrt (show (0 : ℝ) ≤ 121 * (v : ℝ) ^ 2 + 256 * (u : ℝ) ^ 2 by positivity)
  rw [ballNodeBeta, Real.cos_sq_arctan, Real.sin_arctan, hsq, one_add_sq_t hv]
  field_simp
  rw [hD2]

/-! ### The base of the rotation -/

/-- The integer trigonometric denominator is positive whenever the radial node denominator is
positive. -/
theorem ballNodeDen_pos (hv : 0 < v) : 0 < ballNodeDen u v := by
  have : (0 : ℝ) < ballNodeDen u v := by
    rw [ballNodeDen_cast]; have : (0 : ℝ) < v := by exact_mod_cast hv
    positivity
  exact_mod_cast this

/-- The biased cosine of the base is within one unit of `2^102 + 2^100 cos 2β`. -/
theorem abs_ballNodeCos_sub_le (hv : 0 < v) :
    |(ballNodeCos u v : ℝ) - 2 ^ 102 - 2 ^ 100 * Real.cos (2 * ballNodeBeta u v)| ≤ 1 := by
  have hD := ballNodeDen_pos (u := u) hv
  have hle : 2 ^ 100 * (256 * (u * u)) ≤ 2 ^ 102 * ballNodeDen u v + 2 ^ 100 * (121 * (v * v)) := by
    have : 256 * (u * u) ≤ 4 * ballNodeDen u v := by
      simp only [ballNodeDen, Nat.add_eq, Nat.mul_eq]; nlinarith
    nlinarith
  have hc : (ballNodeCos u v : ℕ) = (2 ^ 102 * ballNodeDen u v + 2 ^ 100 * (121 * (v * v)) -
      2 ^ 100 * (256 * (u * u))) / ballNodeDen u v := rfl
  have h := PDE.Analysis.abs_natCast_div_sub_le (2 ^ 102 * ballNodeDen u v +
      2 ^ 100 * (121 * (v * v)) - 2 ^ 100 * (256 * (u * u))) _ hD
  rw [← hc] at h
  rw [cos_two_mul_ballNodeBeta hv]
  have hD' : (ballNodeDen u v : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have e : ((2 ^ 102 * ballNodeDen u v + 2 ^ 100 * (121 * (v * v)) -
      2 ^ 100 * (256 * (u * u)) : ℕ) : ℝ) / ballNodeDen u v =
      2 ^ 102 + 2 ^ 100 * ((121 * (v : ℝ) ^ 2 - 256 * (u : ℝ) ^ 2) /
        (121 * v ^ 2 + 256 * u ^ 2)) := by
    rw [Nat.cast_sub hle, ← ballNodeDen_cast]
    push_cast
    field_simp
    rw [ballNodeDen_cast]
    ring
  rw [e] at h
  convert h using 2
  ring

/-- The biased sine of the base is within one unit of `2^102 + 2^100 sin 2β`. -/
theorem abs_ballNodeSin_sub_le (hv : 0 < v) :
    |(ballNodeSin u v : ℝ) - 2 ^ 102 - 2 ^ 100 * Real.sin (2 * ballNodeBeta u v)| ≤ 1 := by
  have hD := ballNodeDen_pos (u := u) hv
  have hc : (ballNodeSin u v : ℕ) = (2 ^ 102 * ballNodeDen u v + 2 ^ 100 * (352 * (u * v))) /
      ballNodeDen u v := rfl
  have h := PDE.Analysis.abs_natCast_div_sub_le
    (2 ^ 102 * ballNodeDen u v + 2 ^ 100 * (352 * (u * v))) _ hD
  rw [← hc] at h
  rw [sin_two_mul_ballNodeBeta hv]
  have hD' : (ballNodeDen u v : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have e : ((2 ^ 102 * ballNodeDen u v + 2 ^ 100 * (352 * (u * v)) : ℕ) : ℝ) / ballNodeDen u v =
      2 ^ 102 + 2 ^ 100 * (352 * u * v / (121 * (v : ℝ) ^ 2 + 256 * (u : ℝ) ^ 2)) := by
    rw [← ballNodeDen_cast]
    push_cast
    field_simp
    ring
  rw [e] at h
  convert h using 2
  ring

/-! ### The modes -/

/-- The biased iterates of the rotation stay below `2^103` and within `4m` of
`2^102 + 2^100 cos 2mβ`. -/
theorem ballMode_approx (hv : 0 < v) {m : ℕ} (hm : m ≤ 300) :
    |((rotationIterate 100 (2 ^ 102) (ballNodeCos u v) (ballNodeSin u v) m).1 : ℝ) - 2 ^ 102 -
        2 ^ 100 * Real.cos (m * (2 * ballNodeBeta u v))| ≤ 4 * (m : ℝ) ∧
      (rotationIterate 100 (2 ^ 102) (ballNodeCos u v) (ballNodeSin u v) m).1 < 2 ^ 103 ∧
      (rotationIterate 100 (2 ^ 102) (ballNodeCos u v) (ballNodeSin u v) m).2 < 2 ^ 103 := by
  have h := rotationIterate_approx (p := 100) (b := 2 ^ 102) (U := ballNodeCos u v)
    (V := ballNodeSin u v) (φ := 2 * ballNodeBeta u v) rfl
    (by rw [show ((2 ^ 102 : ℕ) : ℝ) = 2 ^ 102 by norm_num]; exact abs_ballNodeCos_sub_le hv)
    (by rw [show ((2 ^ 102 : ℕ) : ℝ) = 2 ^ 102 by norm_num]; exact abs_ballNodeSin_sub_le hv)
    (k := m) (by have : m ≤ 300 := hm; calc 20 * m ≤ 20 * 300 := by omega
                                             _ ≤ 2 ^ 100 := by norm_num)
  refine ⟨by rw [show ((2 ^ 102 : ℕ) : ℝ) = 2 ^ 102 by norm_num] at h; exact h.1,
    by have := h.2.2.1; omega, by have := h.2.2.2; omega⟩

/-- Each of the first 301 packed cosine-mode words is the cosine component of the specified integer
rotation recurrence at scale `2^100`. -/
theorem slot_ballModeRows (hv : 0 < v) {m : ℕ} (hm : m < 301) :
    slot 104 m (ballModeRows u v).1 =
      (rotationIterate 100 (2 ^ 102) (ballNodeCos u v) (ballNodeSin u v) m).1 := by
  unfold ballModeRows
  rw [rotationRowsStrict_eq]
  refine slot_rotationRows_fst (fun k hk ↦ ?_) hm
  have := ballMode_approx (u := u) hv (m := k) (by omega)
  exact ⟨this.2.1.trans (by norm_num), this.2.2.trans (by norm_num)⟩

/-- **The modes at the node**: slot `m` of the mode row, less its bias `2^102`, is within `4m` of
`2^100 cos 2mβ`. -/
theorem abs_slot_ballModeRows_sub_le (hv : 0 < v) {m : ℕ} (hm : m ≤ 300) :
    |((slot 104 m (ballModeRows u v).1 : ℕ) : ℝ) - 2 ^ 102 -
        2 ^ 100 * Real.cos (2 * m * ballNodeBeta u v)| ≤ 4 * (m : ℝ) := by
  rw [slot_ballModeRows hv (by omega)]
  have := (ballMode_approx (u := u) hv hm).1
  rwa [show (m : ℝ) * (2 * ballNodeBeta u v) = 2 * m * ballNodeBeta u v by ring] at this

/-! ### The wide rows and the first stage -/

/-- The wide coefficient rows are the spread narrow rows (`wideRowsSpec`, checked by
`decide +kernel` in `FiniteRank/IntermediateWideRows`). -/
def WideRowsSpec : Prop := ∀ k : Fin 3, ∀ m < 301, intermediateWideRow k m = spreadTableRow k m

/-- Adding a repeated constant to a fitted row adds that constant to each slot when the individual
slot sums cannot carry. -/
theorem slot_add_constSlots_of_lt {w n x c : ℕ} (hw : 0 < w) (hx : x < 2 ^ (w * n))
    (hc : ∀ k < n, slot w k x + c < 2 ^ w) {k : ℕ} (hk : k < n) :
    slot w k (x + constSlots w n c) = slot w k x + c := by
  have hc' : c < 2 ^ w := by have := hc 0 (by omega); omega
  have hz : constSlots w n c < 2 ^ (w * n) := by
    rw [constSlots_eq hw]; exact packSlots_lt fun _ _ ↦ hc'
  have hs : ∀ j < n, slot w j (constSlots w n c) = c := fun j hj ↦ by
    rw [constSlots_eq hw, slot_packed_eq (fun _ _ ↦ hc'), ite_eq_left hj]
  rw [(slot_add_of_lt hx hz fun j hj ↦ by rw [hs j hj]; exact hc j hj).1 k hk, hs k hk]

/-- Spreading the intermediate table from 25-bit to 135-bit slots preserves every signed
coefficient. -/
theorem signedSlot_spreadTableRow (k : Fin 3) (m : ℕ) {t : ℕ} (ht : t < 2850) :
    signedSlot 135 t (spreadTableRow k m) = signedSlot 25 t (intermediateTableRow k m) := by
  have hwin : slotWindow 25 2850 0 (intermediateTableRow k m) < 2 ^ (25 * 2850) := by
    unfold slotWindow
    exact lt_of_le_of_lt Nat.and_le_right (by rw [slotMask_eq]; omega)
  have hsp : spread 25 135 12 (slotWindow 25 2850 0 (intermediateTableRow k m)) <
      2 ^ (135 * 2850) :=
    Determinant.ResidualKernel.spread_lt (by norm_num) (by norm_num) hwin
  have hs : ∀ q < 2850, slot 135 q (spread 25 135 12
      (slotWindow 25 2850 0 (intermediateTableRow k m))) =
      slot 25 q (intermediateTableRow k m) := fun q hq ↦ by
    rw [Determinant.ResidualKernel.slot_spread (by norm_num) (by norm_num) hwin hq,
      slot_slotWindow hq, Nat.add_zero]
  unfold spreadTableRow signedSlot
  rw [show ∀ a b : ℕ, a.add b = a + b from fun _ _ ↦ rfl,
    slot_add_constSlots_of_lt (by norm_num) hsp (fun q hq ↦ by
      rw [hs q hq]; have := slot_lt 25 q (intermediateTableRow k m); omega) ht, hs t ht]
  rw [show slotBias 135 = 2 ^ 134 from slotBias_succ 134, show slotBias 25 = 2 ^ 24 from
    slotBias_succ 24]
  have := slot_lt 25 t (intermediateTableRow k m)
  push_cast [Nat.cast_sub (show 2 ^ 24 ≤ 2 ^ 134 by norm_num)]
  ring

/-- The signed mode value at the node. -/
def ballModeVal (u v m : ℕ) : ℤ := (slot 104 m (ballModeRows u v).1 : ℤ) - 2 ^ 102

/-- At each rational radial node, mode `m ≤ 300` approximates `2^100 cos(2mβ)` with integer error at
most `4m`. -/
theorem abs_ballModeVal_sub_le (hv : 0 < v) {m : ℕ} (hm : m ≤ 300) :
    |(ballModeVal u v m : ℝ) - 2 ^ 100 * Real.cos (2 * m * ballNodeBeta u v)| ≤ 4 * (m : ℝ) := by
  have := abs_slot_ballModeRows_sub_le (u := u) hv hm
  rw [ballModeVal, Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
  exact this

/-- Every decoded radial mode through index 300 has magnitude at most `2^101`. -/
theorem abs_ballModeVal_le (hv : 0 < v) {m : ℕ} (hm : m ≤ 300) : |ballModeVal u v m| ≤ 2 ^ 101 := by
  have h := abs_ballModeVal_sub_le (u := u) hv hm
  have hc := Real.abs_cos_le_one (2 * m * ballNodeBeta u v)
  have hm' : (m : ℝ) ≤ 300 := by exact_mod_cast hm
  have : |(ballModeVal u v m : ℝ)| ≤ 2 ^ 101 := by
    have h2 : |(2 : ℝ) ^ 100 * Real.cos (2 * m * ballNodeBeta u v)| ≤ 2 ^ 100 := by
      rw [abs_mul, abs_of_pos (by positivity)]; nlinarith
    calc |(ballModeVal u v m : ℝ)| ≤ |(ballModeVal u v m : ℝ) - 2 ^ 100 * Real.cos (2 * m *
          ballNodeBeta u v)| + |(2 : ℝ) ^ 100 * Real.cos (2 * m * ballNodeBeta u v)| := by
          have := abs_sub_abs_le_abs_sub (ballModeVal u v m : ℝ)
            (2 ^ 100 * Real.cos (2 * m * ballNodeBeta u v)); linarith
      _ ≤ 4 * 300 + 2 ^ 100 := by linarith
      _ ≤ 2 ^ 101 := by norm_num
  exact_mod_cast this

/-- **The first stage at the node.** Slot `t` of `ballFirstStage k u v` is the combination of the
coefficients of the row `t` with the mode values. -/
theorem signedSlot_ballFirstStage (hW : WideRowsSpec) (hv : 0 < v) (k : Fin 3) {t : ℕ}
    (ht : t < 2850) :
    signedSlot 135 t (ballFirstStage k u v) =
      ∑ m ∈ Finset.range 301, ballModeVal u v m * signedSlot 25 t (intermediateTableRow k m) := by
  have hrow : ∀ m ∈ Finset.range 301, signedSlot 135 t (intermediateWideRow k m) =
      signedSlot 25 t (intermediateTableRow k m) := fun m hm ↦ by
    rw [hW k m (Finset.mem_range.mp hm), signedSlot_spreadTableRow k m ht]
  unfold ballFirstStage
  rw [signedSlot_packedRowCombination (fun m hm ↦ intermediateWideRow_lt k hm) (fun q hq ↦ ?_) ht]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [hrow m hm, ballModeVal]
    push_cast
    rfl
  · refine fitsSlot_sum_mul (a := 2 ^ 101) (b := 2 ^ 24) (fun m hm ↦ ?_) (fun m hm ↦ ?_)
      (by norm_num)
    · have h := abs_ballModeVal_le (u := u) hv (m := m) (by omega)
      have e : ((slot 104 m (ballModeRows u v).1 : ℤ) - ((2 ^ 102 : ℕ) : ℤ)) =
          ballModeVal u v m := by
        rw [ballModeVal, Nat.cast_pow, Nat.cast_ofNat]
      rw [e]
      rw [Int.abs_eq_natAbs] at h
      exact_mod_cast h
    · have h1 : signedSlot 135 q (intermediateWideRow k m) =
          signedSlot 25 q (intermediateTableRow k m) := by
        rw [hW k m hm, signedSlot_spreadTableRow k m hq]
      rw [h1]
      have h2 := slot_lt 25 q (intermediateTableRow k m)
      unfold signedSlot
      rw [show slotBias 25 = 2 ^ 24 from slotBias_succ 24]
      omega

/-! ### The weight -/

/-- The weight `2^79 cos² β / sin β` of the node. -/
def ballWeightExact (u v : ℕ) : ℝ :=
  2 ^ 79 * (121 * (v : ℝ) ^ 2 / (16 * u * Real.sqrt (121 * (v : ℝ) ^ 2 + 256 * (u : ℝ) ^ 2)))

/-- The integer radial node weight differs from its exact expression by at most two units for
positive node numerator and denominator. -/
theorem abs_ballWeight_sub_le (hu : 0 < u) (hv : 0 < v) :
    |(ballWeight u v : ℝ) - ballWeightExact u v| ≤ 2 := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  set D : ℝ := 121 * (v : ℝ) ^ 2 + 256 * (u : ℝ) ^ 2 with hDdef
  have hD : 0 < D := by positivity
  have hx : ((121 * (v * v)) * (121 * (v * v)) * 2 ^ 158 : ℕ) / ((256 * (u * u)) *
      ballNodeDen u v) = Nat.div (Nat.mul (Nat.mul (Nat.mul 121 (Nat.mul v v))
        (Nat.mul 121 (Nat.mul v v))) (2 ^ 158)) (Nat.mul (Nat.mul 256 (Nat.mul u u))
        (ballNodeDen u v)) := rfl
  set X := Nat.div (Nat.mul (Nat.mul (Nat.mul 121 (Nat.mul v v)) (Nat.mul 121 (Nat.mul v v)))
    (2 ^ 158)) (Nat.mul (Nat.mul 256 (Nat.mul u u)) (ballNodeDen u v)) with hXdef
  have hW : ballWeight u v = Nat.sqrt X := rfl
  have hden : (0 : ℝ) < ((256 * (u * u)) * ballNodeDen u v : ℕ) := by
    have := ballNodeDen_pos (u := u) hv
    have : 0 < (256 * (u * u)) * ballNodeDen u v := by positivity
    exact_mod_cast this
  set x : ℝ := (((121 * (v * v)) * (121 * (v * v)) * 2 ^ 158 : ℕ) : ℝ) /
    ((256 * (u * u)) * ballNodeDen u v : ℕ)
  have hxX := PDE.Analysis.abs_natCast_div_sub_le ((121 * (v * v)) * (121 * (v * v)) * 2 ^ 158)
    ((256 * (u * u)) * ballNodeDen u v) (by exact_mod_cast hden)
  rw [hx] at hxX
  change |(X : ℝ) - x| ≤ 1 at hxX
  have hex : ballWeightExact u v = Real.sqrt x := by
    unfold ballWeightExact
    rw [show x = (2 ^ 79 * (121 * (v : ℝ) ^ 2 / (16 * u * Real.sqrt D))) ^ 2 by
      simp only [x]; push_cast [ballNodeDen_cast]
      have hs := Real.sq_sqrt hD.le
      field_simp
      rw [hs]; ring]
    rw [Real.sqrt_sq (by positivity)]
  rw [hW, hex]
  have h1 := Real.nat_sqrt_le_real_sqrt (a := X)
  have h2 := Real.real_sqrt_le_nat_sqrt_succ (a := X)
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have h3 : Real.sqrt x ≤ Real.sqrt ((X : ℝ) + 1) := Real.sqrt_le_sqrt (by
    rw [abs_le] at hxX; linarith [hxX.1])
  have h4 : Real.sqrt (X : ℝ) ≤ Real.sqrt x + 1 := by
    have h5 : (X : ℝ) ≤ x + 1 := by rw [abs_le] at hxX; linarith [hxX.2]
    calc Real.sqrt (X : ℝ) ≤ Real.sqrt (x + 1) := Real.sqrt_le_sqrt h5
      _ ≤ Real.sqrt x + 1 := by
        rw [Real.sqrt_le_left (by positivity)]
        have := Real.sq_sqrt (show 0 ≤ x by positivity)
        nlinarith [Real.sqrt_nonneg x]
  have h6 : Real.sqrt ((X : ℝ) + 1) ≤ Real.sqrt (X : ℝ) + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    have := Real.sq_sqrt hX0
    nlinarith [Real.sqrt_nonneg (X : ℝ)]
  rw [abs_le]; constructor <;> linarith

/-- With `v ≤ 2^20 u` the weight is at most `2^99`. -/
theorem ballWeightExact_le (hv : 0 < v) (huv : v ≤ 2 ^ 20 * u) :
    ballWeightExact u v ≤ 2 ^ 99 := by
  have hu : 0 < u := by omega
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have huv' : (v : ℝ) ≤ 2 ^ 20 * u := by exact_mod_cast huv
  have hs : 11 * (v : ℝ) ≤ Real.sqrt (121 * (v : ℝ) ^ 2 + 256 * (u : ℝ) ^ 2) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]; nlinarith
  unfold ballWeightExact
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  calc (2 : ℝ) ^ 79 * (121 * (v : ℝ) ^ 2) = 2 ^ 79 * (11 * v) * (11 * v) := by ring
    _ ≤ 2 ^ 79 * (11 * (2 ^ 20 * (u : ℝ))) * (11 * (v : ℝ)) := by gcongr
    _ ≤ 2 ^ 99 * (16 * u * (11 * (v : ℝ))) := by nlinarith
    _ ≤ 2 ^ 99 * (16 * u * Real.sqrt (121 * (v : ℝ) ^ 2 + 256 * (u : ℝ) ^ 2)) := by gcongr

/-- The integer radial weight is below `2^100` when the node denominator is at most `2^20` times its
numerator. -/
theorem ballWeight_lt (hv : 0 < v) (huv : v ≤ 2 ^ 20 * u) :
    ballWeight u v < 2 ^ 100 := by
  have hu : 0 < u := by omega
  have h1 := abs_ballWeight_sub_le hu hv
  have h2 := ballWeightExact_le hv huv
  have : (ballWeight u v : ℝ) < 2 ^ 100 := by rw [abs_le] at h1; linarith [h1.2]
  exact_mod_cast this

end NavierStokes.Nonuniqueness.FiniteRank
