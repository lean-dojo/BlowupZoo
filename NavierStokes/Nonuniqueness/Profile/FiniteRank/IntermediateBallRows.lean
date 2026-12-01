/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateWideRows
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateField

/-!
# The intermediate fields at the nodes of the ball rule: the coefficients and the rows

At the node `r = 32 u / v` the frame component `k` of the intermediate field `j` is
`(4π)^(-1/2) ∑_{l < 150} c_{jkl} Θ_{k,l}(θ)` with the exact coefficients
`c_{jkl} = (cos² β / sin β) ∑_m C_{jkml} 2^-30 cos 2mβ` (`ballPCoefExact`,
`inner_frame_intermediateField_ballNode`). The packed program `ballPRows` gives them on the grid
`2^-47` within one unit (`ballPCoef`, `abs_ballPCoef_sub_le`) at every node with `v ≤ 2^20 u`.

For the ball rule the coefficients come as a list per component (`evenBallCoefs`, entry
`150 j + l`) and as two-sided rows on the window `300` on the grid `2^-48` (`evenBallPRow`): at
the slots `300 ± f` of the frequency `f = evenBallFreq k l > 0` the coefficient on the grid `2^-47`,
with the sign `-` at `300 - f` for the sine rows `k = 1, 2`, and at the slot `300` twice the
coefficient of the constant mode `l = 0` of the cosine row `k = 0`, so that the row of the frame
component is `∑_q row_q cos ((q - 300) θ)` (`k = 0`) or with `sin`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open CAS.Numerics PDE.CoordinateSystems.Spherical Finset
open scoped RealInnerProductSpace

variable {u v : ℕ}

/-- The coefficient of the entry `i = 150 j + l` of the component `k` at the node `r = 32 u / v`,
on the grid `2^-47`. -/
def ballPCoef (k : Fin 3) (u v i : ℕ) : ℤ := (slot 264 i (ballPRows k u v) : ℤ) - ballWeight u v

/-- The exact coefficient `(cos² β / sin β) ∑_m C_{k m i} 2^-30 cos 2mβ` of the entry `i`. -/
def ballPCoefExact (k : Fin 3) (u v i : ℕ) : ℝ :=
  Real.cos (ballNodeBeta u v) ^ 2 / Real.sin (ballNodeBeta u v) *
    ∑ m ∈ range 301, (signedSlot 25 i (intermediateTableRow k m) : ℝ) / 2 ^ 30 *
      Real.cos (2 * m * ballNodeBeta u v)

/-! ### The packed program -/

set_option exponentiation.threshold 300 in
private theorem packed_bound {s W : ℕ} (hs : s < 2 ^ 135) (hW : W < 2 ^ 100) :
    (s + (2 ^ 162 - 2 ^ 134)) * W + 2 ^ 161 < 2 ^ 264 := by
  have h1 : (s + (2 ^ 162 - 2 ^ 134)) * W ≤ (2 ^ 135 + 2 ^ 162) * 2 ^ 100 :=
    Nat.mul_le_mul (by omega) hW.le
  calc (s + (2 ^ 162 - 2 ^ 134)) * W + 2 ^ 161 ≤ (2 ^ 135 + 2 ^ 162) * 2 ^ 100 + 2 ^ 161 := by
        omega
    _ < 2 ^ 264 := by norm_num

/-- Slot `i` of the packed program is the rounded product of the biased first-stage slot with
the weight. -/
theorem slot_ballPRows (hv : 0 < v) (huv : v ≤ 2 ^ 20 * u) (k : Fin 3) {i : ℕ}
    (hi : i < 2850) :
    slot 264 i (ballPRows k u v) =
      ((slot 135 i (ballFirstStage k u v) + (2 ^ 162 - 2 ^ 134)) * ballWeight u v + 2 ^ 161) /
        2 ^ 162 := by
  have hu : 0 < u := by omega
  set F := ballFirstStage k u v
  set W := ballWeight u v
  have hW : W < 2 ^ 100 := ballWeight_lt hv huv
  have hwin := slotWindow_lt 135 2850 0 F
  have hsp : spread 135 264 12 (slotWindow 135 2850 0 F) =
      packSlots 264 2850 fun q ↦ slot 135 q F := by
    rw [Determinant.ResidualKernel.spread_eq_packSlots (by norm_num) (by norm_num) hwin]
    exact packSlots_congr fun q hq ↦ by rw [slot_slotWindow hq, Nat.add_zero]
  set f : ℕ → ℕ := fun q ↦ (slot 135 q F + (2 ^ 162 - 2 ^ 134)) * W + 2 ^ 161
  have hf : ∀ q < 2850, f q < 2 ^ 264 := fun q _ ↦ packed_bound (slot_lt 135 q F) hW
  have hP : Nat.add (Nat.mul (Nat.add (spread 135 264 12 (slotWindow 135 2850 0 F))
      (constSlots 264 2850 (2 ^ 162 - 2 ^ 134))) W) (constSlots 264 2850 (2 ^ 161)) =
      packSlots 264 2850 f := by
    simp only [Nat.add_eq, Nat.mul_eq]
    rw [hsp, constSlots_eq (by norm_num), constSlots_eq (by norm_num), packSlots_add, mul_comm,
      mul_packSlots, packSlots_add]
    exact packSlots_congr fun q _ ↦ by simp only [f]; ring
  unfold ballPRows
  rw [hP, show (2 ^ 102 - 1 : ℕ) = Nat.sub (2 ^ (264 - 162)) 1 from rfl,
    land_shiftRight_packSlots (by norm_num) (by norm_num) hf,
    slot_packed_eq (fun q hq ↦ lt_of_le_of_lt (Nat.div_le_self _ _) (hf q hq)), ite_eq_left hi]

/-! ### The error of the coefficients -/

private theorem abs_signedSlot25_le (i x : ℕ) : |(signedSlot 25 i x : ℝ)| ≤ 2 ^ 24 := by
  have h := slot_lt 25 i x
  have : |signedSlot 25 i x| ≤ 2 ^ 24 := by
    unfold signedSlot
    rw [show slotBias 25 = 2 ^ 24 from slotBias_succ 24, abs_le]
    constructor <;> push_cast <;> omega
  exact_mod_cast this

/-- The first-stage slot is within `1200 · 301 · 2^24` of `2^100 ∑_m C_m cos 2mβ`. -/
private theorem abs_firstStage_sub_le (hv : 0 < v) (k : Fin 3) {i : ℕ} (hi : i < 2850) :
    |(signedSlot 135 i (ballFirstStage k u v) : ℝ) - 2 ^ 100 * ∑ m ∈ range 301,
        (signedSlot 25 i (intermediateTableRow k m) : ℝ) * Real.cos (2 * m * ballNodeBeta u v)| ≤
      301 * (1200 * 2 ^ 24) := by
  rw [signedSlot_ballFirstStage wideRowsSpec hv k hi]
  push_cast
  rw [mul_sum, ← sum_sub_distrib]
  calc |∑ m ∈ range 301, ((ballModeVal u v m : ℝ) * (signedSlot 25 i (intermediateTableRow k m)) -
        2 ^ 100 * ((signedSlot 25 i (intermediateTableRow k m) : ℝ) *
          Real.cos (2 * m * ballNodeBeta u v)))|
      ≤ ∑ m ∈ range 301, |((ballModeVal u v m : ℝ) * (signedSlot 25 i (intermediateTableRow k m)) -
        2 ^ 100 * ((signedSlot 25 i (intermediateTableRow k m) : ℝ) *
          Real.cos (2 * m * ballNodeBeta u v)))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ range 301, (1200 * 2 ^ 24 : ℝ) := sum_le_sum fun m hm ↦ by
        have hm' : m ≤ 300 := by have := mem_range.mp hm; omega
        have h1 := abs_ballModeVal_sub_le (u := u) hv hm'
        have h2 := abs_signedSlot25_le i (intermediateTableRow k m)
        have hm'' : (m : ℝ) ≤ 300 := by exact_mod_cast hm'
        rw [show (ballModeVal u v m : ℝ) * (signedSlot 25 i (intermediateTableRow k m)) -
            2 ^ 100 * ((signedSlot 25 i (intermediateTableRow k m) : ℝ) *
              Real.cos (2 * m * ballNodeBeta u v)) =
            ((ballModeVal u v m : ℝ) - 2 ^ 100 * Real.cos (2 * m * ballNodeBeta u v)) *
              (signedSlot 25 i (intermediateTableRow k m)) by ring, abs_mul]
        calc |(ballModeVal u v m : ℝ) - 2 ^ 100 * Real.cos (2 * m * ballNodeBeta u v)| *
              |(signedSlot 25 i (intermediateTableRow k m) : ℝ)| ≤ (4 * 300) * 2 ^ 24 :=
              mul_le_mul (h1.trans (by linarith)) h2 (abs_nonneg _) (by norm_num)
          _ = 1200 * 2 ^ 24 := by norm_num
    _ = 301 * (1200 * 2 ^ 24) := by rw [sum_const, card_range, nsmul_eq_mul]; norm_num

private theorem abs_sum_coef_le (k : Fin 3) (i : ℕ) (β : ℝ) :
    |∑ m ∈ range 301, (signedSlot 25 i (intermediateTableRow k m) : ℝ) *
        Real.cos (2 * m * β)| ≤ 301 * 2 ^ 24 := by
  calc |∑ m ∈ range 301, (signedSlot 25 i (intermediateTableRow k m) : ℝ) * Real.cos (2 * m * β)|
      ≤ ∑ m ∈ range 301, |(signedSlot 25 i (intermediateTableRow k m) : ℝ) *
        Real.cos (2 * m * β)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ range 301, (2 ^ 24 : ℝ) := sum_le_sum fun m _ ↦ by
        rw [abs_mul]
        calc |(signedSlot 25 i (intermediateTableRow k m) : ℝ)| * |Real.cos (2 * m * β)|
            ≤ 2 ^ 24 * 1 := mul_le_mul (abs_signedSlot25_le i _) (Real.abs_cos_le_one _)
              (abs_nonneg _) (by norm_num)
          _ = 2 ^ 24 := by ring
    _ = 301 * 2 ^ 24 := by rw [sum_const, card_range, nsmul_eq_mul]; norm_num

/-- **The coefficients at the ball nodes.** On the grid `2^-47` the program is within one unit of
the exact coefficient. -/
theorem abs_ballPCoef_sub_le (hv : 0 < v) (huv : v ≤ 2 ^ 20 * u) (k : Fin 3)
    {i : ℕ} (hi : i < 2850) :
    |(ballPCoef k u v i : ℝ) - 2 ^ 47 * ballPCoefExact k u v i| ≤ 1 := by
  have hu : 0 < u := by omega
  set F := ballFirstStage k u v
  set W := ballWeight u v
  set s := slot 135 i F
  set β := ballNodeBeta u v
  set S : ℝ := ∑ m ∈ range 301, (signedSlot 25 i (intermediateTableRow k m) : ℝ) *
    Real.cos (2 * m * β)
  set w : ℝ := Real.cos β ^ 2 / Real.sin β
  have hW : (W : ℝ) < 2 ^ 100 := by exact_mod_cast ballWeight_lt hv huv
  have hW0 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have hWe : |(W : ℝ) - 2 ^ 79 * w| ≤ 2 := by
    have := abs_ballWeight_sub_le hu hv
    rwa [ballWeightExact, ← cos_sq_div_sin_ballNodeBeta hu hv] at this
  -- the rounding of the program
  set N := (s + (2 ^ 162 - 2 ^ 134)) * W + 2 ^ 161
  have hV : ballPCoef k u v i = ((N / 2 ^ 162 : ℕ) : ℤ) - W := by
    rw [ballPCoef, slot_ballPRows hv huv k hi]
  have hdm := Nat.div_add_mod N (2 ^ 162)
  have hmod := Nat.mod_lt N (show 0 < 2 ^ 162 by positivity)
  have hNr : (N : ℝ) = (s - 2 ^ 134 + 2 ^ 162) * W + 2 ^ 161 := by
    simp only [N]; push_cast [Nat.cast_sub (show 2 ^ 134 ≤ 2 ^ 162 by norm_num)]; ring
  have hdm' : (N : ℝ) = 2 ^ 162 * ((N / 2 ^ 162 : ℕ) : ℝ) + ((N % 2 ^ 162 : ℕ) : ℝ) := by
    exact_mod_cast hdm.symm
  have hmod' : ((N % 2 ^ 162 : ℕ) : ℝ) < 2 ^ 162 := by exact_mod_cast hmod
  have hmod0 : (0 : ℝ) ≤ ((N % 2 ^ 162 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hc : (signedSlot 135 i F : ℝ) = s - 2 ^ 134 := by
    unfold signedSlot
    rw [show slotBias 135 = 2 ^ 134 from slotBias_succ 134]
    push_cast; ring
  have hround : |(ballPCoef k u v i : ℝ) - (s - 2 ^ 134) * W / 2 ^ 162| ≤ 1 / 2 := by
    have key : ((N / 2 ^ 162 : ℕ) : ℝ) - W - (s - 2 ^ 134) * W / 2 ^ 162 =
        (2 ^ 161 - ((N % 2 ^ 162 : ℕ) : ℝ)) / 2 ^ 162 := by
      rw [eq_div_iff (by positivity)]
      linear_combination hNr - hdm'
    rw [hV, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, key, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 162), div_le_iff₀ (by positivity), abs_le]
    generalize ((N % 2 ^ 162 : ℕ) : ℝ) = r at hmod' hmod0 ⊢
    constructor <;> linarith
  -- the exact value
  have hex : 2 ^ 47 * ballPCoefExact k u v i = 2 ^ 17 * w * S := by
    simp only [ballPCoefExact, S, w, β, mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    ring
  have h1 := abs_firstStage_sub_le (u := u) hv k hi
  rw [hc] at h1
  have h2 := abs_sum_coef_le k i β
  -- the error of the product
  have herr : |(s - 2 ^ 134) * W / 2 ^ 162 - 2 ^ 17 * w * S| ≤ 1 / 2 := by
    have e : (s - 2 ^ 134) * W / 2 ^ 162 - 2 ^ 17 * w * S =
        (((s - 2 ^ 134) - 2 ^ 100 * S) * W + 2 ^ 100 * S * (W - 2 ^ 79 * w)) / 2 ^ 162 := by
      ring
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 162), div_le_iff₀ (by positivity)]
    calc |((s : ℝ) - 2 ^ 134 - 2 ^ 100 * S) * W + 2 ^ 100 * S * (W - 2 ^ 79 * w)|
        ≤ |((s : ℝ) - 2 ^ 134 - 2 ^ 100 * S) * W| + |2 ^ 100 * S * (W - 2 ^ 79 * w)| :=
          abs_add_le _ _
      _ ≤ 301 * (1200 * 2 ^ 24) * 2 ^ 100 + 2 ^ 100 * (301 * 2 ^ 24) * 2 := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hW0, abs_of_pos (by positivity :
            (0 : ℝ) < 2 ^ 100)]
          gcongr
      _ ≤ 1 / 2 * 2 ^ 162 := by norm_num
  calc |(ballPCoef k u v i : ℝ) - 2 ^ 47 * ballPCoefExact k u v i|
      = |((ballPCoef k u v i : ℝ) - (s - 2 ^ 134) * W / 2 ^ 162) +
          ((s - 2 ^ 134) * W / 2 ^ 162 - 2 ^ 17 * w * S)| := by rw [hex]; ring_nf
    _ ≤ 1 / 2 + 1 / 2 := (abs_add_le _ _).trans (add_le_add hround herr)
    _ = 1 := by norm_num

/-! ### The frame components of the intermediate fields at the nodes -/

/-- Positive numerator and denominator place the compactified rational radial node strictly between
zero and `π/2`. -/
theorem ballNodeBeta_mem (hu : 0 < u) (hv : 0 < v) :
    ballNodeBeta u v ∈ Set.Ioo 0 (Real.pi / 2) := by
  have hx : (0 : ℝ) < 16 * u / (11 * v) := by
    have : (0 : ℝ) < u := by exact_mod_cast hu
    have : (0 : ℝ) < v := by exact_mod_cast hv
    positivity
  exact ⟨Real.arctan_pos.mpr hx, Real.arctan_lt_pi_div_two _⟩

/-- The compactified rational node corresponds to physical radius `32u/v` at spatial scale 22. -/
theorem tan_ballNodeBeta (hv : 0 < v) : 22 * Real.tan (ballNodeBeta u v) = 32 * u / v := by
  have : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  rw [ballNodeBeta, Real.tan_arctan]
  field_simp
  ring

/-- **The intermediate fields at the ball nodes.** The frame component `k` at `r = 32 u / v` is
`(4π)^(-1/2) ∑_l c_{jkl} Θ_{k,l}(θ)`. -/
theorem inner_frame_intermediateField_ballNode (hu : 0 < u) (hv : 0 < v) (j : Fin 19)
    (k : Fin 3) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) :
    ⟪frame θ 0 k, intermediateField j (point (32 * u / v) θ 0)⟫ =
      Ball.eigenvectorNormalization *
        ∑ l ∈ range 150, ballPCoefExact k u v (150 * j.val + l) * thetaMode k l θ := by
  have hβ := ballNodeBeta_mem hu hv
  set β := ballNodeBeta u v
  have hsn : Real.sin β ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, Real.pi_pos])).ne'
  have hcs : Real.cos β ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, Real.pi_pos],
    hβ.2⟩).ne'
  have h := inner_frame_compactifiedFrameField (s := 22)
    (T := fun k β θ ↦ (intermediateTables j k).eval β θ) (by norm_num) hβ hθ 0 k
  rw [← tan_ballNodeBeta hv, intermediateField, Pi.smul_apply, real_inner_smul_right]
  change Ball.eigenvectorNormalization * ⟪frame θ 0 k,
    compactifiedFrameField 22 (fun k β θ ↦ (intermediateTables j k).eval β θ)
      (point (22 * Real.tan β) θ 0)⟫ = _
  congr 1
  have h' : ⟪frame θ 0 k, compactifiedFrameField 22 (fun k β θ ↦ (intermediateTables j k).eval β θ)
      (point (22 * Real.tan β) θ 0)⟫ =
      Real.cos β ^ 2 / Real.sin β * (intermediateTables j k).eval β θ := by
    rw [← h]; field_simp
  rw [h', eval_intermediateTables, eval_intermediateTable]
  simp only [ballPCoefExact, Finset.sum_range, mul_sum, sum_mul, intermediateCoeffs,
    intermediateCoeffNat]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun l _ ↦ sum_congr rfl fun m _ ↦ ?_
  ring

/-! ### The rows for the ball rule -/

/-- The component `k < 3` as an element of `Fin 3`. -/
def ballComponent (k : ℕ) : Fin 3 := ⟨min k 2, by omega⟩

/-- The coefficients of the component `k` of all fields at `r = 32 u / v`, entry `150 j + l`, on
the grid `2^-47`. -/
def evenBallCoefs (k u v : ℕ) : List ℤ :=
  let R := ballPRows (ballComponent k) u v
  let W := ballWeight u v
  (List.range 2850).map fun i ↦ (slot 264 i R : ℤ) - W

/-- Reading any of the 2850 stored node coefficients gives the corresponding `ballPCoef` in each of
the three components. -/
theorem evenBallCoefs_getD {k : ℕ} (hk : k < 3) {i : ℕ} (hi : i < 2850) :
    (evenBallCoefs k u v).getD i 0 = ballPCoef ⟨k, hk⟩ u v i := by
  have hc : ballComponent k = ⟨k, hk⟩ := Fin.ext (by simp [ballComponent]; omega)
  rw [evenBallCoefs, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
    List.getElem_range, hc, ballPCoef]

/-- The angular frequency of the mode `l` of the component `k`: `2l + 1` for the swirl, `2l`
otherwise. -/
def evenBallFreq (k l : ℕ) : ℕ := cond (Nat.beq k 2) (2 * l + 1) (2 * l)

/-- The two-sided row of the component `k` of the field `a` from the coefficients `half` (grid
`2^-47`), on the window `300` and the grid `2^-48`: `half (150 a + l)` at the slots `300 ± f` of
the frequency `f = evenBallFreq k l > 0`, with the sign `-` at `300 - f` for the sine rows
`k = 1, 2`; twice the constant coefficient at the slot `300` of the cosine row; `0` elsewhere. -/
def evenBallPRowOf (half : List ℤ) (a k q : ℕ) : ℤ :=
  let f := (q - 300) + (300 - q)
  let l := cond (Nat.beq k 2) ((f - 1) / 2) (f / 2)
  if 600 < q ∨ 150 ≤ l ∨ evenBallFreq k l ≠ f then 0
  else if f = 0 then (if k = 0 then 2 * half.getD (150 * a) 0 else 0)
  else if 300 ≤ q ∨ k = 0 then half.getD (150 * a + l) 0 else -half.getD (150 * a + l) 0

/-- The two-sided rows of the intermediate fields at `r = 32 u / v`. -/
def evenBallPRow (a k u v q : ℕ) : ℤ := evenBallPRowOf (evenBallCoefs k u v) a k q

/-- The node-program angular frequencies agree with the intermediate-table frequencies. -/
theorem evenBallFreq_eq (k : Fin 3) (l : ℕ) : evenBallFreq k l = thetaFreq k l := by
  unfold evenBallFreq thetaFreq
  fin_cases k <;> simp

/-- The first 150 angular coefficients use frequencies at most 299 in every component. -/
theorem evenBallFreq_le {k l : ℕ} (hl : l < 150) : evenBallFreq k l ≤ 299 := by
  unfold evenBallFreq
  cases Nat.beq k 2 <;> simp <;> omega

private theorem evenBallFreq_index (k l : ℕ) :
    cond (Nat.beq k 2) ((evenBallFreq k l - 1) / 2) (evenBallFreq k l / 2) = l := by
  unfold evenBallFreq
  cases Nat.beq k 2 <;> simp

/-- The row at the slot `300 + f` of a frequency `f = evenBallFreq k l > 0`. -/
theorem evenBallPRowOf_add {half : List ℤ} {a k l : ℕ} (hl : l < 150)
    (hf : 0 < evenBallFreq k l) :
    evenBallPRowOf half a k (300 + evenBallFreq k l) = half.getD (150 * a + l) 0 := by
  have hf' := evenBallFreq_le (k := k) hl
  unfold evenBallPRowOf
  simp only [show 300 + evenBallFreq k l - 300 + (300 - (300 + evenBallFreq k l)) =
    evenBallFreq k l by omega, evenBallFreq_index]
  split_ifs <;> omega

/-- The row at the slot `300 - f`: the same for the cosine row, the opposite for the sine rows. -/
theorem evenBallPRowOf_sub {half : List ℤ} {a k l : ℕ} (hl : l < 150)
    (hf : 0 < evenBallFreq k l) :
    evenBallPRowOf half a k (300 - evenBallFreq k l) =
      if k = 0 then half.getD (150 * a + l) 0 else -half.getD (150 * a + l) 0 := by
  have hf' := evenBallFreq_le (k := k) hl
  unfold evenBallPRowOf
  simp only [show 300 - evenBallFreq k l - 300 + (300 - (300 - evenBallFreq k l)) =
    evenBallFreq k l by omega, evenBallFreq_index]
  split_ifs <;> omega

/-- The row at the slot `300`: twice the constant coefficient for the cosine row, `0` for the sine
rows. -/
theorem evenBallPRowOf_center (half : List ℤ) (a k : ℕ) :
    evenBallPRowOf half a k 300 = if k = 0 then 2 * half.getD (150 * a) 0 else 0 := by
  unfold evenBallPRowOf evenBallFreq
  cases h : Nat.beq k 2
  · simp
  · have : k = 2 := Nat.eq_of_beq_eq_true h
    simp [this]

/-- The row vanishes at the slots that are not `300 ± f` for a frequency `f` of the component. -/
theorem evenBallPRowOf_eq_zero (half : List ℤ) (a k : ℕ) {q : ℕ}
    (hq : ∀ l < 150, evenBallFreq k l ≠ (q - 300) + (300 - q)) :
    evenBallPRowOf half a k q = 0 := by
  unfold evenBallPRowOf
  simp only
  split_ifs with h
  · rfl
  all_goals exfalso; push Not at h; exact hq _ h.2.1 h.2.2

end NavierStokes.Nonuniqueness.FiniteRank
