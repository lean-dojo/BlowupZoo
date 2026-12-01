/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.OddBallVelTables
public import NavierStokes.Nonuniqueness.Determinant.OddBallRowsSpec
public import NavierStokes.Nonuniqueness.Determinant.ResidualStageMagnitudes
public import NavierStokes.Nonuniqueness.Determinant.ResidualSeriesBounds
public import NavierStokes.Nonuniqueness.Determinant.ResidualExactSeries
public import NavierStokes.Nonuniqueness.Ball.QGram.CrossChain
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.FrozenOddFields

/-!
# The odd frozen velocities at the ball nodes as table rows: the facts for the cross kernel

The velocity rows of the cross kernel are formed from the data rows of the sources `0`, `1`, `2`
of a kernel `K`. When `K` holds the data of a family of stored fields `B` of scale `22`
(`IsVelData K B`: rows within `2^44` whose slot `150 a + l` is `2^37` times the coefficient
`srcCoeff (B a) src l m`, and whose absolute columns pass the budgets `velBudgetOk` of the series),
then at the node `r = 32 u / v` (`0 < u`, `0 < v`) the frame component `i` of the velocity of the
frozen field `-(4π)^(-1/2) B a` over the normalization `σ = (4π)^(-1/2)` is
`velBallT B u v a i θ = -cos β · U_i(β, θ)` for the velocity tables `U_i` of `B a`
(`velBallT_eq_inner`). Its table rows are the slot functions `velBallTc K u v a i τ`: the
coefficients of the field passes `U_0`, `U_1`, `U_2` of the residual kernel at the node, rounded
half away from zero and negated. So:

* the packed rows `velBallTables K u v a` are those of the kernel (`velBallTables_get`);
* the trigonometric sums of the rows are within `2^-33` of `velBallT`
  (`abs_tableTrig_velBallTc_sub_le`): the first stages are within `6 velColSum` of `2^99 cos β`
  times the real stages `energyStageOne (B a)` (six units for each mode times the absolute data
  slots, `abs_velStageVal_sub_le`), the series bounds of the residual kernel give the rest
  (`abs_velSeries_sub_le`, `seriesErrL1_velPass_le`);
* the rows are exactly symmetric or antisymmetric about the slot `300`
  (`abs_velBallTc_sub_reflect_le`, defect `0`), since the stored family rows are
  (`resRowInt_velFam_reflect`) and the rounding is odd; they fit in signed slots of `128` bits
  and vanish from the slot `601`;
* `|velBallT| ≤ 1000` (`abs_velBallT_le`).

The data rows of a family of fields hold its velocity data (`Shifted.isVelData_kernel`), so the
stored odd fields of the route are such a family in the residual kernel (`Shifted.Zero.isVelData`);
the fields of the eigenvalue bracket are such families in record updates of it
(`Shifted.isVelData_velKernelOf`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics PDE.CoordinateSystems.Spherical Finset
open NavierStokes.Nonuniqueness.Ball (TableRows tableTrig trigSum trigFun trigArg)
open NavierStokes.Nonuniqueness.FiniteRank (OddCoefficients cosMode)
open ResidualKernel (vSrc vTr)
open scoped RealInnerProductSpace

/-! ### The modes at the node -/

section Modes

variable {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
include hu hv

/-- The velocity rotation row covers 303 doubled-angle cosine modes, with bias `2^72`, scale `2^70`
and error at most `4*m`; the extra mode supports adjacent-mode averaging. -/
theorem velBallModes_approx {m : ℕ} (hm : m < 303) :
    |(slot 74 m (velBallModes u v).1 : ℝ) - ((2 ^ 72 : ℕ) : ℝ) -
        2 ^ 70 * Real.cos (m * (2 * ballBeta u v))| ≤ (4 * m : ℝ) := by
  have h1 : |(oddBallCos u v : ℝ) - ((2 ^ 72 : ℕ) : ℝ) - 2 ^ 70 * Real.cos (2 * ballBeta u v)| ≤
      1 := by rw [show ((2 ^ 72 : ℕ) : ℝ) = 2 ^ 72 by norm_num]; exact oddBallCos_approx hu hv
  have h2 : |(oddBallSin u v : ℝ) - ((2 ^ 72 : ℕ) : ℝ) - 2 ^ 70 * Real.sin (2 * ballBeta u v)| ≤
      1 := by rw [show ((2 ^ 72 : ℕ) : ℝ) = 2 ^ 72 by norm_num]; exact oddBallSin_approx hu hv
  have happ := fun (k : ℕ) (hk : k ≤ 302) ↦
    rotationIterate_approx (p := 70) (b := 2 ^ 72) (by norm_num) h1 h2 (k := k) (by omega)
  have hfit : ∀ k < 303,
      (rotationIterate 70 (2 ^ 72) (oddBallCos u v) (oddBallSin u v) k).1 < 2 ^ 74 ∧
        (rotationIterate 70 (2 ^ 72) (oddBallCos u v) (oddBallSin u v) k).2 < 2 ^ 74 := by
    intro k hk
    obtain ⟨-, -, h1, h2⟩ := happ k (by omega)
    constructor <;> omega
  unfold velBallModes
  rw [rotationRowsStrict_eq, slot_rotationRows_fst hfit hm]
  exact (happ m (by omega)).1

/-- **The modes at the node**: within `6` units of `2^62 cos β cos ((2m+1)β)`, offset by `2^82`. -/
theorem abs_velBallMode_sub_le {m : ℕ} (hm : m ≤ 301) :
    |(velBallMode (velBallModes u v).1 m : ℝ) - 2 ^ 82 -
        2 ^ 62 * (Real.cos (ballBeta u v) * Real.cos ((2 * (m : ℝ) + 1) * ballBeta u v))| ≤ 6 := by
  have e1 := velBallModes_approx hu hv (m := m) (by omega)
  have e2 := velBallModes_approx hu hv (m := m + 1) (by omega)
  have h72 : ((2 ^ 72 : ℕ) : ℝ) = 2 ^ 72 := by norm_num
  rw [h72] at e1 e2
  obtain ⟨A, hA⟩ : ∃ A : ℕ, slot 74 m (velBallModes u v).1 = A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, slot 74 (m + 1) (velBallModes u v).1 = B := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ c : ℝ, Real.cos (m * (2 * ballBeta u v)) = c := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c : ℝ, Real.cos (((m + 1 : ℕ) : ℝ) * (2 * ballBeta u v)) = c := ⟨_, rfl⟩
  rw [hA, hc0] at e1
  rw [hB, hc1] at e2
  have hfl : (((A + B) / 2 ^ 9 : ℕ) : ℝ) ≤ ((A : ℝ) + B) / 2 ^ 9 ∧
      ((A : ℝ) + B) / 2 ^ 9 < (((A + B) / 2 ^ 9 : ℕ) : ℝ) + 1 := by
    constructor
    · have := (Nat.cast_div_le (α := ℝ) (m := A + B) (n := 2 ^ 9))
      rwa [Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at this
    · rw [div_lt_iff₀ (by positivity)]
      have := Nat.lt_div_mul_add (a := A + B) (show 0 < 2 ^ 9 by positivity)
      have h3 : ((A + B : ℕ) : ℝ) < (((A + B) / 2 ^ 9 * 2 ^ 9 + 2 ^ 9 : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at h3
      linarith
  have hmode : (velBallMode (velBallModes u v).1 m : ℝ) =
      (((A + B) / 2 ^ 9 : ℕ) : ℝ) + (2 ^ 82 - 2 ^ 64) := by
    change (((slot 74 m (velBallModes u v).1 + slot 74 (m + 1) (velBallModes u v).1) / 2 ^ 9 +
      (2 ^ 82 - 2 ^ 64) : ℕ) : ℝ) = _
    rw [hA, hB, Nat.cast_add, Nat.cast_sub (by norm_num)]
    push_cast
    ring
  have hcc : Real.cos (ballBeta u v) * Real.cos ((2 * (m : ℝ) + 1) * ballBeta u v) =
      (c0 + c1) / 2 := by
    rw [← hc0, ← hc1, show (m : ℝ) * (2 * ballBeta u v) = (2 * m + 1) * ballBeta u v - ballBeta u v
      by ring, show (((m + 1 : ℕ) : ℝ)) * (2 * ballBeta u v) =
        (2 * m + 1) * ballBeta u v + ballBeta u v by push_cast; ring, Real.cos_sub, Real.cos_add]
    ring
  rw [hmode, hcc]
  rw [abs_le] at e1 e2 ⊢
  have hm' : (m : ℝ) ≤ 301 := by exact_mod_cast hm
  push_cast at e2
  constructor <;> nlinarith [hfl.1, hfl.2, e1.1, e1.2, e2.1, e2.2]

end Modes

/-! ### The first stages -/

/-- A crude bound of the modes from the widths of the rotation slots. -/
theorem abs_velBallMode_le (M m : ℕ) : |((velBallMode M m : ℤ) - 2 ^ 82)| ≤ 2 ^ 66 := by
  have h1 := slot_lt 74 m M
  have h2 := slot_lt 74 (m + 1) M
  have hq : (slot 74 m M + slot 74 (m + 1) M) / 2 ^ 9 < 2 ^ 66 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    calc _ < 2 ^ 74 + 2 ^ 74 := by omega
      _ ≤ 2 ^ 66 * 2 ^ 9 := by norm_num
  have e : (velBallMode M m : ℤ) = (((slot 74 m M + slot 74 (m + 1) M) / 2 ^ 9 : ℕ) : ℤ) +
      (2 ^ 82 - 2 ^ 64) := by
    change (((slot 74 m M + slot 74 (m + 1) M) / 2 ^ 9 + (2 ^ 82 - 2 ^ 64) : ℕ) : ℤ) = _
    rw [Nat.cast_add, Nat.cast_sub (by norm_num)]
    push_cast
    ring
  rw [e, abs_le]
  have hq' : ((((slot 74 m M + slot 74 (m + 1) M) / 2 ^ 9 : ℕ) : ℤ)) < 2 ^ 66 := by
    exact_mod_cast hq
  have h0 : (0 : ℤ) ≤ (((slot 74 m M + slot 74 (m + 1) M) / 2 ^ 9 : ℕ) : ℤ) := Nat.cast_nonneg _
  constructor <;> linarith


/-! ### The velocity data of a family of stored fields -/

/-- The family of the angular rows of the velocity component `k` as a natural number: `0`
(`S_l`), `1` (`P̂_l`), `3` (`sin ((2l+2)θ)`). -/
def velFamN (k : ℕ) : ℕ := cond (Nat.beq k 0) 0 (cond (Nat.beq k 1) 1 3)

/-- The absolute column `l` of the field `a` in the data rows of the source `k` of the kernel `K`,
`∑_m |slot 150 a + l of the data row m|`, read from the blocks of the field `a` of the rows. -/
def velColSum (K : ResidualKernel) (k a l : ℕ) : ℕ :=
  resColSum 128 l 0 (K.nrows k) ((K.data k).map (slot (128 * 150) a))

/-- The error numerator of the series of the component `k` with the absolute columns `S`. -/
def velErrNum (S : ℕ → ℕ) (k : ℕ) : ℕ :=
  natSum 150 fun l ↦ (2 ^ 50 + 6 * S l) * (famL1Num (velFamN k) l + famNnzNum (velFamN k) l) +
    2 ^ 62 * S l * famNnzNum (velFamN k) l

/-- The size numerator of the series of the component `k` with the absolute columns `S`. -/
def velTauNum (S : ℕ → ℕ) (k : ℕ) : ℕ := natSum 150 fun l ↦ S l * famL1Num (velFamN k) l

/-- The budgets of the series of the component `k` for the absolute columns `S a` of the field
`a`: the error numerator at most `65235 · 2^103`, the size numerator at most `1000 · 2^90`. -/
def velFieldOk (S : ℕ → ℕ → ℕ) (k a : ℕ) : Bool :=
  Nat.ble (velErrNum (S a) k) (65235 * 2 ^ 103) && Nat.ble (velTauNum (S a) k) (1000 * 2 ^ 90)

/-- The budgets of the series of the component `k` for the fields `a < 25`. -/
def velBudgetOk (S : ℕ → ℕ → ℕ) (k : ℕ) : Bool := (List.range 25).all (velFieldOk S k)

/-- The budgets from the budgets of every field. -/
theorem velBudgetOk_of_forall {S : ℕ → ℕ → ℕ} {k : ℕ} (h : ∀ a < 25, velFieldOk S k a = true) :
    velBudgetOk S k = true :=
  List.all_eq_true.mpr fun a ha ↦ h a (List.mem_range.mp ha)

/-- The budgets give the bounds of the error and size numerators of every field. -/
theorem velBudgetOk_spec {S : ℕ → ℕ → ℕ} {k : ℕ} (h : velBudgetOk S k = true) {a : ℕ}
    (ha : a < 25) : velErrNum (S a) k ≤ 65235 * 2 ^ 103 ∧ velTauNum (S a) k ≤ 1000 * 2 ^ 90 := by
  unfold velBudgetOk at h
  rw [List.all_eq_true] at h
  have h2 := h a (List.mem_range.mpr ha)
  rwa [velFieldOk, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h2

/-- The budgets only read the columns `l < 150` of the fields `a < 25`. -/
theorem velBudgetOk_congr {S S' : ℕ → ℕ → ℕ} (h : ∀ a < 25, ∀ l < 150, S a l = S' a l) (k : ℕ) :
    velBudgetOk S k = velBudgetOk S' k := by
  have hs : ∀ a < 25, velErrNum (S a) k = velErrNum (S' a) k ∧
      velTauNum (S a) k = velTauNum (S' a) k := fun a ha ↦ by
    unfold velErrNum velTauNum
    simp only [natSum_eq_sum]
    exact ⟨sum_congr rfl fun l hl ↦ by rw [h a ha l (mem_range.mp hl)],
      sum_congr rfl fun l hl ↦ by rw [h a ha l (mem_range.mp hl)]⟩
  unfold velBudgetOk
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  refine forall₂_congr fun a ha ↦ ?_
  obtain ⟨h1, h2⟩ := hs a (List.mem_range.mp ha)
  rw [velFieldOk, velFieldOk, h1, h2]

/-- **The velocity data of a family of stored fields.** The sources `0`, `1`, `2` of the kernel
`K` hold the data rows of the stored fields `B a`, `a < 25`, of scale `22`: rows of `25 · 150`
signed slots of `128` bits within `2^44` (`ResidualKernel.DataSpec`), the slot `150 a + l` of the
row `m` being `2^37` times the coefficient `srcCoeff (B a) src l m`; and the absolute columns of
the rows pass the budgets of the series. -/
structure IsVelData (K : ResidualKernel) (B : ℕ → OddCoefficients 300 150) : Prop where
  /-- The fields have `300` radial modes. -/
  hM : K.M = 300
  /-- The data slots have `128` bits. -/
  hw : K.w₁ = 128
  /-- There are `25` fields. -/
  hF : K.F = 25
  /-- The fields have `150` angular columns. -/
  hL : K.L = 150
  /-- The data rows of the velocity sources. -/
  dataSpec {src : ℕ} : src < 3 → K.DataSpec src
  /-- The data slots encode the coefficients of the fields at `2^37`. -/
  slot_eq {a src m : ℕ} : a < 25 → src < 3 → ∀ l : Fin 150, m < K.nrows src →
    (signedSlot 128 (150 * a + l) (K.dataRow src m) : ℝ) = 2 ^ 37 * srcCoeff (B a) src l m
  /-- The fields have the scale `22`. -/
  scale_eq (a : ℕ) : (B a).scale = 22
  /-- The absolute columns of the data pass the budgets of the series. -/
  budget {k : ℕ} : k < 3 → velBudgetOk (velColSum K k) k = true

namespace IsVelData

variable {K : ResidualKernel} {B : ℕ → OddCoefficients 300 150} (hK : IsVelData K B)
include hK

/-- The velocity sources have the rows of the coefficients of the fields. -/
theorem nrows_eq {src : ℕ} (hs : src < 3) : K.nrows src = srcRows 300 src := by
  unfold ResidualKernel.nrows srcRows
  rw [hK.hM]
  interval_cases src <;> rfl

/-- Every source has at most `302` rows. -/
theorem nrows_le (src : ℕ) : K.nrows src ≤ 302 := by
  unfold ResidualKernel.nrows
  rw [hK.hM]
  cases Nat.beq src 1 <;> cases Nat.beq src 3 <;> simp

/-- The absolute columns of the data are `2^37` times the sums of the absolute coefficients. -/
theorem sum_abs_srcCoeff {a k : ℕ} (ha : a < 25) (hk : k < 3) (l : Fin 150) :
    ∑ m ∈ range (srcRows 300 k), |srcCoeff (B a) k l m| = (velColSum K k a l : ℝ) / 2 ^ 37 := by
  have hcs : ((K.data k).map (slot (128 * 150) a)).length = K.nrows k := by
    rw [List.length_map]
    exact (hK.dataSpec hk).length
  have key : ∀ m < K.nrows k, slotAbs 128 l
      (((K.data k).map (slot (128 * 150) a)).getD (K.nrows k - 1 - m) 0) * resStageWt 0 m =
        slotAbs 128 (150 * a + l) (K.dataRow k m) := fun m _ ↦ by
    rw [resStageWt_zero, mul_one,
      ← slot_eq_zero_of_lt (w := 128 * 150) (x := 0) (Nat.two_pow_pos _) a.zero_le,
      List.getD_map, slotAbs_slot_mul l.isLt]
    rfl
  rw [velColSum, resColSum_eq hcs, sum_congr rfl fun m hm ↦ key m (mem_range.mp hm),
    ← hK.nrows_eq hk]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [cast_slotAbs_real, hK.slot_eq ha hk l (mem_range.mp hm), abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 37)]
  field_simp

/-- The bounds of the error and size numerators of the series. -/
theorem budget_le {a k : ℕ} (ha : a < 25) (hk : k < 3) :
    velErrNum (velColSum K k a) k ≤ 65235 * 2 ^ 103 ∧
      velTauNum (velColSum K k a) k ≤ 1000 * 2 ^ 90 :=
  velBudgetOk_spec (hK.budget hk) ha

end IsVelData

variable {K : ResidualKernel} {B : ℕ → OddCoefficients 300 150}

/-- The slots of the first stage of a velocity source are the combinations of its data slots
with the modes of the node. -/
theorem velBallStage_signedSlot (hK : IsVelData K B) {u v src : ℕ} (hs : src < 3) {i : ℕ}
    (hi : i < 3750) :
    signedSlot 128 i (velBallStage K (velBallModes u v).1 src) =
      ∑ m ∈ range (K.nrows src),
      ((velBallMode (velBallModes u v).1 m : ℤ) - ((2 ^ 82 : ℕ) : ℤ)) *
        signedSlot 128 i (K.dataRow src m) := by
  have hD := hK.dataSpec hs
  have hn := hK.nrows_le src
  have hwFL : K.w₁ * (K.F * K.L) = 128 * 3750 := by rw [hK.hw, hK.hF, hK.hL]
  unfold velBallStage
  rw [hD.sum, packedRevComb_eq _ _ _ _ hD.length]
  refine signedSlot_packedRowCombination (fun j hj ↦ ?_) (fun q hq ↦ ?_) hi
  · have := hD.lt j hj
    rw [hwFL] at this
    exact this
  · have hw : 2 * (302 * (2 ^ 66 * 2 ^ 44)) < 2 ^ 128 := by norm_num
    refine fitsSlot_of_natAbs_le (m := 302 * (2 ^ 66 * 2 ^ 44)) ?_ hw
    refine (Int.natAbs_sum_le _ _).trans ?_
    calc ∑ m ∈ range (K.nrows src), (((velBallMode (velBallModes u v).1 m : ℤ) -
            ((2 ^ 82 : ℕ) : ℤ)) * signedSlot 128 q
              ((K.data src).getD (K.nrows src - 1 - m) 0)).natAbs
        ≤ ∑ _m ∈ range (K.nrows src), 2 ^ 66 * 2 ^ 44 := by
          refine sum_le_sum fun m hm ↦ ?_
          have hm' := mem_range.mp hm
          rw [Int.natAbs_mul]
          refine Nat.mul_le_mul ?_ ?_
          · have := abs_velBallMode_le (velBallModes u v).1 m
            rw [Int.abs_eq_natAbs] at this
            rw [show ((2 ^ 82 : ℕ) : ℤ) = 2 ^ 82 by norm_num]
            exact_mod_cast this
          · have := hD.bound m hm' q (by rw [hK.hF, hK.hL]; exact hq)
            rwa [hK.hw] at this
      _ ≤ ∑ _m ∈ range 302, 2 ^ 66 * 2 ^ 44 :=
          sum_le_sum_of_subset (range_subset_range.mpr hn)
      _ = 302 * (2 ^ 66 * 2 ^ 44) := by rw [sum_const, card_range, smul_eq_mul]

/-- The first-stage vectors of the passes at the node. -/
def velSt (K : ResidualKernel) (u v : ℕ) : ℕ → ℕ :=
  velBallSt (velBallStage K (velBallModes u v).1 0) (velBallStage K (velBallModes u v).1 1)
    (velBallStage K (velBallModes u v).1 2)

/-- The vectors of the passes `U_0`, `U_1`, `U_2`: `0`, `3`, `6`. -/
abbrev IsVelVec (w : ℕ) : Prop := w = 0 ∨ w = 3 ∨ w = 6

/-- For the three velocity vectors 0, 3 and 6, the stage selector is the corresponding
velocity-source combination evaluated at the ball node. -/
theorem velSt_of_isVelVec (K : ResidualKernel) {u v w : ℕ} (hw : IsVelVec w) :
    velSt K u v w = velBallStage K (velBallModes u v).1 (vSrc w) := by
  unfold velSt velBallSt
  rcases hw with rfl | rfl | rfl
  · rw [show vSrc 0 = 0 from rfl, show Nat.beq 0 0 = true from rfl, Bool.cond_true]
  · rw [show vSrc 3 = 1 from rfl, show Nat.beq 3 0 = false from rfl,
      show Nat.beq 3 3 = true from rfl, Bool.cond_false, Bool.cond_true]
  · rw [show vSrc 6 = 2 from rfl, show Nat.beq 6 0 = false from rfl,
      show Nat.beq 6 3 = false from rfl, show Nat.beq 6 6 = true from rfl, Bool.cond_false,
      Bool.cond_false, Bool.cond_true]

/-- Each velocity-only vector selects one of the three valid velocity data sources. -/
theorem vSrc_lt_of_isVelVec {w : ℕ} (hw : IsVelVec w) : vSrc w < 3 := by
  rcases hw with rfl | rfl | rfl <;> simp [vSrc]

/-- The real first stages of the velocity vectors: the odd cosine series of the coefficients of
their source. -/
theorem energyStageOne_of_isVelVec (B : OddCoefficients 300 150) {w : ℕ} (hw : IsVelVec w)
    (l : Fin 150) (β : ℝ) :
    energyStageOne B w l β =
      ∑ m ∈ range (srcRows 300 (vSrc w)), srcCoeff B (vSrc w) l m * cosMode m β := by
  rcases hw with rfl | rfl | rfl <;> exact energyStageOne_eq_srcCoeff B (by norm_num) l β

/-- **The first stages against the exact stages times `cos β`.** -/
theorem abs_velStageVal_sub_le (hK : IsVelData K B) {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    {w a : ℕ} (hw : IsVelVec w) (ha : a < 25) (l : Fin 150) :
    |(residualKernel.stageVal (velSt K u v) a w l : ℝ) -
        2 ^ 99 * (Real.cos (ballBeta u v) * energyStageOne (B a) w l (ballBeta u v))| ≤
      2 ^ 37 * ∑ m ∈ range (srcRows 300 (vSrc w)), |srcCoeff (B a) (vSrc w) l m| * 6 := by
  have hs := vSrc_lt_of_isVelVec hw
  have hl := l.isLt
  unfold ResidualKernel.stageVal
  rw [velSt_of_isVelVec K hw, show residualKernel.w₁ = 128 from rfl,
    show residualKernel.L = 150 from rfl, velBallStage_signedSlot hK hs (by omega),
    energyStageOne_of_isVelVec (B a) hw, hK.nrows_eq hs, mul_sum, mul_sum, mul_sum]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Nat.cast_pow,
    Nat.cast_ofNat, Int.cast_pow, Int.cast_ofNat]
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm ↦ ?_)
  have hm' := mem_range.mp hm
  have hd := hK.slot_eq ha hs l (by rw [hK.nrows_eq hs]; exact hm')
  have hk := abs_velBallMode_sub_le hu hv (m := m)
    (by have := hK.nrows_le (vSrc w); rw [hK.nrows_eq hs] at this; omega)
  rw [hd]
  rw [show ((velBallMode (velBallModes u v).1 m : ℝ) - 2 ^ 82) *
        (2 ^ 37 * srcCoeff (B a) (vSrc w) l m) - 2 ^ 99 * (Real.cos (ballBeta u v) *
          (srcCoeff (B a) (vSrc w) l m * cosMode m (ballBeta u v))) =
      2 ^ 37 * srcCoeff (B a) (vSrc w) l m * ((velBallMode (velBallModes u v).1 m : ℝ) - 2 ^ 82 -
        2 ^ 62 * (Real.cos (ballBeta u v) * cosMode m (ballBeta u v))) by ring,
    abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 37), mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk (abs_nonneg _)) (by positivity)

/-- A crude bound of the first stages of the velocity vectors. -/
theorem abs_velStageVal_le (hK : IsVelData K B) {u v : ℕ} {w a l : ℕ} (hw : IsVelVec w)
    (ha : a < 25) (hl : l < 150) :
    |residualKernel.stageVal (velSt K u v) a w l| ≤ 302 * 2 ^ 117 := by
  have hs := vSrc_lt_of_isVelVec hw
  have hD := hK.dataSpec hs
  have hn := hK.nrows_le (vSrc w)
  unfold ResidualKernel.stageVal
  rw [velSt_of_isVelVec K hw, show residualKernel.w₁ = 128 from rfl,
    show residualKernel.L = 150 from rfl, velBallStage_signedSlot hK hs (by omega)]
  calc _ ≤ ∑ m ∈ range (K.nrows (vSrc w)),
        |((velBallMode (velBallModes u v).1 m : ℤ) - ((2 ^ 82 : ℕ) : ℤ)) *
          signedSlot 128 (150 * a + l) (K.dataRow (vSrc w) m)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ range (K.nrows (vSrc w)), (2 ^ 66 * 2 ^ 44 : ℤ) :=
        sum_le_sum fun m hm ↦ by
          have hm' := mem_range.mp hm
          rw [abs_mul]
          have h1 := abs_velBallMode_le (velBallModes u v).1 m
          have h2 := hD.bound m hm' (150 * a + l) (by rw [hK.hF, hK.hL]; omega)
          rw [hK.hw] at h2
          have h2' : |signedSlot 128 (150 * a + l) (K.dataRow (vSrc w) m)| ≤ 2 ^ 44 := by
            rw [Int.abs_eq_natAbs]; exact_mod_cast h2
          rw [show ((2 ^ 82 : ℕ) : ℤ) = 2 ^ 82 by norm_num]
          exact mul_le_mul h1 h2' (abs_nonneg _) (by positivity)
    _ ≤ ∑ _m ∈ range 302, (2 ^ 66 * 2 ^ 44 : ℤ) := sum_le_sum_of_subset_of_nonneg
        (range_subset_range.mpr hn) fun _ _ _ ↦ by positivity
    _ ≤ 302 * 2 ^ 117 := by rw [sum_const, card_range]; norm_num

/-! ### The passes of the velocity components -/

/-- The pass of the velocity component `i`: `1`, `4`, `10` (`U_0`, `U_1`, `U_2`). -/
def velPass (i : Fin 3) : ℕ := if (i : ℕ) = 0 then 1 else if (i : ℕ) = 1 then 4 else 10

/-- The first-stage vector of the pass: `0`, `3`, `6`. -/
def velVec (i : Fin 3) : ℕ := if (i : ℕ) = 0 then 0 else if (i : ℕ) = 1 then 3 else 6

/-- The family of the pass: `0` (`S_l`), `1` (`P̂_l`), `3` (`sin ((2l+2)θ)`). -/
def velFam (i : Fin 3) : ℕ := if (i : ℕ) = 0 then 0 else if (i : ℕ) = 1 then 1 else 3

/-- The Laurent parity of the component: odd slots for the radial and polar, even for the swirl. -/
def velPar (i : Fin 3) : ℕ := if (i : ℕ) = 2 then 0 else 1

/-- The number of coefficients of the series of the component. -/
def velLen (i : Fin 3) : ℕ := if (i : ℕ) = 2 then 301 else 300

/-- The radial, polar and swirl velocity passes are singleton groups with coefficient `2^48`, their
own stage vector and angular family, independently of node constants. -/
theorem fieldProgram_velPass (j : ℕ) (i : Fin 3) :
    residualKernel.fieldProgram j (velPass i) =
      [([(((2 ^ 48 : ℕ) : ℤ), velVec i)], velFam i)] := by
  fin_cases i <;> rfl

/-- The exact velocity-only program is a singleton group with coefficient one, so its value depends
only on the selected stage vector and angular family. -/
theorem fieldProgramEx_velPass (κ : ℕ → ℝ) (i : Fin 3) :
    fieldProgramEx κ (velPass i) = [([(1, velVec i)], velFam i)] := by
  fin_cases i <;> rfl

/-- The annotated exact velocity program has coefficient one with zero error, since no approximate
node constant enters this pass. -/
theorem fieldProgramR_velPass (κ ε : ℕ → ℝ) (i : Fin 3) :
    fieldProgramR κ ε (velPass i) = [([((1, 0), velVec i)], velFam i)] := by
  fin_cases i <;> rfl

/-- The selected vector of each component is one of the three velocity-only stage vectors. -/
theorem isVelVec_velVec (i : Fin 3) : IsVelVec (velVec i) := by
  fin_cases i <;> simp [velVec, IsVelVec]

/-- All three velocity pass selectors lie within the sixteen residual field-series programs. -/
theorem velPass_lt (i : Fin 3) : velPass i < 16 := by
  fin_cases i <;> simp [velPass]

/-- The velocity pass has the compact component length: 300 odd-index coefficients radially and
polarly, and 301 even-index coefficients for swirl. -/
theorem fLen_velPass (i : Fin 3) : ResidualRows.fLen (velPass i) = velLen i := by
  fin_cases i <;> rfl

/-- The velocity angular families are already among the direct field families, so the
residual-family selector leaves them unchanged. -/
theorem famIdx_velFam (i : Fin 3) : famIdx (velFam i) = velFam i := by
  fin_cases i <;> rfl

/-- The selected angular family has the same Laurent coefficient parity as the corresponding
velocity component. -/
theorem resPar_velFam (i : Fin 3) : resPar (velFam i) = velPar i := by
  fin_cases i <;> rfl

/-- Every velocity family is among the eighteen certified residual angular families. -/
theorem velFam_lt (i : Fin 3) : velFam i < 18 := by
  fin_cases i <;> simp [velFam]

/-- The component velocity vector selects that component source exactly, including the overwritten
polar source. -/
theorem vSrc_velVec (i : Fin 3) : vSrc (velVec i) = (i : ℕ) := by
  fin_cases i <;> rfl

/-- The singleton velocity coefficient `2^48` has absolute sum below the general group allowance
`2^54`, regardless of its vector index. -/
theorem coefAbsSum_one (w : ℕ) :
    ResidualKernel.coefAbsSum [(((2 ^ 48 : ℕ) : ℤ), w)] ≤ 2 ^ 54 := by
  change Nat.add (Int.natAbs ((2 ^ 48 : ℕ) : ℤ)) 0 ≤ 2 ^ 54
  rw [Int.natAbs_natCast]
  change 2 ^ 48 + 0 ≤ 2 ^ 54
  rw [Nat.add_zero]
  exact Nat.pow_le_pow_right (by norm_num) (by norm_num)

/-- Each velocity pass satisfies the total-series coefficient allowance `2^55`, since it contains
only its singleton coefficient. -/
theorem coefTotal_velPass (i : Fin 3) :
    ((residualKernel.fieldProgram 0 (velPass i)).map fun g ↦ ResidualKernel.coefAbsSum g.1).sum ≤
      2 ^ 55 := by
  rw [fieldProgram_velPass, List.map_singleton, List.sum_singleton]
  exact (coefAbsSum_one _).trans (Nat.pow_le_pow_right (by norm_num) (by norm_num))


/-- Valid velocity data give the velocity singleton group its required vector range, coefficient
allowance and uniform stage bound at every rational node. -/
theorem groupSpec_velPass (hK : IsVelData K B) {u v : ℕ} {a : ℕ} (ha : a < 25) (i : Fin 3) :
    residualKernel.GroupSpec (velSt K u v) a ([(((2 ^ 48 : ℕ) : ℤ), velVec i)], velFam i) := by
  refine ⟨fun c hc ↦ ?_, coefAbsSum_one _, fun l hl c hc ↦ ?_⟩
  · rw [List.mem_singleton] at hc
    subst hc
    have := isVelVec_velVec i
    rcases this with h | h | h <;> simp [h]
  · rw [List.mem_singleton] at hc
    subst hc
    exact abs_velStageVal_le hK (isVelVec_velVec i) ha hl

/-- **The passes at the node satisfy the hypotheses of the series bounds.** -/
theorem velSeriesSpec (hK : IsVelData K B) {u v : ℕ} {a : ℕ} (ha : a < 25) (i : Fin 3) :
    residualKernel.SeriesSpec (velSt K u v) a 0 (velPass i) := by
  have hp := velPass_lt i
  obtain ⟨-, hshape⟩ := fieldProgram_shape 0 hp
  have hprog := fieldProgram_velPass 0 i
  refine ⟨by rw [hprog]; simp, coefTotal_velPass i, fun g hg ↦ (hshape g hg).2.2,
    fun g hg ↦ residualKernel_famSpec (hshape g hg).1, fun g hg ↦ ?_⟩
  rw [hprog, List.mem_singleton] at hg
  rw [hg]
  exact groupSpec_velPass hK ha i

/-- The exact first-stage values at the node: `cos β` times the real stages of the field `B a`
for the vectors of the passes. -/
def velH (K : ResidualKernel) (B : ℕ → OddCoefficients 300 150) (u v a : ℕ) (w l : ℕ) : ℝ :=
  if h : IsVelVec w ∧ l < 150 then
    Real.cos (ballBeta u v) * energyStageOne (B a) w ⟨l, h.2⟩ (ballBeta u v)
  else (residualKernel.stageVal (velSt K u v) a w l : ℝ) / 2 ^ 99

/-- The errors of the first stages at the node. -/
def velδ (B : ℕ → OddCoefficients 300 150) (a w l : ℕ) : ℝ :=
  if h : IsVelVec w ∧ l < 150 then
    2 ^ 37 * ∑ m ∈ range (srcRows 300 (vSrc w)), |srcCoeff (B a) (vSrc w) ⟨l, h.2⟩ m| * 6
  else 0

/-- The node constants of the passes (unused by the passes of the velocity). -/
def velκ (n : ℕ) : ℝ := (residualKernel.nodeConst 0 n : ℝ) / 2 ^ 48

/-- The series of the component `i` of the field `a` at the node. -/
def velSeries (K : ResidualKernel) (u v a : ℕ) (i : Fin 3) : ℕ :=
  residualKernel.fieldSeriesOf (velSt K u v) a 0 (velPass i)

/-- At positive ball nodes, the fifteen-vector stage approximation holds with error six times the
absolute data column on the velocity vectors; the unused vectors are represented exactly by
their computed values. -/
theorem abs_velH_sub_le (hK : IsVelData K B) {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {a : ℕ}
    (ha : a < 25) : ∀ w < 15, ∀ l < 150,
      |(residualKernel.stageVal (velSt K u v) a w l : ℝ) - 2 ^ 99 * velH K B u v a w l| ≤
        velδ B a w l := by
  intro w _ l hl
  by_cases hw : IsVelVec w
  · rw [velH, velδ, dite_eq_left ⟨hw, hl⟩, dite_eq_left ⟨hw, hl⟩]
    exact abs_velStageVal_sub_le hK hu hv hw ha ⟨l, hl⟩
  · rw [velH, velδ, dite_eq_right (fun h ↦ hw h.1), dite_eq_right (fun h ↦ hw h.1)]
    field_simp
    simp

/-- The artificial exact node constants used by velocity-only passes reproduce the stored constants
with zero error; these constants are unused by the selected passes. -/
theorem abs_velκ_sub_le : ∀ n < 13,
    |(residualKernel.nodeConst 0 n : ℝ) - 2 ^ 48 * velκ n| ≤ (fun _ ↦ (0 : ℝ)) n := by
  intro n _
  rw [velκ]
  field_simp
  simp

/-- **The series against the exact series.** -/
theorem abs_velSeries_sub_le (hK : IsVelData K B) {u v : ℕ} (hu : 0 < u) (hv : 0 < v) {a : ℕ}
    (ha : a < 25) (i : Fin 3) {q : ℕ} (hq : q < velLen i) :
    |(signedSlot 160 (q + 1) (velSeries K u v a i) : ℝ) -
        2 ^ 100 * seriesEx (velH K B u v a) velκ (velPass i) q| ≤
      seriesErr (velH K B u v a) (velδ B a) velκ (fun _ ↦ 0) (velPass i) q :=
  abs_fieldSeries_sub_le (velSeriesSpec hK ha i) (velPass_lt i) (abs_velH_sub_le hK hu hv ha)
    abs_velκ_sub_le (by rw [fLen_velPass]; exact hq)

/-- The exact series of a velocity pass on any first-stage values `H`: the rows `velVec i` of `H`
on the angular rows of the family `velFam i`. -/
theorem seriesEx_velPass_eq_sum (H : ℕ → ℕ → ℝ) (κ : ℕ → ℝ) (i : Fin 3) (q : ℕ) :
    seriesEx H κ (velPass i) q =
      ∑ l ∈ range 150, H (velVec i) l * resFamExact (velFam i) l (2 * q + velPar i) := by
  unfold seriesEx
  rw [fieldProgramEx_velPass]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
  rw [famIdx_velFam, resPar_velFam]

/-- **The velocity rows of a field from its real first stages**: the component `i` of the velocity
tables of `B` is the combination of the real first stages of the vector `velVec i` with the
angular rows of the family `velFam i`. -/
theorem fieldU_eq_sum_energyStageOne (B : OddCoefficients 300 150) (i : Fin 3) (β : ℝ) (t : ℕ) :
    fieldU B i β t =
      ∑ l : Fin 150, energyStageOne B (velVec i) l β * resFamExact (velFam i) l t := by
  fin_cases i
  · simp only [Fin.zero_eta, fieldU_zero, FiniteRank.rowCombination]
    refine sum_congr rfl fun l _ ↦ ?_
    change B.radialRowOf cosMode l β * _ = energyStageOne B 0 l β * resFamExact 0 l t
    rw [resFamExact_coe_zero, OddCoefficients.radialRowOf_eq_cForm]
    rfl
  · simp only [Fin.mk_one, fieldU_one, FiniteRank.rowCombination]
    refine sum_congr rfl fun l _ ↦ ?_
    change B.polarRowOf cosMode l β * _ = energyStageOne B 3 l β * resFamExact 1 l t
    rw [resFamExact_coe_one, OddCoefficients.polarRowOf_eq_cForm]
    have hμ : (2 * ((2 * ((l : ℕ) : ℝ) + 1) * (2 * ((l : ℕ) : ℝ) + 2))) ≠ 0 := by positivity
    simp only [angularMu]
    field_simp
    rw [mul_comm (FiniteRank.polarLaurent 150 l t)]
    rfl
  · simp only [Fin.reduceFinMk, fieldU_two, FiniteRank.rowCombination]
    refine sum_congr rfl fun l _ ↦ ?_
    change B.swirlRowOf cosMode l β * _ = energyStageOne B 6 l β * resFamExact 3 l t
    rw [resFamExact_coe_three, OddCoefficients.swirlRowOf_eq_cForm]
    rfl

/-- The exact series at the node is `cos β` times the velocity row of the stored field. -/
theorem seriesEx_velPass (K : ResidualKernel) (B : ℕ → OddCoefficients 300 150) (u v a : ℕ)
    (i : Fin 3) (q : ℕ) :
    seriesEx (velH K B u v a) velκ (velPass i) q = Real.cos (ballBeta u v) *
      fieldU (B a) i (ballBeta u v) (2 * q + velPar i) := by
  rw [seriesEx_velPass_eq_sum, fieldU_eq_sum_energyStageOne, mul_sum,
    ← Fin.sum_univ_eq_sum_range (fun l ↦ velH K B u v a (velVec i) l *
      resFamExact (velFam i) l (2 * q + velPar i))]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [velH, dite_eq_left ⟨isVelVec_velVec i, l.isLt⟩]
  ring

/-! ### The rounding of the coefficients -/

/-- The positive-minus-negative coefficient encoding is symmetric rounding of the signed 160-bit
series coefficient by `2^52`, with ties away from zero. -/
theorem velBallPos_sub_neg (S q : ℕ) :
    ((velBallPos S q : ℤ) - velBallNeg S q) = symRound (signedSlot 160 (q + 1) S) (2 ^ 52) := by
  have hb : slotBias 160 = 2 ^ 159 := slotBias_succ 159
  unfold velBallPos velBallNeg signedSlot symRound
  rw [hb]
  obtain ⟨y, hy⟩ : ∃ y, slot 160 (q + 1) S = y := ⟨_, rfl⟩
  rw [hy]
  have h2 : ((2 : ℕ) : ℤ) ^ 52 = ((2 ^ 52 : ℕ) : ℤ) := by norm_num
  by_cases h : 2 ^ 159 ≤ y
  · rw [show Nat.ble (2 ^ 159) y = true from Nat.ble_eq.mpr h, Bool.cond_true, Bool.cond_true,
      ite_eq_left (by have : ((2 ^ 159 : ℕ) : ℤ) ≤ y := by exact_mod_cast h
                      push_cast at this ⊢; linarith)]
    simp only [Nat.add_eq, Nat.sub_eq, Nat.cast_zero, sub_zero]
    rw [show ∀ x y : ℕ, Nat.div x y = x / y from fun _ _ ↦ rfl, Int.natCast_ediv, Nat.cast_add,
      Nat.cast_sub h]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [show 2 * ((y : ℤ) - 2 ^ 159) + 2 ^ 52 = 2 * ((y : ℤ) - 2 ^ 159 + 2 ^ 51) by ring,
      show (2 : ℤ) * 2 ^ 52 = 2 * 2 ^ 52 from rfl, Int.mul_ediv_mul_of_pos _ _ (by norm_num)]
  · have h' : y < 2 ^ 159 := Nat.lt_of_not_le h
    rw [show Nat.ble (2 ^ 159) y = false from by
        cases hb' : Nat.ble (2 ^ 159) y
        · rfl
        · exact absurd (Nat.ble_eq.mp hb') h, Bool.cond_false, Bool.cond_false,
      ite_eq_right (by have : (y : ℤ) < ((2 ^ 159 : ℕ) : ℤ) := by exact_mod_cast h'
                       push_cast at this ⊢; linarith)]
    simp only [Nat.add_eq, Nat.sub_eq, Nat.cast_zero, zero_sub]
    rw [show ∀ x y : ℕ, Nat.div x y = x / y from fun _ _ ↦ rfl, Int.natCast_ediv, Nat.cast_add,
      Nat.cast_sub h'.le]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [show 2 * -((y : ℤ) - 2 ^ 159) + 2 ^ 52 = 2 * (2 ^ 159 - (y : ℤ) + 2 ^ 51) by ring,
      Int.mul_ediv_mul_of_pos _ _ (by norm_num)]

/-- The signed velocity-row polynomial places the negated symmetrically rounded series coefficients
at indices `2*q+par`, in base `2^128`. -/
theorem velBallRowPack_eq (S par n : ℕ) :
    velBallRowPack S par n = ∑ q ∈ range n,
      -symRound (signedSlot 160 (q + 1) S) (2 ^ 52) * (2 : ℤ) ^ (128 * (2 * q + par)) := by
  unfold velBallRowPack
  rw [show ∀ x y : ℤ, Int.sub x y = x - y from fun _ _ ↦ rfl, Int.ofNat_eq_natCast,
    Int.ofNat_eq_natCast, natSum_eq_sum, natSum_eq_sum, Nat.cast_sum, Nat.cast_sum,
    ← sum_sub_distrib]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [← velBallPos_sub_neg]
  simp only [Nat.mul_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

/-! ### The slot functions -/

/-- The slot functions of the table rows of the field `a`: the rounded coefficients of the
negated series at their slots `2q + par` in the part of the component (cosine for the radial
component, sine otherwise), `0` elsewhere and for `a ≥ 25`. -/
def velBallTc (K : ResidualKernel) (u v a : ℕ) (i : Fin 3) (τ : Bool) (t : ℕ) : ℤ :=
  if a < 25 ∧ τ = decide (i ≠ 0) ∧ t % 2 = velPar i ∧ t / 2 < velLen i then
    -symRound (signedSlot 160 (t / 2 + 1) (velSeries K u v a i)) (2 ^ 52)
  else 0

/-- The velocity layout selects one of the two Laurent coefficient parities. -/
theorem velPar_lt (i : Fin 3) : velPar i < 2 := by
  fin_cases i <;> simp [velPar]

/-- Every parity-selected velocity coefficient lies within the 601-slot angular window, with at most
one unused terminal parity position. -/
theorem velLen_par (i : Fin 3) : 2 * velLen i + velPar i ≤ 602 := by
  fin_cases i <;> simp [velLen, velPar]

/-- The component length and parity cover every index of their parity in the 601-slot angular
window. -/
theorem velLen_par_ge (i : Fin 3) : 601 ≤ 2 * velLen i + velPar i := by
  fin_cases i <;> simp [velLen, velPar]

/-- Sums over the slots of one parity. -/
theorem sum_range_601_parity {M : Type*} [AddCommMonoid M] {par n : ℕ} (hpar : par < 2)
    (hn : 2 * n + par ≤ 602) (G : ℕ → M) :
    ∑ t ∈ range 601, (if t % 2 = par ∧ t / 2 < n then G t else 0) =
      ∑ q ∈ range n, G (2 * q + par) := by
  rw [← sum_filter]
  have e : (range 601).filter (fun t ↦ t % 2 = par ∧ t / 2 < n) =
      (range n).map ⟨fun q ↦ 2 * q + par, fun a b h ↦ by simp only at h; omega⟩ := by
    ext t
    simp only [mem_filter, mem_range, mem_map]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨t / 2, h3, ?_⟩
      change 2 * (t / 2) + par = t
      omega
    · rintro ⟨q, hq, hqt⟩
      change 2 * q + par = t at hqt
      omega
  rw [e, sum_map]
  rfl

/-- The velocity-table constructor is the table built from the radial, overwritten polar and swirl
first-stage packs at the same rational node. -/
theorem velBallTables_apply (K : ResidualKernel) (u v a : ℕ) : velBallTables K u v a =
    velBallTablesOf (velBallStage K (velBallModes u v).1 0)
      (velBallStage K (velBallModes u v).1 1) (velBallStage K (velBallModes u v).1 2) a := rfl

/-- For a stored field, only the radial cosine row and polar/swirl sine rows are populated; each
uses its component length, parity and velocity-series pack. -/
theorem velBallTables_active (K : ResidualKernel) {u v a : ℕ} (ha : a < 25) :
    velBallTables K u v a = ⟨velBallRowPack (velSeries K u v a 0) (velPar 0) (velLen 0), 0, 0,
      velBallRowPack (velSeries K u v a 1) (velPar 1) (velLen 1), 0,
      velBallRowPack (velSeries K u v a 2) (velPar 2) (velLen 2)⟩ := by
  rw [velBallTables_apply K, velBallTablesOf, ite_eq_left ha]
  rfl

/-- **The packed rows are those of the kernel.** -/
theorem velBallTables_get (K : ResidualKernel) (u v a : ℕ) (i : Fin 3) (τ : Bool) :
    (velBallTables K u v a).get i τ = zPack 128 601 (velBallTc K u v a i τ) := by
  by_cases ha : a < 25
  swap
  · have e : velBallTc K u v a i τ = fun _ ↦ 0 := funext fun t ↦ by
      unfold velBallTc
      rw [ite_eq_right (fun h ↦ ha h.1)]
    rw [e, velBallTables_apply K, velBallTablesOf, ite_eq_right ha]
    simp only [zPack, zero_mul, sum_const_zero]
    fin_cases i <;> cases τ <;> rfl
  have key : (velBallTables K u v a).get i τ =
      if τ = decide (i ≠ 0) then velBallRowPack (velSeries K u v a i) (velPar i) (velLen i)
      else 0 := by
    rw [velBallTables_active K ha]
    fin_cases i <;> cases τ <;> simp [TableRows.get]
  rw [key]
  by_cases hτ : τ = decide (i ≠ 0)
  · rw [ite_eq_left hτ, velBallRowPack_eq]
    unfold zPack velBallTc
    have hc : ∀ t, (if a < 25 ∧ τ = decide (i ≠ 0) ∧ t % 2 = velPar i ∧ t / 2 < velLen i then
        -symRound (signedSlot 160 (t / 2 + 1) (velSeries K u v a i)) (2 ^ 52) else 0) *
          (2 : ℤ) ^ (128 * t) =
        if t % 2 = velPar i ∧ t / 2 < velLen i then
          -symRound (signedSlot 160 (t / 2 + 1) (velSeries K u v a i)) (2 ^ 52) * 2 ^ (128 * t)
        else 0 := fun t ↦ by
      by_cases h : t % 2 = velPar i ∧ t / 2 < velLen i
      · rw [ite_eq_left ⟨ha, hτ, h⟩, ite_eq_left h]
      · rw [ite_eq_right (fun h' ↦ h h'.2.2), ite_eq_right h, zero_mul]
    rw [sum_congr rfl fun t _ ↦ hc t, sum_range_601_parity (velPar_lt i) (velLen_par i)]
    refine sum_congr rfl fun q _ ↦ ?_
    have hpar := velPar_lt i
    rw [show (2 * q + velPar i) / 2 = q by omega]
  · rw [ite_eq_right hτ]
    have e : velBallTc K u v a i τ = fun _ ↦ 0 :=
      funext fun t ↦ by unfold velBallTc; rw [ite_eq_right (fun h ↦ hτ h.2.1)]
    rw [e]
    simp only [zPack, zero_mul, sum_const_zero]

/-! ### The trigonometric sums -/

/-- For a stored field, the row synthesis sums the negated series coefficients rounded by `2^52`,
interpreted at scale `2^-48` on the component parity slots. -/
theorem tableTrig_velBallTc (K : ResidualKernel) {a : ℕ} (ha : a < 25) (u v : ℕ) (i : Fin 3)
    (θ : ℝ) :
    tableTrig (velBallTc K u v a) i θ = ∑ q ∈ range (velLen i),
      -(symRound (signedSlot 160 (q + 1) (velSeries K u v a i)) (2 ^ 52) : ℝ) / 2 ^ 48 *
        trigFun (decide (i ≠ 0)) (trigArg 300 (2 * q + velPar i) θ) := by
  set τ₀ := decide (i ≠ 0) with hτ₀
  have hact : trigSum 300 (fun t ↦ (velBallTc K u v a i τ₀ t : ℝ) / 2 ^ 48) τ₀ θ =
      ∑ q ∈ range (velLen i),
        -(symRound (signedSlot 160 (q + 1) (velSeries K u v a i)) (2 ^ 52) : ℝ) / 2 ^ 48 *
          trigFun τ₀ (trigArg 300 (2 * q + velPar i) θ) := by
    unfold trigSum
    rw [show 2 * 300 + 1 = 601 from rfl]
    have hc : ∀ t, (velBallTc K u v a i τ₀ t : ℝ) / 2 ^ 48 * trigFun τ₀ (trigArg 300 t θ) =
        if t % 2 = velPar i ∧ t / 2 < velLen i then
          -(symRound (signedSlot 160 (t / 2 + 1) (velSeries K u v a i)) (2 ^ 52) : ℝ) / 2 ^ 48 *
            trigFun τ₀ (trigArg 300 t θ) else 0 := fun t ↦ by
      unfold velBallTc
      by_cases h : t % 2 = velPar i ∧ t / 2 < velLen i
      · rw [ite_eq_left ⟨ha, rfl, h⟩, ite_eq_left h]
        push_cast
        ring
      · rw [ite_eq_right (fun h' ↦ h h'.2.2), ite_eq_right h]
        simp
    rw [sum_congr rfl fun t _ ↦ hc t, sum_range_601_parity (velPar_lt i) (velLen_par i)]
    refine sum_congr rfl fun q _ ↦ ?_
    have hpar := velPar_lt i
    rw [show (2 * q + velPar i) / 2 = q by omega]
  have hzero : trigSum 300 (fun t ↦ (velBallTc K u v a i (!τ₀) t : ℝ) / 2 ^ 48) (!τ₀) θ = 0 := by
    unfold trigSum
    refine sum_eq_zero fun t _ ↦ ?_
    have h0 : velBallTc K u v a i (!τ₀) t = 0 := by
      unfold velBallTc
      refine ite_eq_right (fun h ↦ ?_)
      have h2 := h.2.1
      rw [← hτ₀] at h2
      cases hd : τ₀ <;> simp [hd] at h2
    change (velBallTc K u v a i (!τ₀) t : ℝ) / 2 ^ 48 * trigFun (!τ₀) (trigArg 300 t θ) = 0
    rw [h0]
    simp
  unfold tableTrig
  cases hd : τ₀
  · rw [hd] at hact hzero
    simp only [Bool.not_false] at hzero
    rw [hact, hzero, add_zero]
  · rw [hd] at hact hzero
    simp only [Bool.not_true] at hzero
    rw [hact, hzero, zero_add]

/-- The exact table function: the frame component `i` of the frozen velocity of the field `B a`
over the normalization, `-cos β · U_i(β, θ)` with the velocity tables of `B a`. -/
def velBallT (B : ℕ → OddCoefficients 300 150) (u v a : ℕ) (i : Fin 3) (θ : ℝ) : ℝ :=
  -(Real.cos (ballBeta u v) * ((B a).velocityTrig i).eval (ballBeta u v) θ)

/-- The exact normalized frozen velocity component is continuous in angle at any fixed ball node, as
a trigonometric polynomial times the fixed radial cosine factor. -/
theorem continuous_velBallT (B : ℕ → OddCoefficients 300 150) (u v a : ℕ) (i : Fin 3) :
    Continuous (velBallT B u v a i) :=
  (continuous_const.mul (((B a).velocityTrig i).continuous_eval.comp
    (continuous_const.prodMk continuous_id))).neg

/-- Each odd velocity table is the ball-kernel trigonometric synthesis of its 601-slot Laurent row,
using radial cosine and polar/swirl sine conventions. -/
theorem eval_velocityTrig_eq_trig (B : OddCoefficients 300 150) (i : Fin 3) (β θ : ℝ) :
    (B.velocityTrig i).eval β θ = ∑ t ∈ range 601,
      fieldU B i β t * trigFun (decide (i ≠ 0)) (trigArg 300 t θ) := by
  fin_cases i
  · change (B.velocityTrig 0).eval β θ = ∑ t ∈ range 601,
      fieldU B 0 β t * trigFun false (trigArg 300 t θ)
    rw [← laurentCos_fieldU_zero B β θ]
    unfold PDE.Analysis.laurentCos trigFun trigArg
    simp
  · change (B.velocityTrig 1).eval β θ = ∑ t ∈ range 601,
      fieldU B 1 β t * trigFun true (trigArg 300 t θ)
    rw [← laurentSin_fieldU_one B β θ]
    unfold PDE.Analysis.laurentSin trigFun trigArg
    simp
  · change (B.velocityTrig 2).eval β θ = ∑ t ∈ range 601,
      fieldU B 2 β t * trigFun true (trigArg 300 t θ)
    rw [← laurentSin_fieldU_two B β θ]
    unfold PDE.Analysis.laurentSin trigFun trigArg
    simp

/-- The odd velocity coefficient row has the component parity selected by `velPar`, so synthesis can
be reduced to its compact parity window. -/
theorem fieldU_par (B : OddCoefficients 300 150) (i : Fin 3) (β : ℝ) :
    PDE.Analysis.HasLaurentParity (velPar i) (fieldU B i β) := by
  fin_cases i
  · exact fieldU_zero_par B β
  · exact fieldU_one_par B β
  · exact fieldU_two_par B β

/-- The normalized frozen velocity component is the negative compact synthesis of the exact velocity
pass; its stage data include the compactification factor `cos β`. -/
theorem velBallT_eq_sum (K : ResidualKernel) (B : ℕ → OddCoefficients 300 150) (u v a : ℕ)
    (i : Fin 3) (θ : ℝ) :
    velBallT B u v a i θ = -∑ q ∈ range (velLen i), seriesEx (velH K B u v a) velκ (velPass i) q *
      trigFun (decide (i ≠ 0)) (trigArg 300 (2 * q + velPar i) θ) := by
  rw [velBallT, eval_velocityTrig_eq_trig, mul_sum]
  refine congrArg Neg.neg ?_
  have hc : ∀ t ∈ range 601, Real.cos (ballBeta u v) * (fieldU (B a) i (ballBeta u v) t *
      trigFun (decide (i ≠ 0)) (trigArg 300 t θ)) =
      if t % 2 = velPar i ∧ t / 2 < velLen i then Real.cos (ballBeta u v) *
        (fieldU (B a) i (ballBeta u v) t * trigFun (decide (i ≠ 0)) (trigArg 300 t θ))
      else 0 := fun t ht ↦ by
    by_cases h : t % 2 = velPar i
    · have hl := velLen_par_ge i
      have ht' := mem_range.mp ht
      rw [ite_eq_left ⟨h, by omega⟩]
    · rw [ite_eq_right (fun h' ↦ h h'.1)]
      have h0 : fieldU (B a) i (ballBeta u v) t = 0 := by
        by_contra hne
        exact h (fieldU_par (B a) i (ballBeta u v) t hne)
      rw [h0, zero_mul, mul_zero]
  rw [sum_congr rfl hc, sum_range_601_parity (velPar_lt i) (velLen_par i)]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [seriesEx_velPass]
  ring

/-- For valid velocity data and positive ball-node parameters, summing coefficientwise errors over
the component window is bounded by the velocity-pass ℓ¹ series budget. -/
theorem sum_seriesErr_velPass_le (hK : IsVelData K B) {u v a : ℕ} (hu : 0 < u) (hv : 0 < v)
    (ha : a < 25) (i : Fin 3) :
    ∑ q ∈ range (velLen i), seriesErr (velH K B u v a) (velδ B a) velκ (fun _ ↦ 0) (velPass i) q ≤
      seriesErrL1 (velH K B u v a) (velδ B a) velκ (fun _ ↦ 0) (velPass i) := by
  have h := sum_seriesErr_le (H := velH K B u v a) (δ := velδ B a)
    (fun w _ l hl ↦ (abs_nonneg _).trans (abs_velH_sub_le hK hu hv ha w (by omega) l hl))
    abs_velκ_sub_le (velPass_lt i)
  rwa [fLen_velPass] at h


/-! ### The sizes of the stored coefficients and of the families -/

/-- The natural component-family selector used in the budgets agrees with the finite-component
family selector used in the velocity pass. -/
theorem velFamN_eq (i : Fin 3) : velFamN i = velFam i := by
  fin_cases i <;> rfl

/-- The exact velocity stage is bounded by the absolute data column divided by `2^37`, since both
the radial cosine modes and compactification cosine have magnitude at most one. -/
theorem abs_velH_le (hK : IsVelData K B) {u v a l : ℕ} (ha : a < 25) (hl : l < 150)
    (i : Fin 3) : |velH K B u v a (velVec i) l| ≤ (velColSum K i a l : ℝ) / 2 ^ 37 := by
  have hs : vSrc (velVec i) < 3 := vSrc_lt_of_isVelVec (isVelVec_velVec i)
  rw [velH, dite_eq_left ⟨isVelVec_velVec i, hl⟩, abs_mul,
    energyStageOne_of_isVelVec (B a) (isVelVec_velVec i)]
  have h1 : |∑ m ∈ range (srcRows 300 (vSrc (velVec i))),
      srcCoeff (B a) (vSrc (velVec i)) ⟨l, hl⟩ m * cosMode m (ballBeta u v)| ≤
        (velColSum K i a l : ℝ) / 2 ^ 37 := by
    have e := hK.sum_abs_srcCoeff ha hs ⟨l, hl⟩
    rw [vSrc_velVec] at e ⊢
    rw [← e]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cosMode_le m _)
  calc _ ≤ 1 * ((velColSum K i a l : ℝ) / 2 ^ 37) :=
        mul_le_mul (Real.abs_cos_le_one _) h1 (abs_nonneg _) (by norm_num)
    _ = _ := one_mul _

/-- The velocity-stage error is exactly six times the stored absolute data-column sum, expressing
the uniform six-unit mode error in integer source units. -/
theorem velδ_eq (hK : IsVelData K B) {a l : ℕ} (ha : a < 25) (hl : l < 150) (i : Fin 3) :
    velδ B a (velVec i) l = 6 * (velColSum K i a l : ℝ) := by
  have hs : vSrc (velVec i) < 3 := vSrc_lt_of_isVelVec (isVelVec_velVec i)
  have e := hK.sum_abs_srcCoeff ha hs ⟨l, hl⟩
  rw [vSrc_velVec] at e
  rw [velδ, dite_eq_left ⟨isVelVec_velVec i, hl⟩, ← sum_mul, vSrc_velVec, e]
  field_simp

/-- **The error of the series in `ℓ¹`.** -/
theorem seriesErrL1_velPass_le (hK : IsVelData K B) {u v a : ℕ} (ha : a < 25) (i : Fin 3) :
    seriesErrL1 (velH K B u v a) (velδ B a) velκ (fun _ ↦ 0) (velPass i) ≤ 65235 * 2 ^ 51 := by
  unfold seriesErrL1
  rw [fieldProgramR_velPass]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [famIdx_velFam]
  have hterm : ∀ l ∈ range 150,
      scalErr 99 (velH K B u v a) (velδ B a) [((1, 0), velVec i)] l *
          (2 ^ 52 * famL1 (velFam i) l + (famNnz (velFam i) l : ℝ) / 2) +
        2 ^ 47 * |scalEx (velH K B u v a) [((1, 0), velVec i)] l| * famNnz (velFam i) l ≤
      ((((2 ^ 50 + 6 * velColSum K i a l) * (famL1Num (velFamN i) l + famNnzNum (velFamN i) l) +
        2 ^ 62 * velColSum K i a l * famNnzNum (velFamN i) l : ℕ) : ℝ)) / 2 ^ 52 := by
    intro l hl
    have hl' := mem_range.mp hl
    have hF := velFam_lt i
    rw [velFamN_eq]
    have hA := famL1_le_num (velFam i) hF l hl'
    have hZ := famNnz_eq (velFam i) hF l hl'
    have hH := abs_velH_le hK (u := u) (v := v) ha hl' i
    have hδ := velδ_eq hK ha hl' i
    simp only [scalErr, scalEx, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, abs_one, mul_one, zero_mul, one_mul]
    rw [hδ, hZ]
    have hS : (0 : ℝ) ≤ velColSum K i a l := Nat.cast_nonneg _
    have hA0 : (0 : ℝ) ≤ famL1 (velFam i) l := by
      unfold famL1; exact sum_nonneg fun _ _ ↦ abs_nonneg _
    push_cast
    have e1 : (1 / 2 + 2 ^ 48 * (6 * (velColSum K i a l : ℝ)) / 2 ^ 99) =
        (2 ^ 50 + 6 * (velColSum K i a l : ℝ)) / 2 ^ 51 := by ring
    rw [e1]
    have hZ0 : (0 : ℝ) ≤ famNnzNum (velFam i) l := Nat.cast_nonneg _
    calc (2 ^ 50 + 6 * (velColSum K i a l : ℝ)) / 2 ^ 51 *
          (2 ^ 52 * famL1 (velFam i) l + (famNnzNum (velFam i) l : ℝ) / 2) +
          2 ^ 47 * |velH K B u v a (velVec i) l| * famNnzNum (velFam i) l
        ≤ (2 ^ 50 + 6 * (velColSum K i a l : ℝ)) / 2 ^ 51 *
          (2 ^ 52 * ((famL1Num (velFam i) l : ℝ) / 2 ^ 53) + (famNnzNum (velFam i) l : ℝ) / 2) +
          2 ^ 47 * ((velColSum K i a l : ℝ) / 2 ^ 37) * famNnzNum (velFam i) l := by
          gcongr
      _ = _ := by ring
  calc _ ≤ ∑ l ∈ range 150, ((((2 ^ 50 + 6 * velColSum K i a l) *
          (famL1Num (velFamN i) l + famNnzNum (velFamN i) l) +
          2 ^ 62 * velColSum K i a l * famNnzNum (velFamN i) l : ℕ) : ℝ)) / 2 ^ 52 :=
        sum_le_sum hterm
    _ = (velErrNum (velColSum K i a) i : ℝ) / 2 ^ 52 := by
        rw [← sum_div, velErrNum, natSum_eq_sum, Nat.cast_sum]
    _ ≤ (65235 * 2 ^ 103 : ℕ) / 2 ^ 52 := by
        gcongr
        exact_mod_cast (hK.budget_le ha i.isLt).1
    _ = 65235 * 2 ^ 51 := by push_cast; ring

/-! ### The table rows against the exact series -/

/-- Either angular sine or cosine used by the ball kernel has magnitude at most one, converting
coefficient ℓ¹ errors into uniform angular errors. -/
theorem abs_trigFun_le (s : Bool) (x : ℝ) : |trigFun s x| ≤ 1 := by
  unfold trigFun
  split_ifs
  · exact Real.abs_sin_le_one _
  · exact Real.abs_cos_le_one _

/-- **The trigonometric sums of the table rows against the exact series.** -/
theorem abs_tableTrig_velBallTc_sub_le (hK : IsVelData K B) {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    {a : ℕ} (ha : a < 25) (i : Fin 3) (θ : ℝ) :
    |tableTrig (velBallTc K u v a) i θ - velBallT B u v a i θ| ≤ 1 / 2 ^ 33 := by
  rw [tableTrig_velBallTc K ha, velBallT_eq_sum K, sub_neg_eq_add, ← sum_add_distrib]
  have hb : ∀ q ∈ range (velLen i),
      |-(symRound (signedSlot 160 (q + 1) (velSeries K u v a i)) (2 ^ 52) : ℝ) / 2 ^ 48 *
          trigFun (decide (i ≠ 0)) (trigArg 300 (2 * q + velPar i) θ) +
        seriesEx (velH K B u v a) velκ (velPass i) q *
          trigFun (decide (i ≠ 0)) (trigArg 300 (2 * q + velPar i) θ)| ≤
      seriesErr (velH K B u v a) (velδ B a) velκ (fun _ ↦ 0) (velPass i) q / 2 ^ 100 +
        1 / 2 ^ 49 := by
    intro q hq
    have h1 := abs_velSeries_sub_le hK hu hv ha i (mem_range.mp hq)
    have h2 := abs_div_sub_symRound_le (signedSlot 160 (q + 1) (velSeries K u v a i))
      (show 0 < 2 ^ 52 by positivity)
    rw [← add_mul, abs_mul]
    have hT := abs_trigFun_le (decide (i ≠ 0)) (trigArg 300 (2 * q + velPar i) θ)
    have hE0 : 0 ≤ seriesErr (velH K B u v a) (velδ B a) velκ (fun _ ↦ 0) (velPass i) q :=
      (abs_nonneg _).trans h1
    have key : |-(symRound (signedSlot 160 (q + 1) (velSeries K u v a i)) (2 ^ 52) : ℝ) / 2 ^ 48 +
        seriesEx (velH K B u v a) velκ (velPass i) q| ≤
        seriesErr (velH K B u v a) (velδ B a) velκ (fun _ ↦ 0) (velPass i) q / 2 ^ 100 +
          1 / 2 ^ 49 := by
      have e : -(symRound (signedSlot 160 (q + 1) (velSeries K u v a i)) (2 ^ 52) : ℝ) / 2 ^ 48 +
          seriesEx (velH K B u v a) velκ (velPass i) q =
          -(((signedSlot 160 (q + 1) (velSeries K u v a i) : ℝ) -
            2 ^ 100 * seriesEx (velH K B u v a) velκ (velPass i) q) / 2 ^ 100) +
          ((signedSlot 160 (q + 1) (velSeries K u v a i) : ℝ) / ((2 ^ 52 : ℕ) : ℝ) -
            symRound (signedSlot 160 (q + 1) (velSeries K u v a i)) (2 ^ 52)) / 2 ^ 48 := by
        push_cast
        field_simp
        ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 100)]
        exact div_le_div_of_nonneg_right h1 (by positivity)
      · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)]
        calc _ ≤ (1 / 2 : ℝ) / 2 ^ 48 := div_le_div_of_nonneg_right h2 (by positivity)
          _ = 1 / 2 ^ 49 := by norm_num
    calc _ ≤ (seriesErr (velH K B u v a) (velδ B a) velκ (fun _ ↦ 0) (velPass i) q / 2 ^ 100 +
          1 / 2 ^ 49) * 1 := mul_le_mul key hT (abs_nonneg _) (by positivity)
      _ = _ := mul_one _
  have hS := sum_seriesErr_velPass_le hK hu hv ha i
  have hL := seriesErrL1_velPass_le hK (u := u) (v := v) ha i
  have hlen : (velLen i : ℝ) ≤ 301 := by
    have : velLen i ≤ 301 := by fin_cases i <;> simp [velLen]
    exact_mod_cast this
  calc _ ≤ ∑ q ∈ range (velLen i),
        (seriesErr (velH K B u v a) (velδ B a) velκ (fun _ ↦ 0) (velPass i) q / 2 ^ 100 +
          1 / 2 ^ 49) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum hb)
    _ = (∑ q ∈ range (velLen i),
          seriesErr (velH K B u v a) (velδ B a) velκ (fun _ ↦ 0) (velPass i) q) / 2 ^ 100 +
          velLen i / 2 ^ 49 := by
        rw [sum_add_distrib, ← sum_div, sum_const, card_range, nsmul_eq_mul]
        ring
    _ ≤ (65235 * 2 ^ 51) / 2 ^ 100 + 301 / 2 ^ 49 := by
        gcongr
        exact hS.trans hL
    _ = 1 / 2 ^ 33 := by norm_num

/-- **The exact series is at most `1000`.** -/
theorem abs_velBallT_le (hK : IsVelData K B) {u v a : ℕ} (ha : a < 25) (i : Fin 3) (θ : ℝ) :
    |velBallT B u v a i θ| ≤ 1000 := by
  rw [velBallT_eq_sum K, abs_neg]
  have hfl : ∀ l < 150, ∑ q ∈ range (velLen i), |resFamExact (velFam i) l (2 * q + velPar i)| =
      famL1 (velFam i) l := fun l _ ↦ by
    unfold famL1
    rw [resPar_velFam, show resFamLen (velFam i) = velLen i by fin_cases i <;> rfl]
  calc _ ≤ ∑ q ∈ range (velLen i), |seriesEx (velH K B u v a) velκ (velPass i) q| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q _ ↦ by
          rw [abs_mul]
          exact (mul_le_of_le_one_right (abs_nonneg _) (abs_trigFun_le _ _)))
    _ ≤ ∑ q ∈ range (velLen i), ∑ l ∈ range 150,
          |velH K B u v a (velVec i) l| * |resFamExact (velFam i) l (2 * q + velPar i)| :=
        sum_le_sum fun q _ ↦ by
          rw [seriesEx_velPass_eq_sum]
          exact (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun l _ ↦ abs_mul _ _))
    _ = ∑ l ∈ range 150, |velH K B u v a (velVec i) l| * famL1 (velFam i) l := by
        rw [sum_comm]
        refine sum_congr rfl fun l hl ↦ ?_
        rw [← mul_sum, hfl l (mem_range.mp hl)]
    _ ≤ ∑ l ∈ range 150, (velColSum K i a l : ℝ) / 2 ^ 37 *
          ((famL1Num (velFamN i) l : ℝ) / 2 ^ 53) := sum_le_sum fun l hl ↦ by
        have hl' := mem_range.mp hl
        have hA := famL1_le_num (velFam i) (velFam_lt i) l hl'
        rw [← velFamN_eq] at hA ⊢
        have hA0 : (0 : ℝ) ≤ famL1 (velFamN i) l := by
          unfold famL1; exact sum_nonneg fun _ _ ↦ abs_nonneg _
        exact mul_le_mul (abs_velH_le hK ha hl' i) hA hA0 (by positivity)
    _ = (velTauNum (velColSum K i a) i : ℝ) / 2 ^ 90 := by
        rw [velTauNum, natSum_eq_sum, Nat.cast_sum, sum_div]
        refine sum_congr rfl fun l _ ↦ ?_
        push_cast
        ring
    _ ≤ (1000 * 2 ^ 90 : ℕ) / 2 ^ 90 := by
        gcongr
        exact_mod_cast (hK.budget_le ha i.isLt).2
    _ = 1000 := by push_cast; ring

/-- The coefficients of the velocity rows are at most `2 ^ 108`. -/
theorem abs_velBallTc_le (K : ResidualKernel) (u v a : ℕ) (i : Fin 3) (τ : Bool) (t : ℕ) :
    |velBallTc K u v a i τ t| ≤ 2 ^ 108 := by
  unfold velBallTc
  split_ifs
  · rw [abs_neg]
    set x := signedSlot 160 (t / 2 + 1) (velSeries K u v a i)
    have h := abs_div_sub_symRound_le x (show 0 < 2 ^ 52 by positivity)
    have hx : |(x : ℝ)| ≤ 2 ^ 159 := by
      have h1 := slot_lt 160 (t / 2 + 1) (velSeries K u v a i)
      have h1' : ((slot 160 (t / 2 + 1) (velSeries K u v a i) : ℕ) : ℝ) < 2 ^ 160 := by
        exact_mod_cast h1
      have h0 : (0 : ℝ) ≤ ((slot 160 (t / 2 + 1) (velSeries K u v a i) : ℕ) : ℝ) :=
        Nat.cast_nonneg _
      simp only [x, signedSlot, show slotBias 160 = 2 ^ 159 from slotBias_succ 159]
      push_cast
      rw [abs_le]
      constructor <;> linarith
    have hr : |(symRound x (2 ^ 52) : ℝ)| ≤ 2 ^ 108 := by
      have e : (symRound x (2 ^ 52) : ℝ) = (x : ℝ) / ((2 ^ 52 : ℕ) : ℝ) -
          ((x : ℝ) / ((2 ^ 52 : ℕ) : ℝ) - symRound x (2 ^ 52)) := by ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((2 ^ 52 : ℕ) : ℝ))]
      have : |(x : ℝ)| / ((2 ^ 52 : ℕ) : ℝ) ≤ 2 ^ 107 := by
        rw [div_le_iff₀ (by positivity)]
        push_cast
        linarith
      linarith
    exact_mod_cast hr
  · simp

/-- **The rows fit in signed slots of `128` bits.** -/
theorem zFits_velBallTc (K : ResidualKernel) (u v a : ℕ) (i : Fin 3) (τ : Bool) :
    ZFits 128 601 (velBallTc K u v a i τ) := by
  intro t _
  have hb := abs_velBallTc_le K u v a i τ t
  rw [abs_le] at hb
  norm_num
  constructor <;> linarith

/-! ### The reflection of the rows -/

/-- The sign of the reflection of the series of the component: `+` for the cosine series of the
radial component, `-` for the sine series. -/
def velSign (i : Fin 3) : ℤ := if (i : ℕ) = 0 then 1 else -1

/-- Exact velocity-family numerators reflect symmetrically for the radial component and
antisymmetrically for the sine components about Laurent center 300. -/
theorem resNum_velFam_reflect (i : Fin 3) {l t : ℕ} (hl : l < 150) (ht : t < 601) :
    resNum (velFam i) l (600 - t) = velSign i * resNum (velFam i) l t := by
  have hF := velFam_lt i
  have hD : (0 : ℝ) < resDen (velFam i) l := by exact_mod_cast resDen_pos _ _
  have hex : resFamExact (velFam i) l (600 - t) = (velSign i : ℝ) * resFamExact (velFam i) l t := by
    fin_cases i
    · have h := FiniteRank.isLaurentSymm_scalarLaurent (L := 150) ⟨l, hl⟩ t ht
      have e := resFamExact_coe_zero ⟨l, hl⟩
      simp only at e
      change resFamExact 0 l (600 - t) = ((1 : ℤ) : ℝ) * resFamExact 0 l t
      rw [e, Int.cast_one, one_mul]
      exact h
    · have h := FiniteRank.isLaurentAnti_polarLaurent (L := 150) ⟨l, hl⟩ t ht
      have e := resFamExact_coe_one ⟨l, hl⟩
      simp only at e
      change resFamExact 1 l (600 - t) = ((-1 : ℤ) : ℝ) * resFamExact 1 l t
      rw [e]
      simp only
      rw [show (2 * 150 * 2 - t) = 600 - t from rfl] at h
      rw [h]
      push_cast
      ring
    · have h := FiniteRank.isLaurentAnti_swirlLaurent (L := 150) ⟨l, hl⟩ t ht
      have e := resFamExact_coe_three ⟨l, hl⟩
      simp only at e
      change resFamExact 3 l (600 - t) = ((-1 : ℤ) : ℝ) * resFamExact 3 l t
      rw [e]
      rw [show (2 * 150 * 2 - t) = 600 - t from rfl] at h
      rw [h]
      push_cast
      ring
  rw [resFamExact_eq hF hl, resFamExact_eq hF hl, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
    at hex
  have h2 := mul_right_cancel₀ (inv_ne_zero hD.ne') hex
  exact_mod_cast h2

/-- Symmetric rounding preserves the exact reflection sign of each velocity-family numerator, so the
stored angular rows have zero symmetry defect. -/
theorem resRowInt_velFam_reflect (i : Fin 3) {l t : ℕ} (hl : l < 150) (ht : t < 601) :
    resRowInt (velFam i) l (600 - t) = velSign i * resRowInt (velFam i) l t := by
  unfold resRowInt
  rw [resNum_velFam_reflect i hl ht]
  unfold velSign
  split_ifs
  · rw [one_mul, one_mul]
  · rw [show ((2 ^ 52 : ℕ) : ℤ) * (-1 * resNum (velFam i) l t) =
      -(((2 ^ 52 : ℕ) : ℤ) * resNum (velFam i) l t) by ring, symRound_neg _ (resDen_pos _ _)]
    ring

/-- **The series are symmetric or antisymmetric**: the slot of the reflected coefficient. -/
theorem velSeries_reflect (hK : IsVelData K B) {u v a : ℕ} (ha : a < 25) (i : Fin 3) {q : ℕ}
    (hq : q < velLen i) :
    signedSlot 160 ((600 - (2 * q + velPar i)) / 2 + 1) (velSeries K u v a i) =
      velSign i * signedSlot 160 (q + 1) (velSeries K u v a i) := by
  have hpar := velPar_lt i
  have hlen := velLen_par i
  have hq' : (600 - (2 * q + velPar i)) / 2 < velLen i := by
    have := velLen_par_ge i
    omega
  have h2 : 2 * ((600 - (2 * q + velPar i)) / 2) + velPar i = 600 - (2 * q + velPar i) := by
    omega
  unfold velSeries
  rw [signedSlot_fieldSeriesOf_eq (velSeriesSpec hK ha i) (velPass_lt i) (by rwa [fLen_velPass]),
    signedSlot_fieldSeriesOf_eq (velSeriesSpec hK ha i) (velPass_lt i) (by rwa [fLen_velPass]),
    fieldProgram_velPass]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [famIdx_velFam, resPar_velFam, h2, mul_sum]
  refine sum_congr rfl fun l hl ↦ ?_
  rw [resRowInt_velFam_reflect i (mem_range.mp hl) (by omega)]
  ring

/-- **The rows are symmetric or antisymmetric about the slot `300`**: the reflection hypothesis
of the cross kernel with the defect `0`. -/
theorem abs_velBallTc_sub_reflect_le (hK : IsVelData K B) (u v a : ℕ) (i : Fin 3) (τ : Bool)
    {t : ℕ} (ht : t < 601) :
    |(velBallTc K u v a i τ t : ℝ) - (if τ then -(velBallTc K u v a i τ (600 - t) : ℝ)
      else (velBallTc K u v a i τ (600 - t) : ℝ))| ≤ 0 := by
  have hpar := velPar_lt i
  have hge := velLen_par_ge i
  have hle := velLen_par i
  have e : velBallTc K u v a i τ (600 - t) =
      if τ then -velBallTc K u v a i τ t else velBallTc K u v a i τ t := by
    unfold velBallTc
    have hC : (a < 25 ∧ τ = decide (i ≠ 0) ∧ (600 - t) % 2 = velPar i ∧
        (600 - t) / 2 < velLen i) ↔
        (a < 25 ∧ τ = decide (i ≠ 0) ∧ t % 2 = velPar i ∧ t / 2 < velLen i) := by
      constructor
      · rintro ⟨h1, h2, h3, -⟩
        exact ⟨h1, h2, by omega, by omega⟩
      · rintro ⟨h1, h2, h3, -⟩
        exact ⟨h1, h2, by omega, by omega⟩
    simp only [hC]
    by_cases hct : a < 25 ∧ τ = decide (i ≠ 0) ∧ t % 2 = velPar i ∧ t / 2 < velLen i
    · obtain ⟨ha, hτ, ht2, hq⟩ := hct
      simp only [ha, hτ, ht2, hq, and_self, ↓reduceIte]
      have ht' : t = 2 * (t / 2) + velPar i := by omega
      have hr := velSeries_reflect hK (u := u) (v := v) ha i hq
      rw [← ht'] at hr
      rw [hr]
      unfold velSign
      by_cases hi : (i : ℕ) = 0
      · have hi' : i = 0 := Fin.ext hi
        subst hi'
        simp
      · have hi' : i ≠ 0 := fun h ↦ hi (by rw [h]; rfl)
        simp only [hi, ↓reduceIte, ne_eq, hi', not_false_eq_true, decide_true]
        rw [show (-1 : ℤ) * signedSlot 160 (t / 2 + 1) (velSeries K u v a i) =
          -signedSlot 160 (t / 2 + 1) (velSeries K u v a i) by ring, symRound_neg _ (by positivity)]
    · simp only [hct, ↓reduceIte]
      cases τ <;> simp
  rw [e]
  cases τ <;> simp

/-! ### The exact series is the frozen velocity -/

/-- **The exact series is the normalized frame component of the frozen velocity**:
`velBallT B u v a i θ = σ⁻¹ ⟪frame θ 0 i, F_a (point (32 u / v) θ 0)⟫` for the frozen field
`F_a = -σ B a`, `σ = (4π)^(-1/2)`, of a field `B a` of scale `22` (the Cartesian velocity of an
odd field is its frame evaluation at every positive radius, on the axis as well). -/
theorem velBallT_eq_inner {B : ℕ → OddCoefficients 300 150} {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    {a : ℕ} (hscale : (B a).scale = 22) (i : Fin 3) (θ : ℝ) :
    velBallT B u v a i θ = (Ball.eigenvectorNormalization)⁻¹ *
      ⟪frame θ 0 i, ((-Ball.eigenvectorNormalization) • B a).cartesianVelocity
        (point (32 * u / v) θ 0)⟫ := by
  have hσ : Ball.eigenvectorNormalization ≠ 0 := Ball.eigenvectorNormalization_pos.ne'
  have hβ := ballBeta_mem hu hv
  have hr : 0 < (B a).scale * Real.tan (ballBeta u v) := by
    rw [hscale]
    exact mul_pos (by norm_num) (Real.tan_pos_of_pos_of_lt_pi_div_two hβ.1 hβ.2)
  rw [OddCoefficients.cartesianVelocity_smul, Pi.smul_apply, inner_smul_right,
    ← tan_ballBeta (u := u) hv, ← hscale,
    (B a).cartesianVelocity_point_eq_frameVector hr θ 0,
    inner_frame_frameVector, compactifiedProfile_mul_tan _ (by rw [hscale]; norm_num)
      ⟨by linarith [hβ.1, Real.pi_pos], hβ.2⟩]
  unfold velBallT
  simp only [NavierStokes.SpectralProfile.CompactifiedTrig.profile]
  field_simp

end NavierStokes.Nonuniqueness.Determinant
