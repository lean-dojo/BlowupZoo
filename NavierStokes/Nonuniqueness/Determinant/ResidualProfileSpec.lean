/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualKernelSpec
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring.RingNF

/-!
# The profile half of the residual kernel as integer arithmetic

The biased profile mode values `profModeNat` are the signed values `pmode` (the odd sines, and
`2m + 1` times the odd cosines) plus `αA` (`pmode_zero`, `pmode_one`), at most `(2m + 1) 2^63`.
With profile data rows whose slots are bounded row by row by `b m` (`PDataSpec`), the slots of the
profile first-stage vectors are the combinations of the data slots with the mode values
(`pstageVal_profStage1`), at most `∑ (2m + 1) 2^63 b m`. The profile series are single passes:
the scalars are rounded from `2^194` (`slot_profScalars`) and the slots of a series are the
combinations of the rows of its family with them (`signedSlot_profSeriesOf`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics Finset

namespace ResidualKernel

variable (K : ResidualKernel)

/-- The signed profile mode values. -/
def pmode (tr j m : ℕ) : ℤ := (K.profModeNat tr j m : ℤ) - K.αA

/-- With a sufficient profile offset, profile transform 0 decodes to the stored odd-frequency sine
word. -/
theorem pmode_zero (hα : 2 ^ 63 ≤ K.αA) (j m : ℕ) :
    K.pmode 0 j m = K.trigWord 1 (2 * m + 1) j := by
  have h : K.profModeNat 0 j m = K.rawTrig 1 (2 * m + 1) j + (K.αA - 2 ^ 63) := by
    unfold profModeNat
    rw [show Nat.beq 0 0 = true from rfl, Bool.cond_true]
    rfl
  unfold pmode trigWord
  rw [h]
  omega

/-- With the stated frequency-dependent offset bound, profile transform 1 is the odd-frequency
cosine word multiplied by `2*m+1`. -/
theorem pmode_one {m : ℕ} (hα : (2 * m + 1) * 2 ^ 63 ≤ K.αA) (j : ℕ) :
    K.pmode 1 j m = (2 * m + 1) * K.trigWord 0 (2 * m + 1) j := by
  have hle : (2 * m + 1) * 2 ^ 63 ≤ (2 * m + 1) * K.rawTrig 0 (2 * m + 1) j + K.αA := by omega
  have h : K.profModeNat 1 j m =
      (2 * m + 1) * K.rawTrig 0 (2 * m + 1) j + K.αA - (2 * m + 1) * 2 ^ 63 := by
    unfold profModeNat
    rw [show Nat.beq 1 0 = false from rfl, Bool.cond_false]
    rfl
  unfold pmode trigWord
  rw [h, Nat.cast_sub hle]
  push_cast
  ring

/-- With `αA = 2^76`, every profile mode value of index `m ≤ 1200` is at most `(2m+1) 2^63`. -/
theorem natAbs_pmode_le (hα : K.αA = 2 ^ 76) {tr m : ℕ} (htr : tr < 2) (hm : m ≤ 1200)
    (j : ℕ) : (K.pmode tr j m).natAbs ≤ (2 * m + 1) * 2 ^ 63 := by
  have hw : ∀ i f, (K.trigWord i f j).natAbs ≤ 2 ^ 63 := fun i f ↦ K.natAbs_trigWord_le i f j
  interval_cases tr
  · rw [K.pmode_zero (by rw [hα]; norm_num)]
    exact (hw 1 _).trans (by nlinarith)
  · rw [K.pmode_one (by rw [hα]; nlinarith), Int.natAbs_mul]
    have h1 : ((2 * (m : ℤ) + 1)).natAbs = 2 * m + 1 := by omega
    rw [h1]
    exact Nat.mul_le_mul_left _ (hw 0 _)

/-! ### The profile first stage -/

/-- The profile data row `m` of the source `src` (stored from the last). -/
def pdataRow (src m : ℕ) : ℕ := (K.pdata src).getD (K.pnrows src - 1 - m) 0

/-- The bound of the profile first-stage values of a source with row bounds `b`. -/
def pstageBound (n : ℕ) (b : ℕ → ℕ) : ℕ := ∑ m ∈ range n, (2 * m + 1) * 2 ^ 63 * b m

/-- The profile data of a source: the right number of rows, the stored sum, rows of `L` slots of
width `wA` with the slots of row `m` at most `b m`, and the first-stage values within `wA` bits. -/
structure PDataSpec (src : ℕ) (b : ℕ → ℕ) : Prop where
  /-- The stored profile source has exactly `pnrows src` rows, in reverse radial order. -/
  length : (K.pdata src).length = K.pnrows src
  /-- The cached profile-source sum equals the sum of its packed rows. -/
  sum : K.pdataSum src = listRowSum (K.pdata src)
  /-- Each radial profile row fits in `L` slots of width `wA`, with no higher slots. -/
  lt : ∀ m < K.pnrows src, K.pdataRow src m < 2 ^ (K.wA * K.L)
  /-- Every signed coefficient of radial row `m` is bounded by the row allowance `b m`. -/
  bound : ∀ m < K.pnrows src, ∀ k < K.L, (signedSlot K.wA k (K.pdataRow src m)).natAbs ≤ b m
  /-- The sum of the row allowances weighted by `(2*m+1)*2^63` fits strictly inside a signed `wA`
  slot. -/
  fit : 2 * pstageBound (K.pnrows src) b < 2 ^ K.wA

/-- A valid profile source bounds each first-stage coefficient by the sum of its rowwise data bounds
times `(2*m+1)*2^63`, for either profile transform. -/
theorem natAbs_profStageSum_le {src tr j : ℕ} {b : ℕ → ℕ} (hD : K.PDataSpec src b)
    (hα : K.αA = 2 ^ 76) (htr : tr < 2) (hn : K.pnrows src ≤ 1201) {k : ℕ} (hk : k < K.L) :
    |∑ m ∈ range (K.pnrows src), K.pmode tr j m * signedSlot K.wA k (K.pdataRow src m)| ≤
      pstageBound (K.pnrows src) b := by
  unfold pstageBound
  push_cast
  calc |∑ m ∈ range (K.pnrows src), K.pmode tr j m * signedSlot K.wA k (K.pdataRow src m)|
      ≤ ∑ m ∈ range (K.pnrows src), |K.pmode tr j m * signedSlot K.wA k (K.pdataRow src m)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ range (K.pnrows src), ((2 * m + 1) * 2 ^ 63 * b m : ℤ) := by
        refine sum_le_sum fun m hm ↦ ?_
        have hm' := mem_range.mp hm
        rw [abs_mul]
        have h1 : |K.pmode tr j m| ≤ (2 * m + 1) * 2 ^ 63 := by
          rw [Int.abs_eq_natAbs]; exact_mod_cast K.natAbs_pmode_le hα htr (by omega) j
        have h2 : |signedSlot K.wA k (K.pdataRow src m)| ≤ b m := by
          rw [Int.abs_eq_natAbs]; exact_mod_cast hD.bound m hm' k hk
        exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)

/-- The profile data fit condition places every first-stage integer combination inside its signed
data slot, so packed evaluation does not wrap. -/
theorem fitsSlot_profStage {src tr j : ℕ} {b : ℕ → ℕ} (hD : K.PDataSpec src b)
    (hα : K.αA = 2 ^ 76) (htr : tr < 2) (hn : K.pnrows src ≤ 1201) {k : ℕ} (hk : k < K.L) :
    FitsSlot K.wA
      (∑ m ∈ range (K.pnrows src), K.pmode tr j m * signedSlot K.wA k (K.pdataRow src m)) := by
  refine fitsSlot_of_natAbs_le (m := pstageBound (K.pnrows src) b) ?_ hD.fit
  have h := K.natAbs_profStageSum_le (j := j) hD hα htr hn hk
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h

/-- **The profile first-stage combinations.** -/
theorem signedSlot_profComb {src tr j : ℕ} {b : ℕ → ℕ} (hD : K.PDataSpec src b)
    (hα : K.αA = 2 ^ 76) (htr : tr < 2) (hn : K.pnrows src ≤ 1201) {k : ℕ} (hk : k < K.L) :
    signedSlot K.wA k (K.profComb src tr j) =
      ∑ m ∈ range (K.pnrows src), K.pmode tr j m * signedSlot K.wA k (K.pdataRow src m) := by
  unfold profComb
  rw [hD.sum, packedRevComb_eq _ _ _ _ hD.length]
  exact signedSlot_packedRowCombination hD.lt
    (fun k hk ↦ K.fitsSlot_profStage hD hα htr hn hk) hk

/-- A valid profile first-stage combination fits in `L` data slots, using the rowwise coefficient
and mode bounds. -/
theorem profComb_lt {src tr j : ℕ} {b : ℕ → ℕ} (hD : K.PDataSpec src b)
    (hα : K.αA = 2 ^ 76) (htr : tr < 2) (hn : K.pnrows src ≤ 1201) :
    K.profComb src tr j < 2 ^ (K.wA * K.L) := by
  unfold profComb
  rw [hD.sum, packedRevComb_eq _ _ _ _ hD.length]
  exact packedRowCombination_lt hD.lt fun k hk ↦ K.fitsSlot_profStage hD hα htr hn hk

/-- The six profile stage vectors are the two transforms of each of the three sources, selected by
quotient and remainder on division by two. -/
theorem profStage1_eq {v : ℕ} (hv : v < 6) (j : ℕ) :
    K.profStage1 v j = K.profComb (v / 2) (v % 2) j := by
  interval_cases v <;> simp [profStage1]

/-- The signed profile first-stage value of the vector `v` at the column `l`. -/
def pstageVal (pst : ℕ → ℕ) (v l : ℕ) : ℤ := signedSlot K.wA l (pst v)

/-- The widths and offsets of the profile half. -/
structure PParamSpec : Prop where
  /-- Profile data and first-stage values use signed slots of width 232. -/
  wA : K.wA = 232
  /-- Rounded profile scalar rows use slots of width 288. -/
  WsA : K.WsA = 288
  /-- The profile has 150 angular columns. -/
  L : K.L = 150
  /-- Scalar-row spreading has capacity `2^8` slots for the 150 columns. -/
  lg : K.lg = 8
  /-- Rounded profile scalars are stored with offset `2^90`. -/
  β₀A : K.β₀A = 2 ^ 90
  /-- Profile mode values are biased by `2^76` before the first-stage combination. -/
  αA : K.αA = 2 ^ 76
  /-- Profile family and series rows use slots of width 160. -/
  W : K.W = 160

/-- The hypotheses on the profile data: every source within its row bounds `b src`, at most
`1201` rows, first-stage values at most `B`. -/
structure PSpec (b : ℕ → ℕ → ℕ) (B : ℕ) : Prop where
  /-- Each of the three profile sources satisfies its rowwise data specification with allowances
  `b src`. -/
  data : ∀ src < 3, K.PDataSpec src (b src)
  /-- Each of the three profile sources uses at most 1201 radial rows. -/
  rows : ∀ src < 3, K.pnrows src ≤ 1201
  /-- For each profile source, the coefficient-weighted first-stage allowance is at most `B`. -/
  stage : ∀ src < 3, pstageBound (K.pnrows src) (b src) ≤ B

/-- For a valid profile source specification, each signed first-stage slot equals the exact sum of
source slots multiplied by their signed profile mode values. -/
theorem pstageVal_profStage1 (hP : K.PParamSpec) {b : ℕ → ℕ → ℕ} {B : ℕ} (hS : K.PSpec b B)
    {v : ℕ} (hv : v < 6) (j : ℕ) {l : ℕ} (hl : l < K.L) :
    K.pstageVal (fun v ↦ K.profStage1 v j) v l = ∑ m ∈ range (K.pnrows (v / 2)),
      K.pmode (v % 2) j m * signedSlot K.wA l (K.pdataRow (v / 2) m) := by
  unfold pstageVal
  simp only
  rw [K.profStage1_eq hv]
  exact K.signedSlot_profComb (hS.data _ (by omega)) hP.αA (Nat.mod_lt _ (by norm_num))
    (hS.rows _ (by omega)) hl

/-- The common profile stage bound applies to every one of the six computed vectors and every valid
angular column. -/
theorem natAbs_pstageVal_le (hP : K.PParamSpec) {b : ℕ → ℕ → ℕ} {B : ℕ} (hS : K.PSpec b B)
    {v : ℕ} (hv : v < 6) (j : ℕ) {l : ℕ} (hl : l < K.L) :
    |K.pstageVal (fun v ↦ K.profStage1 v j) v l| ≤ B := by
  rw [K.pstageVal_profStage1 hP hS hv j hl]
  refine (K.natAbs_profStageSum_le (hS.data _ (by omega)) hP.αA (Nat.mod_lt _ (by norm_num))
    (hS.rows _ (by omega)) hl).trans ?_
  exact_mod_cast hS.stage _ (by omega)

/-- Each of the six computed profile vectors fits in `L` profile data slots under the profile
parameter and data specifications. -/
theorem profStage1_lt (hP : K.PParamSpec) {b : ℕ → ℕ → ℕ} {B : ℕ} (hS : K.PSpec b B)
    {v : ℕ} (hv : v < 6) (j : ℕ) : K.profStage1 v j < 2 ^ (K.wA * K.L) := by
  rw [K.profStage1_eq hv]
  exact K.profComb_lt (hS.data _ (by omega)) hP.αA (Nat.mod_lt _ (by norm_num))
    (hS.rows _ (by omega))

/-! ### The profile passes -/

/-- Each of the six profile vectors is spread directly from profile data width to profile scalar
width for its subsequent pass. -/
theorem profVecS_eq (pst : ℕ → ℕ) {v : ℕ} (hv : v < 6) :
    K.profVecS pst v = spread K.wA K.WsA K.lg (pst v) := by
  interval_cases v <;> rfl

/-- Spreading a valid profile vector preserves each angular-column slot exactly at the wider scalar
width. -/
theorem slot_profVecS (hP : K.PParamSpec) {pst : ℕ → ℕ} {v : ℕ} (hv : v < 6)
    (hx : pst v < 2 ^ (K.wA * K.L)) {l : ℕ} (hl : l < K.L) :
    slot K.WsA l (K.profVecS pst v) = slot K.wA l (pst v) := by
  rw [K.profVecS_eq pst hv, slot_spread (n := K.L)
    (by rw [hP.wA, hP.WsA]; norm_num) (by rw [hP.L, hP.lg]; norm_num) hx hl]

/-- A valid profile vector remains confined to `L` slots after spreading to the profile scalar
width. -/
theorem profVecS_lt (hP : K.PParamSpec) {pst : ℕ → ℕ} {v : ℕ} (hv : v < 6)
    (hx : pst v < 2 ^ (K.wA * K.L)) : K.profVecS pst v < 2 ^ (K.WsA * K.L) := by
  rw [K.profVecS_eq pst hv]
  exact spread_lt (by rw [hP.wA, hP.WsA]; norm_num)
    (by rw [hP.L, hP.lg]; norm_num) hx

/-- The profile scalars of a group: rounded from `2^194`, offset by `β₀A`. -/
def profScalars (pst : ℕ → ℕ) (cs : List (ℤ × ℕ)) : ℕ :=
  packedRoundComb K.WsA K.wA K.L 194 K.β₀A
    (cs.map fun c ↦ (c.1.toNat, (-c.1).toNat, K.profVecS pst c.2))

/-- The signed profile scalar of a group at the column `l`. -/
def pscal (pst : ℕ → ℕ) (cs : List (ℤ × ℕ)) (l : ℕ) : ℤ :=
  ((cs.map fun c ↦ c.1 * K.pstageVal pst c.2 l).sum + 2 ^ 193) / 2 ^ 194

set_option exponentiation.threshold 300 in
/-- **The scalars of a profile pass.** -/
theorem slot_profScalars (hP : K.PParamSpec) {pst : ℕ → ℕ} (hx : ∀ v < 6, pst v < 2 ^ (K.wA * K.L))
    {cs : List (ℤ × ℕ)} (hcs : ∀ c ∈ cs, c.2 < 6) (hc : coefAbsSum cs ≤ 2 ^ 52) {l : ℕ}
    (hl : l < K.L) :
    (slot K.WsA l (K.profScalars pst cs) : ℤ) = K.pscal pst cs l + K.β₀A := by
  have hsum := coefSum_toNat cs (fun c ↦ K.profVecS pst c.2)
  have hβ : (coefPosSum (cs.map fun c ↦ (c.1.toNat, (-c.1).toNat, K.profVecS pst c.2)) +
      coefNegSum (cs.map fun c ↦ (c.1.toNat, (-c.1).toNat, K.profVecS pst c.2))) *
      2 ^ (K.wA - 1) ≤ K.β₀A * 2 ^ 194 := by
    rw [hsum, hP.wA, hP.β₀A]
    calc coefAbsSum cs * 2 ^ (232 - 1) ≤ 2 ^ 52 * 2 ^ 231 := by gcongr
      _ ≤ 2 ^ 90 * 2 ^ 194 := by norm_num
  have hfit : 2 ^ (194 - 1) + K.β₀A * 2 ^ 194 +
      (coefPosSum (cs.map fun c ↦ (c.1.toNat, (-c.1).toNat, K.profVecS pst c.2)) +
        coefNegSum (cs.map fun c ↦ (c.1.toNat, (-c.1).toNat, K.profVecS pst c.2))) *
      2 ^ K.wA < 2 ^ K.WsA := by
    rw [hsum, hP.wA, hP.β₀A, hP.WsA]
    calc 2 ^ (194 - 1) + 2 ^ 90 * 2 ^ 194 + coefAbsSum cs * 2 ^ 232
        ≤ 2 ^ 193 + 2 ^ 90 * 2 ^ 194 + 2 ^ 52 * 2 ^ 232 := by gcongr
      _ < 2 ^ 288 := by norm_num
  unfold profScalars
  rw [slot_packedRoundComb (by rw [hP.wA]; norm_num) (by norm_num) (by rw [hP.WsA]; norm_num)
    (fun c hmem ↦ by
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hmem
      exact K.profVecS_lt hP (hcs c' hc') (hx _ (hcs c' hc')))
    (fun c hmem l hl ↦ by
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hmem
      rw [K.slot_profVecS hP (hcs c' hc') (hx _ (hcs c' hc')) hl]; exact slot_lt _ _ _) hβ hfit hl]
  have hcv : combValueN K.wA ((cs.map fun c ↦ (c.1.toNat, (-c.1).toNat, K.profVecS pst c.2)).map
      fun c ↦ (c.1, c.2.1, slot K.WsA l c.2.2)) =
      (cs.map fun c ↦ c.1 * K.pstageVal pst c.2 l).sum := by
    unfold combValueN
    simp only [List.map_map]
    refine congrArg (List.sum (α := ℤ)) (List.map_congr_left fun c hc' ↦ ?_)
    simp only [Function.comp_apply]
    rw [K.slot_profVecS hP (hcs c hc') (hx _ (hcs c hc')) hl, pstageVal, signedSlot, hP.wA,
      slotBias_eq]
    have : ((c.1.toNat : ℤ) - ((-c.1).toNat : ℤ)) = c.1 := by omega
    rw [this]
    norm_num
  rw [hcv, pscal]
  push_cast
  rfl

/-- A profile scalar rounded by `2^194` has magnitude at most the absolute coefficient sum times the
stage bound divided by `2^194`, plus one unit, including empty coefficient lists. -/
theorem natAbs_pscal_le {pst : ℕ → ℕ} {cs : List (ℤ × ℕ)} {l : ℕ} {B : ℤ}
    (hH : ∀ c ∈ cs, |K.pstageVal pst c.2 l| ≤ B) :
    |K.pscal pst cs l| ≤ (coefAbsSum cs : ℤ) * B / 2 ^ 194 + 1 := by
  have h1 := abs_sum_coef_mul_le cs (fun v ↦ K.pstageVal pst v l) hH
  have h2 : (cs.map fun c ↦ (c.1.natAbs : ℤ)).sum = (coefAbsSum cs : ℤ) := by
    rw [coefAbsSum_eq, Nat.cast_list_sum, List.map_map]; rfl
  rw [h2] at h1
  have hB : 0 ≤ (coefAbsSum cs : ℤ) * B := (abs_nonneg _).trans h1
  unfold pscal
  rw [abs_le] at h1 ⊢
  have hq := Int.ediv_mul_le ((coefAbsSum cs : ℤ) * B) (by norm_num : (2 : ℤ) ^ 194 ≠ 0)
  have hq' := Int.lt_ediv_add_one_mul_self ((coefAbsSum cs : ℤ) * B)
    (by norm_num : (0 : ℤ) < 2 ^ 194)
  constructor
  · rw [Int.le_ediv_iff_mul_le (by norm_num)]; nlinarith [h1.1]
  · exact (Int.ediv_le_iff_le_mul (by norm_num)).mpr (by nlinarith [h1.2])

/-- The rows of a profile family: one per column, of `pfamLen f + 1` slots of width `W`, entries
at most `2^70`, with their stored sum. -/
structure PFamSpec (f : ℕ) : Prop where
  /-- The profile family has one packed row for each angular column. -/
  length : (K.pfam f).length = K.L
  /-- The cached profile-family sum equals the sum of its packed rows. -/
  sum : K.pfamSum f = listRowSum (K.pfam f)
  /-- Each family row has at most `pfamLen f + 1` slots, including its low slot, of width `W`. -/
  lt : ∀ l < K.L, (K.pfam f).getD l 0 < 2 ^ (K.W * (K.pfamLen f + 1))
  /-- Every signed profile-family coefficient, including the low slot, is bounded by `2^70`. -/
  bound : ∀ l < K.L, ∀ t < K.pfamLen f + 1,
    (signedSlot K.W t ((K.pfam f).getD l 0)).natAbs ≤ 2 ^ 70

/-- The hypotheses on a profile pass: vectors among the six, coefficients summing to at most
`2^52`, first-stage vectors of `L` slots of width `wA` with values at most `B` on the columns,
and `B` small enough for the pass to fit `160` bits. -/
structure PPassSpec (pst : ℕ → ℕ) (g : PassGroup) (B : ℕ) : Prop where
  /-- Every pass term selects one of the six profile first-stage vectors. -/
  vec : ∀ c ∈ g.1, c.2 < 6
  /-- The sum of the absolute values of the pass coefficients is at most `2^52`. -/
  coef : coefAbsSum g.1 ≤ 2 ^ 52
  /-- Each of the six first-stage vectors fits in `L` slots of width `wA`, with no higher slots. -/
  lt : ∀ v < 6, pst v < 2 ^ (K.wA * K.L)
  /-- Every selected signed first-stage value is bounded by `B` on all angular columns. -/
  stage : ∀ l < K.L, ∀ c ∈ g.1, |K.pstageVal pst c.2 l| ≤ B
  /-- The pass bound from 150 columns, rounded scalar allowance `(2^52*B)/2^194+1`, and family
  bound `2^70` fits strictly inside a signed 160-bit slot. -/
  fit : 2 * (150 * ((2 ^ 52 * B) / 2 ^ 194 + 1) * 2 ^ 70) < 2 ^ 160

private theorem natAbs_pscal_le' {pst : ℕ → ℕ} {g : PassGroup} {B : ℕ} (hG : K.PPassSpec pst g B)
    {l : ℕ} (hl : l < K.L) :
    |K.pscal pst g.1 l| ≤ ((2 ^ 52 * B) / 2 ^ 194 + 1 : ℕ) := by
  refine (K.natAbs_pscal_le (B := B) (hG.stage l hl)).trans ?_
  have hc : (coefAbsSum g.1 : ℤ) * B ≤ 2 ^ 52 * B := by
    have : (coefAbsSum g.1 : ℤ) ≤ 2 ^ 52 := by exact_mod_cast hG.coef
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have := Int.ediv_le_ediv (by norm_num : (0 : ℤ) < 2 ^ 194) hc
  rw [Nat.cast_add, Int.natCast_div]
  push_cast at this ⊢
  linarith

set_option exponentiation.threshold 300 in
private theorem profPass_eq (hP : K.PParamSpec) {pst : ℕ → ℕ} {g : PassGroup} {B : ℕ}
    (hF : K.PFamSpec g.2) (hG : K.PPassSpec pst g B) :
    K.profPass pst g = packedRowCombination K.W (K.pfamLen g.2 + 1) K.L K.β₀A
      (fun l ↦ slot K.WsA l (K.profScalars pst g.1)) (fun l ↦ (K.pfam g.2).getD l 0) := by
  have hS : K.profScalars pst g.1 < 2 ^ (K.WsA * K.L) :=
    packedRoundComb_lt _ _ _ _ _ _ (by rw [hP.WsA]; norm_num)
  have hB : ((2 ^ 52 * B) / 2 ^ 194 + 1 : ℕ) ≤ 2 ^ 90 := by
    have := hG.fit
    omega
  have hslot : ∀ l < K.L, slot K.WsA l (K.profScalars pst g.1) ≤ 2 ^ 91 := by
    intro l hl
    have h1 := K.slot_profScalars hP hG.lt hG.vec hG.coef hl
    have h2 := K.natAbs_pscal_le' hG hl
    rw [hP.β₀A] at h1
    have h2' : |K.pscal pst g.1 l| ≤ 2 ^ 90 := h2.trans (by exact_mod_cast hB)
    have : (slot K.WsA l (K.profScalars pst g.1) : ℤ) ≤ 2 ^ 91 := by
      rw [abs_le] at h2'; push_cast at h1; linarith [h2'.2]
    exact_mod_cast this
  have hsum : ∑ l ∈ range K.L, slot K.WsA l (K.profScalars pst g.1) < 2 ^ K.WsA - 1 := by
    calc ∑ l ∈ range K.L, slot K.WsA l (K.profScalars pst g.1)
        ≤ ∑ _l ∈ range K.L, 2 ^ 91 := sum_le_sum fun l hl ↦ hslot l (mem_range.mp hl)
      _ < 2 ^ K.WsA - 1 := by rw [sum_const, card_range, smul_eq_mul, hP.L, hP.WsA]; norm_num
  unfold profPass
  rw [hF.sum]
  exact packedSlotComb_eq _ _ _ _ hF.length hS hsum

private theorem profPass_fit (hP : K.PParamSpec) {pst : ℕ → ℕ} {g : PassGroup} {B : ℕ}
    (hF : K.PFamSpec g.2) (hG : K.PPassSpec pst g B) {t : ℕ} (ht : t < K.pfamLen g.2 + 1) :
    |∑ l ∈ range K.L, K.pscal pst g.1 l * signedSlot K.W t ((K.pfam g.2).getD l 0)| ≤
      150 * ((2 ^ 52 * B) / 2 ^ 194 + 1 : ℕ) * 2 ^ 70 := by
  calc |∑ l ∈ range K.L, K.pscal pst g.1 l * signedSlot K.W t ((K.pfam g.2).getD l 0)|
      ≤ ∑ l ∈ range K.L, |K.pscal pst g.1 l * signedSlot K.W t ((K.pfam g.2).getD l 0)| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l ∈ range K.L, (((2 ^ 52 * B) / 2 ^ 194 + 1 : ℕ) * 2 ^ 70 : ℤ) := by
        refine sum_le_sum fun l hl ↦ ?_
        have hl' := mem_range.mp hl
        rw [abs_mul]
        have h2 : |signedSlot K.W t ((K.pfam g.2).getD l 0)| ≤ 2 ^ 70 := by
          rw [Int.abs_eq_natAbs]; exact_mod_cast hF.bound l hl' t ht
        exact mul_le_mul (K.natAbs_pscal_le' hG hl') h2 (abs_nonneg _) (by positivity)
    _ = 150 * ((2 ^ 52 * B) / 2 ^ 194 + 1 : ℕ) * 2 ^ 70 := by
        rw [sum_const, card_range, nsmul_eq_mul, hP.L]; push_cast; ring

private theorem profPass_fits (hP : K.PParamSpec) {pst : ℕ → ℕ} {g : PassGroup} {B : ℕ}
    (hF : K.PFamSpec g.2) (hG : K.PPassSpec pst g B) :
    ∀ t < K.pfamLen g.2 + 1, FitsSlot K.W (∑ l ∈ range K.L,
      ((slot K.WsA l (K.profScalars pst g.1) : ℕ) - (K.β₀A : ℤ)) *
        signedSlot K.W t ((K.pfam g.2).getD l 0)) := by
  intro t ht
  have heq : ∑ l ∈ range K.L, ((slot K.WsA l (K.profScalars pst g.1) : ℕ) - (K.β₀A : ℤ)) *
      signedSlot K.W t ((K.pfam g.2).getD l 0) =
      ∑ l ∈ range K.L, K.pscal pst g.1 l * signedSlot K.W t ((K.pfam g.2).getD l 0) :=
    sum_congr rfl fun l hl ↦ by
      rw [K.slot_profScalars hP hG.lt hG.vec hG.coef (mem_range.mp hl)]; ring
  have h := K.profPass_fit hP hF hG ht
  rw [heq]
  refine fitsSlot_of_natAbs_le (m := 150 * ((2 ^ 52 * B) / 2 ^ 194 + 1) * 2 ^ 70) ?_
    (by rw [hP.W]; exact hG.fit)
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h

/-- **The profile passes.** Slot `t` of a profile pass row is the combination of slot `t` of the
rows of its family with the profile scalars of the group. -/
theorem signedSlot_profPass (hP : K.PParamSpec) {pst : ℕ → ℕ} {g : PassGroup} {B : ℕ}
    (hF : K.PFamSpec g.2) (hG : K.PPassSpec pst g B) {t : ℕ} (ht : t < K.pfamLen g.2 + 1) :
    signedSlot K.W t (K.profPass pst g) =
      ∑ l ∈ range K.L, K.pscal pst g.1 l * signedSlot K.W t ((K.pfam g.2).getD l 0) := by
  rw [K.profPass_eq hP hF hG, signedSlot_packedRowCombination (fun l hl ↦ hF.lt l hl)
    (K.profPass_fits hP hF hG) ht]
  exact sum_congr rfl fun l hl ↦ by
    rw [K.slot_profScalars hP hG.lt hG.vec hG.coef (mem_range.mp hl)]; ring

/-- A valid profile pass fits in its family length plus one kernel slots, using its explicit
scalar/family product fit condition. -/
theorem profPass_lt (hP : K.PParamSpec) {pst : ℕ → ℕ} {g : PassGroup} {B : ℕ}
    (hF : K.PFamSpec g.2) (hG : K.PPassSpec pst g B) :
    K.profPass pst g < 2 ^ (K.W * (K.pfamLen g.2 + 1)) := by
  rw [K.profPass_eq hP hF hG]
  exact packedRowCombination_lt (fun l hl ↦ hF.lt l hl) (K.profPass_fits hP hF hG)

/-- **The profile series.** -/
theorem signedSlot_profSeriesOf (hP : K.PParamSpec) {pst : ℕ → ℕ} {j p B : ℕ}
    (hF : K.PFamSpec (K.profProgram j p).2) (hG : K.PPassSpec pst (K.profProgram j p) B) {t : ℕ}
    (ht : t < K.pfamLen (K.profProgram j p).2 + 1) :
    signedSlot K.W t (K.profSeriesOf pst j p) = ∑ l ∈ range K.L,
      K.pscal pst (K.profProgram j p).1 l *
        signedSlot K.W t ((K.pfam (K.profProgram j p).2).getD l 0) :=
  K.signedSlot_profPass hP hF hG ht

/-- A profile series is a single valid pass and therefore fits in the selected profile-family length
plus one kernel slots. -/
theorem profSeriesOf_lt (hP : K.PParamSpec) {pst : ℕ → ℕ} {j p B : ℕ}
    (hF : K.PFamSpec (K.profProgram j p).2) (hG : K.PPassSpec pst (K.profProgram j p) B) :
    K.profSeriesOf pst j p < 2 ^ (K.W * (K.pfamLen (K.profProgram j p).2 + 1)) :=
  K.profPass_lt hP hF hG

/-- `∑_{m < n} (2m + 1) = n²`. -/
theorem sum_range_two_mul_add_one (n : ℕ) : ∑ m ∈ range n, (2 * m + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

/-- The stage bound of rows bounded by a constant. -/
theorem pstageBound_const (n c : ℕ) : pstageBound n (fun _ ↦ c) = n ^ 2 * 2 ^ 63 * c := by
  unfold pstageBound
  rw [← sum_mul, ← sum_mul, sum_range_two_mul_add_one]

end ResidualKernel

end NavierStokes.Nonuniqueness.Determinant
