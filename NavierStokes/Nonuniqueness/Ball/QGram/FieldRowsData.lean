/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.KernelSound
public import NavierStokes.Nonuniqueness.Ball.QGram.SectorData
public import NavierStokes.Nonuniqueness.Ball.QMatrix.OddModeBounds
public import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenModeBounds
public import NavierStokes.Nonuniqueness.Ball.RadialModeChecks
public import CAS.Numerics.ComputedLiteral
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Ball.QGram.SectorData
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.OddModeBounds
public meta import NavierStokes.Nonuniqueness.Ball.QMatrix.EvenModeBounds

/-!
# The group data of the frame components of the fields

`oddGramGroupData` lists the `95` mode groups of the odd sector with their rows: the group row
of the coefficients `C_{k a} w_k` (`groupCwRow oddCw 25 25`) and the angular rows of `S_l` and
`S_l'` of the degree of the group (`angRowZ`). `oddGramGroupData_ok` checks every entry against
`GroupRowsOk`: the coefficients are at most `2 ^ 163` (numerators at most `2 ^ 95`, weights
`wfixOf` at most `10 · 2 ^ 64` since every stored root is at most `100`), and the rounded
angular coefficients at most `2 ^ 59`, from `n C(2n, n) ≤ 8 · 4 ^ n` for `n < 100`. The even
sector has `evenGramGroupData` with `19` fields at the stride `20`; its numerators reach
`2 ^ 99`, and the kernel checks that its azimuthal ones stay below `2 ^ 95`.

The module also holds the kernel checks of the error bound of the frame components: the groups
follow the blocks of the modes in order (`oddGroupList_ok`), so that mode `start + j` of a group
has its kind and degree (`blockPosition_of_groups`); every weight is at most the stored weight
`oddWU`; and for every field the sums `∑ₖ |C_{k a}| w_k l_k` and `∑ₖ |C_{k a}| w_k a_k (l_k + 1)`,
`a_k` the amplitude bound `oddAmp`, are below `10.07 · 2 ^ 160` and `4566 · 2 ^ 180`
(`oddFieldSums_le`; the even sector `55.14 · 2 ^ 160` and `19740 · 2 ^ 180`).
Both sums of a field are computed as one sum with the weights `w_k l_k + 2 ^ 192 w_k a_k (l_k + 1)`
of a stored table.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics PDE.Analysis PDE.Fluid.Stokes.Ball Finset

/-! ### The group lists -/

/-- The coefficient rows of a group of the odd sector. -/
def oddCwOf (g : ModeGroup) : ℕ → ℤ := groupCwCoeff oddCw 25 25 g.start g.size

/-- The coefficient rows of a group of the even sector. -/
def evenCwOf (g : ModeGroup) : ℕ → ℤ := groupCwCoeff evenCw 20 19 g.start g.size

/-- The rounded coefficients of `S_l` of the degree of a group. -/
def angA0Of (g : ModeGroup) : ℕ → ℤ := angCoeff56 false g.degree

/-- The rounded coefficients of `S_l'` of the degree of a group. -/
def angA1Of (g : ModeGroup) : ℕ → ℤ := angCoeff56 true g.degree

/-- The groups of the odd sector with their coefficient and angular rows. -/
def oddGramGroupData : List (ModeGroup × ℤ × ℤ × ℤ) :=
  oddGroupList.map fun g ↦
    (g, groupCwRow oddCw 25 25 g.start g.size, angRowZ false g.degree, angRowZ true g.degree)

/-- The groups of the even sector with their coefficient and angular rows. -/
def evenGramGroupData : List (ModeGroup × ℤ × ℤ × ℤ) :=
  evenGroupList.map fun g ↦
    (g, groupCwRow evenCw 20 19 g.start g.size, angRowZ false g.degree, angRowZ true g.degree)

/-- The groups start at `n`, follow each other and end at `N`. -/
def groupsTile : List ModeGroup → ℕ → ℕ → Bool
  | [], n, N => Nat.beq n N
  | g :: L, n, N => Nat.beq g.start n && groupsTile L (n + g.size) N

/-- The groups have the kinds, degrees and root counts of the blocks, in order. -/
def groupsMatchBlocks : List ModeGroup → List (ModeKind × ℕ) → Bool
  | [], [] => true
  | g :: L, b :: B => decide (g.kind = b.1) && Nat.beq g.degree b.2 &&
      Nat.beq g.size (rootCount b.1 b.2) && groupsMatchBlocks L B
  | _, _ => false

/-- The size and degree conditions of the groups for `N` modes, spread stride `S` and field
stride `F`. -/
def groupFactsOk (S N F : ℕ) (L : List ModeGroup) : Bool :=
  L.all fun g ↦ Nat.ble 1 g.size && Nat.ble g.size 32 && Nat.ble (F * g.size) 1024 &&
    Nat.ble (g.start + g.size) N && Nat.blt g.size S && Nat.ble 1 g.degree && Nat.ble g.degree 99

/-- The odd groups partition all 1,260 modes in block order, with the correct kinds, degrees and
root counts. Each group has 1 to 32 roots, degree 1 to 99, and fits the 80-slot spread and
25-field packing. -/
theorem oddGroupList_ok : (groupsTile oddGroupList 0 1260 &&
    groupsMatchBlocks oddGroupList oddBlocks && groupFactsOk 80 1260 25 oddGroupList) = true := by
  decide +kernel

/-- The even groups partition all 1,257 modes in block order, with the correct kinds, degrees and
root counts. Each group has 1 to 32 roots, degree 1 to 99, and fits the 64-slot spread and
20-slot field stride. -/
theorem evenGroupList_ok : (groupsTile evenGroupList 0 1257 &&
    groupsMatchBlocks evenGroupList evenBlocks && groupFactsOk 64 1257 20 evenGroupList) =
      true := by
  decide +kernel

/-- The facts of a group of a list that passes `groupFactsOk`. -/
theorem groupFactsOk_mem {S N F : ℕ} {L : List ModeGroup} (h : groupFactsOk S N F L = true)
    {g : ModeGroup} (hg : g ∈ L) :
    1 ≤ g.size ∧ g.size ≤ 32 ∧ F * g.size ≤ 1024 ∧ g.start + g.size ≤ N ∧ g.size < S ∧
      1 ≤ g.degree ∧ g.degree ≤ 99 := by
  have h' := List.all_eq_true.mp h g hg
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h'
  omega

/-- A consecutive tiling cannot end before its starting index. Zero-size groups are allowed, and the
empty tiling forces equality of the endpoints. -/
theorem le_of_groupsTile {L : List ModeGroup} {n N : ℕ} (h : groupsTile L n N = true) : n ≤ N := by
  induction L generalizing n with
  | nil => exact le_of_eq (Nat.beq_eq.mp h)
  | cons g L ih =>
    simp only [groupsTile, Bool.and_eq_true] at h
    exact le_trans (Nat.le_add_right _ _) (ih h.2)

/-- Every group in a successful consecutive tiling lies wholly between its endpoints, including
groups of size zero. -/
theorem groupsTile_mem {L : List ModeGroup} {n N : ℕ} (h : groupsTile L n N = true)
    {g : ModeGroup} (hg : g ∈ L) : n ≤ g.start ∧ g.start + g.size ≤ N := by
  induction L generalizing n with
  | nil => simp at hg
  | cons g' L ih =>
    simp only [groupsTile, Bool.and_eq_true, Nat.beq_eq] at h
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨h.1.ge, h.1 ▸ le_of_groupsTile h.2⟩
    · have := ih h.2 hg
      omega

/-- Mode `start + j` of a group of a list that follows the blocks is the position `j` of the
block of the group. -/
theorem blockPosition_of_groups {L : List ModeGroup} {B : List (ModeKind × ℕ)} {n N : ℕ}
    (hB : groupsMatchBlocks L B = true) (hT : groupsTile L n N = true) {g : ModeGroup}
    (hg : g ∈ L) {j : ℕ} (hj : j < g.size) :
    blockPosition B (g.start - n + j) = ⟨g.kind, g.degree, j⟩ := by
  induction L generalizing B n with
  | nil => simp at hg
  | cons g' L ih =>
    cases B with
    | nil => simp [groupsMatchBlocks] at hB
    | cons b B =>
      obtain ⟨k, l⟩ := b
      simp only [groupsMatchBlocks, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at hB
      simp only [groupsTile, Bool.and_eq_true, Nat.beq_eq] at hT
      obtain ⟨⟨⟨hk, hl⟩, hs⟩, hB⟩ := hB
      rcases List.mem_cons.mp hg with rfl | hg
      · rw [hT.1, Nat.sub_self, Nat.zero_add, blockPosition, ite_eq_left (hs ▸ hj), hk, hl]
      · have hm := groupsTile_mem hT.2 hg
        rw [blockPosition, ite_eq_right (by omega), ← hs,
          show g.start - n + j - g'.size = g.start - (n + g'.size) + j by omega]
        exact ih hB hT.2 hg

/-- Splitting a sum over the modes `n, …, N - 1` along groups that tile them. -/
theorem sum_groups_eq {M : Type*} [AddCommMonoid M] {L : List ModeGroup} {n N : ℕ}
    (hT : groupsTile L n N = true) (f : ℕ → M) :
    (L.map fun g ↦ ∑ j ∈ range g.size, f (g.start + j)).sum = ∑ k ∈ Ico n N, f k := by
  induction L generalizing n with
  | nil =>
    simp only [groupsTile, Nat.beq_eq] at hT
    simp [hT]
  | cons g L ih =>
    simp only [groupsTile, Bool.and_eq_true, Nat.beq_eq] at hT
    have hI := Finset.sum_Ico_eq_sum_range f n (n + g.size)
    rw [Nat.add_sub_cancel_left] at hI
    rw [List.map_cons, List.sum_cons, ih hT.2, hT.1, ← hI,
      Finset.sum_Ico_consecutive _ (Nat.le_add_right _ _) (le_of_groupsTile hT.2)]

/-! ### The weights -/

/-- `wfixOf md ≤ 10 · 2 ^ 64` for a mode with a stored root at most `100`. -/
theorem wfixOf_le_of_check {md : RadialMode}
    (h : radialModeCheck radialRootExponent radialTailBits radialTermsMax radialPowerCount md =
      true) : wfixOf md ≤ 10 * 2 ^ 64 := by
  unfold wfixOf
  split_ifs with hk ha
  · norm_num
  · norm_num
  · have hle : md.numerator ≤ 100 * 2 ^ 64 := by
      unfold radialModeCheck at h
      simp only [Bool.and_eq_true, Nat.ble_eq] at h
      have h2 := h.2
      by_cases h0 : md.numerator = 0
      · rw [ite_eq_left h0] at h2
        cases hm : md.kind with
        | meridional => exact absurd hm hk
        | azimuthal => rw [hm] at h2; exact absurd h2 (by decide)
      · rw [ite_eq_right h0] at h2
        simp only [Bool.and_eq_true, Nat.ble_eq] at h2
        exact h2.1.1.1.1.1.1.2
    calc Nat.sqrt (md.numerator * 2 ^ 64) ≤ Nat.sqrt ((10 * 2 ^ 64) ^ 2) :=
          Nat.sqrt_le_sqrt (by nlinarith)
      _ = 10 * 2 ^ 64 := Nat.sqrt_eq' _

/-- `2 ^ 64 ≤ wfixOf md` for a mode with a stored root at least `1` or the zero mode. -/
theorem le_wfixOf_of_check {md : RadialMode}
    (h : radialModeCheck radialRootExponent radialTailBits radialTermsMax radialPowerCount md =
      true) : 2 ^ 64 ≤ wfixOf md := by
  unfold wfixOf
  split_ifs with hk ha
  · norm_num
  · norm_num
  · have hle : 2 ^ 64 ≤ md.numerator := by
      unfold radialModeCheck at h
      simp only [Bool.and_eq_true, Nat.ble_eq] at h
      have h2 := h.2
      by_cases h0 : md.numerator = 0
      · rw [ite_eq_left h0] at h2
        cases hm : md.kind with
        | meridional => exact absurd hm hk
        | azimuthal => rw [hm] at h2; exact absurd h2 (by decide)
      · rw [ite_eq_right h0] at h2
        simp only [Bool.and_eq_true, Nat.ble_eq] at h2
        exact h2.1.1.1.1.1.1.1
    rw [Nat.le_sqrt]
    exact Nat.mul_le_mul_right _ hle

/-- The stored weights of the odd modes, computed during elaboration. -/
def oddWTable : ℕ := computed_nat% (packSlots 72 1260 fun k ↦ wfixOf (oddRadialMode k))

/-- The stored weights of the even modes, computed during elaboration. -/
def evenWTable : ℕ := computed_nat% (packSlots 72 1257 fun k ↦ wfixOf (evenRadialMode k))

/-- The stored weight of the odd mode `k`. -/
def oddWU (k : ℕ) : ℕ := slot 72 k oddWTable

/-- The stored weight of the even mode `k`. -/
def evenWU (k : ℕ) : ℕ := slot 72 k evenWTable

/-- The stored mode weights `w_k l_k + 2 ^ 192 w_k a_k (l_k + 1)` of the odd modes. -/
def oddWeightTable : ℕ := computed_nat% (packSlots 320 1260 fun k ↦
  wfixOf (oddRadialMode k) * (oddRadialMode k).degree +
    2 ^ 192 * (wfixOf (oddRadialMode k) * oddAmp k * ((oddRadialMode k).degree + 1)))

/-- The stored mode weights of the even modes. -/
def evenWeightTable : ℕ := computed_nat% (packSlots 320 1257 fun k ↦
  wfixOf (evenRadialMode k) * (evenRadialMode k).degree +
    2 ^ 192 * (wfixOf (evenRadialMode k) * evenAmp k * ((evenRadialMode k).degree + 1)))

/-- The stored weight `w` is the weight of a meridional mode and bounds the square root of an
azimuthal one, `w ≤ 2 ^ 68`, the degree is at most `96`, and `t` is the mode weight. -/
def weightOk (md : RadialMode) (w amp t : ℕ) : Bool :=
  (if md.kind = .meridional then Nat.beq w (wfixOf md)
    else Nat.blt (md.numerator * 2 ^ 64) ((w + 1) ^ 2)) && Nat.ble w (2 ^ 68) &&
    Nat.ble md.degree 96 && Nat.beq t (w * md.degree + 2 ^ 192 * (w * amp * (md.degree + 1)))

/-- All 1,260 stored odd weights dominate the mode weights, stay below `2^68`, and encode the degree
and amplitude-weighted degree in the low and high parts of their 320-bit table entries. -/
theorem oddWeight_check : ∀ k : Fin 1260,
    weightOk (oddRadialMode k) (oddWU k) (oddAmp k) (slot 320 k oddWeightTable) = true := by
  cega [batch := 1260]

/-- The weight check of the even modes, with `w ≤ 2 ^ 64` for the meridional modes and numerators
below `2 ^ 95` for the azimuthal ones. -/
theorem evenWeight_check : ∀ k : Fin 1257,
    (weightOk (evenRadialMode k) (evenWU k) (evenAmp k) (slot 320 k evenWeightTable) &&
      (if (evenRadialMode k).kind = .meridional then Nat.ble (evenWU k) (2 ^ 64)
        else signedGuardCheck 104 96 19 (evenEigenvectorGrid.getNat k))) = true := by
  cega [batch := 1257]

/-- A successful weight check gives an upper bound for the integer square-root mode weight and
recovers the two quantities combined with a `2^192` separator. The azimuthal branch certifies an
upper bound without requiring equality to the square root. -/
theorem weightOk_spec {md : RadialMode} {w amp t : ℕ} (h : weightOk md w amp t = true) :
    wfixOf md ≤ w ∧ w ≤ 2 ^ 68 ∧ md.degree ≤ 96 ∧
      t = w * md.degree + 2 ^ 192 * (w * amp * (md.degree + 1)) := by
  unfold weightOk at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  refine ⟨?_, h.1.1.2, h.1.2, h.2⟩
  have h1 := h.1.1.1
  by_cases hk : md.kind = .meridional
  · rw [ite_eq_left hk, Nat.beq_eq] at h1
    exact h1 ▸ le_rfl
  · rw [ite_eq_right hk] at h1
    unfold wfixOf
    rw [ite_eq_right hk]
    exact Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr (Nat.blt_eq.mp h1))

/-- For each valid odd mode, the stored weight bounds its mode weight and the degree is at most 96.
The weight-table entry combines the degree weight and amplitude-weighted successor degree with a
`2^192` separator. -/
theorem oddWeight_spec {k : ℕ} (hk : k < 1260) :
    wfixOf (oddRadialMode k) ≤ oddWU k ∧ oddWU k ≤ 2 ^ 68 ∧ (oddRadialMode k).degree ≤ 96 ∧
      slot 320 k oddWeightTable = oddWU k * (oddRadialMode k).degree +
        2 ^ 192 * (oddWU k * oddAmp k * ((oddRadialMode k).degree + 1)) :=
  weightOk_spec (oddWeight_check ⟨k, hk⟩)

/-- For each valid even mode, the stored weight bounds its mode weight and the degree is at most 96.
The weight-table entry combines the degree weight and amplitude-weighted successor degree with a
`2^192` separator. -/
theorem evenWeight_spec {k : ℕ} (hk : k < 1257) :
    wfixOf (evenRadialMode k) ≤ evenWU k ∧ evenWU k ≤ 2 ^ 68 ∧ (evenRadialMode k).degree ≤ 96 ∧
      slot 320 k evenWeightTable = evenWU k * (evenRadialMode k).degree +
        2 ^ 192 * (evenWU k * evenAmp k * ((evenRadialMode k).degree + 1)) := by
  have h := evenWeight_check ⟨k, hk⟩
  rw [Bool.and_eq_true] at h
  exact weightOk_spec h.1

/-! ### The coefficient bounds -/

/-- Within the 1,260 by 25 odd coefficient array, natural tree lookup and signed 104-bit extraction
recover the finite-index eigenvector numerator. -/
theorem oddVNum_eq {k a : ℕ} (hk : k < 1260) (ha : a < 25) :
    signedSlot 104 a (oddEigenvectorGrid.getNat k) =
      oddEigenvectorNumerator ⟨k, hk⟩ ⟨a, ha⟩ := by
  have hget : oddEigenvectorGrid.getNat k = oddEigenvectorGrid.get ⟨k, hk⟩ :=
    Binary64WordTree.getNat_eq_get _ ⟨k, hk⟩
  rw [hget]
  rfl

/-- Within the 1,257 by 19 even coefficient array, natural tree lookup and signed 104-bit extraction
recover the finite-index eigenvector numerator. -/
theorem evenVNum_eq {k a : ℕ} (hk : k < 1257) (ha : a < 19) :
    signedSlot 104 a (evenEigenvectorGrid.getNat k) =
      evenEigenvectorNumerator ⟨k, hk⟩ ⟨a, ha⟩ := by
  have hget : evenEigenvectorGrid.getNat k = evenEigenvectorGrid.get ⟨k, hk⟩ :=
    Binary64WordTree.getNat_eq_get _ ⟨k, hk⟩
  rw [hget]
  rfl

/-- Every odd eigenvector numerator multiplied by its fixed-point mode weight has magnitude at most
`2^163`. The bound combines the 95-bit numerator estimate with the root-derived weight estimate. -/
theorem abs_oddCw_le {k a : ℕ} (hk : k < 1260) (ha : a < 25) : |oddCw k a| ≤ 2 ^ 163 := by
  unfold oddCw
  rw [oddVNum_eq hk ha]
  have hN := natAbs_oddEigenvectorNumerator_le ⟨k, hk⟩ ⟨a, ha⟩
  have hw := wfixOf_le_of_check (oddRadialMode_check ⟨k, hk⟩)
  rw [abs_mul, Int.abs_eq_natAbs, Nat.abs_cast]
  have : (oddEigenvectorNumerator ⟨k, hk⟩ ⟨a, ha⟩).natAbs * wfixOf (oddRadialMode k) ≤
      2 ^ 95 * (10 * 2 ^ 64) := Nat.mul_le_mul hN hw
  calc ((oddEigenvectorNumerator ⟨k, hk⟩ ⟨a, ha⟩).natAbs : ℤ) *
        (wfixOf (oddRadialMode k) : ℤ) ≤ ((2 ^ 95 * (10 * 2 ^ 64) : ℕ) : ℤ) := by
        exact_mod_cast this
    _ ≤ 2 ^ 163 := by norm_num

/-- Every even eigenvector numerator multiplied by its fixed-point mode weight has magnitude at most
`2^163`. Meridional modes use the tighter weight bound, while azimuthal modes use the checked
95-bit numerator bound. -/
theorem abs_evenCw_le {k a : ℕ} (hk : k < 1257) (ha : a < 19) : |evenCw k a| ≤ 2 ^ 163 := by
  unfold evenCw
  have hc := evenWeight_check ⟨k, hk⟩
  rw [Bool.and_eq_true] at hc
  obtain ⟨hw, -, -, -⟩ := weightOk_spec hc.1
  have hN : (signedSlot 104 a (evenEigenvectorGrid.getNat k)).natAbs *
      wfixOf (evenRadialMode k) ≤ 2 ^ 163 := by
    have h2 := hc.2
    split_ifs at h2 with hm
    · have hb := natAbs_evenEigenvectorNumerator_le ⟨k, hk⟩ ⟨a, ha⟩
      rw [← evenVNum_eq hk ha] at hb
      have hw' : wfixOf (evenRadialMode k) ≤ 2 ^ 64 := hw.trans (Nat.ble_eq.mp h2)
      calc _ ≤ 2 ^ 99 * 2 ^ 64 := Nat.mul_le_mul hb hw'
        _ = 2 ^ 163 := by norm_num
    · have hb := natAbs_signedSlot_le_of_signedGuardCheck (by norm_num) h2 ha
      rw [slotBias_succ] at hb
      have hw' := wfixOf_le_of_check (evenRadialMode_check ⟨k, hk⟩)
      calc _ ≤ 2 ^ 95 * (10 * 2 ^ 64) := Nat.mul_le_mul hb hw'
        _ ≤ 2 ^ 163 := by norm_num
  rw [abs_mul, Int.abs_eq_natAbs, Nat.abs_cast]
  exact_mod_cast hN

/-! ### The field sums -/

/-- `2 ^ 96 |C_{k a}|` for the odd mode `k` and field `a`. -/
def oddVAbs (a k : ℕ) : ℕ := (signedSlot 104 a (oddEigenvectorGrid.getNat k)).natAbs

/-- `2 ^ 96 |C_{k a}|` for the even mode `k` and field `a`. -/
def evenVAbs (a k : ℕ) : ℕ := (signedSlot 104 a (evenEigenvectorGrid.getNat k)).natAbs

/-- The combined field sum `∑ₖ 2 ^ 96 |C_{k a}| t_k` with the stored mode weights. -/
def oddFieldSum (a : ℕ) : ℕ := natSum 1260 fun k ↦ oddVAbs a k * slot 320 k oddWeightTable

/-- The combined field sum of the even sector. -/
def evenFieldSum (a : ℕ) : ℕ := natSum 1257 fun k ↦ evenVAbs a k * slot 320 k evenWeightTable

/-- For each of the 25 odd fields, the combined integer field sum has low 192 bits at most `10.07 *
2^160` and high quotient at most `4566 * 2^180`. Separating these into mathematical sums also
requires the no-carry estimate. -/
theorem oddFieldSum_check : ∀ a : Fin 25,
    (Nat.ble (100 * (oddFieldSum a % 2 ^ 192)) (1007 * 2 ^ 160) &&
      Nat.ble (oddFieldSum a / 2 ^ 192) (4566 * 2 ^ 180)) = true := by
  cega [batch := 25]

/-- For each of the 19 even fields, the combined integer field sum has low 192 bits at most `55.14 *
2^160` and high quotient at most `19740 * 2^180`. Separating these into mathematical sums also
requires the no-carry estimate. -/
theorem evenFieldSum_check : ∀ a : Fin 19,
    (Nat.ble (100 * (evenFieldSum a % 2 ^ 192)) (5514 * 2 ^ 160) &&
      Nat.ble (evenFieldSum a / 2 ^ 192) (19740 * 2 ^ 180)) = true := by
  cega [batch := 19]

/-- Splitting a combined sum whose first part is below `2 ^ 192`. -/
theorem split_fieldSum {n : ℕ} {v w1 w2 : ℕ → ℕ}
    (h1 : ∑ k ∈ range n, v k * w1 k < 2 ^ 192) :
    (∑ k ∈ range n, v k * (w1 k + 2 ^ 192 * w2 k)) % 2 ^ 192 = ∑ k ∈ range n, v k * w1 k ∧
      (∑ k ∈ range n, v k * (w1 k + 2 ^ 192 * w2 k)) / 2 ^ 192 = ∑ k ∈ range n, v k * w2 k := by
  have e : ∑ k ∈ range n, v k * (w1 k + 2 ^ 192 * w2 k) =
      ∑ k ∈ range n, v k * w1 k + 2 ^ 192 * ∑ k ∈ range n, v k * w2 k := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ by ring
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt h1, Nat.zero_add]
  exact ⟨rfl, rfl⟩

/-- The two weighted absolute-coefficient sums of each odd field satisfy the checked bounds: `10.07
* 2^160` for degree weights and `4566 * 2^180` for amplitude-weighted successor degrees.
Bounding the first sum below `2^192` prevents a carry between them. -/
theorem oddFieldSums_le (a : Fin 25) :
    100 * ∑ k ∈ range 1260, oddVAbs a k * (oddWU k * (oddRadialMode k).degree) ≤
        1007 * 2 ^ 160 ∧
      ∑ k ∈ range 1260, oddVAbs a k * (oddWU k * oddAmp k * ((oddRadialMode k).degree + 1)) ≤
        4566 * 2 ^ 180 := by
  have hb : ∀ k ∈ range 1260, oddVAbs a k * (oddWU k * (oddRadialMode k).degree) ≤
      2 ^ 95 * (2 ^ 68 * 96) := fun k hk ↦ by
    rw [mem_range] at hk
    obtain ⟨-, hw, hd, -⟩ := oddWeight_spec hk
    have hv : oddVAbs a k ≤ 2 ^ 95 := by
      unfold oddVAbs
      rw [oddVNum_eq hk a.isLt]
      exact natAbs_oddEigenvectorNumerator_le _ _
    exact Nat.mul_le_mul hv (Nat.mul_le_mul hw hd)
  have h1 : ∑ k ∈ range 1260, oddVAbs a k * (oddWU k * (oddRadialMode k).degree) < 2 ^ 192 :=
    calc _ ≤ ∑ _k ∈ range 1260, 2 ^ 95 * (2 ^ 68 * 96) := sum_le_sum hb
      _ < 2 ^ 192 := by simp
  have hs := split_fieldSum (w2 := fun k ↦ oddWU k * oddAmp k * ((oddRadialMode k).degree + 1)) h1
  have heq : oddFieldSum a = ∑ k ∈ range 1260, oddVAbs a k * (oddWU k * (oddRadialMode k).degree +
      2 ^ 192 * (oddWU k * oddAmp k * ((oddRadialMode k).degree + 1))) := by
    rw [oddFieldSum, natSum_eq_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [(oddWeight_spec (mem_range.mp hk)).2.2.2]
  have hc := oddFieldSum_check a
  simp only [Bool.and_eq_true, Nat.ble_eq] at hc
  rw [heq, hs.1, hs.2] at hc
  exact hc

/-- The two weighted absolute-coefficient sums of each even field satisfy the checked bounds: `55.14
* 2^160` for degree weights and `19740 * 2^180` for amplitude-weighted successor degrees.
Bounding the first sum below `2^192` prevents a carry between them. -/
theorem evenFieldSums_le (a : Fin 19) :
    100 * ∑ k ∈ range 1257, evenVAbs a k * (evenWU k * (evenRadialMode k).degree) ≤
        5514 * 2 ^ 160 ∧
      ∑ k ∈ range 1257, evenVAbs a k * (evenWU k * evenAmp k * ((evenRadialMode k).degree + 1)) ≤
        19740 * 2 ^ 180 := by
  have hb : ∀ k ∈ range 1257, evenVAbs a k * (evenWU k * (evenRadialMode k).degree) ≤
      2 ^ 99 * (2 ^ 68 * 96) := fun k hk ↦ by
    rw [mem_range] at hk
    obtain ⟨-, hw, hd, -⟩ := evenWeight_spec hk
    have hv : evenVAbs a k ≤ 2 ^ 99 := by
      unfold evenVAbs
      rw [evenVNum_eq hk a.isLt]
      exact natAbs_evenEigenvectorNumerator_le _ _
    exact Nat.mul_le_mul hv (Nat.mul_le_mul hw hd)
  have h1 : ∑ k ∈ range 1257, evenVAbs a k * (evenWU k * (evenRadialMode k).degree) < 2 ^ 192 :=
    calc _ ≤ ∑ _k ∈ range 1257, 2 ^ 99 * (2 ^ 68 * 96) := sum_le_sum hb
      _ < 2 ^ 192 := by simp
  have hs := split_fieldSum
    (w2 := fun k ↦ evenWU k * evenAmp k * ((evenRadialMode k).degree + 1)) h1
  have heq : evenFieldSum a = ∑ k ∈ range 1257, evenVAbs a k * (evenWU k *
      (evenRadialMode k).degree +
        2 ^ 192 * (evenWU k * evenAmp k * ((evenRadialMode k).degree + 1))) := by
    rw [evenFieldSum, natSum_eq_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [(evenWeight_spec (mem_range.mp hk)).2.2.2]
  have hc := evenFieldSum_check a
  simp only [Bool.and_eq_true, Nat.ble_eq] at hc
  rw [heq, hs.1, hs.2] at hc
  exact hc

/-! ### The angular coefficients -/

/-- For indices below 100, the central binomial coefficient multiplied by its index is bounded by
eight times `4^n`. This absorbs the frequency factor in the differentiated angular coefficients. -/
theorem mul_centralBinom_le {n : ℕ} (hn : n < 100) : n * Nat.centralBinom n ≤ 8 * 4 ^ n := by
  have h : ∀ m < 100, m * centralBinomRec m ≤ 8 * 4 ^ m := by decide +kernel
  have := h n hn
  rwa [centralBinomRec_eq] at this

/-- Each integer cosine coefficient of degree `l` is at most `2 * 4^l`, uniformly in its index,
including the zero extension outside its angular support. -/
theorem angularCoeff_le (l j : ℕ) : angularCoeff l j ≤ 2 * 4 ^ l := by
  have hc := Nat.centralBinom_le_four_pow
  unfold angularCoeff evenCosineInt oddCosineInt
  split_ifs with h1 h2 h3 h4
  · calc 1 * Nat.centralBinom (l / 2 + j) * Nat.centralBinom (l / 2 - j)
        ≤ 2 * 4 ^ (l / 2 + j) * 4 ^ (l / 2 - j) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) (hc _)) (hc _)
      _ = 2 * 4 ^ l := by rw [mul_assoc, ← pow_add]; congr 2; omega
  · calc 2 * Nat.centralBinom (l / 2 + j) * Nat.centralBinom (l / 2 - j)
        ≤ 2 * 4 ^ (l / 2 + j) * 4 ^ (l / 2 - j) :=
          Nat.mul_le_mul (Nat.mul_le_mul le_rfl (hc _)) (hc _)
      _ = 2 * 4 ^ l := by rw [mul_assoc, ← pow_add]; congr 2; omega
  · exact Nat.zero_le _
  · calc 2 * Nat.centralBinom (l / 2 + j + 1) * Nat.centralBinom (l / 2 - j)
        ≤ 2 * 4 ^ (l / 2 + j + 1) * 4 ^ (l / 2 - j) :=
          Nat.mul_le_mul (Nat.mul_le_mul le_rfl (hc _)) (hc _)
      _ = 2 * 4 ^ l := by rw [mul_assoc, ← pow_add]; congr 2; omega
  · exact Nat.zero_le _

/-- For degrees below 100, differentiation increases the common angular coefficient bound to `16 *
4^l`. The estimate includes every index, including coefficients outside the support. -/
theorem angularSinCoeff_le {l j : ℕ} (hl : l < 100) : angularSinCoeff l j ≤ 16 * 4 ^ l := by
  have hc := Nat.centralBinom_le_four_pow
  unfold angularSinCoeff angularCoeff evenCosineInt oddCosineInt
  split_ifs with h1 h2 h3 h4
  · subst h3; simp [h1]
  · have hm := mul_centralBinom_le (n := l / 2 + j) (by omega)
    calc 2 * Nat.centralBinom (l / 2 + j) * Nat.centralBinom (l / 2 - j) * (2 * j + l % 2)
        ≤ 2 * Nat.centralBinom (l / 2 + j) * Nat.centralBinom (l / 2 - j) * (l / 2 + j) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 2 * ((l / 2 + j) * Nat.centralBinom (l / 2 + j)) * Nat.centralBinom (l / 2 - j) := by
          ring
      _ ≤ 2 * (8 * 4 ^ (l / 2 + j)) * 4 ^ (l / 2 - j) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hm) (hc _)
      _ = 16 * 4 ^ l := by rw [show 2 * (8 * 4 ^ (l / 2 + j)) * 4 ^ (l / 2 - j) =
            16 * (4 ^ (l / 2 + j) * 4 ^ (l / 2 - j)) by ring, ← pow_add]; congr 2; omega
  · simp
  · have hm := mul_centralBinom_le (n := l / 2 + j + 1) (by omega)
    calc 2 * Nat.centralBinom (l / 2 + j + 1) * Nat.centralBinom (l / 2 - j) * (2 * j + l % 2)
        ≤ 2 * Nat.centralBinom (l / 2 + j + 1) * Nat.centralBinom (l / 2 - j) *
            (l / 2 + j + 1) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * ((l / 2 + j + 1) * Nat.centralBinom (l / 2 + j + 1)) *
            Nat.centralBinom (l / 2 - j) := by ring
      _ ≤ 2 * (8 * 4 ^ (l / 2 + j + 1)) * 4 ^ (l / 2 - j) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hm) (hc _)
      _ = 16 * 4 ^ l := by rw [show 2 * (8 * 4 ^ (l / 2 + j + 1)) * 4 ^ (l / 2 - j) =
            16 * (4 ^ (l / 2 + j + 1) * 4 ^ (l / 2 - j)) by ring, ← pow_add]; congr 2; omega
  · simp

/-- A rounded quotient of a natural number by `2 ^ g` stays below every `M` with
`c ≤ M 2 ^ g`. -/
theorem abs_roundShift_natCast_le {g : ℕ} (hg : 1 ≤ g) {c M : ℕ} (h : c ≤ M * 2 ^ g) :
    |roundShift g (c : ℤ)| ≤ M := by
  unfold roundShift
  have hq : ((c : ℤ) + ((2 ^ (g - 1) : ℕ) : ℤ)) / ((2 ^ g : ℕ) : ℤ) =
      (((c + 2 ^ (g - 1)) / 2 ^ g : ℕ) : ℤ) := by push_cast; rfl
  have hlt : 2 ^ (g - 1) < 2 ^ g := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hle : (c + 2 ^ (g - 1)) / 2 ^ g ≤ M :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (by
      rw [Nat.succ_mul]; omega))
  rw [hq, Nat.abs_cast]
  exact_mod_cast hle

/-- The rounded angular coefficients are at most `2 ^ 59`. -/
theorem abs_angCoeff56_le (isSin : Bool) {l : ℕ} (hl1 : 1 ≤ l) (hl : l < 100) (q : ℕ) :
    |angCoeff56 isSin l q| ≤ 2 ^ 59 := by
  unfold angCoeff56
  simp only
  have hcos (j g : ℕ) (hg : 2 * l ≤ g) (hg1 : 1 ≤ g) :
      |roundShift g ((angularCoeff l j : ℤ) * 2 ^ 56)| ≤ 2 ^ 59 := by
    have := abs_roundShift_natCast_le (M := 2 ^ 59) hg1 (c := angularCoeff l j * 2 ^ 56) (by
      calc angularCoeff l j * 2 ^ 56 ≤ 2 * 4 ^ l * 2 ^ 56 :=
            Nat.mul_le_mul_right _ (angularCoeff_le l j)
        _ = 2 ^ 57 * 2 ^ (2 * l) := by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring
        _ ≤ 2 ^ 59 * 2 ^ g := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by norm_num))
            (Nat.pow_le_pow_right (by norm_num) hg))
    push_cast at this
    exact this
  have hsin (j : ℕ) : |roundShift (2 * l + 1) ((angularSinCoeff l j : ℤ) * 2 ^ 56)| ≤ 2 ^ 59 := by
    have := abs_roundShift_natCast_le (M := 2 ^ 59) (g := 2 * l + 1) (by omega)
      (c := angularSinCoeff l j * 2 ^ 56) (by
      calc angularSinCoeff l j * 2 ^ 56 ≤ 16 * 4 ^ l * 2 ^ 56 :=
            Nat.mul_le_mul_right _ (angularSinCoeff_le hl)
        _ = 2 ^ 59 * 2 ^ (2 * l + 1) := by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; ring)
    push_cast at this
    exact this
  generalize (if 99 ≤ q then q - 99 else 99 - q) = f
  split_ifs with h1 h2 h3 h4 h5
  · norm_num
  · norm_num
  · rw [abs_neg]; exact hsin _
  · exact hsin _
  · exact hcos _ _ le_rfl (by omega)
  · exact hcos _ _ (by omega) (by omega)

/-- The angular row expression is the signed 128-bit polynomial packing of its 199 rounded
coefficients. This identity is algebraic and does not itself assert that the coefficients fit
their slots. -/
theorem angRowZ_eq (isSin : Bool) (l : ℕ) :
    angRowZ isSin l = zPack 128 199 (angCoeff56 isSin l) := by
  unfold angRowZ
  rw [zSum_eq]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [zUp_eq]

/-! ### The checks of `GroupRowsOk` -/

/-- Every stored odd group has the coefficient and angular rows required by `GroupRowsOk`: at most
32 roots, bounded weighted numerators and 199 angular coefficients, with the exact signed
packings. Its size is also strictly below the 80-slot spread stride. -/
theorem oddGramGroupData_ok : ∀ gc ∈ oddGramGroupData,
    GroupRowsOk 25 1260 (oddCwOf gc.1) (angA0Of gc.1) (angA1Of gc.1) gc ∧ gc.1.size < 80 := by
  intro gc hgc
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hgc
  have hok := oddGroupList_ok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := groupFactsOk_mem hok.2 hg
  refine ⟨⟨h1, h2, h3, h4, ?_, fun x ↦ ?_, ?_, ?_, ?_, ?_⟩, h5⟩
  · dsimp only
    exact groupCwRow_eq oddCw 25 25 g.start g.size
  · dsimp only
    unfold oddCwOf groupCwCoeff
    split_ifs with hx
    · exact abs_oddCw_le (by omega) hx.2
    · simp
  · dsimp only
    exact angRowZ_eq false g.degree
  · dsimp only
    exact angRowZ_eq true g.degree
  · exact abs_angCoeff56_le false (l := g.degree) h6 (by omega)
  · exact abs_angCoeff56_le true (l := g.degree) h6 (by omega)

/-- Every stored even group has the coefficient and angular rows required by `GroupRowsOk`: at most
32 roots, bounded weighted numerators and 199 angular coefficients, with the exact signed
packings. Its size is also strictly below the 64-slot spread stride. -/
theorem evenGramGroupData_ok : ∀ gc ∈ evenGramGroupData,
    GroupRowsOk 20 1257 (evenCwOf gc.1) (angA0Of gc.1) (angA1Of gc.1) gc ∧ gc.1.size < 64 := by
  intro gc hgc
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hgc
  have hok := evenGroupList_ok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := groupFactsOk_mem hok.2 hg
  refine ⟨⟨h1, h2, h3, h4, ?_, fun x ↦ ?_, ?_, ?_, ?_, ?_⟩, h5⟩
  · dsimp only
    exact groupCwRow_eq evenCw 20 19 g.start g.size
  · dsimp only
    unfold evenCwOf groupCwCoeff
    split_ifs with hx
    · exact abs_evenCw_le (by omega) hx.2
    · simp
  · dsimp only
    exact angRowZ_eq false g.degree
  · dsimp only
    exact angRowZ_eq true g.degree
  · exact abs_angCoeff56_le false (l := g.degree) h6 (by omega)
  · exact abs_angCoeff56_le true (l := g.degree) h6 (by omega)

end NavierStokes.Nonuniqueness.Ball
