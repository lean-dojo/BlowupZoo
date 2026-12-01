/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Transport.OddBridge
public import NavierStokes.Nonuniqueness.Exact.Transport.OddRows
public import NavierStokes.Nonuniqueness.Exact.Transport.NovemberPrograms
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.OddSound
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.TrigTable1212
public import NavierStokes.Nonuniqueness.Exact.Candidates.Eigenpair
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The later columns of the November eigenfunction from the program `eigenKernel`

## Motivation

The row program of the forcing fields of (4.57) of arXiv:2509.25116v3 (p. 40) runs the columns
`l ≥ 1` and the swirl of the raw eigenfunction through level 8's two stages (`eigenKernel`).
Does this program satisfy the conditions of the bridge of the odd class
(`abs_laterTransportedValue_sub_cosPart_le`), and what is left to check on the stored rows?

## The idea

The data rows of `eigenKernel` are the stored rows times `2³⁰` (`scaleRow`): a row shifted up by
`k` bits, less the surplus of the bias, has the signed entries `2^k` times the old ones as long
as they stay inside their slots (`scaleRow_spec`). So the data of the program are `2³⁰` times
the stored numerators, the grid of the data is `2⁻¹⁵⁰`, and the sizes of `Valid` follow from a
bound `2¹¹²` of the stored numerators. The coefficient rows are those of the odd class by the
kernel check of the six literals and the soundness of the conversion tables
(`oddLamRows_of_rows`, `oddTables_sound`).

## Main results

* `scaleRow_spec` (all rows that fit, all shifts that keep the entries in their slots): the
  signed slots of `scaleRow`.
* `eigenRow`, `EigenRowsFit`, `OddLamChecked`: the stored rows, the bound of their numerators
  and the check of the literals, as the two hypotheses of this module.
* `eigenKernel_dataVal`, `eigenKernel_lam`, `eigenKernel_valid` (one example, the November
  program, for all literals that pass the check): the data, the coefficient rows and
  `Valid (2 ^ 142) (2 ^ 68)`.
* `eigenKernel_laterData`: `LaterData` on the grid `2⁻¹⁵⁰` from the distance of a field to the
  stored numerators on the grid `2⁻¹²⁰`.
* `abs_eigenLaterValue_sub_cosPart_le`: the bridge of the odd class for `eigenKernel`, at every
  node whose stages pass the guard `eigenStageGuard`.

## Relations

`LaurentKernel.abs_laterTransportedValue_sub_cosPart_le`, `abs_stageOneVal_le_of_guard`,
`LaterData`, `oddPartError` (`Exact/Transport/OddBridge.lean`), `oddLamRows_of_rows`
(`Exact/Transport/OddRows.lean`), `eigenKernel`, `eigenData`, `oddLamRowSpec`, `oddLamBoundOk`,
`eigenStageGuard` (`Exact/Transport/NovemberPrograms.lean`), `scaleRow`
(`Exact/Transport/RowPrograms.lean`), `oddTables_sound` (`ExactCert/EigenResidual/OddSound.lean`),
`wordsSound_trigTableLiteral1212` (`ExactCert/ForcingGram/TrigTable1212.lean`) and SymLean's
`packSlots_slot`, `packSlots_add`, `constSlots_eq`, `slot_packed_eq` are used as they are. The
check of the literals is the generated `forcingLam_check`
(`ExactCert/ForcingGram/OddLamChecks.lean`); the instance for the generated literals is
`ExactCert/ForcingGram/EigenBridge.lean`. The twin for the even fields is
`ExactCert/Interaction/Instance.lean` (`kernel_valid`, `kernel_fieldData`).

## What stays open

`EigenRowsFit 112` (the stored numerators of `eigenRad`, `eigenPol`, `eigenSw` are at most
`2¹¹²`) is a hypothesis here. It is the kernel check `eigenRowsFit`
(`ExactCert/ForcingGram/EigenSizes.lean`). The distance of the raw eigenfunction to the
stored numerators (the hypotheses of `eigenKernel_laterData`) is not proved here: the radial
and swirl rows are truncated words, the polar rows are rounded after the overwrite. It is at
most `2⁻¹⁰⁰` by `eigenRowsNear` (`ExactCert/ForcingGram/EigenNear.lean`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.Laurent

open CAS.Numerics Finset

/-- **The signed slots of a scaled row.** If a row of `n` slots of positive width `w` fits its
slots and every signed entry times `2^k` is below the bias, `scaleRow w n k row` fits its slots
and its signed entries are `2^k` times those of the row. -/
theorem scaleRow_spec {w n k row : ℕ} (hw : 0 < w) (hx : row < 2 ^ (w * n))
    (hb : ∀ l < n, (signedSlot w l row).natAbs * 2 ^ k < slotBias w) :
    scaleRow w n k row < 2 ^ (w * n) ∧
      ∀ l < n, signedSlot w l (scaleRow w n k row) = 2 ^ k * signedSlot w l row := by
  have hβ : slotBias w = 2 ^ (w - 1) := by
    rw [show w = (w - 1) + 1 by omega, slotBias_succ]
    rfl
  have hββ : slotBias w + slotBias w = 2 ^ w := by
    rw [hβ, ← two_mul, ← pow_succ']
    congr 1
    omega
  have hP : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  -- the entry `l` of the scaled row as an integer `t`, with `|t|` below the bias
  have key : ∀ l < n, ∃ t : ℤ, t = 2 ^ k * signedSlot w l row ∧
      ((slot w l row * 2 ^ k : ℕ) : ℤ) =
        t + (((2 ^ k - 1) * slotBias w : ℕ) : ℤ) + (slotBias w : ℤ) ∧
      -(slotBias w : ℤ) < t ∧ t < (slotBias w : ℤ) := by
    intro l hl
    refine ⟨2 ^ k * signedSlot w l row, rfl, ?_, ?_⟩
    · unfold signedSlot
      push_cast [Nat.cast_sub hP]
      ring
    · have h : |signedSlot w l row| * 2 ^ k < (slotBias w : ℤ) := by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast hb l hl
      have h2 : |(2 : ℤ) ^ k * signedSlot w l row| = |signedSlot w l row| * 2 ^ k := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2 ^ k), mul_comm]
      rw [← abs_lt, h2]
      exact h
  have hle : ∀ l < n, (2 ^ k - 1) * slotBias w ≤ slot w l row * 2 ^ k := by
    intro l hl
    obtain ⟨t, -, h1, h2, -⟩ := key l hl
    have h3 : (((2 ^ k - 1) * slotBias w : ℕ) : ℤ) ≤ ((slot w l row * 2 ^ k : ℕ) : ℤ) := by
      rw [h1]
      linarith
    exact_mod_cast h3
  have hfit : ∀ l < n, slot w l row * 2 ^ k - (2 ^ k - 1) * slotBias w < 2 ^ w := by
    intro l hl
    obtain ⟨t, -, h1, -, h3⟩ := key l hl
    have h4 : ((slot w l row * 2 ^ k - (2 ^ k - 1) * slotBias w : ℕ) : ℤ) <
        ((slotBias w + slotBias w : ℕ) : ℤ) := by
      rw [Nat.cast_sub (hle l hl), h1]
      push_cast
      linarith
    rw [← hββ]
    exact_mod_cast h4
  have hrow : scaleRow w n k row =
      packSlots w n (fun l ↦ slot w l row * 2 ^ k - (2 ^ k - 1) * slotBias w) := by
    have h1 : row * 2 ^ k = packSlots w n (fun l ↦ slot w l row * 2 ^ k) := by
      conv_lhs => rw [← packSlots_slot hx]
      rw [packSlots_eq_sum, packSlots_eq_sum, sum_mul]
      exact sum_congr rfl fun l _ ↦ by ring
    have h2 : packSlots w n (fun l ↦ slot w l row * 2 ^ k) =
        packSlots w n (fun l ↦ slot w l row * 2 ^ k - (2 ^ k - 1) * slotBias w) +
          packSlots w n (fun _ ↦ (2 ^ k - 1) * slotBias w) := by
      rw [packSlots_add, packSlots_eq_sum, packSlots_eq_sum]
      refine sum_congr rfl fun l hl ↦ ?_
      rw [Nat.sub_add_cancel (hle l (mem_range.mp hl))]
    unfold scaleRow
    simp only [Nat.sub_eq, Nat.mul_eq, Nat.pow_eq]
    rw [show Nat.shiftLeft row k = row * 2 ^ k from Nat.shiftLeft_eq _ _, constSlots_eq hw, h1,
      h2, Nat.add_sub_cancel]
  refine ⟨?_, fun l hl ↦ ?_⟩
  · rw [hrow]
    exact packSlots_lt hfit
  · obtain ⟨t, ht, h1, -, -⟩ := key l hl
    rw [hrow, ← ht]
    unfold signedSlot
    rw [slot_packed_eq hfit, ite_eq_left hl, Nat.cast_sub (hle l hl), h1]
    ring

end NavierStokes.Nonuniqueness.FiniteRank.Laurent

namespace NavierStokes.Nonuniqueness.Exact.November

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset
open NavierStokes.Nonuniqueness.FiniteRank NavierStokes.Nonuniqueness.FiniteRank.Laurent
open NavierStokes.Nonuniqueness.FiniteRank.Laurent.LaurentKernel
open NavierStokes.Nonuniqueness.Exact.EigenResidual

/-! ### The two hypotheses on the stored data -/

/-- The stored row `m` of the array `A` of the columns `l ≥ 1` and of the swirl of the raw
eigenfunction (`A`: `0` radial, `1` polar, `2` swirl): numerators on the grid `2⁻¹²⁰` in biased
slots of 224 bits. `eigenData A m` is this row times `2³⁰`. -/
def eigenRow (A m : ℕ) : ℕ :=
  cond (Nat.beq A 0) (eigenRad m) (cond (Nat.beq A 1) (eigenPol m) (eigenSw m))

/-- Every stored numerator of the three arrays of the raw eigenfunction is at most `2^b` in
absolute value. A finite fact about the stored rows, which the kernel can check. -/
def EigenRowsFit (b : ℕ) : Prop :=
  ∀ A < 3, ∀ m < 301, ∀ l < 150, (signedSlot 224 l (eigenRow A m)).natAbs ≤ 2 ^ b

/-- The six literals `lamLit g` hold the coefficient rows of the odd class and every
coefficient is below `2⁶⁸`: the statement of the generated `forcingLam_check`. -/
def OddLamChecked (lamLit : ℕ → ℕ) : Prop :=
  ∀ g < 6, ∀ l < 150,
    slotLookup (160 * 601 * groupSize g) 0 8 (lamLit g) l = oddLamRowSpec g l ∧
      oddLamBoundOk g l = true

/-- A stored row fits its 150 slots of 224 bits: it is read through a mask of that width. -/
theorem eigenRow_lt (A m : ℕ) : eigenRow A m < 2 ^ (224 * 150) := by
  unfold eigenRow
  cases Nat.beq A 0
  · rw [Bool.cond_false]
    cases Nat.beq A 1
    · rw [Bool.cond_false]
      exact slot_lt (224 * 150) 0 _
    · rw [Bool.cond_true]
      exact slot_lt (224 * 150) 0 _
  · rw [Bool.cond_true]
    exact slot_lt (224 * 150) 0 _

/-- A stored numerator of at most `2¹¹²`, times `2³⁰`, is below the bias of its slot. -/
theorem eigenRow_scale_lt (h : EigenRowsFit 112) {A m l : ℕ} (hA : A < 3) (hm : m < 301)
    (hl : l < 150) : (signedSlot 224 l (eigenRow A m)).natAbs * 2 ^ 30 < slotBias 224 := by
  have h1 := h A hA m hm l hl
  rw [slotBias_succ 223]
  calc (signedSlot 224 l (eigenRow A m)).natAbs * 2 ^ 30 ≤ 2 ^ 112 * 2 ^ 30 :=
        Nat.mul_le_mul_right _ h1
    _ < 2 ^ 223 := by norm_num

/-- A data row of the program is the stored row scaled by `2³⁰`: the two definitions have the
same chain of `cond`. -/
theorem eigenData_eq (A m : ℕ) : eigenData A m = scaleRow 224 150 30 (eigenRow A m) := by
  rw [eigenData, eigenRow]

/-- The stored row of the array `0` is the radial row. -/
theorem eigenRow_zero (m : ℕ) : eigenRow 0 m = eigenRad m := rfl

/-- The stored row of the array `1` is the polar row. -/
theorem eigenRow_one (m : ℕ) : eigenRow 1 m = eigenPol m := rfl

/-- The stored row of the array `2` is the swirl row. -/
theorem eigenRow_two (m : ℕ) : eigenRow 2 m = eigenSw m := rfl

variable (lamLit : ℕ → ℕ) (momentLit : ℕ)

local notation "Kv" => eigenKernel lamLit momentLit

/-! ### The data, the coefficient rows and the sizes of `eigenKernel` -/

/-- The data rows of `eigenKernel` are `eigenData`. -/
theorem eigenKernel_data (A m : ℕ) : (Kv).data A m = eigenData A m := by
  rw [eigenKernel]

/-- The slots of the data of `eigenKernel` have 224 bits. -/
theorem eigenKernel_w₁ : (Kv).w₁ = 224 := rfl

/-- The mesh of `eigenKernel` is `1212`. -/
theorem eigenKernel_N : (Kv).N = 1212 := rfl

/-- The words of `eigenKernel` are those of the table of the mesh `1212`. -/
theorem eigenKernel_lit : (Kv).lit = trigTableLiteral1212 := rfl

/-- **The data of `eigenKernel`** are `2³⁰` times the stored numerators, when these are at most
`2¹¹²`. -/
theorem eigenKernel_dataVal (h : EigenRowsFit 112) {A m l : ℕ} (hA : A < 3) (hm : m < 301)
    (hl : l < 150) : (Kv).dataVal A m l = 2 ^ 30 * signedSlot 224 l (eigenRow A m) := by
  unfold LaurentKernel.dataVal
  rw [eigenKernel_data, eigenKernel_w₁, eigenData_eq]
  exact (scaleRow_spec (by norm_num) (eigenRow_lt A m)
    (fun l' hl' ↦ eigenRow_scale_lt h hA hm hl')).2 l hl

/-- **The coefficient rows of `eigenKernel`** are those of the odd class on the scale `2⁵⁶`,
fit their slots and are at most `2⁶⁸`, for all literals that pass the check: the kernel check
of the literals with the soundness of the conversion tables of 150 odd modes. -/
theorem eigenKernel_lam (hcheck : OddLamChecked lamLit) :
    (Kv).OddLamRows 56 ∧
      (∀ g < 6, ∀ l < (Kv).L, (Kv).lam g l < 2 ^ ((Kv).W * ((Kv).q * groupSize g))) ∧
      ∀ g < 6, ∀ l < (Kv).L, ∀ i < (Kv).q * groupSize g,
        ((Kv).lamVal g l i).natAbs ≤ 2 ^ 68 := by
  have hT : (Kv).T ≤ 2 * (Kv).L := by
    change 300 ≤ 2 * 150
    norm_num
  have hbW : 68 + 1 ≤ (Kv).W := by
    change 68 + 1 ≤ 160
    norm_num
  have hrow : ∀ g < 6, ∀ l < (Kv).L, (Kv).lam g l =
      oddLamRowOf oddTables.wc oddTables.wq (oddTables.conv l) (oddTables.quot l) (Kv).L
        (Kv).W (Kv).T 56 g l :=
    fun g hg l hl ↦ (hcheck g hg l hl).1
  have hb : ∀ g < 6, ∀ l < (Kv).L,
      oddLamBoundOf oddTables.wc oddTables.wq (oddTables.conv l) (oddTables.quot l) (Kv).L
        (Kv).T 56 68 g l = true :=
    fun g hg l hl ↦ (hcheck g hg l hl).2
  exact oddLamRows_of_rows (K := Kv) (O := oddTables) oddTables_sound hT hbW hrow hb

/-- **`eigenKernel` is valid** with the data bound `2¹⁴²` and the coefficient bound `2⁶⁸`, for
all literals that pass the check and stored numerators of at most `2¹¹²`. -/
theorem eigenKernel_valid (hcheck : OddLamChecked lamLit) (h : EigenRowsFit 112) :
    (Kv).Valid (2 ^ 142) (2 ^ 68) := by
  have hrows : ∀ A : ℕ, ∀ m < (Kv).nrows A, m < 301 := fun A m hm ↦
    lt_of_lt_of_le hm (nrows_le (K := Kv) A)
  have hlam := eigenKernel_lam lamLit momentLit hcheck
  refine ⟨?_, ?_, ?_, ?_, fun A hA m hm ↦ ?_, fun A hA m hm k hk ↦ ?_, ?_, hlam.2.1,
    hlam.2.2, ?_⟩
  · change 0 < 224
    norm_num
  · change 0 < 160
    norm_num
  · change 141 + 1 ≤ 224
    norm_num
  · change 71 + 1 ≤ 160
    norm_num
  · rw [show (Kv).w₁ * ((Kv).F * (Kv).L) = 224 * 150 from rfl, eigenKernel_data, eigenData_eq]
    exact (scaleRow_spec (by norm_num) (eigenRow_lt A m)
      (fun l hl ↦ eigenRow_scale_lt h hA (hrows A m hm) hl)).1
  · have hk' : k < 150 := by
      change k < 1 * 150 at hk
      omega
    rw [eigenKernel_dataVal lamLit momentLit h hA (hrows A m hm) hk', Int.natAbs_mul,
      Int.natAbs_pow, show Int.natAbs 2 = 2 from rfl]
    calc 2 ^ 30 * (signedSlot 224 k (eigenRow A m)).natAbs ≤ 2 ^ 30 * 2 ^ 112 :=
          Nat.mul_le_mul_left _ (h A hA m (hrows A m hm) k hk')
      _ = 2 ^ 142 := by norm_num
  · change 2 * (300 + 1) * betaOffset true 300 * 2 ^ 142 < 2 ^ 224
    rw [betaOffset_true]
    norm_num
  · change 2 * 150 * (2 ^ (224 - 1 - 141) + 1) * 2 ^ 68 < 2 ^ 160
    norm_num

/-! ### The distance of a field to the data -/

/-- The data array of `eigenKernel` on the grid `2⁻¹⁵⁰` is the stored numerator on the grid
`2⁻¹²⁰`. -/
theorem eigenKernel_dataArray (h : EigenRowsFit 112) {A : ℕ} (hA : A < 3) {n : ℕ} (m : Fin n)
    (hm : (m : ℕ) < 301) (l : Fin 150) :
    (Kv).dataArray 0 150 A n m l = (signedSlot 224 l (eigenRow A m) : ℝ) / 2 ^ 120 := by
  unfold LaurentKernel.dataArray
  rw [Nat.mul_zero, Nat.zero_add, eigenKernel_dataVal lamLit momentLit h hA hm l.isLt]
  push_cast
  ring

/-- **`LaterData` for `eigenKernel` from the stored numerators.** An odd field with 300 radial
and 150 angular modes whose later radial array, later polar array and swirl array are within
`εd` of the stored numerators of `eigenRad`, `eigenPol`, `eigenSw` over `2¹²⁰` has `LaterData`
for the field `0` of `eigenKernel` on the grid `2⁻¹⁵⁰`, with the same `εd`. -/
theorem eigenKernel_laterData (h : EigenRowsFit 112)
    {B : SpectralProfile.Eigenpair.CandidateCoefficients 300 150} {εd : ℝ} (hε : 0 ≤ εd)
    (hrad : ∀ (m : Fin 300) (l : Fin 150),
      |B.laterRadial m l - (signedSlot 224 l (eigenRad m) : ℝ) / 2 ^ 120| ≤ εd)
    (hpol : ∀ (m : Fin (300 + 1)) (l : Fin 150),
      |B.laterPolar m l - (signedSlot 224 l (eigenPol m) : ℝ) / 2 ^ 120| ≤ εd)
    (hsw : ∀ (m : Fin 300) (l : Fin 150),
      |B.swirl m l - (signedSlot 224 l (eigenSw m) : ℝ) / 2 ^ 120| ≤ εd) :
    (Kv).LaterData B 0 150 εd := by
  refine ⟨hε, fun m l ↦ ?_, fun m l ↦ ?_, fun m l ↦ ?_⟩
  · have hm : (m : ℕ) < 301 := lt_trans m.isLt (by change 300 < 301; norm_num)
    rw [eigenKernel_dataArray lamLit momentLit h (A := 0) (by norm_num) m hm l, eigenRow_zero]
    exact hrad m l
  · have hm : (m : ℕ) < 301 := m.isLt
    rw [eigenKernel_dataArray lamLit momentLit h (A := 1) (by norm_num) m hm l, eigenRow_one]
    exact hpol m l
  · have hm : (m : ℕ) < 301 := lt_trans m.isLt (by change 300 < 301; norm_num)
    rw [eigenKernel_dataArray lamLit momentLit h (A := 2) (by norm_num) m hm l, eigenRow_two]
    exact hsw m l

/-! ### The bridge of the odd class for `eigenKernel` -/

/-- **P1 for the November program: the later columns and the swirl of an odd field against the
cosine parts of `eigenKernel`.** For literals that pass the check, stored numerators of at most
`2¹¹²`, an odd field with `LaterData` on the grid `2⁻¹⁵⁰` (`D = 150`, `qΛ = 56`, `p = 56`), a
node `a` of the mesh `1212` whose six first stages pass the guard `eigenStageGuard`, and
bounds `Tang` of the angular parts: each of the ten transported values of the tables
`B.laterVelocityTrig` at `β = a π / 2424` is within `oddPartError` of `sin^σ θ` times the
cosine series of the part `v` of the field `0` on the grid `2⁻⁵⁶`. -/
theorem abs_eigenLaterValue_sub_cosPart_le (hcheck : OddLamChecked lamLit)
    (hfit : EigenRowsFit 112)
    {B : SpectralProfile.Eigenpair.CandidateCoefficients (Kv).M (Kv).L} {εd : ℝ}
    (hB : (Kv).LaterData B 0 150 εd) {a : ℕ}
    (hstage : ∀ A < 3, ∀ βk : Bool,
      signedGuardCheck (Kv).w₁ eigenStageGuard ((Kv).F * (Kv).L) ((Kv).stageOne a A βk) =
        true)
    {Tang : ℕ → ℝ} (hTa : ∀ κ < 7, ∀ (l : Fin (Kv).L) (θ : ℝ),
      |oddAngularPart (Kv).L κ (trigModes θ) l| ≤ Tang κ) (v : Fin 10) (θ : ℝ) :
    |tableTransportedValues B.laterVelocityTrig ((a : ℝ) * Real.pi / (2 * (Kv).N)) θ v -
        sinFactor v θ *
          laurentCos (Kv).T (fun i ↦ ((Kv).cosPartVal a v 0 i : ℝ) / 2 ^ 56) θ| ≤
      oddPartError Kv Tang 0 150 56 56 (2 ^ 68) ((slotBias eigenStageGuard : ℕ) : ℝ) εd
        v := by
  have hK := eigenKernel_valid lamLit momentLit hcheck hfit
  have hlam := (eigenKernel_lam lamLit momentLit hcheck).1
  have hT : (Kv).T = 2 * (Kv).L := rfl
  have hN : 0 < (Kv).N := by
    change 0 < 1212
    norm_num
  have hlit : WordsSound (Kv).N (Kv).lit := by
    rw [eigenKernel_N, eigenKernel_lit]
    exact wordsSound_trigTableLiteral1212
  have hp : 56 + (Kv).r₂ + (Kv).r₁ = 62 + 150 + 56 := rfl
  have hF : 0 < (Kv).F := by
    change 0 < 1
    norm_num
  have hgS : eigenStageGuard < (Kv).w₁ := by
    change 220 < 224
    norm_num
  have hSm := abs_stageOneVal_le_of_guard hK hF hgS hstage
  exact abs_laterTransportedValue_sub_cosPart_le hK hT hN hlit hB hlam hp a hSm hTa v θ

end NavierStokes.Nonuniqueness.Exact.November
