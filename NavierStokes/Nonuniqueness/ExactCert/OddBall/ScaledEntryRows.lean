/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.ColumnNode
public import Upstream.SymLean.Numerics.OddRounding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The entry rows of a node divided by `2^s`: what they certify, and the kernel of a block

## Motivation

Near the origin the kernel of a block of residual columns of Hou, Wang and Yang
(arXiv:2509.25116v3, (4.78), p. 43) runs on fields divided by `2^s`: the program
`scaledEntryRows s u v` divides the six entry rows of the November `Q` at a node by `2^s`, with
a rounding of every slot that is odd in the slot. The node theorem of a block (`blockOut_cs`)
takes a certificate of these rows as a hypothesis. Do the divided rows meet it, and with which
error?

## The idea

A slot `c` of an entry row becomes `oddShift s c`, an integer strictly within one unit of
`c / 2^s` that changes sign with `c`. So the divided rows are packed rows of integers again,
they fit their slots, they vanish where the rows vanish, and a symmetric row stays symmetric
and an antisymmetric one antisymmetric. The angular sum of a divided row differs from `2^(-s)`
times the angular sum of the row by at most one unit of `2^(-52)` on each of the `601` slots.
The rounding of the packed rows by `zRound` needs slots of at most `2^55` in absolute value;
that is the guard `entryRowsOk u v` of the unscaled rows, a kernel check of the node.

## Main results

* `isTwoSided_oddShift` (scope: all windows, kinds, integer rows and scales): the odd rounding
  keeps a row two-sided.
* `abs_trigSum_sub_mul_trigSum_le` (all windows, rows, factors, kinds and angles): two
  trigonometric sums whose rows differ slot by slot by at most `δ` after a factor differ by at
  most `(2K + 1) δ`.
* `zGuard_get_of_and` (all six rows, widths and guards): the guards of the six rows of a `Six`.
* `abs_entryRowCoeff_le` (one example, the November `Q`; all nodes with `v > 0` and a passed
  guard): the slots of the entry rows are at most `2^55`.
* `scaledEntryCoeff`, `scaledEntryRows_get` (all nodes with a passed guard, `1 ≤ s ≤ 126`): the
  rows of `scaledEntryRows s u v` are the packed rows of the slots `oddShift s`.
* `nodeInputs_scaledEntryRows`, `isTwoSided_scaledEntryCoeff`,
  `abs_entrySum_scaledEntryCoeff_sub_le` (the same scope; the last two for all `s`): the
  certificate that `blockOut_cs` asks for, with the row error `qRowsError / 2^s + 601 / 2^52`.
* `blockOut_scaled_cs`, `abs_blockPairValue_scaled_le` (one example, the November data; all
  nodes `0 < u ≤ v` with a passed guard, `1 ≤ s ≤ 126`, all blocks, fields and tables; the
  facts about the tables and the flag are hypotheses): `blockOut_cs` and
  `abs_blockPairValue_le` at `σ = 2^(-s)`.

## Relations

`CAS.Numerics.oddShift` with `oddShift_neg`, `abs_oddShift_sub_lt`, `abs_oddShift_le`,
`zRound_sub_zRound_neg` (`Upstream/SymLean/Numerics/OddRounding.lean`); `scaledEntryRow`,
`scaledEntryRows`, `entryRowsOk` (`ExactCert/OddBall/Programs.lean`); `blockOut_cs`,
`abs_blockPairValue_le`, `isTwoSided_entryRowCoeff`, `abs_entrySum_entryRowCoeff_sub_le`
(`ExactCert/OddBall/ColumnNode.lean`); `entryRowsAt_compensation`
(`ExactCert/Forcing/EntryRows.lean`); `oddPsiNodeInputs`
(`Exact/Forcing/NovemberFieldRows.lean`); level 8's `Six.get_mapRows`
(`Ball/QGram/VelCrossNodes.lean`), `abs_trigSum_le_sum_abs` (`Ball/QGram/TrigVectors.lean`) and
SymLean's `abs_le_of_zGuard`.

## What stays open

The guard `entryRowsOk u v` is a hypothesis: it is a part of the kernel check of a node. The
slot error `1` of the odd rounding is sharp, so the term `601 / 2^52` is what this rounding
gives; it does not shrink with `s`.
-/

@[expose] public noncomputable section

open Real Finset CAS.Numerics
open PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing
open NavierStokes.Nonuniqueness.Exact.November (entryKind oddPsiData nodeEntryRows
  entryRowCoeff entryRowsAt_compensation oddPsiNodeInputs oddPsiNum compensation)
open scoped RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.OddBall

/-! ### General facts -/

/-- **The odd rounding keeps a row two-sided.** If the integer row `c` is symmetric (cosines) or
antisymmetric (sines) about the slot `K`, then so is the row of the slots `oddShift s (c x)`,
for every scale `s`: the rounding is a function of the slot that is odd. -/
theorem isTwoSided_oddShift {K : ℕ} {isSin : Bool} {c : ℕ → ℤ} (s : ℕ)
    (h : IsTwoSided K isSin fun x ↦ (c x : ℝ)) :
    IsTwoSided K isSin fun x ↦ (oddShift s (c x) : ℝ) := by
  intro q hq
  have hq' := h q hq
  cases isSin
  · rw [ite_eq_right Bool.false_ne_true] at hq' ⊢
    exact congrArg (fun z : ℤ ↦ (oddShift s z : ℝ)) (Int.cast_injective hq')
  · rw [ite_eq_left rfl] at hq' ⊢
    have e : c (2 * K - q) = -c q := Int.cast_injective (hq'.trans (Int.cast_neg (c q)).symm)
    have e2 : (oddShift s (-c q) : ℝ) = -(oddShift s (c q) : ℝ) := by
      rw [oddShift_neg, Int.cast_neg]
    exact (congrArg (fun z : ℤ ↦ (oddShift s z : ℝ)) e).trans e2

/-- **Two trigonometric sums with nearby rows.** If the rows `a` and `c b` differ by at most `δ`
in each of the `2K + 1` slots, then the two-sided sums of `a` and of `b` times `c` differ by at
most `(2K + 1) δ` at every angle, for both kinds. -/
theorem abs_trigSum_sub_mul_trigSum_le (K : ℕ) {a b : ℕ → ℝ} {c δ : ℝ} (isSin : Bool) (θ : ℝ)
    (h : ∀ q < 2 * K + 1, |a q - c * b q| ≤ δ) :
    |trigSum K a isSin θ - c * trigSum K b isSin θ| ≤ ((2 * K + 1 : ℕ) : ℝ) * δ := by
  have e : trigSum K (fun q ↦ a q - c * b q) isSin θ =
      trigSum K a isSin θ - c * trigSum K b isSin θ := by
    unfold trigSum
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [← e]
  refine (abs_trigSum_le_sum_abs K _ isSin θ).trans ?_
  refine (Finset.sum_le_sum fun q hq ↦ h q (Finset.mem_range.mp hq)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The guards of the six rows of a `Six`: if the conjunction of the six guards passes, the
guard of every row `x.get e` passes. -/
theorem zGuard_get_of_and {W n g : ℕ} {x : Six}
    (h : (zGuard W n g x.r0 && zGuard W n g x.r1 && zGuard W n g x.r2 && zGuard W n g x.r3 &&
      zGuard W n g x.r4 && zGuard W n g x.r5) = true) (e : Fin 6) :
    zGuard W n g (x.get e) = true := by
  simp only [Bool.and_eq_true] at h
  fin_cases e
  · exact h.1.1.1.1.1
  · exact h.1.1.1.1.2
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact h.2

/-! ### The entry rows of the November `Q` divided by `2^s` -/

/-- **The slots of the entry rows of a node with a passed guard are at most `2^55`** in
absolute value, at a node `u / v` with `v > 0`. -/
theorem abs_entryRowCoeff_le {u v : ℕ} (hv : 0 < v) (hok : entryRowsOk u v = true) (e : Fin 6)
    {x : ℕ} (hx : x < 601) : |entryRowCoeff u v e x| ≤ 2 ^ 55 := by
  have hER := entryRowsAt_compensation (u := u) (v := v) hv
  unfold entryRowsOk at hok
  have hG : zGuard 128 601 56 (zPack 128 601 (entryRowCoeff u v e)) = true := by
    rw [← hER.q_eq e]
    exact zGuard_get_of_and (x := nodeEntryRows u v) hok e
  exact abs_le_of_zGuard (hER.q_fits e) hG hx

/-- **The coefficients of the six entry rows of the November `Q` at a node, divided by `2^s`**:
the slot `x` of the entry `e` is `oddShift s` of the slot of the entry row, an integer strictly
within one unit of the slot over `2^s`. -/
def scaledEntryCoeff (s u v : ℕ) (e : Fin 6) (x : ℕ) : ℤ := oddShift s (entryRowCoeff u v e x)

/-- At a scale `s ≥ 1` every row of `scaledEntryRows s u v` is `scaledEntryRow s` of the row of
the node. -/
theorem scaledEntryRows_get_of_pos {s : ℕ} (hs : 1 ≤ s) (u v : ℕ) (e : Fin 6) :
    (scaledEntryRows s u v).get e = scaledEntryRow s ((nodeEntryRows u v).get e) := by
  have hb : Nat.beq s 0 = false := by
    cases s with
    | zero => exact absurd hs (by norm_num)
    | succ n => rfl
  unfold scaledEntryRows
  rw [hb, Bool.cond_false]
  exact Six.get_mapRows (scaledEntryRow s) (nodeEntryRows u v) e

/-- **A packed row of `601` slots divided by `2^s`.** For `s ≤ 126` and slots with
`|c q| + 2^s < 2^127`, `scaledEntryRow s` of the packed row of `c` is the packed row of the
slots `oddShift s (c q)`. -/
theorem scaledEntryRow_zPack {s : ℕ} (hs : s ≤ 126) {c : ℕ → ℤ}
    (h : ∀ q < 601, |c q| + 2 ^ s < 2 ^ 127) :
    scaledEntryRow s (zPack 128 601 c) = zPack 128 601 fun q ↦ oddShift s (c q) := by
  unfold scaledEntryRow
  exact zRound_sub_zRound_neg (W := 128) (n := 601) (s := s) (c := c) (by omega) h

/-- **The rows of `scaledEntryRows s u v` are the packed rows of `scaledEntryCoeff s u v`**, at
a node `u / v` with `v > 0` and a passed guard of the unscaled rows, for `1 ≤ s ≤ 126`. -/
theorem scaledEntryRows_get {u v s : ℕ} (hv : 0 < v) (hok : entryRowsOk u v = true) (hs : 1 ≤ s)
    (hs' : s ≤ 126) (e : Fin 6) :
    (scaledEntryRows s u v).get e = zPack 128 601 (scaledEntryCoeff s u v e) := by
  have hER := entryRowsAt_compensation (u := u) (v := v) hv
  have hsize : ∀ q < 601, |entryRowCoeff u v e q| + 2 ^ s < 2 ^ 127 := fun q hq ↦ by
    have h1 := abs_entryRowCoeff_le hv hok e hq
    have h2 : (2 : ℤ) ^ s ≤ 2 ^ 126 := pow_le_pow_right₀ (by norm_num) hs'
    have h3 : (2 : ℤ) ^ 55 + 2 ^ 126 < 2 ^ 127 := by norm_num
    linarith
  rw [scaledEntryRows_get_of_pos hs u v e, hER.q_eq e]
  exact scaledEntryRow_zPack hs' hsize

/-- **The inputs of the kernel of a block at a scale `s ≥ 1`**, at a node `u / v` with `v > 0`
and a passed guard of the unscaled rows, for `s ≤ 126`: the divided entry rows with their
coefficients `scaledEntryCoeff s u v`, the odd sector data, level 8's moment row and the
reduced node rows of the odd modes. -/
theorem nodeInputs_scaledEntryRows {u v s : ℕ} (hv : 0 < v) (hok : entryRowsOk u v = true)
    (hs : 1 ≤ s) (hs' : s ≤ 126) :
    NodeInputs oddPsiData 1260 (scaledEntryRows s u v) gramMomentZ
      (oddRadialValueAt 0 u v % 2 ^ (80 * 1260)) (oddRadialValueAt 1 u v % 2 ^ (80 * 1260))
      (oddRows.cwOf oddPsiNum 25 25) angA0Of angA1Of (scaledEntryCoeff s u v) momentFixed48 := by
  have hER := entryRowsAt_compensation (u := u) (v := v) hv
  have hfit : ∀ e, ZFits 128 601 (scaledEntryCoeff s u v e) := fun e ↦
    zFits_of_abs_le (g := 55) (by norm_num) fun q hq ↦
      (abs_oddShift_le s (entryRowCoeff u v e q)).trans (abs_entryRowCoeff_le hv hok e hq)
  have hsupp : ∀ e x, 601 ≤ x → scaledEntryCoeff s u v e x = 0 := fun e x hx ↦ by
    unfold scaledEntryCoeff
    rw [hER.q_supp e x hx, oddShift_zero]
  exact oddPsiNodeInputs (row0 := oddRadialValueAt 0 u v % 2 ^ (80 * 1260))
    (row1 := oddRadialValueAt 1 u v % 2 ^ (80 * 1260)) (Nat.mod_lt _ (by positivity))
    (Nat.mod_lt _ (by positivity)) (scaledEntryRows_get hv hok hs hs') hfit hsupp gramMomentZ_eq
    abs_momentFixed48_le

/-- The coefficients of the divided entry rows at a node `u / v`, `v > 0`, are symmetric for the
cosine entries and antisymmetric for the sine entries, for every scale. -/
theorem isTwoSided_scaledEntryCoeff {u v : ℕ} (hv : 0 < v) (s : ℕ) (e : Fin 6) :
    IsTwoSided 300 (entryKind e) fun x ↦ (scaledEntryCoeff s u v e x : ℝ) :=
  isTwoSided_oddShift s (isTwoSided_entryRowCoeff hv e)

/-- **The angular sums of the divided entry rows.** At a node `u / v`, `v > 0`, for every scale
`s`, entry `e` and angle `θ`, the angular sum of the row `scaledEntryCoeff s u v e` is within
`qRowsError / 2^s + 601 / 2^52` of twice `2^(-s)` times the entry of `compensation`: the error
of the entry rows over `2^s`, and less than one unit of `2^(-52)` on each of the `601`
slots. -/
theorem abs_entrySum_scaledEntryCoeff_sub_le {u v : ℕ} (hv : 0 < v) (s : ℕ) (e : Fin 6)
    (θ : ℝ) :
    |entrySum entryKind (scaledEntryCoeff s u v) e θ -
        2 * ((2 ^ s)⁻¹ * compensation.normalizedEntry e (u * π / (2 * v)) θ)| ≤
      qRowsError / 2 ^ s + 601 / 2 ^ 52 := by
  have h0 := abs_entrySum_entryRowCoeff_sub_le (u := u) hv e θ
  have hP : (0 : ℝ) < 2 ^ s := by positivity
  have h1 : |entrySum entryKind (scaledEntryCoeff s u v) e θ -
      (2 ^ s)⁻¹ * entrySum entryKind (entryRowCoeff u v) e θ| ≤
      ((2 * 300 + 1 : ℕ) : ℝ) * (1 / 2 ^ 52) :=
    abs_trigSum_sub_mul_trigSum_le 300 (a := entryReal (scaledEntryCoeff s u v) e)
      (b := entryReal (entryRowCoeff u v) e) (c := (2 ^ s)⁻¹) (δ := 1 / 2 ^ 52) (entryKind e) θ
      fun q _ ↦ by
        have hlt := abs_oddShift_sub_lt s (entryRowCoeff u v e q)
        have e1 : entryReal (scaledEntryCoeff s u v) e q -
            (2 ^ s)⁻¹ * entryReal (entryRowCoeff u v) e q =
            ((oddShift s (entryRowCoeff u v e q) : ℝ) - (entryRowCoeff u v e q : ℝ) / 2 ^ s) /
              2 ^ 52 := by
          unfold entryReal scaledEntryCoeff
          ring
        rw [e1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 52)]
        exact div_le_div_of_nonneg_right hlt.le (by positivity)
  have h2 : |(2 ^ s)⁻¹ * entrySum entryKind (entryRowCoeff u v) e θ -
      2 * ((2 ^ s)⁻¹ * compensation.normalizedEntry e (u * π / (2 * v)) θ)| ≤
      qRowsError / 2 ^ s := by
    have e2 : (2 ^ s)⁻¹ * entrySum entryKind (entryRowCoeff u v) e θ -
        2 * ((2 ^ s)⁻¹ * compensation.normalizedEntry e (u * π / (2 * v)) θ) =
        (entrySum entryKind (entryRowCoeff u v) e θ -
          2 * compensation.normalizedEntry e (u * π / (2 * v)) θ) / 2 ^ s := by
      ring
    rw [e2, abs_div, abs_of_pos hP]
    exact div_le_div_of_nonneg_right h0 hP.le
  have h3 : ((2 * 300 + 1 : ℕ) : ℝ) * (1 / 2 ^ 52) = 601 / 2 ^ 52 := by norm_num
  rw [h3] at h1
  have h4 := abs_sub_le (entrySum entryKind (scaledEntryCoeff s u v) e θ)
    ((2 ^ s)⁻¹ * entrySum entryKind (entryRowCoeff u v) e θ)
    (2 * ((2 ^ s)⁻¹ * compensation.normalizedEntry e (u * π / (2 * v)) θ))
  linarith

/-! ### The kernel of a block at a scale `s ≥ 1` -/

/-- **The kernel of a block of residual columns at a node, at a scale `s ≥ 1`.** Let
`r = 32 u / v` with `0 < u ≤ v`, let `1 ≤ s ≤ 126`, let the guard `entryRowsOk u v` of the
unscaled entry rows pass, and let `g < 5` be a block. For every column `a < 25` let the rows of
its stored table be the packed rows of a table `tc a` on the window `399`, whose field is
within `εt a` of a continuous exact table `ta a` bounded by `τ a`, and let `ta a` be minus
`2^(-s)` times the frame components of a field `T a` on the meridian of the node. If the flag
of `blockOut u v s tabs g` is `1`, then for two entries `a ≤ b < 30` the value `K_ab` of the
pair is within `RE + √6 (ρ_b √(K_aa + RE) + ρ_a √(K_bb + RE)) + 6 ρ_a ρ_b` of
`(2^(-s))² 2π ∫₀^π ⟨X_a, X_b⟩(point r θ 0) sin θ dθ`, and `K_aa + RE`, `K_bb + RE` are
nonnegative, with `X_k = blockField T g k`, `RE = sectorQRE 4` and
`ρ_k = blockRho (qRowsError / 2^s + 601 / 2^52) εt τ k`. It is `blockOut_cs` at `σ = 2^(-s)`
with the certificate of the divided entry rows. -/
theorem blockOut_scaled_cs {u v : ℕ} (hu : 0 < u) (huv : u ≤ v) {s : ℕ} (hs : 1 ≤ s)
    (hs' : s ≤ 126) (hok : entryRowsOk u v = true) {tabs : ℕ → ℕ} {g : ℕ} (hg : g < 5)
    {T : Fin 25 → ℝ^3 → ℝ^3} {tc : ℕ → Fin 3 → Bool → ℕ → ℤ} {ta : ℕ → Fin 3 → ℝ → ℝ}
    {εt τ : ℕ → ℝ}
    (hget : ∀ a < 25, ∀ i τ',
      (storedTable (tabs (a / 5)) (a % 5)).get i τ' = zPack 128 799 (tc a i τ'))
    (hwide : ∀ a < 25, IsWideTable (tc a))
    (hnear : ∀ a < 25, WideTableNear (tc a) (ta a) (εt a) (τ a))
    (hfield : ∀ (a : Fin 25) (i : Fin 3), ∀ θ ∈ Set.Ioo (0 : ℝ) π,
      ta a i θ = -(2 ^ s)⁻¹ * ⟪frame θ 0 i, T a (point (32 * u / v) θ 0)⟫)
    (hflag : slot 128 930 (blockOut u v s tabs g) = 1) {a b : ℕ} (hab : a ≤ b) (hb : b < 30) :
    |tabPairValue 30 (blockOut u v s tabs g) a b -
        ((2 : ℝ) ^ s)⁻¹ ^ 2 * (2 * π * ∫ θ in (0 : ℝ)..π,
          ⟪blockField T g a (point (32 * u / v) θ 0),
            blockField T g b (point (32 * u / v) θ 0)⟫ * sin θ)| ≤
      sectorQRE 4 + √6 * (blockRho (qRowsError / 2 ^ s + 601 / 2 ^ 52) εt τ b *
          √(tabPairValue 30 (blockOut u v s tabs g) a a + sectorQRE 4) +
        blockRho (qRowsError / 2 ^ s + 601 / 2 ^ 52) εt τ a *
          √(tabPairValue 30 (blockOut u v s tabs g) b b + sectorQRE 4)) +
        6 * blockRho (qRowsError / 2 ^ s + 601 / 2 ^ 52) εt τ a *
          blockRho (qRowsError / 2 ^ s + 601 / 2 ^ 52) εt τ b ∧
    0 ≤ tabPairValue 30 (blockOut u v s tabs g) a a + sectorQRE 4 ∧
    0 ≤ tabPairValue 30 (blockOut u v s tabs g) b b + sectorQRE 4 := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  exact blockOut_cs hu huv (nodeInputs_scaledEntryRows hv hok hs hs')
    (isTwoSided_scaledEntryCoeff hv s) (σ := (2 ^ s)⁻¹)
    (εQ := qRowsError / 2 ^ s + 601 / 2 ^ 52)
    (fun e θ _ ↦ abs_entrySum_scaledEntryCoeff_sub_le hv s e θ) hg (T := T) hget hwide hnear
    hfield hflag hab hb

/-- **The value of a pair of a block from the cap of the rows, at a scale `s ≥ 1`.** At a node
`u / v` with `v > 0` and a passed guard of the unscaled entry rows, for `1 ≤ s ≤ 126`: if for
every column `a < 25` the rows of its stored table are the packed rows of a table on the window
`399` and the flag of `blockOut u v s tabs g`, `g < 5`, is `1`, then for two entries
`a ≤ b < 30` the value of the pair is at most `6 · 4² + sectorQRE 4` in absolute value. It is
`abs_blockPairValue_le` with the certificate of the divided entry rows. -/
theorem abs_blockPairValue_scaled_le {u v s : ℕ} (hv : 0 < v) (hs : 1 ≤ s) (hs' : s ≤ 126)
    (hok : entryRowsOk u v = true) {tabs : ℕ → ℕ} {g : ℕ} (hg : g < 5)
    {tc : ℕ → Fin 3 → Bool → ℕ → ℤ}
    (hget : ∀ a < 25, ∀ i τ',
      (storedTable (tabs (a / 5)) (a % 5)).get i τ' = zPack 128 799 (tc a i τ'))
    (hwide : ∀ a < 25, IsWideTable (tc a))
    (hflag : slot 128 930 (blockOut u v s tabs g) = 1) {a b : ℕ} (hab : a ≤ b) (hb : b < 30) :
    |tabPairValue 30 (blockOut u v s tabs g) a b| ≤ 6 * 4 ^ 2 + sectorQRE 4 :=
  abs_blockPairValue_le (nodeInputs_scaledEntryRows hv hok hs hs')
    (isTwoSided_scaledEntryCoeff hv s) hg hget hwide hflag hab hb

end NavierStokes.Nonuniqueness.Exact.OddBall
