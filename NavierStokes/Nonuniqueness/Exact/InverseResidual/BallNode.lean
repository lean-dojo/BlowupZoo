/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.TableRowSound
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.BallPrograms
public import NavierStokes.Nonuniqueness.Exact.Forcing.EvenQNode
public import NavierStokes.Nonuniqueness.Exact.Forcing.PairBound
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualTable.WideCheck
public import NavierStokes.Nonuniqueness.Ball.QGram.TableRule

/-!
# The kernel of the fields `Q ψ̄_a + P_a` at a node: what its output means

## Motivation

`inverseBallOut p i` is the output of the node kernel of the forcing rows for the `18` even
eigenfunctions of the November data, with the rows of the fields `-P_a` of the stored table of
the inverse residuals as its tables. For the certificate of (4.77) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43): which integral is the value of a pair, and how far is it?

## The idea

The node theorem of the kernel, `Forcing.nodeOut_cs`, holds for any tables whose rows are packed
coefficient functions that fit their slots, vanish past the slot `600`, are symmetric or
antisymmetric about the slot `300`, and whose trigonometric sums are close to a bounded exact
function. `TableRowSound.lean` proves all of this for the rows of a stored table of any valid
layout, with the exact function `nodeTableExact`, the angular series of the frame component of
the field of the table at the node, the error `150 / 2 ^ 47` and the bound from the test of the
coefficient sums. With the opposite sign of the rows the exact function is minus the frame
component of `P_a`, so the target of the kernel is `√(2π)` times the frame component of
`Q ψ̄_a + P_a`, and the value of a pair is near `2π ∫₀^π ⟨Q ψ̄_a + P_a, Q ψ̄_b + P_b⟩ sin θ dθ` at
the radius of the node. The rest is the node theorem of the fields `Q ψ̄_a` with zero tables,
`evenQ_node_cs`, word for word.

## Main results

* `inverseTableLayout_valid` (one example): the layout of the stored table is valid. Its wide
  rows are the spread narrow rows by the kernel check `inverseTableWide_eq`.
* `inverseTable a`, `velocityParity_inverseTable` (one example): the tables of the fields
  `P_a = tableField 22 (inverseTable a)` of `November.even_residual_le_of_tables`.
* `inverseBallRows_get`, `zFits_inverseBallTc`, `inverseBallTc_eq_zero_of_le`,
  `abs_inverseBallTc_sub_reflect_le`, `abs_tableTrig_inverseBallTc_sub_le`,
  `abs_nodeTableExact_inverse_le` (one example, all nodes of the rule): the hypotheses of the
  node theorem on the tables.
* `inverseBall_node_cs` (one example, all nodes with flag `1` and a passed table test): the
  value of a pair against the pairing of the targets `inverseBallTarget`.
* `inverseBallTarget_eq` (one example): the target is `√(2π)` times the frame component of
  `Q ψ̄_a + P_a` when the rows of `Q ψ̄_a` are written with the frame of the eigenfunction.
* `abs_pairValue_inverseBall_le` (one example): `|K_ab| ≤ 6 ω² + rE` at every node with flag
  `1`, the bound `T` of the values that the rounding of the node weights needs.

## Relations

`Forcing.nodeOut_cs`, `Forcing.abs_pairValue_le_of_flag`; the facts on the entry rows and the
field rows are those of `evenQ_node_cs` (`Forcing/EvenQNode.lean`); the table facts are
`nodeTableRows_get`, `abs_nodeTableRowCoef_le`, `tableRowCoef_reflect`,
`abs_tableTrig_sub_nodeTableExact_le`, `abs_nodeTableExact_le`, `nodeTableExact_eq_inner`
(`TableRowSound.lean`); the kernel check `inverseTableWide_eq`
(`ExactCert/InverseResidualTable/WideCheck.lean`). Level 8's twin is `evenTab_node_sub_le` of
`Ball/QGram/EvenTableAssembly.lean`.

## What stays open

The constants are those of the caps of `inverseBallOut` (`ω = 1 / 32` for the rows, `16` for the
table sums); if the caps change, `inverseBallRho`, `inverseBallRE` change with them. The radial
rule (the sum over the nodes against `∫` over the ball, with the remainder from derivative
bounds of the radial function of `⟨Q ψ̄_a + P_a, Q ψ̄_b + P_b⟩`) is not here.
-/

@[expose] public noncomputable section

open Real Finset CAS.Numerics
open PDE.Fluid.Stokes.Ball PDE.CoordinateSystems.Spherical
open PDE.Analysis (TrigPoly2)
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.FiniteRank (ballWeight tableField intermediateTable
  VelocityParity velocityParity_intermediateTable)
open scoped RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.November

/-! ### The stored table -/

set_option exponentiation.threshold 300 in
/-- The layout `⟨18, 34, 40⟩` of the stored table of the inverse residuals is valid. -/
theorem inverseTableLayout_valid : inverseTableLayout.Valid := by
  -- seven numeric facts with powers up to `2 ^ 274`
  constructor <;>
    norm_num [inverseTableLayout, TableLayout.slots, TableLayout.wideWidth, TableLayout.shift,
      TableLayout.prodWidth, Nat.add_eq, Nat.mul_eq]

/-- **The table of the field `P_a`.** The trigonometric table with the stored coefficients of
the field `a`, read at the degrees of the operator part of the residuals. The field of the
certificate is `P_a = tableField 22 (inverseTable a)`. -/
def inverseTable (a : ℕ) (k : Fin 3) :
    TrigPoly2 (2 * 700 + 2 * 300 + 6) (2 * 350 + 2 * 150 + 1) ℝ :=
  (intermediateTable (tableCoeffs inverseTableLayout inverseTableRow a) k).resize

/-- The tables of `P_a` have the parities of the velocity tables. -/
theorem velocityParity_inverseTable (a : ℕ) : VelocityParity (inverseTable a) :=
  velocityParity_intermediateTable _ (by norm_num) (by norm_num)

/-! ### The nodes -/

/-- At every node of the rule with `40` panels the numerator and the denominator of the radius
are positive and `v ≤ 2 ^ 20 u`. -/
theorem gramNode_bounds {p : ℕ} (hp : p < 40) (i : Fin 32) :
    0 < gramNodeU p i ∧ 0 < gramNodeV 40 i ∧ gramNodeV 40 i ≤ 2 ^ 20 * gramNodeU p i := by
  obtain ⟨hu, huv⟩ := gramNodeU_bounds p hp i i.isLt
  obtain ⟨-, hv, -⟩ := gramNode_spec (P := 40) hp i
  exact ⟨hu, hv, huv.trans (Nat.mul_le_mul_right _ (by norm_num))⟩

/-! ### The table rows of `-P_a` -/

/-- The coefficient functions of the table rows of `-P_a` at the node `r = 32 u / v`. -/
def inverseBallTc (u v a : ℕ) (i : Fin 3) (τ : Bool) (q : ℕ) : ℤ :=
  -tableRowCoef (nodeCoefList inverseTableLayout inverseTableWideRow u v) a i τ q

/-- The table rows of the kernel are the packed rows of `inverseBallTc`. -/
theorem inverseBallRows_get (u v a : ℕ) (i : Fin 3) (τ : Bool) :
    (inverseBallRows u v a).get i τ = zPack 128 601 (inverseBallTc u v a i τ) :=
  mapRows_neg_get _ i τ (nodeTableRows_get inverseTableLayout inverseTableWideRow u v a i τ)

/-- The rows fit in signed slots of `128` bits. -/
theorem zFits_inverseBallTc {u v : ℕ} (hv : 0 < v) (huv : v ≤ 2 ^ 20 * u) (a : ℕ) (i : Fin 3)
    (τ : Bool) : ZFits 128 601 (inverseBallTc u v a i τ) :=
  zFits_of_abs_le (g := 103) (by norm_num) fun q _ ↦ by
    rw [inverseBallTc, abs_neg]
    exact (abs_nodeTableRowCoef_le inverseTableLayout_valid inverseTableWideRow hv huv a i τ
      q).trans (by norm_num)

/-- The rows vanish from the slot `601`. -/
theorem inverseBallTc_eq_zero_of_le (u v a : ℕ) (i : Fin 3) (τ : Bool) {q : ℕ}
    (hq : 601 ≤ q) : inverseBallTc u v a i τ q = 0 := by
  rw [inverseBallTc, tableRowCoef_eq_zero_of_le _ a i τ hq, neg_zero]

/-- The reflection hypothesis of the node kernel for the rows, with the defect `0`. -/
theorem abs_inverseBallTc_sub_reflect_le (u v a : ℕ) (i : Fin 3) (τ : Bool) {q : ℕ}
    (hq : q < 601) :
    |(inverseBallTc u v a i τ q : ℝ) - (if τ then -(inverseBallTc u v a i τ (600 - q) : ℝ)
      else (inverseBallTc u v a i τ (600 - q) : ℝ))| ≤ 0 := by
  unfold inverseBallTc
  rw [tableRowCoef_reflect _ a i τ hq]
  cases τ <;> simp

/-- **The trigonometric sums of the rows against minus the exact series of `P_a`**: within
`150 / 2 ^ 47` at every angle, at every node with `v ≤ 2 ^ 20 u`. -/
theorem abs_tableTrig_inverseBallTc_sub_le {u v : ℕ} (hv : 0 < v) (huv : v ≤ 2 ^ 20 * u)
    (a : Fin 18) (i : Fin 3) (θ : ℝ) :
    |tableTrig (inverseBallTc u v a) i θ -
        -nodeTableExact inverseTableLayout inverseTableRow u v a i θ| ≤ 150 / 2 ^ 47 := by
  have h := abs_tableTrig_sub_nodeTableExact_le inverseTableLayout_valid
    (fun k _ hm ↦ inverseTableWide_eq k hm) hv huv (a := (a : ℕ)) a.isLt i θ
  have e : tableTrig (inverseBallTc u v a) i θ =
      -tableTrig (tableRowCoef (nodeCoefList inverseTableLayout inverseTableWideRow u v) a)
        i θ :=
    tableTrig_neg (tableRowCoef (nodeCoefList inverseTableLayout inverseTableWideRow u v) a)
      i θ
  rw [e, ← neg_sub', abs_neg]
  exact h

/-- **The exact series of `P_a` at a node is at most `16`** when the test of the table sums
passes at the node. -/
theorem abs_nodeTableExact_inverse_le {p : ℕ} (hp : p < 40) (i : Fin 32)
    (habs : inverseBallAbsOk p i = true) (a : Fin 18) (k : Fin 3) (θ : ℝ) :
    |nodeTableExact inverseTableLayout inverseTableRow (gramNodeU p i) (gramNodeV 40 i) a k
      θ| ≤ 16 := by
  obtain ⟨-, hv, huv⟩ := gramNode_bounds hp i
  have h := abs_nodeTableExact_le inverseTableLayout_valid
    (fun k _ hm ↦ inverseTableWide_eq k hm) hv huv (a := (a : ℕ)) a.isLt k θ
  have hcap : tableAbsOf inverseTableLayout (tableCoefRows inverseTableLayout
      (inverseTableWideRow k) (gramNodeU p i) (gramNodeV 40 i))
      (ballWeight (gramNodeU p i) (gramNodeV 40 i)) a ≤ 2 ^ 51 := by
    unfold inverseBallAbsOk nodeTableAbsOk tableAbsOk at habs
    have h1 := natAll_eq_true.mp habs (a : ℕ) a.isLt
    simp only [Bool.and_eq_true, Nat.ble_eq] at h1
    -- the three components of the test, as in level 8's `evenTab_node_sub_le`
    fin_cases k
    · exact h1.1.1
    · exact h1.1.2
    · exact h1.2
  calc _ ≤ (tableAbsOf inverseTableLayout (tableCoefRows inverseTableLayout
        (inverseTableWideRow k) (gramNodeU p i) (gramNodeV 40 i))
        (ballWeight (gramNodeU p i) (gramNodeV 40 i)) a : ℝ) / 2 ^ 47 := h
    _ ≤ (2 ^ 51 : ℝ) / 2 ^ 47 :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcap) (by positivity)
    _ = 16 := by norm_num

/-! ### The node -/

/-- The pointwise error of the rows of a field `Q ψ̄_a + P_a` at a node: `evenQRho` with the
error `150 / 2 ^ 47` of the table rows and the bound `16` of the table. -/
def inverseBallRho : ℝ := tableRowErr qRowsError evenRowError (150 / 2 ^ 47) (1 / 2) 12 16

/-- The rounding of the pairings of the kernel of the fields `Q ψ̄_a + P_a`: rows with sums of
absolute values at most `1 / 32`, field rows within `37` units of their reflections, table rows
equal to their reflections. -/
def inverseBallRE : ℝ := tableRoundErr (1 / 32) (1 / 32) (1 + 3 * 1 * 12 + 642 * 0)

/-- The pointwise error of the rows is nonnegative. -/
theorem inverseBallRho_nonneg : 0 ≤ inverseBallRho := by
  have h1 := qRowsError_nonneg
  have h2 := evenRowError_nonneg
  have h3 := Real.sqrt_nonneg (2 * π)
  unfold inverseBallRho tableRowErr
  positivity

/-- The rounding of the pairings is nonnegative. -/
theorem inverseBallRE_nonneg : 0 ≤ inverseBallRE := by
  unfold inverseBallRE tableRoundErr
  positivity

/-- **The target of the kernel at a node.** Component `k` at the polar angle `θ`:
`√(2π) (∑_j E_kj ψ̄_j - (-P)_k)` at the radius `32 u / v`, with `E` the entries of the November
`Q`, `ψ̄` the frame components of the eigenfunction `a` and `P_k` the exact angular series of
the table. -/
def inverseBallTarget (u v : ℕ) (a : Fin 18) : Fin 3 → ℝ → ℝ :=
  tableTarget (fun s θ ↦ compensation.normalizedEntry s (u * π / (2 * v)) θ) (1 / √(2 / π))
    (fun θ I ↦ evenRows.frame evenCoeff a (32 * u / v) θ I)
    (fun k θ ↦ -nodeTableExact inverseTableLayout inverseTableRow u v a k θ)

/-- **The target is `√(2π)` times the rows of `Q ψ̄_a` plus the frame component of `P_a`.** At
the point of radius `32 u / v` and polar angle `θ ∈ (0, π)`. -/
theorem inverseBallTarget_eq {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (a : Fin 18) (k : Fin 3)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π) :
    inverseBallTarget u v a k θ =
      √(2 * π) * (∑ j, compensation.normalizedEntry (compensationSlot k j) (u * π / (2 * v)) θ *
          evenRows.frame evenCoeff a (32 * u / v) θ j +
        ⟪frame θ 0 k, tableField 22 (inverseTable a) (point (32 * u / v) θ 0)⟫) := by
  have hc : 2 * (1 / √(2 / π)) = √(2 * π) := by
    have hπ := pi_pos
    have hs : (0 : ℝ) < √(2 / π) := Real.sqrt_pos.mpr (by positivity)
    -- the product of the two roots, as in level 8's `sqrt_two_pi_eq_psiScale`
    have h : √(2 * π) * √(2 / π) = 2 := by
      rw [← Real.sqrt_mul (by positivity), show 2 * π * (2 / π) = 2 ^ 2 by field_simp,
        Real.sqrt_sq (by norm_num)]
    rw [mul_one_div, div_eq_iff hs.ne']
    exact h.symm
  have hP := nodeTableExact_eq_inner inverseTableLayout inverseTableRow hu hv (a : ℕ) k
    (Dβ := 2 * 700 + 2 * 300 + 6) (Dθ := 2 * 350 + 2 * 150 + 1) (by norm_num) (by norm_num) hθ
  have hI : tableField 22 (inverseTable (a : ℕ)) = tableField 22 (fun k ↦
      ((intermediateTable (tableCoeffs inverseTableLayout inverseTableRow (a : ℕ)) k).resize :
        TrigPoly2 (2 * 700 + 2 * 300 + 6) (2 * 350 + 2 * 150 + 1) ℝ)) := rfl
  unfold inverseBallTarget tableTarget
  beta_reduce
  rw [hc, hP, hI]
  ring

/-- **The kernel of the fields `Q ψ̄_a + P_a` at a node of the rule.** At node `i` of panel `p`
of the rule with `40` panels, if the flag of `inverseBallOut p i` is `1` and the test
`inverseBallAbsOk p i` of the table sums passes, then for `a ≤ b` the value `K_ab` of the pair
is within
`inverseBallRE + √6 inverseBallRho (√(K_aa + inverseBallRE) + √(K_bb + inverseBallRE)) +
6 inverseBallRho²` of the pairing `∫₀^π ∑_k X^a_k X^b_k sin θ dθ` of the targets
`X^c = inverseBallTarget u v c` at the radius of the node, and `K_aa + inverseBallRE`,
`K_bb + inverseBallRE` are nonnegative. -/
theorem inverseBall_node_cs {p : ℕ} (hp : p < 40) (i : Fin 32)
    (hflag : slot 128 (18 * (18 + 1)) (inverseBallOut p i) = 1)
    (habs : inverseBallAbsOk p i = true) {a b : Fin 18} (hab : a ≤ b) :
    |tabPairValue 18 (inverseBallOut p i) a b -
        sinForm (inverseBallTarget (gramNodeU p i) (gramNodeV 40 i) a)
          (inverseBallTarget (gramNodeU p i) (gramNodeV 40 i) b)| ≤
      inverseBallRE + √6 * (inverseBallRho *
          √(tabPairValue 18 (inverseBallOut p i) a a + inverseBallRE) +
        inverseBallRho * √(tabPairValue 18 (inverseBallOut p i) b b + inverseBallRE)) +
        6 * inverseBallRho * inverseBallRho ∧
    0 ≤ tabPairValue 18 (inverseBallOut p i) a a + inverseBallRE ∧
    0 ≤ tabPairValue 18 (inverseBallOut p i) b b + inverseBallRE := by
  obtain ⟨-, hv, huv20⟩ := gramNode_bounds hp i
  obtain ⟨-, -, huv⟩ := gramNode_spec (P := 40) hp i
  have hER := entryRowsAt_compensation (u := gramNodeU p i) (v := gramNodeV 40 i) hv
  have hin := evenPsiNodeInputs
    (row0 := evenRadialValueAt 0 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1257))
    (row1 := evenRadialValueAt 1 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1257))
    (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity)) hER.q_eq hER.q_fits
    hER.q_supp gramMomentZ_eq abs_momentFixed48_le
  have hQ : ∀ s, IsTwoSided 300 (entryKind s)
      fun x ↦ (entryRowCoeff (gramNodeU p i) (gramNodeV 40 i) s x : ℝ) := fun s ↦ by
    have h := hER.twoSided s
    rw [compensation_isSin] at h
    exact h
  have hE : ∀ s, ∀ θ ∈ Set.Icc 0 π,
      |entrySum entryKind (entryRowCoeff (gramNodeU p i) (gramNodeV 40 i)) s θ -
        2 * compensation.normalizedEntry s (gramNodeU p i * π / (2 * gramNodeV 40 i)) θ| ≤
      qRowsError := fun s θ _ ↦ by
    have h := hER.abs_sub_le s θ
    rw [compensation_isSin] at h
    exact h
  have hf : ∀ (c : Fin 18) (I : Fin 3), ∀ θ ∈ Set.Icc 0 π,
      |fieldTrig (psiModel evenPsiData
            (evenRadialValueAt 0 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1257))
            (evenRadialValueAt 1 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1257))
            (evenRows.cwOf evenPsiNum 20 18) angA0Of angA1Of c) I θ -
          1 / √(2 / π) *
            evenRows.frame evenCoeff c (32 * gramNodeU p i / gramNodeV 40 i) θ I| ≤
        evenRowError := fun c I θ _ ↦ by
    have h := abs_fieldTrig_evenPsi_sub_le hv huv c I θ
    unfold evenPsiModel at h
    exact h
  have hEc : ∀ s, Continuous fun θ ↦
      compensation.normalizedEntry s (gramNodeU p i * π / (2 * gramNodeV 40 i)) θ := fun s ↦
    compensation.continuous_normalizedEntry_right s _
  have hfc : ∀ (c : Fin 18) (I : Fin 3), Continuous fun θ ↦
      evenRows.frame evenCoeff c (32 * gramNodeU p i / gramNodeV 40 i) θ I := fun c I ↦
    evenRows.continuous_frame evenCoeff c _ I
  have hflag' : slot 128 (evenPsiData.nFields * (evenPsiData.nFields + 1))
      (forcingNodeOut entryKind evenPsiData
        (nodeEntryRows (gramNodeU p i) (gramNodeV 40 i)) gramMomentZ
        (evenRadialValueAt 0 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1257))
        (evenRadialValueAt 1 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1257))
        (inverseBallRows (gramNodeU p i) (gramNodeV 40 i)) (2 ^ 55) (12 * 2 ^ 52) (2 ^ 51)) =
      1 := by
    rw [evenPsiData_nFields]
    unfold inverseBallOut at hflag
    exact hflag
  have key : ∀ {c d : Fin 18}, c ≤ d →
      |tabPairValue 18 (inverseBallOut p i) c d -
          sinForm (inverseBallTarget (gramNodeU p i) (gramNodeV 40 i) c)
            (inverseBallTarget (gramNodeU p i) (gramNodeV 40 i) d)| ≤
        inverseBallRE + √6 * (inverseBallRho *
            √(tabPairValue 18 (inverseBallOut p i) c c + inverseBallRE) +
          inverseBallRho * √(tabPairValue 18 (inverseBallOut p i) d d + inverseBallRE)) +
            6 * inverseBallRho * inverseBallRho ∧
      0 ≤ tabPairValue 18 (inverseBallOut p i) c c + inverseBallRE := by
    intro c d hcd
    have h := nodeOut_cs (tab := inverseBallRows (gramNodeU p i) (gramNodeV 40 i))
      (tcOf := inverseBallTc (gramNodeU p i) (gramNodeV 40 i)) (α := 1 / 2) (γ := 12)
      (ω := 1 / 32)
      hin (fun k _ ↦ abs_momentFixed48_sub_le k) hQ
      (fun a' k τ ↦ inverseBallRows_get _ _ a' k τ)
      (fun a' k τ ↦ zFits_inverseBallTc hv huv20 a' k τ)
      (fun a' k τ x hx ↦ inverseBallTc_eq_zero_of_le _ _ a' k τ hx)
      hflag' (by norm_num) (by norm_num) (by norm_num) (a := (c : ℕ)) (b := (d : ℕ)) hcd
      (by rw [evenPsiData_nFields]; exact d.isLt)
      (E := fun s θ ↦
        compensation.normalizedEntry s (gramNodeU p i * π / (2 * gramNodeV 40 i)) θ)
      (fa := fun θ I ↦
        evenRows.frame evenCoeff c (32 * gramNodeU p i / gramNodeV 40 i) θ I)
      (fb := fun θ I ↦
        evenRows.frame evenCoeff d (32 * gramNodeU p i / gramNodeV 40 i) θ I)
      (ta := fun k θ ↦ -nodeTableExact inverseTableLayout inverseTableRow (gramNodeU p i)
        (gramNodeV 40 i) c k θ)
      (tb := fun k θ ↦ -nodeTableExact inverseTableLayout inverseTableRow (gramNodeU p i)
        (gramNodeV 40 i) d k θ)
      (cψ := 1 / √(2 / π)) (εQ := qRowsError) (εψ := evenRowError) (εt := 150 / 2 ^ 47)
      (τ := 16) (Dp := 1) (Dt := 0) hEc (hfc c) (hfc d)
      (fun k ↦ (continuous_nodeTableExact _ _ _ _ c k).neg)
      (fun k ↦ (continuous_nodeTableExact _ _ _ _ d k).neg) hE (hf c) (hf d)
      (fun k θ _ ↦ abs_tableTrig_inverseBallTc_sub_le hv huv20 c k θ)
      (fun k θ _ ↦ abs_tableTrig_inverseBallTc_sub_le hv huv20 d k θ)
      (fun k θ _ ↦ by rw [abs_neg]; exact abs_nodeTableExact_inverse_le hp i habs c k θ)
      (fun k θ _ ↦ by rw [abs_neg]; exact abs_nodeTableExact_inverse_le hp i habs d k θ)
      (fun I x hx ↦ psiModel_reflect_le evenPsiData _ _ _ (c : ℕ) I hx)
      (fun I x hx ↦ psiModel_reflect_le evenPsiData _ _ _ (d : ℕ) I hx)
      (fun k τ' x hx ↦ abs_inverseBallTc_sub_reflect_le _ _ c k τ' hx)
      (fun k τ' x hx ↦ abs_inverseBallTc_sub_reflect_le _ _ d k τ' hx)
    -- the statement of `nodeOut_cs` has three `let`; `simp only` removes them and rewrites the
    -- number of fields
    simp only [evenPsiData_nFields] at h
    unfold inverseBallOut inverseBallRE inverseBallRho inverseBallTarget
    exact h
  exact ⟨(key hab).1, (key hab).2, (key (le_refl b)).2⟩

/-- **The values of the pairs are small.** At a node whose flag is `1`, for `a ≤ b`:
`|K_ab| ≤ 6 / 32² + inverseBallRE`, with the cap `ω = 1 / 32` of the rows. For another cap the
same proof gives `6 ω² + tableRoundErr ω ω 37`. -/
theorem abs_pairValue_inverseBall_le {p : ℕ} (hp : p < 40) (i : Fin 32)
    (hflag : slot 128 (18 * (18 + 1)) (inverseBallOut p i) = 1) {a b : Fin 18} (hab : a ≤ b) :
    |tabPairValue 18 (inverseBallOut p i) a b| ≤ 6 * (1 / 32 : ℝ) ^ 2 + inverseBallRE := by
  obtain ⟨-, hv, huv20⟩ := gramNode_bounds hp i
  have hER := entryRowsAt_compensation (u := gramNodeU p i) (v := gramNodeV 40 i) hv
  have hin := evenPsiNodeInputs
    (row0 := evenRadialValueAt 0 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1257))
    (row1 := evenRadialValueAt 1 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1257))
    (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity)) hER.q_eq hER.q_fits
    hER.q_supp gramMomentZ_eq abs_momentFixed48_le
  have hQ : ∀ s, IsTwoSided 300 (entryKind s)
      fun x ↦ (entryRowCoeff (gramNodeU p i) (gramNodeV 40 i) s x : ℝ) := fun s ↦ by
    have h := hER.twoSided s
    rw [compensation_isSin] at h
    exact h
  have hflag' : slot 128 (evenPsiData.nFields * (evenPsiData.nFields + 1))
      (forcingNodeOut entryKind evenPsiData
        (nodeEntryRows (gramNodeU p i) (gramNodeV 40 i)) gramMomentZ
        (evenRadialValueAt 0 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1257))
        (evenRadialValueAt 1 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1257))
        (inverseBallRows (gramNodeU p i) (gramNodeV 40 i)) (2 ^ 55) (12 * 2 ^ 52) (2 ^ 51)) =
      1 := by
    rw [evenPsiData_nFields]
    unfold inverseBallOut at hflag
    exact hflag
  have h := abs_pairValue_le_of_flag
    (tab := inverseBallRows (gramNodeU p i) (gramNodeV 40 i))
    (tcOf := inverseBallTc (gramNodeU p i) (gramNodeV 40 i)) (γ := 12) (ω := 1 / 32) (Dp := 1)
    (Dt := 0) hin (fun k _ ↦ abs_momentFixed48_sub_le k) hQ
    (fun a' k τ ↦ inverseBallRows_get _ _ a' k τ)
    (fun a' k τ ↦ zFits_inverseBallTc hv huv20 a' k τ)
    (fun a' k τ x hx ↦ inverseBallTc_eq_zero_of_le _ _ a' k τ hx)
    hflag' (by norm_num) (by norm_num) (a := (a : ℕ)) (b := (b : ℕ)) hab
    (by rw [evenPsiData_nFields]; exact b.isLt)
    (fun I x hx ↦ psiModel_reflect_le evenPsiData _ _ _ (b : ℕ) I hx)
    (fun k τ' x hx ↦ abs_inverseBallTc_sub_reflect_le _ _ b k τ' hx)
  rw [evenPsiData_nFields] at h
  unfold inverseBallOut inverseBallRE
  exact h

end NavierStokes.Nonuniqueness.Exact.November
