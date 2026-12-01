/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddBall.NodeBound
public import NavierStokes.Nonuniqueness.Exact.Forcing.CrossTarget
public import NavierStokes.Nonuniqueness.Exact.Forcing.EvenQNode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The kernel for a list of fields `T + Q ψ` at a node: what the slots of a pair hold

## Motivation

Several bounds of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) need pairings
on the ball of radius `32` of fields of the form `T + Q ψ`: a field `T` known through a table
plus the November `Q` applied to a combination `ψ` of ball modes. The node kernel for a list of
fields (`wideNodeOut`) computes, at a node `r = 32 u / v`, two slots for every pair of entries
of the list. What do the two slots say about the angular pairing of two such fields at the
radius of the node, for any list, any sector data and any scale of the fields?

## The idea

The node theorem of the kernel (`wideNodeOut_cs`) compares the value of a pair with the pairing
of two targets `X_i = 2 cψ ∑_j E_ij f_j - √(2π) t_i` against `sin θ`. Take the exact entries
`E = σ` times the entries of the November `Q` at the node, a field `ψ` whose frame components
on the meridian of the node are `f`, and an exact table `t` that is minus `σ` times the frame
components of a field `T`. The operator of `Q` acts on frame components by its matrix, and
`2 / √(2/π) = √(2π)`, so the target is `σ √(2π)` times the frame components of `T + Q ψ`. By
Parseval in the spherical frame the pairing of two targets is `σ² 2π` times the angular
integral of the pairing of the two fields. A field without modes is the case `ψ = 0`, `f = 0`;
a field without a table is the case `T = 0`, `t = 0`.

## Main results

* `IsWideTable`, `WideTableNear` (definitions; all coefficient rows, exact tables and bounds):
  what the node theorem asks of the table of an entry. `isWideTable_zero`,
  `wideTableNear_zero`: the zero table.
* `tableTarget_eq_inner` (scope: one example, the November `Q`; all nodes `0 < u ≤ v`, all `σ`,
  all fields `ψ`, `T` with frame components `f` and exact table `t` at a meridian point): the
  target is `σ √(2π)` times the frame component of `T + Q ψ`.
* `sinForm_tableTarget_eq` (the same scope, on the whole meridian): the pairing of two targets
  is `σ² 2π ∫₀^π ⟨T_a + Q ψ_a, T_b + Q ψ_b⟩ sin θ dθ`.
* `wideNodeOut_fields_cs` (one example, the November `Q`; all sector data with `NodeInputs` for
  level 8's moment row and angular rows, all lists of fields of the sector, all tables on the
  window `399`, all caps,
  all nodes `0 < u ≤ v`, all `σ`; the facts about the entry rows, the field rows, the tables
  and the flag are hypotheses): for two entries `a ≤ b` the value of the pair is within
  `rE + √6 (ρ_b √(K_aa + rE) + ρ_a √(K_bb + rE)) + 6 ρ_a ρ_b` of
  `σ² 2π ∫₀^π ⟨T_a + Q ψ_a, T_b + Q ψ_b⟩ sin θ dθ`.

## Relations

`wideNodeOut_cs` (`Exact/OddBall/NodeSound.lean`);
`Expansion.inner_frame_operator_sum_frame`, `two_mul_one_div_sqrt_mul_sqrt_two_pi`
(`Exact/Forcing/CrossTarget.lean`); `Expansion.continuous_normalizedEntry_right`
(`Exact/Forcing/EvenQNode.lean`); level 8's `psiModel_reflect_le` and
`abs_momentFixed48_sub_le`; PDEAtlas's `inner_eq_sum_frame` and `intervalIntegral_congr_Ioo`.
The inputs of a sector are `RowSector.Valid.nodeInputs_of` and
`RowSector.Valid.abs_fieldTrig_sub_le` (`Exact/Forcing/FieldRows.lean`). The block of the 25
residual columns is the case `blockOut_cs` (`ExactCert/OddBall/ColumnNode.lean`). The twins for
one stored table are `November.inverseBallTarget_eq_inner` and
`sinForm_inverseBallTarget_eq` (`Exact/InverseResidual/BallTarget.lean`). The bound of a value
from the flag alone is `abs_widePairValue_le_of_flag` (`Exact/OddBall/NodeBound.lean`), for
the same generality.

## What stays open

The facts about the inputs are hypotheses: the entry rows near `σ` times the entries of `Q`,
the rows of the mode fields near the frame components, the tables near the fields and the
flag. The three statements are for the November `Q` and level 8's moment row. The lemmas that
carry them (`Expansion.inner_frame_operator_sum_frame`,
`Expansion.continuous_normalizedEntry_right`) hold for every expansion; the form for an
arbitrary expansion is not stated.
-/

@[expose] public noncomputable section

open Real Finset CAS.Numerics
open PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing
open NavierStokes.Nonuniqueness.Exact.November (entryKind compensation Q)
open scoped RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.OddBall

/-! ### What the node theorem asks of a table -/

/-- **The coefficient rows of a table on the window `399`**, in the format of the node kernel
for a list of fields: six rows `tc i τ` of `799` slots on the grid `2 ^ (-48)` that fit signed
slots of `128` bits, vanish from the slot `799` on, and are exactly symmetric (cosine rows,
`τ = false`) or antisymmetric (sine rows) about the slot `399`. -/
structure IsWideTable (tc : Fin 3 → Bool → ℕ → ℤ) : Prop where
  /-- The coefficients fit signed slots of `128` bits. -/
  fits : ∀ i τ, ZFits 128 799 (tc i τ)
  /-- The coefficients vanish from the slot `799` on. -/
  supp : ∀ i τ x, 799 ≤ x → tc i τ x = 0
  /-- A cosine row is symmetric and a sine row antisymmetric about the slot `399`. -/
  reflect : ∀ i τ, ∀ x < 799, tc i τ (798 - x) = if τ then -tc i τ x else tc i τ x

/-- **The field of a table against an exact table on `[0, π]`**: the exact table `t` is
continuous, the field `wideTableTrig tc` of the rows is within `εt` of it, and it is at most
`τ` in absolute value, for every component and every angle of `[0, π]`. -/
structure WideTableNear (tc : Fin 3 → Bool → ℕ → ℤ) (t : Fin 3 → ℝ → ℝ) (εt τ : ℝ) :
    Prop where
  /-- The exact table is continuous. -/
  continuous : ∀ i, Continuous (t i)
  /-- The field of the rows is within `εt` of the exact table on `[0, π]`. -/
  abs_sub_le : ∀ i, ∀ θ ∈ Set.Icc 0 π, |wideTableTrig tc i θ - t i θ| ≤ εt
  /-- The exact table is at most `τ` in absolute value on `[0, π]`. -/
  abs_le : ∀ i, ∀ θ ∈ Set.Icc 0 π, |t i θ| ≤ τ

/-- The reflection hypothesis of the node kernel for the rows of a table, with the defect
`0`. -/
theorem IsWideTable.abs_sub_reflect_le {tc : Fin 3 → Bool → ℕ → ℤ} (h : IsWideTable tc)
    (i : Fin 3) (τ : Bool) {x : ℕ} (hx : x < 799) :
    |(tc i τ x : ℝ) - (if τ then -(tc i τ (798 - x) : ℝ) else (tc i τ (798 - x) : ℝ))| ≤ 0 := by
  rw [h.reflect i τ x hx]
  cases τ <;> simp

/-- The zero rows are a table on the window `399`. -/
theorem isWideTable_zero : IsWideTable 0 where
  fits _ _ := zFits_of_abs_le (g := 0) (by norm_num) fun _ _ ↦ by simp
  supp _ _ _ _ := by simp
  reflect _ τ _ _ := by cases τ <;> simp

/-- The field of the zero rows is the exact table `0`, with the error `0` and the bound `0`. -/
theorem wideTableNear_zero : WideTableNear 0 0 0 0 where
  continuous _ := show Continuous fun _ : ℝ ↦ (0 : ℝ) from continuous_const
  abs_sub_le i θ _ := by
    rw [show wideTableTrig 0 i θ = 0 from wideTableTrig_zero i θ]
    simp
  abs_le _ _ _ := by simp

/-! ### The target of the kernel for a field `T + Q ψ` -/

/-- **The target of the kernel is the field.** At the node `r = 32 u / v`, `0 < u ≤ v`, and at
an angle `0 < θ < π`, let the field `ψ` have the frame components `f θ` at the point of radius
`r` and polar angle `θ` of the meridian, and let component `i` of the exact table `t` be minus
`σ` times component `i` of a field `T` at that point. Then component `i` of the target of the
kernel for the exact entries `σ` times the entries of the November `Q`, the frame components
`f` and the table `t` is `σ √(2π)` times component `i` of `T + Q ψ` at the point. -/
theorem tableTarget_eq_inner {u v : ℕ} (hu : 0 < u) (huv : u ≤ v) {σ : ℝ} {ψ T : ℝ^3 → ℝ^3}
    {f : ℝ → Fin 3 → ℝ} {t : Fin 3 → ℝ → ℝ} {i : Fin 3} {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 π)
    (hψ : ψ (point (32 * u / v) θ 0) = ∑ j, f θ j • frame θ 0 j)
    (ht : t i θ = -σ * ⟪frame θ 0 i, T (point (32 * u / v) θ 0)⟫) :
    tableTarget (fun e θ ↦ σ * compensation.normalizedEntry e (u * π / (2 * v)) θ)
        (1 / √(2 / π)) f t i θ =
      σ * (√(2 * π) * ⟪frame θ 0 i, T (point (32 * u / v) θ 0) +
        Q (point (32 * u / v) θ 0) (ψ (point (32 * u / v) θ 0))⟫) := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  have hr0 : (0 : ℝ) < 32 * u / v := by positivity
  have hr32 : (32 : ℝ) * u / v ≤ 32 := by
    rw [div_le_iff₀ hvR]
    have : (u : ℝ) ≤ v := by exact_mod_cast huv
    linarith
  have hr : π * (32 * (u : ℝ) / v) / (2 * 32) = u * π / (2 * v) := by ring
  have hs : √(2 * π) * √(2 * π) = 2 * π := Real.mul_self_sqrt (by positivity)
  have hc : 2 * (1 / √(2 / π)) = √(2 * π) :=
    mul_right_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity))
      (two_mul_one_div_sqrt_mul_sqrt_two_pi.trans hs.symm)
  have hQ := compensation.inner_frame_operator_sum_frame hr0 hr32 (f θ) i hθ
  rw [hr, ← hψ] at hQ
  have hsum : ∑ j, σ * compensation.normalizedEntry (compensationSlot i j) (u * π / (2 * v)) θ *
        f θ j =
      σ * ⟪frame θ 0 i, Q (point (32 * u / v) θ 0) (ψ (point (32 * u / v) θ 0))⟫ := by
    have hQ' : ⟪frame θ 0 i, Q (point (32 * u / v) θ 0) (ψ (point (32 * u / v) θ 0))⟫ =
        ∑ j, compensation.normalizedEntry (compensationSlot i j) (u * π / (2 * v)) θ * f θ j :=
      hQ
    rw [hQ', Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
  change 2 * (1 / √(2 / π)) * (∑ j, σ * compensation.normalizedEntry (compensationSlot i j)
        (u * π / (2 * v)) θ * f θ j) - √(2 * π) * t i θ =
    σ * (√(2 * π) * ⟪frame θ 0 i, T (point (32 * u / v) θ 0) +
      Q (point (32 * u / v) θ 0) (ψ (point (32 * u / v) θ 0))⟫)
  rw [hsum, ht, hc, inner_add_right]
  ring

/-- **The pairing of two targets at a node is `σ² 2π` times the angular integral of the pairing
of the fields.** At the node `r = 32 u / v`, `0 < u ≤ v`, let the fields `ψ_a`, `ψ_b` have the
frame components `fa θ`, `fb θ` on the meridian of the node and let the exact tables `ta`, `tb`
be minus `σ` times the frame components of fields `T_a`, `T_b`, for `0 < θ < π`. Then
`∫₀^π ∑_i X^a_i X^b_i sin θ dθ = σ² 2π ∫₀^π ⟨T_a + Q ψ_a, T_b + Q ψ_b⟩(point r θ 0) sin θ dθ`
for the targets `X^c` of the kernel with the exact entries `σ` times the entries of the
November `Q`. -/
theorem sinForm_tableTarget_eq {u v : ℕ} (hu : 0 < u) (huv : u ≤ v) {σ : ℝ}
    {ψa ψb Ta Tb : ℝ^3 → ℝ^3} {fa fb : ℝ → Fin 3 → ℝ} {ta tb : Fin 3 → ℝ → ℝ}
    (hψa : ∀ θ ∈ Set.Ioo (0 : ℝ) π, ψa (point (32 * u / v) θ 0) = ∑ j, fa θ j • frame θ 0 j)
    (hψb : ∀ θ ∈ Set.Ioo (0 : ℝ) π, ψb (point (32 * u / v) θ 0) = ∑ j, fb θ j • frame θ 0 j)
    (hTa : ∀ i, ∀ θ ∈ Set.Ioo (0 : ℝ) π,
      ta i θ = -σ * ⟪frame θ 0 i, Ta (point (32 * u / v) θ 0)⟫)
    (hTb : ∀ i, ∀ θ ∈ Set.Ioo (0 : ℝ) π,
      tb i θ = -σ * ⟪frame θ 0 i, Tb (point (32 * u / v) θ 0)⟫) :
    sinForm
        (tableTarget (fun e θ ↦ σ * compensation.normalizedEntry e (u * π / (2 * v)) θ)
          (1 / √(2 / π)) fa ta)
        (tableTarget (fun e θ ↦ σ * compensation.normalizedEntry e (u * π / (2 * v)) θ)
          (1 / √(2 / π)) fb tb) =
      σ ^ 2 * (2 * π * ∫ θ in (0 : ℝ)..π,
        ⟪Ta (point (32 * u / v) θ 0) +
            Q (point (32 * u / v) θ 0) (ψa (point (32 * u / v) θ 0)),
          Tb (point (32 * u / v) θ 0) +
            Q (point (32 * u / v) θ 0) (ψb (point (32 * u / v) θ 0))⟫ * sin θ) := by
  have hs : √(2 * π) * √(2 * π) = 2 * π := Real.mul_self_sqrt (by positivity)
  unfold sinForm
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral_congr_Ioo pi_pos.le fun θ hθ ↦ ?_
  have hsum : ∑ k,
      tableTarget (fun e θ ↦ σ * compensation.normalizedEntry e (u * π / (2 * v)) θ)
          (1 / √(2 / π)) fa ta k θ *
        tableTarget (fun e θ ↦ σ * compensation.normalizedEntry e (u * π / (2 * v)) θ)
          (1 / √(2 / π)) fb tb k θ =
      σ ^ 2 * (2 * π * ⟪Ta (point (32 * u / v) θ 0) +
          Q (point (32 * u / v) θ 0) (ψa (point (32 * u / v) θ 0)),
        Tb (point (32 * u / v) θ 0) +
          Q (point (32 * u / v) θ 0) (ψb (point (32 * u / v) θ 0))⟫) := by
    rw [inner_eq_sum_frame θ 0, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [tableTarget_eq_inner hu huv (ψ := ψa) (T := Ta) (f := fa) (t := ta) (i := k) hθ
        (hψa θ hθ) (hTa k θ hθ),
      tableTarget_eq_inner hu huv (ψ := ψb) (T := Tb) (f := fb) (t := tb) (i := k) hθ
        (hψb θ hθ) (hTb k θ hθ)]
    linear_combination (σ ^ 2 *
      ⟪frame θ 0 k, Ta (point (32 * u / v) θ 0) +
        Q (point (32 * u / v) θ 0) (ψa (point (32 * u / v) θ 0))⟫ *
      ⟪frame θ 0 k, Tb (point (32 * u / v) θ 0) +
        Q (point (32 * u / v) θ 0) (ψb (point (32 * u / v) θ 0))⟫) * hs
  rw [hsum]
  ring

/-! ### The node -/

/-- **The kernel for a list of fields `T + Q ψ` at a node, by Cauchy-Schwarz.** Let the inputs
of the node satisfy `NodeInputs` for level 8's moment row and angular rows, with entry rows
that are exactly symmetric or antisymmetric and whose angular sums are within `εQ` of twice `σ`
times the entries of the November `Q` at the node `r = 32 u / v`, `0 < u ≤ v`. Let every entry
of the list `fs` name a mode field of the sector data with a table on the window `399` of
coefficients `tcOf k`, and let the flag of `wideNodeOut` be `1`. For two places `a ≤ b` of the
list let the rows of the two mode fields be within `εψ` of `1 / √(2/π)` times functions `fa`,
`fb` that are the frame components of fields `ψ_a`, `ψ_b` on the meridian of the node, and let
the fields of the two tables be within `εta`, `εtb` of exact tables `ta`, `tb`, bounded by
`τa`, `τb`, that are minus `σ` times the frame components of fields `T_a`, `T_b` on the
meridian. Then the value of the pair is within
`rE + √6 (ρb √(K_aa + rE) + ρa √(K_bb + rE)) + 6 ρa ρb` of
`σ² 2π ∫₀^π ⟨T_a + Q ψ_a, T_b + Q ψ_b⟩(point r θ 0) sin θ dθ`, and `K_aa + rE`, `K_bb + rE` are
nonnegative. Here `ρa = tableRowErr εQ εψ εta α γ τa`, `ρb = tableRowErr εQ εψ εtb α γ τb` and
`rE = tableRoundErr ω ω (1 + 3 γ)`, for any reals with `ac ≤ α 2 ^ 56`, `gc ≤ γ 2 ^ 52`,
`wc ≤ ω 2 ^ 56`. A field without modes is the case `ψ = 0`, `f = 0` (a zero column of the
coordinates); a field without a table is the case `T = 0`, `t = 0` with the zero table. It is
`wideNodeOut_cs` with `sinForm_tableTarget_eq`. -/
theorem wideNodeOut_fields_cs {D : GramData} {N : ℕ} {q : Six} {row0 row1 : ℕ}
    {cwOf : ModeGroup → ℕ → ℤ} {Qc : Fin 6 → ℕ → ℤ} {fs : List (ℕ × TableRows)}
    {tcOf : ℕ → Fin 3 → Bool → ℕ → ℤ} {ac gc wc : ℕ}
    (hin : NodeInputs D N q gramMomentZ row0 row1 cwOf angA0Of angA1Of Qc momentFixed48)
    (hQ : ∀ e, IsTwoSided 300 (entryKind e) fun x ↦ (Qc e x : ℝ))
    {u v : ℕ} (hu : 0 < u) (huv : u ≤ v) {σ εQ : ℝ}
    (hE : ∀ e, ∀ θ ∈ Set.Icc 0 π, |entrySum entryKind Qc e θ -
      2 * (σ * compensation.normalizedEntry e (u * π / (2 * v)) θ)| ≤ εQ)
    (hfs : ∀ f ∈ fs, f.1 < D.nFields)
    (hget : ∀ k (hk : k < fs.length) i τ',
      (fs[k]'hk).2.get i τ' = zPack 128 799 (tcOf k i τ'))
    (hwide : ∀ k, IsWideTable (tcOf k))
    (hflag : slot 128 (fs.length * (fs.length + 1))
      (wideNodeOut entryKind D q gramMomentZ row0 row1 fs ac gc wc) = 1)
    {α γ ω : ℝ} (hac : (ac : ℝ) ≤ α * 2 ^ 56) (hgc : (gc : ℝ) ≤ γ * 2 ^ 52)
    (hwc : (wc : ℝ) ≤ ω * 2 ^ 56) {a b : ℕ} (hab : a ≤ b) (hb : b < fs.length)
    {ψa ψb Ta Tb : ℝ^3 → ℝ^3} {fa fb : ℝ → Fin 3 → ℝ} {ta tb : Fin 3 → ℝ → ℝ}
    {εψ εta εtb τa τb : ℝ}
    (hfac : ∀ I, Continuous fun θ ↦ fa θ I) (hfbc : ∀ I, Continuous fun θ ↦ fb θ I)
    (hfa : ∀ I, ∀ θ ∈ Set.Icc 0 π,
      |fieldTrig (psiModel D row0 row1 cwOf angA0Of angA1Of (fs[a]'(hab.trans_lt hb)).1) I θ -
        1 / √(2 / π) * fa θ I| ≤ εψ)
    (hfb : ∀ I, ∀ θ ∈ Set.Icc 0 π,
      |fieldTrig (psiModel D row0 row1 cwOf angA0Of angA1Of (fs[b]'hb).1) I θ -
        1 / √(2 / π) * fb θ I| ≤ εψ)
    (hψa : ∀ θ ∈ Set.Ioo (0 : ℝ) π, ψa (point (32 * u / v) θ 0) = ∑ j, fa θ j • frame θ 0 j)
    (hψb : ∀ θ ∈ Set.Ioo (0 : ℝ) π, ψb (point (32 * u / v) θ 0) = ∑ j, fb θ j • frame θ 0 j)
    (hneara : WideTableNear (tcOf a) ta εta τa) (hnearb : WideTableNear (tcOf b) tb εtb τb)
    (hTa : ∀ i, ∀ θ ∈ Set.Ioo (0 : ℝ) π,
      ta i θ = -σ * ⟪frame θ 0 i, Ta (point (32 * u / v) θ 0)⟫)
    (hTb : ∀ i, ∀ θ ∈ Set.Ioo (0 : ℝ) π,
      tb i θ = -σ * ⟪frame θ 0 i, Tb (point (32 * u / v) θ 0)⟫) :
    let out := wideNodeOut entryKind D q gramMomentZ row0 row1 fs ac gc wc
    let rE := tableRoundErr ω ω (1 + 3 * γ)
    let ρa := tableRowErr εQ εψ εta α γ τa
    let ρb := tableRowErr εQ εψ εtb α γ τb
    |tabPairValue fs.length out a b -
        σ ^ 2 * (2 * π * ∫ θ in (0 : ℝ)..π,
          ⟪Ta (point (32 * u / v) θ 0) +
              Q (point (32 * u / v) θ 0) (ψa (point (32 * u / v) θ 0)),
            Tb (point (32 * u / v) θ 0) +
              Q (point (32 * u / v) θ 0) (ψb (point (32 * u / v) θ 0))⟫ * sin θ)| ≤
      rE + √6 * (ρb * √(tabPairValue fs.length out a a + rE) +
        ρa * √(tabPairValue fs.length out b b + rE)) + 6 * ρa * ρb ∧
      0 ≤ tabPairValue fs.length out a a + rE ∧ 0 ≤ tabPairValue fs.length out b b + rE := by
  intro out rE ρa ρb
  have hγ : (1 + 3 * 1 * γ + 642 * 0 : ℝ) = 1 + 3 * γ := by ring
  obtain ⟨h1, h2, h3⟩ := wideNodeOut_cs (isSin := entryKind) (tcOf := tcOf) hin
    (fun k _ ↦ abs_momentFixed48_sub_le k) hQ hfs hget (fun k ↦ (hwide k).fits)
    (fun k ↦ (hwide k).supp) hflag hac hgc hwc hab hb
    (E := fun e θ ↦ σ * compensation.normalizedEntry e (u * π / (2 * v)) θ) (fa := fa) (fb := fb)
    (ta := ta) (tb := tb) (cψ := 1 / √(2 / π)) (εQ := εQ) (εψ := εψ) (εta := εta) (εtb := εtb)
    (τa := τa) (τb := τb) (Dp := 1) (Dt := 0)
    (fun e ↦ continuous_const.mul (compensation.continuous_normalizedEntry_right e _)) hfac hfbc
    hneara.continuous hnearb.continuous hE hfa hfb hneara.abs_sub_le hnearb.abs_sub_le
    hneara.abs_le hnearb.abs_le
    (fun I x hx ↦ psiModel_reflect_le D _ _ _ _ I hx)
    (fun I x hx ↦ psiModel_reflect_le D _ _ _ _ I hx)
    (fun i τ' x hx ↦ (hwide a).abs_sub_reflect_le i τ' hx)
    (fun i τ' x hx ↦ (hwide b).abs_sub_reflect_le i τ' hx)
  rw [hγ, sinForm_tableTarget_eq hu huv (ψa := ψa) (ψb := ψb) (Ta := Ta) (Tb := Tb) (fa := fa)
    (fb := fb) (ta := ta) (tb := tb) hψa hψb hTa hTb] at h1
  rw [hγ] at h2 h3
  exact ⟨h1, h2, h3⟩

end NavierStokes.Nonuniqueness.Exact.OddBall
