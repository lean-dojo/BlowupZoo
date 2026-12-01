/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.EvenQNode
public import NavierStokes.Nonuniqueness.Exact.Forcing.SectorQPrograms
import FloatLib.Tactic.Interval

/-!
# The kernel of the fields `Q ψ_a` of any valid row sector at a node of the rule

## Motivation

The Gram matrices of the fields `Q ψ̄_j` behind (4.77) to (4.84) and (4.87) of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 43-44) are needed for both sectors: the `18` retained
even eigenfunctions and the `25` retained odd ones. What does the kernel of the forcing rows with
zero tables say at a node of the radial rule, for a sector that is not fixed?

## The idea

The statement of the kernel at a node uses three facts about its inputs. The entry rows of the
November `Q` and the moment row do not depend on the sector. The third fact is about the rows of
the fields: their two-sided sums are within `εψ` of `√(π/2)` times the frame components of the
combinations of the modes. `RowSector.Valid.abs_fieldTrig_sub_le` proves this for a valid row
sector with sector data, from three sums that the kernel checks, with
`εψ = psiError s1 s2 s3 δ`. Here it is a hypothesis with a number `εψ`, so that the sums stay
out of the statement. The two caps of the node program that depend on the sector are arguments:
`ac ≤ α 2⁵⁶` for the frame components and `wc ≤ ω 2⁵⁶` for the rows of a field `Q ψ_a`. The
proof is the one of the even sector with these letters in the place of its numbers.

## Main results

* `RowSector.qOut 𝒮 D ac wc p i` (a definition, for all sectors, sector data and caps): the
  output of the kernel at node `i` of panel `p`, for the node rows of the sector `𝒮`.
* `sectorQRho εψ α`, `sectorQRE ω`: the pointwise error of the rows and the rounding of the
  pairings, with `sectorQRho_nonneg`, `sectorQRho_le`, `sectorQRE_nonneg` (scope: all `εψ`,
  `α`, `ω` that are not negative).
* `RowSector.Valid.zeroTable_node_cs` (scope: all valid row sectors, all sector data that hold
  the sector, all coordinate tables with a row bound `εψ`, all caps `ac`, `wc`; one example of
  `Q`, the November data, with its cap `12 · 2⁵²` of an entry row): at node `i` of panel `p` of
  the rule with `40` panels, if the flag of the kernel with zero tables is `1`, the value `K_ab`
  of a pair `a ≤ b` is within `RE + √6 ρ (√(K_aa + RE) + √(K_bb + RE)) + 6 ρ²` of `2π` times
  the angular pairing of `Q ψ_a` and `Q ψ_b` at the radius of the node, with
  `ρ = sectorQRho εψ α` and `RE = sectorQRE ω`, and `K_aa + RE`, `K_bb + RE` are nonnegative.

## Relations

`nodeOut_cs_zeroTable` (`Forcing/ZeroTable.lean`), `RowSector.Valid.nodeInputs_of`
(`Forcing/FieldRows.lean`), `entryRowsAt_compensation` (`ExactCert/Forcing/EntryRows.lean`),
`Expansion.gramAngularPairing_panelNode_eq` (`Forcing/GramNodeWeights.lean`),
`Expansion.continuous_normalizedEntry_right`, `RowSector.continuous_frame`, `compensation_isSin`
(`Forcing/EvenQNode.lean`), `sectorQNodeOut` (`Forcing/SectorQPrograms.lean`) and level 8's
`qRowsError`, `gramNode_spec`, `gramMomentZ_eq`, `abs_momentFixed48_le`,
`abs_momentFixed48_sub_le`, `psiModel_reflect_le`. `November.evenQ_node_cs`
(`Forcing/EvenQNode.lean`) has its own proof there, and an `example` of
`Forcing/SectorQCases.lean` derives it from the theorem, as the case `evenRows`, `α = 1/2`,
`ω = 1`. `RowSector.Valid.abs_integral_ball_sub_tabGramValue_le` (`Forcing/SectorQRule.lean`)
sums the statement over the nodes; the odd sector is the instance of `Forcing/OddQRule.lean`.

## What stays open

The flag of a node is a hypothesis: it is the kernel check of the node. The theorem is for the
November `Q`; the entry rows enter through `EntryRowsAt`, which holds for other expansions too,
so the statement can take the expansion as an argument. This module imports
`Forcing/EvenQNode.lean` for `Expansion.continuous_normalizedEntry_right`,
`RowSector.continuous_frame` and `compensation_isSin`, which are not about the even sector.
They have to move below both before `EvenQNode.lean` can import this module and replace the
proof of `evenQ_node_cs` by one application; that file belongs to the family of (4.84) and is
not changed here.
-/

@[expose] public noncomputable section

open Real Finset CAS.Numerics
open PDE.Fluid.Stokes.Ball
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.November

namespace NavierStokes.Nonuniqueness.Exact.Forcing

/-- **The kernel of the fields `Q ψ_a` of a sector at a node**: `sectorQNodeOut` for the sector
data `D` and the caps `ac`, `wc`, at node `i` of panel `p` of the rule with `40` panels, with
the node rows of the `N` modes of the sector `𝒮`. -/
def RowSector.qOut {N : ℕ} (𝒮 : RowSector N) (D : GramData) (ac wc p i : ℕ) : ℕ :=
  sectorQNodeOut D ac wc (𝒮.nodeRow 0 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * N))
    (𝒮.nodeRow 1 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * N)) (gramNodeU p i)
    (gramNodeV 40 i)

/-- **The pointwise error of the rows of a field `Q ψ_a` at a node**, for rows of the frame
components within `εψ` of the fields and with sums of absolute values at most `α`: the rounding
of the rows, the error `qRowsError` of the entry rows against `α`, and `εψ` against the cap
`12` of the entry rows. -/
def sectorQRho (εψ α : ℝ) : ℝ := tableRowErr qRowsError εψ 0 α 12 0

/-- **The rounding of the pairings of the kernel of the fields `Q ψ_a`**, for rows of the
fields `Q ψ_a` with sums of absolute values at most `ω`, within `37` units of their
reflections. -/
def sectorQRE (ω : ℝ) : ℝ := tableRoundErr ω ω 37

/-- The pointwise error of the rows is nonnegative. -/
theorem sectorQRho_nonneg {εψ α : ℝ} (hε : 0 ≤ εψ) (hα : 0 ≤ α) : 0 ≤ sectorQRho εψ α := by
  have h1 := qRowsError_nonneg
  have h3 := Real.sqrt_nonneg (2 * π)
  unfold sectorQRho tableRowErr
  positivity

/-- **A bound of the pointwise error of the rows**: for `0 ≤ εψ ≤ e` and `α ≥ 0`,
`sectorQRho εψ α ≤ 1.2 · 10⁻¹⁴ + 8 · 10⁻¹⁴ α + 3 (12 + 8 · 10⁻¹⁴) e`, from the bound
`8 · 10⁻¹⁴` of the error of the entry rows. -/
theorem sectorQRho_le {εψ e α : ℝ} (hε0 : 0 ≤ εψ) (hε : εψ ≤ e) (hα : 0 ≤ α) :
    sectorQRho εψ α ≤ 12 / 10 ^ 15 + 8 / 10 ^ 14 * α + 3 * (12 + 8 / 10 ^ 14) * e := by
  have h1 := qRowsError_le
  have h1' := qRowsError_nonneg
  unfold sectorQRho tableRowErr
  have a1 : qRowsError * α ≤ 8 / 10 ^ 14 * α := mul_le_mul_of_nonneg_right h1 hα
  have a2 : 3 * (12 + qRowsError) * εψ ≤ 3 * (12 + 8 / 10 ^ 14) * e :=
    mul_le_mul (by linarith) hε hε0 (by positivity)
  have a3 : (799 : ℝ) / 2 ^ 56 + (0 + 0) / 2 ^ 60 ≤ 12 / 10 ^ 15 := by interval
  have a5 : √(2 * π) * (0 : ℝ) = 0 := mul_zero _
  linarith

/-- The rounding of the pairings is nonnegative. -/
theorem sectorQRE_nonneg {ω : ℝ} (hω : 0 ≤ ω) : 0 ≤ sectorQRE ω := by
  unfold sectorQRE tableRoundErr
  positivity

namespace RowSector.Valid

variable {N S F : ℕ} {𝒮 : RowSector N}

/-- **The kernel of the fields `Q ψ_a` of a valid row sector at a node of the rule**, for the
November `Q`. Let `D` be sector data that hold the sector `𝒮` with `m` fields, and let at every
point `u / v` of `[0, 1]` the two-sided sums of the rows of the fields be within `εψ` of
`√(π/2)` times the frame components of the combinations with the coordinates `C` (the
conclusion of `RowSector.Valid.abs_fieldTrig_sub_le`). At node `i` of panel `p` of the rule with
`40` panels, if the flag of the kernel with zero tables and the caps `ac ≤ α 2⁵⁶`,
`12 · 2⁵²`, `wc ≤ ω 2⁵⁶` is `1`, then for `a ≤ b` the value `K_ab` of the pair is within
`RE + √6 ρ (√(K_aa + RE) + √(K_bb + RE)) + 6 ρ²` of `2π` times the angular pairing
`∫₀^π ⟨Q ψ_a, Q ψ_b⟩ sin θ dθ` at the radius of the node, and `K_aa + RE`, `K_bb + RE` are
nonnegative. Here `ρ = sectorQRho εψ α` is the pointwise error of the rows and
`RE = sectorQRE ω` the rounding of the pairings. -/
theorem zeroTable_node_cs (h𝒮 : 𝒮.Valid S F) {num : ℕ → ℕ → ℤ} {D : GramData}
    (hD : 𝒮.Data S F num D) {m : ℕ} (hm : D.nFields = m) {C : Fin N → Fin m → ℝ} {εψ : ℝ}
    (hf : ∀ {u v : ℕ}, 0 < v → u ≤ v → ∀ (a : Fin m) (I : Fin 3) (θ : ℝ),
      |fieldTrig (psiModel D (𝒮.nodeRow 0 u v % 2 ^ (80 * N)) (𝒮.nodeRow 1 u v % 2 ^ (80 * N))
          (𝒮.cwOf num F D.nFields) angA0Of angA1Of a) I θ -
        1 / √(2 / π) * 𝒮.frame C a (32 * u / v) θ I| ≤ εψ)
    {ac wc : ℕ} {α ω : ℝ} (hac : (ac : ℝ) ≤ α * 2 ^ 56) (hwc : (wc : ℝ) ≤ ω * 2 ^ 56)
    {p : ℕ} (hp : p < 40) (i : Fin 32)
    (hflag : slot 128 (m * (m + 1)) (𝒮.qOut D ac wc p i) = 1) {a b : Fin m} (hab : a ≤ b) :
    |tabPairValue m (𝒮.qOut D ac wc p i) a b -
        2 * π * compensation.gramAngularPairing 32 (𝒮.frame C a) (𝒮.frame C b)
          (radialRule.panelNode 0 32 40 p i)| ≤
      sectorQRE ω + √6 * (sectorQRho εψ α * √(tabPairValue m (𝒮.qOut D ac wc p i) a a +
          sectorQRE ω) +
        sectorQRho εψ α * √(tabPairValue m (𝒮.qOut D ac wc p i) b b + sectorQRE ω)) +
        6 * sectorQRho εψ α * sectorQRho εψ α ∧
    0 ≤ tabPairValue m (𝒮.qOut D ac wc p i) a a + sectorQRE ω ∧
    0 ≤ tabPairValue m (𝒮.qOut D ac wc p i) b b + sectorQRE ω := by
  subst hm
  obtain ⟨-, hv, huv⟩ := gramNode_spec (P := 40) hp i
  -- the three inputs of the kernel: the entry rows, the sector data, the moment row
  have hER := entryRowsAt_compensation (u := gramNodeU p i) (v := gramNodeV 40 i) hv
  have hin := h𝒮.nodeInputs_of hD
    (row0 := 𝒮.nodeRow 0 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * N))
    (row1 := 𝒮.nodeRow 1 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * N))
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
  have hEc : ∀ s, Continuous fun θ ↦
      compensation.normalizedEntry s (gramNodeU p i * π / (2 * gramNodeV 40 i)) θ := fun s ↦
    compensation.continuous_normalizedEntry_right s _
  have hfc : ∀ (c : Fin D.nFields) (I : Fin 3), Continuous fun θ ↦
      𝒮.frame C c (32 * gramNodeU p i / gramNodeV 40 i) θ I := fun c I ↦
    𝒮.continuous_frame C c _ I
  have hcψ : 4 * (1 / √(2 / π)) ^ 2 = 2 * π := by
    have hπ := pi_pos
    rw [one_div, inv_pow, Real.sq_sqrt (by positivity)]
    field_simp
    norm_num
  have h37 : (1 + 3 * 1 * 12 + 642 * 0 : ℝ) = 37 := by norm_num
  -- the statement of the kernel with zero tables, for a pair and its first diagonal value
  have key : ∀ {c d : Fin D.nFields}, c ≤ d →
      |tabPairValue D.nFields (𝒮.qOut D ac wc p i) c d -
          2 * π * compensation.gramAngularPairing 32 (𝒮.frame C c) (𝒮.frame C d)
            (radialRule.panelNode 0 32 40 p i)| ≤
        sectorQRE ω + √6 * (sectorQRho εψ α *
            √(tabPairValue D.nFields (𝒮.qOut D ac wc p i) c c + sectorQRE ω) +
          sectorQRho εψ α * √(tabPairValue D.nFields (𝒮.qOut D ac wc p i) d d + sectorQRE ω)) +
          6 * sectorQRho εψ α * sectorQRho εψ α ∧
      0 ≤ tabPairValue D.nFields (𝒮.qOut D ac wc p i) c c + sectorQRE ω := by
    intro c d hcd
    have h := nodeOut_cs_zeroTable (α := α) (γ := 12) (ω := ω) hin
      (fun k _ ↦ abs_momentFixed48_sub_le k) hQ hflag hac (by norm_num) hwc
      (a := (c : ℕ)) (b := (d : ℕ)) hcd d.isLt
      (E := fun s θ ↦
        compensation.normalizedEntry s (gramNodeU p i * π / (2 * gramNodeV 40 i)) θ)
      (fa := fun θ I ↦ 𝒮.frame C c (32 * gramNodeU p i / gramNodeV 40 i) θ I)
      (fb := fun θ I ↦ 𝒮.frame C d (32 * gramNodeU p i / gramNodeV 40 i) θ I)
      (cψ := 1 / √(2 / π)) (εQ := qRowsError) (εψ := εψ) (Dp := 1) hEc (hfc c) (hfc d) hE
      (fun I θ _ ↦ hf hv huv c I θ) (fun I θ _ ↦ hf hv huv d I θ)
      (fun I x hx ↦ psiModel_reflect_le D _ _ _ (c : ℕ) I hx)
      (fun I x hx ↦ psiModel_reflect_le D _ _ _ (d : ℕ) I hx)
    rw [hcψ, h37] at h
    rw [Expansion.gramAngularPairing_panelNode_eq compensation hp i]
    exact h
  exact ⟨(key hab).1, (key hab).2, (key (le_refl b)).2⟩

end RowSector.Valid

end NavierStokes.Nonuniqueness.Exact.Forcing
