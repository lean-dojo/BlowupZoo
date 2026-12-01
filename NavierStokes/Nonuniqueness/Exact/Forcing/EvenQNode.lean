/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.ZeroTable
public import NavierStokes.Nonuniqueness.Exact.Forcing.EvenQPrograms
public import NavierStokes.Nonuniqueness.Exact.Forcing.NovemberFieldRows
public import NavierStokes.Nonuniqueness.Exact.Forcing.GramNodeWeights
public import NavierStokes.Nonuniqueness.ExactCert.Forcing.EntryRows

/-!
# The kernel of the fields `Q ψ̄_a` of the even sector at a node of the rule

## Motivation

The node family of the Gram matrix behind (4.84) of Hou, Wang and Yang (arXiv:2509.25116v3,
Section 4.5.1, p. 43) stores, at each of the `1280` nodes of the radial rule, the output
`evenQOut p i` of the kernel of the forcing rows with zero tables. What do the two slots of a
pair of fields in this output say about the angular pairing of `Q ψ̄_a` and `Q ψ̄_b` at the radius
of the node, when the flag of the output is `1`?

## The idea

The kernel runs on three inputs, and each is certified: the entry rows of the November `Q` are
within `qRowsError` of twice the entries, the rows of the retained eigenfunctions are within
`evenRowError` of `√(π/2)` times their frame components, and the moment row is level 8's. With
zero tables the target of a field is `2 √(π/2)` times `Q ψ̄_a` in the frame, so the pairing of two
targets against `sin θ` is `2π` times the angular pairing of the radial rule. The statement of
the kernel in its Cauchy-Schwarz form then bounds the value of the pair by the rounding of the
pairings plus the pointwise error of the rows times the square roots of the two diagonal values
of the same output. The caps of the family give the constants: sums of absolute values at most
`1/2` for the frame components, `12` for an entry row and `1` for the rows of a field `Q ψ̄_a`.

## Main results

* `Expansion.continuous_normalizedEntry_right`, `RowSector.continuous_frame` (scope: all
  expansions; all row sectors and coefficient tables): an entry of `Q` and a frame component of
  a combination of the modes are continuous in the polar angle.
* `evenQRho`, `evenQRE`, `evenQRho_le`, `evenQRE_le` (one example, the November data): the
  pointwise error of the rows, at most `5 · 10⁻¹²`, and the rounding of the pairings, at most
  `10⁻¹²`.
* `evenQ_node_cs` (one example): at a node whose flag is `1`, for `a ≤ b`, the value of the pair
  is within `evenQRE + √6 evenQRho (√(K_aa + evenQRE) + √(K_bb + evenQRE)) + 6 evenQRho²` of
  `2π` times the angular pairing `compensation.gramAngularPairing` of the frames of `ψ̄_a`, `ψ̄_b`
  at the node, and the two diagonal values plus `evenQRE` are nonnegative.

## Relations

`nodeOut_cs_zeroTable` (`Forcing/ZeroTable.lean`),
`entryRowsAt_compensation` (`ExactCert/Forcing/EntryRows.lean`), `evenPsiNodeInputs`,
`abs_fieldTrig_evenPsi_sub_le` (`Forcing/NovemberFieldRows.lean`),
`Expansion.gramAngularPairing_panelNode_eq` (`Forcing/GramNodeWeights.lean`), and level 8's
`gramMomentZ_eq`, `abs_momentFixed48_le`, `abs_momentFixed48_sub_le`, `psiModel_reflect_le`,
`gramNode_spec`. The statement has the form that
`GramBudgets.abs_integral_ball_sub_tabGramValue_le` (`Forcing/GramTableRule.lean`) sums over the
nodes; `Forcing/EvenQRule.lean` does that. Level 8's twin for its March data and its tables is
`evenTab_node_sub_le` (`Ball/QGram/EvenTableAssembly.lean`).

## What stays open

The flag of a node is a hypothesis: it is the kernel check of the node
(`ExactCert/EvenQGram/`).
-/

@[expose] public noncomputable section

open Real Finset CAS.Numerics
open PDE.Fluid.Stokes.Ball
open NavierStokes.Nonuniqueness.Ball

namespace NavierStokes.Nonuniqueness.Exact

/-- An entry of an expansion is continuous in the polar angle, at every radial argument. It is
stated for a variable expansion, so that its use for a stored table unfolds no coefficient. -/
theorem Expansion.continuous_normalizedEntry_right {M L : ℕ} (Q : Expansion M L) (s : Fin 6)
    (t : ℝ) : Continuous fun θ ↦ Q.normalizedEntry s t θ :=
  (Q.contDiff_normalizedEntry s).continuous.comp (continuous_const.prodMk continuous_id)

end NavierStokes.Nonuniqueness.Exact

namespace NavierStokes.Nonuniqueness.Exact.Forcing

/-- A frame component of a combination of the modes of a row sector is continuous in the polar
angle, at every radius. -/
theorem RowSector.continuous_frame {N m : ℕ} (𝒮 : RowSector N) (C : Fin N → Fin m → ℝ)
    (a : Fin m) (r : ℝ) (I : Fin 3) : Continuous fun θ ↦ 𝒮.frame C a r θ I := by
  unfold RowSector.frame
  exact continuous_finsetSum _ fun k _ ↦
    continuous_const.mul (continuous_const.mul (continuous_basisFrameAngular _ _ I))

end NavierStokes.Nonuniqueness.Exact.Forcing

namespace NavierStokes.Nonuniqueness.Exact.November

open NavierStokes.Nonuniqueness.Exact.Forcing

/-- The pointwise error of the rows of a field `Q ψ̄_a` of the even sector at a node: the
rounding of the rows, the error `qRowsError` of the entry rows against the cap `1/2` of the
frame components, and the error `evenRowError` of the frame components against the cap `12` of
the entry rows. -/
def evenQRho : ℝ := tableRowErr qRowsError evenRowError 0 (1 / 2) 12 0

/-- The rounding of the pairings of the kernel of the fields `Q ψ̄_a` of the even sector: rows
with sums of absolute values at most `1`, within `37` units of their reflections. -/
def evenQRE : ℝ := tableRoundErr 1 1 (1 + 3 * 1 * 12 + 642 * 0)

/-- The error of the frame components of the retained even eigenfunctions is nonnegative. -/
theorem evenRowError_nonneg : 0 ≤ evenRowError :=
  (abs_nonneg _).trans (abs_fieldTrig_evenPsi_sub_le (u := 0) (v := 1) one_pos (by norm_num) 0 0 0)

/-- The pointwise error of the rows is nonnegative. -/
theorem evenQRho_nonneg : 0 ≤ evenQRho := by
  have h1 := qRowsError_nonneg
  have h2 := evenRowError_nonneg
  have h3 := Real.sqrt_nonneg (2 * π)
  unfold evenQRho tableRowErr
  positivity

/-- The pointwise error of the rows is at most `5 · 10⁻¹²`. -/
theorem evenQRho_le : evenQRho ≤ 5 / 10 ^ 12 := by
  have h1 := qRowsError_le
  have h2 := evenRowError_le
  have h1' := qRowsError_nonneg
  have h2' := evenRowError_nonneg
  unfold evenQRho tableRowErr
  have a1 : qRowsError * (1 / 2) ≤ 8 / 10 ^ 14 * (1 / 2) := by nlinarith
  have a2 : 3 * (12 + qRowsError) * evenRowError ≤ 3 * (12 + 8 / 10 ^ 14) * (12 / 10 ^ 14) :=
    mul_le_mul (by linarith) h2 h2' (by positivity)
  have a3 : (799 : ℝ) / 2 ^ 56 + (0 + 0) / 2 ^ 60 ≤ 12 / 10 ^ 15 := by norm_num
  have a4 : (3 : ℝ) * (12 + 8 / 10 ^ 14) * (12 / 10 ^ 14) + 8 / 10 ^ 14 * (1 / 2) + 12 / 10 ^ 15 ≤
      5 / 10 ^ 12 := by norm_num
  linarith

/-- The rounding of the pairings is nonnegative. -/
theorem evenQRE_nonneg : 0 ≤ evenQRE := by
  unfold evenQRE tableRoundErr
  positivity

/-- The rounding of the pairings is at most `10⁻¹²`. -/
theorem evenQRE_le : evenQRE ≤ 1 / 10 ^ 12 := by
  unfold evenQRE tableRoundErr
  norm_num

/-- The kinds of the angular families of the November `Q` are the kinds `entryKind` that the
node program reads. -/
theorem compensation_isSin (s : Fin 6) : (compensation.angular s).isSin = entryKind s := rfl

/-- The even sector data of the November eigenvectors hold `18` fields. -/
theorem evenPsiData_nFields : evenPsiData.nFields = 18 := rfl

/-- **The kernel of the fields `Q ψ̄_a` of the even sector at a node of the rule.** At node `i`
of panel `p` of the rule with `40` panels, if the flag of `evenQOut p i` is `1`, then for
`a ≤ b` the value `K_ab` of the pair is within
`evenQRE + √6 evenQRho (√(K_aa + evenQRE) + √(K_bb + evenQRE)) + 6 evenQRho²` of `2π` times the
angular pairing `∫₀^π ⟨Q ψ̄_a, Q ψ̄_b⟩ sin θ dθ` at the radius of the node, written with the frame
components of the two eigenfunctions, and `K_aa + evenQRE`, `K_bb + evenQRE` are nonnegative. -/
theorem evenQ_node_cs {p : ℕ} (hp : p < 40) (i : Fin 32)
    (hflag : slot 128 (18 * (18 + 1)) (evenQOut p i) = 1) {a b : Fin 18} (hab : a ≤ b) :
    |tabPairValue 18 (evenQOut p i) a b -
        2 * π * compensation.gramAngularPairing 32 (evenRows.frame evenCoeff a)
          (evenRows.frame evenCoeff b) (radialRule.panelNode 0 32 40 p i)| ≤
      evenQRE + √6 * (evenQRho * √(tabPairValue 18 (evenQOut p i) a a + evenQRE) +
        evenQRho * √(tabPairValue 18 (evenQOut p i) b b + evenQRE)) + 6 * evenQRho * evenQRho ∧
    0 ≤ tabPairValue 18 (evenQOut p i) a a + evenQRE ∧
    0 ≤ tabPairValue 18 (evenQOut p i) b b + evenQRE := by
  obtain ⟨-, hv, huv⟩ := gramNode_spec (P := 40) hp i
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
        (fun _ ↦ zeroTable) (2 ^ 55) (12 * 2 ^ 52) (2 ^ 56)) = 1 := by
    rw [evenPsiData_nFields]
    unfold evenQOut at hflag
    exact hflag
  have hcψ : 4 * (1 / √(2 / π)) ^ 2 = 2 * π := by
    have hπ := pi_pos
    rw [one_div, inv_pow, Real.sq_sqrt (by positivity)]
    field_simp
    norm_num
  have key : ∀ {c d : Fin 18}, c ≤ d →
      |tabPairValue 18 (evenQOut p i) c d -
          2 * π * compensation.gramAngularPairing 32 (evenRows.frame evenCoeff c)
            (evenRows.frame evenCoeff d) (radialRule.panelNode 0 32 40 p i)| ≤
        evenQRE + √6 * (evenQRho * √(tabPairValue 18 (evenQOut p i) c c + evenQRE) +
          evenQRho * √(tabPairValue 18 (evenQOut p i) d d + evenQRE)) +
            6 * evenQRho * evenQRho ∧
      0 ≤ tabPairValue 18 (evenQOut p i) c c + evenQRE := by
    intro c d hcd
    have h := nodeOut_cs_zeroTable (α := 1 / 2) (γ := 12) (ω := 1) hin
      (fun k _ ↦ abs_momentFixed48_sub_le k) hQ hflag' (by norm_num) (by norm_num)
      (by norm_num) (a := (c : ℕ)) (b := (d : ℕ)) hcd
      (by rw [evenPsiData_nFields]; exact d.isLt)
      (E := fun s θ ↦
        compensation.normalizedEntry s (gramNodeU p i * π / (2 * gramNodeV 40 i)) θ)
      (fa := fun θ I ↦
        evenRows.frame evenCoeff c (32 * gramNodeU p i / gramNodeV 40 i) θ I)
      (fb := fun θ I ↦
        evenRows.frame evenCoeff d (32 * gramNodeU p i / gramNodeV 40 i) θ I)
      (cψ := 1 / √(2 / π)) (εQ := qRowsError) (εψ := evenRowError) (Dp := 1) hEc (hfc c)
      (hfc d) hE (hf c) (hf d)
      (fun I x hx ↦ psiModel_reflect_le evenPsiData _ _ _ (c : ℕ) I hx)
      (fun I x hx ↦ psiModel_reflect_le evenPsiData _ _ _ (d : ℕ) I hx)
    rw [evenPsiData_nFields, hcψ] at h
    rw [Expansion.gramAngularPairing_panelNode_eq compensation hp i]
    unfold evenQOut evenQRE evenQRho
    exact h
  exact ⟨(key hab).1, (key hab).2, (key (le_refl b)).2⟩

end NavierStokes.Nonuniqueness.Exact.November
