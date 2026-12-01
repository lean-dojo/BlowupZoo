/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.BallBlockNode

/-!
# The cross pairs `⟨Q ψ̄_i, Φ_j⟩` of the November data at a node, and their integrals

## Motivation

The bound `Θ_s^v ≤ 33.6` of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, pp. 40 and
46) is tested on the cross matrix `X_ij = ∫ ⟨q_i, Φ_j⟩` of the fields `q_i = Q ψ̄_i / λ̄_i` of
the `25` retained odd eigenfunctions and the `25` stored odd inverse fields `Φ_j`. The node
family of `Exact/OddFields/BallCrossPrograms.lean` runs the kernel of the forcing rows on a
list of `30` fields, in five blocks. What do the two slots of a pair `(i, 25 + t)` of its
output hold, and how far is `∫_Ω ⟨Q ψ̄_i, Φ_j⟩` from the sums of these slots over the nodes?

## The idea

The block `g` of the family is a block of five stored odd fields in the sense of
`Exact/OddFields/BallBlockNode.lean`: the fields `Φ_j`, `j = 5g + t`, with their data rows on
the grid `2⁻¹¹¹` in slots of `186` bits, the rounding `2⁵⁹`, the scale `2^-6` and the cap
`2⁵⁵` of the table sums. Its programs are the general programs of a block at these numbers,
by unfolding. So the node theorem and the rule theorem of a block apply: the pair value is
within the Cauchy-Schwarz error of `2π` times the angular integral of `2^-6 ⟨Q ψ̄_i, Φ_j⟩` at
the radius of the node, and the radial rule sums the nodes with a remainder of at most
`2π / (10^7 · 2^6)`, because the absolute numerators of an odd inverse field add up to at most
`2¹¹⁵ = 16 · 2¹¹¹`. `Q` vanishes off the ball, so the entry of `X` is the integral over the
ball over the eigenvalue.

## Main results

All for one example, the November data.

* `oddCrossTab_eq`, `oddCrossOut_eq`, `oddCrossAbsOk_eq`: the programs of the block `g` are the
  programs of a block of five stored fields.
* `oddBlockField` with `oddBlockField_eq`, `fieldRows_oddBlockField`: the stored fields of a
  block.
* `oddCrossRho` with `oddCrossRho_eq`: the error of the rows of a field of a block.
* `oddCross_node_cs` (all blocks `g < 5`, nodes, pairs `(a, 25 + t)`; the flag and the table
  test of the node are hypotheses).
* `abs_integral_ball_oddCross_sub_le` (all blocks and pairs; the flags and the table tests of
  the `1280` nodes of the block are hypotheses).
* `crossQPhiRawOdd_eq` (all entries, no hypothesis).

## Relations

`oddCross_node_cs` is the case of `crossBlock_node_cs`, and
`abs_integral_ball_oddCross_sub_le` the case of `abs_integral_ball_crossBlock_sub_le`
(`OddFields/BallBlockNode.lean`), for the block of five odd inverse fields, with `fieldRows`,
`fieldAbsSum_check` (`ExactCert/OddFields/`), `rawInverseOdd_scale`
(`Exact/Candidates/Inverse.lean`) and `oddCrossFun_eq` (`Forcing/CrossTarget.lean`). The
sector data, the conversion columns and `oddCrossRE` are those of
`OddFields/BallBlockNode.lean`. `crossQPhiRawOdd_eq` uses
`PDE.Analysis.integral_inner_smul_apply_left_eq_setIntegral`
(`Upstream/PDEAtlas/Analysis/MeasureTheory/Lp/InnerCombination.lean`); it has the form of
`integral_inner_Q_psiOdd_eq` with the factor `λ̄_a⁻¹` and is not derived from it.
`ExactCert/OddCross/Bound.lean` applies `abs_integral_ball_oddCross_sub_le` to the totals of
the family and proves the enclosure of `X` (`crossQPhi_enclosure`); it imports the `400` node
modules of the family.

## What stays open

The flags and the table tests of the nodes are hypotheses here: they are the kernel checks of
the `400` node modules of `ExactCert/OddCross/`, which `Total.lean` there collects. Nothing
else is a hypothesis. So no bound of an entry of `X` follows from this module alone:
`ExactCert/OddCross/Bound.lean` takes the flags, the table tests and the totals of the five
blocks from the node family and proves the enclosure of `X` with no hypothesis
(`crossQPhi_enclosure`).
-/

@[expose] public noncomputable section

open Real Finset CAS.Numerics MeasureTheory Metric
open PDE.Fluid.Stokes.Ball PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing
open NavierStokes.Nonuniqueness.Exact.OddFields NavierStokes.SpectralProfile.Eigenpair
open NavierStokes.Nonuniqueness.FiniteRank (massWidth)
open scoped RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.November

/-! ### The programs of a block of the family are the programs of a block of five fields -/

/-- **The tables of the block `g` are the tables of a block of five stored fields** with the
rows `rad (5 g + t)`, `sw (5 g + t)` in slots of `186` bits, the rounding `2 ^ 59` and the
shift `71`. The two programs differ by the test `(a - 25) % 5 < 5`, which holds. -/
theorem oddCrossTab_eq (g : ℕ) :
    oddCrossTab g =
      crossBlockTab 5 186 59 71 (fun t ↦ rad (5 * g + t)) (fun t ↦ sw (5 * g + t)) := by
  funext u v a
  have h5 : (a - 25) % 5 < 5 := Nat.mod_lt _ (by norm_num)
  simp only [oddCrossTab, crossBlockTab, h5, ↓reduceIte]

/-- **The kernel of the block `g` at a node is the kernel of a block of five stored fields**:
both programs are the kernel of the forcing rows on the same inputs, with the tables of
`oddCrossTab_eq`. -/
theorem oddCrossOut_eq (g : ℕ) :
    oddCrossOut g =
      crossBlockOut 5 186 59 71 (fun t ↦ rad (5 * g + t)) (fun t ↦ sw (5 * g + t)) := by
  funext p i
  unfold oddCrossOut oddCrossNodeOut crossBlockOut crossBlockNodeOut
  rw [oddCrossTab_eq]

/-- **The test of the table sums of the block `g` is the test of a block of five stored
fields** with the cap `2 ^ 55`: both sides are the same program. -/
theorem oddCrossAbsOk_eq (g : ℕ) :
    oddCrossAbsOk g =
      crossBlockAbsOk 5 186 59 71 (2 ^ 55) (fun t ↦ rad (5 * g + t))
        (fun t ↦ sw (5 * g + t)) :=
  rfl

/-! ### The stored fields of a block -/

/-- **The stored field of the slot `t` of the block `g`**, for all natural numbers: the odd
inverse field `5 g + t` if that index is below `25`, and the field `0` else. -/
def oddBlockField (g t : ℕ) : CandidateCoefficients 300 150 :=
  if h : 5 * g + t < 25 then rawInverseOdd ⟨5 * g + t, h⟩ else rawInverseOdd 0

/-- The stored field of a slot with `5 g + t < 25` is the odd inverse field `5 g + t`. -/
theorem oddBlockField_of_lt {g t : ℕ} (h : 5 * g + t < 25) :
    oddBlockField g t = rawInverseOdd ⟨5 * g + t, h⟩ := by
  simp only [oddBlockField, h, ↓reduceDIte]

/-- The stored field of the slot `t` of the block `g` is the odd inverse field `b`, when
`b = 5 g + t`. -/
theorem oddBlockField_eq {g t : ℕ} {b : Fin 25} (hb : (b : ℕ) = 5 * g + t) :
    oddBlockField g t = rawInverseOdd b := by
  have h : 5 * g + t < 25 := by
    have hb25 := b.isLt
    omega
  rw [oddBlockField_of_lt h]
  exact congrArg rawInverseOdd (Fin.ext hb.symm)

/-- **The data rows of the stored fields of a block**: for `g < 5` and `t < 5` the rows
`rad (5 g + t)`, `sw (5 g + t)` are the coefficients of the field of the slot `t`, on the grid
`2⁻¹¹¹` in slots of `186` bits (`fieldRows`). -/
theorem fieldRows_oddBlockField {g t : ℕ} (hg : g < 5) (ht : t < 5) :
    OddFields.FieldRows (oddBlockField g t) 111 186 (2 ^ 110) (rad (5 * g + t))
      (sw (5 * g + t)) := by
  have h : 5 * g + t < 25 := by omega
  rw [oddBlockField_of_lt h]
  exact OddFields.fieldRows ⟨5 * g + t, h⟩

/-- The radius of every stored field of a block is `22 tan β`. -/
theorem oddBlockField_scale (g t : ℕ) : (oddBlockField g t).scale = 22 := by
  unfold oddBlockField
  split
  · exact rawInverseOdd_scale _
  · exact rawInverseOdd_scale _

/-! ### The error of the rows -/

/-- The pointwise error of the rows of a field of a block at a node: the error `qRowsError` of
the entry rows, `oddRowError` of the field rows, `ballRowError` of the table rows, the caps
`2` and `12`, and the bound `2^55 / 2^47 + ballRowError` of the exact tables. -/
def oddCrossRho : ℝ :=
  tableRowErr qRowsError oddRowError (ballRowError (2 ^ 115) 300 111 59 60 6) 2 12
    (2 ^ 55 / 2 ^ 47 + ballRowError (2 ^ 115) 300 111 59 60 6)

/-- The error of the rows of the family is the error of a block whose fields have absolute
numerators of at most `2¹¹⁵` on the grid `2⁻¹¹¹`, with the rounding `2⁵⁹`, the scale `2^-6`
and the cap `2⁵⁵`: the two expressions differ by the cast of the cap. -/
theorem oddCrossRho_eq : oddCrossRho = crossBlockRho (2 ^ 115) 111 59 6 (2 ^ 55) := by
  unfold oddCrossRho crossBlockRho
  rw [Nat.cast_pow, Nat.cast_ofNat]

/-- The pointwise error of the rows is nonnegative: `crossBlockRho_nonneg` at the numbers of
the family. -/
theorem oddCrossRho_nonneg : 0 ≤ oddCrossRho := by
  rw [oddCrossRho_eq]
  exact crossBlockRho_nonneg _ _ _ _ _

/-! ### The node -/

/-- **The kernel of the cross pairs at a node of the rule.** At node `i` of panel `p` of the
rule with `40` panels, for a block `g`, if the flag of `oddCrossOut g p i` is `1` and the
test `oddCrossAbsOk g p i` of the table sums passes, then for an eigenfunction `a < 25` and a
stored field `b = 5 g + t`, `t < 5`, the value `K` of the pair `(a, 25 + t)` is within
`oddCrossRE + √6 oddCrossRho (√(K_aa + oddCrossRE) + √(K_bb + oddCrossRE)) + 6 oddCrossRho²` of
`2π ∫₀^π 2^-6 ⟨Q ψ̄_a, Φ_b⟩ sin θ dθ` at the radius of the node, and the two diagonal values
plus `oddCrossRE` are nonnegative. It is `crossBlock_node_cs` for the block of the five odd
inverse fields `5 g + t`. -/
theorem oddCross_node_cs {g p : ℕ} (hp : p < 40) (i : Fin 32)
    (hflag : slot 128 (30 * (30 + 1)) (oddCrossOut g p i) = 1)
    (habs : oddCrossAbsOk g p i = true) (a : Fin 25) (t : Fin 5) {b : Fin 25}
    (hb : (b : ℕ) = 5 * g + t) :
    |tabPairValue 30 (oddCrossOut g p i) a (25 + (t : ℕ)) -
        2 * π * ∫ θ in (0 : ℝ)..π,
          oddCrossFun 6 a b (point (radialRule.panelNode 0 32 40 p i) θ 0) * sin θ| ≤
      oddCrossRE + √6 * (oddCrossRho * √(tabPairValue 30 (oddCrossOut g p i) a a +
          oddCrossRE) +
        oddCrossRho * √(tabPairValue 30 (oddCrossOut g p i) (25 + (t : ℕ)) (25 + (t : ℕ)) +
          oddCrossRE)) +
        6 * oddCrossRho * oddCrossRho ∧
    0 ≤ tabPairValue 30 (oddCrossOut g p i) a a + oddCrossRE ∧
    0 ≤ tabPairValue 30 (oddCrossOut g p i) (25 + (t : ℕ)) (25 + (t : ℕ)) + oddCrossRE := by
  have ht := t.isLt
  have hg : g < 5 := by
    have hb25 := b.isLt
    omega
  rw [oddCrossOut_eq] at hflag
  rw [oddCrossAbsOk_eq] at habs
  have h := crossBlock_node_cs (n := 5) (w := 186) (r := 59) (D := 111) (d := 2 ^ 110)
    (S := 2 ^ 115) (σ := 6) (sh := 71) (cap := 2 ^ 55)
    (radOf := fun t ↦ rad (5 * g + t)) (swOf := fun t ↦ sw (5 * g + t))
    (Bof := oddBlockField g)
    (fun _ hs ↦ fieldRows_oddBlockField hg hs) (fun s _ ↦ oddBlockField_scale g s)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun s hs ↦ fieldAbsSum_check (5 * g + s) (by omega))
    (Nat.pow_le_pow_right (by norm_num) (by norm_num)) hp i hflag habs a ht ht
  rw [oddCrossOut_eq, oddCrossFun_eq, ← oddBlockField_eq hb, oddCrossRho_eq]
  exact h

/-! ### The integral over the ball -/

/-- **The integral of a cross pair from the node family.** Let the flag of the kernel be `1`
and the test of the table sums pass at all `1280` nodes of the block `g`. Then for an
eigenfunction `a` and a stored field `b = 5 g + t` the integral
`∫_{B(0,32)} 2^-6 ⟨Q ψ̄_a, Φ_b⟩` is within
`tabGramError oddCrossRE oddCrossRho G_aa G_bb + 2π / (10^7 · 2^6)` of `G_ab`, with
`G = tabGramValue 30` of the outputs of the block. It is
`abs_integral_ball_crossBlock_sub_le` for the block of the five odd inverse fields `5 g + t`,
whose absolute numerators add up to at most `2¹¹⁵` on the grid `2⁻¹¹¹`; the constants of the
rule are no hypothesis. -/
theorem abs_integral_ball_oddCross_sub_le {g : ℕ}
    (hflags : ∀ p < 40, ∀ i < 32, slot 128 (30 * (30 + 1)) (oddCrossOut g p i) = 1)
    (habs : ∀ p < 40, ∀ i < 32, oddCrossAbsOk g p i = true) (a : Fin 25) (t : Fin 5)
    {b : Fin 25} (hb : (b : ℕ) = 5 * g + t) :
    |(∫ x in ball (0 : ℝ^3) 32, oddCrossFun 6 a b x) -
        tabGramValue 30 (oddCrossOut g) a (25 + (t : ℕ))| ≤
      tabGramError oddCrossRE oddCrossRho (tabGramValue 30 (oddCrossOut g) a a)
          (tabGramValue 30 (oddCrossOut g) (25 + (t : ℕ)) (25 + (t : ℕ))) +
        2 * π * (1 / (10 ^ 7 * 2 ^ 6)) := by
  have ht := t.isLt
  have hg : g < 5 := by
    have hb25 := b.isLt
    omega
  rw [oddCrossOut_eq] at hflags
  rw [oddCrossAbsOk_eq] at habs
  have h := abs_integral_ball_crossBlock_sub_le (n := 5) (w := 186) (r := 59) (D := 111)
    (d := 2 ^ 110) (S := 2 ^ 115) (σ := 6) (sh := 71) (cap := 2 ^ 55)
    (radOf := fun t ↦ rad (5 * g + t)) (swOf := fun t ↦ sw (5 * g + t))
    (Bof := oddBlockField g)
    (fun _ hs ↦ fieldRows_oddBlockField hg hs) (fun s _ ↦ oddBlockField_scale g s)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun s hs ↦ fieldAbsSum_check (5 * g + s) (by omega))
    (Nat.pow_le_pow_right (by norm_num) (by norm_num)) (by norm_num) hflags habs a ht ht
  rw [oddCrossOut_eq, oddCrossFun_eq, ← oddBlockField_eq hb, oddCrossRho_eq]
  exact h

/-! ### The entry of the cross matrix -/

/-- **The entries of the cross matrix are integrals over the ball**:
`X_ab = ∫ ⟨q_a, Φ_b⟩ = (λ̄_a)⁻¹ · 2^6 ∫_Ω 2^-6 ⟨Q ψ̄_a, Φ_b⟩`, with the smooth function
`oddPsiFun a` of the retained odd eigenfunction: `Q` vanishes outside `Ω = B(0, 32)`, where
`ψ̄_a` is its smooth function almost everywhere. -/
theorem crossQPhiRawOdd_eq (a b : Fin 25) :
    crossQPhiRawOdd a b =
      (oddEigenTable.eigenvalue a)⁻¹ *
        (2 ^ 6 * ∫ x in ball (0 : ℝ^3) 32, oddCrossFun 6 a b x) := by
  have h := PDE.Analysis.integral_inner_smul_apply_left_eq_setIntegral (μ := volume)
    (A := fun x ↦ ⇑(Q x)) Q_apply_eq_zero_of_notMem_ball (oddEigenTable.eigenvalue a)⁻¹
    (psiOdd_ae a) (Filter.EventuallyEq.refl _ (rawInverseOdd b).cartesianVelocity)
  have hI : (2 : ℝ) ^ 6 * ∫ x in ball (0 : ℝ^3) 32, oddCrossFun 6 a b x =
      ∫ x in ball (0 : ℝ^3) 32,
        ⟪Q x (oddPsiFun a x), (rawInverseOdd b).cartesianVelocity x⟫ := by
    unfold oddCrossFun
    rw [integral_div]
    ring
  rw [hI]
  simp only [crossQPhiRawOdd, Matrix.of_apply]
  exact h

end NavierStokes.Nonuniqueness.Exact.November
