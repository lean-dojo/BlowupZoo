/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.RowPrograms
public import NavierStokes.Nonuniqueness.Ball.QGram.NodeChain

/-!
# The rows of the fields of a sector at a node, for any table of coordinates

## Motivation

At a node `s = u / v` of the radial rule, level 8's kernel `gramPsiSums` computes for every
retained eigenfunction `ψ̄_a` of Hou, Wang and Yang (arXiv:2509.25116v3, Section 6.3, pp. 63-64)
and every component `I` of the spherical frame a row of `199` integers. What do these integers
have to do with the field, when the coordinates of the fields on the ball modes are not level
8's own table?

## The idea

A field is a combination `∑_k C_{k a} ψ_k` of the Bessel fields of a sector. At radius `32 s`
and polar angle `θ` its frame component `I` is `∑_k C_{k a} R_k(32 s) A_k(θ)`, with a radial
factor and an angular factor of each mode (`RowSector.frame`). The kernel reads a table of the
radial factors at the node, integer numerators `N_{k a} ≈ 2⁹⁶ C_{k a}` and integer weights of the
modes, forms the radial combination of each group of modes of one kind and degree, rounds it,
multiplies it with the rounded cosine or sine coefficients of the angular factor of the group,
adds up and rounds once more. The result is a two-sided row on the grid `2⁻⁵⁶`.

The error has five sources: the last rounding, the rounding of the groups, the node values and
the weights, the rounding of the angular coefficients, and the distance `δ` between `N / 2⁹⁶`
and `C`. Each is bounded per mode by level 8's lemmas, which do not mention its eigenvectors.
The sums over the modes are three sums of natural numbers that the kernel can check for a given
table. So the row, read as a trigonometric sum, is within an explicit `ε` of `1 / √(2/π)` times
the frame component, at every angle. The factor `1 / √(2/π) = √(π/2)` is there because the
kernel's weights are the frame weights divided by `√(2/π)`.

## Main results

All for every sector with its facts (`RowSector.Valid`), every table of numerators and every
table of coordinates within `δ` of them (scope: all), except the last item.

* `RowSector`, `RowSector.Valid`: the mode side of a sector and the facts about it.
* `RowSector.frame`: frame component `I` of the combination `∑_k C k a ψ_k` at `(r, θ)`.
* `RowSector.groupData`, `RowSector.Data`: the group list of the sector for a table of
  numerators, and what it means for a `GramData` to hold it.
* `RowSector.psiError`: the error bound `ε`.
* `RowSector.Valid.groupData_ok`, `RowSector.Valid.nodeInputs`, `RowSector.Valid.nodeInputs_of`:
  the group rows satisfy level 8's `GroupRowsOk`, and the data are inputs of its node kernel,
  alone or with entry rows and a moment row.
* `RowSector.Valid.fieldRow_eq`: the row `fieldRow D.F a (tri (gramPsiSums D row0 row1).1 I)` is
  the packed row of `psiModel`, when the guard of `gramPsiSums` passes.
* `RowSector.Valid.abs_fieldTrig_sub_le`: the trigonometric sum of that row is within `psiError`
  of `1 / √(2/π)` times `frame`, at every angle.
* `RowSector.Valid.fieldRow_spec`: the two together, at the node rows of the sector.
* `evenRows`, `oddRows`, `evenRows_valid`, `oddRows_valid` (two examples): the `1257` even and
  the `1260` odd modes of the ball of radius `32` with level 8's tables.

## Relations

The kernel is level 8's `gramPsiSums`, `fieldRow` (`Ball/QGram/Kernel.lean`). The proofs follow
level 8's `abs_trigSum_oddPsi_sub_le` and `abs_trigSum_evenPsi_sub_le`
(`Ball/QGram/FieldRowsError.lean`) line by line, with the table as an argument, and use its
`abs_trigSum_groups_sub_le`, `abs_modeTerm_sub_le`, `abs_frameRadial_div_le`,
`abs_zShift_psiCoeff_sub_le`, `basisFrameAngular_eq_trigSum`, and `fieldRow_node_eq`
(`Ball/QGram/NodeSound.lean`), `fieldTrig_psiModel_mod` (`Ball/QGram/NodeChain.lean`). The facts
of the two sectors are level 8's `evenMode_data`,
`evenGroup_mode`, `abs_evenNode_sub_le`, `evenWeight_spec`, `evenGroupList_ok` and their odd
twins. `NovemberFieldRows.lean` applies the theorem to the eigenvectors of `eig.mat`.

## What stays open

* Level 8's two theorems are the case `δ = 0` of `abs_trigSum_sub_le` for its own tables, with
  `psiScale * oddFrame = 1 / √(2/π) * oddRows.frame` for the coordinates `oddEigenvectors`. They
  are not derived here.
* The bound `∑_I |row_I| ≤ α` of the rows, which level 8 reads from the flag of its node kernel
  `gramNodeOut`, is not part of this module. The kernel `forcingNodeOut` has the guard (cap
  `ac`), and `nodeOut_bounds` with `sum_abs_field_real` gives the bound from its flag.
-/

@[expose] public noncomputable section

open Real Finset CAS.Numerics PDE.Analysis PDE.Analysis.SpecialFunctions
open CAS.Analysis.SpecialFunctions
open PDE.Fluid.Stokes.Ball
open NavierStokes.Nonuniqueness.Ball

namespace NavierStokes.Nonuniqueness.Exact.Forcing

/-! ### Two inequalities on the line -/

/-- `|N / 2 ^ 96|` for an integer `N` is `N.natAbs / 2 ^ 96`. -/
theorem abs_intCast_div (N : ℤ) : |(N : ℝ) / 2 ^ 96| = ((N.natAbs : ℕ) : ℝ) / 2 ^ 96 := by
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 96), Nat.cast_natAbs, Int.cast_abs]

/-- Replacing a coefficient: if `x` is within `e` of `n b` and `|n - c| |b| ≤ d`, then `x` is
within `e + d` of `c b`. -/
theorem abs_sub_mul_le_of_coeff {x n c b e d : ℝ} (h1 : |x - n * b| ≤ e)
    (h2 : |n - c| * |b| ≤ d) : |x - c * b| ≤ e + d := by
  have e1 : x - c * b = (x - n * b) + (n - c) * b := by ring
  rw [e1]
  refine (abs_add_le _ _).trans (add_le_add h1 ?_)
  rw [abs_mul]
  exact h2

/-- **The weight of one mode in the error of a row.** For a numerator of size `V`, a weight
`w ≤ W`, an amplitude `A`, a degree `d ≥ 1`, a node error `η` and a coordinate error `δ`, the
contribution of the mode to the error is at most three terms: `η (1 + 2⁻⁵⁶) V W d` for the node
values, `(1 + 2⁻⁶³) 2⁻⁵⁷ V W A (d + 1)` for the rounding of the angular coefficients and
`δ (1 + 2⁻⁶³)(1 + 2⁻⁵⁶) W A (d + 1)` for the coordinates. -/
theorem mode_weight_le {V w W A d η δ : ℝ} (hV : 0 ≤ V) (hw0 : 0 ≤ w) (hw : w ≤ W) (hA : 0 ≤ A)
    (hd : 1 ≤ d) (hη : 0 ≤ η) (hδ : 0 ≤ δ) :
    (V * w * η + δ * (w * (1 + 1 / 2 ^ 63) * A)) * (d + (d + 1) / 2 ^ 57) +
        (V + δ) * (w * (1 + 1 / 2 ^ 63) * A) * ((d + 1) / 2 ^ 57) ≤
      η * (1 + 1 / 2 ^ 56) * (V * (W * d)) + (1 + 1 / 2 ^ 63) / 2 ^ 57 * (V * (W * A * (d + 1))) +
        δ * ((1 + 1 / 2 ^ 63) * (1 + 1 / 2 ^ 56) * (W * A * (d + 1))) := by
  have hd0 : 0 ≤ d := by linarith
  have hW : 0 ≤ W := hw0.trans hw
  have hc : (0 : ℝ) ≤ 1 + 1 / 2 ^ 63 := by positivity
  have hν : 0 ≤ (d + 1) / 2 ^ 57 := by positivity
  have hlam : d + (d + 1) / 2 ^ 57 ≤ d * (1 + 1 / 2 ^ 56) := by
    have h2 : (d + 1) / 2 ^ 57 ≤ 2 * d / 2 ^ 57 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h3 : d + 2 * d / 2 ^ 57 = d * (1 + 1 / 2 ^ 56) := by ring
    linarith
  have hμ : d + (d + 1) / 2 ^ 57 + (d + 1) / 2 ^ 57 ≤ (d + 1) * (1 + 1 / 2 ^ 56) := by
    have h3 : (d + 1) * (1 + 1 / 2 ^ 56) - (d + (d + 1) / 2 ^ 57 + (d + 1) / 2 ^ 57) = 1 := by
      ring
    linarith
  have hwc : w * (1 + 1 / 2 ^ 63) * A ≤ W * (1 + 1 / 2 ^ 63) * A :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw hc) hA
  have t1 : V * w * η * (d + (d + 1) / 2 ^ 57) ≤ V * W * η * (d * (1 + 1 / 2 ^ 56)) :=
    mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hV) hη) hlam
      (by positivity) (by positivity)
  have t2 : δ * (w * (1 + 1 / 2 ^ 63) * A) * (d + (d + 1) / 2 ^ 57 + (d + 1) / 2 ^ 57) ≤
      δ * (W * (1 + 1 / 2 ^ 63) * A) * ((d + 1) * (1 + 1 / 2 ^ 56)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hwc hδ) hμ (by positivity) (by positivity)
  have t3 : V * (w * (1 + 1 / 2 ^ 63) * A) * ((d + 1) / 2 ^ 57) ≤
      V * (W * (1 + 1 / 2 ^ 63) * A) * ((d + 1) / 2 ^ 57) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwc hV) hν
  calc (V * w * η + δ * (w * (1 + 1 / 2 ^ 63) * A)) * (d + (d + 1) / 2 ^ 57) +
        (V + δ) * (w * (1 + 1 / 2 ^ 63) * A) * ((d + 1) / 2 ^ 57)
      = V * w * η * (d + (d + 1) / 2 ^ 57) +
          δ * (w * (1 + 1 / 2 ^ 63) * A) * (d + (d + 1) / 2 ^ 57 + (d + 1) / 2 ^ 57) +
          V * (w * (1 + 1 / 2 ^ 63) * A) * ((d + 1) / 2 ^ 57) := by ring
    _ ≤ V * W * η * (d * (1 + 1 / 2 ^ 56)) +
          δ * (W * (1 + 1 / 2 ^ 63) * A) * ((d + 1) * (1 + 1 / 2 ^ 56)) +
          V * (W * (1 + 1 / 2 ^ 63) * A) * ((d + 1) / 2 ^ 57) :=
        add_le_add (add_le_add t1 t2) t3
    _ = _ := by ring

/-! ### A sector and its facts -/

/-- **The mode side of a sector of ball modes**, as level 8's kernel of the rows of the fields
reads it: the stored modes, their exact roots, bounds of their amplitudes and weights, the
groups of modes of one kind and degree, and the rows of the radial factors at a point `u / v`.
Nothing here depends on a table of eigenvectors. -/
structure RowSector (N : ℕ) where
  /-- The stored mode `k`: kind, degree and numerator of the stored root. -/
  mode : ℕ → RadialMode
  /-- The exact root of mode `k`. -/
  root : Fin N → ℝ
  /-- A bound of the amplitude of mode `k`, in units of `2 ^ (-20)`. -/
  amp : ℕ → ℕ
  /-- A bound of the weight `wfixOf` of mode `k`, in units of `2 ^ (-64)`. -/
  weight : ℕ → ℕ
  /-- The groups of consecutive modes of one kind and degree. -/
  groups : List ModeGroup
  /-- The row of the radial factors of all modes, component `c`, at `s = u / v`: signed slots of
  `80` bits on the grid `2 ^ (-48)`. -/
  nodeRow : ℕ → ℕ → ℕ → ℕ

namespace RowSector

variable {N : ℕ} (𝒮 : RowSector N)

/-- **The facts about a sector** that the rows of the fields need, for the spread stride `S` and
the field stride `F` of the kernel: the strides fit, the groups tile the modes and hold modes of
their kind and degree, every mode passes level 8's check of the radial evaluation, the exact
root is within `2 ^ (-64)` of the stored one, the amplitudes and weights are bounded, and the
node rows hold the reduced radial factors within `nodeEta` units of `2 ^ (-48)`. -/
structure Valid (S F : ℕ) : Prop where
  /-- The spread stride and the field stride have the same bit length. -/
  sf : 80 * S = 256 * F
  /-- The field stride is positive. -/
  f_pos : 0 < F
  /-- The field stride is below `100`. -/
  f_lt : F < 100
  /-- The groups follow each other from mode `0` to mode `N`. -/
  tile : groupsTile 𝒮.groups 0 N = true
  /-- The sizes and degrees of the groups fit the strides. -/
  facts : groupFactsOk S N F 𝒮.groups = true
  /-- There are at most `128` groups. -/
  ngroups : 𝒮.groups.length ≤ 128
  /-- A mode of a group has the kind and the degree of the group. -/
  group_mode : ∀ g ∈ 𝒮.groups, ∀ j < g.size,
    (𝒮.mode (g.start + j)).kind = g.kind ∧ (𝒮.mode (g.start + j)).degree = g.degree
  /-- Every mode passes the check of the radial evaluation. -/
  check : ∀ k < N, radialModeCheck radialRootExponent radialTailBits radialTermsMax
    radialPowerCount (𝒮.mode k) = true
  /-- The exact root is within `2 ^ (-64)` of the stored root. -/
  root_near : ∀ k (hk : k < N), (𝒮.mode k).numerator ≠ 0 →
    |𝒮.root ⟨k, hk⟩ - (𝒮.mode k).root radialRootExponent| < radialRootError
  /-- The stored numerator is `0` exactly for the root `0`. -/
  root_zero : ∀ k (hk : k < N), (𝒮.mode k).numerator = 0 ↔ 𝒮.root ⟨k, hk⟩ = 0
  /-- A stored numerator other than `0` is above `1`. -/
  one_lt : ∀ k < N, (𝒮.mode k).numerator ≠ 0 → 1 < (𝒮.mode k).numerator
  /-- The amplitude bound of each mode. -/
  amp_le : ∀ k < N, radialAmpBound (𝒮.mode k) ≤ (𝒮.amp k : ℚ) / 2 ^ 20
  /-- The stored weight bounds the weight of each mode. -/
  weight_le : ∀ k < N, wfixOf (𝒮.mode k) ≤ 𝒮.weight k
  /-- The node rows hold the reduced radial factors within `nodeEta` units of `2 ^ (-48)`. -/
  node : ∀ {u v : ℕ}, 0 < v → u ≤ v → ∀ k (hk : k < N) (I : Fin 3),
    |(nodeValue (𝒮.nodeRow (compRow I) u v) k : ℝ) -
      2 ^ 48 * radialFactorReduced (𝒮.mode k) (𝒮.root ⟨k, hk⟩) (compRow I) ((u : ℝ) / v)| ≤
        nodeEta

/-! ### The field, the kernel data and the error bound -/

/-- **Frame component `I`, at radius `r` and polar angle `θ`, of the combination
`∑_k C k a ψ_k`** of the Bessel fields `ψ_k = besselBasis 32` of the sector: the sum over the
modes of the coordinate times the radial factor times the angular factor. -/
def frame {m : ℕ} (C : Fin N → Fin m → ℝ) (a : Fin m) (r θ : ℝ) (I : Fin 3) : ℝ :=
  ∑ k : Fin N, C k a * (basisFrameRadial 32 (𝒮.mode k).kind (𝒮.mode k).degree (𝒮.root k) r I *
    basisFrameAngular (𝒮.mode k).kind (𝒮.mode k).degree θ I)

/-- The coefficients of the group row of `g` for the numerators `num`: `nF` fields at the field
stride `F`. -/
def cwOf (num : ℕ → ℕ → ℤ) (F nF : ℕ) (g : ModeGroup) : ℕ → ℤ :=
  groupCwCoeff (rowCw 𝒮.mode num) F nF g.start g.size

/-- The groups of the sector with their coefficient rows for the numerators `num` and the
angular rows of their degree: the group list that a `GramData` of the sector holds. -/
def groupData (num : ℕ → ℕ → ℤ) (F nF : ℕ) : List (ModeGroup × ℤ × ℤ × ℤ) :=
  groupRows 𝒮.groups (rowCw 𝒮.mode num) F nF

/-- **The sector data of the kernel hold the sector**: `D` has the group list of the sector for
the numerators `num`, the strides `F` and `S`, at most `F` fields, and every coefficient
`num k a · wfixOf` of a mode in a field is at most `2 ^ 163` in absolute value. -/
structure Data (S F : ℕ) (num : ℕ → ℕ → ℤ) (D : GramData) : Prop where
  /-- The groups of `D` are the groups of the sector with their rows. -/
  groups : D.groups = 𝒮.groupData num F D.nFields
  /-- The field stride of `D`. -/
  stride : D.F = F
  /-- The spread stride of `D`. -/
  spread : D.S = S
  /-- The fields fit the field stride. -/
  fields_le : D.nFields ≤ F
  /-- The coefficients fit the slots of the group rows. -/
  cw_le : ∀ k < N, ∀ a < D.nFields, |rowCw 𝒮.mode num k a| ≤ 2 ^ 163

/-- The term of mode `k` of the exact radial combination of field `a`: the coordinate times the
radial factor `I` of the mode at radius `r`, over `√(2 / π)`. -/
def modeVal {m : ℕ} (C : Fin N → Fin m → ℝ) (a : Fin m) (r : ℝ) (I : Fin 3) (k : ℕ) : ℝ :=
  if h : k < N then C ⟨k, h⟩ a *
    (basisFrameRadial 32 (𝒮.mode k).kind (𝒮.mode k).degree (𝒮.root ⟨k, h⟩) r I / √(2 / π))
  else 0

/-- The error bound of mode `k` in a rounded radial combination of field `a`: the node value and
the weight, and the distance `δ` of the numerator from the coordinate. -/
def err1 (num : ℕ → ℕ → ℤ) (δ : ℝ) (a k : ℕ) : ℝ :=
  |(num k a : ℝ) / 2 ^ 96| * ((wfixOf (𝒮.mode k) : ℝ) / 2 ^ 64) *
      (nodeEta / 2 ^ 48 + 1 / 2 ^ 63) +
    δ * ((wfixOf (𝒮.mode k) : ℝ) / 2 ^ 64 * (1 + 1 / 2 ^ 63) * ((𝒮.amp k : ℝ) / 2 ^ 20))

/-- The size bound of mode `k` in the exact radial combination of field `a`. -/
def err2 (num : ℕ → ℕ → ℤ) (δ : ℝ) (a k : ℕ) : ℝ :=
  (|(num k a : ℝ) / 2 ^ 96| + δ) *
    ((wfixOf (𝒮.mode k) : ℝ) / 2 ^ 64 * (1 + 1 / 2 ^ 63) * ((𝒮.amp k : ℝ) / 2 ^ 20))

/-- **The error bound of the rows of the fields**: `199 · 2⁻⁵⁷` for the last rounding; `2⁻⁵⁷` per
group times the absolute sum of its angular row, with `∑_g l_g` the sum of the degrees of the
groups; the node and weight errors `nodeEta · 2⁻⁴⁸ + 2⁻⁶³` times the bound `s1 / 100` of
`∑ₖ |N_{k a}| 2⁻⁹⁶ w_k l_k`; the rounding `2⁻⁵⁷` of the angular coefficients times the bound
`s2` of `∑ₖ |N_{k a}| 2⁻⁹⁶ w_k a_k (l_k + 1)`, with the numerators `N`; and the distance `δ` of
the numerators from the coordinates times the bound `s3` of `∑ₖ w_k a_k (l_k + 1)`. For `δ = 0`
it is level 8's `oddPsiError`
(`s1 = 1007`, `s2 = 4566`) and `evenPsiError` (`s1 = 5514`, `s2 = 19740`). -/
def psiError (s1 s2 s3 : ℕ) (δ : ℝ) : ℝ :=
  199 / 2 ^ 57 +
    ((((𝒮.groups.map (·.degree)).sum : ℕ) : ℝ) +
      ((((𝒮.groups.map (·.degree)).sum : ℕ) : ℝ) + (𝒮.groups.length : ℝ)) / 2 ^ 57) / 2 ^ 57 +
    ((nodeEta / 2 ^ 48 + 1 / 2 ^ 63) * (1 + 1 / 2 ^ 56) * (s1 / 100) +
      (1 + 1 / 2 ^ 63) / 2 ^ 57 * s2 + δ * ((1 + 1 / 2 ^ 63) * (1 + 1 / 2 ^ 56) * s3))

/-- The error bound of a mode in a rounded combination is not negative. -/
theorem err1_nonneg (num : ℕ → ℕ → ℤ) {δ : ℝ} (hδ : 0 ≤ δ) (a k : ℕ) :
    0 ≤ 𝒮.err1 num δ a k := by
  have := nodeEta_nonneg
  unfold err1
  positivity

/-- The size bound of a mode in a combination is not negative. -/
theorem err2_nonneg (num : ℕ → ℕ → ℤ) {δ : ℝ} (hδ : 0 ≤ δ) (a k : ℕ) :
    0 ≤ 𝒮.err2 num δ a k := by
  unfold err2
  positivity

/-- The error bound of the rows is not negative, for `δ ≥ 0`. -/
theorem psiError_nonneg (s1 s2 s3 : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ 𝒮.psiError s1 s2 s3 δ := by
  have := nodeEta_nonneg
  unfold psiError
  positivity

end RowSector

/-! ### What the three tests give -/

/-- A row of coefficients that passes `cwRowOk` is bounded by `2 ^ 163`. -/
theorem abs_le_of_cwRowOk {cw : ℕ → ℕ → ℤ} {m k : ℕ} (h : cwRowOk cw m k = true) {a : ℕ}
    (ha : a < m) : |cw k a| ≤ 2 ^ 163 := by
  have h' := Nat.le_of_ble_eq_true (natAll_spec h ha)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h'

/-- A field that passes `fieldSumsOk` has its two weighted sums below the bounds. -/
theorem sums_le_of_fieldSumsOk {num : ℕ → ℕ → ℤ} {N : ℕ} {W A d : ℕ → ℕ} {s1 s2 a : ℕ}
    (h : fieldSumsOk num N W A d s1 s2 a = true) :
    100 * ∑ k ∈ range N, (num k a).natAbs * (W k * d k) ≤ s1 * 2 ^ 160 ∧
      ∑ k ∈ range N, (num k a).natAbs * (W k * A k * (d k + 1)) ≤ s2 * 2 ^ 180 := by
  unfold fieldSumsOk at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  rw [natSum_eq_sum, natSum_eq_sum] at h
  exact h

/-- Modes that pass `weightSumOk` have the sum of their weights below the bound. -/
theorem sum_le_of_weightSumOk {N : ℕ} {W A d : ℕ → ℕ} {s3 : ℕ}
    (h : weightSumOk N W A d s3 = true) :
    ∑ k ∈ range N, W k * A k * (d k + 1) ≤ s3 * 2 ^ 84 := by
  unfold weightSumOk at h
  rw [Nat.ble_eq, natSum_eq_sum] at h
  exact h

namespace RowSector.Valid

variable {N : ℕ} {𝒮 : RowSector N} {S F m : ℕ}

/-! ### The kernel rows -/

/-- **The group rows of a sector satisfy level 8's conditions.** For coefficients bounded by
`2 ^ 163`, every entry of `groupData` has the rows that `GroupRowsOk` asks for, and its group is
shorter than the spread stride. -/
theorem groupData_ok (h𝒮 : 𝒮.Valid S F) {num : ℕ → ℕ → ℤ} {nF : ℕ}
    (hcw : ∀ k < N, ∀ a < nF, |rowCw 𝒮.mode num k a| ≤ 2 ^ 163) :
    ∀ gc ∈ 𝒮.groupData num F nF,
      GroupRowsOk F N (𝒮.cwOf num F nF gc.1) (angA0Of gc.1) (angA1Of gc.1) gc ∧
        gc.1.size < S := by
  intro gc hgc
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hgc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := groupFactsOk_mem h𝒮.facts hg
  refine ⟨⟨h1, h2, h3, h4, ?_, fun x ↦ ?_, ?_, ?_, ?_, ?_⟩, h5⟩
  · dsimp only
    exact groupCwRow_eq (rowCw 𝒮.mode num) F nF g.start g.size
  · dsimp only
    unfold RowSector.cwOf groupCwCoeff
    split_ifs with hx
    · exact hcw _ (lt_of_le_of_lt (Nat.add_le_add_left (Nat.sub_le _ _) _) (by omega)) _ hx.2
    · simp
  · dsimp only
    exact angRowZ_eq false g.degree
  · dsimp only
    exact angRowZ_eq true g.degree
  · exact abs_angCoeff56_le false (l := g.degree) h6 (by omega)
  · exact abs_angCoeff56_le true (l := g.degree) h6 (by omega)

/-- Every group of `groupData` ends within the `N` modes. -/
theorem groupData_end (h𝒮 : 𝒮.Valid S F) (num : ℕ → ℕ → ℤ) (nF : ℕ) :
    ∀ gc ∈ 𝒮.groupData num F nF, gc.1.start + gc.1.size ≤ N := by
  intro gc hgc
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hgc
  exact (groupFactsOk_mem h𝒮.facts hg).2.2.2.1

/-- **The sector data are inputs of level 8's node kernel.** The five conditions of `NodeInputs`
about the entry rows and the moment row hold for zero rows, so the lemmas of level 8 about
`gramPsiSums` and `fieldRow`, which are stated for `NodeInputs`, apply to the sector data alone.
-/
theorem nodeInputs (h𝒮 : 𝒮.Valid S F) {num : ℕ → ℕ → ℤ} {D : GramData}
    (hD : 𝒮.Data S F num D) {row0 row1 : ℕ} (h0 : row0 < 2 ^ (80 * N))
    (h1 : row1 < 2 ^ (80 * N)) :
    NodeInputs D N ⟨0, 0, 0, 0, 0, 0⟩ 0 row0 row1 (𝒮.cwOf num F D.nFields) angA0Of angA1Of
      (fun _ _ ↦ 0) (fun _ ↦ 0) where
  sf := by rw [hD.spread, hD.stride]; exact h𝒮.sf
  f_pos := by rw [hD.stride]; exact h𝒮.f_pos
  f_lt := by rw [hD.stride]; exact h𝒮.f_lt
  n_le := by rw [hD.stride]; exact hD.fields_le
  rows0 := h0
  rows1 := h1
  groups := by
    intro gc hgc
    rw [hD.groups] at hgc
    rw [hD.stride, hD.spread]
    exact h𝒮.groupData_ok hD.cw_le gc hgc
  ngroups := by
    rw [hD.groups, RowSector.groupData, groupRows, List.length_map]
    exact h𝒮.ngroups
  q_eq := fun s ↦ by simp [Six.get]
  q_fits := fun _ ↦ zFits_of_abs_le (g := 0) (by norm_num) fun _ _ ↦ by simp
  q_supp := fun _ _ _ ↦ rfl
  μ_eq := (zPack_zero 128 1597).symm
  μ_le := fun _ ↦ by norm_num

/-- **The sector data with entry rows and a moment row are inputs of level 8's node kernel.**
The conditions of `NodeInputs` about the sector data hold by `nodeInputs`; the five about the
entry rows `q` and the moment row `μ` are the hypotheses. A node program that pairs the rows of
the fields with rows of another matrix gets its `NodeInputs` from this. -/
theorem nodeInputs_of (h𝒮 : 𝒮.Valid S F) {num : ℕ → ℕ → ℤ} {D : GramData}
    (hD : 𝒮.Data S F num D) {row0 row1 : ℕ} (h0 : row0 < 2 ^ (80 * N))
    (h1 : row1 < 2 ^ (80 * N)) {q : Six} {μ : ℤ} {Qc : Fin 6 → ℕ → ℤ} {μc : ℕ → ℤ}
    (hq : ∀ s, q.get s = zPack 128 601 (Qc s)) (hfit : ∀ s, ZFits 128 601 (Qc s))
    (hsupp : ∀ s x, 601 ≤ x → Qc s x = 0) (hμ : μ = zPack 128 1597 μc)
    (hμle : ∀ x, |μc x| ≤ 2 ^ 49) :
    NodeInputs D N q μ row0 row1 (𝒮.cwOf num F D.nFields) angA0Of angA1Of Qc μc where
  sf := (h𝒮.nodeInputs hD h0 h1).sf
  f_pos := (h𝒮.nodeInputs hD h0 h1).f_pos
  f_lt := (h𝒮.nodeInputs hD h0 h1).f_lt
  n_le := (h𝒮.nodeInputs hD h0 h1).n_le
  rows0 := h0
  rows1 := h1
  groups := (h𝒮.nodeInputs hD h0 h1).groups
  ngroups := (h𝒮.nodeInputs hD h0 h1).ngroups
  q_eq := hq
  q_fits := hfit
  q_supp := hsupp
  μ_eq := hμ
  μ_le := hμle

/-- **The row of a field is the packed row of its coefficients.** When the guard of
`gramPsiSums` passes at the node rows `row0`, `row1`, the row of frame component `I` of field
`a` that the kernel cuts out and rounds is the signed packing of the `199` coefficients
`psiModel`, on the grid `2 ^ (-56)`. -/
theorem fieldRow_eq (h𝒮 : 𝒮.Valid S F) {num : ℕ → ℕ → ℤ} {D : GramData}
    (hD : 𝒮.Data S F num D) {row0 row1 : ℕ} (h0 : row0 < 2 ^ (80 * N))
    (h1 : row1 < 2 ^ (80 * N)) (hg : (gramPsiSums D row0 row1).2 = true) {a : ℕ}
    (ha : a < D.nFields) (I : Fin 3) :
    fieldRow D.F a (tri (gramPsiSums D row0 row1).1 I) =
      zPack 128 199 (psiModel D row0 row1 (𝒮.cwOf num F D.nFields) angA0Of angA1Of a I) :=
  fieldRow_node_eq (h𝒮.nodeInputs hD h0 h1) hg
    (lt_of_lt_of_le ha (h𝒮.nodeInputs hD h0 h1).n_le) I

/-! ### The radial combinations of a group -/

/-- At radius `32 u / v`, a frame component of a mode that enters it is its frame weight times
the reduced radial factor at `u / v`. -/
theorem frame_eq (h𝒮 : 𝒮.Valid S F) {k : ℕ} (hk : k < N) {I : Fin 3}
    (hI : entersB (𝒮.mode k).kind I = true) {u v : ℕ} (hv : 0 < v) :
    basisFrameRadial 32 (𝒮.mode k).kind (𝒮.mode k).degree (𝒮.root ⟨k, hk⟩) (32 * u / v) I =
      radialFrameWeight (𝒮.mode k).kind (𝒮.root ⟨k, hk⟩) I *
        radialFactorReduced (𝒮.mode k) (𝒮.root ⟨k, hk⟩) (compRow I) ((u : ℝ) / v) := by
  have h := basisFrameRadial_eq_radialFactorReduced (𝒮.mode k)
    (radialModeCheck_numerator (h𝒮.check k hk)).2.2.1 (h𝒮.root_zero k hk) (32 * u / v) I
  rw [radialFrameComponent_of_enters hI,
    show (32 * (u : ℝ) / v) / 32 = (u : ℝ) / v by field_simp] at h
  exact h

/-- The radius `32 u / v` of a node lies in `[0, 32]`. -/
theorem radius_mem {u v : ℕ} (hv : 0 < v) (huv : u ≤ v) :
    (32 * (u : ℝ) / v) ∈ Set.Icc (0 : ℝ) 32 := by
  have hv' : (0 : ℝ) < v := by exact_mod_cast hv
  have huv' : (u : ℝ) ≤ v := by exact_mod_cast huv
  constructor
  · positivity
  · rw [div_le_iff₀ hv']; linarith

/-- **The rounded radial combination of a group.** For a group whose kind enters frame component
`I`, the rounded combination that the kernel forms from the node row, on the grid `2 ^ (-56)`,
is within `2 ^ (-57)` plus the sum of `err1` over the modes of the group of the exact
combination `∑ C_{k a} R_k(32 u / v) / √(2/π)`. -/
theorem abs_group_sub_le (h𝒮 : 𝒮.Valid S F) {num : ℕ → ℕ → ℤ} {C : Fin N → Fin m → ℝ} {δ : ℝ}
    (hnum : ∀ k (hk : k < N) (a : Fin m), |(num k a : ℝ) / 2 ^ 96 - C ⟨k, hk⟩ a| ≤ δ)
    {nF : ℕ} (hm : m ≤ nF) (hmF : m ≤ F) {u v : ℕ} (hv : 0 < v) (huv : u ≤ v) (a : Fin m)
    (I : Fin 3) {g : ModeGroup} (hg : g ∈ 𝒮.groups) (hI : entersB g.kind I = true) :
    |(uRound (𝒮.nodeRow (compRow I) u v) F (𝒮.cwOf num F nF g) g a : ℝ) / 2 ^ 56 -
        ∑ j ∈ range g.size, 𝒮.modeVal C a (32 * u / v) I (g.start + j)| ≤
      1 / 2 ^ 57 + ∑ j ∈ range g.size, 𝒮.err1 num δ a (g.start + j) := by
  set row := 𝒮.nodeRow (compRow I) u v
  obtain ⟨-, -, -, hend, -, -, -⟩ := groupFactsOk_mem h𝒮.facts hg
  have ha : (a : ℕ) < nF := lt_of_lt_of_le a.isLt hm
  have haF : (a : ℕ) < F := lt_of_lt_of_le a.isLt hmF
  have hs : (0 : ℝ) < √(2 / π) := Real.sqrt_pos.mpr (by positivity)
  have hgs : groupSumCoeff row g.start g.size F (𝒮.cwOf num F nF g) a =
      ∑ j ∈ range g.size, nodeValue row (g.start + j) * rowCw 𝒮.mode num (g.start + j) a := by
    unfold groupSumCoeff RowSector.cwOf groupCwCoeff
    refine sum_congr rfl fun j hj ↦ ?_
    rw [mem_range] at hj
    have h1 : (F * (g.size - 1 - j) + a) / F = g.size - 1 - j := by
      rw [Nat.mul_add_div h𝒮.f_pos, Nat.div_eq_of_lt haF, Nat.add_zero]
    have h2 : (F * (g.size - 1 - j) + a) % F = a := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt haF]
    rw [h1, h2, ite_eq_left ⟨by omega, ha⟩, show g.start + (g.size - 1 - (g.size - 1 - j)) =
      g.start + j by omega]
  have hround := abs_zShift_div_sub_le (g := 152) (by norm_num) 56
    (groupSumCoeff row g.start g.size F (𝒮.cwOf num F nF g) a)
  rw [show (152 + 56 : ℕ) = 208 from rfl, show (56 + 1 : ℕ) = 57 from rfl] at hround
  unfold uRound
  have hterm : ∀ j ∈ range g.size, |(nodeValue row (g.start + j) : ℝ) *
      (rowCw 𝒮.mode num (g.start + j) a : ℝ) / 2 ^ 208 -
        𝒮.modeVal C a (32 * u / v) I (g.start + j)| ≤ 𝒮.err1 num δ a (g.start + j) := by
    intro j hj
    have hj' := mem_range.mp hj
    have hk : g.start + j < N := by omega
    obtain ⟨hkind, -⟩ := h𝒮.group_mode g hg j hj'
    have hmd := h𝒮.check _ hk
    have hI' : entersB (𝒮.mode (g.start + j)).kind I = true := by
      rw [hkind]; exact hI
    have hnode := h𝒮.node hv huv _ hk I
    have hmt := abs_modeTerm_sub_le hmd (h𝒮.root_near _ hk) (h𝒮.root_zero _ hk).mp hI'
      (n := nodeValue row (g.start + j)) (N := num (g.start + j) a) hnode
    rw [← h𝒮.frame_eq hk hI' hv] at hmt
    have hb := abs_frameRadial_div_le (md := 𝒮.mode (g.start + j))
      (α := 𝒮.root ⟨g.start + j, hk⟩) (amp := 𝒮.amp (g.start + j)) (I := I)
      (r := 32 * u / v) hmd (h𝒮.root_near _ hk) (h𝒮.root_zero _ hk).mp (h𝒮.one_lt _ hk)
      (h𝒮.amp_le _ hk) hI' (radius_mem hv huv)
    have hδ := hnum _ hk a
    unfold RowSector.modeVal RowSector.err1 rowCw
    simp only [hk, ↓reduceDIte]
    refine abs_sub_mul_le_of_coeff hmt ?_
    rw [abs_div, abs_of_pos hs]
    exact mul_le_mul hδ hb (div_nonneg (abs_nonneg _) hs.le) ((abs_nonneg _).trans hδ)
  calc |(zShift 152 (groupSumCoeff row g.start g.size F (𝒮.cwOf num F nF g) a) : ℝ) / 2 ^ 56 -
        ∑ j ∈ range g.size, 𝒮.modeVal C a (32 * u / v) I (g.start + j)|
      ≤ |(zShift 152 (groupSumCoeff row g.start g.size F (𝒮.cwOf num F nF g) a) : ℝ) / 2 ^ 56 -
          (groupSumCoeff row g.start g.size F (𝒮.cwOf num F nF g) a : ℝ) / 2 ^ 208| +
        |(groupSumCoeff row g.start g.size F (𝒮.cwOf num F nF g) a : ℝ) / 2 ^ 208 -
          ∑ j ∈ range g.size, 𝒮.modeVal C a (32 * u / v) I (g.start + j)| := abs_sub_le _ _ _
    _ ≤ 1 / 2 ^ 57 + ∑ j ∈ range g.size, 𝒮.err1 num δ a (g.start + j) := by
        refine add_le_add hround ?_
        rw [hgs]
        push_cast
        rw [sum_div, ← sum_sub_distrib]
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum hterm)

/-- **The size of the exact radial combination of a group.** For a group whose kind enters frame
component `I`, the exact combination is at most the sum of `err2` over its modes. -/
theorem abs_group_le (h𝒮 : 𝒮.Valid S F) {num : ℕ → ℕ → ℤ} {C : Fin N → Fin m → ℝ} {δ : ℝ}
    (hnum : ∀ k (hk : k < N) (a : Fin m), |(num k a : ℝ) / 2 ^ 96 - C ⟨k, hk⟩ a| ≤ δ)
    {u v : ℕ} (hv : 0 < v) (huv : u ≤ v) (a : Fin m) (I : Fin 3) {g : ModeGroup}
    (hg : g ∈ 𝒮.groups) (hI : entersB g.kind I = true) :
    |∑ j ∈ range g.size, 𝒮.modeVal C a (32 * u / v) I (g.start + j)| ≤
      ∑ j ∈ range g.size, 𝒮.err2 num δ a (g.start + j) := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj ↦ ?_)
  obtain ⟨-, -, -, hend, -, -, -⟩ := groupFactsOk_mem h𝒮.facts hg
  have hj' := mem_range.mp hj
  have hk : g.start + j < N := by omega
  obtain ⟨hkind, -⟩ := h𝒮.group_mode g hg j hj'
  have hI' : entersB (𝒮.mode (g.start + j)).kind I = true := by
    rw [hkind]; exact hI
  have hs : (0 : ℝ) < √(2 / π) := Real.sqrt_pos.mpr (by positivity)
  have hb := abs_frameRadial_div_le (md := 𝒮.mode (g.start + j))
    (α := 𝒮.root ⟨g.start + j, hk⟩) (amp := 𝒮.amp (g.start + j)) (I := I)
    (r := 32 * u / v) (h𝒮.check _ hk) (h𝒮.root_near _ hk) (h𝒮.root_zero _ hk).mp
    (h𝒮.one_lt _ hk) (h𝒮.amp_le _ hk) hI' (radius_mem hv huv)
  have hδ := hnum _ hk a
  have hC : |C ⟨g.start + j, hk⟩ a| ≤ |(num (g.start + j) a : ℝ) / 2 ^ 96| + δ := by
    have h := abs_sub_abs_le_abs_sub (C ⟨g.start + j, hk⟩ a)
      ((num (g.start + j) a : ℝ) / 2 ^ 96)
    rw [abs_sub_comm] at h
    linarith
  unfold RowSector.modeVal RowSector.err2
  simp only [hk, ↓reduceDIte]
  rw [abs_mul, abs_div, abs_of_pos hs]
  exact mul_le_mul hC hb (div_nonneg (abs_nonneg _) hs.le) ((abs_nonneg _).trans hC)

/-- **The scaled frame component as a sum over the groups**: `1 / √(2/π)` times the frame
component is the sum over the groups of the exact radial combination times the two-sided sum of
the exact angular row of the degree of the group. Groups whose kind does not enter the component
contribute nothing. -/
theorem scale_mul_frame (h𝒮 : 𝒮.Valid S F) (C : Fin N → Fin m → ℝ) (a : Fin m) (r θ : ℝ)
    (I : Fin 3) :
    1 / √(2 / π) * 𝒮.frame C a r θ I = (𝒮.groups.map fun g ↦ (if entersB g.kind I then
      ∑ j ∈ range g.size, 𝒮.modeVal C a r I (g.start + j) else 0) *
        trigSum 99 (angExact (compIsSin I) g.degree) (compIsSin I) θ).sum := by
  set T : ℕ → ℝ := fun k ↦ 𝒮.modeVal C a r I k *
    basisFrameAngular (𝒮.mode k).kind (𝒮.mode k).degree θ I
  have h1 : 1 / √(2 / π) * 𝒮.frame C a r θ I = ∑ k ∈ range N, T k := by
    unfold RowSector.frame
    rw [mul_sum, Finset.sum_range]
    refine sum_congr rfl fun k _ ↦ ?_
    simp only [T, RowSector.modeVal, k.isLt, ↓reduceDIte, Fin.eta]
    ring
  rw [h1, ← Nat.Ico_zero_eq_range, ← sum_groups_eq h𝒮.tile T]
  congr 1
  refine List.map_congr_left fun g hg ↦ ?_
  obtain ⟨-, -, -, -, -, h6, h7⟩ := groupFactsOk_mem h𝒮.facts hg
  have hB := basisFrameAngular_eq_trigSum g.kind h7 θ I
  have hj : ∀ j ∈ range g.size, T (g.start + j) = 𝒮.modeVal C a r I (g.start + j) *
      basisFrameAngular g.kind g.degree θ I := fun j hj ↦ by
    obtain ⟨hkind, hdeg⟩ := h𝒮.group_mode g hg j (mem_range.mp hj)
    simp only [T, hkind, hdeg]
  rw [sum_congr rfl hj, ← sum_mul, hB]
  split_ifs <;> simp

/-! ### The sums over the modes -/

/-- **The sum of the errors over the modes from three sums of natural numbers.** If the two
weighted sums of the numerators of field `a` are at most `s1 / 100 · 2 ^ 160` and
`s2 · 2 ^ 180`, and the sum of the weights of the modes is at most `s3 · 2 ^ 84`, then the sum
over the modes in the error of the rows is at most the last three terms of `psiError`. -/
theorem sum_weights_le (h𝒮 : 𝒮.Valid S F) {num : ℕ → ℕ → ℤ} {δ : ℝ} (hδ : 0 ≤ δ) {a : ℕ}
    {s1 s2 s3 : ℕ}
    (hs1 : 100 * ∑ k ∈ range N, (num k a).natAbs * (𝒮.weight k * (𝒮.mode k).degree) ≤
      s1 * 2 ^ 160)
    (hs2 : ∑ k ∈ range N, (num k a).natAbs * (𝒮.weight k * 𝒮.amp k * ((𝒮.mode k).degree + 1)) ≤
      s2 * 2 ^ 180)
    (hs3 : ∑ k ∈ range N, 𝒮.weight k * 𝒮.amp k * ((𝒮.mode k).degree + 1) ≤ s3 * 2 ^ 84) :
    ∑ k ∈ range N, (𝒮.err1 num δ a k * (((𝒮.mode k).degree : ℝ) +
        (((𝒮.mode k).degree : ℝ) + 1) / 2 ^ 57) +
      𝒮.err2 num δ a k * ((((𝒮.mode k).degree : ℝ) + 1) / 2 ^ 57)) ≤
      (nodeEta / 2 ^ 48 + 1 / 2 ^ 63) * (1 + 1 / 2 ^ 56) * (s1 / 100) +
        (1 + 1 / 2 ^ 63) / 2 ^ 57 * s2 + δ * ((1 + 1 / 2 ^ 63) * (1 + 1 / 2 ^ 56) * s3) := by
  set c1 : ℝ := (nodeEta / 2 ^ 48 + 1 / 2 ^ 63) * (1 + 1 / 2 ^ 56)
  set c2 : ℝ := (1 + 1 / 2 ^ 63) / 2 ^ 57
  set c3 : ℝ := (1 + 1 / 2 ^ 63) * (1 + 1 / 2 ^ 56)
  have hη := nodeEta_nonneg
  have hc1 : 0 ≤ c1 := by positivity
  have hc2 : 0 ≤ c2 := by positivity
  have hc3 : 0 ≤ c3 := by positivity
  have hterm : ∀ k ∈ range N, 𝒮.err1 num δ a k * (((𝒮.mode k).degree : ℝ) +
      (((𝒮.mode k).degree : ℝ) + 1) / 2 ^ 57) +
        𝒮.err2 num δ a k * ((((𝒮.mode k).degree : ℝ) + 1) / 2 ^ 57) ≤
      c1 / 2 ^ 160 * (((num k a).natAbs * (𝒮.weight k * (𝒮.mode k).degree) : ℕ) : ℝ) +
        c2 / 2 ^ 180 *
          (((num k a).natAbs * (𝒮.weight k * 𝒮.amp k * ((𝒮.mode k).degree + 1)) : ℕ) : ℝ) +
        δ * c3 / 2 ^ 84 * ((𝒮.weight k * 𝒮.amp k * ((𝒮.mode k).degree + 1) : ℕ) : ℝ) := by
    intro k hk
    rw [mem_range] at hk
    have hw : (wfixOf (𝒮.mode k) : ℝ) / 2 ^ 64 ≤ (𝒮.weight k : ℝ) / 2 ^ 64 :=
      div_le_div_of_nonneg_right (by exact_mod_cast h𝒮.weight_le k hk) (by positivity)
    obtain ⟨-, -, hl1, -⟩ := radialModeCheck_numerator (h𝒮.check k hk)
    have hl1' : (1 : ℝ) ≤ (𝒮.mode k).degree := by exact_mod_cast hl1
    have key := mode_weight_le (V := ((num k a).natAbs : ℝ) / 2 ^ 96)
      (w := (wfixOf (𝒮.mode k) : ℝ) / 2 ^ 64) (W := (𝒮.weight k : ℝ) / 2 ^ 64)
      (A := (𝒮.amp k : ℝ) / 2 ^ 20) (d := ((𝒮.mode k).degree : ℝ))
      (η := nodeEta / 2 ^ 48 + 1 / 2 ^ 63) (δ := δ) (by positivity) (by positivity) hw
      (by positivity) hl1' (by positivity) hδ
    unfold RowSector.err1 RowSector.err2
    rw [abs_intCast_div]
    refine key.trans (le_of_eq ?_)
    simp only [c1, c2, c3]
    push_cast
    ring
  have h1 : ((∑ k ∈ range N, (num k a).natAbs * (𝒮.weight k * (𝒮.mode k).degree) : ℕ) : ℝ) ≤
      (s1 : ℝ) / 100 * 2 ^ 160 := by
    have h : (100 : ℝ) * ((∑ k ∈ range N, (num k a).natAbs * (𝒮.weight k * (𝒮.mode k).degree) :
        ℕ) : ℝ) ≤ (s1 : ℝ) * 2 ^ 160 := by exact_mod_cast hs1
    linarith
  have h2 : ((∑ k ∈ range N, (num k a).natAbs * (𝒮.weight k * 𝒮.amp k *
      ((𝒮.mode k).degree + 1)) : ℕ) : ℝ) ≤ (s2 : ℝ) * 2 ^ 180 := by exact_mod_cast hs2
  have h3 : ((∑ k ∈ range N, 𝒮.weight k * 𝒮.amp k * ((𝒮.mode k).degree + 1) : ℕ) : ℝ) ≤
      (s3 : ℝ) * 2 ^ 84 := by exact_mod_cast hs3
  have e1 := mul_le_mul_of_nonneg_left h1 (div_nonneg hc1 (by positivity : (0 : ℝ) ≤ 2 ^ 160))
  have e2 := mul_le_mul_of_nonneg_left h2 (div_nonneg hc2 (by positivity : (0 : ℝ) ≤ 2 ^ 180))
  have e3 := mul_le_mul_of_nonneg_left h3
    (div_nonneg (mul_nonneg hδ hc3) (by positivity : (0 : ℝ) ≤ 2 ^ 84))
  calc ∑ k ∈ range N, (𝒮.err1 num δ a k * (((𝒮.mode k).degree : ℝ) +
        (((𝒮.mode k).degree : ℝ) + 1) / 2 ^ 57) +
        𝒮.err2 num δ a k * ((((𝒮.mode k).degree : ℝ) + 1) / 2 ^ 57))
      ≤ ∑ k ∈ range N,
          (c1 / 2 ^ 160 * (((num k a).natAbs * (𝒮.weight k * (𝒮.mode k).degree) : ℕ) : ℝ) +
            c2 / 2 ^ 180 *
              (((num k a).natAbs * (𝒮.weight k * 𝒮.amp k * ((𝒮.mode k).degree + 1)) : ℕ) : ℝ) +
            δ * c3 / 2 ^ 84 * ((𝒮.weight k * 𝒮.amp k * ((𝒮.mode k).degree + 1) : ℕ) : ℝ)) :=
        sum_le_sum hterm
    _ = c1 / 2 ^ 160 *
            ((∑ k ∈ range N, (num k a).natAbs * (𝒮.weight k * (𝒮.mode k).degree) : ℕ) : ℝ) +
          c2 / 2 ^ 180 * ((∑ k ∈ range N, (num k a).natAbs * (𝒮.weight k * 𝒮.amp k *
            ((𝒮.mode k).degree + 1)) : ℕ) : ℝ) +
          δ * c3 / 2 ^ 84 *
            ((∑ k ∈ range N, 𝒮.weight k * 𝒮.amp k * ((𝒮.mode k).degree + 1) : ℕ) : ℝ) := by
        simp only [Nat.cast_sum, mul_sum, sum_add_distrib]
    _ ≤ c1 / 2 ^ 160 * ((s1 : ℝ) / 100 * 2 ^ 160) + c2 / 2 ^ 180 * ((s2 : ℝ) * 2 ^ 180) +
          δ * c3 / 2 ^ 84 * ((s3 : ℝ) * 2 ^ 84) := add_le_add (add_le_add e1 e2) e3
    _ = c1 * (s1 / 100) + c2 * s2 + δ * (c3 * s3) := by ring

/-! ### The rows against the field -/

/-- **The rows of the fields of a sector against the fields, for the rows of the kernel.** Let
the numerators `num` be within `δ` of the coordinates `C` on the grid `2 ^ (-96)`, and let the
three sums of natural numbers have the bounds `s1`, `s2`, `s3`. At a node `s = u / v` of
`[0, 1]`, the rounded coefficient row of frame component `I` of field `a`, on the grid
`2 ^ (-56)`, gives a two-sided sum that is within `psiError` of `1 / √(2/π)` times the frame
component `I` of `∑_k C k a ψ_k` at radius `32 s`, at every polar angle `θ`. -/
theorem abs_trigSum_sub_le (h𝒮 : 𝒮.Valid S F) {num : ℕ → ℕ → ℤ} {C : Fin N → Fin m → ℝ}
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hnum : ∀ k (hk : k < N) (a : Fin m), |(num k a : ℝ) / 2 ^ 96 - C ⟨k, hk⟩ a| ≤ δ)
    {nF : ℕ} (hm : m ≤ nF) (hmF : m ≤ F) {s1 s2 s3 : ℕ}
    (hs1 : ∀ a : Fin m, 100 * ∑ k ∈ range N,
      (num k a).natAbs * (𝒮.weight k * (𝒮.mode k).degree) ≤ s1 * 2 ^ 160)
    (hs2 : ∀ a : Fin m, ∑ k ∈ range N,
      (num k a).natAbs * (𝒮.weight k * 𝒮.amp k * ((𝒮.mode k).degree + 1)) ≤ s2 * 2 ^ 180)
    (hs3 : ∑ k ∈ range N, 𝒮.weight k * 𝒮.amp k * ((𝒮.mode k).degree + 1) ≤ s3 * 2 ^ 84)
    {u v : ℕ} (hv : 0 < v) (huv : u ≤ v) (a : Fin m) (I : Fin 3) (θ : ℝ) :
    |trigSum 99 (fun q ↦ (zShift 56 (psiCoeff (𝒮.groupData num F nF) F (𝒮.nodeRow 0 u v)
        (𝒮.nodeRow 1 u v) (𝒮.cwOf num F nF) angA0Of angA1Of I a q) : ℝ) / 2 ^ 56)
        (compIsSin I) θ - 1 / √(2 / π) * 𝒮.frame C a (32 * u / v) θ I| ≤
      𝒮.psiError s1 s2 s3 δ := by
  rw [h𝒮.scale_mul_frame]
  have hrow : (if I = 1 then 𝒮.nodeRow 1 u v else 𝒮.nodeRow 0 u v) =
      𝒮.nodeRow (compRow I) u v := by unfold compRow; split_ifs <;> rfl
  have key := abs_trigSum_groups_sub_le h𝒮.tile (fun g hg ↦ by
      obtain ⟨-, -, -, -, -, h6, h7⟩ := groupFactsOk_mem h𝒮.facts hg
      exact ⟨h6, h7⟩)
    (fun q ↦ (zShift 56 (psiCoeff (𝒮.groupData num F nF) F (𝒮.nodeRow 0 u v)
      (𝒮.nodeRow 1 u v) (𝒮.cwOf num F nF) angA0Of angA1Of I a q) : ℝ) / 2 ^ 56)
    (fun g ↦ if entersB g.kind I then
      (uRound (𝒮.nodeRow (compRow I) u v) F (𝒮.cwOf num F nF g) g a : ℝ) / 2 ^ 56 else 0)
    (fun g ↦ if entersB g.kind I then
      ∑ j ∈ range g.size, 𝒮.modeVal C a (32 * u / v) I (g.start + j) else 0)
    (compIsSin I) θ (𝒮.err1 num δ a) (𝒮.err2 num δ a) (fun k ↦ (𝒮.mode k).degree)
    (fun g hg j hj ↦ (h𝒮.group_mode g hg j hj).2)
    (fun q _ ↦ by
      have h := abs_zShift_psiCoeff_sub_le 𝒮.groups (fun g ↦ (groupCwRow (rowCw 𝒮.mode num)
        F nF g.start g.size, angRowZ false g.degree, angRowZ true g.degree)) F
        (𝒮.nodeRow 0 u v) (𝒮.nodeRow 1 u v) (𝒮.cwOf num F nF) I a q
      rw [hrow] at h
      exact h)
    (fun g hg ↦ by
      by_cases hE : entersB g.kind I = true
      · simp only [hE, ↓reduceIte]
        exact h𝒮.abs_group_sub_le hnum hm hmF hv huv a I hg hE
      · simp only [hE, Bool.false_eq_true, ↓reduceIte, sub_self, abs_zero]
        exact add_nonneg (by positivity) (sum_nonneg fun j _ ↦ 𝒮.err1_nonneg num hδ _ _))
    (fun g hg ↦ by
      by_cases hE : entersB g.kind I = true
      · simp only [hE, ↓reduceIte]
        exact h𝒮.abs_group_le hnum hv huv a I hg hE
      · simp only [hE, Bool.false_eq_true, ↓reduceIte, abs_zero]
        exact sum_nonneg fun j _ ↦ 𝒮.err2_nonneg num hδ _ _)
  refine key.trans ?_
  rw [list_sum_degree_eq]
  have hw := h𝒮.sum_weights_le hδ (hs1 a) (hs2 a) hs3
  unfold RowSector.psiError
  linarith

/-- **The rows of the fields of a sector against the fields.** In the setting of
`abs_trigSum_sub_le`, for sector data `D` of the kernel that hold the sector and for the node
rows cut to the `N` modes, the trigonometric sum of the coefficients `psiModel` of the row of
field `a` and frame component `I` is within `psiError` of `1 / √(2/π)` times the frame component
of the field at radius `32 u / v`, at every polar angle. -/
theorem abs_fieldTrig_sub_le (h𝒮 : 𝒮.Valid S F) {num : ℕ → ℕ → ℤ} {D : GramData}
    (hD : 𝒮.Data S F num D) {C : Fin N → Fin D.nFields → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hnum : ∀ k (hk : k < N) (a : Fin D.nFields), |(num k a : ℝ) / 2 ^ 96 - C ⟨k, hk⟩ a| ≤ δ)
    {s1 s2 s3 : ℕ}
    (hs1 : ∀ a : Fin D.nFields, 100 * ∑ k ∈ range N,
      (num k a).natAbs * (𝒮.weight k * (𝒮.mode k).degree) ≤ s1 * 2 ^ 160)
    (hs2 : ∀ a : Fin D.nFields, ∑ k ∈ range N,
      (num k a).natAbs * (𝒮.weight k * 𝒮.amp k * ((𝒮.mode k).degree + 1)) ≤ s2 * 2 ^ 180)
    (hs3 : ∑ k ∈ range N, 𝒮.weight k * 𝒮.amp k * ((𝒮.mode k).degree + 1) ≤ s3 * 2 ^ 84)
    {u v : ℕ} (hv : 0 < v) (huv : u ≤ v) (a : Fin D.nFields) (I : Fin 3) (θ : ℝ) :
    |fieldTrig (psiModel D (𝒮.nodeRow 0 u v % 2 ^ (80 * N)) (𝒮.nodeRow 1 u v % 2 ^ (80 * N))
        (𝒮.cwOf num F D.nFields) angA0Of angA1Of a) I θ -
      1 / √(2 / π) * 𝒮.frame C a (32 * u / v) θ I| ≤ 𝒮.psiError s1 s2 s3 δ := by
  rw [fieldTrig_psiModel_mod hD.groups hD.stride (h𝒮.groupData_end num D.nFields)]
  exact h𝒮.abs_trigSum_sub_le hδ hnum le_rfl hD.fields_le hs1 hs2 hs3 hv huv a I θ

/-- **The rows of the fields at a node, as the kernel computes them.** Under the hypotheses of
`abs_fieldTrig_sub_le`, if the guard of `gramPsiSums` passes at the node `u / v`, then for every
field `a` and frame component `I` the row `fieldRow D.F a` of the component is the signed packing
of `199` coefficients on the grid `2 ^ (-56)`, and the two-sided sum of these coefficients is
within `psiError` of `1 / √(2/π)` times frame component `I` of the field at radius `32 u / v`,
at every polar angle. -/
theorem fieldRow_spec (h𝒮 : 𝒮.Valid S F) {num : ℕ → ℕ → ℤ} {D : GramData}
    (hD : 𝒮.Data S F num D) {C : Fin N → Fin D.nFields → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hnum : ∀ k (hk : k < N) (a : Fin D.nFields), |(num k a : ℝ) / 2 ^ 96 - C ⟨k, hk⟩ a| ≤ δ)
    {s1 s2 s3 : ℕ}
    (hs1 : ∀ a : Fin D.nFields, 100 * ∑ k ∈ range N,
      (num k a).natAbs * (𝒮.weight k * (𝒮.mode k).degree) ≤ s1 * 2 ^ 160)
    (hs2 : ∀ a : Fin D.nFields, ∑ k ∈ range N,
      (num k a).natAbs * (𝒮.weight k * 𝒮.amp k * ((𝒮.mode k).degree + 1)) ≤ s2 * 2 ^ 180)
    (hs3 : ∑ k ∈ range N, 𝒮.weight k * 𝒮.amp k * ((𝒮.mode k).degree + 1) ≤ s3 * 2 ^ 84)
    {u v : ℕ} (hv : 0 < v) (huv : u ≤ v)
    (hg : (gramPsiSums D (𝒮.nodeRow 0 u v % 2 ^ (80 * N))
      (𝒮.nodeRow 1 u v % 2 ^ (80 * N))).2 = true) (a : Fin D.nFields) (I : Fin 3) :
    fieldRow D.F a (tri (gramPsiSums D (𝒮.nodeRow 0 u v % 2 ^ (80 * N))
        (𝒮.nodeRow 1 u v % 2 ^ (80 * N))).1 I) =
      zPack 128 199 (psiModel D (𝒮.nodeRow 0 u v % 2 ^ (80 * N))
        (𝒮.nodeRow 1 u v % 2 ^ (80 * N)) (𝒮.cwOf num F D.nFields) angA0Of angA1Of a I) ∧
    ∀ θ, |fieldTrig (psiModel D (𝒮.nodeRow 0 u v % 2 ^ (80 * N))
        (𝒮.nodeRow 1 u v % 2 ^ (80 * N)) (𝒮.cwOf num F D.nFields) angA0Of angA1Of a) I θ -
      1 / √(2 / π) * 𝒮.frame C a (32 * u / v) θ I| ≤ 𝒮.psiError s1 s2 s3 δ :=
  ⟨h𝒮.fieldRow_eq hD (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity)) hg a.isLt I,
    fun θ ↦ h𝒮.abs_fieldTrig_sub_le hD hδ hnum hs1 hs2 hs3 hv huv a I θ⟩

end RowSector.Valid

/-! ### Level 8's two sectors -/

/-- **The even sector**: the `1257` even modes of the ball of radius `32` below the cut `100`,
with level 8's mode table, roots, amplitude and weight bounds, groups and node rows. -/
def evenRows : RowSector 1257 where
  mode := evenRadialMode
  root := evenRoot
  amp := evenAmp
  weight := evenWU
  groups := evenGroupList
  nodeRow := evenRadialValueAt

/-- **The odd sector**: the `1260` odd modes of the ball of radius `32` below the cut `100`, the
first of them the constant field `e_z`, with level 8's tables. -/
def oddRows : RowSector 1260 where
  mode := oddRadialMode
  root := oddRoot
  amp := oddAmp
  weight := oddWU
  groups := oddGroupList
  nodeRow := oddRadialValueAt

/-- **The even sector is valid** for the strides `S = 64`, `F = 20` of level 8's even kernel:
level 8's facts about its even modes, groups and node rows. -/
theorem evenRows_valid : evenRows.Valid 64 20 where
  sf := rfl
  f_pos := by norm_num
  f_lt := by norm_num
  tile := by
    have hok := evenGroupList_ok
    simp only [Bool.and_eq_true] at hok
    exact hok.1.1
  facts := by
    have hok := evenGroupList_ok
    simp only [Bool.and_eq_true] at hok
    exact hok.2
  ngroups := by
    change evenGroupList.length ≤ 128
    decide
  group_mode := fun g hg j hj ↦ by
    obtain ⟨hk, hkind, hdeg⟩ := evenGroup_mode hg hj
    obtain ⟨-, -, -, hk1, hd1, -⟩ := evenMode_data hk
    exact ⟨hk1.trans hkind, hd1.trans hdeg⟩
  check := fun _ hk ↦ (evenMode_data hk).1
  root_near := fun _ hk ↦ (evenMode_data hk).2.1
  root_zero := fun k hk ↦
    ⟨(evenMode_data hk).2.2.1, fun h ↦ absurd h (evenRoot_pos ⟨k, hk⟩).ne'⟩
  one_lt := fun _ hk ↦ (evenMode_data hk).2.2.2.2.2.2.2.2
  amp_le := fun _ hk ↦ (evenMode_data hk).2.2.2.2.2.1
  weight_le := fun _ hk ↦ (evenWeight_spec hk).1
  node := fun hv huv _ hk I ↦ by
    simpa only [evenRows] using abs_evenNode_sub_le hv huv hk I

/-- **The odd sector is valid** for the strides `S = 80`, `F = 25` of level 8's odd kernel:
level 8's facts about its odd modes, groups and node rows. -/
theorem oddRows_valid : oddRows.Valid 80 25 where
  sf := rfl
  f_pos := by norm_num
  f_lt := by norm_num
  tile := by
    have hok := oddGroupList_ok
    simp only [Bool.and_eq_true] at hok
    exact hok.1.1
  facts := by
    have hok := oddGroupList_ok
    simp only [Bool.and_eq_true] at hok
    exact hok.2
  ngroups := by
    change oddGroupList.length ≤ 128
    decide
  group_mode := fun g hg j hj ↦ by
    obtain ⟨hk, hkind, hdeg⟩ := oddGroup_mode hg hj
    obtain ⟨-, -, -, hk1, hd1, -⟩ := oddMode_data hk
    exact ⟨hk1.trans hkind, hd1.trans hdeg⟩
  check := fun _ hk ↦ (oddMode_data hk).1
  root_near := fun _ hk ↦ (oddMode_data hk).2.1
  root_zero := fun k hk ↦ by
    refine ⟨(oddMode_data hk).2.2.1, fun h0 ↦ ?_⟩
    obtain ⟨-, -, hpos, hzero⟩ := oddRadialMode_spec ⟨k, hk⟩
    by_cases hi : (⟨k, hk⟩ : Fin 1260) = 0
    · exact hzero hi
    · exact absurd h0 (oddRoot_pos hi).ne'
  one_lt := fun _ hk ↦ (oddMode_data hk).2.2.2.2.2.2.2.2
  amp_le := fun _ hk ↦ (oddMode_data hk).2.2.2.2.2.1
  weight_le := fun _ hk ↦ (oddWeight_spec hk).1
  node := fun hv huv _ hk I ↦ by
    simpa only [oddRows] using abs_oddNode_sub_le hv huv hk I

end NavierStokes.Nonuniqueness.Exact.Forcing
