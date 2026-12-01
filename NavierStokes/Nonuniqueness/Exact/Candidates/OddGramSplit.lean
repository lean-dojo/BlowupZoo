/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.OddGramRule
public import NavierStokes.Nonuniqueness.Exact.Trial.NodeGram
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.NodeFormulas
public import NavierStokes.Nonuniqueness.Exact.Construction.Harmonics
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Legendre.ZonalQuadrant
public import Upstream.PDEAtlas.Analysis.MeasureTheory.Integral.OrthogonalFamily

/-!
# The mass pairing of two stored odd fields splits by columns

## Motivation

The Gram matrix `H i j = ∫ ⟨Φ_i, Φ_j⟩` of the 25 stored odd inverse fields and the masses
`b_j = ∫ ⟨Φ_j, v̄⟩` are behind (4.78), (4.81) and (4.82) of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 43-44). `Candidates/OddGramRule.lean` writes them as
node sums on the `2N` points of the full period in `β`, with weights of both signs. The reason:
the first spherical column of a stored field is a cosine series in `β` and the later columns
are sine series, so a product of the two has no parity about `β = 0`. Is there a rule on the
nodes of `[0, π/2]` with positive weights?

## The idea

Yes, because the two parts do not meet. In `θ` the radial and polar parts of column `l` are the
zonal harmonic `S_{2l+1}(θ) = P_{2l+1}(cos θ)` and minus its derivative. PDEAtlas has the
orthogonality of both families for the weight `sin θ` on `[0, π]`. A product of two harmonics
of odd degree, or of their derivatives, is even about `π/2`, so the integrals over `[0, π/2]`
vanish too. The first column has no swirl. So for every `β` the integral over `θ` of the
product of the first column of one field and the later columns of another is zero, and

`∫ ⟨v, v'⟩ = ∫ ⟨v₀, v₀'⟩ + ∫ ⟨v₁, v₁'⟩`

for the first columns `v₀`, `v₀'` and the later parts `v₁`, `v₁'`. The first columns are fields
of level 8's odd layout, whose weighted tables are odd about `β = 0` and even about `π/2`. The
weighted tables of the later parts are even about both. So each of the two products is even
about both ends, and the trapezoid rule on the `N + 1` nodes `j π / (2N)` of `[0, π/2]`, whose
weights are positive, is exact for `2M + 3 < 2N`. With positive weights the mass form of a
family of stored odd fields is a node sum of squares, which rounded rows bound from above.

## Main results

* `Eigenpair.integral_scalar_mul_scalar_mul_sin`, `integral_polar_mul_polar_mul_sin` (scope: all
  `L`, all pairs of columns): the Gram numbers of the two angular bases on `[0, π/2]`,
  `1/(4l+3)` and `(2l+1)(2l+2)/(4l+3)` on the diagonal and zero off it.
* `Eigenpair.integral_scalar_mul_scalar_mul_sin_eq_zero`,
  `integral_polar_mul_polar_mul_sin_eq_zero`, `integral_meridional_pairing_eq_zero` (all `L`,
  all columns): the two orthogonalities on `[0, π/2]`, which are the cases `l ≠ k` of the Gram
  numbers, and the pairing of two meridional fields whose columns do not meet. With the
  continuity of the two bases.
* `Eigenpair.CandidateCoefficients.laterWeightedVelocityTrig`,
  `inner_frame_laterVelocity_weighted`, `eval_laterWeightedVelocityTrig`,
  `memLp_two_laterVelocity` and four parities (all stored odd fields of positive scale): the
  weighted tables of the later columns.
* `integral_inner_firstColumn_laterVelocity`, `integral_inner_cartesianVelocity_pair_eq_add`
  (all pairs of stored odd fields of one positive scale): the cross term is zero, and the
  pairing is the sum of the pairings of the two parts.
* `integral_inner_laterVelocity_eq_nodes`, `integral_inner_cartesianVelocity_pair_eq_nodes` (all
  such pairs, all `N`, `P` with `2M + 3 < 2N`, `0 < P`, `2L ≤ P`): the pairings as sums over the
  nodes `(j π/(2N), n π/(2P))` with the weights `quarterTrapezoidWeight N`, `quarterSinWeight P`.
* `partWeightedVelocityTrig`, `partNodeValue`, `integral_inner_cartesianVelocity_eq_nodeGramOf`
  (all families of stored odd fields of one positive scale, the same `N`, `P`): the Gram matrix
  of the family is `4π s³` times the node Gram matrix of the six weighted tables.
* `November.gramPhiRawOdd_eq_nodes`, `massPhiVbar_eq_nodes` (one example, the November data):
  `H i j` as this sum and `b_j` as the sum over the norm of the raw eigenfunction, for
  `N > 301` and `P ≥ 300`.

## Relations

The two bases are zonal harmonics by `Construction.eigenScalarAngularBasis_eq_zonalHarmonic`
and `eigenPolarAngularBasis_eq_neg_zonalHarmonicDeriv` (`Exact/Construction/Harmonics.lean`).
Their orthogonality on `[0, π/2]` is
`PDE.Analysis.SpecialFunctions.integral_zonalHarmonic_mul_zonalHarmonic_pi_div_two` and
`integral_zonalHarmonicDeriv_mul_zonalHarmonicDeriv_pi_div_two`
(`Upstream/PDEAtlas/Analysis/SpecialFunctions/Legendre/ZonalQuadrant.lean`, staged), for two
degrees of one parity; the Gram numbers of the two bases are these statements at the odd
degrees `2l + 1` (`integral_scalar_mul_scalar_mul_sin`, `integral_polar_mul_polar_mul_sin`),
and `Exact/OddFields/AngularGram.lean` uses them for the sine rule on two angular parts. The
pairing of two combinations is `PDE.Analysis.integral_sum_mul_sum_mul_eq_zero_of_orthogonal`
(`Upstream/PDEAtlas/Analysis/MeasureTheory/Integral/OrthogonalFamily.lean`, staged), and the
pairing of two fields with tables over the quadrant is
`PDE.CoordinateSystems.Spherical.integral_inner_eq_quadrant_of_tables` (`QuadrantIntegration`).
The split of a field is `cartesianVelocity_eq_add` (`Exact/Odd/ColumnSplit.lean`). The tables
that are split are `weightedVelocityTrig` with `inner_frame_cartesianVelocity_weighted`
(`Exact/Odd/ResidualRule.lean`); those of the later columns are `laterVelocityTrig` with
`eval_laterVelocityTrig_zero`, `_one` (`Exact/Odd/SineTables.lean`), those of the first column
level 8's `OddCoefficients.velocityTrig` with `eval_radialTrig`, `eval_polarTrig`,
`eval_swirlTrig` (`Profile/FiniteRank/Odd/Trig.lean`) and `eval_weightedVelocityTrig`
(`Profile/FiniteRank/Odd/NodeFormulas.lean`). The rule of the first columns is level
8's `FiniteRank.OddCoefficients.integral_inner_cartesianVelocity_eq_nodes`
(`Profile/FiniteRank/Odd/GramRules.lean`); the rule of the later parts is
`TrigPoly2.integral_integral_sum_mul_mul_sin_eq_rule`. The weights are positive by SymLean's
`CAS.Analysis.quarterTrapezoidWeight_pos` and `quarterSinWeight_pos`. The rule on the full
period for the same pairing is `integral_inner_cartesianVelocity_pair_eq_periodRule`
(`Candidates/OddGramRule.lean`); both are exact, with `2N > 8M + 12` points there
(`N > 4M + 6`) and `N + 1 > M + 2` nodes here. The node Gram matrix `nodeGramOf` is of
`Exact/Trial/NodeGram.lean`, for any finite set of components and nonnegative weights; the
bounds of a form with such a matrix from rounded rows are in
`Exact/FiniteRank/MassRowForms.lean` and `NodeGramCross.lean`.
The numbers are bounded by theorems on this rule: every entry of `H` is within `0.0099` of
its stored centre (`OddMatrix.gramPhiRawOdd_enclosure`,
`ExactCert/OddMatrix/MassEnclosure.lean`), and `|b_j| ≤ 1.9·10⁻⁵`
(`OddFields.abs_massPhiVbar_le`, `ExactCert/OddFields/CrossFinal.lean`). The mass form is
bounded through rounded rows (`OddFields.integral_inner_sum_le_rowGramOf`,
`Exact/OddFields/MassRows.lean`), which use the exact rule
`integral_inner_cartesianVelocity_eq_nodeGramOf` of this module and give (4.81)
(`OddMatrix.amplification_le`).

## What stays open

Nothing is enclosed here. The kernel program that evaluates the tables on these nodes is in
`Exact/OddFields/`, and (4.81) follows from it (`OddMatrix.amplification_le`,
`ExactCert/OddMatrix/MassTest.lean`), and so do the enclosure of the entries of `H`
(`OddMatrix.gramPhiRawOdd_enclosure`) and the bound of `b` (`OddFields.abs_massPhiVbar_le`).
The gradient pairing
(`Candidates/OddGradientRule.lean`) splits in the same way: the cross term of the two parts
vanishes there too, by the angular equation applied to the nine entries
(`Candidates/OddGradientSplit.lean`). The swirl basis `sin((2l+2)θ)` is not orthogonal for the
weight `sin θ`, so the swirl of the later parts keeps its sum over pairs of columns. The
statements take two fields of one scale; the cross term vanishes for any two scales, and the
proof here works in one compactified variable.

Four statements of this module stand elsewhere in another form, and three are steps of other
proofs.
`laterWeightedVelocityTrig_parityAtβ_zero` and `laterWeightedVelocityTrig_parityAtβ_pi_div_two`
are `EigenResidual.laterWeighted_parityAtβ_zero` and `laterWeighted_parityAtβ_pi_div_two`
(`ExactCert/EigenResidual/Chain.lean`) for the table written out; a module of `Exact/` does not
import that certificate chain. The two parities in `θ` and `inner_frame_laterVelocity_weighted`
are steps inside the proofs of `Exact/Odd/ResidualRule.lean`, which does not state them. All
five belong next to `weightedVelocityTrig` there. The continuity of the two angular bases is
proved in private form in level 8 (`Determinant/FieldLaurent.lean`).
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair

open MeasureTheory Finset PDE.Analysis.SpecialFunctions PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.Exact.Construction (eigenScalarAngularBasis_eq_zonalHarmonic
  eigenPolarAngularBasis_eq_neg_zonalHarmonicDeriv)

/-! ### The angular basis on `[0, π/2]` -/

/-- The scalar angular basis is continuous. -/
theorem continuous_scalarAngularBasis (L : ℕ) (l : Fin L) :
    Continuous (scalarAngularBasis L l) :=
  continuous_iff_continuousAt.mpr fun θ ↦ (hasDerivAt_scalarAngularBasis L l θ).continuousAt

/-- The polar angular basis is continuous. -/
theorem continuous_polarAngularBasis (L : ℕ) (l : Fin L) :
    Continuous (polarAngularBasis L l) :=
  continuous_iff_continuousAt.mpr fun θ ↦ (hasDerivAt_polarAngularBasis L l θ).continuousAt

/-- **The Gram numbers of the scalar angular basis on `[0, π/2]`**:
`∫₀^{π/2} S_l S_k sin θ dθ` is `1/(4l+3)` for `l = k` and zero otherwise. The basis functions
are the zonal harmonics of the odd degrees `2l + 1`, so this is
`integral_zonalHarmonic_mul_zonalHarmonic_pi_div_two` for two odd degrees. -/
theorem integral_scalar_mul_scalar_mul_sin {L : ℕ} (l k : Fin L) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2),
      scalarAngularBasis L l θ * scalarAngularBasis L k θ * Real.sin θ =
      if (l : ℕ) = k then 1 / (4 * (l : ℝ) + 3) else 0 := by
  simp only [eigenScalarAngularBasis_eq_zonalHarmonic]
  rw [integral_zonalHarmonic_mul_zonalHarmonic_pi_div_two (l := 2 * l.val + 1)
    (m := 2 * k.val + 1) (by omega)]
  by_cases h : (l : ℕ) = k
  · rw [ite_eq_left h, ite_eq_left (show 2 * l.val + 1 = 2 * k.val + 1 by omega)]
    push_cast
    ring
  · rw [ite_eq_right h, ite_eq_right (show ¬(2 * l.val + 1 = 2 * k.val + 1) by omega)]

/-- **The Gram numbers of the polar angular basis on `[0, π/2]`**:
`∫₀^{π/2} T_l T_k sin θ dθ` is `(2l+1)(2l+2)/(4l+3)` for `l = k` and zero otherwise. The basis
functions are minus the derivatives of the zonal harmonics of the odd degrees `2l + 1`, so this
is `integral_zonalHarmonicDeriv_mul_zonalHarmonicDeriv_pi_div_two` for two odd degrees. -/
theorem integral_polar_mul_polar_mul_sin {L : ℕ} (l k : Fin L) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2),
      polarAngularBasis L l θ * polarAngularBasis L k θ * Real.sin θ =
      if (l : ℕ) = k then (2 * (l : ℝ) + 1) * (2 * l + 2) / (4 * l + 3) else 0 := by
  simp only [eigenPolarAngularBasis_eq_neg_zonalHarmonicDeriv, neg_mul_neg]
  rw [integral_zonalHarmonicDeriv_mul_zonalHarmonicDeriv_pi_div_two (l := 2 * l.val + 1)
    (m := 2 * k.val + 1) (by omega)]
  by_cases h : (l : ℕ) = k
  · rw [ite_eq_left h, ite_eq_left (show 2 * l.val + 1 = 2 * k.val + 1 by omega)]
    push_cast
    ring
  · rw [ite_eq_right h, ite_eq_right (show ¬(2 * l.val + 1 = 2 * k.val + 1) by omega)]

/-- **The scalar angular basis is orthogonal on `[0, π/2]` for the weight `sin θ`**:
`∫₀^{π/2} S_l S_k sin θ dθ = 0` for `l ≠ k`. It is the case `l ≠ k` of
`integral_scalar_mul_scalar_mul_sin`. -/
theorem integral_scalar_mul_scalar_mul_sin_eq_zero {L : ℕ} {l k : Fin L} (h : l ≠ k) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2),
      scalarAngularBasis L l θ * scalarAngularBasis L k θ * Real.sin θ = 0 :=
  (integral_scalar_mul_scalar_mul_sin l k).trans (ite_eq_right fun e ↦ h (Fin.ext e))

/-- **The polar angular basis is orthogonal on `[0, π/2]` for the weight `sin θ`**:
`∫₀^{π/2} T_l T_k sin θ dθ = 0` for `l ≠ k`. It is the case `l ≠ k` of
`integral_polar_mul_polar_mul_sin`. -/
theorem integral_polar_mul_polar_mul_sin_eq_zero {L : ℕ} {l k : Fin L} (h : l ≠ k) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2),
      polarAngularBasis L l θ * polarAngularBasis L k θ * Real.sin θ = 0 :=
  (integral_polar_mul_polar_mul_sin l k).trans (ite_eq_right fun e ↦ h (Fin.ext e))

/-- **Two meridional fields whose columns do not meet are orthogonal in `θ`.** If
`a l · a' l = 0` and `p l · p' l = 0` for every column `l`, then
`∫₀^{π/2} ((∑ a_l S_l)(∑ a'_l S_l) + (∑ p_l T_l)(∑ p'_l T_l)) sin θ dθ = 0`: the radial parts
pair through the scalar basis and the polar parts through the polar basis. -/
theorem integral_meridional_pairing_eq_zero {L : ℕ} {a a' p p' : Fin L → ℝ}
    (ha : ∀ l, a l * a' l = 0) (hp : ∀ l, p l * p' l = 0) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2),
      ((∑ l, a l * scalarAngularBasis L l θ) * (∑ l, a' l * scalarAngularBasis L l θ) +
        (∑ l, p l * polarAngularBasis L l θ) * (∑ l, p' l * polarAngularBasis L l θ)) *
          Real.sin θ = 0 := by
  have hS := continuous_scalarAngularBasis L
  have hT := continuous_polarAngularBasis L
  have c1 : Continuous fun θ ↦ (∑ l, a l * scalarAngularBasis L l θ) *
      (∑ l, a' l * scalarAngularBasis L l θ) * Real.sin θ :=
    ((continuous_finsetSum _ fun l _ ↦ continuous_const.mul (hS l)).mul
      (continuous_finsetSum _ fun l _ ↦ continuous_const.mul (hS l))).mul Real.continuous_sin
  have c2 : Continuous fun θ ↦ (∑ l, p l * polarAngularBasis L l θ) *
      (∑ l, p' l * polarAngularBasis L l θ) * Real.sin θ :=
    ((continuous_finsetSum _ fun l _ ↦ continuous_const.mul (hT l)).mul
      (continuous_finsetSum _ fun l _ ↦ continuous_const.mul (hT l))).mul Real.continuous_sin
  simp only [add_mul]
  rw [intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    PDE.Analysis.integral_sum_mul_sum_mul_eq_zero_of_orthogonal hS Real.continuous_sin
      (fun i j hij ↦ integral_scalar_mul_scalar_mul_sin_eq_zero hij) a a' ha,
    PDE.Analysis.integral_sum_mul_sum_mul_eq_zero_of_orthogonal hT Real.continuous_sin
      (fun i j hij ↦ integral_polar_mul_polar_mul_sin_eq_zero hij) p p' hp, add_zero]

end NavierStokes.SpectralProfile.Eigenpair

namespace NavierStokes.SpectralProfile.Eigenpair.CandidateCoefficients

open MeasureTheory PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems
  PDE.CoordinateSystems.Spherical CAS.Analysis Set Finset
open NavierStokes.Nonuniqueness.FiniteRank (OddCoefficients oddRadialEvaluation
  oddPolarCoefficients_zero velocityParityθ₀ velocityParityθπ nodeGramOf)
open scoped RealInnerProductSpace Topology

variable {M L : ℕ} (B B' : CandidateCoefficients M L) {β θ : ℝ}

/-! ### The weighted tables of the later columns -/

/-- The weighted velocity tables `sin β · (V_k / cos β)` of the later columns and the swirl of
a stored odd field: the second summand of `weightedVelocityTrig`. -/
def laterWeightedVelocityTrig (k : Fin 3) : TrigPoly2 (2 * M + 3) (2 * L) ℝ :=
  (sinβ.mul (divCosβ (B.laterVelocityTrig k))).resize

/-- The weighted tables of a stored odd field are those of its first column plus those of its
later columns. -/
theorem weightedVelocityTrig_eq_add (k : Fin 3) :
    B.weightedVelocityTrig k =
      B.firstColumn.weightedVelocityTrig k + B.laterWeightedVelocityTrig k := rfl

/-- **A weighted table of the later columns is `tan β` times the table of the component**, where
`cos β ≠ 0`. The statement for the first column is level 8's
`OddCoefficients.eval_weightedVelocityTrig`. -/
theorem eval_laterWeightedVelocityTrig (hc : Real.cos β ≠ 0) (θ : ℝ) (k : Fin 3) :
    (B.laterWeightedVelocityTrig k).eval β θ =
      Real.sin β / Real.cos β * (B.laterVelocityTrig k).eval β θ := by
  rw [laterWeightedVelocityTrig, eval_resize (by omega) (by omega), eval_mul, eval_sinβ,
    ← eval_divCosβ_mul_cos _ (B.laterVelocityTrig_coeff_of_even k) β θ]
  field_simp

/-- The later part of a stored odd field of positive scale is square integrable, as a
difference of two such fields. -/
theorem memLp_two_laterVelocity (hs : 0 < B.scale) : MemLp B.laterVelocity 2 volume :=
  (B.memLp_two_cartesianVelocity hs).sub (B.firstColumn.memLp_two_cartesianVelocity hs)

/-- **The weighted frame components of the later part are the values of its weighted tables**,
at every point of compactified radius `β ∈ (0, π/2)` and polar angle `θ ∈ (0, π)`: the statement
for the whole field minus level 8's statement for the first column. -/
theorem inner_frame_laterVelocity_weighted (hs : 0 < B.scale) (hβ : β ∈ Ioo 0 (Real.pi / 2))
    (hθ : θ ∈ Ioo 0 Real.pi) (φ : ℝ) (k : Fin 3) :
    Real.sin β / Real.cos β ^ 2 *
        ⟪frame θ φ k, B.laterVelocity (point (B.scale * Real.tan β) θ φ)⟫ =
      (B.laterWeightedVelocityTrig k).eval β θ := by
  have h := B.inner_frame_cartesianVelocity_weighted hs hβ hθ φ k
  have h0 := B.firstColumn.inner_frame_cartesianVelocity_weighted hs hβ θ φ k
  simp only [firstColumn_scale] at h0
  rw [weightedVelocityTrig_eq_add, eval_add, ← h0] at h
  rw [laterVelocity, inner_sub_right, mul_sub]
  linarith

/-- Every weighted table of the later columns is even about `β = 0`. -/
theorem laterWeightedVelocityTrig_parityAtβ_zero (k : Fin 3) :
    ParityAtβ 0 true (B.laterWeightedVelocityTrig k) := by
  have hD := ParityAtβ.divCosβ_zero (B.laterVelocityTrig_coeff_of_even k)
    (B.laterVelocityTrig_parityAtβ_zero k)
  unfold laterWeightedVelocityTrig
  trig_parity

/-- Every weighted table of the later columns is even about `β = π/2`. -/
theorem laterWeightedVelocityTrig_parityAtβ_pi_div_two (k : Fin 3) :
    ParityAtβ (Real.pi / 2) true (B.laterWeightedVelocityTrig k) := by
  have hD := ParityAtβ.divCosβ_pi_div_two (B.laterVelocityTrig_coeff_of_even k)
    (B.laterVelocityTrig_parityAtβ_pi_div_two k)
  unfold laterWeightedVelocityTrig
  trig_parity

/-- The weighted tables of the later columns have the velocity parities about `θ = 0`. -/
theorem laterWeightedVelocityTrig_parityAtθ_zero (k : Fin 3) :
    ParityAtθ 0 (velocityParityθ₀ k) (B.laterWeightedVelocityTrig k) := by
  have hD := ParityAtθ.divCosβ (B.laterVelocityTrig_coeff_of_even k)
    (B.laterVelocityTrig_parityAtθ_zero k)
  unfold laterWeightedVelocityTrig
  fin_cases k <;> trig_parity

/-- The weighted tables of the later columns have the velocity parities about `θ = π/2`. -/
theorem laterWeightedVelocityTrig_parityAtθ_pi_div_two (k : Fin 3) :
    ParityAtθ (Real.pi / 2) (velocityParityθπ k) (B.laterWeightedVelocityTrig k) := by
  have hD := ParityAtθ.divCosβ (B.laterVelocityTrig_coeff_of_even k)
    (B.laterVelocityTrig_parityAtθ_pi_div_two k)
  unfold laterWeightedVelocityTrig
  fin_cases k <;> trig_parity

/-! ### The cross term -/

/-- **The first column of a stored odd field has no swirl.** -/
theorem firstColumn_swirlComponent (β θ : ℝ) : B.firstColumn.swirlComponent β θ = 0 := by
  simp [OddCoefficients.swirlComponent, firstColumn]

/-- **In `θ` the first column of one stored odd field is orthogonal to the later columns of
another**, at every `β`: `∫₀^{π/2} (∑ₖ U_k V'_k) sin θ dθ = 0` for the tables `U` of the first
column of `B` and `V'` of the later columns of `B'`. The radial and polar tables are
combinations of the scalar and the polar angular basis, with the column `0` only on one side
and the columns `l ≥ 1` only on the other; the first column has no swirl. -/
theorem integral_sum_firstColumn_velocityTrig_mul_laterVelocityTrig_mul_sin (β : ℝ) :
    ∫ θ in (0 : ℝ)..(Real.pi / 2), (∑ k, (B.firstColumn.velocityTrig k).eval β θ *
      (B'.laterVelocityTrig k).eval β θ) * Real.sin θ = 0 := by
  have hsw : ∀ θ, B.firstColumn.swirlComponent β θ = 0 := B.firstColumn_swirlComponent β
  have hfun : ∀ θ, (∑ k, (B.firstColumn.velocityTrig k).eval β θ *
      (B'.laterVelocityTrig k).eval β θ) * Real.sin θ =
      ((∑ l : Fin L, oddRadialEvaluation M l β (fun m ↦ B.firstColumn.radial m l) *
            scalarAngularBasis L l θ) *
          (∑ l : Fin L, (if l.val = 0 then 0 else
            radialEvaluation M l β (fun m ↦ B'.radial m l)) * scalarAngularBasis L l θ) +
        (∑ l : Fin L, oddRadialEvaluation (M + 1) l β (fun m ↦ B.firstColumn.polar m l) *
            polarAngularBasis L l θ) *
          (∑ l : Fin L, (if l.val = 0 then 0 else
            radialEvaluation (M + 1) l β (fun m ↦ B'.overwrittenPolar m l)) *
              polarAngularBasis L l θ)) * Real.sin θ := fun θ ↦ by
    rw [Fin.sum_univ_three]
    simp only [OddCoefficients.velocityTrig, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [OddCoefficients.eval_radialTrig, OddCoefficients.eval_polarTrig,
      OddCoefficients.eval_swirlTrig, hsw θ, B'.eval_laterVelocityTrig_zero,
      B'.eval_laterVelocityTrig_one, OddCoefficients.radialComponent,
      OddCoefficients.polarComponent]
    simp only [ite_mul, zero_mul]
    ring
  simp only [hfun]
  refine integral_meridional_pairing_eq_zero (fun l ↦ ?_) (fun l ↦ ?_)
  · by_cases hl : l.val = 0
    · rw [ite_eq_left hl, mul_zero]
    · have hcol : (fun m ↦ B.firstColumn.radial m l) = 0 := by
        funext m
        simp [firstColumn, hl]
      rw [hcol, _root_.map_zero, zero_mul]
  · by_cases hl : l.val = 0
    · rw [ite_eq_left hl, mul_zero]
    · have hr : (fun m ↦ B.firstColumn.radial m l) = 0 := by
        funext m
        simp [firstColumn, hl]
      have hcol : (fun m ↦ B.firstColumn.polar m l) = 0 := by
        funext m
        rw [OddCoefficients.polar, hr, oddPolarCoefficients_zero]
      rw [hcol, _root_.map_zero, zero_mul]

/-- **The first column of a stored odd field is `L²`-orthogonal to the later part of another
field of the same scale**: `∫ ⟨v₀, v₁'⟩ = 0`. In the compactified variables the integral over
`θ` vanishes for every `β ∈ (0, π/2)` by the orthogonality of the angular basis. -/
theorem integral_inner_firstColumn_laterVelocity (hs : 0 < B.scale)
    (hss : B'.scale = B.scale) :
    ∫ x, ⟪B.firstColumn.cartesianVelocity x, B'.laterVelocity x⟫ = 0 := by
  have hs' : 0 < B'.scale := hss ▸ hs
  rw [integral_inner_eq_quadrant_of_tables hs
    (integrable_inner_of_memLp_two (B.firstColumn.memLp_two_cartesianVelocity hs)
      (B'.memLp_two_laterVelocity hs'))
    (S := fun k β θ ↦ (B.firstColumn.weightedVelocityTrig k).eval β θ)
    (T := fun k β θ ↦ (B'.laterWeightedVelocityTrig k).eval β θ)
    (fun k ↦ (B.firstColumn.weightedVelocityTrig k).continuous_eval)
    (fun k ↦ (B'.laterWeightedVelocityTrig k).continuous_eval)
    (fun β hβ θ _ φ k ↦ by
      have h := B.firstColumn.inner_frame_cartesianVelocity_weighted hs hβ θ φ k
      simpa only [firstColumn_scale] using h)
    (fun β hβ θ hθ φ k ↦ by
      have h := B'.inner_frame_laterVelocity_weighted hs' hβ hθ φ k
      rwa [hss] at h)
    (fun β θ ↦ sum_eval_mul_eval_pi_sub univ B.firstColumn.weightedVelocityTrig
      B'.laterWeightedVelocityTrig (fun k _ ↦
        ⟨_, B.firstColumn.weightedVelocityTrig_parityAtθ_pi_div_two k,
          B'.laterWeightedVelocityTrig_parityAtθ_pi_div_two k⟩) β θ)]
  have hzero : ∀ β ∈ Ioo (0 : ℝ) (Real.pi / 2), ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (∑ k, (B.firstColumn.weightedVelocityTrig k).eval β θ *
        (B'.laterWeightedVelocityTrig k).eval β θ) * Real.sin θ = 0 := fun β hβ ↦ by
    have hc : Real.cos β ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, Real.pi_pos], hβ.2⟩).ne'
    have hA : ∀ (θ : ℝ) (k : Fin 3), (B.firstColumn.weightedVelocityTrig k).eval β θ =
        Real.sin β / Real.cos β * (B.firstColumn.velocityTrig k).eval β θ := fun θ k ↦
      B.firstColumn.eval_weightedVelocityTrig hc θ k
    have hB : ∀ (θ : ℝ) (k : Fin 3), (B'.laterWeightedVelocityTrig k).eval β θ =
        Real.sin β / Real.cos β * (B'.laterVelocityTrig k).eval β θ := fun θ k ↦
      B'.eval_laterWeightedVelocityTrig hc θ k
    have hfun : ∀ θ, (∑ k, (B.firstColumn.weightedVelocityTrig k).eval β θ *
        (B'.laterWeightedVelocityTrig k).eval β θ) * Real.sin θ =
        (Real.sin β / Real.cos β) ^ 2 * ((∑ k, (B.firstColumn.velocityTrig k).eval β θ *
          (B'.laterVelocityTrig k).eval β θ) * Real.sin θ) := fun θ ↦ by
      simp only [hA, hB, Fin.sum_univ_three]
      ring
    simp only [hfun]
    rw [intervalIntegral.integral_const_mul,
      B.integral_sum_firstColumn_velocityTrig_mul_laterVelocityTrig_mul_sin B' β, mul_zero]
  have houter : ∫ β in (0 : ℝ)..(Real.pi / 2), ∫ θ in (0 : ℝ)..(Real.pi / 2),
      (∑ k, (B.firstColumn.weightedVelocityTrig k).eval β θ *
        (B'.laterWeightedVelocityTrig k).eval β θ) * Real.sin θ = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)),
      intervalIntegral.integral_zero]
    filter_upwards [volume.ae_ne (Real.pi / 2 : ℝ)] with β hne hβ
    rw [Set.uIoc_of_le (by positivity)] at hβ
    exact hzero β ⟨hβ.1, lt_of_le_of_ne hβ.2 hne⟩
  rw [houter, mul_zero]

/-- **The mass pairing of two stored odd fields of one scale splits by columns**:
`∫ ⟨v, v'⟩ = ∫ ⟨v₀, v₀'⟩ + ∫ ⟨v₁, v₁'⟩` for the first columns `v₀`, `v₀'` (fields of level 8's
odd layout) and the later parts `v₁`, `v₁'`. The two cross terms vanish. -/
theorem integral_inner_cartesianVelocity_pair_eq_add (hs : 0 < B.scale)
    (hss : B'.scale = B.scale) :
    ∫ x, ⟪B.cartesianVelocity x, B'.cartesianVelocity x⟫ =
      (∫ x, ⟪B.firstColumn.cartesianVelocity x, B'.firstColumn.cartesianVelocity x⟫) +
        ∫ x, ⟪B.laterVelocity x, B'.laterVelocity x⟫ := by
  have hs' : 0 < B'.scale := hss ▸ hs
  have m0 := B.firstColumn.memLp_two_cartesianVelocity hs
  have m0' := B'.firstColumn.memLp_two_cartesianVelocity hs'
  have m1 := B.memLp_two_laterVelocity hs
  have m1' := B'.memLp_two_laterVelocity hs'
  have h00 := integrable_inner_of_memLp_two m0 m0'
  have h01 := integrable_inner_of_memLp_two m0 m1'
  have h10 := integrable_inner_of_memLp_two m1 m0'
  have h11 := integrable_inner_of_memLp_two m1 m1'
  have hx : ∀ x, ⟪B.cartesianVelocity x, B'.cartesianVelocity x⟫ =
      ⟪B.firstColumn.cartesianVelocity x, B'.firstColumn.cartesianVelocity x⟫ +
        ⟪B.firstColumn.cartesianVelocity x, B'.laterVelocity x⟫ +
        (⟪B.laterVelocity x, B'.firstColumn.cartesianVelocity x⟫ +
          ⟪B.laterVelocity x, B'.laterVelocity x⟫) := fun x ↦ by
    have e : B.cartesianVelocity x = B.firstColumn.cartesianVelocity x + B.laterVelocity x :=
      congrFun B.cartesianVelocity_eq_add x
    have e' : B'.cartesianVelocity x =
        B'.firstColumn.cartesianVelocity x + B'.laterVelocity x :=
      congrFun B'.cartesianVelocity_eq_add x
    rw [e, e', inner_add_left, inner_add_right, inner_add_right]
  have hcross : ∫ x, ⟪B.laterVelocity x, B'.firstColumn.cartesianVelocity x⟫ = 0 := by
    rw [← B'.integral_inner_firstColumn_laterVelocity B hs' hss.symm]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ real_inner_comm _ _)
  have ha : Integrable fun x ↦
      ⟪B.firstColumn.cartesianVelocity x, B'.firstColumn.cartesianVelocity x⟫ +
        ⟪B.firstColumn.cartesianVelocity x, B'.laterVelocity x⟫ := h00.add h01
  have hb : Integrable fun x ↦ ⟪B.laterVelocity x, B'.firstColumn.cartesianVelocity x⟫ +
      ⟪B.laterVelocity x, B'.laterVelocity x⟫ := h10.add h11
  simp only [hx]
  rw [integral_add ha hb, integral_add h00 h01, integral_add h10 h11,
    B.integral_inner_firstColumn_laterVelocity B' hs hss, hcross, add_zero, zero_add]

/-! ### The rules on the nodes of `[0, π/2]` -/

/-- **The mass pairing of the later parts of two stored odd fields as a node sum.** For the
same positive scale `s` and every `N`, `P` with `2M + 3 < 2N`, `0 < P`, `2L ≤ P`,
`∫ ⟨v₁, v₁'⟩ = 4π s³ ∑_{j ≤ N} ∑_{n ≤ P} τ_j ω_n ∑_k (w v₁)_k (w v₁')_k` at the nodes
`(j π/(2N), n π/(2P))`, with the trapezoid weights `τ = quarterTrapezoidWeight N` and
`ω = quarterSinWeight P`. The weighted tables are even about `β = 0` and about `β = π/2`. -/
theorem integral_inner_laterVelocity_eq_nodes (hs : 0 < B.scale) (hss : B'.scale = B.scale)
    {N P : ℕ} (hN : 2 * M + 3 < 2 * N) (hP : 0 < P) (hLP : 2 * L ≤ P) :
    ∫ x, ⟪B.laterVelocity x, B'.laterVelocity x⟫ =
      4 * Real.pi * B.scale ^ 3 * ∑ j : Fin (N + 1), ∑ n : Fin (P + 1),
        quarterTrapezoidWeight N j * quarterSinWeight P n *
          ∑ k, (B.laterWeightedVelocityTrig k).eval (j * Real.pi / (2 * N))
              (n * Real.pi / (2 * P)) *
            (B'.laterWeightedVelocityTrig k).eval (j * Real.pi / (2 * N))
              (n * Real.pi / (2 * P)) := by
  have hs' : 0 < B'.scale := hss ▸ hs
  rw [integral_inner_eq_quadrant_of_tables hs
    (integrable_inner_of_memLp_two (B.memLp_two_laterVelocity hs)
      (B'.memLp_two_laterVelocity hs'))
    (S := fun k β θ ↦ (B.laterWeightedVelocityTrig k).eval β θ)
    (T := fun k β θ ↦ (B'.laterWeightedVelocityTrig k).eval β θ)
    (fun k ↦ (B.laterWeightedVelocityTrig k).continuous_eval)
    (fun k ↦ (B'.laterWeightedVelocityTrig k).continuous_eval)
    (fun β hβ θ hθ φ k ↦ B.inner_frame_laterVelocity_weighted hs hβ hθ φ k)
    (fun β hβ θ hθ φ k ↦ by
      have h := B'.inner_frame_laterVelocity_weighted hs' hβ hθ φ k
      rwa [hss] at h)
    (fun β θ ↦ sum_eval_mul_eval_pi_sub univ B.laterWeightedVelocityTrig
      B'.laterWeightedVelocityTrig (fun k _ ↦
        ⟨_, B.laterWeightedVelocityTrig_parityAtθ_pi_div_two k,
          B'.laterWeightedVelocityTrig_parityAtθ_pi_div_two k⟩) β θ)]
  rw [integral_integral_sum_mul_mul_sin_eq_rule univ _ _ hN hP hLP
    (fun k _ ↦ ⟨_, B.laterWeightedVelocityTrig_parityAtβ_zero k,
      B'.laterWeightedVelocityTrig_parityAtβ_zero k⟩)
    (fun k _ ↦ ⟨_, B.laterWeightedVelocityTrig_parityAtβ_pi_div_two k,
      B'.laterWeightedVelocityTrig_parityAtβ_pi_div_two k⟩)
    (fun k _ ↦ ⟨_, B.laterWeightedVelocityTrig_parityAtθ_zero k,
      B'.laterWeightedVelocityTrig_parityAtθ_zero k⟩)
    (fun k _ ↦ ⟨_, B.laterWeightedVelocityTrig_parityAtθ_pi_div_two k,
      B'.laterWeightedVelocityTrig_parityAtθ_pi_div_two k⟩)]

/-- **The mass pairing of two stored odd fields as a sum over the nodes of `[0, π/2]`.** For
stored odd fields `B`, `B'` with the same positive scale `s` and every `N`, `P` with
`2M + 3 < 2N`, `0 < P`, `2L ≤ P`,
`∫ ⟨v, v'⟩ = 4π s³ ∑_{j ≤ N} ∑_{n ≤ P} τ_j ω_n ∑_k ((w v₀)_k (w v₀')_k + (w v₁)_k (w v₁')_k)` at
the nodes `(j π/(2N), n π/(2P))`: the weighted tables of the first columns and of the later
parts are paired separately, and the weights `τ = quarterTrapezoidWeight N`,
`ω = quarterSinWeight P` are those of the trapezoid and the sine rule. The rule has no
remainder. -/
theorem integral_inner_cartesianVelocity_pair_eq_nodes (hs : 0 < B.scale)
    (hss : B'.scale = B.scale) {N P : ℕ} (hN : 2 * M + 3 < 2 * N) (hP : 0 < P)
    (hLP : 2 * L ≤ P) :
    ∫ x, ⟪B.cartesianVelocity x, B'.cartesianVelocity x⟫ =
      4 * Real.pi * B.scale ^ 3 * ∑ j : Fin (N + 1), ∑ n : Fin (P + 1),
        quarterTrapezoidWeight N j * quarterSinWeight P n *
          ∑ k, ((B.firstColumn.weightedVelocityTrig k).eval (j * Real.pi / (2 * N))
                (n * Real.pi / (2 * P)) *
              (B'.firstColumn.weightedVelocityTrig k).eval (j * Real.pi / (2 * N))
                (n * Real.pi / (2 * P)) +
            (B.laterWeightedVelocityTrig k).eval (j * Real.pi / (2 * N))
                (n * Real.pi / (2 * P)) *
              (B'.laterWeightedVelocityTrig k).eval (j * Real.pi / (2 * N))
                (n * Real.pi / (2 * P))) := by
  have h0 := B.firstColumn.integral_inner_cartesianVelocity_eq_nodes B'.firstColumn hs hss
    hN hP hLP
  simp only [firstColumn_scale] at h0
  rw [B.integral_inner_cartesianVelocity_pair_eq_add B' hs hss, h0,
    B.integral_inner_laterVelocity_eq_nodes B' hs hss hN hP hLP, ← mul_add,
    ← sum_add_distrib]
  refine congrArg _ (sum_congr rfl fun j _ ↦ ?_)
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [← mul_add, ← sum_add_distrib]

/-! ### The Gram matrix of a family from node values -/

/-- The six weighted velocity tables of the two parts of a stored odd field: the first column
(`p.1 = 0`) and the later columns with the swirl (`p.1 = 1`), in the frame component `p.2`. -/
def partWeightedVelocityTrig (p : Fin 2 × Fin 3) : TrigPoly2 (2 * M + 3) (2 * L) ℝ :=
  if p.1 = 0 then B.firstColumn.weightedVelocityTrig p.2 else B.laterWeightedVelocityTrig p.2

/-- The sum over the six tables of the products of two fields is the sum over the frame
components of the products of the first columns plus the products of the later parts. -/
theorem sum_partWeightedVelocityTrig_mul (β θ : ℝ) :
    ∑ p : Fin 2 × Fin 3, (B.partWeightedVelocityTrig p).eval β θ *
        (B'.partWeightedVelocityTrig p).eval β θ =
      ∑ k, ((B.firstColumn.weightedVelocityTrig k).eval β θ *
          (B'.firstColumn.weightedVelocityTrig k).eval β θ +
        (B.laterWeightedVelocityTrig k).eval β θ *
          (B'.laterWeightedVelocityTrig k).eval β θ) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, ← sum_add_distrib]
  simp [partWeightedVelocityTrig]

/-- The value of the weighted table `p` of a stored odd field at the node `(a, b)` of the rule
with `N + 1` nodes `a π / (2N)` in `β` and `P + 1` nodes `b π / (2P)` in `θ`. -/
def partNodeValue (N P : ℕ) (p : Fin 2 × Fin 3) (a : Fin (N + 1)) (b : Fin (P + 1)) : ℝ :=
  (B.partWeightedVelocityTrig p).eval (a * Real.pi / (2 * N)) (b * Real.pi / (2 * P))

variable {n : ℕ}

/-- **The mass Gram matrix of a family of stored odd fields is a node Gram matrix.** For fields
`F j` of one positive scale `s` and `N`, `P` with `2M + 3 < 2N`, `0 < P`, `2L ≤ P`,
`∫ ⟨v_i, v_j⟩ = 4π s³ · nodeGramOf τ ω E i j`: the node Gram matrix of the values `E` of the six
weighted tables at the nodes, with the weights `τ = quarterTrapezoidWeight N` and
`ω = quarterSinWeight P`. -/
theorem integral_inner_cartesianVelocity_eq_nodeGramOf (F : Fin n → CandidateCoefficients M L)
    {s : ℝ} (hs : 0 < s) (hF : ∀ j, (F j).scale = s) {N P : ℕ} (hN : 2 * M + 3 < 2 * N)
    (hP : 0 < P) (hLP : 2 * L ≤ P) (i j : Fin n) :
    ∫ x, ⟪(F i).cartesianVelocity x, (F j).cartesianVelocity x⟫ =
      4 * Real.pi * s ^ 3 * nodeGramOf (fun a : Fin (N + 1) ↦ quarterTrapezoidWeight N a)
        (fun b : Fin (P + 1) ↦ quarterSinWeight P b) (fun j ↦ (F j).partNodeValue N P) i j := by
  have h := (F i).integral_inner_cartesianVelocity_pair_eq_nodes (F j)
    (by rw [hF i]; exact hs) (by rw [hF i, hF j]) hN hP hLP
  rw [hF i] at h
  rw [h, nodeGramOf, Fintype.sum_prod_type]
  refine congrArg _ (sum_congr rfl fun a _ ↦ ?_)
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [← (F i).sum_partWeightedVelocityTrig_mul (F j), mul_sum]
  rfl

end NavierStokes.SpectralProfile.Eigenpair.CandidateCoefficients

namespace NavierStokes.Nonuniqueness.Exact.November

open MeasureTheory PDE.Analysis CAS.Analysis NavierStokes.SpectralProfile
open scoped RealInnerProductSpace

/-- **The entry `H i j` as a sum over the nodes of `[0, π/2]`**: for `N > 301` and `P ≥ 300`,
`∫ ⟨Φ_i, Φ_j⟩ = 4π · 22³ ∑_{a ≤ N} ∑_{n ≤ P} τ_a ω_n ∑_k ((w Φ_i⁰)_k (w Φ_j⁰)_k +
(w Φ_i¹)_k (w Φ_j¹)_k)` at the nodes `(a π/(2N), n π/(2P))`, with the weighted tables of the
first columns and of the later parts of the two raw odd inverse fields and the positive weights
of the trapezoid and the sine rule. -/
theorem gramPhiRawOdd_eq_nodes (i j : Fin 25) {N P : ℕ} (hN : 301 < N) (hP : 300 ≤ P) :
    gramPhiRawOdd i j =
      4 * Real.pi * 22 ^ 3 * ∑ a : Fin (N + 1), ∑ n : Fin (P + 1),
        quarterTrapezoidWeight N a * quarterSinWeight P n *
          ∑ k, (((rawInverseOdd i).firstColumn.weightedVelocityTrig k).eval
                (a * Real.pi / (2 * N)) (n * Real.pi / (2 * P)) *
              ((rawInverseOdd j).firstColumn.weightedVelocityTrig k).eval
                (a * Real.pi / (2 * N)) (n * Real.pi / (2 * P)) +
            ((rawInverseOdd i).laterWeightedVelocityTrig k).eval
                (a * Real.pi / (2 * N)) (n * Real.pi / (2 * P)) *
              ((rawInverseOdd j).laterWeightedVelocityTrig k).eval
                (a * Real.pi / (2 * N)) (n * Real.pi / (2 * P))) := by
  have h := (rawInverseOdd i).integral_inner_cartesianVelocity_pair_eq_nodes (rawInverseOdd j)
    (by rw [rawInverseOdd_scale]; norm_num)
    (by rw [rawInverseOdd_scale, rawInverseOdd_scale]) (N := N) (P := P) (by omega)
    (by omega) (by omega)
  rw [rawInverseOdd_scale] at h
  exact h

/-- **The mass `b_j` as a sum over the nodes of `[0, π/2]`**: for `N > 301` and `P ≥ 300`,
`∫ ⟨Φ_j, v̄⟩` is `‖v_raw‖⁻¹ · 4π · 22³ ∑_{a ≤ N} ∑_{n ≤ P} τ_a ω_n ∑_k ((w Φ_j⁰)_k (w v⁰)_k +
(w Φ_j¹)_k (w v¹)_k)` at the nodes, with the weighted tables of the first columns and of the
later parts of the raw odd inverse field and of the raw eigenfunction. -/
theorem massPhiVbar_eq_nodes (j : Fin 25) {N P : ℕ} (hN : 301 < N) (hP : 300 ≤ P) :
    massPhiVbar j =
      rawNorm⁻¹ * (4 * Real.pi * 22 ^ 3 * ∑ a : Fin (N + 1), ∑ n : Fin (P + 1),
        quarterTrapezoidWeight N a * quarterSinWeight P n *
          ∑ k, (((rawInverseOdd j).firstColumn.weightedVelocityTrig k).eval
                (a * Real.pi / (2 * N)) (n * Real.pi / (2 * P)) *
              (rawEigenfunction.firstColumn.weightedVelocityTrig k).eval
                (a * Real.pi / (2 * N)) (n * Real.pi / (2 * P)) +
            ((rawInverseOdd j).laterWeightedVelocityTrig k).eval
                (a * Real.pi / (2 * N)) (n * Real.pi / (2 * P)) *
              (rawEigenfunction.laterWeightedVelocityTrig k).eval
                (a * Real.pi / (2 * N)) (n * Real.pi / (2 * P)))) := by
  have h := (rawInverseOdd j).integral_inner_cartesianVelocity_pair_eq_nodes rawEigenfunction
    (by rw [rawInverseOdd_scale]; norm_num)
    (by rw [rawEigenfunction_scale, rawInverseOdd_scale]) (N := N) (P := P) (by omega)
    (by omega) (by omega)
  rw [rawInverseOdd_scale] at h
  rw [massPhiVbar_eq_inv_mul_integral, h]

end NavierStokes.Nonuniqueness.Exact.November
