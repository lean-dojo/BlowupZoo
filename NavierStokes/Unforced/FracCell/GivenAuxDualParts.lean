/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.Defs
public import NavierStokes.Unforced.FracCell.GivenProfileDefs
public import NavierStokes.Unforced.FracCell.ReductionAdjointDefs
public import NavierStokes.Unforced.FracCell.Defs
public import NavierStokes.Unforced.FracCell.StatementDefs
public import NavierStokes.Unforced.FracCell.GivenAuxDualPartsRest
import PDE.Analysis.Integration.CompactPairing
import PDE.Analysis.Scalar.Discrete
import PDE.Analysis.Topology.Continuity

/-!
# Trace regular fields: one atom term, one field mode, one flux term

## Motivation

The dual fields of an adjoint must be in `L²` with a weak gradient in `L²` and a weak Laplacian
that is square integrable with the weight `|y|`. This module defines this regularity
(`IsTraceRegular`, and `IsRadialFluxRegular` for matrix fields) and proves it for the three
building blocks of the given fields.
It serves the step from a cell system to the certificate in the analogue with fractional
dissipation, and the cell layer of the unforced equations uses several of its lemmas
(question `unforced`).

## The idea

Let `X` be a Lipschitz field in `L²` whose derivative has columns in `L²`, and let each column
`∂ₖX` have a weak gradient `Hₖ`. Then the classical derivative of `X` is a weak gradient
(integration by parts for Lipschitz functions), and `-∑ₖ Hₖ eₖ` is a weak `-ΔX`: one moves one
derivative at a time from the test field to `X`. If `|y| ∑ₖ Hₖ eₖ` is in `L²`, the field is
trace regular. The imported module supplies these inputs for an atom term and for a field mode.
A flux term is the rank one matrix `v ↦ ⟨y/|y|, v⟩ X(y)`; its weak divergence comes from the
imported module as well. The module also proves elementary facts on splines: a polynomial is
bounded on the unit square, a spline that vanishes to second order at `t = 1` is at most
`K (1 - t)²`, and atom terms are measurable.

## Main results

* **definition** `Breakdown.CellCert.GivenFields.IsTraceRegular`: `X` is in `L²`, differentiable
  almost everywhere, its derivative is a weak gradient with columns in `L²`, and there is a
  locally integrable `L` with `∫ ⟨X, -Δφ⟩ = ∫ ⟨L, φ⟩` for test fields `φ` and `|y| L` in `L²`.
* **definition** `Breakdown.CellCert.GivenFields.IsRadialFluxRegular`: a matrix field `Y` is
  measurable with columns in `L²` and has a weak divergence `D`, locally integrable with
  `|y| D` in `L²`.
* **all** `Breakdown.CellCert.GivenFields.atomTerm_traceRegular`: for valid chart parameters,
  `a ≤ 1`, an atom spline `S` and `|M| = a` when `j = 0`, the field
  `y ↦ Re(w · decayFactor P y · atomTerm P j a M β S y) eᵢ` is trace regular, for every complex
  `w` and every `i`.
* **all** `Breakdown.CellCert.GivenFields.fieldMode_traceRegular`: for `IsFieldData P 3 D` and
  a mode `n` of `D`, the summand of `fieldOf P D β` that belongs to `n` is trace regular.
* **all** `Breakdown.CellCert.GivenFields.fluxTerm_radialRegular`: for a flux spline `S`
  (`IsFluxSpline S`), the matrix field `v ↦ ⟨y/|y|, v⟩ X(y)`, with `X` a term as in the first
  item, is radial flux regular.
* **general lemma** `Breakdown.CellCert.GivenFields.DualPartsInternal.traceRegular_of_parts`,
  `Breakdown.CellCert.GivenFields.DualPartsInternal.trace_of_cols`: the criterion of the
  first paragraph and its step from the weak gradients of the columns to the weak `-ΔX`.
* **general lemma** `PDE.Analysis.exists_norm_mvPolynomial_eval_le` (in `PDE.Analysis.Topology.Continuity`),
  `Breakdown.CellCert.GivenFields.DualPartsInternal.tail_bound_split`: a polynomial in two variables
  is bounded on `|t| ≤ 1`, `|u| ≤ 1`; a spline on a tensor mesh whose last row in `t` vanishes with
  its `t` derivative at `t = 1` satisfies `‖S.eval odd t x‖ ≤ K (1 - t)²`.
* **general lemma** `Breakdown.CellCert.GivenFields.DualPartsInternal.atom_measurable`,
  `Breakdown.CellCert.GivenFields.DualPartsInternal.chart_facts`: measurability
  of atom terms; `0 ≤ t < 1`, `|x| ≤ 1` and `0 < 1 - t ≤ max(L0, 1) / (1 + |y|)` in the chart.

and 16 further lemmas, among them
`Breakdown.CellCert.GivenFields.DualPartsInternal.cellIndex_measurable` and the square
integrability of a term with a tail.

## Relations

The inputs (`atomTerm_boundedSlope`, `atomTerm_gradMemLpTwo`, `atomTerm_second`, the same for
`fieldMode`, and `fluxTerm_radialDiv`) come from
`NavierStokes.Unforced.FracCell.GivenAuxDualPartsRest`, and so does the weak gradient of a
Lipschitz field, `Breakdown.CellCert.GivenFields.DualRestInternal.weak_of_slopeBound`; the
measurability of spline evaluations is
`Breakdown.CellCert.GivenFields.OpenLeavesInternal.eval_measurable` of
`NavierStokes.Unforced.FracCell.GivenAuxDualPartsRestOpenLeaves`. The three end results are
used by `NavierStokes.Unforced.FracCell.GivenAuxDual`. The spline lemmas are used by
`NavierStokes.Unforced.FracCell.GivenAuxAdjointCore`,
`NavierStokes.Unforced.FracCell.GivenAuxInverseSquareModes`,
`NavierStokes.Unforced.CellReduction.PotFluxDecayJet` and
`NavierStokes.Unforced.CertCell.InstanceBasic`.

## What stays open

Nothing inside the module: the three end results hold for all chart data with the stated class
conditions. No bound of the norms is given, only membership.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace GivenFields

open SteadyCert

structure IsTraceRegular (X : Space → Space) : Prop where
  two : MemLp X 2 volume
  diff : ∀ᵐ y ∂volume, DifferentiableAt ℝ X y
  grad : IsWeakGradientOf X (fun y => fderiv ℝ X y)
  gradTwo : ∀ i : Fin 3, MemLp (fun y => fderiv ℝ X y (unitVector i)) 2 volume
  trace : ∃ L : Space → Space, CellCert.Reduction.IsWeakNegTraceOf X L ∧ LocallyIntegrable L volume ∧
    MemLp (fun y => ‖y‖ • L y) 2 volume

structure IsRadialFluxRegular (Y : Space → (Space →L[ℝ] Space)) : Prop where
  meas : AEStronglyMeasurable Y volume
  cols : ∀ i : Fin 3, MemLp (fun y => Y y (unitVector i)) 2 volume
  div : ∃ D : Space → Space, CellCert.Reduction.IsWeakMatrixDivergenceOf Y D ∧ LocallyIntegrable D volume ∧
    MemLp (fun y => ‖y‖ • D y) 2 volume

namespace DualPartsInternal

theorem vec_weak {v : Space → Space} {G : Space → (Space →L[ℝ] Space)} (hw : IsWeakGradientOf v G)
    (hv : LocallyIntegrable v volume) (j : Fin 3) (hG : LocallyIntegrable (fun y => G y (unitVector j)) volume)
    {Φ : Space → Space} (hΦ : IsTestVectorField Φ) :
    ∫ y, inner ℝ (v y) (fderiv ℝ Φ y (unitVector j)) = -∫ y, inner ℝ (G y (unitVector j)) (Φ y) := by
  have hcomp : ∀ c : Fin 3, Integrable (fun y => fderiv ℝ Φ y (unitVector j) c * v y c) ∧
      Integrable (fun y => Φ y c * G y (unitVector j) c) ∧
      ∫ y, fderiv ℝ Φ y (unitVector j) c * v y c = -∫ y, Φ y c * G y (unitVector j) c := by
    intro c
    have hT := SteadyCert.comp_test hΦ c
    have h := hw _ hT j
    have hi1 : Integrable (fun y => fderiv ℝ (fun z => Φ z c) y (unitVector j) • v y) :=
      hv.integrable_smul_left_of_hasCompactSupport
        ((hT.1.continuous_fderiv (by simp)).clm_apply continuous_const)
        ((hT.2.fderiv (𝕜 := ℝ)).comp_left (g := fun T : Space →L[ℝ] ℝ => T (unitVector j)) (by simp))
    have hi2 : Integrable (fun y => (fun z => Φ z c) y • G y (unitVector j)) :=
      hG.integrable_smul_left_of_hasCompactSupport hT.1.continuous hT.2
    have e := congrArg (EuclideanSpace.proj c : Space →L[ℝ] ℝ) h
    rw [map_neg, ← (EuclideanSpace.proj c : Space →L[ℝ] ℝ).integral_comp_comm hi1,
      ← (EuclideanSpace.proj c : Space →L[ℝ] ℝ).integral_comp_comm hi2] at e
    refine ⟨?_, ?_, by simpa [coord_dir hΦ.1 c] using e⟩
    · simpa [coord_dir hΦ.1 c] using ((EuclideanSpace.proj c : Space →L[ℝ] ℝ).integrable_comp hi1)
    · simpa using ((EuclideanSpace.proj c : Space →L[ℝ] ℝ).integrable_comp hi2)
  have l1 : ∀ y, inner ℝ (v y) (fderiv ℝ Φ y (unitVector j)) = ∑ c, fderiv ℝ Φ y (unitVector j) c * v y c := by
    intro y; simp [PiLp.inner_apply]
  have l2 : ∀ y, inner ℝ (G y (unitVector j)) (Φ y) = ∑ c, Φ y c * G y (unitVector j) c := by
    intro y; simp [PiLp.inner_apply]
  simp_rw [l1, l2]
  rw [integral_finsetSum _ (fun c _ => (hcomp c).1), integral_finsetSum _ (fun c _ => (hcomp c).2.1),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun c _ => (hcomp c).2.2)

theorem dir_test {Φ : Space → Space} (hΦ : IsTestVectorField Φ) (i : Fin 3) :
    IsTestVectorField (fun z => fderiv ℝ Φ z (unitVector i)) := by
  refine ⟨(hΦ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, ?_⟩
  exact (hΦ.2.fderiv (𝕜 := ℝ)).comp_left (g := fun T : Space →L[ℝ] Space => T (unitVector i)) (by simp)

theorem trace_of_cols {X : Space → Space} {H : Fin 3 → Space → (Space →L[ℝ] Space)}
    (hw : IsWeakGradientOf X (fun y => fderiv ℝ X y)) (hX : LocallyIntegrable X volume)
    (hG : ∀ i, LocallyIntegrable (fun y => fderiv ℝ X y (unitVector i)) volume)
    (hH : ∀ i, IsWeakGradientOf (fun y => fderiv ℝ X y (unitVector i)) (H i))
    (hHi : ∀ i, LocallyIntegrable (fun y => H i y (unitVector i)) volume) :
    CellCert.Reduction.IsWeakNegTraceOf X (fun y => -∑ i, H i y (unitVector i)) := by
  intro Φ hΦ
  have hΨ := fun i => dir_test hΦ i
  have s1 : ∀ i, ∫ y, inner ℝ (X y) (fderiv ℝ (fun z => fderiv ℝ Φ z (unitVector i)) y (unitVector i)) =
      ∫ y, inner ℝ (H i y (unitVector i)) (Φ y) := by
    intro i
    rw [vec_weak hw hX i (hG i) (hΨ i), vec_weak (hH i) (hG i) i (hHi i) hΦ, neg_neg]
  have i1 : ∀ i, Integrable (fun y => inner ℝ (X y) (fderiv ℝ (fun z => fderiv ℝ Φ z (unitVector i)) y (unitVector i))) :=
    fun i => MeasureTheory.LocallyIntegrable.integrable_inner_right_of_hasCompactSupport hX (((hΨ i).1.continuous_fderiv (by simp)).clm_apply continuous_const)
      (((hΨ i).2.fderiv (𝕜 := ℝ)).comp_left (g := fun T : Space →L[ℝ] Space => T (unitVector i)) (by simp))
  have i2 : ∀ i, Integrable (fun y => inner ℝ (H i y (unitVector i)) (Φ y)) :=
    fun i => MeasureTheory.LocallyIntegrable.integrable_inner_right_of_hasCompactSupport (hHi i) hΦ.1.continuous hΦ.2
  have l1 : ∀ y, inner ℝ (X y) (-sumSecondPartialsAt Φ y) =
      -∑ i, inner ℝ (X y) (fderiv ℝ (fun z => fderiv ℝ Φ z (unitVector i)) y (unitVector i)) := by
    intro y; rw [ssp_eq hΦ.1, inner_neg_right, inner_sum]
  have l2 : ∀ y, inner ℝ (-∑ i, H i y (unitVector i)) (Φ y) = -∑ i, inner ℝ (H i y (unitVector i)) (Φ y) := by
    intro y; rw [inner_neg_left, sum_inner]
  simp_rw [l1, l2]
  rw [integral_neg, integral_neg, integral_finsetSum _ (fun i _ => i1 i), integral_finsetSum _ (fun i _ => i2 i)]
  exact congrArg Neg.neg (Finset.sum_congr rfl (fun i _ => s1 i))


theorem traceRegular_of_parts {X : Space → Space} {C : NNReal} (hX : LipschitzWith C X) (h2 : MemLp X 2 volume)
    (hg2 : ∀ k : Fin 3, MemLp (fun y => fderiv ℝ X y (unitVector k)) 2 volume)
    (hH : ∃ H : Fin 3 → Space → (Space →L[ℝ] Space),
      (∀ k, IsWeakGradientOf (fun y => fderiv ℝ X y (unitVector k)) (H k)) ∧
      (∀ k, LocallyIntegrable (fun y => H k y (unitVector k)) volume) ∧
      MemLp (fun y => ‖y‖ • ∑ k, H k y (unitVector k)) 2 volume) :
    IsTraceRegular X := by
  obtain ⟨H, hw, hl, hm⟩ := hH
  have hgw := Breakdown.CellCert.GivenFields.DualRestInternal.weak_of_slopeBound hX
  refine ⟨h2, hX.ae_differentiableAt, hgw, hg2, ⟨fun y => -∑ k, H k y (unitVector k), ?_, ?_, ?_⟩⟩
  · exact trace_of_cols hgw (h2.locallyIntegrable (by norm_num))
      (fun k => (hg2 k).locallyIntegrable (by norm_num)) hw hl
  · exact (locallyIntegrable_finsetSum _ (fun k _ => hl k)).neg
  · have e : (fun y : Space => ‖y‖ • -∑ k, H k y (unitVector k)) =
        -(fun y : Space => ‖y‖ • ∑ k, H k y (unitVector k)) := by
      funext y; simp [smul_neg]
    rw [e]
    exact hm.neg

theorem radial_le (y : Space) (k : Fin 3) :
    ‖(innerSL ℝ (ofComponents (radialVec y))) (unitVector k)‖ ≤ 1 := by
  have e : (innerSL ℝ (ofComponents (radialVec y))) (unitVector k) = radialVec y k := by
    simp [innerSL_apply_apply, unitVector, EuclideanSpace.inner_single_right, ofComponents_apply]
  rw [e, radialVec, Real.norm_eq_abs, abs_div, abs_norm]
  rcases (norm_nonneg y).eq_or_lt with h | h
  · simp [← h]
  · rw [div_le_one h]
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y k

theorem fluxRegular_of_parts {X : Space → Space} {D : Space → Space} (h2 : MemLp X 2 volume)
    (hD : CellCert.Reduction.IsWeakMatrixDivergenceOf
      (fun y => (innerSL ℝ (ofComponents (radialVec y))).smulRight (X y)) D)
    (hDl : LocallyIntegrable D volume) (hDm : MemLp (fun y => ‖y‖ • D y) 2 volume) :
    IsRadialFluxRegular (fun y => (innerSL ℝ (ofComponents (radialVec y))).smulRight (X y)) := by
  have hv : AEStronglyMeasurable (fun y : Space => ofComponents (radialVec y)) volume := by
    have e : (fun y : Space => ofComponents (radialVec y)) = fun y => ‖y‖⁻¹ • y := funext g_rvec_eq
    rw [e]
    exact (measurable_norm.inv.smul measurable_id).aestronglyMeasurable
  let B : Space →L[ℝ] Space →L[ℝ] (Space →L[ℝ] Space) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ Space Space).comp (innerSL ℝ)
  have hB : ∀ a b : Space, B a b = (innerSL ℝ a).smulRight b := fun a b => rfl
  have hmeas : AEStronglyMeasurable (fun y => (innerSL ℝ (ofComponents (radialVec y))).smulRight (X y)) volume := by
    have h := B.continuous₂.comp_aestronglyMeasurable (hv.prodMk h2.aestronglyMeasurable)
    simpa only [Function.comp_def, Function.uncurry_apply_pair, hB] using h
  refine ⟨hmeas, fun k => ?_, ⟨D, hD, hDl, hDm⟩⟩
  refine h2.of_le (hmeas.apply_continuousLinearMap (unitVector k)) (Filter.Eventually.of_forall (fun y => ?_))
  rw [ContinuousLinearMap.smulRight_apply, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (radial_le y k)

theorem poly_endRemainder (p : MvPolynomial (Fin 2) ℂ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t u : ℝ, 0 ≤ t → t ≤ 1 → |u| ≤ 1 →
    ‖MvPolynomial.eval ![(t : ℂ), (u : ℂ)] p - MvPolynomial.eval ![(1 : ℂ), (u : ℂ)] p -
      ((t : ℂ) - 1) * MvPolynomial.eval ![(1 : ℂ), (u : ℂ)] (MvPolynomial.pderiv 0 p)‖ ≤ C * (1 - t) ^ 2 := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, le_rfl, fun t u _ _ _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨B1, h1, hB1⟩ := hp
    obtain ⟨B2, h2, hB2⟩ := hq
    refine ⟨B1 + B2, by positivity, fun t u ht0 ht hu => ?_⟩
    have e : MvPolynomial.eval ![(t : ℂ), (u : ℂ)] (p + q) - MvPolynomial.eval ![(1 : ℂ), (u : ℂ)] (p + q) -
        ((t : ℂ) - 1) * MvPolynomial.eval ![(1 : ℂ), (u : ℂ)] (MvPolynomial.pderiv 0 (p + q)) =
        (MvPolynomial.eval ![(t : ℂ), (u : ℂ)] p - MvPolynomial.eval ![(1 : ℂ), (u : ℂ)] p -
          ((t : ℂ) - 1) * MvPolynomial.eval ![(1 : ℂ), (u : ℂ)] (MvPolynomial.pderiv 0 p)) +
        (MvPolynomial.eval ![(t : ℂ), (u : ℂ)] q - MvPolynomial.eval ![(1 : ℂ), (u : ℂ)] q -
          ((t : ℂ) - 1) * MvPolynomial.eval ![(1 : ℂ), (u : ℂ)] (MvPolynomial.pderiv 0 q)) := by
      simp only [map_add]; ring
    rw [e, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hB1 t u ht0 ht hu) (hB2 t u ht0 ht hu))
  | mul_X p n hp =>
    obtain ⟨C, h0, hC⟩ := hp
    obtain ⟨B, hB0, hB⟩ := exists_norm_mvPolynomial_eval_le (MvPolynomial.pderiv 0 p)
    have h1u : ∀ u : ℝ, |u| ≤ 1 → ‖MvPolynomial.eval ![(1 : ℂ), (u : ℂ)] (MvPolynomial.pderiv 0 p)‖ ≤ B := by
      intro u hu
      have := hB 1 u (by norm_num) hu
      simpa using this
    refine ⟨C + B, by positivity, fun t u ht0 ht hu => ?_⟩
    set a := MvPolynomial.eval ![(t : ℂ), (u : ℂ)] p
    set b := MvPolynomial.eval ![(1 : ℂ), (u : ℂ)] p
    set d := MvPolynomial.eval ![(1 : ℂ), (u : ℂ)] (MvPolynomial.pderiv 0 p)
    have hR := hC t u ht0 ht hu
    have hd := h1u u hu
    have hsq : 0 ≤ (1 - t) ^ 2 := sq_nonneg _
    fin_cases n
    · have e : MvPolynomial.eval ![(t : ℂ), (u : ℂ)] (p * MvPolynomial.X 0) -
          MvPolynomial.eval ![(1 : ℂ), (u : ℂ)] (p * MvPolynomial.X 0) -
          ((t : ℂ) - 1) * MvPolynomial.eval ![(1 : ℂ), (u : ℂ)] (MvPolynomial.pderiv 0 (p * MvPolynomial.X 0)) =
          (t : ℂ) * (a - b - ((t : ℂ) - 1) * d) + ((t : ℂ) - 1) ^ 2 * d := by
        simp only [Derivation.leibniz, MvPolynomial.pderiv_X_self, map_add, map_mul, smul_eq_mul,
          MvPolynomial.eval_X, map_one, a, b, d]
        simp
        ring
      simp only [Fin.zero_eta] at *
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
      have h2 : ‖(t : ℂ) - 1‖ = 1 - t := by
        rw [show (t : ℂ) - 1 = ((t - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (by linarith)]
        ring
      rw [h2]
      nlinarith [norm_nonneg (a - b - ((t : ℂ) - 1) * d), mul_le_mul_of_nonneg_left hd hsq]
    · have e : MvPolynomial.eval ![(t : ℂ), (u : ℂ)] (p * MvPolynomial.X 1) -
          MvPolynomial.eval ![(1 : ℂ), (u : ℂ)] (p * MvPolynomial.X 1) -
          ((t : ℂ) - 1) * MvPolynomial.eval ![(1 : ℂ), (u : ℂ)] (MvPolynomial.pderiv 0 (p * MvPolynomial.X 1)) =
          (u : ℂ) * (a - b - ((t : ℂ) - 1) * d) := by
        simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, MvPolynomial.eval_X, a, b, d]
        simp [MvPolynomial.pderiv_X]
        ring
      simp only [Fin.mk_one] at *
      rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have := mul_le_mul hu hR (norm_nonneg _) zero_le_one
      nlinarith [mul_le_mul_of_nonneg_left hd hsq]

theorem tail_bound_split (S : Spline) (hmesh : IsTensorMesh S.mesh)
    (htail : ∀ k < cellCount S.mesh.xBreaks, atFirst 1 (S.piece (atomLastT S) k) = 0 ∧
      atFirst 1 (tDeriv 1 (S.piece (atomLastT S) k)) = 0) (odd : Bool) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ t x : ℝ, 0 ≤ t → t < 1 → |x| ≤ 1 → ‖S.eval odd t x‖ ≤ K * (1 - t) ^ 2 := by
  set It := (S.mesh.tBreaks.drop 1).dropLast with hIt
  set Ix := (S.mesh.xBreaks.drop 1).dropLast with hIx
  have hlt : ∀ e ∈ It, e < 1 := lt_getLast_of_mem_dropLast_drop hmesh.t_sorted hmesh.t_last
  have hlx := two_le_length_of_head_eq_zero_of_getLast_eq_one _ hmesh.x_first hmesh.x_last
  set fs : Finset ℝ := insert 0 It.toFinset with hfs
  have hne : fs.Nonempty := Finset.insert_nonempty _ _
  set b := fs.max' hne with hb
  have hb1 : b < 1 := by
    rw [hb, Finset.max'_lt_iff]
    intro e he
    rw [hfs, Finset.mem_insert, List.mem_toFinset] at he
    rcases he with rfl | he
    · norm_num
    · exact hlt e he
  have hbe : ∀ e ∈ It, e ≤ b := fun e he => Finset.le_max' _ _ (by simp [hfs, he])
  set R := Finset.range (It.length + 1) ×ˢ Finset.range (Ix.length + 1) with hR
  choose B hB0 hB using fun ik : ℕ × ℕ => exists_norm_mvPolynomial_eval_le (S.piece ik.1 ik.2)
  choose C hC0 hC using fun k : ℕ => poly_endRemainder (S.piece (atomLastT S) k)
  set Bt := ∑ ik ∈ R, B ik with hBt
  set Ct := ∑ k ∈ Finset.range (Ix.length + 1), C k with hCt
  have hBt0 : 0 ≤ Bt := Finset.sum_nonneg (fun ik _ => hB0 ik)
  have hCt0 : 0 ≤ Ct := Finset.sum_nonneg (fun k _ => hC0 k)
  have h1b : 0 < 1 - b := by linarith
  refine ⟨Ct + Bt / (1 - b) ^ 2, by positivity, fun t x ht0 ht1 hx => ?_⟩
  have hnorm : ‖S.eval odd t x‖ = ‖S.evalHalf t |x|‖ := by
    unfold Spline.eval
    split_ifs <;> simp
  rw [hnorm]
  have hu0 : |(|x|)| ≤ 1 := by rwa [abs_abs]
  have hti : cellIndex S.mesh.tBreaks t ≤ It.length := List.length_filter_le _ _
  have hxi : cellIndex S.mesh.xBreaks |x| ≤ Ix.length := List.length_filter_le _ _
  have ht' : |t| ≤ 1 := by rw [abs_of_nonneg ht0]; linarith
  have hsq : 0 ≤ (1 - t) ^ 2 := sq_nonneg _
  by_cases hall : ∀ e ∈ It, e ≤ t
  · have hidx : cellIndex S.mesh.tBreaks t = atomLastT S := by
      have : cellIndex S.mesh.tBreaks t = It.length := by
        unfold cellIndex
        rw [List.filter_eq_self.2 (fun e he => by simpa using hall e he)]
      rw [this, hIt, atomLastT, cellCount]
      simp [List.length_dropLast]
    have hk : cellIndex S.mesh.xBreaks |x| < cellCount S.mesh.xBreaks := by
      have : Ix.length = S.mesh.xBreaks.length - 2 := by
        rw [hIx]; simp [List.length_dropLast]; omega
      unfold cellCount; omega
    obtain ⟨h1, h2⟩ := htail _ hk
    set k := cellIndex S.mesh.xBreaks |x|
    set p := S.piece (atomLastT S) k
    have e1 : MvPolynomial.eval ![(1 : ℂ), ((|x| : ℝ) : ℂ)] p = 0 := by
      have := congrArg (MvPolynomial.eval ![(1 : ℂ), ((|x| : ℝ) : ℂ)]) h1
      rw [eval_atFirst] at this
      simpa using this
    have e2 : MvPolynomial.eval ![(1 : ℂ), ((|x| : ℝ) : ℂ)] (MvPolynomial.pderiv 0 p) = 0 := by
      have := congrArg (MvPolynomial.eval ![(1 : ℂ), ((|x| : ℝ) : ℂ)]) h2
      rw [eval_atFirst] at this
      simpa [tDeriv] using this
    have hT := hC k t |x| ht0 ht1.le hu0
    rw [e1, e2] at hT
    simp only [sub_zero, mul_zero] at hT
    have hCk : C k ≤ Ct := Finset.single_le_sum (fun k _ => hC0 k) (Finset.mem_range.2 (by omega))
    unfold Spline.evalHalf
    rw [hidx]
    calc ‖MvPolynomial.eval ![(t : ℂ), ((|x| : ℝ) : ℂ)] p‖ ≤ C k * (1 - t) ^ 2 := hT
      _ ≤ (Ct + Bt / (1 - b) ^ 2) * (1 - t) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ hsq
        have : 0 ≤ Bt / (1 - b) ^ 2 := by positivity
        linarith
  · simp only [not_forall, not_le] at hall
    obtain ⟨e, he, het⟩ := hall
    have htb : t < b := lt_of_lt_of_le het (hbe e he)
    have hmem : (cellIndex S.mesh.tBreaks t, cellIndex S.mesh.xBreaks |x|) ∈ R := by
      rw [hR, Finset.mem_product, Finset.mem_range, Finset.mem_range]; omega
    have hBk := hB (cellIndex S.mesh.tBreaks t, cellIndex S.mesh.xBreaks |x|) t |x| ht' hu0
    have hle : B (cellIndex S.mesh.tBreaks t, cellIndex S.mesh.xBreaks |x|) ≤ Bt :=
      Finset.single_le_sum (fun ik _ => hB0 ik) hmem
    have hq : (1 - b) ^ 2 ≤ (1 - t) ^ 2 := by
      apply pow_le_pow_left₀ h1b.le; linarith
    have hdiv : Bt ≤ Bt / (1 - b) ^ 2 * (1 - t) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left hq hBt0
    unfold Spline.evalHalf
    calc _ ≤ Bt := hBk.trans hle
      _ ≤ Bt / (1 - b) ^ 2 * (1 - t) ^ 2 := hdiv
      _ ≤ (Ct + Bt / (1 - b) ^ 2) * (1 - t) ^ 2 := by nlinarith

theorem cellIndex_measurable (l : List ℝ) : Measurable (fun u : ℝ => cellIndex l u) := by
  unfold cellIndex
  generalize (l.drop 1).dropLast = l'
  induction l' with
  | nil => simp
  | cons b l ih =>
    have e : (fun u : ℝ => (List.filter (fun c => decide (c ≤ u)) (b :: l)).length) =
        fun u => (if b ≤ u then 1 else 0) + (List.filter (fun c => decide (c ≤ u)) l).length := by
      funext u
      by_cases h : b ≤ u <;> simp [h, add_comm]
    rw [e]
    refine Measurable.add ?_ ih
    exact Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem chart_facts (P : ChartParams) (hP : IsChartParams P) (y : Space) :
    0 ≤ chartT P y ∧ chartT P y < 1 ∧ |heightRatio y| ≤ 1 ∧ 0 < chartS P y ∧
      chartS P y ≤ max P.L0 1 / (1 + ‖y‖) := by
  have hL := hP.L0_pos
  have hr := norm_nonneg y
  have hpos : 0 < ‖y‖ + P.L0 := by linarith
  have hS : chartS P y = P.L0 / (‖y‖ + P.L0) := by
    unfold chartS chartT; field_simp; ring
  refine ⟨div_nonneg hr hpos.le, (div_lt_one hpos).2 (by linarith), ?_, ?_, ?_⟩
  · unfold heightRatio
    rw [abs_div, abs_norm]
    rcases hr.eq_or_lt with h | h
    · simp [← h]
    · rw [div_le_one h]; simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 2
  · rw [hS]; exact div_pos hL hpos
  · rw [hS, div_le_div_iff₀ hpos (by linarith)]
    rcases le_total P.L0 1 with h | h
    · rw [max_eq_right h]; nlinarith
    · rw [max_eq_left h]; nlinarith

theorem atom_measurable (P : ChartParams) (j a : ℕ) (M : ℤ) (β : ℝ) (S : Spline) :
    Measurable (fun y => atomTerm P j a M β S y) := by
  have hE : Measurable (fun y : Space => S.eval (decide (a = 0)) (chartT P y) (heightRatio y)) := by
    have h1 : Measurable (fun y : Space => (chartT P y, heightRatio y)) := by
      unfold chartT heightRatio; fun_prop
    exact (Breakdown.CellCert.GivenFields.OpenLeavesInternal.eval_measurable S _).comp h1
  have hA : Measurable (fun y : Space => angleOf y) := by
    unfold angleOf
    have : Measurable (fun y : Space => ((y 0 : ℂ) + (y 1 : ℂ) * Complex.I)) := by fun_prop
    have e : (fun y : Space => (⟨y 0, y 1⟩ : ℂ)) = fun y : Space => ((y 0 : ℂ) + (y 1 : ℂ) * Complex.I) := by
      funext y; exact (Complex.mk_eq_add_mul_I _ _)
    refine Complex.measurable_arg.comp ?_
    rw [e]
    exact this
  have hL : Measurable (fun y : Space => logPhase P y) := by
    unfold logPhase; fun_prop
  have hQ : Measurable (fun y : Space => Real.sqrt (qOf y) ^ a) := by
    unfold qOf heightRatio; fun_prop
  unfold atomTerm
  fun_prop

theorem atomTerm_memLpTwo_of_tail (P : ChartParams) (hP : IsChartParams P) (j a : ℕ) (M : ℤ) (β : ℝ)
    (S : Spline) (hmesh : IsTensorMesh S.mesh)
    (htail : ∀ k < cellCount S.mesh.xBreaks, atFirst 1 (S.piece (atomLastT S) k) = 0 ∧
      atFirst 1 (tDeriv 1 (S.piece (atomLastT S) k)) = 0) (w : ℂ) (i : Fin 3) :
    MemLp (fun y => (w * ((decayFactor P y : ℝ) : ℂ) * atomTerm P j a M β S y).re • unitVector i) 2 volume := by
  obtain ⟨K, hK0, hK⟩ := tail_bound_split S hmesh htail (decide (a = 0))
  set q : ℝ := 2 + 2 * P.eps with hq
  have heps := hP.eps_pos
  set c : ℝ := max P.L0 1 with hc
  have hc0 : 0 < c := lt_of_lt_of_le one_pos (le_max_right _ _)
  set g : Space → ℝ := fun y => ‖w‖ * K * c ^ q * (1 + ‖y‖) ^ (-q) with hg
  have hgm : MemLp g 2 volume := by
    have hmeas : AEStronglyMeasurable g volume := by
      refine Measurable.aestronglyMeasurable ?_
      simp only [hg]; fun_prop
    refine (memLp_two_iff_integrable_sq hmeas).2 ?_
    have hi : Integrable (fun y : Space => (1 + ‖y‖) ^ (-(2 * q))) volume := by
      refine integrable_one_add_norm ?_
      simp only [finrank_euclideanSpace, Fintype.card_fin, hq]
      push_cast
      linarith
    refine (hi.const_mul ((‖w‖ * K * c ^ q) ^ 2)).congr (Filter.Eventually.of_forall (fun y => ?_))
    have h1 : 0 < 1 + ‖y‖ := by linarith [norm_nonneg y]
    have e : ((1 + ‖y‖) ^ (-q)) ^ 2 = (1 + ‖y‖) ^ (-(2 * q)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1.le]
      congr 1
      push_cast
      ring
    simp only [hg]
    rw [← e]
    ring
  have hfm : AEStronglyMeasurable (fun y => (w * ((decayFactor P y : ℝ) : ℂ) * atomTerm P j a M β S y).re • unitVector i) volume := by
    refine Measurable.aestronglyMeasurable ?_
    have hd : Measurable (fun y : Space => decayFactor P y) := by
      unfold decayFactor chartS chartT; fun_prop
    have ha := atom_measurable P j a M β S
    exact (Complex.measurable_re.comp ((measurable_const.mul (Complex.measurable_ofReal.comp hd)).mul ha)).smul_const _
  refine hgm.of_le hfm (Filter.Eventually.of_forall (fun y => ?_))
  obtain ⟨ht0, ht1, hx, hs0, hsc⟩ := chart_facts P hP y
  have hsq : chartS P y = 1 - chartT P y := rfl
  have hA : ‖atomTerm P j a M β S y‖ ≤ K * chartS P y ^ 2 := by
    unfold atomTerm
    rw [norm_mul, norm_mul]
    have e1 : ‖Complex.exp (Complex.I * (((j : ℝ) * β * logPhase P y + (M : ℝ) * angleOf y : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _
    have e2 : ‖((Real.sqrt (qOf y) ^ a : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_of_nonneg (Real.sqrt_nonneg _)]
      refine pow_le_one₀ (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr ?_)
      unfold qOf; nlinarith [sq_nonneg (heightRatio y)]
    have e3 := hK _ _ ht0 ht1 hx
    rw [e1, one_mul, hsq]
    calc ‖((Real.sqrt (qOf y) ^ a : ℝ) : ℂ)‖ * ‖S.eval (decide (a = 0)) (chartT P y) (heightRatio y)‖
        ≤ 1 * (K * (1 - chartT P y) ^ 2) := mul_le_mul e2 e3 (norm_nonneg _) zero_le_one
      _ = K * (1 - chartT P y) ^ 2 := one_mul _
  have hdec : 0 ≤ decayFactor P y := Real.rpow_nonneg hs0.le _
  have hpow : chartS P y ^ (2 * P.eps) * chartS P y ^ 2 ≤ c ^ q * (1 + ‖y‖) ^ (-q) := by
    have h1 : 0 < 1 + ‖y‖ := by linarith [norm_nonneg y]
    rw [← Real.rpow_natCast (chartS P y) 2, ← Real.rpow_add hs0]
    calc chartS P y ^ (2 * P.eps + ((2 : ℕ) : ℝ)) = chartS P y ^ q := by
          rw [hq]; push_cast; ring_nf
      _ ≤ (c / (1 + ‖y‖)) ^ q := Real.rpow_le_rpow hs0.le hsc (by linarith)
      _ = c ^ q * (1 + ‖y‖) ^ (-q) := by
          rw [Real.div_rpow hc0.le h1.le, Real.rpow_neg h1.le, div_eq_mul_inv]
  calc ‖(w * ((decayFactor P y : ℝ) : ℂ) * atomTerm P j a M β S y).re • unitVector i‖
      ≤ ‖w * ((decayFactor P y : ℝ) : ℂ) * atomTerm P j a M β S y‖ := by
        rw [norm_smul]
        have hu : ‖unitVector i‖ = 1 := by simp [unitVector]
        rw [hu, mul_one]
        exact Complex.abs_re_le_norm _
    _ = ‖w‖ * decayFactor P y * ‖atomTerm P j a M β S y‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdec]
    _ ≤ ‖w‖ * decayFactor P y * (K * chartS P y ^ 2) :=
        mul_le_mul_of_nonneg_left hA (mul_nonneg (norm_nonneg _) hdec)
    _ = ‖w‖ * K * (chartS P y ^ (2 * P.eps) * chartS P y ^ 2) := by unfold decayFactor; ring
    _ ≤ ‖w‖ * K * (c ^ q * (1 + ‖y‖) ^ (-q)) :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg (norm_nonneg _) hK0)
    _ = ‖g y‖ := by
        have h1 : 0 < 1 + ‖y‖ := by linarith [norm_nonneg y]
        rw [hg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        ring

end DualPartsInternal

open DualPartsInternal

theorem atomTerm_traceRegular (P : ChartParams) (hP : IsChartParams P) (j a : ℕ) (M : ℤ) (β : ℝ) (S : Spline)
    (ha : a ≤ 1) (hS : IsAtomSpline (decide (a = 0)) S j) (hM : j = 0 → M.natAbs = a) (w : ℂ) (i : Fin 3) :
    IsTraceRegular (fun y => (w * ((decayFactor P y : ℝ) : ℂ) * atomTerm P j a M β S y).re • unitVector i) := by
  obtain ⟨C, hC⟩ := atomTerm_boundedSlope P hP j a M β S ha hS hM w i
  exact traceRegular_of_parts hC (atomTerm_memLpTwo_of_tail P hP j a M β S hS.spline.mesh hS.at_infinity w i)
    (atomTerm_gradMemLpTwo P hP j a M β S ha hS hM w i) (atomTerm_second P hP j a M β S ha hS hM w i)

theorem fieldMode_traceRegular (P : ChartParams) (hP : IsChartParams P) (D : FieldData) (hD : IsFieldData P 3 D)
    (n : ℤ) (hn : n ∈ D.modes) (β : ℝ) :
    IsTraceRegular (fun y => ofComponents (fun i => ((decayFactor P y : ℂ) * (modePhase P n β y *
      (reducedField P D n β (chartT P y) (heightRatio y) 0 * radialVec y i +
        reducedField P D n β (chartT P y) (heightRatio y) 1 * polarVecQ y i +
        reducedField P D n β (chartT P y) (heightRatio y) 2 * azimVecQ y i))).re)) := by
  obtain ⟨C, hC⟩ := fieldMode_boundedSlope P hP D hD n hn β
  exact traceRegular_of_parts hC (fieldMode_memLpTwo P hP D hD n hn β)
    (fieldMode_gradMemLpTwo P hP D hD n hn β) (fieldMode_second P hP D hD n hn β)

theorem fluxTerm_radialRegular (P : ChartParams) (hP : IsChartParams P) (j a : ℕ) (M : ℤ) (β : ℝ) (S : Spline)
    (hS : IsFluxSpline S) (w : ℂ) (i : Fin 3) :
    IsRadialFluxRegular (fun y => (innerSL ℝ (ofComponents (radialVec y))).smulRight
      ((w * ((decayFactor P y : ℝ) : ℂ) * atomTerm P j a M β S y).re • unitVector i)) := by
  obtain ⟨D, hD, hDl, hDm⟩ := fluxTerm_radialDiv P hP j a M β S hS w i
  exact fluxRegular_of_parts (atomTerm_memLpTwo_of_tail P hP j a M β S hS.continuous.mesh hS.at_infinity w i) hD hDl hDm

end GivenFields

end CellCert

end Breakdown
