/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CertCell.RowProfileDefs
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis
public import PDE.Analysis.Calculus.ContDiff
public import PDE.Analysis.MeasureTheory.Integral

/-!
# The weak form of the linearized equation for one mode on one cell

A row of the cell layer tests the right side of the linearized equation against a polynomial test
field on one cell. After integration by parts,
`Breakdown.CertCell.CellCalculus.cellRowFormula_holds` gives `rowPairing K f φ = rowVolume K k freq
R φ - rowBoundaryGrad K R φ + rowBoundaryPres K R φ + rowPairing K couple φ + rowPairing K drive φ`.
Here `f` is built from the row profile `R`, whose two identities of integration by parts are
hypotheses, and `φ` is solenoidal and regular at the axis.
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLow` uses the formula.

## Motivation

A row of the cell layer tests the right side of the linearized equation against a polynomial
test field on one cell. To express this pairing through the unknowns of the cell, the
Laplacian and the pressure gradient must be integrated by parts, which produces terms on the
faces. This module proves the resulting formula. It serves the row stage of the cell layer,
which derives the coercive estimate of an extended certificate from a cell system (question
`unforced`).

## The idea

On the rectangle of a cell, with the weight `r`, a row profile `R` holds the mode of the
velocity, of its gradient, of its Laplacian and of the pressure gradient, and the traces on
the four sides. It carries two identities of integration by parts as hypotheses: the pairing
of the Laplacian with a test field is a boundary term minus the pairing of the gradients, and
the pairing of the pressure gradient with a solenoidal test field is a boundary term. If
`f = (i·freq + 1/2) vel + (1/2)(r ∂ᵣ + z ∂_z) vel − lap + couple + drive + presGrad` on the cell,
then the pairing of `f` with a solenoidal test field `φ` that is regular at the axis is
`rowVolume − rowBoundaryGrad + rowBoundaryPres + ⟨couple, φ⟩ + ⟨drive, φ⟩`. The proof splits the
integral into five integrable parts and inserts the two identities.

## Main results

* **all** `Breakdown.CertCell.CellCalculus.cellRowFormula_holds`: the proposition
  `CellRowFormulaStatement`: for a valid cell box `K`, numbers `k`, `freq`, a row profile `R`
  with `IsRowProfile K k R`, measurable `couple`, `drive` with `r (|couple|² + |drive|²)`
  integrable on `K.rect`, and `f` as above, every test field `φ` with `IsTestSolenoidal K k φ`
  and `IsAxisRegularTest K k φ` satisfies
  `rowPairing K f φ = rowVolume K k freq R φ − rowBoundaryGrad K R φ + rowBoundaryPres K R φ +
  rowPairing K couple φ + rowPairing K drive φ`.
* **general lemma** `Breakdown.CertCell.CellCalculus.Internal.RowForm.weighted_int`,
  `Breakdown.CertCell.CellCalculus.Internal.RowForm.weighted_int_cont`: if `r |g|²` is integrable
  on the rectangle and `t` is bounded and measurable, or continuous, then `r g t` is integrable.
* **general lemma** `Breakdown.CertCell.CellCalculus.Internal.RowForm.vec_int`,
  `Breakdown.CertCell.CellCalculus.Internal.RowForm.comp_int`,
  `Breakdown.CertCell.CellCalculus.Internal.RowForm.pair_int`: integrability of `r |g_a|²` from a
  bound of `|g|²`, and of `r ⟨g, φ⟩` for a polynomial test field `φ`.
* **general lemma** `Breakdown.CertCell.CellCalculus.Internal.RowForm.testGrad_meas`,
  `Breakdown.CertCell.CellCalculus.Internal.RowForm.testGrad_bound`: the gradient of a test field
  in the rotating frame is measurable, and bounded on the rectangle if the test field is
  regular at the axis.
* **general lemma** `Breakdown.CellCert.CellAnalysis.rect_meas` (in
  `NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis`),
  `Breakdown.CellCert.CellAnalysis.rect_compact` (in
  `NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis`),
  `Breakdown.CellCert.CellAnalysis.fst_nonneg` (in
  `NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis`),
  `Breakdown.CertCell.cellPoly_eval_continuous` (in
  `NavierStokes.Unforced.CertCell.StatementDefsLemmas.Core`),
  `Breakdown.CertCell.CellCalculus.Internal.RowForm.testValue_cont`: the rectangle of a cell is
  measurable and compact, `r ≥ 0` on it, and cell polynomials and test fields are continuous.

There are 8 further lemmas on continuity, differentiability and the splitting of an integral
of five terms.

## Relations

The definitions (`RowProfile`, `IsRowProfile`, `rowPairing`, `rowVolume`, `rowBoundaryGrad`,
`rowBoundaryPres`, `Breakdown.CertCell.CellCalculus.CellRowFormulaStatement`) are in
`NavierStokes.Unforced.CertCell.CellCalculusStatements`; the module imports
`NavierStokes.Unforced.CertCell.RowProfileDefs`.
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLow` uses the formula, and
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLowAlgebra` and
`NavierStokes.Unforced.CertCell.AssemblyRowExpansionLowResolved` use the integrability lemmas.

## What stays open

The two identities of integration by parts are hypotheses, the fields `laplacian_parts` and
`pressure_parts` of `IsRowProfile`. The modules on the row profile of a label prove them for
the modes of a perturbation.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace Breakdown

namespace CertCell

namespace CellCalculus

open SteadyCert CellCert CellCert.CellAnalysis CellCert.CellFormula CellCert.Assembly CellCert.CellEnergy LocalField

namespace Internal.RowForm

theorem eval_contDiff (K : CellBox) (P : CellPoly) : ContDiff ℝ 1 (fun p : ℝ × ℝ => P.eval K p) := by
  unfold CellPoly.eval
  refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => ?_
  refine (contDiff_const.mul ((contDiff_one_ofReal_comp ?_).pow _)).mul ((contDiff_one_ofReal_comp ?_).pow _)
  · unfold CellBox.refR; fun_prop
  · unfold CellBox.refZ; fun_prop

theorem weighted_int {K : CellBox} (hK : IsCellBox K) {g t : ℝ × ℝ → ℂ}
    (hg : AEStronglyMeasurable g (volume.restrict K.rect))
    (hg2 : IntegrableOn (fun p => p.1 * ‖g p‖ ^ 2) K.rect)
    (ht : AEStronglyMeasurable t (volume.restrict K.rect)) {M : ℝ} (hM : ∀ p ∈ K.rect, ‖t p‖ ≤ M) :
    IntegrableOn (fun p => (p.1 : ℂ) * g p * t p) K.rect := by
  have h1 : IntegrableOn (fun p : ℝ × ℝ => p.1) K.rect :=
    continuous_fst.continuousOn.integrableOn_compact (CellCert.CellAnalysis.rect_compact K)
  refine Integrable.mono' ((Integrable.const_mul hg2 |M|).add (Integrable.const_mul h1 |M|))
    (((Complex.continuous_ofReal.comp continuous_fst).aestronglyMeasurable.mul hg).mul ht) ?_
  filter_upwards [ae_restrict_mem (CellCert.CellAnalysis.rect_meas K)] with p hp
  have h0 := CellCert.CellAnalysis.fst_nonneg _ hK hp
  have hn : 0 ≤ ‖g p‖ := norm_nonneg _
  have htM : ‖t p‖ ≤ |M| := (hM p hp).trans (le_abs_self M)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
  have hgle : ‖g p‖ ≤ ‖g p‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖g p‖ - 1)]
  calc p.1 * ‖g p‖ * ‖t p‖ ≤ p.1 * ‖g p‖ * |M| := mul_le_mul_of_nonneg_left htM (mul_nonneg h0 hn)
    _ ≤ p.1 * (‖g p‖ ^ 2 + 1) * |M| := by gcongr
    _ = |M| * (p.1 * ‖g p‖ ^ 2) + |M| * p.1 := by ring

theorem weighted_int_cont {K : CellBox} (hK : IsCellBox K) {g t : ℝ × ℝ → ℂ}
    (hg : AEStronglyMeasurable g (volume.restrict K.rect))
    (hg2 : IntegrableOn (fun p => p.1 * ‖g p‖ ^ 2) K.rect) (ht : Continuous t) :
    IntegrableOn (fun p => (p.1 : ℂ) * g p * t p) K.rect := by
  obtain ⟨M, hM⟩ := (CellCert.CellAnalysis.rect_compact K).exists_bound_of_continuousOn ht.continuousOn
  exact weighted_int hK hg hg2 ht.aestronglyMeasurable hM

theorem comp_int {K : CellBox} (hK : IsCellBox K) {F : ℝ × ℝ → ℝ} (hF : IntegrableOn F K.rect)
    {h : ℝ × ℝ → ℂ} (hh : AEStronglyMeasurable h (volume.restrict K.rect))
    (hle : ∀ p ∈ K.rect, p.1 * ‖h p‖ ^ 2 ≤ F p) : IntegrableOn (fun p => p.1 * ‖h p‖ ^ 2) K.rect := by
  refine Integrable.mono' hF (continuous_fst.aestronglyMeasurable.mul (hh.norm.pow 2)) ?_
  filter_upwards [ae_restrict_mem (CellCert.CellAnalysis.rect_meas K)] with p hp
  rw [Real.norm_of_nonneg (mul_nonneg (CellCert.CellAnalysis.fst_nonneg _ hK hp) (sq_nonneg _))]
  exact hle p hp

theorem le_cnormSq (x : Fin 3 → ℂ) (a : Fin 3) : ‖x a‖ ^ 2 ≤ cnormSq x :=
  Finset.single_le_sum (f := fun b => ‖x b‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ a)

theorem vec_int {K : CellBox} (hK : IsCellBox K) (F : ℝ × ℝ → ℝ)
    (hF : IntegrableOn (fun p => p.1 * F p) K.rect) {g : ℝ × ℝ → Fin 3 → ℂ}
    (hg : AEStronglyMeasurable g (volume.restrict K.rect)) (hle : ∀ p ∈ K.rect, cnormSq (g p) ≤ F p)
    (a : Fin 3) : IntegrableOn (fun p => p.1 * ‖g p a‖ ^ 2) K.rect :=
  comp_int hK hF ((continuous_apply a).comp_aestronglyMeasurable hg) fun p hp =>
    mul_le_mul_of_nonneg_left ((le_cnormSq _ a).trans (hle p hp)) (CellCert.CellAnalysis.fst_nonneg _ hK hp)

theorem pair_int {K : CellBox} (hK : IsCellBox K) (φ : Fin 3 → CellPoly) {g : ℝ × ℝ → Fin 3 → ℂ}
    (hg : AEStronglyMeasurable g (volume.restrict K.rect))
    (hg2 : ∀ a, IntegrableOn (fun p => p.1 * ‖g p a‖ ^ 2) K.rect) :
    IntegrableOn (fun p => (p.1 : ℂ) * cdot (g p) (testValue K φ p)) K.rect := by
  have e : (fun p => (p.1 : ℂ) * cdot (g p) (testValue K φ p))
      = fun p => ∑ a : Fin 3, (p.1 : ℂ) * g p a * (starRingEnd ℂ) ((φ a).eval K p) := by
    funext p
    simp only [cdot, testValue, Finset.mul_sum, mul_assoc]
  rw [e]
  refine integrable_finsetSum _ fun a _ => ?_
  exact weighted_int_cont hK ((continuous_apply a).comp_aestronglyMeasurable hg) (hg2 a)
    (Complex.continuous_conj.comp (cellPoly_eval_continuous K (φ a)))

theorem turn_cont (k : ℝ) (a : Fin 3) : Continuous (fun x : Fin 3 → ℂ => turnVector k x a) := by
  have h : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
  rcases h with rfl | rfl | rfl <;> simp only [turnVector] <;> simp <;> fun_prop

theorem testValue_cont (K : CellBox) (φ : Fin 3 → CellPoly) : Continuous (testValue K φ) :=
  continuous_pi fun a => cellPoly_eval_continuous K (φ a)

theorem testGrad_meas (K : CellBox) (k : ℝ) (φ : Fin 3 → CellPoly) (a b : Fin 3) :
    AEStronglyMeasurable (fun p => (starRingEnd ℂ) (testGrad K k φ p a b)) (volume.restrict K.rect) := by
  refine (Complex.continuous_conj.measurable.comp ?_).aestronglyMeasurable
  have h : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
  rcases h with rfl | rfl | rfl
  · simp only [testGrad]
    exact (continuous_radialDeriv (eval_contDiff K (φ a))).measurable
  · simp only [testGrad, show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide, ite_false]
    exact ((turn_cont k a).comp (testValue_cont K φ)).measurable.div
      (Complex.measurable_ofReal.comp measurable_fst)
  · simp only [testGrad, show (2 : Fin 3) ≠ 0 by decide, ite_false]
    exact (continuous_heightDeriv (eval_contDiff K (φ a))).measurable

theorem testGrad_bound {K : CellBox} (hK : IsCellBox K) (k : ℝ) {φ : Fin 3 → CellPoly}
    (hreg : IsAxisRegularTest K k φ) (a b : Fin 3) :
    ∃ M : ℝ, ∀ p ∈ K.rect, ‖(starRingEnd ℂ) (testGrad K k φ p a b)‖ ≤ M := by
  simp only [Complex.norm_conj]
  have h : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
  rcases h with rfl | rfl | rfl
  · simp only [testGrad]
    exact (CellCert.CellAnalysis.rect_compact K).exists_bound_of_continuousOn (continuous_radialDeriv (eval_contDiff K (φ a))).continuousOn
  · obtain ⟨C, hC⟩ := hreg
    refine ⟨|C|, fun p hp => ?_⟩
    simp only [testGrad, show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide, ite_false]
    have h0 := CellCert.CellAnalysis.fst_nonneg _ hK hp
    rcases h0.eq_or_lt with h1 | h1
    · rw [← h1]; simp
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h0, div_le_iff₀ h1]
      exact (hC p hp a).trans (mul_le_mul_of_nonneg_right (le_abs_self C) h0)
  · simp only [testGrad, show (2 : Fin 3) ≠ 0 by decide, ite_false]
    exact (CellCert.CellAnalysis.rect_compact K).exists_bound_of_continuousOn (continuous_heightDeriv (eval_contDiff K (φ a))).continuousOn

end Internal.RowForm

open Internal.RowForm in
/-- The proposition `CellRowFormulaStatement` holds: for a valid cell box `K` and a row profile `R`,
the pairing of `f` with a test field splits into five terms. For `φ` with `IsTestSolenoidal K k φ`
and `IsAxisRegularTest K k φ`, `rowPairing K f φ = rowVolume K k freq R φ - rowBoundaryGrad K R φ +
rowBoundaryPres K R φ + rowPairing K couple φ + rowPairing K drive φ`. Here `IsRowProfile K k R`,
the fields `couple`, `drive` are measurable with `r (|couple|² + |drive|²)` integrable on `K.rect`,
and there `f p a = (freq * i + 1/2) * R.vel p a + (p.1 * R.grad p a 0 + p.2 * R.grad p a 2) / 2 -
R.lap p a + couple p a + drive p a + R.presGrad p a`. -/
theorem cellRowFormula_holds : CellRowFormulaStatement := by
  intro K hK k freq R hR couple drive f hc hd hcd hf φ hsol hreg
  obtain ⟨hmv, hmg, hml, hmp⟩ := hR.measurable
  have hF := hR.integrable
  have hsg : ∀ p, 0 ≤ ∑ a : Fin 3, cnormSq (R.grad p a) := fun p => Finset.sum_nonneg fun a _ => cnormSq_nonneg_of _
  have hvI := vec_int hK _ hF hmv fun p _ => by
    linarith [cnormSq_nonneg_of (R.lap p), cnormSq_nonneg_of (R.presGrad p), hsg p]
  have hlI := vec_int hK _ hF hml fun p _ => by
    linarith [cnormSq_nonneg_of (R.vel p), cnormSq_nonneg_of (R.presGrad p), hsg p]
  have hpI := vec_int hK _ hF hmp fun p _ => by
    linarith [cnormSq_nonneg_of (R.lap p), cnormSq_nonneg_of (R.vel p), hsg p]
  have hgI : ∀ a, ∀ b, IntegrableOn (fun p => p.1 * ‖R.grad p a b‖ ^ 2) K.rect := fun a =>
    vec_int hK _ hF ((continuous_apply a).comp_aestronglyMeasurable hmg) fun p _ => by
      have := Finset.single_le_sum (f := fun a => cnormSq (R.grad p a))
        (fun _ _ => cnormSq_nonneg_of _) (Finset.mem_univ a)
      linarith [cnormSq_nonneg_of (R.lap p), cnormSq_nonneg_of (R.vel p), cnormSq_nonneg_of (R.presGrad p)]
  have hcI := vec_int hK _ hcd hc fun p _ => by linarith [cnormSq_nonneg_of (drive p)]
  have hdI := vec_int hK _ hcd hd fun p _ => by linarith [cnormSq_nonneg_of (couple p)]
  have hmg2 : ∀ a b, AEStronglyMeasurable (fun p => R.grad p a b) (volume.restrict K.rect) := fun a b =>
    (continuous_apply b).comp_aestronglyMeasurable ((continuous_apply a).comp_aestronglyMeasurable hmg)
  have hmv2 : ∀ a, AEStronglyMeasurable (fun p => R.vel p a) (volume.restrict K.rect) := fun a =>
    (continuous_apply a).comp_aestronglyMeasurable hmv
  have IL := pair_int hK φ hml hlI
  have IP := pair_int hK φ hmp hpI
  have IC := pair_int hK φ hc hcI
  have ID := pair_int hK φ hd hdI
  have IS : IntegrableOn (fun p => (p.1 : ℂ) * ∑ a : Fin 3, ∑ b : Fin 3,
      R.grad p a b * (starRingEnd ℂ) (testGrad K k φ p a b)) K.rect := by
    have e : (fun p => (p.1 : ℂ) * ∑ a : Fin 3, ∑ b : Fin 3,
        R.grad p a b * (starRingEnd ℂ) (testGrad K k φ p a b))
        = fun p => ∑ a : Fin 3, ∑ b : Fin 3,
          (p.1 : ℂ) * R.grad p a b * (starRingEnd ℂ) (testGrad K k φ p a b) := by
      funext p
      simp only [Finset.mul_sum, mul_assoc]
    rw [e]
    refine integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ?_
    obtain ⟨M, hM⟩ := testGrad_bound hK k hreg a b
    exact weighted_int hK (hmg2 a b) (hgI a b) (testGrad_meas K k φ a b) hM
  have IA : IntegrableOn (fun p => (p.1 : ℂ) * cdot (fun a => ((freq : ℂ) * Complex.I + 1 / 2) * R.vel p a
      + (1 / 2 : ℂ) * ((p.1 : ℂ) * R.grad p a 0 + (p.2 : ℂ) * R.grad p a 2)) (testValue K φ p)) K.rect := by
    have e : (fun p => (p.1 : ℂ) * cdot (fun a => ((freq : ℂ) * Complex.I + 1 / 2) * R.vel p a
        + (1 / 2 : ℂ) * ((p.1 : ℂ) * R.grad p a 0 + (p.2 : ℂ) * R.grad p a 2)) (testValue K φ p))
        = fun p => ∑ a : Fin 3, ((p.1 : ℂ) * R.vel p a
            * (((freq : ℂ) * Complex.I + 1 / 2) * (starRingEnd ℂ) ((φ a).eval K p))
          + (p.1 : ℂ) * R.grad p a 0 * ((1 / 2 : ℂ) * (p.1 : ℂ) * (starRingEnd ℂ) ((φ a).eval K p))
          + (p.1 : ℂ) * R.grad p a 2 * ((1 / 2 : ℂ) * (p.2 : ℂ) * (starRingEnd ℂ) ((φ a).eval K p))) := by
      funext p
      simp only [cdot, testValue, Fin.sum_univ_three]
      ring
    rw [e]
    refine integrable_finsetSum _ fun a _ => ?_
    have hcj := Complex.continuous_conj.comp (cellPoly_eval_continuous K (φ a))
    refine ((weighted_int_cont hK (hmv2 a) (hvI a) (continuous_const.mul hcj)).add
      (weighted_int_cont hK (hmg2 a 0) (hgI a 0) ?_)).add
      (weighted_int_cont hK (hmg2 a 2) (hgI a 2) ?_)
    · exact (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul hcj
    · exact (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul hcj
  have e1 : rowPairing K f φ = ∫ p in K.rect,
      (((p.1 : ℂ) * cdot (fun a => ((freq : ℂ) * Complex.I + 1 / 2) * R.vel p a
          + (1 / 2 : ℂ) * ((p.1 : ℂ) * R.grad p a 0 + (p.2 : ℂ) * R.grad p a 2)) (testValue K φ p)
        - (p.1 : ℂ) * cdot (R.lap p) (testValue K φ p)
        + (p.1 : ℂ) * cdot (couple p) (testValue K φ p)
        + (p.1 : ℂ) * cdot (drive p) (testValue K φ p))
        + (p.1 : ℂ) * cdot (R.presGrad p) (testValue K φ p)) := by
    unfold rowPairing
    refine setIntegral_congr_fun (CellCert.CellAnalysis.rect_meas K) fun p hp => ?_
    simp only [hf p hp, cdot, Fin.sum_univ_three]
    ring
  have e2 : rowVolume K k freq R φ = (∫ p in K.rect, (p.1 : ℂ) * ∑ a : Fin 3, ∑ b : Fin 3,
      R.grad p a b * (starRingEnd ℂ) (testGrad K k φ p a b))
      + ∫ p in K.rect, (p.1 : ℂ) * cdot (fun a => ((freq : ℂ) * Complex.I + 1 / 2) * R.vel p a
          + (1 / 2 : ℂ) * ((p.1 : ℂ) * R.grad p a 0 + (p.2 : ℂ) * R.grad p a 2)) (testValue K φ p) := by
    unfold rowVolume
    rw [← integral_add IS IA]
    congr 1
    funext p
    exact mul_add _ _ _
  have hl := hR.laplacian_parts φ hreg
  have hp := hR.pressure_parts φ hsol hreg
  unfold rowPairing at hl hp
  rw [e1, integral_sub_add_add_add IA IL IC ID IP, e2]
  unfold rowPairing
  linear_combination (-1 : ℂ) * hl + hp

end CellCalculus

end CertCell

end Breakdown
