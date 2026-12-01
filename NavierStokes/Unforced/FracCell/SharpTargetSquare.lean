/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.CellSharpBoundSt
public import NavierStokes.Unforced.FracCell.LowEntry
import PDE.Analysis.MeasureTheory.Lintegral

/-!
# The targets of the sharp form are square integrable with the weight of the cell

## Motivation

The sharp form of a cell pairs the coefficients of the remainders of the modes with the
coefficients of four families of target functions on the rectangle. Coefficients in the
polynomial basis and the identity of Parseval make sense only for functions that are square
integrable with the line weight. This module proves that the targets are. It serves the
analogue with fractional dissipation, in the bound of one cell (question `unforced`).

## The idea

Two classes of functions on the rectangle are used. `Bd`: almost everywhere strongly
measurable and bounded on the rectangle. `IsWeightedSquareOn`: almost everywhere strongly
measurable with `lineWeight(r) · |F|²` integrable. `Bd` is closed under sums, products,
conjugates and finite sums; a function in `Bd` is in the second class; the second class is
closed under sums and under products with `Bd`. A mode of a field `X` is
`(2π)⁻¹ ∫ φ(θ, X(r, θ, z)) dθ` with `|φ(θ, e)| ≤ |e|`. If `X` is bounded on the solid of the
cell, the mode is in `Bd`. If `X` is in `L²(ℝ³)`, the inequality of Cauchy and Schwarz on each
circle and the change to cylinder coordinates put the mode in the second class. The model
velocity, curl, strain and curl gradient are bounded on the cell; polynomial projections are
continuous; the rows, the model actuator gradients and the model pin fields are in `L²`. Each
target is a finite combination of products of these.

## Main results

* **all** `Breakdown.CellCert.CellAnalysis.sharpTargetSquare`: the proposition
  `SharpTargetSquareStatement`. For `1 < α < 5/4`, form data, cell data of a cell with an
  axisymmetric weight, an admissible field and every `ζ`: the entries of `yFolded n` for
  `n ∈ R.yModes`, of `yVelocity n` for resolved `n`, of `rowCouplingFolded r n` for rows `r`
  of the cell and `n` resolved or in the band, and of `rowCouplingVelocity r n` for resolved
  `n` have `IsWeightedSquareOn K`.
* **general lemma** `Breakdown.CellCert.CellAnalysis.SharpTargetSquare.Internal.fiber_bd`,
  `Breakdown.CellCert.CellAnalysis.SharpTargetSquare.Internal.fiber_W`: the two statements on
  the angular means of `φ(θ, X)`, for `X` bounded on the circles of the rectangle and for `X`
  in `L²(ℝ³)`.
* **general lemma** `Breakdown.CellCert.CellAnalysis.SharpTargetSquare.Internal.modeMat_bd`,
  `Breakdown.CellCert.CellAnalysis.SharpTargetSquare.Internal.modeVec_bd`,
  `Breakdown.CellCert.CellAnalysis.SharpTargetSquare.Internal.modeMat_W`,
  `Breakdown.CellCert.CellAnalysis.SharpTargetSquare.Internal.modeVec_W`: the same for the
  modes of a matrix field and of a vector field.
* **general lemma** `Breakdown.CellCert.CellAnalysis.SharpTargetSquare.Internal.W_mul_left`,
  `Breakdown.CellCert.CellAnalysis.SharpTargetSquare.Internal.W_of_Bd`: the product of a
  function in `Bd` and one in the second class is in the second class; `Bd` is contained in it.

The module has 40 further public lemmas: closure properties of the two classes and their
application to each target.

## Relations

`Breakdown.CellCert.CellAnalysis.SharpTargetSquareStatement` and
`Breakdown.CellCert.CellAnalysis.IsWeightedSquareOn` are defined in
`NavierStokes.Unforced.FracCell.CellSharpBoundSt`. The change to cylinder coordinates and the
kernels of the modes come from `NavierStokes.Unforced.FracCell.LowEntry`. The result is used
by `NavierStokes.Unforced.FracCell.CellAnalysisAssembly` and
`NavierStokes.Unforced.FracCell.SharpCrossYTargetSquare`; the lemmas on the two classes are
used by `NavierStokes.Unforced.FracCell.RowCouplingSquare` and
`NavierStokes.Unforced.FracCell.SharpCrossYStrainSquare`.

The module uses the shared lemmas `Breakdown.CellCert.CellAnalysis.BoundedOnRect` of
`NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis`.

## What stays open

Nothing: the proposition is proved as stated. The bounds of the model fields on the cell
region and of the local matrices are clauses of the form data and of the cell data.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace Breakdown.CellCert.CellAnalysis.SharpTargetSquare.Internal

open SteadyCert Assembly Real
open Breakdown.CellCert.CellAnalysis.LowEntry.Internal

variable {K : CellBox}

theorem wt_le (hK : IsCellBox K) {p : ℝ × ℝ} (hp : p ∈ K.rect) : K.lineWeight p.1 ≤ 1 + K.r₂ := by
  have h1 := hK.r_order.1
  have h2 := hK.r_order.2
  have h3 : p.1 ≤ K.r₂ := hp.1.2
  unfold CellBox.lineWeight
  split_ifs <;> linarith

theorem W_le (hK : IsCellBox K) {F : ℝ × ℝ → ℂ} (g : ℝ × ℝ → ℝ)
    (hF : AEStronglyMeasurable F (volume.restrict K.rect)) (hg : Integrable g (volume.restrict K.rect))
    (h : ∀ p ∈ K.rect, K.lineWeight p.1 * ‖F p‖ ^ 2 ≤ g p) : IsWeightedSquareOn K F := by
  refine ⟨hF, Integrable.mono' hg ((wt_meas K).aestronglyMeasurable.mul (hF.norm.pow 2)) ?_⟩
  filter_upwards [ae_restrict_mem (rect_meas K)] with p hp
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (wt_nonneg _ hK _ hp) (sq_nonneg _))]
  exact h p hp

theorem W_add (hK : IsCellBox K) {F G : ℝ × ℝ → ℂ} (hF : IsWeightedSquareOn K F) (hG : IsWeightedSquareOn K G) :
    IsWeightedSquareOn K (fun p => F p + G p) := by
  refine W_le hK _ (hF.1.add hG.1) ((Integrable.const_mul hF.2 2).add (Integrable.const_mul hG.2 2)) ?_
  intro p hp
  have hw := wt_nonneg _ hK _ hp
  have hn := norm_add_le (F p) (G p)
  have h2 : ‖F p + G p‖ ^ 2 ≤ 2 * ‖F p‖ ^ 2 + 2 * ‖G p‖ ^ 2 := by
    nlinarith [norm_nonneg (F p + G p), sq_nonneg (‖F p‖ - ‖G p‖), norm_nonneg (F p), norm_nonneg (G p)]
  simp only [Pi.add_apply]
  nlinarith [mul_le_mul_of_nonneg_left h2 hw]

theorem W_sub (hK : IsCellBox K) {F G : ℝ × ℝ → ℂ} (hF : IsWeightedSquareOn K F) (hG : IsWeightedSquareOn K G) :
    IsWeightedSquareOn K (fun p => F p - G p) := by
  refine W_le hK _ (hF.1.sub hG.1) ((Integrable.const_mul hF.2 2).add (Integrable.const_mul hG.2 2)) ?_
  intro p hp
  have hw := wt_nonneg _ hK _ hp
  have hn := norm_sub_le (F p) (G p)
  have h2 : ‖F p - G p‖ ^ 2 ≤ 2 * ‖F p‖ ^ 2 + 2 * ‖G p‖ ^ 2 := by
    nlinarith [norm_nonneg (F p - G p), sq_nonneg (‖F p‖ - ‖G p‖), norm_nonneg (F p), norm_nonneg (G p)]
  simp only [Pi.add_apply]
  nlinarith [mul_le_mul_of_nonneg_left h2 hw]

theorem W_neg (hK : IsCellBox K) {F : ℝ × ℝ → ℂ} (hF : IsWeightedSquareOn K F) :
    IsWeightedSquareOn K (fun p => -F p) := by
  refine W_le hK _ hF.1.neg hF.2 ?_
  intro p _
  rw [norm_neg]

theorem W_mul_left (hK : IsCellBox K) {g F : ℝ × ℝ → ℂ} (hg : BoundedOnRect K g) (hF : IsWeightedSquareOn K F) :
    IsWeightedSquareOn K (fun p => g p * F p) := by
  obtain ⟨C, hC⟩ := hg.2
  refine W_le hK _ (hg.1.mul hF.1) (Integrable.const_mul hF.2 (C ^ 2)) ?_
  intro p hp
  have hw := wt_nonneg _ hK _ hp
  have h1 : ‖g p‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hC p hp) 2
  rw [norm_mul, mul_pow]
  have h3 : 0 ≤ K.lineWeight p.1 * ‖F p‖ ^ 2 := mul_nonneg hw (sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_right h1 h3]

theorem W_mul_right (hK : IsCellBox K) {g F : ℝ × ℝ → ℂ} (hF : IsWeightedSquareOn K F) (hg : BoundedOnRect K g) :
    IsWeightedSquareOn K (fun p => F p * g p) := by
  have h := W_mul_left hK hg hF
  simpa only [mul_comm] using h

theorem W_of_Bd (hK : IsCellBox K) {g : ℝ × ℝ → ℂ} (hg : BoundedOnRect K g) : IsWeightedSquareOn K g := by
  obtain ⟨C, hC⟩ := hg.2
  refine W_le hK (fun _ => (1 + K.r₂) * C ^ 2) hg.1
    ((continuous_const.continuousOn).integrableOn_compact (rect_compact K)) ?_
  intro p hp
  have hw := wt_nonneg _ hK _ hp
  have hw2 := wt_le hK hp
  have h1 : ‖g p‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hC p hp) 2
  exact mul_le_mul hw2 h1 (sq_nonneg _) (by linarith)

theorem Bd_sub {f g : ℝ × ℝ → ℂ} (hf : BoundedOnRect K f) (hg : BoundedOnRect K g) : BoundedOnRect K (fun p => f p - g p) := by
  obtain ⟨C1, h1⟩ := hf.2
  obtain ⟨C2, h2⟩ := hg.2
  exact ⟨hf.1.sub hg.1, C1 + C2, fun p hp => (norm_sub_le _ _).trans (add_le_add (h1 p hp) (h2 p hp))⟩

theorem W_sum (hK : IsCellBox K) {ι : Type*} (s : Finset ι) {f : ι → ℝ × ℝ → ℂ}
    (hf : ∀ i ∈ s, IsWeightedSquareOn K (f i)) : IsWeightedSquareOn K (fun p => ∑ i ∈ s, f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using W_of_Bd hK (BoundedOnRect.const (K := K) 0)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact W_add hK (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem Bd_ite (P : Prop) [Decidable P] {f : ℝ × ℝ → ℂ} (hf : P → BoundedOnRect K f) :
    BoundedOnRect K (fun p => if P then f p else 0) := by
  by_cases h : P
  · simpa only [ite_eq_left h] using hf h
  · simpa only [ite_eq_right h] using BoundedOnRect.const (K := K) 0

theorem W_ite (hK : IsCellBox K) (P : Prop) [Decidable P] {f : ℝ × ℝ → ℂ} (hf : P → IsWeightedSquareOn K f) :
    IsWeightedSquareOn K (fun p => if P then f p else 0) := by
  by_cases h : P
  · simpa only [ite_eq_left h] using hf h
  · simpa only [ite_eq_right h] using W_of_Bd hK (BoundedOnRect.const (K := K) 0)

theorem Bd_fst : BoundedOnRect K (fun p => ((p.1 : ℝ) : ℂ)) := BoundedOnRect.of_continuous (Complex.continuous_ofReal.comp continuous_fst)

theorem Bd_proj (d d' : ℕ) (F : ℝ × ℝ → ℂ) : BoundedOnRect K (K.proj d d' F) := BoundedOnRect.of_continuous (poly_cont (proj_mem _ d d' F))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fiber_meas (hK : IsCellBox K) {X : Space → E} (hX : AEStronglyMeasurable X volume) (φ : ℝ → E → ℂ)
    (hφc : Continuous (fun q : ℝ × E => φ q.1 q.2)) :
    AEStronglyMeasurable (fun p : ℝ × ℝ => ∫ θ in Ioo (-π) π, φ θ (X (cylPoint p.1 θ p.2)))
      (volume.restrict K.rect) := by
  have hf : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ => φ q.2 (X (cylArg q))) muU :=
    hφc.comp_aestronglyMeasurable (measurable_snd.aestronglyMeasurable.prodMk
      (hX.comp_quasiMeasurePreserving qmp))
  rw [muU_def] at hf
  exact hf.integral_prod_right'.mono_measure (rect_le _ hK)

theorem fiber_bd (hK : IsCellBox K) {X : Space → E} (hX : AEStronglyMeasurable X volume) (φ : ℝ → E → ℂ)
    (hφc : Continuous (fun q : ℝ × E => φ q.1 q.2)) (hφb : ∀ θ e, ‖φ θ e‖ ≤ ‖e‖) {C : ℝ}
    (hC : ∀ p ∈ K.rect, ∀ θ, ‖X (cylPoint p.1 θ p.2)‖ ≤ C) :
    BoundedOnRect K (fun p => (1 / (2 * π) : ℂ) * ∫ θ in Ioo (-π) π, φ θ (X (cylPoint p.1 θ p.2))) := by
  refine BoundedOnRect.mul (BoundedOnRect.const _) ⟨fiber_meas hK hX φ hφc, C * volume.real (Ioo (-π) π), fun p hp => ?_⟩
  exact norm_setIntegral_le_of_norm_le_const measure_Ioo_lt_top (fun θ _ => (hφb _ _).trans (hC p hp θ))

theorem sq_lintegral_le_measure_mul_lintegral_sq {α : Type*} [MeasurableSpace α] (μ : Measure α) (h : α → ENNReal) :
    (∫⁻ x, h x ∂μ) ^ 2 ≤ μ univ * ∫⁻ x, h x ^ 2 ∂μ := by
  obtain ⟨g, hg, hgh, he⟩ := exists_measurable_le_lintegral_eq μ h
  rw [he]
  exact (PDE.Analysis.sq_lintegral_le_measure_mul_lintegral_sq μ hg.aemeasurable).trans
    (mul_le_mul' le_rfl (lintegral_mono fun x => pow_le_pow_left₀ zero_le (hgh x) 2))

theorem fiber_W (hK : IsCellBox K) {X : Space → E} (hX : MemLp X 2 volume) (φ : ℝ → E → ℂ)
    (hφc : Continuous (fun q : ℝ × E => φ q.1 q.2)) (hφb : ∀ θ e, ‖φ θ e‖ ≤ ‖e‖) :
    IsWeightedSquareOn K (fun p => (1 / (2 * π) : ℂ) * ∫ θ in Ioo (-π) π, φ θ (X (cylPoint p.1 θ p.2))) := by
  have hFm := fiber_meas hK hX.aestronglyMeasurable φ hφc
  refine W_mul_left hK (BoundedOnRect.const _) ⟨hFm, (wt_meas K).aestronglyMeasurable.mul (hFm.norm.pow 2), ?_⟩
  set F : ℝ × ℝ → ℂ := fun p => ∫ θ in Ioo (-π) π, φ θ (X (cylPoint p.1 θ p.2)) with hF_def
  set g : Space → ENNReal := fun y => ‖X y‖ₑ ^ 2 with hg_def
  set V : ENNReal := volume (Ioo (-π) π) with hV
  set C : ℝ := if K.r₁ = 0 then 1 else K.r₁⁻¹ with hC
  have hC0 : 0 ≤ C := by
    rw [hC]; split_ifs
    · norm_num
    · exact inv_nonneg.2 hK.r_order.1
  have hw : ∀ p ∈ K.rect, 0 ≤ K.lineWeight p.1 ∧ K.lineWeight p.1 ≤ C * p.1 := by
    intro p hp
    have h1 : K.r₁ ≤ p.1 := hp.1.1
    by_cases h : K.r₁ = 0
    · simp only [CellBox.lineWeight, hC, h, ite_true]
      constructor <;> linarith
    · have hr : 0 < K.r₁ := lt_of_le_of_ne hK.r_order.1 (Ne.symm h)
      simp only [CellBox.lineWeight, hC, h, ite_false]
      refine ⟨zero_le_one, ?_⟩
      rw [inv_mul_eq_div, le_div_iff₀ hr]
      linarith
  have hpt : ∀ p ∈ K.rect, ‖K.lineWeight p.1 * ‖F p‖ ^ 2‖ₑ ≤
      ENNReal.ofReal C * V * (ENNReal.ofReal p.1 * ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2)) := by
    intro p hp
    obtain ⟨hw0, hw1⟩ := hw p hp
    have hp1 : 0 ≤ p.1 := le_trans hK.r_order.1 hp.1.1
    have hF1 : ‖F p‖ₑ ≤ ∫⁻ θ in Ioo (-π) π, ‖X (cylPoint p.1 θ p.2)‖ₑ := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun θ => ?_)
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hφb θ _)
    have hF2 : ‖F p‖ₑ ^ 2 ≤ V * ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2) := by
      refine (pow_le_pow_left₀ zero_le hF1 2).trans ?_
      have := sq_lintegral_le_measure_mul_lintegral_sq (volume.restrict (Ioo (-π) π)) (fun θ => ‖X (cylPoint p.1 θ p.2)‖ₑ)
      rwa [Measure.restrict_apply_univ] at this
    rw [eNorm_eq_ofReal (mul_nonneg hw0 (sq_nonneg _))]
    calc ENNReal.ofReal (K.lineWeight p.1 * ‖F p‖ ^ 2)
        ≤ ENNReal.ofReal (C * p.1 * ‖F p‖ ^ 2) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hw1 (sq_nonneg _))
      _ = ENNReal.ofReal C * ENNReal.ofReal p.1 * ‖F p‖ₑ ^ 2 := by
          rw [ENNReal.ofReal_mul (mul_nonneg hC0 hp1), ENNReal.ofReal_mul hC0,
            ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal p.1 * (V * ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2)) :=
          mul_le_mul' le_rfl hF2
      _ = _ := by ring
  have hgm : AEMeasurable g volume := hX.aestronglyMeasurable.eNorm.pow_const 2
  have hfin : ∫⁻ y, g y < ⊤ := by
    have hi := (memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).1 hX
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun y => ?_)) hi.lintegral_lt_top
    rw [hg_def]
    dsimp only
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hint : ∫⁻ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), ENNReal.ofReal p.1 *
      ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2) = ∫⁻ y, g y := by
    rw [← key g, muU_def, lintegral_prod]
    · congr 1; funext p
      dsimp only
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rfl
    · exact (ENNReal.measurable_ofReal.comp measurable_fst.fst).aemeasurable.mul
        (hgm.comp_quasiMeasurePreserving (muU_def ▸ qmp))
  have hCV : ENNReal.ofReal C * V ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_Ioo_lt_top.ne
  unfold HasFiniteIntegral
  refine lt_of_le_of_lt (b := ENNReal.ofReal C * V * ∫⁻ y, g y) ?_ (ENNReal.mul_lt_top hCV.lt_top hfin)
  calc ∫⁻ p in K.rect, ‖K.lineWeight p.1 * ‖F p‖ ^ 2‖ₑ
      ≤ ∫⁻ p in K.rect, ENNReal.ofReal C * V * (ENNReal.ofReal p.1 * ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2)) :=
        setLIntegral_mono' (rect_meas K) hpt
    _ ≤ ∫⁻ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), ENNReal.ofReal C * V *
          (ENNReal.ofReal p.1 * ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2)) := lintegral_mono' (rect_le _ hK) le_rfl
    _ = ENNReal.ofReal C * V * ∫⁻ y, g y := by rw [lintegral_const_mul' _ _ hCV, hint]

theorem modeMat_bd (hK : IsCellBox K) {G : Space → (Space →L[ℝ] Space)} (hG : AEStronglyMeasurable G volume)
    (m : ℕ) (n : ℤ) (a b : Fin 3) {C : ℝ} (hC : ∀ y ∈ K.solid, ‖G y‖ ≤ C) :
    BoundedOnRect K (fun p => modeMat m n G p.1 p.2 a b) := by
  have e : (fun p : ℝ × ℝ => modeMat m n G p.1 p.2 a b) = fun p => (1 / (2 * π) : ℂ) *
      ∫ θ in Ioo (-π) π, gradKernel m n a b θ (G (cylPoint p.1 θ p.2)) := funext fun p => gradMode_eq m n G a b p
  rw [e]
  exact fiber_bd hK hG _ (gradKernel_cont m n a b) (gradKernel_bound m n a b)
    (fun p hp θ => hC _ (cyl_solid hK hp θ))

theorem modeVec_bd (hK : IsCellBox K) {v : Space → Space} (hv : AEStronglyMeasurable v volume)
    (m : ℕ) (n : ℤ) (a : Fin 3) {C : ℝ} (hC : ∀ y ∈ K.solid, ‖v y‖ ≤ C) :
    BoundedOnRect K (fun p => modeVec m n v p.1 p.2 a) := by
  have e : (fun p : ℝ × ℝ => modeVec m n v p.1 p.2 a) = fun p => (1 / (2 * π) : ℂ) *
      ∫ θ in Ioo (-π) π, velKernel m n a θ (v (cylPoint p.1 θ p.2)) := funext fun p => modeVec_eq m n v a p
  rw [e]
  exact fiber_bd hK hv _ (velKernel_cont m n a) (velKernel_bound m n a)
    (fun p hp θ => hC _ (cyl_solid hK hp θ))

theorem modeMat_W (hK : IsCellBox K) {G : Space → (Space →L[ℝ] Space)} (hG : MemLp G 2 volume)
    (m : ℕ) (n : ℤ) (a b : Fin 3) : IsWeightedSquareOn K (fun p => modeMat m n G p.1 p.2 a b) := by
  have e : (fun p : ℝ × ℝ => modeMat m n G p.1 p.2 a b) = fun p => (1 / (2 * π) : ℂ) *
      ∫ θ in Ioo (-π) π, gradKernel m n a b θ (G (cylPoint p.1 θ p.2)) := funext fun p => gradMode_eq m n G a b p
  rw [e]
  exact fiber_W hK hG _ (gradKernel_cont m n a b) (gradKernel_bound m n a b)

theorem modeVec_W (hK : IsCellBox K) {v : Space → Space} (hv : MemLp v 2 volume)
    (m : ℕ) (n : ℤ) (a : Fin 3) : IsWeightedSquareOn K (fun p => modeVec m n v p.1 p.2 a) := by
  have e : (fun p : ℝ × ℝ => modeVec m n v p.1 p.2 a) = fun p => (1 / (2 * π) : ℂ) *
      ∫ θ in Ioo (-π) π, velKernel m n a θ (v (cylPoint p.1 θ p.2)) := funext fun p => modeVec_eq m n v a p
  rw [e]
  exact fiber_W hK hv _ (velKernel_cont m n a) (velKernel_bound m n a)

end Breakdown.CellCert.CellAnalysis.SharpTargetSquare.Internal


namespace Breakdown.CellCert.CellAnalysis.SharpTargetSquare.Internal

open SteadyCert Assembly Real

variable {K : CellBox}

theorem split_bd {L : ℝ × ℝ → Matrix (Fin 12) (Fin 12) ℂ} {s : ℝ × ℝ → Fin 3 → Fin 3 → ℂ}
    {v : ℝ × ℝ → Fin 3 → ℂ} (hL : ∀ i j, BoundedOnRect K (fun p => L p i j))
    (hs : ∀ a b, BoundedOnRect K (fun p => s p a b)) (hv : ∀ a, BoundedOnRect K (fun p => v p a)) :
    (∀ a b, BoundedOnRect K (fun p => splitStrain (matAct (L p) (pairVec (s p) (v p))) a b)) ∧
    (∀ a, BoundedOnRect K (fun p => splitVelocity (matAct (L p) (pairVec (s p) (v p))) a)) := by
  refine ⟨fun a b => ?_, fun a => ?_⟩
  · simp only [splitStrain, matAct]; exact BoundedOnRect.sum _ fun j _ => BoundedOnRect.mul (hL _ _) (BoundedOnRect.pairVec hs hv j)
  · simp only [splitVelocity, matAct]; exact BoundedOnRect.sum _ fun j _ => BoundedOnRect.mul (hL _ _) (BoundedOnRect.pairVec hs hv j)

theorem wave_bd {Sβ Gβ s : ℝ × ℝ → Fin 3 → Fin 3 → ℂ} {v : ℝ × ℝ → Fin 3 → ℂ}
    (hS : ∀ a b, BoundedOnRect K (fun p => Sβ p a b)) (hG : ∀ a b, BoundedOnRect K (fun p => Gβ p a b))
    (hs : ∀ a b, BoundedOnRect K (fun p => s p a b)) (hv : ∀ a, BoundedOnRect K (fun p => v p a)) (a b : Fin 3) :
    BoundedOnRect K (fun p => waveActionStrain (Sβ p) (Gβ p) (s p) (v p) a b) := by
  simp only [waveActionStrain, curlAdj, matVec, curlComp, couplingMap, bracketMat]
  repeat' with_reducible first
    | exact BoundedOnRect.const _
    | exact hS _ _ | exact hG _ _ | exact hs _ _ | exact hv _
    | apply BoundedOnRect.add | apply BoundedOnRect.neg | apply BoundedOnRect.mul
    | (apply BoundedOnRect.sum; intro _ _)

theorem waveV_bd {Gm s : ℝ × ℝ → Fin 3 → Fin 3 → ℂ}
    (hG : ∀ a b, BoundedOnRect K (fun p => Gm p a b)) (hs : ∀ a b, BoundedOnRect K (fun p => s p a b)) (b : Fin 3) :
    BoundedOnRect K (fun p => waveActionVelocity (Gm p) (s p) b) := by
  simp only [waveActionVelocity, couplingAdj]
  repeat' with_reducible first
    | exact BoundedOnRect.const _
    | exact hG _ _ | exact hs _ _
    | apply BoundedOnRect.add | apply BoundedOnRect.neg | apply BoundedOnRect.mul | apply BoundedOnRect.conj
    | (apply BoundedOnRect.sum; intro _ _)

theorem fold_W (hK : IsCellBox K) (k : ℝ) {Ys : ℝ × ℝ → Fin 3 → Fin 3 → ℂ} {Yv : ℝ × ℝ → Fin 3 → ℂ}
    (hs : ∀ a b, IsWeightedSquareOn K (fun p => Ys p a b)) (hv : ∀ a, IsWeightedSquareOn K (fun p => Yv p a))
    (a b : Fin 3) : IsWeightedSquareOn K (fun p => foldVelocity k p.1 (Ys p) (Yv p) a b) := by
  unfold foldVelocity
  refine W_add hK (hs a b) (W_ite hK _ fun _ => W_mul_left hK Bd_fst ?_)
  fin_cases a <;> simp [turnAdjInv, div_eq_mul_inv] <;>
  repeat' first
    | exact hv _ | apply W_sub hK | apply W_neg hK
    | refine W_mul_left hK (BoundedOnRect.const _) ?_
    | refine W_mul_right hK ?_ (BoundedOnRect.const _)

theorem cross_W1 (hK : IsCellBox K) {A : ℝ × ℝ → Fin 3 → ℂ} {B : ℝ × ℝ → Fin 3 → ℂ}
    (hA : ∀ j, BoundedOnRect K (fun p => A p j)) (hB : ∀ j, IsWeightedSquareOn K (fun p => B p j)) (i : Fin 3) :
    IsWeightedSquareOn K (fun p => crossC (conjVec3 (A p)) (B p) i) := by
  fin_cases i <;> simp [crossC, conjVec3] <;>
  exact W_sub hK (W_mul_left hK (BoundedOnRect.conj (hA _)) (hB _)) (W_mul_left hK (BoundedOnRect.conj (hA _)) (hB _))

theorem cross_W2 (hK : IsCellBox K) {A : ℝ × ℝ → Fin 3 → ℂ} {B : ℝ × ℝ → Fin 3 → ℂ}
    (hB : ∀ j, IsWeightedSquareOn K (fun p => B p j)) (hA : ∀ j, BoundedOnRect K (fun p => A p j)) (i : Fin 3) :
    IsWeightedSquareOn K (fun p => crossC (B p) (conjVec3 (A p)) i) := by
  fin_cases i <;> simp [crossC, conjVec3] <;>
  exact W_sub hK (W_mul_right hK (hB _) (BoundedOnRect.conj (hA _))) (W_mul_right hK (hB _) (BoundedOnRect.conj (hA _)))

variable {k N : ℕ}

theorem yStrain_W (hK : IsCellBox K) (c : FracCellData k N) (S : CellScalars) (κ ζ : Fin k → ℝ)
    (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (n : ℤ)
    (hR : BoundedOnRect K (fun p => ((CellScalars.rHat K p : ℝ) : ℂ)))
    (hwave : ∀ n' a b, BoundedOnRect K (fun p => waveActionStrain (CellScalars.strainMode c (n - n') p)
      (CellScalars.curlGradMode c (n - n') p) (K.lowStrainAt c.order n' S.degHigh G p)
      (K.lowVelocityAt c.order n' S.degHigh v p) a b))
    (hsplit : n ∈ S.resolved → ∀ a b, BoundedOnRect K (fun p => splitStrain (matAct (S.localMatrix n p)
      (pairVec (K.lowStrainAt c.order n S.degHigh G p) (K.lowVelocityAt c.order n S.degHigh v p))) a b))
    (hA : ∀ i a b, IsWeightedSquareOn K (fun p => modeMat c.order n (c.modelActuatorGrad i) p.1 p.2 a b))
    (hP : ∀ i a b, IsWeightedSquareOn K (fun p => modeMat c.order n (c.modelPinField i) p.1 p.2 a b))
    (a b : Fin 3) : IsWeightedSquareOn K (fun p => CellScalars.yStrain c K S κ ζ v G n p a b) := by
  unfold CellScalars.yStrain
  refine W_mul_left hK hR (W_add hK (W_add hK ?_ ?_) ?_)
  · exact W_of_Bd hK (Bd_ite _ fun _ => BoundedOnRect.sum _ fun n' _ => hwave n' a b)
  · exact W_of_Bd hK (Bd_ite _ fun hn => hsplit hn a b)
  · exact W_sum hK _ fun i _ => W_add hK (W_mul_left hK (BoundedOnRect.const _) (hA i a b))
      (W_mul_left hK (BoundedOnRect.const _) (hP i a b))

theorem yVel_bd (c : FracCellData k N) (S : CellScalars)
    (v : Space → Space) (G : Space → (Space →L[ℝ] Space)) (n : ℤ)
    (hR : BoundedOnRect K (fun p => ((CellScalars.rHat K p : ℝ) : ℂ)))
    (hwv : ∀ n' b, BoundedOnRect K (fun p => waveActionVelocity (CellScalars.curlGradMode c (n' - n) p)
      (K.lowStrainAt c.order n' S.degHigh G p) b))
    (hsplit : n ∈ S.resolved → ∀ b, BoundedOnRect K (fun p => splitVelocity (matAct (S.localMatrix n p)
      (pairVec (K.lowStrainAt c.order n S.degHigh G p) (K.lowVelocityAt c.order n S.degHigh v p))) b))
    (b : Fin 3) : BoundedOnRect K (fun p => CellScalars.yVelocity c K S v G n p b) := by
  unfold CellScalars.yVelocity
  exact BoundedOnRect.mul hR (BoundedOnRect.add (Bd_ite _ fun _ => BoundedOnRect.sum _ fun n' _ => hwv n' b) (Bd_ite _ fun hn => hsplit hn b))

theorem rowS_W (hK : IsCellBox K) (c : FracCellData k N) {slots : ℕ} (R : CellRows N slots k) (r : Fin N) (n' : ℤ)
    (hR : BoundedOnRect K (fun p => ((CellScalars.rHat K p : ℝ) : ℂ)))
    (hV : ∀ β j, BoundedOnRect K (fun p => modeVec c.order β c.modelVelocity p.1 p.2 j))
    (hRow : ∀ n j, IsWeightedSquareOn K (fun p => CellScalars.rowMode c r n p j)) (i l : Fin 3) :
    IsWeightedSquareOn K (fun p => CellScalars.rowCouplingStrain c K R r n' p i l) := by
  unfold CellScalars.rowCouplingStrain
  refine W_mul_left hK hR (W_sum hK _ fun n _ => ?_)
  simp only [curlAdj]
  exact W_sum hK _ fun j _ => W_mul_left hK (BoundedOnRect.const _) (cross_W1 hK (hV (n - n')) (hRow n) j)

theorem rowV_W (hK : IsCellBox K) (c : FracCellData k N) {slots : ℕ} (R : CellRows N slots k) (r : Fin N) (n' : ℤ)
    (hR : BoundedOnRect K (fun p => ((CellScalars.rHat K p : ℝ) : ℂ)))
    (hC : ∀ β j, BoundedOnRect K (fun p => modeVec c.order β c.modelCurl p.1 p.2 j))
    (hRow : ∀ n j, IsWeightedSquareOn K (fun p => CellScalars.rowMode c r n p j)) (i : Fin 3) :
    IsWeightedSquareOn K (fun p => CellScalars.rowCouplingVelocity c K R r n' p i) := by
  unfold CellScalars.rowCouplingVelocity
  exact W_mul_left hK hR (W_sum hK _ fun n _ => cross_W2 hK (hRow n) (hC (n - n')) i)

end Breakdown.CellCert.CellAnalysis.SharpTargetSquare.Internal

namespace Breakdown.CellCert.CellAnalysis

open SteadyCert Assembly SharpTargetSquare.Internal

theorem sharpTargetSquare : SharpTargetSquareStatement := by
  intro α _ _ k N c hform K S B Cl slots R hcell _ x _ ζ
  have hK := hcell.box
  obtain ⟨C0, hC0⟩ := hform.model_bounded
  have hsol : ∀ y ∈ K.solid, ‖c.modelVelocity y‖ ≤ C0 ∧ ‖c.modelCurl y‖ ≤ C0 ∧
      ‖c.modelStrain y‖ ≤ C0 ∧ ‖c.modelCurlGrad y‖ ≤ C0 := fun y hy => hC0 y (hcell.solid_in_region hy)
  obtain ⟨mV, mC, mS, mG⟩ := hform.model_measurable
  have hR : BoundedOnRect K (fun p => ((CellScalars.rHat K p : ℝ) : ℂ)) := boundedOnRect_rHat hK
  have bS : ∀ β a b, BoundedOnRect K (fun p => CellScalars.strainMode c β p a b) :=
    fun β a b => modeMat_bd hK mS _ _ a b (fun y hy => (hsol y hy).2.2.1)
  have bG : ∀ β a b, BoundedOnRect K (fun p => CellScalars.curlGradMode c β p a b) :=
    fun β a b => modeMat_bd hK mG _ _ a b (fun y hy => (hsol y hy).2.2.2)
  have bV : ∀ β a, BoundedOnRect K (fun p => modeVec c.order β c.modelVelocity p.1 p.2 a) :=
    fun β a => modeVec_bd hK mV _ _ a (fun y hy => (hsol y hy).1)
  have bC : ∀ β a, BoundedOnRect K (fun p => modeVec c.order β c.modelCurl p.1 p.2 a) :=
    fun β a => modeVec_bd hK mC _ _ a (fun y hy => (hsol y hy).2.1)
  have bLS : ∀ n' a b, BoundedOnRect K (fun p => K.lowStrainAt c.order n' S.degHigh x.2.1 p a b) :=
    fun n' a b => Bd_proj _ _ _
  have bLV : ∀ n' a, BoundedOnRect K (fun p => K.lowVelocityAt c.order n' S.degHigh x.1 p a) :=
    fun n' a => Bd_proj _ _ _
  have bL : ∀ n ∈ S.resolved, ∀ i j, BoundedOnRect K (fun p => S.localMatrix n p i j) := by
    intro n hn i j
    obtain ⟨hm, C, hC⟩ := hcell.scalars.data_regular.1 n hn
    exact ⟨(hm i j).aestronglyMeasurable, C, fun p hp => hC p hp i j⟩
  have wA : ∀ i n a b, IsWeightedSquareOn K (fun p => modeMat c.order n (c.modelActuatorGrad i) p.1 p.2 a b) :=
    fun i n a b => modeMat_W hK (SteadyCert.memLp_grad (hform.modelActuatorGrad_data i).1
      (hform.modelActuatorGrad_data i).2.1) _ _ a b
  have wP : ∀ i n a b, IsWeightedSquareOn K (fun p => modeMat c.order n (c.modelPinField i) p.1 p.2 a b) :=
    fun i n a b => modeMat_W hK (SteadyCert.memLp_grad (hform.modelPin_data i).1 (hform.modelPin_data i).2.1) _ _ a b
  have wRow : ∀ r n j, IsWeightedSquareOn K (fun p => CellScalars.rowMode c r n p j) :=
    fun r n j => modeVec_W hK (hform.base.row_two r) _ _ j
  have yS : ∀ n a b, IsWeightedSquareOn K
      (fun p => CellScalars.yStrain c K S x.2.2.2.1 ζ x.1 x.2.1 n p a b) := fun n a b =>
    yStrain_W hK c S _ _ _ _ n hR (fun n' a b => wave_bd (bS _) (bG _) (bLS n') (bLV n') a b)
      (fun hn => (split_bd (bL n hn) (bLS n) (bLV n)).1) (wA · n) (wP · n) a b
  have yV : ∀ n b, BoundedOnRect K (fun p => CellScalars.yVelocity c K S x.1 x.2.1 n p b) := fun n b =>
    yVel_bd c S _ _ n hR (fun n' b => waveV_bd (bG _) (bLS n') b)
      (fun hn => (split_bd (bL n hn) (bLS n) (bLV n)).2) b
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n _ a b
    unfold CellScalars.yFolded
    by_cases hn : n ∈ S.resolved
    · simp only [ite_eq_left hn]; exact yS n a b
    · simp only [ite_eq_right hn]; exact fold_W hK _ (yS n) (fun b => W_of_Bd hK (yV n b)) a b
  · intro n _ a
    exact W_of_Bd hK (yV n a)
  · intro r _ n _ a b
    unfold CellScalars.rowCouplingFolded
    by_cases hn : n ∈ S.resolved
    · simp only [ite_eq_left hn]; exact rowS_W hK c R r n hR bV (wRow r) a b
    · simp only [ite_eq_right hn]
      exact fold_W hK _ (rowS_W hK c R r n hR bV (wRow r)) (rowV_W hK c R r n hR bC (wRow r)) a b
  · intro r _ n _ a
    exact rowV_W hK c R r n hR bC (wRow r) a

end Breakdown.CellCert.CellAnalysis
