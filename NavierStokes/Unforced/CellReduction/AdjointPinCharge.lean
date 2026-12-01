/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.CellReduction.AdjointPinChargeParts
public import NavierStokes.Unforced.CertCell.ShapeActuator
public import PDE.Analysis.Scalar.Inequalities
public import PDE.Analysis.Scalar.Inequalities.Composite
public import PDE.Analysis.Scalar.Powers

/-!
# The pin charge: pin values against the antisymmetric gradients of the pin generators

Pin values `∫₀¹ ∫ ⟨∇v, χ_l⟩` are compared here with the pairings of `∇v` with `∇g_l - (∇g_l)ᵀ`, for
the pin generators `g_l`. `Breakdown.AdjointDefect.pinChargeHolds_proof` bounds the difference of
the combinations with coefficients `c_l` by `(ε + cn ρ/√w₀) √E`, with `E` the weighted energy, `ε`
an `L²` bound for `Σ c_l (p_l - g_l)` and `ρ` the rounding bound of the pins against `∇p_l`. Here
`p_l` are the pin potentials and `|c| ≤ cn`.
`NavierStokes.Unforced.CellReduction.CellLayerBreakdownClosed` passes the result to
`Breakdown.AdjointDefect.adjointDefectBridge_of_pieces`.

## Motivation

The clause `adjoint_defect` contains the pin values `∫₀¹ ∫ ⟨∇v, χ_l⟩` of a perturbation. The
pins `χ_l` are matrix fields of the certificate; each pin value is one linear functional of
the gradient. The representation of the pairing produces pairings of `∇v` with the
antisymmetric gradients of generators `g_l` instead. This module bounds the difference. It
serves the cell chain, in the step from a cell system to an extended certificate
(question `unforced`).

## The idea

With the pin potentials `p_l`, write
`χ_l - (∇g_l - (∇g_l)ᵀ) = (χ_l - ∇p_l) + ∇(p_l - g_l) + (∇g_l)ᵀ`. The pairing of `∇v` with the
transposed gradient of a field with support in a ball vanishes, because `v` is divergence
free. The pairing of `∇v` with `∇(p - g)` is `-∫ ⟨Δv, p - g⟩` by integration by parts, which
is at most `‖Δv‖ ε` if `‖Σ c_l (p_l - g_l)‖ ≤ ε` in `L²` over a period. The pairing with
`Σ c_l (χ_l - ∇p_l)` is at most `‖∇v‖ ρ |c|` by the rounding bound. With `‖∇v‖ ≤ √E/√w₀` and
`‖Δv‖ ≤ √E` the sum is at most `(ε + |c| ρ/√w₀) √E`.

## Main results

* **all** `Breakdown.AdjointDefect.pinChargeHolds_proof`: `PinChargeHolds`. Let `w₀ > 0` and
  `ε, ρ ≥ 0`, let `v` be a perturbation with gradient `G` and second derivative `H`, let `χ_l`
  be pins that are square integrable over a period and have pin data, and let `c` be
  coefficients with `|c| ≤ cn`. If
  `∫₀¹ ∫ |Σ c_l (p_l - g_l)|² ≤ ε²` and `∫₀¹ ∫ |Σ c_l (χ_l - ∇p_l)|² ≤ ρ² |c|²`, then
  `|Σ c_l pinValue χ_l G - Σ c_l ∫₀¹ ∫ ⟨G, ∇g_l - (∇g_l)ᵀ⟩|` is at most
  `(ε + cn ρ/√w₀) √(weightedEnergy w₀ G H)`.
* **all** `Breakdown.AdjointDefect.Internal.PinCharge.slice_transpose`: for almost every time
  of the period, `∫ ⟨G, (Σ c_l ∇g_l)ᵀ⟩ = 0`.
* **all** `Breakdown.AdjointDefect.Internal.PinCharge.slice_by_parts`: for almost every time of
  the period, `∫ ⟨G, Σ c_l ∇(p_l - g_l)⟩ = -∫ ⟨trace H, Σ c_l (p_l - g_l)⟩`.
* **general lemma** `Breakdown.AdjointDefect.Internal.PinCharge.abs_integral_le`: if
  `|f| ≤ u F₁/2 + F₂/(2u)` pointwise for all `u > 0`, then `|∫ f| ≤ √(∫ F₁) √(∫ F₂)`.

and 26 further lemmas.

## Relations

`Breakdown.AdjointDefect.PinChargeHolds` is defined in
`NavierStokes.Unforced.CellReduction.AdjointStatements`. The two integrations by parts on a
slice are proved in `NavierStokes.Unforced.CellReduction.AdjointPinChargeParts`.
`Breakdown.AdjointDefect.adjointDefectBridge_of_pieces` takes the result as a hypothesis;
`NavierStokes.Unforced.CellReduction.CellLayerBreakdownClosed` composes them.

The module uses the shared lemmas `PDE.Analysis.abs_sub_le_mul_sqrt_add_mul` of
`PDE.Analysis.Scalar.Inequalities`.

## What stays open

Nothing: the proposition is proved for all data that satisfy its hypotheses. The error `ε` and
the rounding bound `ρ` are hypotheses; in the assembly they are the conditions `pin_error` and
`pin_round` of `Breakdown.AdjointDefect.AdjointDefectBounded`.
-/

open PDE.Analysis

@[expose] public section

open scoped ENNReal ContDiff
open MeasureTheory Filter Topology

noncomputable section

namespace Breakdown

namespace AdjointDefect

namespace Internal.PinCharge

open CertCell.InstancePair.Internal.ByPartsMollify

theorem abs_pairMatrix_le (A B : Space →L[ℝ] Space) {u : ℝ} (hu : 0 < u) :
    |matInner A B| ≤ u * matSq A / 2 + matSq B / (2 * u) := by
  unfold matInner matSq
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (abs_real_inner_le_norm _ _).trans (mul_le_split_squares hu)

theorem abs_inner_le (x y : Space) {u : ℝ} (hu : 0 < u) :
    |inner ℝ x y| ≤ u * ‖x‖ ^ 2 / 2 + ‖y‖ ^ 2 / (2 * u) :=
  (abs_real_inner_le_norm _ _).trans (mul_le_split_squares hu)

/-- If `f`, `F1`, `F2` are integrable, `F1, F2 ≥ 0` and `|f| ≤ u F1/2 + F2/(2u)` pointwise for all
`u > 0`, then `|∫ f| ≤ √(∫ F1) √(∫ F2)`. The functions are real, on `ℝ × ℝ³`, and the integrals are
for one measure `μ`. -/
theorem abs_integral_le {μ : Measure (ℝ × Space)} {f F1 F2 : ℝ × Space → ℝ} (hf : Integrable f μ)
    (h1 : Integrable F1 μ) (h2 : Integrable F2 μ) (hF1 : ∀ z, 0 ≤ F1 z) (hF2 : ∀ z, 0 ≤ F2 z)
    (hpt : ∀ u : ℝ, 0 < u → ∀ z, |f z| ≤ u * F1 z / 2 + F2 z / (2 * u)) :
    |∫ z, f z ∂μ| ≤ Real.sqrt (∫ z, F1 z ∂μ) * Real.sqrt (∫ z, F2 z ∂μ) := by
  refine le_sqrt_mul_sqrt_of_forall_le (integral_nonneg fun z => hF1 z) (integral_nonneg fun z => hF2 z) fun u hu => ?_
  calc |∫ z, f z ∂μ| ≤ ∫ z, |f z| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ z, (u * F1 z / 2 + F2 z / (2 * u)) ∂μ :=
        integral_mono hf.abs (((h1.const_mul u).div_const 2).add (h2.div_const (2 * u))) fun z => hpt u hu z
    _ = u * (∫ z, F1 z ∂μ) / 2 + (∫ z, F2 z ∂μ) / (2 * u) := by
        rw [integral_add ((h1.const_mul u).div_const 2) (h2.div_const (2 * u)), integral_div, integral_div,
          integral_const_mul]

theorem integral_le_of_period {f : ℝ → Space → ℝ}
    (hm : AEStronglyMeasurable (fun z : ℝ × Space => f z.1 z.2) volume)
    (h0 : ∀ σ y, 0 ≤ f σ y) {B : ℝ} (hB : 0 ≤ B) (h : periodLIntegral f ≤ ENNReal.ofReal B) :
    ∫ z, f z.1 z.2 ∂periodMeasure ≤ B := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun z : ℝ × Space => h0 z.1 z.2) (aesm_period hm),
    ← periodL_eq (aesm_period hm).aemeasurable.ennreal_ofReal]
  exact ENNReal.toReal_le_of_le_ofReal hB h

theorem matrix_pairing_integrable {M N : ℝ × Space → (Space →L[ℝ] Space)}
    (hM : AEStronglyMeasurable M periodMeasure) (hN : AEStronglyMeasurable N periodMeasure)
    (iM : Integrable (fun z => matSq (M z)) periodMeasure) (iN : Integrable (fun z => matSq (N z)) periodMeasure) :
    Integrable (fun z => matInner (M z) (N z)) periodMeasure := by
  refine ((iM.div_const 2).add (iN.div_const 2)).mono' ?_ (ae_of_all _ fun z => ?_)
  · unfold matInner
    exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
      (hM.apply_continuousLinearMap _).inner (hN.apply_continuousLinearMap _)
  · rw [Real.norm_eq_abs]
    exact abs_matrixPairing_le _ _

theorem vector_pairing_integrable {x y : ℝ × Space → Space}
    (hx : AEStronglyMeasurable x periodMeasure) (hy : AEStronglyMeasurable y periodMeasure)
    (ix : Integrable (fun z => ‖x z‖ ^ 2) periodMeasure) (iy : Integrable (fun z => ‖y z‖ ^ 2) periodMeasure) :
    Integrable (fun z => inner ℝ (x z) (y z)) periodMeasure := by
  refine ((ix.div_const 2).add (iy.div_const 2)).mono' (hx.inner hy) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  have h := abs_inner_le (x z) (y z) one_pos
  simp only [one_mul, mul_one] at h
  exact h

theorem fderiv_zero_outside {f : Space → Space} {R : ℝ} (hf : ∀ y, R ≤ ‖y‖ → f y = 0) {y : Space}
    (hy : R < ‖y‖) : fderiv ℝ f y = 0 := by
  have hev : f =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
    exact hf z (le_of_lt hz)
  rw [hev.fderiv_eq]
  exact fderiv_const_apply _

theorem compact_entrySq_integrable {M : ℝ → Space → (Space →L[ℝ] Space)}
    (hc : Continuous (fun z : ℝ × Space => M z.1 z.2)) (hp : IsTimePeriodic M) {R : ℝ}
    (hs : ∀ σ y, R < ‖y‖ → M σ y = 0) :
    Integrable (fun z : ℝ × Space => matSq (M z.1 z.2)) periodMeasure := by
  obtain ⟨K, -, hK⟩ := bounded_of_periodic hc hp hs
  have hi : Integrable ((Metric.closedBall (0 : Space) R).indicator (fun _ => 3 * K ^ 2)) volume :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator measurableSet_closedBall
  have hw : Integrable (fun z : ℝ × Space =>
      (1 : ℝ) * (Metric.closedBall (0 : Space) R).indicator (fun _ => 3 * K ^ 2) z.2) periodMeasure :=
    (integrable_const (1 : ℝ)).mul_prod hi
  refine hw.mono' (continuous_entrySq.comp hc).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (matSq_nonneg _), one_mul]
  by_cases hz : z.2 ∈ Metric.closedBall (0 : Space) R
  · rw [Set.indicator_of_mem hz]
    refine (matNorm_le _).trans ?_
    gcongr
    exact hK z.1 z.2
  · rw [Set.indicator_of_notMem hz,
      hs z.1 z.2 (by simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hz)]
    simp [matSq]

theorem pairMatrix_sum_smul {k : ℕ} (G : Space →L[ℝ] Space) (c : Fin k → ℝ) (M : Fin k → Space →L[ℝ] Space) :
    matInner G (∑ l, c l • M l) = ∑ l, c l * matInner G (M l) := by
  unfold matInner
  simp only [sum_apply, smul_apply, inner_sum, inner_smul_right,
    Finset.mul_sum]
  exact Finset.sum_comm

theorem adjoint_sum_smul {k : ℕ} (c : Fin k → ℝ) (M : Fin k → Space →L[ℝ] Space) :
    ContinuousLinearMap.adjoint (∑ l, c l • M l) = ∑ l, c l • ContinuousLinearMap.adjoint (M l) := by
  simp [map_sum]

open CertCell.InstancePair.Internal.ByPartsMollify in
/-- On almost every time slice, the gradient `G` of a perturbation pairs to zero with
`(Σ c_l ∇g_l)ᵀ`. Here `g_l` are the generators of pin data. The proof applies
`transpose_pairing_zero` on the slice to `f = Σ c_l g_l`, which is `C¹` with support in a ball, and
to the weak gradient `G σ`, which is in `L²` and has zero trace. -/
theorem slice_transpose {k : ℕ} {Γ : Set Symmetry} {P C R₀ : ℝ} {v g : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {χ : Fin k → ℝ → Space → (Space →L[ℝ] Space)} {pd : PinData k} (c : Fin k → ℝ)
    (hp : IsPerturbation Γ P v G H g) (hpin : IsPinData χ pd C R₀) :
    ∀ᵐ σ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∫ y, matInner (G σ y) (ContinuousLinearMap.adjoint (∑ l, c l • fderiv ℝ (pd.generator l σ) y)) = 0 := by
  have hXsC : ∀ l σ, ContDiff ℝ 1 (pd.generator l σ) := fun l => contDiff_slice (hpin.generator_smooth l)
  have hXsZ : ∀ l σ y, R₀ < ‖y‖ → fderiv ℝ (pd.generator l σ) y = 0 :=
    fun l σ y hy => fderiv_zero_outside (hpin.generator_support l σ) hy
  have a1 := ae_restrict_of_ae (s := Set.Icc (0 : ℝ) 1) hp.weak_gradient
  have a3 := ae_slice_finite (f := fun σ y => matSq (G σ y))
    (continuous_entrySq.comp_aestronglyMeasurable hp.measurable_gradient) hp.gradient_finite
  have a7 := ae_restrict_of_ae (s := Set.Icc (0 : ℝ) 1) hp.divergence_free
  filter_upwards [a1, a3, a7] with σ h1 h3 h7
  have hf : IsWeakGradient (fun y => ∑ l, c l • pd.generator l σ y)
      (fun y => ∑ l, c l • fderiv ℝ (pd.generator l σ) y) :=
    weak_finsetSum _ fun l _ =>
      weak_smul (c l)
        (weak_smooth (hXsC l σ))
  have hR : ∀ y, R₀ < ‖y‖ → ∑ l, c l • pd.generator l σ y = 0 := fun y hy =>
    Finset.sum_eq_zero fun l _ => by rw [hpin.generator_support l σ y hy.le, smul_zero]
  have hfL : MemLp (fun y => ∑ l, c l • pd.generator l σ y) 2 volume :=
    (continuous_finsetSum _ fun l _ => (hXsC l σ).continuous.const_smul (c l)).memLp_of_hasCompactSupport
      (compact_of_zero hR)
  have hDL : ∀ j, MemLp (fun y => (∑ l, c l • fderiv ℝ (pd.generator l σ) y) (unitVector j)) 2 volume := by
    intro j
    have hc : Continuous (fun y => (∑ l, c l • fderiv ℝ (pd.generator l σ) y) (unitVector j)) :=
      (continuous_finsetSum (f := fun l y => c l • fderiv ℝ (pd.generator l σ) y) _ fun l _ =>
        ((hXsC l σ).continuous_fderiv one_ne_zero).const_smul (c l)).clm_apply continuous_const
    refine hc.memLp_of_hasCompactSupport (compact_of_zero (R := R₀) fun y hy => ?_)
    rw [Finset.sum_eq_zero fun l _ => by rw [hXsZ l σ y hy, smul_zero], zero_apply]
  have hGL : ∀ j, MemLp (fun y => G σ y (unitVector j)) 2 volume := fun j =>
    column_memLp j (locallyIntegrable_column h1.2.1 j).aestronglyMeasurable h3
  exact transpose_pairing_zero h1 h7 hGL hf hR hfL hDL

open CertCell.InstancePair.Internal.ByPartsMollify in
/-- For almost every time `σ` in `[0, 1]`, `∫ ⟨G σ, Σ c_l ∇(p_l - g_l)⟩ = -∫ ⟨secondDerivTrace (H
σ), Σ c_l (p_l - g_l)⟩`. Here `p_l = pd.potential l σ` and `g_l = pd.generator l σ` belong to pin
data `pd` (`IsPinData χ pd C R₀`), and `G`, `H` are the gradient and the second derivative of a
perturbation (`IsPerturbation Γ P v G H g`). It assumes `∫₀¹ ∫ |Σ c_l (p_l - g_l)|² ≤ ε²`. -/
theorem slice_by_parts {k : ℕ} {Γ : Set Symmetry} {P C R₀ ε : ℝ} {v g : ℝ → Space → Space}
    {G : ℝ → Space → (Space →L[ℝ] Space)} {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {χ : Fin k → ℝ → Space → (Space →L[ℝ] Space)} {pd : PinData k} (c : Fin k → ℝ)
    (hp : IsPerturbation Γ P v G H g) (hpin : IsPinData χ pd C R₀)
    (herr : periodLIntegral (fun σ y => ‖∑ l, c l • (pd.potential l σ y - pd.generator l σ y)‖ ^ 2) ≤
      ENNReal.ofReal (ε ^ 2)) :
    ∀ᵐ σ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∫ y, matInner (G σ y) (∑ l, c l • (fderiv ℝ (pd.potential l σ) y - fderiv ℝ (pd.generator l σ) y)) =
        -∫ y, inner ℝ (secondDerivTrace (H σ y)) (∑ l, c l • (pd.potential l σ y - pd.generator l σ y)) := by
  have hXsC : ∀ l σ, ContDiff ℝ 1 (pd.generator l σ) := fun l => contDiff_slice (hpin.generator_smooth l)
  have hXsZ : ∀ l σ y, R₀ < ‖y‖ → fderiv ℝ (pd.generator l σ) y = 0 :=
    fun l σ y hy => fderiv_zero_outside (hpin.generator_support l σ) hy
  have hZm : AEStronglyMeasurable (fun z : ℝ × Space =>
      ∑ l, c l • (pd.potential l z.1 z.2 - pd.generator l z.1 z.2)) volume :=
    Finset.aestronglyMeasurable_fun_sum _ fun l _ =>
      ((hpin.potential_measurable l).sub (hpin.generator_smooth l).continuous.aestronglyMeasurable).const_smul (c l)
  have hHm : AEStronglyMeasurable (fun z : ℝ × Space => secondDerivTrace (H z.1 z.2)) volume :=
    continuous_secondDerivTrace.comp_aestronglyMeasurable hp.measurable_secondDeriv
  have a1 := ae_restrict_of_ae (s := Set.Icc (0 : ℝ) 1) hp.weak_gradient
  have a2 := ae_restrict_of_ae (s := Set.Icc (0 : ℝ) 1) hp.weak_secondDeriv
  have a3 := ae_slice_finite (f := fun σ y => matSq (G σ y))
    (continuous_entrySq.comp_aestronglyMeasurable hp.measurable_gradient) hp.gradient_finite
  have a4 := ae_slice_finite (f := fun σ y => ‖secondDerivTrace (H σ y)‖ ^ 2)
    ((continuous_norm.pow 2).comp_aestronglyMeasurable hHm) hp.sumSecondPartials_finite
  have a5 := ae_slice_finite (f := fun σ y => ‖∑ l, c l • (pd.potential l σ y - pd.generator l σ y)‖ ^ 2)
    ((continuous_norm.pow 2).comp_aestronglyMeasurable hZm) (lt_of_le_of_lt herr ENNReal.ofReal_lt_top)
  have a6 : ∀ᵐ σ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      ∀ l, ∫⁻ y, ENNReal.ofReal (matSq (fderiv ℝ (pd.potential l σ) y)) < ⊤ :=
    ae_all_iff.2 fun l => ae_slice_finite (f := fun σ y => matSq (fderiv ℝ (pd.potential l σ) y))
      (continuous_entrySq.comp_aestronglyMeasurable (hpin.potentialGrad_measurable l))
      (hpin.potentialGrad_finite l)
  filter_upwards [a1, a2, a3, a4, a5, a6] with σ h1 h2 h3 h4 h5 h6
  have hf : IsWeakGradient (fun y => ∑ l, c l • (pd.potential l σ y - pd.generator l σ y))
      (fun y => ∑ l, c l • (fderiv ℝ (pd.potential l σ) y - fderiv ℝ (pd.generator l σ) y)) :=
    weak_finsetSum _ fun l _ =>
      weak_smul (c l)
        (weak_sub (hpin.potential_weak l σ) (weak_smooth (hXsC l σ)))
  have hR : ∀ y, R₀ < ‖y‖ → ∑ l, c l • (pd.potential l σ y - pd.generator l σ y) = 0 := fun y hy =>
    Finset.sum_eq_zero fun l _ => by
      rw [hpin.potential_support l σ y hy.le, hpin.generator_support l σ y hy.le, sub_self, smul_zero]
  have hfL := memLp_two_of_lintegral hf.1.aestronglyMeasurable h5
  have hoL : ∀ l j, MemLp (fun y => fderiv ℝ (pd.potential l σ) y (unitVector j)) 2 volume := fun l j =>
    column_memLp j (locallyIntegrable_column
      (hpin.potential_weak l σ).2.1 j).aestronglyMeasurable (h6 l)
  have hsL : ∀ l j, MemLp (fun y => fderiv ℝ (pd.generator l σ) y (unitVector j)) 2 volume := fun l j =>
    (((hXsC l σ).continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      (compact_of_zero (R := R₀) fun y hy => by rw [hXsZ l σ y hy, zero_apply])
  have hDL : ∀ j, MemLp (fun y => (∑ l, c l • (fderiv ℝ (pd.potential l σ) y
      - fderiv ℝ (pd.generator l σ) y)) (unitVector j)) 2 volume := by
    intro j
    refine (memLp_finsetSum' Finset.univ fun l _ => ((hoL l j).sub (hsL l j)).const_smul (c l)).ae_eq
      (Eventually.of_forall fun y => ?_)
    simp [Finset.sum_apply]
  have hGL : ∀ j, MemLp (fun y => G σ y (unitVector j)) 2 volume := fun j =>
    column_memLp j (locallyIntegrable_column h1.2.1 j).aestronglyMeasurable h3
  have hTm : AEStronglyMeasurable (fun y => secondDerivTrace (H σ y)) volume := by
    have e : (fun y => secondDerivTrace (H σ y)) = fun y => ∑ j, H σ y (unitVector j) (unitVector j) := rfl
    rw [e]
    exact Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
      (diag_locallyIntegrable h2 j).aestronglyMeasurable
  exact trace_by_parts hf hR hfL hDL h2 hGL (memLp_two_of_lintegral hTm h4)

end Internal.PinCharge

open Internal.PinCharge CertCell.InstancePair.Internal.ByPartsMollify in
/-- A combination of pin values differs from the same combination of pairings with `∇g_l - (∇g_l)ᵀ`
by at most `(ε + cn ρ/√w₀) √E` (`PinChargeHolds`). Here `E` is the weighted energy of a
perturbation, the pins `χ_l` are square integrable over a period and have pin data,
`√(Σ c_l²) ≤ cn`, `∫₀¹ ∫ |Σ c_l (p_l - g_l)|² ≤ ε²` and `∫₀¹ ∫ |Σ c_l (χ_l - ∇p_l)|² ≤ ρ² Σ c_l²`.
The proof writes `χ_l - (∇g_l - (∇g_l)ᵀ) = (χ_l - ∇p_l) + ∇(p_l - g_l) + (∇g_l)ᵀ`, removes the last
term with `slice_transpose`, integrates the middle one by parts with `slice_by_parts`, and bounds
the rest with `PinCharge.abs_integral_le`. -/
theorem pinChargeHolds_proof : PinChargeHolds := by
  intro k Γ P w₀ C R₀ ε ρ cn v g G H χ pd c hw hp hpin hχ hε hρ hcn herr hround
  -- The generators have continuously differentiable slices and period one, and their derivatives
  -- are continuous and vanish for `R₀ < ‖y‖`.
  have hXsC : ∀ l σ, ContDiff ℝ 1 (pd.generator l σ) := fun l => contDiff_slice (hpin.generator_smooth l)
  have hXsD : ∀ l, Continuous (fun z : ℝ × Space => fderiv ℝ (pd.generator l z.1) z.2) :=
    fun l => continuous_slice_fderiv (hpin.generator_smooth l)
  have hXsZ : ∀ l σ y, R₀ < ‖y‖ → fderiv ℝ (pd.generator l σ) y = 0 :=
    fun l σ y hy => fderiv_zero_outside (hpin.generator_support l σ) hy
  have hXsP : ∀ l σ, pd.generator l (σ + 1) = pd.generator l σ :=
    fun l σ => funext (hpin.generator_periodic l σ)
  have hadjc : Continuous (fun M : Space →L[ℝ] Space => ContinuousLinearMap.adjoint M) :=
    LinearIsometryEquiv.continuous _
  have hDc : ∀ l, Continuous (fun z : ℝ × Space =>
      fderiv ℝ (pd.generator l z.1) z.2 - ContinuousLinearMap.adjoint (fderiv ℝ (pd.generator l z.1) z.2)) :=
    fun l => (hXsD l).sub (hadjc.comp (hXsD l))
  have hSc : Continuous (fun z : ℝ × Space =>
      ContinuousLinearMap.adjoint (∑ l, c l • fderiv ℝ (pd.generator l z.1) z.2)) :=
    hadjc.comp (continuous_finsetSum _ fun l _ => (hXsD l).const_smul (c l))
  -- All the fields are square integrable on `Internal.periodMeasure`, so their pairings with `G`
  -- and with the trace of `H` are integrable (`Pχ` to `PZ`).
  have hGm := Internal.aesm_period hp.measurable_gradient
  have IG := Internal.gradient_integrable hp
  have Iχ : ∀ l, Integrable (fun z : ℝ × Space => matSq (χ l z.1 z.2)) Internal.periodMeasure := fun l =>
    Internal.period_integrable (f := fun σ y => matSq (χ l σ y))
      (continuous_entrySq.comp_aestronglyMeasurable (hpin.pin_measurable l)) (fun _ _ => matSq_nonneg _) (hχ l)
  have ID : ∀ l, Integrable (fun z : ℝ × Space => matSq (fderiv ℝ (pd.generator l z.1) z.2
      - ContinuousLinearMap.adjoint (fderiv ℝ (pd.generator l z.1) z.2))) Internal.periodMeasure := fun l =>
    compact_entrySq_integrable (M := fun σ y => fderiv ℝ (pd.generator l σ) y
      - ContinuousLinearMap.adjoint (fderiv ℝ (pd.generator l σ) y)) (hDc l)
      (fun σ y => by simp only [hXsP]) (R := R₀) (fun σ y hy => by
        show fderiv ℝ (pd.generator l σ) y - ContinuousLinearMap.adjoint (fderiv ℝ (pd.generator l σ) y) = 0
        rw [hXsZ l σ y hy, map_zero, sub_zero])
  have IT : Integrable (fun z : ℝ × Space => matSq (ContinuousLinearMap.adjoint
      (∑ l, c l • fderiv ℝ (pd.generator l z.1) z.2))) Internal.periodMeasure :=
    compact_entrySq_integrable
      (M := fun σ y => ContinuousLinearMap.adjoint (∑ l, c l • fderiv ℝ (pd.generator l σ) y))
      hSc (fun σ y => by simp only [hXsP]) (R := R₀) (fun σ y hy => by
        show ContinuousLinearMap.adjoint (∑ l, c l • fderiv ℝ (pd.generator l σ) y) = 0
        rw [Finset.sum_eq_zero fun l _ => by rw [hXsZ l σ y hy, smul_zero], map_zero])
  have hAm : AEStronglyMeasurable (fun z : ℝ × Space =>
      ∑ l, c l • (χ l z.1 z.2 - fderiv ℝ (pd.potential l z.1) z.2)) volume :=
    Finset.aestronglyMeasurable_fun_sum _ fun l _ =>
      ((hpin.pin_measurable l).sub (hpin.potentialGrad_measurable l)).const_smul (c l)
  have hZm : AEStronglyMeasurable (fun z : ℝ × Space =>
      ∑ l, c l • (pd.potential l z.1 z.2 - pd.generator l z.1 z.2)) volume :=
    Finset.aestronglyMeasurable_fun_sum _ fun l _ =>
      ((hpin.potential_measurable l).sub (hpin.generator_smooth l).continuous.aestronglyMeasurable).const_smul (c l)
  have hHm : AEStronglyMeasurable (fun z : ℝ × Space => secondDerivTrace (H z.1 z.2)) volume :=
    continuous_secondDerivTrace.comp_aestronglyMeasurable hp.measurable_secondDeriv
  have IA := Internal.period_integrable (f := fun σ y => matSq (∑ l, c l • (χ l σ y - fderiv ℝ (pd.potential l σ) y)))
    (continuous_entrySq.comp_aestronglyMeasurable hAm) (fun _ _ => matSq_nonneg _)
    (lt_of_le_of_lt hround ENNReal.ofReal_lt_top)
  have IZ := Internal.period_integrable (f := fun σ y => ‖∑ l, c l • (pd.potential l σ y - pd.generator l σ y)‖ ^ 2)
    ((continuous_norm.pow 2).comp_aestronglyMeasurable hZm) (fun _ _ => sq_nonneg _)
    (lt_of_le_of_lt herr ENNReal.ofReal_lt_top)
  have IH := Internal.period_integrable (f := fun σ y => ‖secondDerivTrace (H σ y)‖ ^ 2)
    ((continuous_norm.pow 2).comp_aestronglyMeasurable hHm) (fun _ _ => sq_nonneg _) hp.sumSecondPartials_finite
  have Pχ : ∀ l, Integrable (fun z : ℝ × Space => matInner (G z.1 z.2) (χ l z.1 z.2)) Internal.periodMeasure :=
    fun l => matrix_pairing_integrable hGm (Internal.aesm_period (hpin.pin_measurable l)) IG (Iχ l)
  have PD : ∀ l, Integrable (fun z : ℝ × Space => matInner (G z.1 z.2) (fderiv ℝ (pd.generator l z.1) z.2
      - ContinuousLinearMap.adjoint (fderiv ℝ (pd.generator l z.1) z.2))) Internal.periodMeasure :=
    fun l => matrix_pairing_integrable hGm (hDc l).aestronglyMeasurable IG (ID l)
  have PA : Integrable (fun z : ℝ × Space => matInner (G z.1 z.2)
      (∑ l, c l • (χ l z.1 z.2 - fderiv ℝ (pd.potential l z.1) z.2))) Internal.periodMeasure :=
    matrix_pairing_integrable hGm (Internal.aesm_period hAm) IG IA
  have PT : Integrable (fun z : ℝ × Space => matInner (G z.1 z.2)
      (ContinuousLinearMap.adjoint (∑ l, c l • fderiv ℝ (pd.generator l z.1) z.2))) Internal.periodMeasure :=
    matrix_pairing_integrable hGm hSc.aestronglyMeasurable IG IT
  have PZ : Integrable (fun z : ℝ × Space => inner ℝ (secondDerivTrace (H z.1 z.2))
      (∑ l, c l • (pd.potential l z.1 z.2 - pd.generator l z.1 z.2))) Internal.periodMeasure :=
    vector_pairing_integrable (Internal.aesm_period hHm) (Internal.aesm_period hZm) IH IZ
  -- For almost every time of the period: integration by parts on the slice (`hB`), and the
  -- transposed term has integral zero (`hT`).
  have hB := slice_by_parts c hp hpin herr
  have hT := slice_transpose c hp hpin
  -- Pointwise (`hid`) the difference is `G` paired with three sums: a rounding term (pins minus
  -- potential gradients), a gradient term, a transposed term.
  have hid : ∀ z : ℝ × Space,
      (∑ l, c l * matInner (G z.1 z.2) (χ l z.1 z.2)) - ∑ l, c l * matInner (G z.1 z.2)
        (fderiv ℝ (pd.generator l z.1) z.2 - ContinuousLinearMap.adjoint (fderiv ℝ (pd.generator l z.1) z.2)) =
      matInner (G z.1 z.2) (∑ l, c l • (χ l z.1 z.2 - fderiv ℝ (pd.potential l z.1) z.2))
        + matInner (G z.1 z.2) (∑ l, c l • (fderiv ℝ (pd.potential l z.1) z.2 - fderiv ℝ (pd.generator l z.1) z.2))
        + matInner (G z.1 z.2) (ContinuousLinearMap.adjoint (∑ l, c l • fderiv ℝ (pd.generator l z.1) z.2)) := by
    intro z
    rw [adjoint_sum_smul, pairMatrix_sum_smul, pairMatrix_sum_smul, pairMatrix_sum_smul]
    simp only [pairMatrix_sub, mul_sub, Finset.sum_sub_distrib]
    ring
  have I1 : Integrable (fun z : ℝ × Space => ∑ l, c l * matInner (G z.1 z.2) (χ l z.1 z.2))
      Internal.periodMeasure := integrable_finsetSum _ fun l _ => (Pχ l).const_mul (c l)
  have I2 : Integrable (fun z : ℝ × Space => ∑ l, c l * matInner (G z.1 z.2)
      (fderiv ℝ (pd.generator l z.1) z.2 - ContinuousLinearMap.adjoint (fderiv ℝ (pd.generator l z.1) z.2)))
      Internal.periodMeasure := integrable_finsetSum _ fun l _ => (PD l).const_mul (c l)
  have PB : Integrable (fun z : ℝ × Space => matInner (G z.1 z.2)
      (∑ l, c l • (fderiv ℝ (pd.potential l z.1) z.2 - fderiv ℝ (pd.generator l z.1) z.2)))
      Internal.periodMeasure := by
    refine (((I1.sub I2).sub PA).sub PT).congr (Eventually.of_forall fun z => ?_)
    have := hid z
    simp only [Pi.sub_apply]
    linarith
  -- The transposed term integrates to zero (`hTz`), the gradient term to minus the pairing of the
  -- trace of `H` with potentials minus generators (`hBz`).
  have hTz : ∫ z, matInner (G z.1 z.2) (ContinuousLinearMap.adjoint
      (∑ l, c l • fderiv ℝ (pd.generator l z.1) z.2)) ∂Internal.periodMeasure = 0 := by
    rw [← Internal.iterated_eq (f := fun σ y => matInner (G σ y)
      (ContinuousLinearMap.adjoint (∑ l, c l • fderiv ℝ (pd.generator l σ) y))) PT, integral_congr_ae hT]
    simp
  have hBz : ∫ z, matInner (G z.1 z.2)
      (∑ l, c l • (fderiv ℝ (pd.potential l z.1) z.2 - fderiv ℝ (pd.generator l z.1) z.2)) ∂Internal.periodMeasure =
      -∫ z, inner ℝ (secondDerivTrace (H z.1 z.2))
        (∑ l, c l • (pd.potential l z.1 z.2 - pd.generator l z.1 z.2)) ∂Internal.periodMeasure := by
    rw [← Internal.iterated_eq (f := fun σ y => matInner (G σ y)
        (∑ l, c l • (fderiv ℝ (pd.potential l σ) y - fderiv ℝ (pd.generator l σ) y))) PB,
      ← Internal.iterated_eq (f := fun σ y => inner ℝ (secondDerivTrace (H σ y))
        (∑ l, c l • (pd.potential l σ y - pd.generator l σ y))) PZ, integral_congr_ae hB, integral_neg]
  have hpv : ∀ l, pinValue (χ l) G = ∫ z, matInner (G z.1 z.2) (χ l z.1 z.2) ∂Internal.periodMeasure :=
    fun l => Internal.iterated_eq (f := fun σ y => matInner (G σ y) (χ l σ y)) (Pχ l)
  have hpm : ∀ l, periodMatrixIntegral G (fun σ y => fderiv ℝ (pd.generator l σ) y
      - ContinuousLinearMap.adjoint (fderiv ℝ (pd.generator l σ) y)) =
      ∫ z, matInner (G z.1 z.2) (fderiv ℝ (pd.generator l z.1) z.2
        - ContinuousLinearMap.adjoint (fderiv ℝ (pd.generator l z.1) z.2)) ∂Internal.periodMeasure :=
    fun l => Internal.iterated_eq (f := fun σ y => matInner (G σ y) (fderiv ℝ (pd.generator l σ) y
      - ContinuousLinearMap.adjoint (fderiv ℝ (pd.generator l σ) y))) (PD l)
  -- So the difference of the statement is the integral of the rounding term minus that pairing with
  -- the trace of `H` (`hX`).
  have hX : (∑ l, c l * pinValue (χ l) G) - ∑ l, c l * periodMatrixIntegral G (fun σ y =>
      fderiv ℝ (pd.generator l σ) y - ContinuousLinearMap.adjoint (fderiv ℝ (pd.generator l σ) y)) =
      (∫ z, matInner (G z.1 z.2) (∑ l, c l • (χ l z.1 z.2 - fderiv ℝ (pd.potential l z.1) z.2))
        ∂Internal.periodMeasure)
      - ∫ z, inner ℝ (secondDerivTrace (H z.1 z.2))
        (∑ l, c l • (pd.potential l z.1 z.2 - pd.generator l z.1 z.2)) ∂Internal.periodMeasure := by
    have e1 := integral_congr_ae (μ := Internal.periodMeasure) (Eventually.of_forall hid)
    rw [integral_sub I1 I2, integral_finsetSum _ fun l _ => (Pχ l).const_mul (c l),
      integral_finsetSum _ fun l _ => (PD l).const_mul (c l), integral_add, integral_add, hBz, hTz] at e1
    · simp only [integral_const_mul, ← hpv, ← hpm] at e1
      linarith
    all_goals first | exact PT | exact PA.add PB | exact PA | exact PB
  -- The weighted energy for the constant weight `w₀`: the integral of
  -- `‖secondDerivTrace (H z.1 z.2)‖ ^ 2` plus `w₀` times that of `matSq (G z.1 z.2)`.
  have hE : weightedEnergy (fun _ => w₀) G H = (∫ z, ‖secondDerivTrace (H z.1 z.2)‖ ^ 2 ∂Internal.periodMeasure)
      + w₀ * ∫ z, matSq (G z.1 z.2) ∂Internal.periodMeasure := by
    have hI := IH.add (IG.const_mul w₀)
    rw [← integral_const_mul, ← integral_add IH (IG.const_mul w₀)]
    have hm : AEStronglyMeasurable (fun z : ℝ × Space =>
        ‖secondDerivTrace (H z.1 z.2)‖ ^ 2 + w₀ * matSq (G z.1 z.2)) Internal.periodMeasure := hI.aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun z : ℝ × Space =>
        add_nonneg (sq_nonneg _) (mul_nonneg hw.le (matSq_nonneg _))) hm,
      ← Internal.periodL_eq (f := fun σ y => ‖secondDerivTrace (H σ y)‖ ^ 2 + w₀ * matSq (G σ y))
        hm.aemeasurable.ennreal_ofReal]
    rfl
  -- The hypotheses `hround` and `herr` bound the two square integrals, and the Cauchy–Schwarz
  -- inequality for the two pairings (`hA1`, `hZ1`) finishes.
  have s0 : 0 ≤ ∑ l, c l ^ 2 := Finset.sum_nonneg fun l _ => sq_nonneg _
  have hbA := integral_le_of_period (f := fun σ y => matSq (∑ l, c l • (χ l σ y - fderiv ℝ (pd.potential l σ) y)))
    (continuous_entrySq.comp_aestronglyMeasurable hAm) (fun _ _ => matSq_nonneg _)
    (mul_nonneg (sq_nonneg ρ) s0) hround
  have hbZ := integral_le_of_period (f := fun σ y => ‖∑ l, c l • (pd.potential l σ y - pd.generator l σ y)‖ ^ 2)
    ((continuous_norm.pow 2).comp_aestronglyMeasurable hZm) (fun _ _ => sq_nonneg _)
    (sq_nonneg ε) herr
  have hsZ : Real.sqrt (∫ z, ‖∑ l, c l • (pd.potential l z.1 z.2 - pd.generator l z.1 z.2)‖ ^ 2
      ∂Internal.periodMeasure) ≤ ε :=
    (Real.sqrt_le_sqrt hbZ).trans (Real.sqrt_sq hε).le
  have hA1 := abs_integral_le PA IG IA (fun _ => matSq_nonneg _) (fun _ => matSq_nonneg _)
    fun u hu z => abs_pairMatrix_le _ _ hu
  have hZ1 := abs_integral_le PZ IH IZ (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    fun u hu z => abs_inner_le _ _ hu
  exact abs_sub_le_mul_sqrt_add_mul hX hA1 hZ1 (sqrt_le_mul_of_le_sq_mul hbA hρ hcn) hsZ hE hw
    (integral_nonneg fun _ => matSq_nonneg _) (integral_nonneg fun _ => sq_nonneg _) hε hρ
    ((Real.sqrt_nonneg _).trans hcn)

end AdjointDefect

end Breakdown
