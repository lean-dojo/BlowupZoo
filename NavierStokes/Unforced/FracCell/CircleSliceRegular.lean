/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.DensitySlice
public import NavierStokes.Unforced.FracCell.ModeSquareIntegrable
public import NavierStokes.Unforced.FracCell.CellDensityModesTurn
import PDE.Analysis.Lp.Functions
import PDE.Analysis.MeasureTheory.AlmostEverywhere

/-!
# The fields of an admissible tuple are regular on almost every circle of a cell

## Motivation

The identities on circles for the density of the form assume that the frame components of the
perturbation, of its gradient and of its second derivative are square integrable in the angle
and invariant under the rotation of the symmetry class, on the circle in question
(`IsCircleSliceData`). These fields are only defined almost everywhere on `ℝ³`. This module
shows that the assumption holds on almost every circle over the rectangle of a cell. It
serves the analogue with fractional dissipation (question `unforced`).

## The idea

A function that is square integrable on a ball that contains the solid of the cell is, by the
theorem of Fubini in cylindrical coordinates, square integrable in the angle on almost every
circle `(r, z)` of the rectangle. This is applied to `v`, `G` and `H`, composed with the
continuous maps that take frame components at the angle `θ`; these maps are bounded by the
norm and `2π` periodic. A field of second order commutes with the rotation by `2π/m` almost
everywhere, and so do its weak derivatives (`GradientTurnStatement`). Restricted to almost
every circle, this gives the invariance of the frame components under the shift of the angle
by `2π/m`. The remaining conditions of `IsCircleSliceData` concern the data: the model strain
and the model gradient of the curl are measurable and bounded on the circle, the model
actuator gradients and the model pin fields are square integrable on it, and the weight is
constant on it.

## Main results

* **all** `Breakdown.CellCert.CellAnalysis.circleSliceRegular_holds`:
  `CircleSliceRegularStatement` holds: for `1 < α < 5/4`, form data `c`, a cell box `K` with an
  axisymmetric weight and a mirror symmetric model, `K.solid ⊆ c.cellRegion`, and an admissible
  tuple `x`, `IsCircleSliceData c x p` holds at almost every `p` of `K.rect`.
* **general lemma** `Breakdown.FracInternal.CircleSliceRegular.slice_gen`: for a cell box `K`, a
  measurable `X` that is square integrable on the closed ball of radius `2 K.r₂ + K.z₂`, and a
  continuous `φ(θ, e)` with `|φ(θ, e)| ≤ ‖e‖` and period `2π` in `θ`: at almost every `p` of
  `K.rect`, `θ ↦ φ θ (X (cylPoint p.1 θ p.2))` is square integrable on `(0, 2π]`.
* **general lemma** `Breakdown.FracInternal.CircleSliceRegular.slice_meas`,
  `Breakdown.FracInternal.CircleSliceRegular.slice_bdd`: measurability of such a function of
  the angle at almost every `p`, on `(-π, π)` and, for a bounded periodic `φ`, on `(0, 2π]`.
* **general lemma** `Breakdown.SteadyCert.memLp_grad` (in
  `NavierStokes.Unforced.FracCert.DefsLemmas`),
  `Breakdown.FracInternal.CircleSliceRegular.bil_memLp`: a measurable field of matrices, or of
  bilinear maps, with integrable sum of squares of entries is square integrable in the operator
  norm.

## Relations

The statement `Breakdown.CellCert.CellAnalysis.CircleSliceRegularStatement` is in
`NavierStokes.Unforced.FracCell.DensitySliceParts`. The proof uses
`Breakdown.CellCert.CellAnalysis.gradientTurn` of
`NavierStokes.Unforced.FracCell.CellDensityModesTurn` and
`NavierStokes.Unforced.FracCell.ModeSquareIntegrable`. The theorem is used by
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly` and
`NavierStokes.Unforced.FracCell.SharpMxModeWaveRegular`; several lemmas are used by
`NavierStokes.Unforced.FracCell.RowCircleSeries`.

The module uses the shared lemma `Breakdown.CellCert.CellAnalysis.cyl_solid` of
`NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis`.

The module uses the shared lemmas `PDE.Analysis.ae_add_eq_of_periodic_ae_Ioo` of
`PDE.Analysis.MeasureTheory.AlmostEverywhere`, and `PDE.Analysis.memLp_two_Ioc_two_pi_of_periodic` of
`PDE.Analysis.Lp.Functions`.

## What stays open

Nothing: the statement is proved for every admissible tuple. It holds at almost every point of
the rectangle, not at every point.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown.FracInternal.CircleSliceRegular

open CellCert CellAnalysis SteadyCert Assembly
open CellAnalysis.LowEntry.Internal CellAnalysis.ModeGradSquare.Internal
open CellAnalysis.ModeSquareIntegrable.Internal FracInternal.DensitySlice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem slice_meas {K : CellBox} (hK : IsCellBox K) {X : Space → E} (hXm : AEStronglyMeasurable X volume)
    (φ : ℝ → E → ℝ) (hφc : Continuous (fun q : ℝ × E => φ q.1 q.2)) :
    ∀ᵐ p ∂(volume.restrict K.rect),
      AEStronglyMeasurable (fun θ => φ θ (X (cylPoint p.1 θ p.2))) (volume.restrict (Ioo (-π) π)) := by
  have hf : AEStronglyMeasurable (fun q : (ℝ × ℝ) × ℝ => φ q.2 (X (cylArg q))) muU :=
    hφc.comp_aestronglyMeasurable (measurable_snd.aestronglyMeasurable.prodMk
      (hXm.comp_quasiMeasurePreserving qmp))
  rw [muU_def] at hf
  exact ae_mono (CellCert.CellAnalysis.rect_le K hK) hf.prodMk_left

theorem slice_gen {K : CellBox} (hK : IsCellBox K) {X : Space → E} (hXm : AEStronglyMeasurable X volume)
    (hX : MemLp X 2 (volume.restrict (Metric.closedBall (0 : Space) (2 * K.r₂ + K.z₂))))
    (φ : ℝ → E → ℝ) (hφc : Continuous (fun q : ℝ × E => φ q.1 q.2)) (hφb : ∀ θ e, |φ θ e| ≤ ‖e‖)
    (hφp : ∀ θ e, φ (θ + 2 * π) e = φ θ e) :
    ∀ᵐ p ∂(volume.restrict K.rect), MemLp (fun θ => φ θ (X (cylPoint p.1 θ p.2))) 2
      (volume.restrict (Ioc 0 (2 * π))) := by
  set R : ℝ := 2 * K.r₂ + K.z₂ with hR
  set g : Space → ENNReal := (Metric.closedBall (0 : Space) R).indicator (fun y => ‖X y‖ₑ ^ 2) with hg_def
  have hgm : AEMeasurable g volume := (hXm.eNorm.pow_const 2).indicator measurableSet_closedBall
  have hfin : ∫⁻ y, g y < ⊤ := by
    rw [hg_def, lintegral_indicator measurableSet_closedBall]
    have hi := ((memLp_two_iff_integrable_sq_norm hX.aestronglyMeasurable).1 hX).2
    unfold HasFiniteIntegral at hi
    simpa only [eNorm_pow, eNorm_norm] using hi
  have hgq : AEMeasurable (fun q : (ℝ × ℝ) × ℝ => g (cylArg q))
      ((volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))).prod (volume.restrict (Ioo (-π) π))) :=
    hgm.comp_quasiMeasurePreserving (muU_def ▸ qmp)
  have hint : ∫⁻ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), ENNReal.ofReal p.1 *
      ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2) = ∫⁻ y, g y := by
    rw [← key g, muU_def, lintegral_prod]
    · congr 1; funext p
      dsimp only
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rfl
    · exact (ENNReal.measurable_ofReal.comp measurable_fst.fst).aemeasurable.mul hgq
  have hF : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2))
      (volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).aemeasurable.mul hgq.lintegral_prod_right'
  have h1 : ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))),
      ENNReal.ofReal p.1 * ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2) < ⊤ :=
    ae_lt_top' hF (by rw [hint]; exact hfin.ne)
  have h2 : ∀ᵐ p ∂(volume.restrict (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))), p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) :=
    ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)
  have h4 : ∀ᵐ p ∂(volume.restrict K.rect), p ∈ K.rect := ae_restrict_mem (CellCert.CellAnalysis.rect_meas K)
  filter_upwards [ae_mono (CellCert.CellAnalysis.rect_le K hK) (h1.and h2), h4, slice_meas hK hXm φ hφc] with p hp hp4 hm
  obtain ⟨hp1, hp2⟩ := hp
  have hpos : 0 < p.1 := hp2.1
  have hball : ∀ θ, cylPoint p.1 θ p.2 ∈ Metric.closedBall (0 : Space) R := by
    intro θ
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (CellCert.CellAnalysis.cyl_norm _ _ _).trans ?_
    have h1 : 0 ≤ p.1 := le_trans hK.r_order.1 hp4.1.1
    have h2 : 0 ≤ p.2 := le_trans hK.z_order.1 hp4.2.1
    rw [abs_of_nonneg h1, abs_of_nonneg h2, hR]
    linarith [hp4.1.2, hp4.2.2]
  have hI : ∫⁻ θ in Ioo (-π) π, g (cylPoint p.1 θ p.2) < ⊤ := by
    by_contra hc
    rw [not_lt, top_le_iff] at hc
    rw [hc, ENNReal.mul_top (ENNReal.ofReal_pos.2 hpos).ne'] at hp1
    exact lt_irrefl _ hp1
  have hL : MemLp (fun θ => φ θ (X (cylPoint p.1 θ p.2))) 2 (volume.restrict (Ioo (-π) π)) := by
    refine (memLp_two_iff_integrable_sq_norm hm).2 ⟨hm.norm.pow 2, ?_⟩
    unfold HasFiniteIntegral
    refine lt_of_le_of_lt (lintegral_mono fun θ => ?_) hI
    rw [hg_def, indicator_of_mem (hball θ), eNorm_pow, eNorm_norm]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (by rw [Real.norm_eq_abs]; exact hφb _ _)
  refine memLp_two_Ioc_two_pi_of_periodic (fun θ => ?_) hL
  show φ (θ + 2 * π) (X (cylPoint p.1 (θ + 2 * π) p.2)) = φ θ (X (cylPoint p.1 θ p.2))
  rw [CellCert.CellAnalysis.cylPoint_add_two_pi, hφp]

theorem slice_bdd {K : CellBox} (hK : IsCellBox K) {X : Space → E} (hXm : AEStronglyMeasurable X volume)
    (φ : ℝ → E → ℝ) (hφc : Continuous (fun q : ℝ × E => φ q.1 q.2))
    (hφp : ∀ θ e, φ (θ + 2 * π) e = φ θ e) (C : ℝ)
    (hb : ∀ p ∈ K.rect, ∀ θ, |φ θ (X (cylPoint p.1 θ p.2))| ≤ C) :
    ∀ᵐ p ∂(volume.restrict K.rect),
      AEStronglyMeasurable (fun θ => φ θ (X (cylPoint p.1 θ p.2))) (volume.restrict (Ioc 0 (2 * π))) := by
  filter_upwards [slice_meas hK hXm φ hφc, ae_restrict_mem (CellCert.CellAnalysis.rect_meas K)] with p hm hp
  have hL : MemLp (fun θ => φ θ (X (cylPoint p.1 θ p.2))) 2 (volume.restrict (Ioo (-π) π)) :=
    MemLp.of_bound hm C (Filter.Eventually.of_forall fun θ => by rw [Real.norm_eq_abs]; exact hb p hp θ)
  refine (memLp_two_Ioc_two_pi_of_periodic (fun θ => ?_) hL).aestronglyMeasurable
  show φ (θ + 2 * π) (X (cylPoint p.1 (θ + 2 * π) p.2)) = φ θ (X (cylPoint p.1 θ p.2))
  rw [CellCert.CellAnalysis.cylPoint_add_two_pi, hφp]

theorem bil_memLp {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)} (hm : AEStronglyMeasurable H volume)
    (hi : Integrable (fun y => ∑ i : Fin 3, ∑ j : Fin 3, ‖H y (unitVector i) (unitVector j)‖ ^ 2)) :
    MemLp H 2 volume :=
  (memLp_two_iff_integrable_sq_norm hm).2 ((hi.const_mul 9).mono'
    ((hm.norm.aemeasurable.pow_const 2).aestronglyMeasurable) (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact bil_norm_sq_le (H y)))

end Breakdown.FracInternal.CircleSliceRegular

namespace Breakdown.CellCert.CellAnalysis

open SteadyCert Assembly FracInternal.CircleSliceRegular FracInternal.DensitySlice
open LowEntry.Internal ModeSquareIntegrable.Internal

theorem circleSliceRegular_holds : CircleSliceRegularStatement := by
  intro α _ _ k N c hc K hK hw _ hsub x hx
  have hs := hx.1
  have hturn := gradientTurn c.order x.1 x.2.1 x.2.2.1 hs
  have hmem : ∀ᵐ p ∂(volume.restrict K.rect), p ∈ K.rect := ae_restrict_mem (rect_meas K)
  have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : Space) (2 * K.r₂ + K.z₂))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hv2 : MemLp x.1 2 (volume.restrict (Metric.closedBall (0 : Space) (2 * K.r₂ + K.z₂))) :=
    (hs.velocity_six.restrict _).mono_exponent (by norm_num)
  have hG2 := (SteadyCert.memLp_grad hs.measurable_gradient hs.gradient_two).restrict
    (Metric.closedBall (0 : Space) (2 * K.r₂ + K.z₂))
  have hH2 := (bil_memLp hs.measurable_second hs.second_two).restrict
    (Metric.closedBall (0 : Space) (2 * K.r₂ + K.z₂))
  have hvL : ∀ a, ∀ᵐ p ∂(volume.restrict K.rect),
      MemLp (fun θ => frameVec θ (x.1 (cylPoint p.1 θ p.2)) a) 2 (volume.restrict (Ioc 0 (2 * π))) :=
    fun a => slice_gen hK hs.measurable_velocity hv2 (fun θ u => frameVec θ u a) (frameVec_cont a)
      (fun θ u => by rw [frameVec_eq]; exact inner_unit_bound θ u a) (fun θ u => frameVec_per θ u a)
  have hGL : ∀ a b, ∀ᵐ p ∂(volume.restrict K.rect),
      MemLp (fun θ => frameMat θ (x.2.1 (cylPoint p.1 θ p.2)) a b) 2 (volume.restrict (Ioc 0 (2 * π))) :=
    fun a b => slice_gen hK hs.measurable_gradient hG2 (fun θ M => frameMat θ M a b) (frameMat_cont a b)
      (fun θ M => frameMat_abs_le θ M a b) (fun θ M => frameMat_per θ M a b)
  have hHL : ∀ a b d, ∀ᵐ p ∂(volume.restrict K.rect),
      MemLp (fun θ => frameThird θ (x.2.2.1 (cylPoint p.1 θ p.2)) a b d) 2 (volume.restrict (Ioc 0 (2 * π))) :=
    fun a b d => slice_gen hK hs.measurable_second hH2 (fun θ T => frameThird θ T a b d) (frameThird_cont a b d)
      (fun θ T => frameThird_bound θ T a b d) (fun θ T => frameThird_per θ T a b d)
  have hvP : ∀ᵐ p ∂(volume.restrict K.rect), ∀ a, ∀ᵐ θ ∂volume,
      frameVec (θ + 2 * π / c.order) (x.1 (cylPoint p.1 (θ + 2 * π / c.order) p.2)) a =
        frameVec θ (x.1 (cylPoint p.1 θ p.2)) a := by
    filter_upwards [slice_ae (P := fun y => x.1 (turnStep c.order y) = turnStep c.order (x.1 y))
      hs.symmetric.1 hK] with p hp a
    refine ae_add_eq_of_periodic_ae_Ioo (f := fun θ => frameVec θ (x.1 (cylPoint p.1 θ p.2)) a) (fun θ => ?_) _ ?_
    · show frameVec (θ + 2 * π) (x.1 (cylPoint p.1 (θ + 2 * π) p.2)) a = _
      rw [cylPoint_add_two_pi, frameVec_per]
    · filter_upwards [hp] with θ hθ
      show frameVec (θ + 2 * π / c.order) (x.1 (cylPoint p.1 (θ + 2 * π / c.order) p.2)) a = _
      rw [← turn_cyl, hθ]
      exact frameVec_turn c.order θ rfl a
  have hGP : ∀ᵐ p ∂(volume.restrict K.rect), ∀ a b, ∀ᵐ θ ∂volume,
      frameMat (θ + 2 * π / c.order) (x.2.1 (cylPoint p.1 (θ + 2 * π / c.order) p.2)) a b =
        frameMat θ (x.2.1 (cylPoint p.1 θ p.2)) a b := by
    filter_upwards [slice_ae (P := fun y => ∀ u, x.2.1 (turnStep c.order y) (turnStep c.order u) =
      turnStep c.order (x.2.1 y u)) (hturn.mono fun y h => h.1) hK] with p hp a b
    refine ae_add_eq_of_periodic_ae_Ioo (f := fun θ => frameMat θ (x.2.1 (cylPoint p.1 θ p.2)) a b) (fun θ => ?_) _ ?_
    · show frameMat (θ + 2 * π) (x.2.1 (cylPoint p.1 (θ + 2 * π) p.2)) a b = _
      rw [cylPoint_add_two_pi, frameMat_per]
    · filter_upwards [hp] with θ hθ
      show frameMat (θ + 2 * π / c.order) (x.2.1 (cylPoint p.1 (θ + 2 * π / c.order) p.2)) a b = _
      rw [← turn_cyl]
      exact frameMat_turn c.order θ hθ a b
  have hHP : ∀ᵐ p ∂(volume.restrict K.rect), ∀ a b d, ∀ᵐ θ ∂volume,
      frameThird (θ + 2 * π / c.order) (x.2.2.1 (cylPoint p.1 (θ + 2 * π / c.order) p.2)) a b d =
        frameThird θ (x.2.2.1 (cylPoint p.1 θ p.2)) a b d := by
    filter_upwards [slice_ae (P := fun y => ∀ u u', x.2.2.1 (turnStep c.order y) (turnStep c.order u)
      (turnStep c.order u') = turnStep c.order (x.2.2.1 y u u')) (hturn.mono fun y h => h.2) hK] with p hp a b d
    refine ae_add_eq_of_periodic_ae_Ioo (f := fun θ => frameThird θ (x.2.2.1 (cylPoint p.1 θ p.2)) a b d) (fun θ => ?_) _ ?_
    · show frameThird (θ + 2 * π) (x.2.2.1 (cylPoint p.1 (θ + 2 * π) p.2)) a b d = _
      rw [cylPoint_add_two_pi, frameThird_per]
    · filter_upwards [hp] with θ hθ
      show frameThird (θ + 2 * π / c.order) (x.2.2.1 (cylPoint p.1 (θ + 2 * π / c.order) p.2)) a b d = _
      rw [← turn_cyl]
      exact frameThird_turn c.order θ hθ a b d
  obtain ⟨C, hC⟩ := hc.model_bounded
  have hbS : ∀ p ∈ K.rect, ∀ θ, ‖c.modelStrain (cylPoint p.1 θ p.2)‖ ≤ C :=
    fun p hp θ => (hC _ (hsub (cyl_solid hK hp θ))).2.2.1
  have hbG : ∀ p ∈ K.rect, ∀ θ, ‖c.modelCurlGrad (cylPoint p.1 θ p.2)‖ ≤ C :=
    fun p hp θ => (hC _ (hsub (cyl_solid hK hp θ))).2.2.2
  have hSM : ∀ a b, ∀ᵐ p ∂(volume.restrict K.rect), AEStronglyMeasurable
      (fun θ => frameMat θ (c.modelStrain (cylPoint p.1 θ p.2)) a b) (volume.restrict (Ioc 0 (2 * π))) :=
    fun a b => slice_bdd hK hc.model_measurable.2.2.1 (fun θ M => frameMat θ M a b) (frameMat_cont a b)
      (fun θ M => frameMat_per θ M a b) C (fun p hp θ => (frameMat_abs_le _ _ a b).trans (hbS p hp θ))
  have hCM : ∀ a b, ∀ᵐ p ∂(volume.restrict K.rect), AEStronglyMeasurable
      (fun θ => frameMat θ (c.modelCurlGrad (cylPoint p.1 θ p.2)) a b) (volume.restrict (Ioc 0 (2 * π))) :=
    fun a b => slice_bdd hK hc.model_measurable.2.2.2 (fun θ M => frameMat θ M a b) (frameMat_cont a b)
      (fun θ M => frameMat_per θ M a b) C (fun p hp θ => (frameMat_abs_le _ _ a b).trans (hbG p hp θ))
  have hAL : ∀ i a b, ∀ᵐ p ∂(volume.restrict K.rect), MemLp
      (fun θ => frameMat θ (c.modelActuatorGrad i (cylPoint p.1 θ p.2)) a b) 2 (volume.restrict (Ioc 0 (2 * π))) :=
    fun i a b => slice_gen hK (hc.modelActuatorGrad_data i).1
      ((SteadyCert.memLp_grad (hc.modelActuatorGrad_data i).1 (hc.modelActuatorGrad_data i).2.1).restrict _)
      (fun θ M => frameMat θ M a b) (frameMat_cont a b)
      (fun θ M => frameMat_abs_le θ M a b) (fun θ M => frameMat_per θ M a b)
  have hPL : ∀ i a b, ∀ᵐ p ∂(volume.restrict K.rect), MemLp
      (fun θ => frameMat θ (c.modelPinField i (cylPoint p.1 θ p.2)) a b) 2 (volume.restrict (Ioc 0 (2 * π))) :=
    fun i a b => slice_gen hK (hc.modelPin_data i).1
      ((SteadyCert.memLp_grad (hc.modelPin_data i).1 (hc.modelPin_data i).2.1).restrict _)
      (fun θ M => frameMat θ M a b) (frameMat_cont a b)
      (fun θ M => frameMat_abs_le θ M a b) (fun θ M => frameMat_per θ M a b)
  filter_upwards [hmem, ae_all_iff.2 hvL, hvP, ae_all_iff.2 fun a => ae_all_iff.2 (hGL a), hGP,
    ae_all_iff.2 fun a => ae_all_iff.2 fun b => ae_all_iff.2 (hHL a b), hHP,
    ae_all_iff.2 fun a => ae_all_iff.2 (hSM a), ae_all_iff.2 fun a => ae_all_iff.2 (hCM a),
    ae_all_iff.2 fun i => ae_all_iff.2 fun a => ae_all_iff.2 (hAL i a),
    ae_all_iff.2 fun i => ae_all_iff.2 fun a => ae_all_iff.2 (hPL i a)]
    with p hp hvl hvp hgl hgp hhl hhp hsm hcm hal hpl
  exact ⟨fun a => ⟨hvl a, hvp a⟩, fun a b => ⟨hgl a b, hgp a b⟩, fun a b d => ⟨hhl a b d, hhp a b d⟩,
    fun a b => ⟨hsm a b, hcm a b⟩,
    ⟨C, fun θ a b => ⟨(frameMat_abs_le _ _ a b).trans (hbS p hp θ), (frameMat_abs_le _ _ a b).trans (hbG p hp θ)⟩⟩,
    fun i a b => ⟨hal i a b, hpl i a b⟩, fun θ => hw p hp θ⟩

end Breakdown.CellCert.CellAnalysis
