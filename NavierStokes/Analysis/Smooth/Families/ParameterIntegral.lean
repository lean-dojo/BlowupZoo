/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Smooth parameter integrals with local integrable majorants

Several constructions differentiate under an integral sign to every order, for example the
transformed flat primitives of Lemma A.9 and the heat kernels of Appendix A. In general, if every
parameter derivative of the integrand has an integrable majorant on a neighborhood of each
parameter, the integral is smooth and its derivatives are the integrals of the derivatives. The
Taylor coefficients are integrals of the `iteratedFDeriv` of the integrand, and their successive
derivative relation follows from dominated differentiation and the currying identity for
`iteratedFDeriv`. Versions are given on an open domain, on the whole space, for interval integrals
with continuous jets, and for one real parameter with `iteratedDeriv`.

## Main definitions

* `jet`: the `k`-th parameter derivative of the integrand.
* `LocallyDominated`, `LocallyDominatedOn`, `LocallyDominatedDeriv`: the majorant hypotheses.

## Main results

* `contDiffOn_integral`, `contDiff_integral`: smoothness of the integral.
* `iteratedFDeriv_integralOn`, `iteratedFDeriv_integral`: its derivatives are integrals.
* `contDiffOn_intervalIntegral_of_continuous_jet`: the interval-integral version.
* `contDiff_integral_of_iteratedDeriv`, `iteratedDeriv_integral`: the one-parameter version.
-/

public section

noncomputable section

open MeasureTheory Filter Metric Set
open scoped Topology ContDiff

namespace NavierStokes.SmoothParameterIntegral

variable {α H E : Type*} [MeasurableSpace α]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative in the parameter, with the integration variable last. -/
@[expose] def jet (F : H → α → E) (k : ℕ) (x : H) (t : α) : H [×k]→L[ℝ] E :=
  iteratedFDeriv ℝ k (fun y ↦ F y t) x

/-- Each order has an integrable majorant on a neighborhood of each parameter.
The neighborhood is uniform in the integration variable; it may depend on the
order and the center. -/
@[expose] def LocallyDominated (F : H → α → E) (μ : Measure α) : Prop :=
  ∀ (k : ℕ) (x : H), ∃ ε : ℝ, 0 < ε ∧ ∃ bound : α → ℝ,
    Integrable bound μ ∧
      ∀ᵐ t ∂μ, ∀ y ∈ ball x ε, ‖jet F k y t‖ ≤ bound t

variable {F : H → α → E} {μ : Measure α}

section OpenDomain

variable {s : Set H}

/-- Local domination on an open parameter domain, with each dominating ball contained in the
domain. -/
def LocallyDominatedOn (F : H → α → E) (μ : Measure α) (s : Set H) : Prop :=
  ∀ (k : ℕ) (x : H), x ∈ s → ∃ ε : ℝ, 0 < ε ∧ ball x ε ⊆ s ∧
    ∃ bound : α → ℝ, Integrable bound μ ∧
      ∀ᵐ t ∂μ, ∀ y ∈ ball x ε, ‖jet F k y t‖ ≤ bound t

/-- Under local domination on `s`, each parameter jet is integrable at every point of `s`. -/
private theorem integrable_jetOn
    (h_meas : ∀ k x, x ∈ s → AEStronglyMeasurable (jet F k x) μ)
    (h_dom : LocallyDominatedOn F μ s) (k : ℕ) {x : H} (hx : x ∈ s) :
    Integrable (jet F k x) μ := by
  obtain ⟨ε, hε, _, bound, hb, hbound⟩ := h_dom k x hx
  exact hb.mono' (h_meas k x hx)
    (hbound.mono fun t ht ↦ ht x (mem_ball_self hε))

/-- A local majorant for the next derivative permits differentiation of the
integrated jet. Currying identifies its derivative with the next multilinear coefficient. -/
private theorem hasFDerivAt_integral_jetOn (hs : IsOpen s)
    (h_smooth : ∀ᵐ t ∂μ, ContDiffOn ℝ ∞ (fun x ↦ F x t) s)
    (h_meas : ∀ k x, x ∈ s → AEStronglyMeasurable (jet F k x) μ)
    (h_dom : LocallyDominatedOn F μ s) (k : ℕ) {x : H} (hx : x ∈ s) :
    HasFDerivAt (fun y ↦ ∫ t, jet F k y t ∂μ)
      (∫ t, jet F (k + 1) x t ∂μ).curryLeft x := by
  let curry : (H [×(k + 1)]→L[ℝ] E) ≃ₗᵢ[ℝ] (H →L[ℝ] H [×k]→L[ℝ] E) :=
    continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ H) E
  obtain ⟨ε, hε, hεs, bound, hb, hbound⟩ := h_dom (k + 1) x hx
  have hm : AEStronglyMeasurable (fun t ↦ curry (jet F (k + 1) x t)) μ :=
    curry.continuous.comp_aestronglyMeasurable (h_meas (k + 1) x hx)
  have hd : ∀ᵐ t ∂μ, ∀ y ∈ ball x ε,
      HasFDerivAt (fun z ↦ jet F k z t) (curry (jet F (k + 1) y t)) y := by
    filter_upwards [h_smooth] with t ht
    intro y hy
    have hc : ContDiffAt ℝ ∞ (fun z ↦ F z t) y :=
      ht.contDiffAt (hs.mem_nhds (hεs hy))
    have horder : (1 : WithTop ℕ∞) + (k : WithTop ℕ∞) ≤ ∞ := by norm_num
    have hj : DifferentiableAt ℝ (iteratedFDeriv ℝ k (fun z ↦ F z t)) y :=
      (hc.iteratedFDeriv_right (m := 1) horder).differentiableAt (by norm_num)
    simpa only [jet, fderiv_iteratedFDeriv, Function.comp_apply] using hj.hasFDerivAt
  have hnorm : ∀ᵐ t ∂μ, ∀ y ∈ ball x ε, ‖curry (jet F (k + 1) y t)‖ ≤ bound t :=
    hbound.mono fun t ht y hy ↦ (curry.norm_map _).trans_le (ht y hy)
  have hm_near : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (jet F k y) μ :=
    Filter.mem_of_superset (hs.mem_nhds hx) fun y hy ↦ h_meas k y hy
  have hi := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds _ hε) hm_near
    (integrable_jetOn h_meas h_dom k hx) hm hnorm hb hd
  have hcomm : (∫ t, curry (jet F (k + 1) x t) ∂μ) =
      curry (∫ t, jet F (k + 1) x t ∂μ) := by
    simpa only [LinearIsometryEquiv.coe_toContinuousLinearEquiv] using
      (ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ) (μ := μ)
        (E := H [×(k + 1)]→L[ℝ] E) (F := H →L[ℝ] H [×k]→L[ℝ] E)
        (curry.toContinuousLinearEquiv) (fun t ↦ jet F (k + 1) x t))
  rwa [hcomm] at hi

/-- The Taylor coefficients of the integral are the integrals of the
parameter derivatives. -/
private theorem hasFTaylorSeriesUpToOn_integral (hs : IsOpen s)
    (h_smooth : ∀ᵐ t ∂μ, ContDiffOn ℝ ∞ (fun x ↦ F x t) s)
    (h_meas : ∀ k x, x ∈ s → AEStronglyMeasurable (jet F k x) μ)
    (h_dom : LocallyDominatedOn F μ s) :
    HasFTaylorSeriesUpToOn ∞ (fun x ↦ ∫ t, F x t ∂μ)
      (fun x k ↦ ∫ t, jet F k x t ∂μ) s := by
  constructor
  · intro x _
    calc
      (∫ t, jet F 0 x t ∂μ).curry0 = ∫ t, (jet F 0 x t).curry0 ∂μ :=
        ((continuousMultilinearCurryFin0 ℝ H E).toContinuousLinearEquiv.integral_comp_comm
          (fun t ↦ jet F 0 x t)).symm
      _ = ∫ t, F x t ∂μ := rfl
  · intro k _ x hx
    exact (hasFDerivAt_integral_jetOn hs h_smooth h_meas h_dom k hx).hasFDerivWithinAt
  · intro k _ x hx
    exact (hasFDerivAt_integral_jetOn hs h_smooth h_meas h_dom k hx).continuousAt.continuousWithinAt

/-- A locally dominated smooth integrand has a smooth integral on the open set `s`. -/
private theorem contDiffOn_integral (hs : IsOpen s)
    (h_smooth : ∀ᵐ t ∂μ, ContDiffOn ℝ ∞ (fun x ↦ F x t) s)
    (h_meas : ∀ k x, x ∈ s → AEStronglyMeasurable (jet F k x) μ)
    (h_dom : LocallyDominatedOn F μ s) :
    ContDiffOn ℝ ∞ (fun x ↦ ∫ t, F x t ∂μ) s :=
  (hasFTaylorSeriesUpToOn_integral hs h_smooth h_meas h_dom).contDiffOn

/-- On the open set `s`, derivatives of the integral are integrals of the derivatives. -/
private theorem iteratedFDeriv_integralOn (hs : IsOpen s)
    (h_smooth : ∀ᵐ t ∂μ, ContDiffOn ℝ ∞ (fun x ↦ F x t) s)
    (h_meas : ∀ k x, x ∈ s → AEStronglyMeasurable (jet F k x) μ)
    (h_dom : LocallyDominatedOn F μ s) (k : ℕ) {x : H} (hx : x ∈ s) :
    iteratedFDeriv ℝ k (fun y ↦ ∫ t, F y t ∂μ) x =
      ∫ t, iteratedFDeriv ℝ k (fun y ↦ F y t) x ∂μ := by
  rw [← iteratedFDerivWithin_of_isOpen k hs hx]
  have hp := hasFTaylorSeriesUpToOn_integral hs h_smooth h_meas h_dom
  exact (hp.eq_iteratedFDerivWithin_of_uniqueDiffOn
    (m := k) (WithTop.coe_le_coe.mpr le_top) hs.uniqueDiffOn hx).symm

end OpenDomain

/-- Local domination gives global smoothness by applying the open-domain result to `univ`. -/
theorem contDiff_integral
    (h_smooth : ∀ᵐ t ∂μ, ContDiff ℝ ∞ (fun x ↦ F x t))
    (h_meas : ∀ k x, AEStronglyMeasurable (jet F k x) μ)
    (h_dom : LocallyDominated F μ) :
    ContDiff ℝ ∞ (fun x ↦ ∫ t, F x t ∂μ) :=
  contDiffOn_univ.mp <| contDiffOn_integral isOpen_univ
    (h_smooth.mono fun _ ht ↦ ht.contDiffOn) (fun k x _ ↦ h_meas k x)
    (by simpa [LocallyDominatedOn, LocallyDominated] using h_dom)

/-- Derivatives of the integral are integrals of the derivatives, on the whole parameter space. -/
theorem iteratedFDeriv_integral
    (h_smooth : ∀ᵐ t ∂μ, ContDiff ℝ ∞ (fun x ↦ F x t))
    (h_meas : ∀ k x, AEStronglyMeasurable (jet F k x) μ)
    (h_dom : LocallyDominated F μ) (k : ℕ) (x : H) :
    iteratedFDeriv ℝ k (fun y ↦ ∫ t, F y t ∂μ) x =
      ∫ t, iteratedFDeriv ℝ k (fun y ↦ F y t) x ∂μ :=
  iteratedFDeriv_integralOn isOpen_univ
    (h_smooth.mono fun _ ht ↦ ht.contDiffOn) (fun k x _ ↦ h_meas k x)
    (by simpa [LocallyDominatedOn, LocallyDominated] using h_dom) k (mem_univ x)

section CompactInterval

variable [ProperSpace H] {F : H → ℝ → E} {s : Set H} {a b : ℝ}

/-- An interval integral is smooth in the parameter when every jet is jointly continuous on
`s × [a, b]`. On the compact interval, joint continuity of the jets supplies all local majorants;
properness is automatic for finite-dimensional parameter spaces. -/
theorem contDiffOn_intervalIntegral_of_continuous_jet (hs : IsOpen s) (hab : a ≤ b)
    (h_smooth : ∀ t ∈ Icc a b, ContDiffOn ℝ ∞ (fun x ↦ F x t) s)
    (h_jet : ∀ k, ContinuousOn (fun z : H × ℝ ↦ jet F k z.1 z.2) (s ×ˢ Icc a b)) :
    ContDiffOn ℝ ∞ (fun x ↦ ∫ t in a..b, F x t) s := by
  simp_rw [intervalIntegral.integral_of_le hab]
  apply contDiffOn_integral hs
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact h_smooth t ⟨ht.1.le, ht.2⟩
  · intro k x hx
    have hc : ContinuousOn (jet F k x) (Icc a b) :=
      (h_jet k).comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht ↦ ⟨hx, ht⟩)
    exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · intro k x hx
    obtain ⟨ε, hε, hεs⟩ := nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds hx)
    obtain ⟨C, hC⟩ := ((isCompact_closedBall x ε).prod isCompact_Icc).exists_bound_of_continuousOn
      ((h_jet k).mono (Set.prod_mono hεs Subset.rfl))
    refine ⟨ε, hε, ball_subset_closedBall.trans hεs, fun _ ↦ C, integrable_const C, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht y hy
    exact hC (y, t) ⟨ball_subset_closedBall hy, ht.1.le, ht.2⟩

end CompactInterval

section ScalarParameter

variable {F : ℝ → α → E}

/-- One-dimensional form of the same local domination condition, using
scalar iterated derivatives rather than multilinear maps. -/
@[expose] def LocallyDominatedDeriv (F : ℝ → α → E) (μ : Measure α) : Prop :=
  ∀ (k : ℕ) (x : ℝ), ∃ ε : ℝ, 0 < ε ∧ ∃ bound : α → ℝ,
    Integrable bound μ ∧ ∀ᵐ t ∂μ, ∀ y ∈ ball x ε,
      ‖iteratedDeriv k (fun z ↦ F z t) y‖ ≤ bound t

/-- Domination of the one-variable derivatives gives domination of the Fréchet jets. -/
private theorem LocallyDominatedDeriv.toLocallyDominated
    (h : LocallyDominatedDeriv F μ) : LocallyDominated F μ := by
  intro k x
  obtain ⟨ε, hε, bound, hb, hbound⟩ := h k x
  refine ⟨ε, hε, bound, hb, ?_⟩
  simpa only [jet, norm_iteratedFDeriv_eq_norm_iteratedDeriv] using hbound

/-- Measurability of the one-variable derivatives gives measurability of the Fréchet jets. -/
private theorem aestronglyMeasurable_jet_of_iteratedDeriv
    (h : ∀ k x, AEStronglyMeasurable
      (fun t ↦ iteratedDeriv k (fun y ↦ F y t) x) μ) :
    ∀ k x, AEStronglyMeasurable (jet F k x) μ := by
  intro k x
  change AEStronglyMeasurable (fun t ↦ iteratedFDeriv ℝ k (fun y ↦ F y t) x) μ
  simp_rw [iteratedFDeriv_eq_equiv_comp, Function.comp_apply]
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin k) E).continuous.comp_aestronglyMeasurable
    (h k x)

/-- The scalar-parameter interface can be applied directly to a restricted
Lebesgue measure, including `volume.restrict (Ioi 0)`. -/
theorem contDiff_integral_of_iteratedDeriv
    (h_smooth : ∀ᵐ t ∂μ, ContDiff ℝ ∞ (fun x ↦ F x t))
    (h_meas : ∀ k x, AEStronglyMeasurable
      (fun t ↦ iteratedDeriv k (fun y ↦ F y t) x) μ)
    (h_dom : LocallyDominatedDeriv F μ) :
    ContDiff ℝ ∞ (fun x ↦ ∫ t, F x t ∂μ) :=
  contDiff_integral h_smooth (aestronglyMeasurable_jet_of_iteratedDeriv h_meas)
    h_dom.toLocallyDominated

/-- For one real parameter, derivatives of the integral are integrals of the derivatives. -/
theorem iteratedDeriv_integral
    (h_smooth : ∀ᵐ t ∂μ, ContDiff ℝ ∞ (fun x ↦ F x t))
    (h_meas : ∀ k x, AEStronglyMeasurable
      (fun t ↦ iteratedDeriv k (fun y ↦ F y t) x) μ)
    (h_dom : LocallyDominatedDeriv F μ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun y ↦ ∫ t, F y t ∂μ) x =
      ∫ t, iteratedDeriv k (fun y ↦ F y t) x ∂μ := by
  have hm := aestronglyMeasurable_jet_of_iteratedDeriv h_meas
  have hd := h_dom.toLocallyDominated
  rw [iteratedDeriv_eq_iteratedFDeriv,
    iteratedFDeriv_integral h_smooth hm hd k x]
  exact ContinuousMultilinearMap.integral_apply
    (integrable_jetOn (s := univ) (fun k x _ ↦ hm k x)
      (by simpa [LocallyDominatedOn, LocallyDominated] using hd) k (mem_univ x)) _

end ScalarParameter

end NavierStokes.SmoothParameterIntegral
