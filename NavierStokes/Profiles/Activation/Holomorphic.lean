/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Axis.Coefficients.Holomorphic.Joint
public import NavierStokes.Profiles.Reference.JetBounds
public import NavierStokes.Profiles.Residual.Stress.Activation
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Algebra.Group.EvenFunction
import PDE.Analysis.Calculus.ParametricIntervalRegularity

/-!
# A common holomorphic parameter neighborhood through the first activation

Corollary B.6 asks that `E/√(2X)`, `U`, `V₀/X` and `Π` be smooth through the axis and analytic
in `η` on one complex neighborhood, across the first activation collar. Here every field of
the reference cutoff (B.22) and the activation (B.26) is extended to complex parameters by the
same radial integrals as in the real construction, and the class `Regular` of fields that are
jointly smooth and holomorphic in the parameter is closed under all the operations used.
Compactness and real positivity of `φ` give one tube on which `Re φ > 0`, so the logarithm is
defined.

## Main definitions

* `Regular`: fields jointly smooth in the radius and holomorphic in the parameter.
* `InitialTube`: the data of Corollary B.6 on one complex tube.

## Main results

* `InitialTube.signed_regular`: the signed-square pullbacks of the four fields are regular.
* `InitialTube.real_profiles`: on real parameters the complex fields are the real ones.
* `exists_initialTube`: Corollary B.6.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Corollary B.6, with the reference cutoff (B.22) and the activation (B.26).
-/

public section

noncomputable section

namespace NavierStokes.ActivationHolomorphic

open Set Filter Metric MeasureTheory Complex
open scoped Topology ContDiff


/-- A point `(X, z)` with real radius and complex parameter. -/
abbrev CPoint := ℝ × ℂ
/-- A complex-valued field of a real radius and a complex parameter. -/
abbrev CField := CPoint → ℂ

/-- The radial derivative `∂_X F(X, z)`. -/
def radial (F : CField) (p : CPoint) : ℂ := deriv (fun x ↦ F (x, p.2)) p.1

/-- Regularity on `S × Ω`: joint real smoothness, and holomorphy in the parameter `z ∈ Ω` for each
radius in `S`. -/
structure Regular (S : Set ℝ) (Ω : Set ℂ) (F : CField) : Prop where
  /-- Joint real smoothness on `S × Ω`. -/
  smooth : ContDiffOn ℝ ∞ F (S ×ˢ Ω)
  /-- Holomorphy of each radial slice on `Ω`. -/
  holomorphic : ∀ x ∈ S, DifferentiableOn ℂ (fun z ↦ F (x, z)) Ω

/-- Radial differentiation preserves holomorphy in the parameter: the difference quotients converge
locally uniformly in `z`. -/
private theorem radial_holomorphic {S : Set ℝ} {Ω : Set ℂ} (hS : IsOpen S) (hΩ : IsOpen Ω)
    {F : CField} (hF : ContDiffOn ℝ ∞ F (S ×ˢ Ω))
    (hhol : ∀ r ∈ S, DifferentiableOn ℂ (fun z ↦ F (r, z)) Ω)
    {r : ℝ} (hr : r ∈ S) : DifferentiableOn ℂ (fun z ↦ radial F (r, z)) Ω := by
  intro z hz
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hz)
  let σ := ε / 2
  have hσ : 0 < σ := by dsimp [σ]; linarith
  have hDisk : closedBall z σ ⊆ Ω :=
    (closedBall_subset_ball (by dsimp [σ]; linarith : σ < ε)).trans hεsub
  let V : ℝ → C(CauchyRestriction.Disk z σ, ℂ) :=
    CompactSmoothFamily.family (closedBall z σ) F
  have hV : ContDiffOn ℝ ∞ V S :=
    CompactSmoothFamily.contDiffOn_family_of_joint (closedBall z σ) S Ω
      hS hΩ hDisk F hF
  have hval (s : ℝ) (hs : s ∈ S) (w : CauchyRestriction.Disk z σ) : V s w = F (s, w) :=
    CompactSmoothFamily.family_apply_of_joint (closedBall z σ) hDisk F hF.continuousOn hs w
  have hd : HasDerivAt V (deriv V r) r :=
    (hV.contDiffAt (hS.mem_nhds hr)).differentiableAt (by simp) |>.hasDerivAt
  have hderiv (w : CauchyRestriction.Disk z σ) : deriv V r w = radial F (r, w) := by
    have he := (ContinuousMap.evalCLM ℝ w).hasFDerivAt.comp_hasDerivAt r hd
    have heq : (fun s ↦ V s w) =ᶠ[𝓝 r] (fun s ↦ F (s, w)) := by
      filter_upwards [hS.mem_nhds hr] with s hs
      exact hval s hs w
    exact (he.congr_of_eventuallyEq heq.symm).deriv.symm
  let Q : ℝ → ℂ → ℂ := fun t w ↦ t⁻¹ • (F (r + t, w) - F (r, w))
  have hnear : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), r + t ∈ S := by
    exact
      (continuousAt_const.fun_add continuousAt_id : ContinuousAt (fun t : ℝ ↦ r + t) 0).eventually
        (hS.mem_nhds (by simpa only [add_zero] using hr))
  have hlim : TendstoUniformlyOn Q (fun w ↦ radial F (r, w)) (𝓝[≠] (0 : ℝ)) (ball z σ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    have ht := Metric.tendsto_nhds.mp hd.tendsto_slope_zero δ hδ
    filter_upwards [ht, hnear.filter_mono nhdsWithin_le_nhds] with t ht htr
    intro w hw
    let w' : CauchyRestriction.Disk z σ := ⟨w, ball_subset_closedBall hw⟩
    have hb := (deriv V r - t⁻¹ • (V (r + t) - V r)).norm_coe_le_norm w'
    have hn : ‖radial F (r, w) - Q t w‖ ≤
        ‖deriv V r - t⁻¹ • (V (r + t) - V r)‖ := by
      simpa only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, hderiv,
        hval (r + t) htr, hval r hr, Q, w'] using hb
    rw [dist_eq_norm]
    apply hn.trans_lt
    simpa only [dist_eq_norm, norm_sub_rev] using ht
  have hQ : ∀ᶠ t in 𝓝[≠] (0 : ℝ), DifferentiableOn ℂ (Q t) (ball z σ) := by
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds] with t ht
    exact (((hhol (r + t) ht).sub (hhol r hr)).const_smul t⁻¹).mono
      (ball_subset_closedBall.trans hDisk)
  have hdiff := hlim.tendstoLocallyUniformlyOn.differentiableOn hQ isOpen_ball
  exact (hdiff.differentiableAt (Metric.ball_mem_nhds z hσ)).differentiableWithinAt

/-- Regularity is preserved by radial differentiation. -/
theorem Regular.radial {S : Set ℝ} {Ω : Set ℂ} {F : CField}
    (hF : Regular S Ω F) (hS : IsOpen S) (hΩ : IsOpen Ω) : Regular S Ω (radial F) := by
  refine ⟨fun p hp ↦ ?_, fun _ hr ↦ radial_holomorphic hS hΩ hF.smooth hF.holomorphic hr⟩
  have hG : ContDiffAt ℝ ∞ (fun w : CPoint × ℝ ↦ F (w.2, w.1.2)) (p, p.1) :=
    (hF.smooth.contDiffAt ((hS.prod hΩ).mem_nhds hp)).comp (p, p.1)
      (contDiffAt_snd.prodMk contDiffAt_fst.snd)
  exact ((hG.fderiv contDiffAt_fst (by simp)).clm_apply contDiffAt_const).contDiffWithinAt

/-- Regularity passes to smaller sets. -/
theorem Regular.mono {S S' : Set ℝ} {Ω Ω' : Set ℂ} {F : CField}
    (hF : Regular S Ω F) (hS : S' ⊆ S) (hΩ : Ω' ⊆ Ω) : Regular S' Ω' F :=
  ⟨hF.smooth.mono (Set.prod_mono hS hΩ), fun _ hx ↦ (hF.holomorphic _ (hS hx)).mono hΩ⟩

/-- Constant fields are regular. -/
private theorem regular_const (S : Set ℝ) (Ω : Set ℂ) (c : ℂ) : Regular S Ω (fun _ ↦ c) :=
  ⟨contDiffOn_const, fun _ _ ↦ differentiableOn_const c⟩

/-- Regular fields form an additive class. -/
theorem Regular.add {S : Set ℝ} {Ω : Set ℂ} {F G : CField}
    (hF : Regular S Ω F) (hG : Regular S Ω G) : Regular S Ω (fun p ↦ F p + G p) :=
  ⟨hF.smooth.add hG.smooth, fun x hx ↦ (hF.holomorphic x hx).add (hG.holomorphic x hx)⟩

/-- Products of regular fields are regular. -/
theorem Regular.mul {S : Set ℝ} {Ω : Set ℂ} {F G : CField}
    (hF : Regular S Ω F) (hG : Regular S Ω G) : Regular S Ω (fun p ↦ F p * G p) :=
  ⟨hF.smooth.mul hG.smooth, fun x hx ↦ (hF.holomorphic x hx).mul (hG.holomorphic x hx)⟩

/-- The complex exponential of a regular field is regular. -/
private theorem Regular.cexp {S : Set ℝ} {Ω : Set ℂ} {F : CField} (hF : Regular S Ω F) :
    Regular S Ω (fun p ↦ Complex.exp (F p)) :=
  ⟨((Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ).comp_contDiffOn hF.smooth,
    fun x hx ↦ (hF.holomorphic x hx).cexp⟩

/-- The principal logarithm of a regular field with values in the slit plane is regular. -/
private theorem Regular.clog {S : Set ℝ} {Ω : Set ℂ} {F : CField}
    (hF : Regular S Ω F) (hne : ∀ p ∈ S ×ˢ Ω, F p ∈ Complex.slitPlane) :
    Regular S Ω (fun p ↦ Complex.log (F p)) := by
  constructor
  · intro p hp
    exact ((Complex.contDiffAt_log (hne p hp)).restrict_scalars ℝ |>.comp_contDiffWithinAt p
      (hF.smooth p hp))
  · intro x hx z hz
    exact ((hF.holomorphic x hx z hz).clog (hne (x, z) ⟨hx, hz⟩))

/-- The axis trace `(X, z) ↦ G(0, z)` of a field regular on a set containing `0` is regular. -/
theorem Regular.axis {S S' : Set ℝ} {Ω : Set ℂ} {G : CField} (hG : Regular S Ω G) (h0 : 0 ∈ S) :
    Regular S' Ω (fun p ↦ G (0, p.2)) :=
  ⟨hG.smooth.comp (contDiff_const.prodMk contDiff_snd).contDiffOn (fun _ hp ↦ ⟨h0, hp.2⟩),
    fun _ _ ↦ hG.holomorphic 0 h0⟩

/-- A function of the parameter alone, holomorphic on `Ω`, is regular. -/
private theorem regular_parameter {S : Set ℝ} {Ω : Set ℂ} {g : ℂ → ℂ}
    (hg : AnalyticOnNhd ℂ g Ω) : Regular S Ω (fun p ↦ g p.2) :=
  ⟨(hg.contDiffOn_of_completeSpace.restrict_scalars ℝ).comp contDiffOn_snd (fun _ hp ↦ hp.2),
    fun _ _ ↦ hg.differentiableOn⟩

/-- A smooth real function of the radius alone is regular. -/
private theorem regular_radius {S : Set ℝ} {Ω : Set ℂ} {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g S) :
    Regular S Ω (fun p ↦ (g p.1 : ℂ)) :=
  ⟨Complex.ofRealCLM.contDiff.comp_contDiffOn (hg.comp contDiffOn_fst (fun _ hp ↦ hp.1)),
    fun x _ ↦ by norm_num⟩

/-- The unit segment `[0, 1]` as a compact space. -/
abbrev Segment := ↥(Icc (0 : ℝ) 1)

/-- The integral over `[0, 1]` as a continuous `ℂ`-linear functional on `C([0, 1], ℂ)`. -/
private noncomputable def segmentIntegral : C(Segment, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous {
    toFun f := ∫ t in (0 : ℝ)..1, IccExtend zero_le_one f t
    map_add' f g := intervalIntegral.integral_add
      ((continuous_IccExtend_iff (h := zero_le_one).mpr f.continuous).intervalIntegrable 0 1)
      ((continuous_IccExtend_iff (h := zero_le_one).mpr g.continuous).intervalIntegrable 0 1)
    map_smul' c f := intervalIntegral.integral_smul c (IccExtend zero_le_one f)
  } 1 fun f ↦ by
    change ‖∫ t in (0 : ℝ)..1, IccExtend zero_le_one f t‖ ≤ 1 * ‖f‖
    simpa only [sub_zero, abs_one, mul_one, one_mul] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
        (f := IccExtend zero_le_one f) (fun t _ ↦ f.norm_coe_le_norm (projIcc 0 1 zero_le_one t))

/-- `z ↦ ∫₀¹ G(z, t) dt` is holomorphic on `Ω` when `G` is smooth near `Ω × [0, 1]` and holomorphic
in `z`; nothing is assumed off the segment. -/
private theorem compact_integral_holomorphic {Ω : Set ℂ} (hΩ : IsOpen Ω) {G : ℂ × ℝ → ℂ}
    (hG : ∀ z ∈ Ω, ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ G (z, t))
    (hhol : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableOn ℂ (fun z ↦ G (z, t)) Ω) :
    DifferentiableOn ℂ (fun z ↦ ∫ t in (0 : ℝ)..1, G (z, t)) Ω := by
  let K : Set ℝ := Icc 0 1
  let D : ℂ × ℝ → ℂ →L[ℝ] ℂ := fun p ↦ fderiv ℝ (fun z ↦ G (z, p.2)) p.1
  have hGc : ContinuousOn G (Ω ×ˢ K) := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    exact (hG z hz t ht).continuousAt.continuousWithinAt
  have hDc : ContinuousOn D (Ω ×ˢ K) := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    have hdup : ContDiffAt ℝ ∞ (fun w : (ℂ × ℝ) × ℂ ↦ G (w.2, w.1.2)) ((z, t), z) :=
      (hG z hz t ht).comp ((z, t), z) (contDiffAt_snd.prodMk contDiffAt_fst.snd)
    have hD : ContDiffAt ℝ ∞ D (z, t) := hdup.fderiv contDiffAt_fst (by simp)
    exact hD.continuousAt.continuousWithinAt
  have hf : DifferentiableOn ℂ (CompactSmoothFamily.family K G) Ω := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply HolomorphicFamily.differentiableAt_of_evaluations (CompactSmoothFamily.family K G)
    · exact (CompactSmoothFamily.hasFDerivAt_family K hΩ G D hGc hDc
        (fun z hz t ↦ ((hG z hz t t.2).comp z
          (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp) |>.hasFDerivAt)
              hz).differentiableAt
    · intro t
      apply ((hhol t t.2).differentiableAt (hΩ.mem_nhds hz)).congr_of_eventuallyEq
      filter_upwards [hΩ.mem_nhds hz] with w hw
      exact CompactSmoothFamily.family_apply K G w
        (CompactSmoothFamily.slice_continuous hGc hw) t
  have hi := (segmentIntegral : C(Segment, ℂ) →L[ℂ] ℂ).differentiable.comp_differentiableOn hf
  apply hi.congr
  intro z hz
  change (∫ t in (0 : ℝ)..1, G (z, t)) = ∫ t in (0 : ℝ)..1,
    IccExtend zero_le_one (CompactSmoothFamily.family K G z) t
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ K := by simpa only [K, uIcc_of_le zero_le_one] using ht
  rw [IccExtend_of_mem zero_le_one _ ht']
  exact (CompactSmoothFamily.family_apply K G z
    (CompactSmoothFamily.slice_continuous hGc hz) ⟨t, ht'⟩).symm

/-- The radial average `∫₀¹ F(t X, z) dt`. -/
@[expose] def average (F : CField) (p : CPoint) : ℂ := ∫ t in (0 : ℝ)..1, F (t*p.1, p.2)
/-- The radial primitive `∫₀^X F(x, z) dx`. -/
def primitive (F : CField) (p : CPoint) : ℂ := ∫ x in (0 : ℝ)..p.1, F (x, p.2)

/-- The primitive is `X` times the radial average. -/
theorem primitive_eq_mul_average (F : CField) (p : CPoint) :
    primitive F p = (p.1 : ℂ) * average F p := by
  have he :=
      intervalIntegral.smul_integral_comp_mul_left (fun x ↦ F (x, p.2)) p.1 (a := 0) (b := 1)
  simpa only [primitive, average, mul_zero, mul_one, Complex.real_smul, mul_comm] using he.symm

/-- Radial averaging preserves regularity on star-shaped radial sets. -/
theorem Regular.average {S : Set ℝ} {Ω : Set ℂ} {F : CField}
    (hF : Regular S Ω F) (hS : IsOpen S) (hΩ : IsOpen Ω)
    (hscale : ∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, t * x ∈ S) : Regular S Ω (average F) := by
  constructor
  · refine contDiffOn_infty.mpr fun n p hp ↦ ?_
    refine (PDE.Calculus.contDiffAt_intervalAverage_of_joint n
      (fun q : CPoint × ℝ ↦ F (q.2*q.1.1, q.1.2)) (hS.prod hΩ) (fun q hq t ht ↦ ?_)
      hp).contDiffWithinAt
    have hb : ContDiffAt ℝ ∞ F (t*q.1, q.2) :=
      hF.smooth.contDiffAt ((hS.prod hΩ).mem_nhds ⟨hscale q.1 hq.1 t ht, hq.2⟩)
    exact (hb.comp (q, t) ((contDiffAt_snd.mul contDiffAt_fst.fst).prodMk
      contDiffAt_fst.snd)).of_le (by simp)
  · intro x hx
    unfold ActivationHolomorphic.average
    apply compact_integral_holomorphic (G := fun q : ℂ × ℝ ↦ F (q.2*x, q.1)) hΩ
    · intro z hz t ht
      have hb : ContDiffAt ℝ ∞ F (t*x, z) :=
        hF.smooth.contDiffAt ((hS.prod hΩ).mem_nhds ⟨hscale x hx t ht, hz⟩)
      exact hb.comp (z, t) ((contDiffAt_snd.mul contDiffAt_const).prodMk contDiffAt_fst)
    · intro t ht
      exact hF.holomorphic (t*x) (hscale x hx t ht)

/-- Radial integration from the axis preserves regularity on star-shaped radial sets. -/
theorem Regular.primitive {S : Set ℝ} {Ω : Set ℂ} {F : CField}
    (hF : Regular S Ω F) (hS : IsOpen S) (hΩ : IsOpen Ω)
    (hscale : ∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, t * x ∈ S) : Regular S Ω (primitive F) := by
  have hb :=
      (regular_radius (Ω := Ω) (contDiffOn_id : ContDiffOn ℝ ∞ id S)).mul (hF.average hS hΩ hscale)
  have he : ActivationHolomorphic.primitive F =
      (fun p ↦ (p.1 : ℂ) * ActivationHolomorphic.average F p) :=
          funext (primitive_eq_mul_average F)
  rw [he]
  exact hb

/-- The radial derivative is a derivative. -/
theorem radial_hasDerivAt {S : Set ℝ} {Ω : Set ℂ} {F : CField}
    (hS : IsOpen S) (hΩ : IsOpen Ω) (hF : ContDiffOn ℝ ∞ F (S ×ˢ Ω))
    {p : CPoint} (hp : p ∈ S ×ˢ Ω) :
    HasDerivAt (fun x ↦ F (x, p.2)) (radial F p) p.1 :=
  (((hF.contDiffAt ((hS.prod hΩ).mem_nhds hp)).comp p.1
    (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)).hasDerivAt

/-- Radial slices of a smooth field are continuous. -/
private theorem slice_continuous {Ω : Set ℂ} {F : CField} (hΩ : IsOpen Ω)
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ Ω)) {z : ℂ} (hz : z ∈ Ω) :
    Continuous (fun x ↦ F (x, z)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  exact ((hF.contDiffAt ((isOpen_univ.prod hΩ).mem_nhds ⟨mem_univ _, hz⟩)).comp x
    (contDiffAt_id.prodMk contDiffAt_const)).continuousAt

/-- The reference slope `(1 - σ((y - δ)/δ)) ∂_y G` of (B.22), extended to complex parameters. -/
def dampedSlope (δ : ℝ) (G : CField) (p : CPoint) : ℂ :=
  (ReferencePath.slopeCutoff δ p.1 : ℂ) * radial G p

/-- The complex reference continuation of (B.22): `G(0, z) + ∫₀^y` of the damped slope. -/
def continuation (δ : ℝ) (G : CField) (p : CPoint) : ℂ :=
  G (0, p.2) + primitive (dampedSlope δ G) p

/-- The damped slope is regular for every `y`, since the cutoff vanishes before `G` leaves its
domain. -/
private theorem regular_dampedSlope {T δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < T)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {G : CField} (hG : Regular (Iio T) Ω G) :
    Regular univ Ω (dampedSlope δ G) := by
  have hD := hG.radial isOpen_Iio hΩ
  constructor
  · intro p hp
    by_cases ht : p.1 < T
    · exact (((Complex.ofRealCLM.contDiff.comp (ReferencePath.slopeCutoff_smooth δ)).comp
        contDiff_fst).contDiffAt.mul
          (hD.smooth.contDiffAt ((isOpen_Iio.prod hΩ).mem_nhds ⟨ht, hp.2⟩))).contDiffWithinAt
    · have hfar : 2*δ < p.1 := hδT.trans_le (le_of_not_gt ht)
      have heq : dampedSlope δ G =ᶠ[𝓝 p] (fun _ ↦ 0) := by
        filter_upwards [continuousAt_fst.eventually (Ioi_mem_nhds hfar)] with q hq
        simp only [dampedSlope, ReferencePath.slopeCutoff_zero hδ hq.le, Complex.ofReal_zero,
            zero_mul]
      exact (contDiffAt_const.congr_of_eventuallyEq heq).contDiffWithinAt
  · intro x _
    by_cases ht : x < T
    · change DifferentiableOn ℂ (fun z ↦ (ReferencePath.slopeCutoff δ x : ℂ) * radial G (x, z)) Ω
      exact (differentiableOn_const _).mul (hD.holomorphic x ht)
    · have hzero : (fun z ↦ dampedSlope δ G (x, z)) = (fun _ ↦ 0) := by
        funext z
        simp [dampedSlope, ReferencePath.slopeCutoff_zero hδ (hδT.le.trans (le_of_not_gt ht))]
      rw [hzero]
      exact differentiableOn_const _

/-- The complex reference continuation is regular. -/
private theorem regular_continuation {T δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < T)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {G : CField} (hG : Regular (Iio T) Ω G) :
    Regular univ Ω (continuation δ G) := by
  have hT : 0 < T := by linarith
  exact (hG.axis (show (0 : ℝ) ∈ Iio T from hT)).add
    ((regular_dampedSlope hδ hδT hΩ hG).primitive isOpen_univ hΩ (by intros; trivial))

/-- Before the cutoff, the reference continuation is the original field. -/
private theorem continuation_eq_initial {T δ : ℝ} (_ : 0 < T) (hδ : 0 < δ) (hδT : 2 * δ < T)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {G : CField} (hG : Regular (Iio T) Ω G)
    {p : CPoint} (hp : p.2 ∈ Ω) (hx : p.1 ≤ δ) : continuation δ G p = G p := by
  have hd : ∀ t ∈ uIcc 0 p.1,
      HasDerivAt (fun x ↦ G (x, p.2)) (dampedSlope δ G (t, p.2)) t := by
    intro t ht
    have htδ : t ≤ δ := (mem_uIcc.mp ht).elim (fun h ↦ h.2.trans hx) (fun h ↦ h.2.trans hδ.le)
    have htT : t < T := by linarith
    simpa only [dampedSlope, ReferencePath.slopeCutoff_one hδ htδ, Complex.ofReal_one, one_mul]
        using
      radial_hasDerivAt isOpen_Iio hΩ hG.smooth (p := (t, p.2)) ⟨htT, hp⟩
  have hc := slice_continuous hΩ (regular_dampedSlope hδ hδT hΩ hG).smooth hp
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 p.1)
  change G (0, p.2) + _ = _
  rw [show primitive (dampedSlope δ G) p = G p-G (0, p.2) from hi]
  ring

/-- The complex activation field of (B.26): `G(0, z) + ∫₀^y κ(t) ∂_y G`, with `κ = 1 - eₐ`. -/
def controlled (T κ : ℝ) (G : CField) (p : CPoint) : ℂ :=
  G (0, p.2) + primitive (fun q ↦ (StressActivation.damping T κ q.1 : ℂ) * radial G q) p

/-- The complex activation field is regular. -/
private theorem regular_controlled (T κ : ℝ) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {G : CField} (hG : Regular univ Ω G) : Regular univ Ω (controlled T κ G) := by
  have hD := (regular_radius (StressActivation.damping_smooth T κ).contDiffOn).mul
    (hG.radial isOpen_univ hΩ)
  exact (hG.axis (mem_univ _)).add (hD.primitive isOpen_univ hΩ (by intros; trivial))

/-- At `y ≤ 0` the activation field is the original field. -/
private theorem controlled_eq_initial {T : ℝ} (hT : 0 < T) (κ : ℝ) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {G : CField} (hG : Regular univ Ω G) {p : CPoint} (hp : p.2 ∈ Ω) (hx : p.1 ≤ 0) :
    controlled T κ G p = G p := by
  have hd : ∀ t ∈ uIcc 0 p.1, HasDerivAt (fun x ↦ G (x, p.2))
      ((StressActivation.damping T κ t : ℂ) * radial G (t, p.2)) t := by
    intro t ht
    have ht0 : t ≤ 0 := (show t ∈ Icc p.1 0 by simpa only [uIcc_of_ge hx] using ht).2
    simpa only [StressActivation.damping, StressActivation.activation_zero hT κ ht0, sub_zero,
      Complex.ofReal_one, one_mul] using
      radial_hasDerivAt isOpen_univ hΩ hG.smooth (p := (t, p.2)) ⟨trivial, hp⟩
  have hD := (regular_radius (StressActivation.damping_smooth T κ).contDiffOn).mul
    (hG.radial isOpen_univ hΩ)
  have hc := slice_continuous hΩ hD.smooth hp
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 p.1)
  change G (0, p.2) + _ = _
  unfold primitive
  rw [hi]
  ring

/-- On real parameters, the radial derivative of a complex extension is that of the real field. -/
private theorem radial_ofReal {S : Set ℝ} (hS : IsOpen S) {G : CField} {g : ProfileHistories.Field}
    {x η : ℝ} (hx : x ∈ S) (hg : ContDiffAt ℝ ∞ g (x, η))
    (heq : ∀ y ∈ S, G (y, (η : ℂ)) = (g (y, η) : ℂ)) :
    radial G (x, (η : ℂ)) = (ProfileHistories.radialPartial g (x, η) : ℂ) := by
  have he : (fun y ↦ G (y, (η : ℂ))) =ᶠ[𝓝 x] (fun y ↦ (g (y, η) : ℂ)) := by
    filter_upwards [hS.mem_nhds hx] with y hy
    exact heq y hy
  exact he.deriv_eq.trans (ReferenceJetBounds.radial_deriv hg).ofReal_comp.deriv

/-- On real parameters, the complex reference continuation extends the real one. -/
private theorem continuation_ofReal {T δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < T)
    {J : Set ℝ} (hJ : IsOpen J) {G : CField} {g : ProfileHistories.Field}
    (hg : ContDiffOn ℝ ∞ g (Iio T ×ˢ J))
    (heq : ∀ x < T, ∀ η ∈ J, G (x, (η : ℂ)) = (g (x, η) : ℂ))
    (x : ℝ) {η : ℝ} (hη : η ∈ J) :
    continuation δ G (x, (η : ℂ)) = (ReferencePath.continuation δ g (x, η) : ℂ) := by
  have hT : 0 < T := by linarith
  have hD (y : ℝ) : dampedSlope δ G (y, (η : ℂ)) = (ReferencePath.dampedSlope δ g (y, η) : ℂ) := by
    by_cases hy : y < T
    · have hd := radial_ofReal isOpen_Iio hy
        (hg.contDiffAt ((isOpen_Iio.prod hJ).mem_nhds ⟨hy, hη⟩)) (fun z hz ↦ heq z hz η hη)
      simp only [dampedSlope, ReferencePath.dampedSlope, hd, Complex.ofReal_mul]
    · have hz := ReferencePath.slopeCutoff_zero hδ (hδT.le.trans (le_of_not_gt hy))
      simp only [dampedSlope, ReferencePath.dampedSlope, hz, Complex.ofReal_zero, zero_mul]
  simp only [continuation, ReferencePath.continuation, primitive, ProfileHistories.primitive,
      Complex.ofReal_add]
  rw [heq 0 hT η hη]
  congr 1
  calc
    _ = ∫ y in (0 : ℝ)..x, (ReferencePath.dampedSlope δ g (y, η) : ℂ) :=
      intervalIntegral.integral_congr (fun y _ ↦ hD y)
    _ = _ := intervalIntegral.integral_ofReal

/-- On real parameters, the complex activation field extends the real one. -/
private theorem controlled_ofReal (T κ : ℝ) {J : Set ℝ} (hJ : IsOpen J)
    {G : CField} {g : ProfileHistories.Field} (hg : ContDiffOn ℝ ∞ g (univ ×ˢ J))
    (heq : ∀ x η : ℝ, η ∈ J → G (x, (η : ℂ)) = (g (x, η) : ℂ))
    (x : ℝ) {η : ℝ} (hη : η ∈ J) :
    controlled T κ G (x, (η : ℂ)) = (StressActivation.controlled T κ g (x, η) : ℂ) := by
  have hD (y : ℝ) : radial G (y, (η : ℂ)) = (ProfileHistories.radialPartial g (y, η) : ℂ) :=
    radial_ofReal isOpen_univ (mem_univ _)
      (hg.contDiffAt ((isOpen_univ.prod hJ).mem_nhds ⟨mem_univ _, hη⟩)) (fun z _ ↦ heq z η hη)
  simp only [controlled, StressActivation.controlled, primitive, ProfileHistories.primitive,
      Complex.ofReal_add]
  rw [heq 0 η hη]
  congr 1
  calc
    _ = ∫ y in (0 : ℝ)..x,
        ((StressActivation.damping T κ y * ProfileHistories.radialPartial g (y, η) : ℝ) : ℂ) := by
      cas
    _ = _ := intervalIntegral.integral_ofReal

/-- The logarithmic chart `(X, z) ↦ (log(X / X₀), z)`. -/
def logPoint (N : ReferencePath.Input) (p : CPoint) : CPoint := (N.logTime p.1, p.2)
/-- The inverse chart `(y, z) ↦ (X₀ e^y, z)`. -/
def expPoint (N : ReferencePath.Input) (p : CPoint) : CPoint := (N.endpoint*Real.exp p.1, p.2)

/-- The logarithmic chart is smooth at positive radius. -/
private theorem logPoint_smoothAt (N : ReferencePath.Input) {p : CPoint} (hp : 0 < p.1) :
    ContDiffAt ℝ ∞ (logPoint N) p := by
  have hd : ContDiffAt ℝ ∞ (fun q : CPoint ↦ q.1 / N.endpoint) p :=
    contDiffAt_fst.div_const _
  exact (hd.log (div_pos hp N.endpoint_pos).ne').prodMk contDiffAt_snd

/-- The inverse chart is smooth. -/
private theorem expPoint_smooth (N : ReferencePath.Input) : ContDiff ℝ ∞ (expPoint N) :=
  (contDiff_const.mul contDiff_fst.exp).prodMk contDiff_snd

/-- The inverse chart undoes the logarithmic chart at positive radius. -/
private theorem expPoint_logPoint (N : ReferencePath.Input) {p : CPoint} (hp : 0 < p.1) :
    expPoint N (logPoint N p) = p := by
  apply Prod.ext
  · change N.endpoint * Real.exp (Real.log (p.1/N.endpoint)) = p.1
    rw [Real.exp_log (div_pos hp N.endpoint_pos), mul_div_cancel₀ _ N.endpoint_pos.ne']
  · rfl

/-- The field `F` for `X ≤ X₀`, joined to `G` read through the logarithmic chart beyond `X₀`. -/
@[expose] def attach (N : ReferencePath.Input) (F G : CField) (p : CPoint) : ℂ :=
  if p.1 ≤ N.endpoint then F p else G (logPoint N p)

/-- Where `G` extends `F` on `(0, X₀]`, the joined field is `G` in the logarithmic chart at every
positive radius. -/
private theorem attach_logPoint (N : ReferencePath.Input) {F G : CField} {Ω : Set ℂ}
    (heq : ∀ p : CPoint, 0 < p.1 → p.1 ≤ N.endpoint → p.2 ∈ Ω → G (logPoint N p) = F p)
    {p : CPoint} (hp : 0 < p.1) (hz : p.2 ∈ Ω) : attach N F G p = G (logPoint N p) := by
  by_cases hx : p.1 ≤ N.endpoint
  · exact (ite_eq_left hx).trans (heq p hp hx hz).symm
  · exact ite_eq_right hx

/-- The joined field is regular through `X₀` when `G` extends `F` on `(0, X₀]`. -/
private theorem regular_attach (N : ReferencePath.Input) {R : ℝ} (hR : 0 < R) (hXR : N.endpoint < R)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {F G : CField}
    (hF : Regular (Ioo (-R) R) Ω F) (hG : Regular univ Ω G)
    (heq : ∀ p : CPoint, 0 < p.1 → p.1 ≤ N.endpoint → p.2 ∈ Ω → G (logPoint N p) = F p) :
    Regular (Ioi (-R)) Ω (attach N F G) := by
  constructor
  · intro p hp
    by_cases hx : 0 < p.1
    · have hb : ContDiffAt ℝ ∞ G (logPoint N p) :=
        hG.smooth.contDiffAt ((isOpen_univ.prod hΩ).mem_nhds ⟨mem_univ _, hp.2⟩)
      have hs := hb.comp p (logPoint_smoothAt N hx)
      have hlocal : attach N F G =ᶠ[𝓝 p] (fun q ↦ G (logPoint N q)) := by
        filter_upwards [continuousAt_fst.eventually (Ioi_mem_nhds hx),
          continuousAt_snd.eventually (hΩ.mem_nhds hp.2)] with q hq hz
        exact attach_logPoint N heq hq hz
      exact (hs.congr_of_eventuallyEq hlocal).contDiffWithinAt
    · have hbefore : p.1 < N.endpoint := (le_of_not_gt hx).trans_lt N.endpoint_pos
      have hFp : ContDiffAt ℝ ∞ F p := hF.smooth.contDiffAt ((isOpen_Ioo.prod hΩ).mem_nhds
        ⟨⟨hp.1, lt_of_le_of_lt (le_of_not_gt hx) hR⟩, hp.2⟩)
      have hlocal : attach N F G =ᶠ[𝓝 p] F := by
        filter_upwards [continuousAt_fst.eventually (Iio_mem_nhds hbefore)] with q hq
        exact ite_eq_left hq.le
      exact (hFp.congr_of_eventuallyEq hlocal).contDiffWithinAt
  · intro x hx
    by_cases hxe : x ≤ N.endpoint
    · have hf := hF.holomorphic x ⟨hx, hxe.trans_lt hXR⟩
      simpa only [attach, ite_eq_left hxe] using hf
    · have hg := hG.holomorphic (N.logTime x) (mem_univ _)
      simpa only [attach, ite_eq_right hxe, logPoint] using hg

/-- The reference cutoff (B.22) followed by the activation (B.26) keeps a field regular up to the
ramp limit regular, and leaves it unchanged at `y ≤ 0`. -/
private theorem regular_activated {Ω : Set ℂ} (hΩ : IsOpen Ω) {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hδT : 2 * δ < ReferencePath.rampLimit) (κ : ℝ) {L : CField}
    (hL : Regular (Iio ReferencePath.rampLimit) Ω L) :
    Regular univ Ω (controlled T κ (continuation δ L)) ∧
      ∀ p : CPoint, p.2 ∈ Ω → p.1 ≤ 0 → controlled T κ (continuation δ L) p = L p := by
  have hc := regular_continuation hδ hδT hΩ hL
  exact ⟨regular_controlled T κ hΩ hc, fun p hp ht ↦ (controlled_eq_initial hT κ hΩ hc hp ht).trans
    (continuation_eq_initial ReferencePath.rampLimit_pos hδ hδT hΩ hL hp (ht.trans hδ.le))⟩

/-- On real parameters, the complex cutoff and activation of `L` are the real ones of `l`. -/
private theorem activated_ofReal {δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < ReferencePath.rampLimit)
    {L : CField} {l : ProfileHistories.Field}
    (hl : ContDiffOn ℝ ∞ l (Iio ReferencePath.rampLimit ×ˢ ReferencePath.parameterInterval))
    (heq : ∀ x < ReferencePath.rampLimit, ∀ η ∈ ReferencePath.parameterInterval,
      L (x, (η : ℂ)) = (l (x, η) : ℂ))
    (T κ x : ℝ) {η : ℝ} (hη : η ∈ ReferencePath.parameterInterval) :
    controlled T κ (continuation δ L) (x, (η : ℂ)) =
      (StressActivation.controlled T κ (ReferencePath.continuation δ l) (x, η) : ℂ) :=
  controlled_ofReal T κ ReferencePath.parameterInterval_open
    (ReferencePath.continuation_smooth ReferencePath.rampLimit_pos hδ hδT
      ReferencePath.parameterInterval_open hl)
    (fun x _ hη ↦ continuation_ofReal hδ hδT
      ReferencePath.parameterInterval_open hl heq x hη) x hη

/-- A complex extension of the natural axis fields on `(-R, R) × Ω`, with `Re φ > 0` along the
reference path, so the logarithm is defined. -/
structure NaturalExtension (N : ReferencePath.Input) (Ω : Set ℂ) (R : ℝ) where
  /-- The radial half-width is positive. -/
  radius_pos : 0 < R
  /-- The analytic endpoint lies inside the radial interval. -/
  endpoint_lt : N.endpoint < R
  /-- The complex amplitude. -/
  f : CField
  /-- The complex axial velocity. -/
  U : CField
  /-- The complex amplitude is regular. -/
  f_regular : Regular (Ioo (-R) R) Ω f
  /-- The complex axial velocity is regular. -/
  U_regular : Regular (Ioo (-R) R) Ω U
  /-- The complex amplitude extends the real one. -/
  f_real : ∀ x η : ℝ, f (x, (η : ℂ)) = (N.f (x, η) : ℂ)
  /-- The complex axial velocity extends the real one. -/
  U_real : ∀ x η : ℝ, U (x, (η : ℂ)) = (N.U (x, η) : ℂ)
  /-- The reference path stays inside the radial interval. -/
  exp_mem : ∀ t < ReferencePath.rampLimit, N.endpoint*Real.exp t ∈ Ioo (-R) R
  /-- `Re φ > 0` along the reference path. -/
  right_half : ∀ t < ReferencePath.rampLimit, ∀ z ∈ Ω, 0 < (f (N.endpoint*Real.exp t, z)).re

namespace NaturalExtension

variable {N : ReferencePath.Input} {Ω : Set ℂ} {R : ℝ} (E : NaturalExtension N Ω R)

/-- The complex `log φ` in the logarithmic chart. -/
def logF : CField := fun p ↦ Complex.log (E.f (expPoint N p))
/-- The complex `U` in the logarithmic chart. -/
def logU : CField := fun p ↦ E.U (expPoint N p)

/-- The complex log amplitude is regular up to the ramp limit. -/
private theorem logF_regular : Regular (Iio ReferencePath.rampLimit) Ω E.logF :=
  Regular.clog (F := fun p ↦ E.f (expPoint N p))
    ⟨E.f_regular.smooth.comp (expPoint_smooth N).contDiffOn
        (fun p hp ↦ ⟨E.exp_mem p.1 hp.1, hp.2⟩),
      fun t ht ↦ E.f_regular.holomorphic _ (E.exp_mem t ht)⟩
    (fun p hp ↦ Or.inl (E.right_half p.1 hp.1 p.2 hp.2))

/-- The complex axial velocity is regular up to the ramp limit. -/
private theorem logU_regular : Regular (Iio ReferencePath.rampLimit) Ω E.logU :=
  ⟨E.U_regular.smooth.comp (expPoint_smooth N).contDiffOn (fun p hp ↦ ⟨E.exp_mem p.1 hp.1, hp.2⟩),
    fun t ht ↦ E.U_regular.holomorphic _ (E.exp_mem t ht)⟩

/-- On real parameters, the complex log amplitude is the real one. -/
private theorem logF_real {t η : ℝ} (ht : t < ReferencePath.rampLimit)
    (hη : η ∈ ReferencePath.parameterInterval) :
    E.logF (t, (η : ℂ)) = (N.logF (t, η) : ℂ) := by
  change Complex.log (E.f (N.endpoint*Real.exp t, (η : ℂ))) = _
  rw [E.f_real]
  exact (Complex.ofReal_log (N.fromLog_f_pos (p := (t, η)) ⟨ht, hη⟩).le).symm

/-- The complex activated amplitude `exp(log φ)` of (B.26), joined to the natural amplitude at `X₀`.
-/
@[expose] def actF (T κ δ : ℝ) : CField :=
  attach N E.f (fun p ↦ Complex.exp (controlled T κ (continuation δ E.logF) p))
/-- The complex activated axial velocity of (B.26), joined to the natural one at `X₀`. -/
@[expose] def actU (T κ δ : ℝ) : CField := attach N E.U (controlled T κ (continuation δ E.logU))

/-- The complex activated amplitude is regular through `X₀`. -/
private theorem actF_regular (hΩ : IsOpen Ω) {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hδT : 2 * δ < ReferencePath.rampLimit) (κ : ℝ) : Regular (Ioi (-R)) Ω (E.actF T κ δ) := by
  obtain ⟨hG, hinit⟩ := regular_activated hΩ hT hδ hδT κ E.logF_regular
  apply regular_attach N E.radius_pos E.endpoint_lt hΩ E.f_regular hG.cexp
  intro p hp hxe hz
  have ht : N.logTime p.1 ≤ 0 :=
      (N.logTime_le_iff hp).2 (by simpa only [Real.exp_zero, mul_one] using hxe)
  rw [hinit (logPoint N p) hz ht]
  change Complex.exp (Complex.log (E.f (expPoint N (logPoint N p)))) = E.f p
  rw [expPoint_logPoint N hp]
  apply Complex.exp_log
  have hpos := E.right_half (N.logTime p.1) (ht.trans_lt ReferencePath.rampLimit_pos) p.2 hz
  rw [show (N.endpoint*Real.exp (N.logTime p.1), p.2) = p from expPoint_logPoint N hp] at hpos
  intro hn
  simp only [hn, Complex.zero_re, lt_self_iff_false] at hpos

/-- The complex activated axial velocity is regular through `X₀`. -/
private theorem actU_regular (hΩ : IsOpen Ω) {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hδT : 2 * δ < ReferencePath.rampLimit) (κ : ℝ) : Regular (Ioi (-R)) Ω (E.actU T κ δ) := by
  obtain ⟨hG, hinit⟩ := regular_activated hΩ hT hδ hδT κ E.logU_regular
  apply regular_attach N E.radius_pos E.endpoint_lt hΩ E.U_regular hG
  intro p hp hxe hz
  have ht : N.logTime p.1 ≤ 0 :=
      (N.logTime_le_iff hp).2 (by simpa only [Real.exp_zero, mul_one] using hxe)
  rw [hinit (logPoint N p) hz ht]
  change E.U (expPoint N (logPoint N p)) = E.U p
  rw [expPoint_logPoint N hp]

/-- On real parameters, the complex activated amplitude is the real one. -/
private theorem actF_real {δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < ReferencePath.rampLimit)
    (T κ x : ℝ) {η : ℝ} (hη : η ∈ ReferencePath.parameterInterval) :
    E.actF T κ δ (x, (η : ℂ)) = (StressActivation.FromReference.f N T κ δ (x, η) : ℂ) := by
  by_cases hx : x ≤ N.endpoint
  · simp only [actF, attach, ite_eq_left hx, StressActivation.FromReference.f,
      ReferencePath.Input.refF, E.f_real]
  · simp only [actF, attach, ite_eq_right hx, StressActivation.FromReference.f, logPoint,
      StressActivation.activatedAngular, StressActivation.FromReference.refLog]
    rw [activated_ofReal hδ hδT N.logF_smooth (fun _ ht _ hη ↦ E.logF_real ht hη) T κ _ hη,
      Complex.ofReal_exp]

/-- On real parameters, the complex activated axial velocity is the real one. -/
private theorem actU_real {δ : ℝ} (hδ : 0 < δ) (hδT : 2 * δ < ReferencePath.rampLimit)
    (T κ x : ℝ) {η : ℝ} (hη : η ∈ ReferencePath.parameterInterval) :
    E.actU T κ δ (x, (η : ℂ)) = (StressActivation.FromReference.U N T κ δ (x, η) : ℂ) := by
  by_cases hx : x ≤ N.endpoint
  · simp only [actU, attach, ite_eq_left hx, StressActivation.FromReference.U,
      ReferencePath.Input.refU, E.U_real]
  · simp only [actU, attach, ite_eq_right hx, StressActivation.FromReference.U, logPoint,
      StressActivation.FromReference.refAxial]
    exact activated_ofReal hδ hδT N.logU_smooth (fun _ _ _ _ ↦ E.U_real _ _) T κ _ hη

end NaturalExtension

open NaturalAxisCoefficients NaturalEntrance

/-- The parameter window `[-21/20, 21/20]`, slightly larger than `[-1, 1]`. -/
def parameterWindow : AxisCoefficientSpace.Window where
  left := -21/20
  right := 21/20
  nondegenerate := by norm_num

/-- The parameter window lies in the coefficient window and in the parameter interval. -/
private theorem parameterWindow_subset {η : ℝ} (hη : η ∈ parameterWindow.interval) :
    η ∈ window.interval ∧ η ∈ ReferencePath.parameterInterval := by
  change -21/20 ≤ η ∧ η ≤ 21/20 at hη
  change (-11/10 ≤ η ∧ η ≤ 11/10) ∧ (-11/10 < η ∧ η < 11/10)
  constructor <;> constructor <;> linarith [hη.1, hη.2]

/-- Parameter tubes are open. -/
private theorem parameterTube_open (J : AxisCoefficientSpace.Window) (δ : ℝ) :
    IsOpen (AxisHolomorphic.parameterTube J δ) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨η, hη, hz⟩
  apply Filter.mem_of_superset (isOpen_ball.mem_nhds hz)
  intro w hw
  exact ⟨η, hη, hw⟩

section NaturalConstruction

variable {h j σ Λ C : ℝ} {P0 : ℝ → ℝ} {d : AnalyticInputs h j σ P0}
variable (F : CoefficientProfile d Λ C)

/-- The complex natural amplitude `C⁻¹ e^{Λ ϑ(z)} Φ(Λ X, z)`. -/
def naturalF (p : CPoint) : ℂ :=
  (Complex.exp ((Λ : ℂ) * axisPhase h j σ p.2) / (C : ℂ)) *
    AxisHolomorphic.complexProfile window d.coefficients.epsilon F.coefficients.1 0 (Λ*p.1) p.2

/-- The complex natural axial velocity `U_*(z) + Λ⁻¹ Ψ(Λ X, z)`. -/
def naturalU (p : CPoint) : ℂ :=
  complexU j p.2 + (1/(Λ : ℂ)) *
    AxisHolomorphic.complexProfile window d.coefficients.epsilon F.coefficients.2 0 (Λ*p.1) p.2

/-- On real parameters, the complex natural amplitude is the real one. -/
private theorem naturalF_real (x η : ℝ) : naturalF F (x, (η : ℂ)) = (F.family.f (x, η) : ℂ) := by
  rw [F.f_eq]
  simp only [naturalF, axisPhase_ofReal, AxisHolomorphic.complexProfile_zero_ofReal]
  change _ = ((realAmplitude h j σ Λ C η *
    AxisEvaluation.profile window d.coefficients.epsilon F.coefficients.1 (Λ*x, η) : ℝ) : ℂ)
  simp only [realAmplitude, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_exp]

/-- On real parameters, the complex natural axial velocity is the real one. -/
private theorem naturalU_real (x η : ℝ) : naturalU F (x, (η : ℂ)) = (F.family.U (x, η) : ℂ) := by
  rw [F.U_eq]
  simp only [naturalU, AxisHolomorphic.complexProfile_zero_ofReal]
  change _ = ((NaturalAxisData.U j η + (1/Λ) *
    AxisEvaluation.profile window d.coefficients.epsilon F.coefficients.2 (Λ*x, η) : ℝ) : ℂ)
  simp only [complexU, NaturalAxisData.U, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]

/-- `|X| < 5/Λ` gives `|Λ X| < 5`. -/
private theorem scaled_radius_mem (hΛ : 0 < Λ) {x : ℝ} (hx : x ∈ Ioo (-(5 / Λ)) (5 / Λ)) :
    Λ*x ∈ Ioo (-5 : ℝ) 5 := by
  have h1 := mul_lt_mul_of_pos_left hx.1 hΛ
  have h2 := mul_lt_mul_of_pos_left hx.2 hΛ
  simp only [mul_neg, mul_div_cancel₀ 5 hΛ.ne'] at h1 h2
  exact ⟨h1, h2⟩

/-- The complex coefficient profile is regular on `(-5/Λ, 5/Λ) × Ω`. -/
private theorem coefficient_regular (hΛ : 0 < Λ) {Ω : Set ℂ}
    (hΩ : Ω ⊆ AxisHolomorphic.parameterStrip window (d.coefficients.epsilon * (1 - (1 / 2 : ℝ))))
    (A : AxisCoefficientSpace.AxisSpace window d.coefficients.epsilon) :
    Regular (Ioo (-(5/Λ)) (5/Λ)) Ω
      (fun p ↦ AxisHolomorphic.complexProfile window d.coefficients.epsilon A 0 (Λ*p.1) p.2) := by
  constructor
  · have hb : ContDiffOn ℝ ∞
        (fun p : CPoint ↦ AxisHolomorphic.complexProfile window d.coefficients.epsilon A 0 p.1 p.2)
        (Ioo (-5 : ℝ) 5 ×ˢ
            AxisHolomorphic.parameterStrip window (d.coefficients.epsilon*(1-(1/2 : ℝ)))) :=
      AxisHolomorphicJoint.complexProfile_joint_smooth window d.coefficients.epsilon_pos
      (by norm_num : (1 : ℝ) ≤ 5) (by norm_num : (5 : ℝ)/20 < 1/2)
      (by norm_num : (1/2 : ℝ) < 1) A 0
    have hm : ContDiffOn ℝ ∞ (fun p : CPoint ↦ (Λ*p.1, p.2))
        (Ioo (-(5/Λ)) (5/Λ) ×ˢ Ω) :=
      ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd).contDiffOn
    have hout := hb.comp hm (fun p hp ↦ ⟨scaled_radius_mem hΛ hp.1, hΩ hp.2⟩)
    simpa only [Function.comp_def] using hout
  · intro x hx
    exact ((AxisHolomorphic.complexProfile_analytic window d.coefficients.epsilon_pos
      (by norm_num : (1 : ℝ) ≤ 5) (by norm_num : (5 : ℝ)/20 < 1/2)
      (by norm_num : (1/2 : ℝ) < 1) A 0 (abs_lt.mpr (scaled_radius_mem hΛ hx)).le).mono
          hΩ).differentiableOn

/-- The complex natural amplitude is regular. -/
private theorem naturalF_regular (hΛ : 0 < Λ) {Ω : Set ℂ}
    (hstrip : Ω ⊆
        AxisHolomorphic.parameterStrip window (d.coefficients.epsilon * (1 - (1 / 2 : ℝ))))
    (hphase : Ω ⊆ d.compactSet) : Regular (Ioo (-(5/Λ)) (5/Λ)) Ω (naturalF F) := by
  have hA : AnalyticOnNhd ℂ (fun z ↦ Complex.exp ((Λ : ℂ)*axisPhase h j σ z)/(C : ℂ)) Ω := by
    intro z hz
    have hp : AnalyticAt ℂ (fun w ↦ (Λ : ℂ)*axisPhase h j σ w) z :=
      analyticAt_const.mul (d.phase_analytic z (hphase hz))
    simpa only [div_eq_mul_inv, Function.comp_def] using hp.cexp.fun_mul
        (analyticAt_const (v := (C : ℂ)⁻¹))
  exact (regular_parameter hA).mul (coefficient_regular hΛ hstrip F.coefficients.1)

/-- The complex natural axial velocity is regular. -/
private theorem naturalU_regular (hΛ : 0 < Λ) {Ω : Set ℂ}
    (hstrip : Ω ⊆
        AxisHolomorphic.parameterStrip window (d.coefficients.epsilon * (1 - (1 / 2 : ℝ)))) :
    Regular (Ioo (-(5/Λ)) (5/Λ)) Ω (naturalU F) := by
  have hbase : AnalyticOnNhd ℂ (complexU j) Ω := by
    intro z _
    unfold complexU
    fun_prop
  exact (regular_parameter hbase).add
    ((regular_const _ _ (1/(Λ : ℂ))).mul (coefficient_regular hΛ hstrip F.coefficients.2))

/-- An open complex neighborhood of the parameter window inside the coefficient strip, the phase
domain, and the regular set. -/
private theorem exists_preliminary_tube (hsmall : NaturalAxisData.SmallParameters h j)
    (hσ : 0 < σ) :
    ∃ Ω : Set ℂ, IsOpen Ω ∧
      (∀ η ∈ parameterWindow.interval, (η : ℂ) ∈ Ω) ∧
      Ω ⊆ AxisHolomorphic.parameterStrip window (d.coefficients.epsilon*(1-(1/2 : ℝ))) ∧
      Ω ⊆ d.compactSet ∧ Ω ⊆ regularSet h j σ := by
  obtain ⟨δ, hδ, hsub⟩ := AxisHolomorphic.exists_parameterTube_subset window parameterWindow
    (by norm_num [window, parameterWindow]) (by norm_num [window, parameterWindow])
      (mul_pos d.coefficients.epsilon_pos (by norm_num : 0 < 1-(1/2 : ℝ)))
  let r := min δ d.radius
  have hr : 0 < r := lt_min hδ d.radius_pos
  refine ⟨AxisHolomorphic.parameterTube parameterWindow r ∩ regularSet h j σ,
    (parameterTube_open _ _).inter (regularSet_open _ _ _), ?_, ?_, ?_, inter_subset_right⟩
  · intro η hη
    exact ⟨AxisHolomorphic.parameterTube_contains_real parameterWindow hr hη,
      real_mem_regularSet hsmall hσ (parameterWindow_subset hη).1⟩
  · rintro z ⟨⟨η, hη, hz⟩, _⟩
    exact hsub ⟨η, hη, hz.trans_le (min_le_left _ _)⟩
  · rintro z ⟨⟨η, hη, hz⟩, _⟩
    exact d.covers η (parameterWindow_subset hη).1 (hz.le.trans (min_le_right _ _))

/-- Compact real positivity gives one complex tube on which the natural fields are regular and
`Re φ > 0` for `0 ≤ X ≤ 4.1/Λ`. -/
private theorem exists_positive_natural_tube (hΛ : 0 < Λ)
    (hsmall : NaturalAxisData.SmallParameters h j) (hσ : 0 < σ) :
    ∃ δ : ℝ, 0 < δ ∧
      let Ω := AxisHolomorphic.parameterTube parameterWindow δ
      IsOpen Ω ∧ Ω ⊆ regularSet h j σ ∧
      Regular (Ioo (-(5/Λ)) (5/Λ)) Ω (naturalF F) ∧
      Regular (Ioo (-(5/Λ)) (5/Λ)) Ω (naturalU F) ∧
      ∀ x ∈ Icc (0 : ℝ) ((41/10)/Λ), ∀ z ∈ Ω, 0 < (naturalF F (x, z)).re := by
  obtain ⟨Ω, hΩ, hreal, hstrip, hphase, hreg⟩ := exists_preliminary_tube (d := d) hsmall hσ
  have hf := naturalF_regular F hΛ hstrip hphase
  have hu := naturalU_regular F hΛ hstrip
  let S : Set ℝ := Ioo (-(5/Λ)) (5/Λ)
  let O : Set CPoint := {p | p ∈ S ×ˢ Ω ∧ 0 < (naturalF F p).re}
  have hopen : IsOpen O := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    have hdom := (isOpen_Ioo.prod hΩ).mem_nhds hp.1
    have hpos :=
        (Complex.continuous_re.continuousAt.comp
          (hf.smooth.contDiffAt hdom).continuousAt).eventually
      (Ioi_mem_nhds hp.2)
    filter_upwards [hdom, hpos] with q hq hqpos
    exact ⟨hq, hqpos⟩
  let K : Set CPoint := Icc (0 : ℝ) ((41/10)/Λ) ×ˢ (Complex.ofReal '' parameterWindow.interval)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.image Complex.continuous_ofReal)
  have hKS : ∀ x ∈ Icc (0 : ℝ) ((41/10)/Λ), x ∈ S := by
    intro x hx
    constructor
    · exact lt_of_lt_of_le (neg_neg_of_pos (div_pos (by norm_num) hΛ)) hx.1
    · exact hx.2.trans_lt ((div_lt_div_iff_of_pos_right hΛ).2 (by norm_num))
  have hKO : K ⊆ O := by
    rintro ⟨x, z⟩ ⟨hx, η, hη, rfl⟩
    refine ⟨⟨hKS x hx, hreal η hη⟩, ?_⟩
    rw [naturalF_real, Complex.ofReal_re]
    have hY0 : 0 ≤ Λ*x := mul_nonneg hΛ.le hx.1
    have hY1 : Λ*x ≤ 41/10 := by
      have hh := mul_le_mul_of_nonneg_left hx.2 hΛ.le
      simpa only [mul_div_cancel₀ (41/10) hΛ.ne'] using hh
    have hdom : (x, η) ∈ NaturalProfile.domain Λ := by
      change (-20 < Λ*x ∧ Λ*x < 20) ∧ η ∈ ReferencePath.parameterInterval
      exact ⟨⟨by linarith, by linarith⟩, (parameterWindow_subset hη).2⟩
    exact F.family.positive (x, η) hdom hY0 hY1
  obtain ⟨δ, hδ, hδO⟩ := hK.exists_cthickening_subset_open hopen hKO
  have hpos (x : ℝ) (hx : x ∈ Icc (0 : ℝ) ((41/10)/Λ))
      {z : ℂ} (hz : z ∈ AxisHolomorphic.parameterTube parameterWindow δ) : (x, z) ∈ O := by
    rcases hz with ⟨η, hη, hz⟩
    apply hδO
    apply closedBall_subset_cthickening
      (show (x, (η : ℂ)) ∈ K from ⟨hx, mem_image_of_mem Complex.ofReal hη⟩) δ
    change dist (x, z) (x, (η : ℂ)) ≤ δ
    simpa only [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg)] using hz.le
  have hsub : AxisHolomorphic.parameterTube parameterWindow δ ⊆ Ω := by
    intro z hz
    exact (hpos 0 ⟨le_rfl, by positivity⟩ hz).1.2
  refine ⟨δ, hδ, parameterTube_open _ _, hsub.trans hreg, hf.mono Subset.rfl hsub,
    hu.mono Subset.rfl hsub, ?_⟩
  intro x hx z hz
  exact (hpos x hx hz).2

/-- The natural axis profile has a complex extension, built from the coefficient series, on one
parameter tube inside the regular set. -/
private theorem exists_natural_extension (hΛ : 0 < Λ) (hsmall : NaturalAxisData.SmallParameters h j)
    (hσ : 0 < σ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ _ : NaturalExtension (ReferenceJetBounds.referenceInput F hΛ)
      (AxisHolomorphic.parameterTube parameterWindow ρ) (5/Λ),
      AxisHolomorphic.parameterTube parameterWindow ρ ⊆ regularSet h j σ := by
  obtain ⟨ρ, hρ, _, hreg, hf, hu, hpos⟩ := exists_positive_natural_tube F hΛ hsmall hσ
  refine ⟨ρ, hρ, {
    radius_pos := div_pos (by norm_num) hΛ
    endpoint_lt := ?_
    f := naturalF F
    U := naturalU F
    f_regular := hf
    U_regular := hu
    f_real := naturalF_real F
    U_real := naturalU_real F
    exp_mem := ?_
    right_half := ?_ }, hreg⟩
  · change 4/Λ < 5/Λ
    exact (div_lt_div_iff_of_pos_right hΛ).2 (by norm_num)
  all_goals
    intro t ht
    have he : Real.exp t < 41/40 := by
      simpa only [ReferencePath.rampLimit, Real.exp_log (by norm_num : (0 : ℝ) < 41/40)] using
        Real.exp_lt_exp.mpr ht
    have hb : (4/Λ)*Real.exp t < (41/10)/Λ := by
      rw [div_mul_eq_mul_div]
      exact (div_lt_div_iff_of_pos_right hΛ).2 (by nlinarith)
  · change -(5/Λ) < (4/Λ)*Real.exp t ∧ (4/Λ)*Real.exp t < 5/Λ
    exact ⟨by linarith [(by positivity : 0 < (4/Λ)*Real.exp t), (by positivity : 0 < 5/Λ)],
      hb.trans ((div_lt_div_iff_of_pos_right hΛ).2 (by norm_num))⟩
  · exact fun z hz ↦ hpos _ ⟨by positivity, hb.le⟩ z hz

end NaturalConstruction

/-- The interval `(-R, ∞)` is star-shaped about 0. -/
private theorem scale_half_interval {R : ℝ} (hR : 0 < R) {x : ℝ} (hx : x ∈ Ioi (-R))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : t*x ∈ Ioi (-R) := by
  rcases le_total x 0 with hn | hp
  · have hb : x ≤ t*x := by simpa only [one_mul] using mul_le_mul_of_nonpos_right ht.2 hn
    exact hx.trans_le hb
  · exact (neg_neg_of_pos hR).trans_le (mul_nonneg ht.1 hp)

/-- Powers of regular fields are regular. -/
theorem Regular.pow {S : Set ℝ} {Ω : Set ℂ} {F : CField} (hF : Regular S Ω F) (n : ℕ) :
    Regular S Ω (fun p ↦ F p ^ n) :=
  ⟨hF.smooth.pow n, fun x hx ↦ (hF.holomorphic x hx).pow n⟩

/-- The complex pressure `Π₀(z) + ∫₀^X φ² dx`. -/
@[expose] def pressure (P0 : ℂ → ℂ) (f : CField) (p : CPoint) : ℂ :=
  P0 p.2 + primitive (fun q ↦ f q ^ 2) p

/-- The complex pressure is regular. -/
private theorem regular_pressure {R : ℝ} (hR : 0 < R) {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {f : CField} (hf : Regular (Ioi (-R)) Ω f) {P0 : ℂ → ℂ}
    (hP0 : AnalyticOnNhd ℂ P0 Ω) : Regular (Ioi (-R)) Ω (pressure P0 f) :=
  (regular_parameter hP0).add ((hf.pow 2).primitive isOpen_Ioi hΩ
    (fun _ hx _ ht ↦ scale_half_interval hR hx ht))

/-- On real parameters, the complex average is the real one. -/
private theorem average_ofReal {F : CField} {g : ProfileHistories.Field} {η : ℝ}
    (heq : ∀ x : ℝ, F (x, (η : ℂ)) = (g (x, η) : ℂ)) (x : ℝ) :
    average F (x, (η : ℂ)) = (ProfileHistories.average g (x, η) : ℂ) := by
  unfold average ProfileHistories.average
  calc
    _ = ∫ t in (0 : ℝ)..1, (g (t*x, η) : ℂ) :=
        intervalIntegral.integral_congr (fun t _ ↦ heq (t*x))
    _ = _ := intervalIntegral.integral_ofReal

/-- On real parameters, the complex primitive is the real one. -/
private theorem primitive_ofReal {F : CField} {g : ProfileHistories.Field} {η : ℝ}
    (heq : ∀ x : ℝ, F (x, (η : ℂ)) = (g (x, η) : ℂ)) (x : ℝ) :
    primitive F (x, (η : ℂ)) = (ProfileHistories.primitive g (x, η) : ℂ) := by
  unfold primitive ProfileHistories.primitive
  calc
    _ = ∫ t in (0 : ℝ)..x, (g (t, η) : ℂ) := intervalIntegral.integral_congr (fun t _ ↦ heq t)
    _ = _ := intervalIntegral.integral_ofReal

/-- On real parameters, the complex pressure is the real one. -/
private theorem pressure_ofReal {F : CField} {g : ProfileHistories.Field} {η : ℝ}
    (heq : ∀ x : ℝ, F (x, (η : ℂ)) = (g (x, η) : ℂ))
    {P0 : ℂ → ℂ} {p0 : ℝ → ℝ} (hP0 : P0 (η : ℂ) = (p0 η : ℂ)) (x : ℝ) :
    pressure P0 F (x, (η : ℂ)) =
      ((p0 η + ProfileHistories.primitive (fun p ↦ g p ^ 2) (x, η) : ℝ) : ℂ) := by
  rw [pressure, hP0, Complex.ofReal_add]
  congr 1
  apply primitive_ofReal
  intro y
  simp only [heq, Complex.ofReal_pow]

/-- The pullback `(r, z) ↦ F(r², z)` by the signed square. -/
@[expose] def signedSquare (F : CField) (p : CPoint) : ℂ := F (p.1^2, p.2)

/-- The signed-square pullback of a field regular on `(-R, ∞)` is regular on all of `ℝ`. -/
theorem Regular.signedSquare {R : ℝ} (hR : 0 < R) {Ω : Set ℂ} {F : CField}
    (hF : Regular (Ioi (-R)) Ω F) : Regular univ Ω (signedSquare F) := by
  constructor
  · exact hF.smooth.comp ((contDiff_fst.pow 2).prodMk contDiff_snd).contDiffOn
      (fun p hp ↦ ⟨(neg_neg_of_pos hR).trans_le (sq_nonneg p.1), hp.2⟩)
  · intro r _
    exact hF.holomorphic (r^2) ((neg_neg_of_pos hR).trans_le (sq_nonneg r))

/-- The signed-square pullback is even in `r`. -/
theorem signedSquare_even (F : CField) (z : ℂ) :
    Function.Even (fun r ↦ signedSquare F (r, z)) := by
  intro r
  simp only [signedSquare, neg_sq]

/-- The data of Corollary B.6 on one complex tube `Ω`: the natural extension, `L ≠ 0` on `Ω`, and a
holomorphic extension of the pressure datum. -/
structure InitialTube (N : ReferencePath.Input) (h : ℝ) (P0 : ℝ → ℝ)
    (R : ℝ) (Ω : Set ℂ) where
  /-- The complex natural extension. -/
  natural : NaturalExtension N Ω R
  /-- The tube is open. -/
  isOpen : IsOpen Ω
  /-- The tube contains `[-1, 1]`. -/
  real_mem : ∀ η ∈ Icc (-1 : ℝ) 1, (η : ℂ) ∈ Ω
  /-- The complex coefficient `L` does not vanish on the tube. -/
  elliptic_ne_zero : ∀ z ∈ Ω, complexL h z ≠ 0
  /-- The complex pressure datum. -/
  pressure0 : ℂ → ℂ
  /-- The pressure datum is holomorphic on the tube. -/
  pressure0_analytic : AnalyticOnNhd ℂ pressure0 Ω
  /-- The complex pressure datum extends the real one. -/
  pressure0_real : ∀ η : ℝ, pressure0 (η : ℂ) = (P0 η : ℂ)

namespace InitialTube

variable {N : ReferencePath.Input} {h R : ℝ} {P0 : ℝ → ℝ} {Ω : Set ℂ}
variable (E : InitialTube N h P0 R Ω)

/-- The complex activated amplitude. -/
@[expose] def f (T κ δ : ℝ) : CField := E.natural.actF T κ δ
/-- The complex activated axial velocity. -/
@[expose] def U (T κ δ : ℝ) : CField := E.natural.actU T κ δ
/-- The complex radial average of the activated axial velocity. -/
@[expose] def Ubar (T κ δ : ℝ) : CField := average (E.U T κ δ)
/-- The complex activated pressure. -/
@[expose] def Pi (T κ δ : ℝ) : CField := pressure E.pressure0 (E.f T κ δ)

/-- The four activated fields are regular on `(-R, ∞) × Ω`. -/
theorem regular {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hδT : 2 * δ < ReferencePath.rampLimit) (κ : ℝ) :
    Regular (Ioi (-R)) Ω (E.f T κ δ) ∧
    Regular (Ioi (-R)) Ω (E.U T κ δ) ∧
    Regular (Ioi (-R)) Ω (E.Ubar T κ δ) ∧
    Regular (Ioi (-R)) Ω (E.Pi T κ δ) := by
  have hf := E.natural.actF_regular E.isOpen hT hδ hδT κ
  have hu := E.natural.actU_regular E.isOpen hT hδ hδT κ
  exact ⟨hf, hu, hu.average isOpen_Ioi E.isOpen
    (fun _ hx _ ht ↦ scale_half_interval E.natural.radius_pos hx ht),
      regular_pressure E.natural.radius_pos E.isOpen hf E.pressure0_analytic⟩

/-- The signed-square pullbacks of the four fields are smooth and holomorphic through the axis, and
even in the signed radius. -/
theorem signed_regular {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hδT : 2 * δ < ReferencePath.rampLimit) (κ : ℝ) :
    Regular univ Ω (signedSquare (E.f T κ δ)) ∧
    Regular univ Ω (signedSquare (E.U T κ δ)) ∧
    Regular univ Ω (signedSquare (E.Ubar T κ δ)) ∧
    Regular univ Ω (signedSquare (E.Pi T κ δ)) := by
  obtain ⟨hf, hu, hv, hp⟩ := E.regular hT hδ hδT κ
  exact ⟨hf.signedSquare E.natural.radius_pos, hu.signedSquare E.natural.radius_pos,
    hv.signedSquare E.natural.radius_pos, hp.signedSquare E.natural.radius_pos⟩

/-- On real parameters, the four complex fields are the real activation fields, including the radial
average and the pressure computed from their integrals. -/
theorem real_profiles {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hδT : 2 * δ < ReferencePath.rampLimit) (κ : ℝ) (hP0 : ContDiff ℝ ∞ P0)
    (x : ℝ) {η : ℝ} (hη : η ∈ ReferencePath.parameterInterval) :
    let P := StressActivation.FromReference.histories N hT hδ hδT κ P0 hP0
    E.f T κ δ (x, (η : ℂ)) = (P.f (x, η) : ℂ) ∧
    E.U T κ δ (x, (η : ℂ)) = (P.U (x, η) : ℂ) ∧
    E.Ubar T κ δ (x, (η : ℂ)) = (P.Ubar (x, η) : ℂ) ∧
    E.Pi T κ δ (x, (η : ℂ)) = (P.pressure (x, η) : ℂ) := by
  refine ⟨E.natural.actF_real hδ hδT T κ x hη,
    E.natural.actU_real hδ hδT T κ x hη, ?_, ?_⟩
  · exact average_ofReal (fun y ↦ E.natural.actU_real hδ hδT T κ y hη) x
  · exact pressure_ofReal (fun y ↦ E.natural.actF_real hδ hδT T κ y hη) (E.pressure0_real η) x

end InitialTube

/-- Corollary B.6: the coefficient profile and the pressure datum give one complex tube, chosen
before the reference and activation widths. -/
theorem exists_initialTube {h j σ Λ C : ℝ} {g a : ℝ → ℝ} {cap : ℝ}
    (hp : PressureDatum.Admissible g a cap)
    {d : AnalyticInputs h j σ (PressureDatum.pressure g a)}
    (F : CoefficientProfile d Λ C) (hΛ : 0 < Λ)
    (hsmall : NaturalAxisData.SmallParameters h j) (hσ : 0 < σ) :
    ∃ ρ : ℝ, 0 < ρ ∧ Nonempty (InitialTube (ReferenceJetBounds.referenceInput F hΛ) h
      (PressureDatum.pressure g a) (5/Λ) (AxisHolomorphic.parameterTube parameterWindow ρ)) := by
  obtain ⟨ρ, hρ, E, hreg⟩ := exists_natural_extension F hΛ hsmall hσ
  refine ⟨ρ, hρ, ⟨{
    natural := E
    isOpen := parameterTube_open _ _
    real_mem := fun η hη ↦ AxisHolomorphic.parameterTube_contains_real parameterWindow hρ
      (show -21/20 ≤ η ∧ η ≤ 21/20 from ⟨by linarith [hη.1], by linarith [hη.2]⟩)
    elliptic_ne_zero := fun z hz ↦ (hreg hz).1.2
    pressure0 := PressureDatum.complexPressure g a
    pressure0_analytic :=
        (PressureDatum.complexPressure_analytic hp).mono (fun z hz ↦ (hreg hz).1.1)
    pressure0_real := PressureDatum.complexPressure_ofReal g a
  }⟩⟩

end NavierStokes.ActivationHolomorphic

end
