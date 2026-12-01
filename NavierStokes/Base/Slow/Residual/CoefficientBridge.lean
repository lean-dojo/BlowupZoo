/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Base.Slow.Profiles.NaturalAxis
import NavierStokes.Base.Slow.Residual.Matching
import NavierStokes.Profiles.Activation.RampFields
import NavierStokes.Profiles.Activation.Stocks
import Core.Calculus.IteratedDeriv
import PDE.Analysis.Calculus.Prod.SliceDerivative
import CAS.CEGA

/-!
# The natural core solves the order-zero residual equations

The natural solution of Appendix B.3 enters the slow expansion of Section 5.1 as its order-zero
profiles: its swirl is normalized as `phi = C f`, its axial velocity and pressure are kept, and
its radial flux is `naturalFlux`. The natural equations make the order-zero angular and axial
residual coefficients vanish on the natural domain. This transfers to any slow profiles with the
same germs, and the activated histories built from the natural reference have such germs on the
initial band `(0, 4/Λ)`. The partials `∂_X` and `∂_η` are identified with slice derivatives by
the LeanPDE lemmas `fderiv_prod_firstSlice` and `deriv_prod_timeSlice`.

## Main definitions

* `naturalFlux`: the radial flux of the natural solution.
* `naturalProfiles`: the natural solution as order-zero slow profiles.
* `initialBand`: the initial band `(0, 4/Λ)`.

## Main results

* `natural_angular_zero`, `natural_axial_zero`: the order-zero angular and axial residual
  coefficients vanish on the natural domain.
* `zero_of_radialFlux_germs`: the same holds for slow profiles with the same germs.
* `initial_germs`, `activation_initial_fields`: the activated histories have these germs on the
  initial band.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition B.2: the vanishing leading residual of the natural axis profile, as the order-zero
  coefficients of the expansion (5.1).
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.NaturalCoefficientBridge

open SimilarityProfile (InnerPoint InnerProfile partialX partialEta T Z)
open SlowExpansionResidual PDE

/-- The radial partial derivative is the derivative of the radial slice. -/
private theorem partialX_eq_slice {f : InnerProfile} {w : InnerPoint}
    (hf : DifferentiableAt ℝ f w) :
    partialX f w = deriv (fun x ↦ f (x, w.2)) w.1 :=
  (fderiv_prod_firstSlice f w.1 1 w.2 hf).symm

/-- The parameter partial derivative is the derivative of the parameter slice. -/
private theorem partialEta_eq_slice {f : InnerProfile} {w : InnerPoint}
    (hf : DifferentiableAt ℝ f w) :
    partialEta f w = deriv (fun η ↦ f (w.1, η)) w.2 :=
  (deriv_prod_timeSlice f w.1 w.2 hf).symm

/-- The second radial partial derivative is the second derivative of the radial slice. -/
private theorem secondX_eq_slice {f : InnerProfile} {w : InnerPoint}
    (hf : ContDiffAt ℝ ∞ f w) :
    partialX (partialX f) w = iteratedDeriv 2 (fun x ↦ f (x, w.2)) w.1 := by
  have hfx : DifferentiableAt ℝ (partialX f) w :=
    (SimilarityProfile.partialX_smoothAt hf (m := 1)
      (by norm_num)).differentiableAt (by norm_num)
  rw [partialX_eq_slice hfx, iteratedDeriv_succ, iteratedDeriv_one]
  have he : (fun x ↦ partialX f (x, w.2)) =ᶠ[𝓝 w.1]
      deriv (fun x ↦ f (x, w.2)) := by
    have hn := (continuous_id.prodMk continuous_const).continuousAt
      ((hf.of_le (Core.natCast_le_infty 1)).eventually (by norm_num))
    filter_upwards [hn] with x hx
    exact partialX_eq_slice
      ((show ContDiffAt ℝ 1 f (x, w.2) from hx).differentiableAt (by norm_num))
  exact he.deriv_eq

/-- The bridge's radial differential operator is `X f_XX + m f_X`. -/
private theorem radialDifferential_eq {f : InnerProfile} {w : InnerPoint}
    (hf : ContDiffAt ℝ ∞ f w) (m : ℕ) :
    NaturalAxisBridge.radialDifferential m f w =
      w.1 * partialX (partialX f) w + m * partialX f w := by
  rw [secondX_eq_slice hf, partialX_eq_slice (hf.differentiableAt (by simp))]
  rfl

/-- The radial partial derivative is linear. -/
theorem partialX_const_mul (C : ℝ) {f : InnerProfile} {w : InnerPoint}
    (hf : DifferentiableAt ℝ f w) :
    partialX (fun p ↦ C * f p) w = C * partialX f w := by
  simp only [partialX, fderiv_const_mul hf, _root_.smul_apply, smul_eq_mul]

/-- The parameter partial derivative is linear. -/
theorem partialEta_const_mul (C : ℝ) {f : InnerProfile} {w : InnerPoint}
    (hf : DifferentiableAt ℝ f w) :
    partialEta (fun p ↦ C * f p) w = C * partialEta f w := by
  simp only [partialEta, fderiv_const_mul hf, _root_.smul_apply, smul_eq_mul]

/-- The second radial partial derivative is linear. -/
theorem secondX_const_mul (C : ℝ) {f : InnerProfile} {w : InnerPoint}
    (hf : ContDiffAt ℝ ∞ f w) :
    partialX (partialX (fun p ↦ C * f p)) w = C * partialX (partialX f) w := by
  rw [secondX_eq_slice (contDiffAt_const.mul hf), secondX_eq_slice hf]
  exact iteratedDeriv_const_mul
    C ((hf.comp w.1 (contDiffAt_id.prodMk contDiffAt_const)).of_le (Core.natCast_le_infty 2))

/-- Flux reconstructed from the natural radial average. -/
noncomputable def naturalFlux (h : ℝ) (U V : InnerProfile) (w : InnerPoint) : ℝ :=
  w.1 / CoordinateAlgebra.L h w.2 *
    (2 * w.2 * U w - 2 * CoordinateAlgebra.D h * w.2 * V w -
      CoordinateAlgebra.d w.2 * NaturalAxisBridge.partialEta V w)

/-- A coefficient sequence with the given profile at order zero and zero above. -/
noncomputable def zeroSequence (f : InnerProfile) (n : ℕ) : InnerProfile :=
  if n = 0 then f else fun _ ↦ 0

/-- The slow profiles of the natural solution: swirl `C f`, axial velocity `U`, flux `naturalFlux`,
pressure `P`, all at order zero. -/
noncomputable def naturalProfiles (h C : ℝ) (f U V P : InnerProfile) : SlowProfiles where
  phi := zeroSequence (fun w ↦ C * f w)
  axial := zeroSequence U
  flux := zeroSequence (naturalFlux h U V)
  pressure := zeroSequence P

/-- The order-zero angular residual coefficient in expanded form. -/
theorem angular_zero_formula (h : ℝ) (f : SlowProfiles) (w : InnerPoint) :
    angularCoefficient h f 0 w =
      T h (angularExponent h) (f.phi 0) w -
        2 * (w.1 * partialX (partialX (f.phi 0)) w + 2 * partialX (f.phi 0) w) +
        (f.flux 0 w * (partialX (f.phi 0) w + f.phi 0 w / w.1) +
          f.axial 0 w * Z h (angularExponent h) (f.phi 0) w) := by
  simp [angularCoefficient, transportCoefficient, recurrence, transportLinear, transportPair,
    slowOrder, convolution, previous]

/-- The order-zero axial residual coefficient in expanded form. -/
theorem axial_zero_formula (h : ℝ) (f : SlowProfiles) (w : InnerPoint) :
    axialCoefficient h f 0 w =
      T h (axialExponent h) (f.axial 0) w -
        2 * (w.1 * partialX (partialX (f.axial 0)) w + partialX (f.axial 0) w) +
        Z h (pressureExponent h) (f.pressure 0) w +
        (f.flux 0 w * partialX (f.axial 0) w +
          f.axial 0 w * Z h (axialExponent h) (f.axial 0) w) := by
  simp [axialCoefficient, transportCoefficient, recurrence, transportLinear, transportPair,
    slowOrder, convolution, previous, axialPressureSource]

/-- The natural solution makes the order-zero angular residual coefficient vanish. -/
private theorem natural_angular_zero {h j Λ : ℝ} {P0 a0 : ℝ → ℝ} {f U V P : InnerProfile}
    (hs : NaturalProfile.IsNaturalSolution h j Λ P0 a0 f U V P)
    (C : ℝ) {w : InnerPoint} (hw : w ∈ NaturalProfile.domain Λ)
    (hX : w.1 ≠ 0) (hL : CoordinateAlgebra.L h w.2 ≠ 0) :
    angularCoefficient h (naturalProfiles h C f U V P) 0 w = 0 := by
  have hf := hs.f_smooth.contDiffAt ((NaturalProfile.domain_isOpen Λ).mem_nhds hw)
  have hn := hs.angular_equation w hw
  rw [radialDifferential_eq hf 2] at hn
  rw [angular_zero_formula]
  simp only [naturalProfiles, zeroSequence, ↓reduceIte]
  unfold T Z CoordinateAlgebra.timeCoeff CoordinateAlgebra.axialCoeff
  rw [partialX_const_mul C (hf.differentiableAt (by simp)), secondX_const_mul C hf,
    partialEta_const_mul C (hf.differentiableAt (by simp))]
  have hx : NaturalAxisBridge.partialY f w = partialX f w :=
    (partialX_eq_slice (hf.differentiableAt (by simp))).symm
  have he : NaturalAxisBridge.partialEta f w = partialEta f w :=
    (partialEta_eq_slice (hf.differentiableAt (by simp))).symm
  rw [hx, he] at hn
  dsimp only [naturalFlux, angularExponent, CoordinateAlgebra.A, CoordinateAlgebra.D,
      CoordinateAlgebra.d, NaturalProfile.transportW, NaturalProfile.transportH, NaturalAxisData.A,
      NaturalAxisData.D, NaturalAxisData.d] at hn ⊢
  change _ ≠ 0 at hL
  change 2 * CoordinateAlgebra.L h w.2 * _ = _ at hn
  field_simp [hL, hX]
  linear_combination -2 * C * hn

/-- The natural solution makes the order-zero axial residual coefficient vanish. -/
private theorem natural_axial_zero {h j Λ : ℝ} {P0 a0 : ℝ → ℝ} {f U V P : InnerProfile}
    (hs : NaturalProfile.IsNaturalSolution h j Λ P0 a0 f U V P)
    (C : ℝ) {w : InnerPoint} (hw : w ∈ NaturalProfile.domain Λ)
    (hL : CoordinateAlgebra.L h w.2 ≠ 0) :
    axialCoefficient h (naturalProfiles h C f U V P) 0 w = 0 := by
  have hu := hs.U_smooth.contDiffAt ((NaturalProfile.domain_isOpen Λ).mem_nhds hw)
  have hp := hs.pressure_smooth.contDiffAt ((NaturalProfile.domain_isOpen Λ).mem_nhds hw)
  have hn := hs.axial_equation w hw
  rw [radialDifferential_eq hu 1] at hn
  rw [axial_zero_formula]
  simp only [naturalProfiles, zeroSequence, ↓reduceIte]
  unfold T Z CoordinateAlgebra.timeCoeff CoordinateAlgebra.axialCoeff
  have hx : NaturalAxisBridge.partialY U w = partialX U w :=
    (partialX_eq_slice (hu.differentiableAt (by simp))).symm
  have he : NaturalAxisBridge.partialEta U w = partialEta U w :=
    (partialEta_eq_slice (hu.differentiableAt (by simp))).symm
  have hpx : NaturalAxisBridge.partialY P w = partialX P w :=
    (partialX_eq_slice (hp.differentiableAt (by simp))).symm
  have hpe : NaturalAxisBridge.partialEta P w = partialEta P w :=
    (partialEta_eq_slice (hp.differentiableAt (by simp))).symm
  rw [hx, he, hpx, hpe] at hn
  dsimp only [naturalFlux, axialExponent, pressureExponent, CoordinateAlgebra.A,
      CoordinateAlgebra.D, CoordinateAlgebra.d, NaturalProfile.transportW,
      NaturalProfile.transportH, NaturalAxisData.A, NaturalAxisData.D, NaturalAxisData.d] at hn ⊢
  change 2 * CoordinateAlgebra.L h w.2 * _ = _ at hn
  field_simp [hL]
  linear_combination -2 * hn

/-- The natural average is the radial average, including the axis. -/
private theorem natural_average_eq {h j Λ : ℝ} {P0 a0 : ℝ → ℝ} {f U V P : InnerProfile}
    (hs : NaturalProfile.IsNaturalSolution h j Λ P0 a0 f U V P)
    {w : InnerPoint} (hw : w ∈ NaturalProfile.domain Λ) :
    V w = ProfileHistories.average U w := by
  by_cases hX : w.1 = 0
  · rcases w with ⟨X, η⟩
    dsimp only at hX
    subst X
    rw [ProfileHistories.average_at_axis, hs.average_axis η hw.2, hs.U_axis η hw.2]
  · apply mul_left_cancel₀ hX
    exact (hs.average_integral w hw).trans (ProfileHistories.primitive_eq_mul_average U w)

/-- The flux in the natural equations is precisely the canonical divergence
primitive used by the slow recursion. -/
private theorem naturalFlux_eq_radialFlux {h j Λ : ℝ} {P0 a0 : ℝ → ℝ} {f U V P : InnerProfile}
    (hs : NaturalProfile.IsNaturalSolution h j Λ P0 a0 f U V P)
    {w : InnerPoint} (hw : w ∈ NaturalProfile.domain Λ) :
    naturalFlux h U V w = SlowDivergence.radialFlux h 0 U w := by
  have he : V =ᶠ[𝓝 w] ProfileHistories.average U := by
    filter_upwards [(NaturalProfile.domain_isOpen Λ).mem_nhds hw] with p hp
    exact natural_average_eq hs hp
  have hv := hs.average_smooth.contDiffAt ((NaturalProfile.domain_isOpen Λ).mem_nhds hw)
  have hd : NaturalAxisBridge.partialEta V w =
      partialEta (ProfileHistories.average U) w := by
    change deriv (fun η ↦ V (w.1, η)) w.2 = _
    rw [← partialEta_eq_slice (hv.differentiableAt (by simp))]
    exact congrArg (fun L : InnerPoint →L[ℝ] ℝ ↦ L (0, 1)) he.fderiv_eq
  simp only [naturalFlux, SlowDivergence.radialFlux, he.eq_of_nhds, hd, add_zero]
  ring

/-- Slow profiles that agree near a point with the natural ones, with flux the slow radial flux,
have vanishing order-zero residual coefficients there. Higher coefficients are irrelevant at order
zero, and no order-zero residual equation is a hypothesis. -/
private theorem zero_of_radialFlux_germs {h j Λ C : ℝ} {P0 a0 : ℝ → ℝ} {f U V P : InnerProfile}
    (hs : NaturalProfile.IsNaturalSolution h j Λ P0 a0 f U V P)
    {g : SlowProfiles} {w : InnerPoint} (hw : w ∈ NaturalProfile.domain Λ)
    (hX : w.1 ≠ 0) (hL : CoordinateAlgebra.L h w.2 ≠ 0)
    (hphi : g.phi 0 =ᶠ[𝓝 w] fun p ↦ C * f p)
    (hu : g.axial 0 =ᶠ[𝓝 w] U)
    (hv : g.flux 0 =ᶠ[𝓝 w] SlowDivergence.radialFlux h 0 U)
    (hp : g.pressure 0 =ᶠ[𝓝 w] P) :
    angularCoefficient h g 0 w = 0 ∧ axialCoefficient h g 0 w = 0 := by
  replace hv : g.flux 0 =ᶠ[𝓝 w] naturalFlux h U V := by
    apply hv.trans
    filter_upwards [(NaturalProfile.domain_isOpen Λ).mem_nhds hw] with p hp
    exact (naturalFlux_eq_radialFlux hs hp).symm
  have hz {S T : ℕ → InnerProfile} (h0 : S 0 =ᶠ[𝓝 w] T 0) : ∀ n ≤ 0, S n =ᶠ[𝓝 w] T n := by grind
  have hvg := hz (T := (naturalProfiles h C f U V P).flux) hv
  have hug := hz (T := (naturalProfiles h C f U V P).axial) hu
  have hfg := hz (T := (naturalProfiles h C f U V P).phi) hphi
  exact ⟨(SlowResidualMatching.angularCoefficient_congr_germ h 0 hvg hug hfg).trans
    (natural_angular_zero hs C hw hX hL),
    (SlowResidualMatching.axialCoefficient_congr_germ h 0 hvg hug hp).trans
      (natural_axial_zero hs C hw hL)⟩

/-- The closed initial segment on which ACT and the stock continuation retain
the natural fields. Its parameter interval is open and contains `[-1,1]`. -/
noncomputable def initialBand (Λ : ℝ) : Set InnerPoint :=
  Icc (0 : ℝ) (4 / Λ) ×ˢ ReferencePath.parameterInterval

/-- The open initial band `(0, 4/Λ)` times the parameter interval. -/
noncomputable def initialCore (Λ : ℝ) : Set InnerPoint :=
  Ioo (0 : ℝ) (4 / Λ) ×ˢ ReferencePath.parameterInterval

/-- The open initial band is open. -/
private theorem initialCore_open (Λ : ℝ) : IsOpen (initialCore Λ) :=
  isOpen_Ioo.prod ReferencePath.parameterInterval_open

/-- The open initial band lies in the closed one. -/
private theorem initialCore_subset_band (Λ : ℝ) : initialCore Λ ⊆ initialBand Λ :=
  Set.prod_mono Ioo_subset_Icc_self Subset.rfl

/-- The closed initial band lies in the natural domain. -/
private theorem initialBand_mem_domain {Λ : ℝ} (hΛ : 0 < Λ) {w : InnerPoint}
    (hw : w ∈ initialBand Λ) : w ∈ NaturalProfile.domain Λ := by
  change (-20 < Λ * w.1 ∧ Λ * w.1 < 20) ∧ w.2 ∈ ReferencePath.parameterInterval
  have hlo := mul_nonneg hΛ.le hw.1.1
  have hhi : Λ * w.1 ≤ 4 := by
    have ht := (le_div_iff₀ hΛ).mp hw.1.2
    nlinarith
  exact ⟨⟨by linarith, by linarith⟩, hw.2⟩

/-- The slow radial flux depends only on the germs of `U` and its average. -/
theorem radialFlux_congr_germ (h lam : ℝ) {U V : InnerProfile} {w : InnerPoint}
    (hu : U =ᶠ[𝓝 w] V)
    (ha : ProfileHistories.average U =ᶠ[𝓝 w] ProfileHistories.average V) :
    SlowDivergence.radialFlux h lam U =ᶠ[𝓝 w] SlowDivergence.radialFlux h lam V := by
  filter_upwards [hu, ha, ha.fderiv (𝕜 := ℝ)] with p hp hpa hpd
  simp only [SlowDivergence.radialFlux, hp, hpa, partialEta, hpd]

section ConstructedFamily

variable {h j σ Λ C : ℝ} {P0 : ℝ → ℝ}
variable {d : NaturalAxisCoefficients.AnalyticInputs h j σ P0}
variable (F : NaturalProfile.ProfileFamily d Λ C) (hΛ : 0 < Λ)
variable (hP0 : ContDiff ℝ ∞ P0)

include hΛ hP0

/-- Initial field agreement determines the integral histories; no
pressure or average matching is postulated separately. -/
private theorem initial_histories {D : ProfileHistories.RadialDomain}
    (Q : ProfileHistories.Profiles D) (hq0 : Q.pressure0 = P0)
    (hf : EqOn Q.f F.f (initialBand Λ)) (hu : EqOn Q.U F.U (initialBand Λ))
    {w : InnerPoint} (hw : w ∈ initialBand Λ) :
    Q.Ubar w = F.Ubar w ∧ Q.pressure w = F.Pi w := by
  have hh := SelectedSlowAxis.histories_congr_below Q
    (ActivationStocks.naturalHistories F hΛ hP0) hw.1.1
    (congrFun hq0 w.2)
    (fun Y hY ↦ hf (show (Y, w.2) ∈ initialBand Λ from
      ⟨⟨hY.1, hY.2.trans hw.1.2⟩, hw.2⟩))
    (fun Y hY ↦ hu (show (Y, w.2) ∈ initialBand Λ from
      ⟨⟨hY.1, hY.2.trans hw.1.2⟩, hw.2⟩))
  exact ⟨hh.1.trans (ActivationStocks.naturalHistories_average F hΛ hP0
      (initialBand_mem_domain hΛ hw)),
    hh.2.trans (ActivationStocks.naturalHistories_pressure F hΛ hP0
      (initialBand_mem_domain hΛ hw))⟩

/-- Histories that agree with the natural family on the initial band have the same germs of all
fields at each point of the open band. -/
private theorem initial_germs {D : ProfileHistories.RadialDomain}
    (Q : ProfileHistories.Profiles D) (hq0 : Q.pressure0 = P0)
    (hf : EqOn Q.f F.f (initialBand Λ)) (hu : EqOn Q.U F.U (initialBand Λ))
    {w : InnerPoint} (hw : w ∈ initialCore Λ) :
    (Q.f =ᶠ[𝓝 w] F.f) ∧ (Q.U =ᶠ[𝓝 w] F.U) ∧
      (Q.Ubar =ᶠ[𝓝 w] F.Ubar) ∧ (Q.pressure =ᶠ[𝓝 w] F.Pi) ∧
      (SlowDivergence.radialFlux h 0 Q.U =ᶠ[𝓝 w] SlowDivergence.radialFlux h 0 F.U) := by
  have hn : ∀ᶠ p in 𝓝 w, p ∈ initialBand Λ :=
    Filter.mem_of_superset ((initialCore_open Λ).mem_nhds hw) (initialCore_subset_band Λ)
  have hh := hn.mono fun p hp ↦ initial_histories F hΛ hP0 Q hq0 hf hu hp
  have hug : Q.U =ᶠ[𝓝 w] F.U := hn.mono fun p hp ↦ hu hp
  have havg : Q.Ubar =ᶠ[𝓝 w] F.Ubar := hh.mono fun p hp ↦ hp.1
  refine ⟨hn.mono fun p hp ↦ hf hp, hug, havg, hh.mono fun p hp ↦ hp.2,
    radialFlux_congr_germ h 0 hug (havg.trans ?_)⟩
  filter_upwards [hn] with p hp
  exact natural_average_eq F.natural (initialBand_mem_domain hΛ hp)

/-- The generic assembly interface: the natural equations are derived for
any slow sequence whose order-zero fields are the same initial construction. -/
private theorem zero_of_initial_profiles (hsmall : NaturalAxisData.SmallParameters h j)
    {D : ProfileHistories.RadialDomain} (Q : ProfileHistories.Profiles D)
    (hq0 : Q.pressure0 = P0)
    (hf : EqOn Q.f F.f (initialBand Λ)) (hu : EqOn Q.U F.U (initialBand Λ))
    {g : SlowProfiles} {w : InnerPoint} (hw : w ∈ initialCore Λ)
    (hphi : g.phi 0 =ᶠ[𝓝 w] fun p ↦ C * Q.f p)
    (haxial : g.axial 0 =ᶠ[𝓝 w] Q.U)
    (hflux : g.flux 0 =ᶠ[𝓝 w] SlowDivergence.radialFlux h 0 Q.U)
    (hpressure : g.pressure 0 =ᶠ[𝓝 w] Q.pressure) :
    angularCoefficient h g 0 w = 0 ∧ axialCoefficient h g 0 w = 0 := by
  obtain ⟨hfg, hug, -, hpg, hvg⟩ := initial_germs F hΛ hP0 Q hq0 hf hu hw
  apply zero_of_radialFlux_germs F.natural
    (initialBand_mem_domain hΛ (initialCore_subset_band Λ hw)) hw.1.1.ne'
    (TransitionRamp.L_pos_parameterInterval hsmall hw.2).ne'
  · exact hphi.trans (hfg.fun_comp (fun x ↦ C * x))
  · exact haxial.trans hug
  · exact hflux.trans hvg
  · exact hpressure.trans hpg

end ConstructedFamily

section Hierarchy

variable {N : ReferencePath.Input} {h R : ℝ} {P0 : ℝ → ℝ} {Ω : Set ℂ}
variable (E : ActivationHolomorphic.InitialTube N h P0 R Ω)
variable {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
variable (hδT : 2 * δ < ReferencePath.rampLimit) (κ : ℝ)
variable (hP0 : ContDiff ℝ ∞ P0) (C : ℝ)

/-- At zero slow order the recursion's stored beta reconstructs the
canonical flux of its own axial field, with no missing `X` factor. -/
theorem hierarchy_flux_zero {X η : ℝ}
    (hX : X ∈ Ioo (0 : ℝ) (SelectedSlowAxis.axisRadius N δ ^ 2))
    (hη : (η : ℂ) ∈ SelectedSlowAxis.parameterDomain Ω) :
    let A := SelectedSlowAxis.hierarchy E hT hδ hδT κ hP0 C
    let Q := StressActivation.FromReference.histories N hT hδ hδT κ P0 hP0
    (SlowResidualMatching.hierarchyProfiles A).flux 0 (X, η) =
      SlowDivergence.radialFlux h 0 Q.U (X, η) := by
  let A := SelectedSlowAxis.hierarchy E hT hδ hδT κ hP0 C
  have hr := SelectedSlowAxis.axisRadius_pos N δ
  have hs := SlowRecursion.core_lt_radius (core := SelectedSlowAxis.axisRadius N δ)
    (buffer := 1) zero_lt_one 0
  have hsq : X < SlowRecursion.radius (SelectedSlowAxis.axisRadius N δ) 1 0 ^ 2 := by cas
  change X * SlowRecursion.profile (A.coefficients 0 4) (X, η) = _
  rw [A.starts]
  rw [SelectedSlowAxis.base_beta_value E hT hδ hδT κ hP0 C _ ⟨hX.1, hsq⟩ hη]
  rw [mul_comm, div_mul_cancel₀ _ hX.1.ne']

end Hierarchy

section Natural

/-- The activated histories built from the natural reference agree with the natural family on the
initial band. -/
private theorem activation_initial_fields {h j σ Λ C : ℝ} {P0 : ℝ → ℝ}
    {d : NaturalAxisCoefficients.AnalyticInputs h j σ P0}
    (F : NaturalProfile.ProfileFamily d Λ C) (hΛ : 0 < Λ)
    (hP0 : ContDiff ℝ ∞ P0) {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
    (hδT : 2 * δ < ReferencePath.rampLimit) (κ : ℝ) :
    let Q := StressActivation.FromReference.histories (ReferencePath.Input.ofNatural hΛ F)
      hT hδ hδT κ P0 hP0
    EqOn Q.f F.f (initialBand Λ) ∧ EqOn Q.U F.U (initialBand Λ) := by
  constructor
  · intro p hp
    change StressActivation.FromReference.f _ T κ δ p = _
    rw [StressActivation.FromReference.f_eq_reference _ T κ δ hp.1.2,
      ReferencePath.Input.refF_eq_natural_initial _ δ hp.1.2]
    rfl
  · intro p hp
    change StressActivation.FromReference.U _ T κ δ p = _
    rw [StressActivation.FromReference.U_eq_reference _ T κ δ hp.1.2,
      ReferencePath.Input.refU_eq_natural_initial _ δ hp.1.2]
    rfl

variable {h j σ Λ C : ℝ} {g a : ℝ → ℝ} {cap : ℝ} {P0 : ℝ → ℝ}
variable (hp : PressureDatum.Admissible g a cap) (hP0 : P0 = PressureDatum.pressure g a)
variable {d : NaturalAxisCoefficients.AnalyticInputs h j σ P0}
variable (F : NaturalEntrance.CoefficientProfile d Λ C) (hΛ : 0 < Λ)
variable (hsmall : NaturalAxisData.SmallParameters h j) (hσ : 0 < σ)
variable {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ)
variable (hδT : 2 * δ < ReferencePath.rampLimit) (κ : ℝ)

/-- The `SelectedSlowAxis.fromNatural` hierarchy solves both order-zero
equations on its natural core. This uses its constructed beta and recomputed
pressure, not additional equations supplied to the hierarchy. -/
theorem fromNatural_coefficients_zero {p : InnerPoint} (hp0 : p ∈ initialCore Λ)
    (hpη : (p.2 : ℂ) ∈ SelectedSlowAxis.parameterDomain
      (AxisHolomorphic.parameterTube ActivationHolomorphic.parameterWindow
        (SelectedSlowAxis.tubeWidth hp hP0 F hΛ hsmall hσ))) :
    let A := SelectedSlowAxis.fromNatural hp hP0 F hΛ hsmall hσ hT hδ hδT κ
    angularCoefficient h (SlowResidualMatching.hierarchyProfiles A) 0 p = 0 ∧
      axialCoefficient h (SlowResidualMatching.hierarchyProfiles A) 0 p = 0 := by
  let N := ReferenceJetBounds.referenceInput F hΛ
  let Q := StressActivation.FromReference.histories N hT hδ hδT κ P0
    (SelectedSlowAxis.basePressure_smooth hp hP0)
  let E := SelectedSlowAxis.constructedTube hp hP0 F hΛ hsmall hσ
  obtain ⟨hf, hu⟩ := activation_initial_fields F.family hΛ
    (SelectedSlowAxis.basePressure_smooth hp hP0) hT hδ hδT κ
  have hn := (initialCore_open Λ).mem_nhds hp0
  have hdomain : ∀ᶠ q : InnerPoint in 𝓝 p, (q.2 : ℂ) ∈
      SelectedSlowAxis.parameterDomain
        (AxisHolomorphic.parameterTube ActivationHolomorphic.parameterWindow
          (SelectedSlowAxis.tubeWidth hp hP0 F hΛ hsmall hσ)) :=
    (Complex.continuous_ofReal.comp continuous_snd).continuousAt
      ((SelectedSlowAxis.parameterDomain_open E.isOpen).mem_nhds hpη)
  have he : N.endpoint ≤ N.endpoint * Real.exp δ :=
    le_mul_of_one_le_right N.endpoint_pos.le (Real.one_le_exp hδ.le)
  have hr : 4 / Λ < SelectedSlowAxis.axisRadius N δ ^ 2 :=
    he.trans_lt (SelectedSlowAxis.collar_lt_square N δ)
  apply zero_of_initial_profiles F.family hΛ (SelectedSlowAxis.basePressure_smooth hp hP0)
    hsmall Q rfl hf hu hp0
  · filter_upwards [hn] with q hq
    exact (SelectedSlowAxis.fromNatural_base_values hp hP0 F hΛ hsmall hσ
      hT hδ hδT κ hq.1.1.le hq.2).1
  · filter_upwards [hn] with q hq
    exact (SelectedSlowAxis.fromNatural_base_values hp hP0 F hΛ hsmall hσ
      hT hδ hδT κ hq.1.1.le hq.2).2.1
  · filter_upwards [hn, hdomain] with q hq hqη
    exact hierarchy_flux_zero E hT hδ hδT κ (SelectedSlowAxis.basePressure_smooth hp hP0)
      C ⟨hq.1.1, hq.1.2.trans hr⟩ hqη
  · filter_upwards [hn] with q hq
    exact (SelectedSlowAxis.fromNatural_base_values hp hP0 F hΛ hsmall hσ
      hT hδ hδT κ hq.1.1.le hq.2).2.2.2

end Natural

end NavierStokes.NaturalCoefficientBridge
