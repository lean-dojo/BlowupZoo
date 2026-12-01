/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Profiles.Heat.HeatedOutgoing
import NavierStokes.Profiles.Terminal.EdgeFactor
import NavierStokes.Profiles.Residual.Leading.Stress
import NavierStokes.Profiles.Heat.Switch.Cone
import NavierStokes.Profiles.Terminal.Cone
import NavierStokes.Profiles.Heat.Switch.HistoryDerivatives
import NavierStokes.Profiles.Heat.Tail.HistoryLimits
import CAS.ExactTactic
import PDE.Analysis.Calculus.Prod.SliceDerivative
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# Compensated histories and the terminal backward stress

The switch cone of the heated outgoing profile is stated through forward stresses built from
angular, energy and pressure histories. On the terminal interval the compensated profile is the heat
tail `K f_o`, and there those forward stresses are the backward integrals (A.46) of Lemma A.8. The
weights `2X T_θ` and `√(2X) T_z` have log-radius derivatives equal to the leading residuals, and
they vanish at radial infinity by the moment identities, so they equal the backward tails.
Continuity then carries the identification to the closed range `-1 ≤ η ≤ 1`.

## Main results

* `forward_stresses_eq_profile`: on the closed terminal interval the forward stresses and shear
  equal the profile ones.
* `terminal_forward_cone`: the strict switch cone on the terminal interval, with the cone
  variables of Proposition A.10.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma A.8: on the terminal interval the forward stresses are the backward integrals (A.46).
-/

open NavierStokes.TerminalCompensation (Coeff)

noncomputable section

namespace NavierStokes.TerminalHistoryBridge

open Set Filter Function MeasureTheory PDE
open scoped Topology ContDiff
open OutgoingProfile (Profile)
open HeatedOutgoing (CompensationWitness)
open HeatTailHistoryLimits (angularHistory energyHistory powerHistory angularHistory_integrable)

open TerminalCone (shift)

export HeatTailHistoryLimits (split_positive_integral)

/-- The compensated angular profile `E` pulled back to physical variables with the similarity weight
`q^{-A}`. -/
noncomputable def physicalAngular (F : Profile) (XR : ℝ) (c : ℝ → Coeff) :
    SimilarityProfile.PhysicalProfile :=
  SimilarityProfile.pullback F.data.h (-TerminalPressure.amplitudeExponent F.data.h)
    (HeatedOutgoing.E F XR c)

/-- The compensated pressure profile `Π` pulled back to physical variables with the weight
`q^{-2A}`. -/
noncomputable def physicalPressure (F : Profile) (XR : ℝ) (c : ℝ → Coeff) :
    SimilarityProfile.PhysicalProfile :=
  SimilarityProfile.pullback F.data.h (-2*TerminalPressure.amplitudeExponent F.data.h)
    (HeatedOutgoing.Pi F XR c)

/-- On the full switched interval the physical angular velocity is the terminal product `K f_o` of
the heat carrier and the outgoing taper. -/
theorem physicalAngular_eq_terminal (F : Profile) {XR : ℝ} (hXR : 0 < XR)
    (c : ℝ → Coeff) {p : SimilarityProfile.PhysicalPoint}
    (ht : p.1 < 1) (hs : 0 < p.2.1)
    (hfull : 1 / 2 ≤ Real.log (SimilarityProfile.X F.data.h p /
      OutgoingDilation.switchRadius F XR) + 1 / 5) :
    physicalAngular F XR c p =
      TerminalStress.physicalHeat (normalization F XR) (1+F.data.h) p *
        TerminalPressure.outgoingTaper F.data (shift F XR)
            (Real.log (SimilarityProfile.X F.data.h p)) := by
  have hK := OutgoingDilation.switchRadius_pos F XR hXR
  have hX := div_pos hs (SimilarityProfile.q_pos F.data.h_pos F.data.h_lt_half ht)
  unfold physicalAngular SimilarityProfile.pullback SimilarityProfile.inner
  rw [HeatedOutgoing.E_after_switch F XR c (SimilarityProfile.eta F.data.h p)
    (SimilarityProfile.X F.data.h p) hXR (HeatedOutgoing.full_switch_above_radius hK hX hfull)]
  exact TerminalPressure.physicalEdit_eq_released_carrier F.data hK ht hs hfull

/-- The switch clock `log(X/X_s) + 1/5` increases with the regular radius `s`, so the full-switch
condition persists at larger radii. -/
private theorem switchClock_mono {F : Profile} {XR : ℝ} (hXR : 0 < XR)
    {p : SimilarityProfile.PhysicalPoint} (ht : p.1 < 1) (hs : 0 < p.2.1) {u : ℝ}
    (hu : p.2.1 ≤ u) :
    Real.log (SimilarityProfile.X F.data.h p / OutgoingDilation.switchRadius F XR) + 1/5 ≤
      Real.log (SimilarityProfile.X F.data.h (p.1, (u, p.2.2)) /
        OutgoingDilation.switchRadius F XR) + 1/5 := by
  have hq := SimilarityProfile.q_pos F.data.h_pos F.data.h_lt_half ht
  have hK := OutgoingDilation.switchRadius_pos F XR hXR
  gcongr
  · exact div_pos (div_pos hs hq) hK
  · exact div_le_div_of_nonneg_right hu hq.le

/-- On the full switched interval the physical pressure, with its factor `q^{-2A}`, is the canonical
pressure of the terminal swirl, by a change of variables in the improper pressure integral. -/
private theorem physicalPressure_eq_terminal (F : Profile) {XR : ℝ} (hXR : 0 < XR)
    (c : ℝ → Coeff) {p : SimilarityProfile.PhysicalPoint}
    (ht : p.1 < 1) (hs : 0 < p.2.1)
    (hfull : 1 / 2 ≤ Real.log (SimilarityProfile.X F.data.h p /
      OutgoingDilation.switchRadius F XR) + 1 / 5) :
    physicalPressure F XR c p =
      TerminalPressure.outgoingPressure (normalization F XR) F.data (shift F XR) p := by
  let q := SimilarityProfile.q F.data.h p
  let η := SimilarityProfile.eta F.data.h p
  let A := TerminalPressure.amplitudeExponent F.data.h
  have hq : 0 < q := SimilarityProfile.q_pos F.data.h_pos F.data.h_lt_half ht
  have hpow : (q^(-A))^2 = q^(-2*A) := by
    cas
  have heq : ∀ u ∈ Ioi p.2.1,
      TerminalStress.swirlCoefficient (normalization F XR) F.data.h
          (TerminalPressure.outgoingTaper F.data (shift F XR)) (p.1, (u, p.2.2)) ^ 2 =
        (q^(-2*A)/(2*q)) * HeatedOutgoing.canonicalKernel F XR c η (u/q) := by
    intro u hu
    have hup : 0 < u := hs.trans hu
    have ha := physicalAngular_eq_terminal F hXR c (p := (p.1, (u, p.2.2))) ht hup
      (hfull.trans (switchClock_mono hXR ht hs hu.le))
    change q^(-A) * HeatedOutgoing.E F XR c (u/q, η) = _ at ha
    change ((TerminalStress.physicalHeat (normalization F XR) (1+F.data.h) (p.1, (u, p.2.2)) *
      TerminalPressure.outgoingTaper F.data (shift F XR)
        (Real.log (SimilarityProfile.X F.data.h (p.1, (u, p.2.2))))) / Real.sqrt (2*u))^2 = _
    rw [← ha, div_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2*u), hpow]
    unfold HeatedOutgoing.canonicalKernel
    cas
  have hi := setIntegral_congr_fun (μ := volume) measurableSet_Ioi heq
  change q^(-2*A) * (-(1/2 : ℝ) * ∫ u in Ioi (p.2.1/q),
      HeatedOutgoing.canonicalKernel F XR c η u) =
    -(∫ u in Ioi p.2.1, TerminalStress.swirlCoefficient (normalization F XR) F.data.h
      (TerminalPressure.outgoingTaper F.data (shift F XR)) (p.1, (u, p.2.2))^2)
  rw [hi, integral_const_mul, OutgoingDilation.integral_dilate_Ioi
    (HeatedOutgoing.canonicalKernel F XR c η) q p.2.1 hq]
  cas

/-! ## The forward stress on the switched tail -/

/-- The angular stress of the switch-cone normalization in log radius, `F (X Q_s / L - a)` with
`F = E/√(2X)`. -/
noncomputable def forwardTheta (F : Profile) (XR : ℝ) (c : ℝ → Coeff)
    (p : ℝ × ℝ) : ℝ :=
  HeatSwitchCone.logE F XR c p / Real.sqrt (2 * XR * Real.exp p.1) *
    (XR * Real.exp p.1 * HeatSwitchCone.Qs F XR c p /
      CoordinateAlgebra.L F.data.h p.2 - HeatSwitchCone.radialA F XR c p)

/-- The axial stress of the switch-cone normalization in log radius, `X N_s / (L √(2X))`. -/
noncomputable def forwardAxial (F : Profile) (XR : ℝ) (c : ℝ → Coeff)
    (p : ℝ × ℝ) : ℝ :=
  XR * Real.exp p.1 * HeatSwitchCone.Ns F XR c p /
    (CoordinateAlgebra.L F.data.h p.2 * Real.sqrt (2 * XR * Real.exp p.1))

/-- The terminal interval starts after the core endpoint. -/
theorem terminalStart_after_endpoint (F : Profile) :
    F.data.core.endpoint < TerminalCone.terminalStart F.data := by
  have hr := OutgoingTail.releaseStart_gt_flattenEnd F.data
  have ht := OutgoingTail.tailStart_gt_release F.data
  dsimp only [TerminalCone.terminalStart]
  have hf := OutgoingTail.flattenEnd_gt_core F.data
  linarith

/-- After the core endpoint the radial coefficient `b_s` vanishes, as in the proof of Proposition
A.10. -/
theorem radialB_after_endpoint (F : Profile) (XR : ℝ) (c : ℝ → Coeff)
    {p : ℝ × ℝ} (hp : F.data.core.endpoint < p.1) :
    HeatSwitchCone.radialB F XR c p = 0 := by
  have he : (fun y ↦ F.logU (y, p.2)) =ᶠ[𝓝 p.1] fun _ ↦ 0 := by
    filter_upwards [Ioi_mem_nhds hp] with y hy
    exact F.logU_after p.2 hy.le
  rw [HeatSwitchCone.radialB, OutgoingHistories.dY_eq_deriv F.logU_contDiff,
    he.deriv_eq, deriv_const, mul_zero, zero_div]

/-- On the terminal interval the switch-cone shear `a` equals the terminal shear ratio of (A.56). -/
private theorem radialA_eq_profileSpeed (F : Profile) {XR C : ℝ}
    (w : CompensationWitness F XR C) {y η : ℝ}
    (hy : TerminalCone.terminalStart F.data < y)
    (hη : η ∈ HeatedOutgoing.parameterDomain) :
    HeatSwitchCone.radialA F XR w.coefficients (y, η) =
      TerminalEdgeFactor.profileSpeed (normalization F XR) F.data (shift F XR)
        (TerminalCone.profilePoint F y η) := by
  let g : ℝ → ℝ := fun v ↦ TerminalEdgeFactor.profileAngularVelocity
    (normalization F XR) F.data (shift F XR) (η, OutgoingTail.tailEnd F.data-v)
  have he : (fun v ↦ HeatSwitchCone.logE F XR w.coefficients (v, η)) =ᶠ[𝓝 y] g := by
    filter_upwards [Ioi_mem_nhds hy] with v hv
    exact TerminalCone.E_eq_profileAngularVelocity F w.coefficients w.radius_pos hv.le hη
  have hd := ((TerminalEdgeFactor.profileAngularVelocity_hasDerivAt_edge
    (normalization F XR) F.data (shift F XR) η (OutgoingTail.tailEnd F.data-y)).comp y
      ((hasDerivAt_id y).const_sub (OutgoingTail.tailEnd F.data)))
  have hC : 0 < normalization F XR := TerminalPressure.releasedNormalization_pos F.data
    (OutgoingDilation.switchRadius_pos F XR w.radius_pos)
  have hev : HeatSwitchCone.logE F XR w.coefficients (y, η) = g y := he.self_of_nhds
  change HeatSwitchCone.radialA F XR w.coefficients (y, η) =
    TerminalEdgeFactor.profileSpeed (normalization F XR) F.data (shift F XR)
      (η, OutgoingTail.tailEnd F.data-y)
  rw [HeatSwitchCone.radialA, he.deriv_eq, hev,
    TerminalEdgeFactor.profileSpeed_eq_log_deriv hC F.data (shift F XR) η
      (OutgoingTail.tailEnd F.data-y) hη,
    (TerminalEdgeFactor.profileAngularVelocity_hasDerivAt_edge
      (normalization F XR) F.data (shift F XR) η (OutgoingTail.tailEnd F.data-y)).deriv]
  change 1-2*deriv g y/g y = _
  have hdg : deriv g y = _ := hd.deriv
  rw [hdg]
  dsimp only [g, Function.comp_def, TerminalCone.profilePoint, TerminalCone.edgeDistance]
  ring

/-- Past the core endpoint the switch-cone variables are `P_c = a + T_θ/F` and `J_c = T_z/F`, with
`F = E/√(2X)`. -/
private theorem forward_normalization (F : Profile) {XR C : ℝ}
    (w : CompensationWitness F XR C) {p : ℝ × ℝ}
    (hp : F.data.core.endpoint < p.1)
    (hη : p.2 ∈ HeatedOutgoing.parameterDomain)
    (hQ : HeatSwitchCone.Qs F XR w.coefficients p ≠ 0) :
    HeatSwitchCone.normalP F XR w.coefficients p =
      HeatSwitchCone.radialA F XR w.coefficients p +
        forwardTheta F XR w.coefficients p /
          (HeatSwitchCone.logE F XR w.coefficients p / Real.sqrt (2*XR*Real.exp p.1)) ∧
    HeatSwitchCone.normalJ F XR w.coefficients p =
      forwardAxial F XR w.coefficients p /
        (HeatSwitchCone.logE F XR w.coefficients p / Real.sqrt (2*XR*Real.exp p.1)) := by
  have hE : HeatSwitchCone.logE F XR w.coefficients p ≠ 0 :=
    (w.positive p.2 (XR*Real.exp p.1) hη (mul_pos w.radius_pos (Real.exp_pos _))).ne'
  have hR : Real.sqrt (2*XR*Real.exp p.1) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) w.radius_pos) (Real.exp_pos _))).ne'
  have hL : CoordinateAlgebra.L F.data.h p.2 ≠ 0 :=
    (CoordinateAlgebra.L_pos F.data.h_pos.le F.data.h_lt_half
      (TerminalEdgeFactor.eta_sq_le_one hη)).ne'
  simp only [HeatSwitchCone.normalP, HeatSwitchCone.normalJ, HeatSwitchCone.sourceC,
    HeatSwitchCone.sourceJ, radialB_after_endpoint F XR w.coefficients hp,
    zero_mul, zero_div, sub_zero, mul_one, add_zero]
  unfold forwardTheta forwardAxial HeatSwitchCone.stressScale HeatSwitchCone.ratio
  generalize Real.sqrt (2*XR*Real.exp p.1) = r at *
  constructor <;> cas

/-! ## Exact change from logarithmic to physical histories -/

/-- The change of variables `u = X_R e^t` turning an integral over `(0, X_R e^y]` into one over
`(-∞, y]`. -/
theorem integral_log_radius (f : ℝ → ℝ) {XR : ℝ} (hXR : 0 < XR) (y : ℝ) :
    (∫ u in Ioc 0 (XR*Real.exp y), f u) =
      XR * ∫ t in Iic y, Real.exp t * f (XR*Real.exp t) := by
  calc
    _ = ∫ u in Ioc 0 (XR*Real.exp y), (fun v ↦ f (XR*v)) (u/XR) := by grind
    _ = XR * ∫ v in Ioc 0 (Real.exp y), f (XR*v) := by
      simpa only [mul_div_cancel_left₀ _ hXR.ne'] using
        OutgoingDilation.integral_dilate_Ioc (fun v ↦ f (XR*v)) XR (XR*Real.exp y) hXR
    _ = _ := by
      rw [← Real.image_exp_Iic,
        integral_image_eq_integral_abs_deriv_smul measurableSet_Iic
          (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn]
      simp only [abs_of_pos (Real.exp_pos _), smul_eq_mul]

/-- The angular history at radius `X_R e^y` is `X_R √(2 X_R)` times the log-radius history `logI`.
-/
private theorem angularHistory_eq_logI (F : Profile) {XR : ℝ} (hXR : 0 < XR)
    (c : ℝ → Coeff) {η : ℝ} (hη : η ∈ HeatedOutgoing.parameterDomain) (y : ℝ) :
    angularHistory F XR c η (XR*Real.exp y) =
      (XR*Real.sqrt (2*XR))*HeatSwitchCone.logI F XR c (y, η) := by
  unfold angularHistory
  rw [integral_log_radius _ hXR, (HeatSwitchCone.logI_eq_past_integral F hXR c hη y).2]
  have he : (∫ t in Iic y, Real.exp t * HeatedOutgoing.H F XR c (XR*Real.exp t, η)) =
      Real.sqrt (2*XR) * ∫ t in Iic y,
        Real.exp (3*t/2)*HeatSwitchCone.logE F XR c (t, η) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Iic
    intro t _
    dsimp only
    rw [HeatedOutgoing.H, HeatedOutgoing.sqrt_radius_exp XR]
    unfold HeatSwitchCone.logE
    rw [show 3*t/2=t+t/2 by ring, Real.exp_add]
    ring
  rw [he]
  ring

/-- The energy history at radius `X_R e^y` is `X_R` times the log-radius history `logS`. -/
private theorem energyHistory_eq_logS (F : Profile) {XR : ℝ} (hXR : 0 < XR)
    (c : ℝ → Coeff) {η : ℝ} (hη : η ∈ HeatedOutgoing.parameterDomain) (y : ℝ) :
    energyHistory F XR c η (XR*Real.exp y) = XR*HeatSwitchCone.logS F XR c (y, η) := by
  unfold energyHistory
  rw [integral_log_radius _ hXR, (HeatSwitchCone.logS_eq_past_integral F hXR c hη y).2]
  congr 1
  apply setIntegral_congr_fun measurableSet_Iic
  intro t _
  simp only [HeatedOutgoing.energyDensity, HeatSwitchCone.logE, HeatedOutgoing.U,
    OutgoingDilation.U, OutgoingProfile.Profile.U, mul_div_cancel_left₀ _ hXR.ne', Real.log_exp]

open HeatSwitchCone (logE logI logS logPi)
open ProfileHistories (radialPartial parameterPartial)

/-- The derivative in `η`, taken within the closed parameter interval. -/
noncomputable def etaDerivative (G : (ℝ × ℝ) → ℝ) (p : ℝ × ℝ) : ℝ :=
  derivWithin (fun η ↦ G (p.1, η)) HeatedOutgoing.parameterDomain p.2

/-- The angular moment stock `(1-h) I - A_z η ∂_η I - e^{3y/2} E` in log radius. -/
noncomputable def thetaStock (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (p : ℝ × ℝ) : ℝ :=
  (1-F.data.h)*logI F XR c p - StressAlgebra.axialExponent F.data.h*p.2*
    etaDerivative (logI F XR c) p - Real.exp (3*p.1/2)*logE F XR c p

/-- The weighted angular stress `2X T_θ` written through the log-radius histories, before its
identification. -/
noncomputable def thetaWeight (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (p : ℝ × ℝ) : ℝ :=
  (XR*Real.sqrt (2*XR))*thetaStock F XR c p / CoordinateAlgebra.L F.data.h p.2 +
    Real.sqrt (2*XR)*Real.exp (p.1/2)*
      (2*radialPartial (logE F XR c) p-logE F XR c p)

/-- The weighted axial stress `√(2X) T_z` written through the log-radius histories, before its
identification. -/
noncomputable def axialWeight (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (p : ℝ × ℝ) : ℝ :=
  (XR*(4*F.data.h*p.2*logS F XR c p - StressAlgebra.coordinateFactor p.2*
    etaDerivative (logS F XR c) p) + XR*Real.exp p.1*
    (4*StressAlgebra.velocityExponent F.data.h*p.2*logPi F XR c p -
      StressAlgebra.coordinateFactor p.2*etaDerivative (logPi F XR c) p)) /
        CoordinateAlgebra.L F.data.h p.2

/-- The leading angular residual `R_θ` of the compensated profile, in log radius. -/
noncomputable def angularResidual (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (p : ℝ × ℝ) : ℝ :=
  (StressAlgebra.velocityExponent F.data.h*logE F XR c p +
    StressAlgebra.axialExponent F.data.h*p.2*etaDerivative (logE F XR c) p +
    radialPartial (logE F XR c) p) / CoordinateAlgebra.L F.data.h p.2 -
      (2*radialPartial (radialPartial (logE F XR c)) p-logE F XR c p/2) / (XR*Real.exp p.1)

/-- The leading axial residual `R_z` of the compensated profile, in log radius. -/
noncomputable def axialResidual (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (p : ℝ × ℝ) : ℝ :=
  (-4*StressAlgebra.velocityExponent F.data.h*p.2*logPi F XR c p +
    StressAlgebra.coordinateFactor p.2*etaDerivative (logPi F XR c) p -
    p.2*logE F XR c p^2) / CoordinateAlgebra.L F.data.h p.2

/-- The log-radius derivative of the angular weight is `-X √(2X) R_θ`, the integrand of the backward
formula (A.46). -/
private theorem thetaWeight_hasDerivAt (F : Profile) {XR C : ℝ} (w : CompensationWitness F XR C)
    {p : ℝ × ℝ} (hp : p.2 ∈ Ioo (-1) 1) :
    HasDerivAt (fun y ↦ thetaWeight F XR w.coefficients (y, p.2))
      (-(XR*Real.exp p.1)*Real.sqrt (2*(XR*Real.exp p.1))*angularResidual F XR w.coefficients p)
          p.1 := by
  have hm : p ∈ HeatSwitchHistoryDerivatives.interiorDomain.carrier := ⟨mem_univ _, hp⟩
  have hs := HeatSwitchHistoryDerivatives.logE_contDiffOn F w
  have he :=
      ProfileHistories.radialPartial_hasDerivAt HeatSwitchHistoryDerivatives.interiorDomain hs hm
  have he' := ProfileHistories.radialPartial_hasDerivAt HeatSwitchHistoryDerivatives.interiorDomain
    (ProfileHistories.radialPartial_smooth HeatSwitchHistoryDerivatives.interiorDomain hs) hm
  have hstock : HasDerivAt (fun y ↦ thetaStock F XR w.coefficients (y, p.2))
      (-Real.exp (3*p.1/2)*(StressAlgebra.velocityExponent F.data.h*logE F XR w.coefficients p +
        StressAlgebra.axialExponent F.data.h*p.2*etaDerivative (logE F XR w.coefficients) p +
        radialPartial (logE F XR w.coefficients) p)) p.1 := by
    have hi := HeatSwitchHistoryDerivatives.logI_hasDerivAt F w p ⟨hp.1.le, hp.2.le⟩
    have him := HeatSwitchHistoryDerivatives.logI_eta_hasDerivAt F w p hp
    have hex : HasDerivAt (fun y : ℝ ↦ Real.exp (3*y/2))
        (3/2*Real.exp (3*p.1/2)) p.1 := by
      cas
    have hd := ((hi.const_mul (1-F.data.h)).sub
      (him.const_mul (StressAlgebra.axialExponent F.data.h*p.2))).sub (hex.mul he)
    convert! hd using 1
    dsimp only [thetaStock, etaDerivative, StressAlgebra.velocityExponent, id_eq]
    ring
  have hx : HasDerivAt (fun y : ℝ ↦ Real.exp (y/2)) (Real.exp (p.1/2)/2) p.1 := by
    cas
  have hd := ((hstock.const_mul (XR*Real.sqrt (2*XR))).div_const
    (CoordinateAlgebra.L F.data.h p.2)).fun_add
      ((hx.const_mul (Real.sqrt (2*XR))).fun_mul ((he'.const_mul 2).fun_sub he))
  convert! hd using 1
  dsimp only [thetaWeight, angularResidual, id_eq]
  rw [HeatedOutgoing.sqrt_radius_exp XR]
  have hXR := w.radius_pos
  have hL := CoordinateAlgebra.L_pos F.data.h_pos.le F.data.h_lt_half
    (TerminalEdgeFactor.eta_sq_le_one ⟨hp.1.le, hp.2.le⟩)
  cas

/-- Past the core endpoint, the log-radius derivative of the axial weight is `-X R_z`, the integrand
of (A.46). -/
private theorem axialWeight_hasDerivAt (F : Profile) {XR C : ℝ} (w : CompensationWitness F XR C)
    {p : ℝ × ℝ} (hp : p.2 ∈ Ioo (-1) 1) (hy : F.data.core.endpoint ≤ p.1) :
    HasDerivAt (fun y ↦ axialWeight F XR w.coefficients (y, p.2))
      (-(XR*Real.exp p.1)*axialResidual F XR w.coefficients p) p.1 := by
  have hs := HeatSwitchHistoryDerivatives.logS_hasDerivAt F w p ⟨hp.1.le, hp.2.le⟩
  have hsm := HeatSwitchHistoryDerivatives.logS_eta_hasDerivAt F w p hp
  have hP := HeatSwitchHistoryDerivatives.logPi_hasDerivAt F w p ⟨hp.1.le, hp.2.le⟩
  have hPm := HeatSwitchHistoryDerivatives.logPi_eta_hasDerivAt F w p hp
  have hd := ((((hs.const_mul (4*F.data.h*p.2)).fun_sub
    (hsm.const_mul (StressAlgebra.coordinateFactor p.2))).const_mul XR).fun_add
    (((Real.hasDerivAt_exp p.1).const_mul XR).fun_mul
      ((hP.const_mul (4*StressAlgebra.velocityExponent F.data.h*p.2)).fun_sub
        (hPm.const_mul (StressAlgebra.coordinateFactor p.2))))).div_const
          (CoordinateAlgebra.L F.data.h p.2)
  convert! hd using 1
  dsimp only [axialWeight, axialResidual, etaDerivative]
  rw [F.logU_after p.2 hy]
  unfold StressAlgebra.velocityExponent
  ring

/-- Past the core endpoint the angular weight is `2X` times the forward angular stress. -/
private theorem thetaWeight_eq_forward (F : Profile) {XR C : ℝ} (w : CompensationWitness F XR C)
    {p : ℝ × ℝ} (hp : p.2 ∈ Ioo (-1) 1) (hy : F.data.core.endpoint ≤ p.1) :
    thetaWeight F XR w.coefficients p =
      2*(XR*Real.exp p.1)*forwardTheta F XR w.coefficients p := by
  have he := ProfileHistories.radialPartial_hasDerivAt
    HeatSwitchHistoryDerivatives.interiorDomain (HeatSwitchHistoryDerivatives.logE_contDiffOn F w)
      (show p ∈ HeatSwitchHistoryDerivatives.interiorDomain.carrier from ⟨mem_univ _, hp⟩)
  have hE : logE F XR w.coefficients p ≠ 0 :=
    (w.positive p.2 (XR*Real.exp p.1) ⟨hp.1.le, hp.2.le⟩
        (mul_pos w.radius_pos (Real.exp_pos _))).ne'
  have hL : CoordinateAlgebra.L F.data.h p.2 ≠ 0 :=
    (CoordinateAlgebra.L_pos F.data.h_pos.le F.data.h_lt_half
      (TerminalEdgeFactor.eta_sq_le_one ⟨hp.1.le, hp.2.le⟩)).ne'
  have hR : Real.sqrt (2*XR) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos (by norm_num) w.radius_pos)).ne'
  have hR2 := Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ)≤2) w.radius_pos.le)
  unfold thetaWeight forwardTheta HeatSwitchCone.radialA thetaStock etaDerivative
  simp only [HeatSwitchCone.Qs, OutgoingHistories.W_after_endpoint F.data F.amp_contDiff p.2 hy,
    OutgoingHistories.J_after_endpoint F.reset F.amp p.2 hy,
    OutgoingHistories.dEta_J_after_endpoint F.reset F.amp_contDiff p.2 hy, mul_zero, sub_zero,
        add_zero]
  rw [he.deriv,
    show 2*XR*Real.exp p.1=2*(XR*Real.exp p.1) by ring, HeatedOutgoing.sqrt_radius_exp XR,
    show 3*p.1/2=p.1+p.1/2 by ring, Real.exp_add]
  have hex : Real.exp p.1 = Real.exp (p.1/2)^2 := by
    cas
  cas using hR2 hex

/-- Past the core endpoint the axial weight is `√(2X)` times the forward axial stress. -/
private theorem axialWeight_eq_forward (F : Profile) {XR C : ℝ} (w : CompensationWitness F XR C)
    {p : ℝ × ℝ} (hy : F.data.core.endpoint ≤ p.1) :
    axialWeight F XR w.coefficients p =
      Real.sqrt (2*XR*Real.exp p.1)*forwardAxial F XR w.coefficients p := by
  have hR : Real.sqrt (2*XR*Real.exp p.1) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) w.radius_pos) (Real.exp_pos _))).ne'
  unfold axialWeight forwardAxial etaDerivative
  simp only [HeatSwitchCone.Ns, OutgoingHistories.M_after_endpoint F.data F.amp p.2 hy,
    OutgoingHistories.dEta_M_after_endpoint F.data F.amp_contDiff p.2 hy,
    show F.logU p = 0 from F.logU_after p.2 hy, mul_zero, sub_zero, zero_div, add_zero, zero_add]
  generalize Real.sqrt (2*XR*Real.exp p.1) = r at *
  by_cases hL : CoordinateAlgebra.L F.data.h p.2 = 0
  · simp [hL]
  field_simp [hR, hL, Real.exp_ne_zero]; ring

/-! ## Physical derivatives of logarithmic profiles -/

/-- The log-radius point `(log(X/X_R), η)` of a radial point. -/
noncomputable def logPoint (XR : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (Real.log (p.1/XR), p.2)
/-- A log-radius profile `G` read at the radius `X`, as `G(log(X/X_R), η)`. -/
noncomputable def radialLift (XR : ℝ) (G : (ℝ × ℝ) → ℝ) (p : ℝ × ℝ) : ℝ := G (logPoint XR p)

/-- The radial lift of a smooth log-radius profile is smooth at positive radii with `|η| < 1`. -/
private theorem radialLift_contDiffAt {XR : ℝ} (hXR : 0 < XR) {G : (ℝ × ℝ) → ℝ}
    (hG : ContDiffOn ℝ ∞ G HeatSwitchHistoryDerivatives.interiorDomain.carrier)
    {p : ℝ × ℝ} (hp : 0 < p.1) (hη : p.2 ∈ Ioo (-1) 1) :
    ContDiffAt ℝ ∞ (radialLift XR G) p :=
  (hG.contDiffAt (HeatSwitchHistoryDerivatives.interiorDomain.isOpen.mem_nhds
    (show logPoint XR p ∈ HeatSwitchHistoryDerivatives.interiorDomain.carrier from
      ⟨mem_univ _, hη⟩))).comp p
    (((contDiffAt_fst.div_const XR).log (div_pos hp hXR).ne').prodMk contDiffAt_snd)

/-- `∂_X log(X/X_R) = 1/X`. -/
private theorem log_radius_hasDerivAt {XR X : ℝ} (hXR : 0 < XR) (hX : 0 < X) :
    HasDerivAt (fun x ↦ Real.log (x/XR)) (1/X) X := by cas

/-- The radial derivative of the lift is `(∂_y G)/X`. -/
private theorem radialLift_partialX {XR : ℝ} (hXR : 0 < XR) {G : (ℝ × ℝ) → ℝ}
    (hG : ContDiffOn ℝ ∞ G HeatSwitchHistoryDerivatives.interiorDomain.carrier)
    {p : ℝ × ℝ} (hp : 0 < p.1) (hη : p.2 ∈ Ioo (-1) 1) :
    SimilarityProfile.partialX (radialLift XR G) p = radialPartial G (logPoint XR p)/p.1 := by
  have hg := (hG.contDiffAt (HeatSwitchHistoryDerivatives.interiorDomain.isOpen.mem_nhds
    (show logPoint XR p ∈ HeatSwitchHistoryDerivatives.interiorDomain.carrier from
      ⟨mem_univ _, hη⟩))).differentiableAt (by simp)
  have hd := hg.hasFDerivAt.comp_hasDerivAt p.1
    ((log_radius_hasDerivAt hXR hp).prodMk (hasDerivAt_const p.1 p.2))
  have hh :=
      LeadingStress.partialX_hasDerivAt
        ((radialLift_contDiffAt hXR hG hp hη).differentiableAt (by simp))
  have he := hh.unique hd
  rw [SimilarityProfile.fderiv_inner_apply] at he
  simp only [mul_zero, add_zero, mul_one_div] at he
  exact he

/-- The `η` derivative of the lift is the `η` derivative of `G`. -/
private theorem radialLift_partialEta {XR : ℝ} (hXR : 0 < XR) {G : (ℝ × ℝ) → ℝ}
    (hG : ContDiffOn ℝ ∞ G HeatSwitchHistoryDerivatives.interiorDomain.carrier)
    {p : ℝ × ℝ} (hp : 0 < p.1) (hη : p.2 ∈ Ioo (-1) 1) :
    SimilarityProfile.partialEta (radialLift XR G) p = parameterPartial G (logPoint XR p) := by
  have hg := (hG.contDiffAt (HeatSwitchHistoryDerivatives.interiorDomain.isOpen.mem_nhds
    (show logPoint XR p ∈ HeatSwitchHistoryDerivatives.interiorDomain.carrier from
      ⟨mem_univ _, hη⟩))).differentiableAt (by simp)
  rw [SimilarityProfile.partialEta, ← deriv_prod_timeSlice _ p.1 p.2
    ((radialLift_contDiffAt hXR hG hp hη).differentiableAt (by simp))]
  exact deriv_prod_timeSlice G _ p.2 hg

/-- The second radial derivative of the lift is `(∂_y² G - ∂_y G)/X²`. -/
private theorem radialLift_partialXX {XR : ℝ} (hXR : 0 < XR) {G : (ℝ × ℝ) → ℝ}
    (hG : ContDiffOn ℝ ∞ G HeatSwitchHistoryDerivatives.interiorDomain.carrier)
    {p : ℝ × ℝ} (hp : 0 < p.1) (hη : p.2 ∈ Ioo (-1) 1) :
    SimilarityProfile.partialX (SimilarityProfile.partialX (radialLift XR G)) p =
      (radialPartial (radialPartial G) (logPoint XR p)-radialPartial G (logPoint XR p))/p.1^2 := by
  have hG' := ProfileHistories.radialPartial_smooth HeatSwitchHistoryDerivatives.interiorDomain hG
  have hl := radialLift_contDiffAt hXR hG hp hη
  have he : (fun x ↦ SimilarityProfile.partialX (radialLift XR G) (x, p.2)) =ᶠ[𝓝 p.1]
      fun x ↦ radialLift XR (radialPartial G) (x, p.2)/x := by
    filter_upwards [Ioi_mem_nhds hp] with x hx
    exact radialLift_partialX hXR hG hx hη
  have hd := ((LeadingStress.partialX_hasDerivAt
    ((radialLift_contDiffAt hXR hG' hp hη).differentiableAt (by simp))).div
      (hasDerivAt_id p.1) hp.ne').congr_of_eventuallyEq he
  have hder := LeadingStress.partialX_hasDerivAt
    ((SimilarityProfile.partialX_smoothAt hl (m := ∞) (by simp)).differentiableAt (by simp))
  rw [radialLift_partialX hXR hG' hp hη] at hd
  have hh := hder.unique hd
  exact hh.trans (by dsimp [radialLift]; cas)

/-- The radial lift of `logE` is the compensated angular profile `E`. -/
private theorem logE_radialLift (F : Profile) {XR : ℝ} (hXR : 0 < XR) (c : ℝ → Coeff)
    {p : ℝ × ℝ} (hp : 0 < p.1) : radialLift XR (logE F XR c) p = HeatedOutgoing.E F XR c p := by
  unfold radialLift logPoint logE
  dsimp only
  rw [Real.exp_log (div_pos hp hXR), mul_div_cancel₀ _ hXR.ne', Prod.mk.eta]

/-- The radial lift of `logPi` is the compensated pressure `Π`. -/
private theorem logPi_radialLift (F : Profile) {XR C : ℝ} (w : CompensationWitness F XR C)
    {p : ℝ × ℝ} (hp : 0 < p.1) (hη : p.2 ∈ HeatedOutgoing.parameterDomain) :
    radialLift XR (logPi F XR w.coefficients) p = HeatedOutgoing.Pi F XR w.coefficients p := by
  unfold radialLift
  rw [HeatSwitchCone.logPi_eq_canonical F w (logPoint XR p) hη]
  dsimp only [logPoint]
  rw [Real.exp_log (div_pos hp w.radius_pos), mul_div_cancel₀ _ w.radius_pos.ne', Prod.mk.eta]

/-- A log-radius profile lifted to radius and then pulled back to physical variables with weight
`q^b`. -/
noncomputable def physicalLog (h b XR : ℝ) (G : (ℝ × ℝ) → ℝ) : SimilarityProfile.PhysicalProfile :=
  SimilarityProfile.pullback h b (radialLift XR G)

/-- Before the singular time the similarity coordinate `η` lies in `(-1, 1)`. -/
theorem eta_mem_interior {h : ℝ} (hh : 0 < h) (hh' : h < 1 / 2)
    {p : SimilarityProfile.PhysicalPoint} (ht : p.1 < 1) :
    SimilarityProfile.eta h p ∈ Ioo (-1) 1 := by
  have he := SimilarityProfile.eta_sq_lt_one hh hh' ht
  constructor <;>
      nlinarith [sq_nonneg (SimilarityProfile.eta h p+1), sq_nonneg (SimilarityProfile.eta h p-1)]

/-- The heat operator `∂_t V - 2s ∂_s² V - 2 ∂_s V + V/(2s)` acting on the angular amplitude, in
`s = r²/2`. -/
noncomputable def amplitudeOperator (V : SimilarityProfile.PhysicalProfile)
    (p : SimilarityProfile.PhysicalPoint) : ℝ :=
  SimilarityProfile.partialT V p -
      2*p.2.1*SimilarityProfile.partialS (SimilarityProfile.partialS V) p -
    2*SimilarityProfile.partialS V p + V p/(2*p.2.1)

/-- The amplitude operator of a pulled-back log-radius profile, written through its log-radius
derivatives. -/
private theorem physicalLog_amplitudeOperator {h b XR : ℝ} (hh : 0 < h) (hh' : h < 1 / 2)
    (hXR : 0 < XR)
    {G : (ℝ × ℝ) → ℝ} (hG : ContDiffOn ℝ ∞ G HeatSwitchHistoryDerivatives.interiorDomain.carrier)
    {p : SimilarityProfile.PhysicalPoint} (ht : p.1 < 1) (hs : 0 < p.2.1) :
    amplitudeOperator (physicalLog h b XR G) p =
      SimilarityProfile.q h p^(b-1) *
        (((-b)*G (logPoint XR (SimilarityProfile.inner h p)) +
          CoordinateAlgebra.D h*SimilarityProfile.eta h p*parameterPartial G
              (logPoint XR (SimilarityProfile.inner h p)) +
          radialPartial G (logPoint XR (SimilarityProfile.inner h p))) /
            CoordinateAlgebra.L h (SimilarityProfile.eta h p) -
          (2*radialPartial (radialPartial G) (logPoint XR (SimilarityProfile.inner h p)) -
            G (logPoint XR (SimilarityProfile.inner h p))/2)/SimilarityProfile.X h p) := by
  have hq := SimilarityProfile.q_pos hh hh' ht
  have hx : 0 < (SimilarityProfile.inner h p).1 := div_pos hs hq
  have heta : (SimilarityProfile.inner h p).2 ∈ Ioo (-1) 1 := eta_mem_interior hh hh' ht
  have hd := radialLift_contDiffAt hXR hG hx heta
  have hL := SimilarityProfile.L_pos hh hh' ht
  unfold amplitudeOperator physicalLog
  rw [SimilarityProfile.partialT_pullback hh hh' ht (hd.differentiableAt (by simp)),
    SimilarityProfile.partialS_partialS_pullback hh hh' ht (hd.of_le (by simp)),
    SimilarityProfile.partialS_pullback hh hh' ht (hd.differentiableAt (by simp))]
  simp only [SimilarityProfile.pullback, SimilarityProfile.T, CoordinateAlgebra.timeCoeff]
  rw [radialLift_partialX hXR hG hx heta, radialLift_partialEta hXR hG hx heta,
    radialLift_partialXX hXR hG hx heta]
  simp only [radialLift, SimilarityProfile.inner]
  rw [← SlowExpansionResidual.q_mul_X hh hh' ht]
  dsimp only [SimilarityProfile.inner] at hx ⊢
  cas

/-- The amplitude operator of the pulled-back angular profile is `q^{-A-1}` times the angular
residual `R_θ`. -/
private theorem physicalLog_angularResidual (F : Profile) {XR C : ℝ}
    (w : CompensationWitness F XR C)
    {p : SimilarityProfile.PhysicalPoint} (ht : p.1 < 1) (hs : 0 < p.2.1) :
    amplitudeOperator (physicalLog F.data.h (-TerminalPressure.amplitudeExponent F.data.h)
      XR (logE F XR w.coefficients)) p =
      SimilarityProfile.q F.data.h p^(-TerminalPressure.amplitudeExponent F.data.h-1) *
        angularResidual F XR w.coefficients (logPoint XR (SimilarityProfile.inner F.data.h p)) := by
  rw [physicalLog_amplitudeOperator F.data.h_pos F.data.h_lt_half w.radius_pos
    (HeatSwitchHistoryDerivatives.logE_contDiffOn F w) ht hs]
  have hx : 0 < SimilarityProfile.X F.data.h p :=
    div_pos hs (SimilarityProfile.q_pos F.data.h_pos F.data.h_lt_half ht)
  have heta := eta_mem_interior F.data.h_pos F.data.h_lt_half ht
  have hp : logPoint XR (SimilarityProfile.inner F.data.h p) ∈
      HeatSwitchHistoryDerivatives.interiorDomain.carrier :=
    ⟨mem_univ _, heta⟩
  unfold angularResidual etaDerivative
  rw [HeatSwitchHistoryDerivatives.within_parameter_eq
      (HeatSwitchHistoryDerivatives.logE_contDiffOn F w) hp]
  simp only [logPoint, SimilarityProfile.inner, Real.exp_log (div_pos hx w.radius_pos),
    mul_div_cancel₀ _
        w.radius_pos.ne', TerminalPressure.amplitudeExponent, StressAlgebra.velocityExponent,
    StressAlgebra.axialExponent, CoordinateAlgebra.D, neg_neg]

/-- The axial derivative of the pulled-back pressure is `q^{-A-1}` times the axial residual `R_z`.
-/
private theorem physicalLog_axialResidual (F : Profile) {XR C : ℝ} (w : CompensationWitness F XR C)
    {p : SimilarityProfile.PhysicalPoint} (ht : p.1 < 1) (hs : 0 < p.2.1) :
    SimilarityProfile.partialZ
        (physicalLog F.data.h (-2*TerminalPressure.amplitudeExponent F.data.h)
      XR (logPi F XR w.coefficients)) p =
      SimilarityProfile.q F.data.h p^(-TerminalPressure.amplitudeExponent F.data.h-1) *
        axialResidual F XR w.coefficients (logPoint XR (SimilarityProfile.inner F.data.h p)) := by
  have hq := SimilarityProfile.q_pos F.data.h_pos F.data.h_lt_half ht
  have hx : 0 < (SimilarityProfile.inner F.data.h p).1 := div_pos hs hq
  have heta : (SimilarityProfile.inner F.data.h p).2 ∈ Ioo (-1) 1 :=
    eta_mem_interior F.data.h_pos F.data.h_lt_half ht
  have hm : logPoint XR (SimilarityProfile.inner F.data.h p) ∈
      HeatSwitchHistoryDerivatives.interiorDomain.carrier :=
    ⟨mem_univ _, heta⟩
  have hg := HeatSwitchHistoryDerivatives.logPi_contDiffOn F w
  have hd := radialLift_contDiffAt w.radius_pos hg hx heta
  have hp := HeatSwitchHistoryDerivatives.logPi_hasDerivAt F w
    (logPoint XR (SimilarityProfile.inner F.data.h p)) ⟨heta.1.le, heta.2.le⟩
  have hpd :=
      ProfileHistories.radialPartial_hasDerivAt HeatSwitchHistoryDerivatives.interiorDomain hg hm
  have hpy := hpd.unique hp
  unfold physicalLog
  rw [SimilarityProfile.partialZ_pullback F.data.h_pos F.data.h_lt_half ht
      (hd.differentiableAt (by simp))]
  simp only [SimilarityProfile.pullback, SimilarityProfile.Z, CoordinateAlgebra.axialCoeff]
  rw [radialLift_partialX w.radius_pos hg hx heta, radialLift_partialEta w.radius_pos hg hx heta,
      hpy]
  unfold axialResidual etaDerivative
  rw [HeatSwitchHistoryDerivatives.within_parameter_eq hg hm]
  have hexp : -2*TerminalPressure.amplitudeExponent F.data.h-CoordinateAlgebra.D F.data.h =
      -TerminalPressure.amplitudeExponent F.data.h-1 := by
    unfold TerminalPressure.amplitudeExponent CoordinateAlgebra.D
    ring
  rw [hexp]
  simp only [radialLift, logPoint, SimilarityProfile.inner, StressAlgebra.coordinateFactor,
    StressAlgebra.velocityExponent, TerminalPressure.amplitudeExponent, CoordinateAlgebra.d]
  dsimp only [SimilarityProfile.inner] at hx
  have hL := SimilarityProfile.L_pos F.data.h_pos F.data.h_lt_half ht
  field_simp [hx.ne', hL.ne']; ring

/-- The amplitude operator depends only on the germ of the profile. -/
private theorem amplitudeOperator_congr {V W : SimilarityProfile.PhysicalProfile}
    {p : SimilarityProfile.PhysicalPoint} (he : V =ᶠ[𝓝 p] W) :
    amplitudeOperator V p = amplitudeOperator W p := by
  have hS : SimilarityProfile.partialS V =ᶠ[𝓝 p] SimilarityProfile.partialS W := by
    filter_upwards [he.fderiv (𝕜 := ℝ)] with z hz
    exact congrArg (fun A : SimilarityProfile.PhysicalPoint →L[ℝ] ℝ ↦ A (0, (1, 0))) hz
  have hSS : SimilarityProfile.partialS (SimilarityProfile.partialS V) p =
      SimilarityProfile.partialS (SimilarityProfile.partialS W) p :=
    congrArg (fun A : SimilarityProfile.PhysicalPoint →L[ℝ] ℝ ↦ A (0, (1, 0))) hS.fderiv_eq
  unfold amplitudeOperator
  rw [hSS]
  unfold SimilarityProfile.partialT SimilarityProfile.partialS
  rw [he.fderiv_eq, he.self_of_nhds]

/-- The terminal amplitude `K f_o` in physical variables. -/
noncomputable def terminalAmplitude (C : ℝ) (d : OutgoingTail.TailData) (y0 : ℝ)
    (p : SimilarityProfile.PhysicalPoint) : ℝ :=
  TerminalStress.physicalHeat C (1+d.h) p * TerminalStress.flattening d.h
    (TerminalPressure.outgoingTaper d y0) p

/-- The amplitude operator of the terminal product is the leading angular residual of the heat tail.
-/
private theorem terminalAmplitude_operator (C : ℝ) (d : OutgoingTail.TailData) (y0 : ℝ)
    {t r z : ℝ} (ht : t < 1) (hr : 0 < r) :
    amplitudeOperator (terminalAmplitude C d y0) (TerminalStress.radiusPoint t r z) =
      TerminalStress.leadingResidual C d.h (TerminalPressure.outgoingTaper d y0) t r z := by
  have hp : (TerminalStress.radiusPoint t r z).1 < 1 := ht
  have hs : 0 < (TerminalStress.radiusPoint t r z).2.1 := by
    dsimp [TerminalStress.radiusPoint]
    positivity
  have hf : ContDiffAt ℝ 2 (TerminalPressure.outgoingTaper d y0)
      (Real.log (SimilarityProfile.X d.h (TerminalStress.radiusPoint t r z))) :=
    (TerminalPressure.outgoingTaper_contDiff d y0).contDiffAt.of_le (by simp)
  have hA : ContDiffAt ℝ 2 (terminalAmplitude C d y0) (TerminalStress.radiusPoint t r z) :=
    ((TerminalStress.physicalHeat_contDiffAt C (by linarith [d.h_pos]) hp hs).of_le (by simp)).mul
      (TerminalStress.flattening_contDiffAt d.h_pos d.h_lt_half hp hs hf)
  have he := TerminalStress.terminal_radial_residual C d.h_pos d.h_lt_half ht hr hf
  change deriv (fun u ↦ terminalAmplitude C d y0 (TerminalStress.radiusPoint u r z)) t -
    (deriv (deriv (TerminalStress.radialSlice (terminalAmplitude C d y0) t z)) r +
      deriv (TerminalStress.radialSlice (terminalAmplitude C d y0) t z) r/r -
      terminalAmplitude C d y0 (TerminalStress.radiusPoint t r z)/r^2) =
        TerminalStress.leadingResidual C d.h (TerminalPressure.outgoingTaper d y0) t r z at he
  have htd : deriv (fun u ↦ terminalAmplitude C d y0 (TerminalStress.radiusPoint u r z)) t =
      SimilarityProfile.partialT (terminalAmplitude C d y0) (TerminalStress.radiusPoint t r z) :=
    (TerminalStress.timeSlice_hasDerivAt (hA.differentiableAt (by norm_num))).deriv
  rw [htd,
    TerminalStress.radialSlice_second hA,
    (TerminalStress.radialSlice_hasDerivAt (hA.differentiableAt (by norm_num))).deriv] at he
  apply Eq.trans _ he
  unfold amplitudeOperator
  dsimp only [TerminalStress.radiusPoint]
  cas

/-- On the full switched interval the pulled-back angular and pressure profiles agree near each
point with the terminal amplitude and pressure. -/
private theorem terminal_germs (F : Profile) {XR C : ℝ} (w : CompensationWitness F XR C)
    {p : SimilarityProfile.PhysicalPoint} (ht : p.1 < 1) (hs : 0 < p.2.1)
    (hfull : 1 / 2 < Real.log (SimilarityProfile.X F.data.h p /
      OutgoingDilation.switchRadius F XR) + 1 / 5) :
    physicalLog F.data.h (-TerminalPressure.amplitudeExponent F.data.h) XR
        (logE F XR w.coefficients)
        =ᶠ[𝓝 p] terminalAmplitude (normalization F XR) F.data (shift F XR) ∧
    physicalLog F.data.h (-2*TerminalPressure.amplitudeExponent F.data.h) XR
        (logPi F XR w.coefficients)
        =ᶠ[𝓝 p] TerminalPressure.outgoingPressure (normalization F XR) F.data (shift F XR) := by
  have hX := div_pos hs (SimilarityProfile.q_pos F.data.h_pos F.data.h_lt_half ht)
  have hK := OutgoingDilation.switchRadius_pos F XR w.radius_pos
  have hc : ContinuousAt (fun q ↦ Real.log (SimilarityProfile.X F.data.h q /
      OutgoingDilation.switchRadius F XR) + 1/5) p :=
    ((((SimilarityProfile.inner_smoothAt F.data.h_pos F.data.h_lt_half
        ht).continuousAt.fst).div_const _).log
      (div_pos hX hK).ne').add_const _
  have hev : ∀ᶠ q in 𝓝 p, q.1 < 1 ∧ 0 < q.2.1 ∧
      1/2 < Real.log (SimilarityProfile.X F.data.h q / OutgoingDilation.switchRadius F XR)+1/5 := by
    filter_upwards [continuousAt_fst.eventually (Iio_mem_nhds ht),
      continuousAt_snd.fst.eventually (Ioi_mem_nhds hs), hc.eventually (Ioi_mem_nhds hfull)] with q
          hqt hqs hqf
    exact ⟨hqt, hqs, hqf⟩
  constructor
  · filter_upwards [hev] with q hq
    have hx := div_pos hq.2.1 (SimilarityProfile.q_pos F.data.h_pos F.data.h_lt_half hq.1)
    unfold physicalLog SimilarityProfile.pullback
    rw [logE_radialLift F w.radius_pos w.coefficients hx]
    exact physicalAngular_eq_terminal F w.radius_pos w.coefficients hq.1 hq.2.1 hq.2.2.le
  · filter_upwards [hev] with q hq
    have hx := div_pos hq.2.1 (SimilarityProfile.q_pos F.data.h_pos F.data.h_lt_half hq.1)
    have heta : SimilarityProfile.eta F.data.h q ∈ HeatedOutgoing.parameterDomain :=
      Ioo_subset_Icc_self (eta_mem_interior F.data.h_pos F.data.h_lt_half hq.1)
    unfold physicalLog SimilarityProfile.pullback
    rw [logPi_radialLift F w hx heta]
    exact physicalPressure_eq_terminal F w.radius_pos w.coefficients hq.1 hq.2.1 hq.2.2.le

/-! ## Vanishing constants at infinity from the moment identities -/

/-- The power history satisfies `(1-h) I_pow(X) = X H_pow(X)`. -/
private theorem powerHistory_identity (F : Profile) {XR X : ℝ} (hXR : 0 < XR) (hX : 0 < X) :
    (1-F.data.h)*powerHistory F XR X = X*OutgoingDilation.powerH F XR X := by
  have he : powerHistory F XR X = HeatTailHistoryLimits.angularAmplitude F XR *
      ∫ u in Ioc 0 X, u^(-F.data.h) := by
    unfold powerHistory
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦
        HeatTailHistoryLimits.powerH_eq F hXR hu.1
  rw [he, HeatTailHistoryLimits.powerH_eq F hXR hX,
    ← intervalIntegral.integral_of_le hX.le,
    integral_rpow (Or.inl (by linarith [F.data.h_lt_half] : -1 < -F.data.h)),
    Real.zero_rpow (by linarith [F.data.h_lt_half] : -F.data.h+1 ≠ 0), sub_zero,
    Real.rpow_add_one hX.ne']
  rw [show -F.data.h+1=1-F.data.h by ring]
  field_simp [F.data.one_sub_h_pos.ne']

/-- The log-radius point of `X_R e^y` is `y`. -/
private theorem logPoint_radius {XR : ℝ} (hXR : 0 < XR) (y η : ℝ) :
    logPoint XR (XR*Real.exp y, η) = (y, η) := by
  simp only [logPoint, mul_div_cancel_left₀ _ hXR.ne', Real.log_exp]

/-- A function of `η` that agrees on `(-1, 1)` with `k G(y, ·)`, for `G` smooth on the interior
domain, has derivative `k ∂_η G(y, η)`. -/
private theorem deriv_eq_etaDerivative {G : (ℝ × ℝ) → ℝ}
    (hG : ContDiffOn ℝ ∞ G HeatSwitchHistoryDerivatives.interiorDomain.carrier) {f : ℝ → ℝ}
    (k : ℝ) {y η : ℝ} (hη : η ∈ Ioo (-1) 1) (hf : ∀ t ∈ Ioo (-1) 1, f t = k * G (y, t)) :
    deriv f η = k * etaDerivative G (y, η) := by
  have hm : (y, η) ∈ HeatSwitchHistoryDerivatives.interiorDomain.carrier := ⟨mem_univ _, hη⟩
  have hd := (ProfileHistories.parameterPartial_hasDerivAt
    HeatSwitchHistoryDerivatives.interiorDomain hG hm).const_mul k
  rw [(hd.congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioo.mem_nhds hη) hf)).deriv,
    etaDerivative, HeatSwitchHistoryDerivatives.within_parameter_eq hG hm]

/-- The radial derivative `X ∂_X H` of the angular amplitude, in log-radius terms. -/
private theorem H_log_derivative (F : Profile) {XR C : ℝ} (w : CompensationWitness F XR C)
    {η : ℝ} (hη : η ∈ Ioo (-1) 1) (y : ℝ) :
    (XR*Real.exp y)*deriv (fun u ↦ HeatedOutgoing.H F XR w.coefficients (u, η)) (XR*Real.exp y) =
      Real.sqrt (2*XR)*Real.exp (y/2)*
        (radialPartial (logE F XR w.coefficients) (y, η)+logE F XR w.coefficients (y, η)/2) := by
  let X := XR*Real.exp y
  have hX : 0 < X := mul_pos w.radius_pos (Real.exp_pos _)
  have hg := HeatSwitchHistoryDerivatives.logE_contDiffOn F w
  have he := LeadingStress.partialX_hasDerivAt
    ((radialLift_contDiffAt w.radius_pos hg (p := (X, η)) hX hη).differentiableAt (by simp))
  rw [radialLift_partialX w.radius_pos hg hX hη] at he
  have hsqrt : HasDerivAt (fun u ↦ Real.sqrt (2 * u)) (1 / Real.sqrt (2 * X)) X := by
    cas
  have hd := hsqrt.fun_mul he
  have hev : (fun u ↦ HeatedOutgoing.H F XR w.coefficients (u, η)) =ᶠ[𝓝 X]
      fun u ↦ Real.sqrt (2*u)*radialLift XR (logE F XR w.coefficients) (u, η) := by
    filter_upwards [Ioi_mem_nhds hX] with u hu
    rw [logE_radialLift F w.radius_pos w.coefficients (p := (u, η)) hu]
    rfl
  rw [(hd.congr_of_eventuallyEq hev).deriv]
  change X*(_*radialLift XR (logE F XR w.coefficients) (X, η) +
    Real.sqrt (2*X)*(radialPartial (logE F XR w.coefficients) (logPoint XR (X, η))/X)) = _
  rw [radialLift, logPoint_radius w.radius_pos y η]
  rw [← HeatedOutgoing.sqrt_radius_exp XR y]
  change X*(_*logE F XR w.coefficients (y, η) +
    Real.sqrt (2*X)*(radialPartial (logE F XR w.coefficients) (y, η)/X)) =
      Real.sqrt
          (2*X)*(radialPartial (logE F XR w.coefficients) (y, η)+logE F XR w.coefficients (y, η)/2)
  cas

/-- The angular weight in terms of the angular history, its power counterpart and the amplitude `H`,
the form used for the moment identities of Lemma A.8. -/
private theorem thetaWeight_eq_moments (F : Profile) {XR C : ℝ} (w : CompensationWitness F XR C)
    {η : ℝ} (hη : η ∈ Ioo (-1) 1) (y : ℝ) :
    thetaWeight F XR w.coefficients (y, η) =
      ((1-F.data.h)*(angularHistory F XR w.coefficients η (XR*Real.exp y)-powerHistory F XR
          (XR*Real.exp y)) -
        StressAlgebra.axialExponent F.data.h*η*
          deriv (fun t ↦ angularHistory F XR w.coefficients t (XR*Real.exp y)) η -
        (XR*Real.exp y)*(HeatedOutgoing.H F XR w.coefficients (XR*Real.exp y, η)-
          OutgoingDilation.powerH F XR (XR*Real.exp y))) / CoordinateAlgebra.L F.data.h η -
        2*HeatedOutgoing.H F XR w.coefficients (XR*Real.exp y, η) +
        2*((XR*Real.exp y)*deriv (fun u ↦ HeatedOutgoing.H F XR w.coefficients (u, η))
            (XR*Real.exp y)) := by
  have hpower := powerHistory_identity F w.radius_pos (mul_pos w.radius_pos (Real.exp_pos y))
  rw [angularHistory_eq_logI F w.radius_pos w.coefficients ⟨hη.1.le, hη.2.le⟩,
    deriv_eq_etaDerivative (HeatSwitchHistoryDerivatives.logI_contDiffOn F w) _ hη fun _ ht ↦
      angularHistory_eq_logI F w.radius_pos w.coefficients (Ioo_subset_Icc_self ht) y,
    H_log_derivative F w hη]
  simp only [HeatedOutgoing.H, HeatedOutgoing.sqrt_radius_exp XR]
  unfold thetaWeight thetaStock
  simp only [show 3*y/2=y+y/2 by ring, Real.exp_add]
  unfold logE
  have hL : CoordinateAlgebra.L F.data.h η ≠ 0 :=
    (CoordinateAlgebra.L_pos F.data.h_pos.le F.data.h_lt_half
      (TerminalEdgeFactor.eta_sq_le_one ⟨hη.1.le, hη.2.le⟩)).ne'
  field_simp [hL]
  linear_combination hpower

/-- The axial weight in terms of the energy and pressure histories, the form used for the moment
identities of Lemma A.8. -/
private theorem axialWeight_eq_moments (F : Profile) {XR C : ℝ} (w : CompensationWitness F XR C)
    {η : ℝ} (hη : η ∈ Ioo (-1) 1) (y : ℝ) :
    axialWeight F XR w.coefficients (y, η) =
      (4*F.data.h*η*energyHistory F XR w.coefficients η (XR*Real.exp y) -
        StressAlgebra.coordinateFactor η*deriv
            (fun t ↦ energyHistory F XR w.coefficients t (XR*Real.exp y)) η +
        4*StressAlgebra.velocityExponent
            F.data.h*η*((XR*Real.exp y)*HeatedOutgoing.Pi F XR w.coefficients (XR*Real.exp y, η)) -
        StressAlgebra.coordinateFactor
            η*((XR*Real.exp y)*deriv (fun t ↦ HeatedOutgoing.Pi F XR w.coefficients
          (XR*Real.exp y, t)) η)) / CoordinateAlgebra.L F.data.h η := by
  rw [energyHistory_eq_logS F w.radius_pos w.coefficients ⟨hη.1.le, hη.2.le⟩,
    deriv_eq_etaDerivative (HeatSwitchHistoryDerivatives.logS_contDiffOn F w) _ hη fun _ ht ↦
      energyHistory_eq_logS F w.radius_pos w.coefficients (Ioo_subset_Icc_self ht) y,
    deriv_eq_etaDerivative (k := 1) (HeatSwitchHistoryDerivatives.logPi_contDiffOn F w) hη fun t
        ht ↦ by
      rw [one_mul];
          exact (HeatSwitchCone.logPi_eq_canonical F w (y, t) (Ioo_subset_Icc_self ht)).symm,
    one_mul,
    ← HeatSwitchCone.logPi_eq_canonical F w (y, η) ⟨hη.1.le, hη.2.le⟩]
  unfold axialWeight
  ring

/-- The angular weight tends to zero at radial infinity, by the angular moment identity. -/
private theorem thetaWeight_tendsto_zero (F : Profile) {XR C : ℝ} (w : CompensationWitness F XR C)
    {η : ℝ} (hη : η ∈ Ioo (-1) 1) :
    Tendsto (fun y ↦ thetaWeight F XR w.coefficients (y, η)) atTop (𝓝 0) := by
  have hb : η ∈ HeatedOutgoing.parameterDomain := ⟨hη.1.le, hη.2.le⟩
  have hI := HeatTailHistoryLimits.angularHistory_sub_power_tendsto_zero w hb
  have hIm := HeatTailHistoryLimits.angularHistory_eta_tendsto_zero w hη
  have hH := HeatTailHistoryLimits.H_tendsto_zero F w.radius_pos w.coefficients hb
  have hHx := HeatTailHistoryLimits.mul_H_deriv_tendsto_zero F w.radius_pos w.coefficients hb
  have hHd := HeatTailHistoryLimits.mul_H_sub_powerH_tendsto_zero F w.radius_pos w.coefficients hb
  have hh :=
      (((((hI.const_mul (1-F.data.h)).sub
        (hIm.const_mul (StressAlgebra.axialExponent F.data.h*η))).sub hHd).div_const
    (CoordinateAlgebra.L F.data.h η)).sub (hH.const_mul 2)).add (hHx.const_mul 2)
  have hr : Tendsto (fun y ↦ XR*Real.exp y) atTop atTop :=
    Real.tendsto_exp_atTop.const_mul_atTop w.radius_pos
  have ht := hh.comp hr
  simp only [mul_zero, sub_zero, zero_div, add_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall fun y ↦ (thetaWeight_eq_moments F w hη y).symm

/-- The axial weight tends to zero at radial infinity, by the energy and pressure moment identities.
-/
private theorem axialWeight_tendsto_zero (F : Profile) {XR C : ℝ}
    (hF : OutgoingProfile.EnergyBalanced F) (w : CompensationWitness F XR C)
    {η : ℝ} (hη : η ∈ Ioo (-1) 1) :
    Tendsto (fun y ↦ axialWeight F XR w.coefficients (y, η)) atTop (𝓝 0) := by
  have hb : η ∈ HeatedOutgoing.parameterDomain := ⟨hη.1.le, hη.2.le⟩
  have hS := HeatTailHistoryLimits.energyHistory_tendsto_zero hF w hb
  have hSm := HeatTailHistoryLimits.energyHistory_eta_tendsto_zero hF w hη
  have hP := HeatTailHistoryLimits.mul_pressure_tendsto_zero F w.radius_pos w.coefficients hb
  have hPm := HeatTailHistoryLimits.mul_pressure_eta_tendsto_zero F w.radius_pos w.coefficients hη
  have hh :=
      (((hS.const_mul (4*F.data.h*η)).sub (hSm.const_mul (StressAlgebra.coordinateFactor η))).add
    (hP.const_mul (4*StressAlgebra.velocityExponent F.data.h*η))).sub
        (hPm.const_mul (StressAlgebra.coordinateFactor η))
    |>.div_const (CoordinateAlgebra.L F.data.h η)
  have hr : Tendsto (fun y ↦ XR*Real.exp y) atTop atTop :=
    Real.tendsto_exp_atTop.const_mul_atTop w.radius_pos
  have ht := hh.comp hr
  simp only [mul_zero, sub_zero, zero_div, add_zero] at ht
  apply ht.congr'
  exact Eventually.of_forall fun y ↦ (axialWeight_eq_moments F w hη y).symm

/-- The full-switch condition places the log radius past the terminal start. -/
private theorem full_switch_late (F : Profile) {XR X : ℝ} (hXR : 0 < XR) (hX : 0 < X)
    (hfull : 1 / 2 ≤ Real.log (X / OutgoingDilation.switchRadius F XR) + 1 / 5) :
    TerminalCone.terminalStart F.data ≤ Real.log (X/XR) := by
  have he := TerminalCone.tailTime_clock F hXR (Real.log (X/XR))
  rw [Real.exp_log (div_pos hX hXR), mul_div_cancel₀ _ hXR.ne'] at he
  unfold TerminalCone.terminalStart
  linarith

/-- The log-radius clock `log((s/q)/X_R)` in the regular variable `s`. -/
noncomputable def regularClock (q XR s : ℝ) : ℝ := Real.log ((s/q)/XR)
/-- The log-radius clock in the radius `r`, via `s = r²/2`. -/
noncomputable def radiusClock (q XR r : ℝ) : ℝ := regularClock q XR (r^2/2)

/-- `∂_s` of the regular clock is `1/s`. -/
private theorem regularClock_hasDerivAt {q XR s : ℝ} (hq : 0 < q) (hXR : 0 < XR) (hs : 0 < s) :
    HasDerivAt (regularClock q XR) (1/s) s := by cas

/-- `X_R e^{clock(s)} = s/q`. -/
private theorem exp_regularClock {q XR s : ℝ} (hq : 0 < q) (hXR : 0 < XR) (hs : 0 < s) :
    XR*Real.exp (regularClock q XR s) = s/q := by cas

/-- The regular clock tends to infinity with `s`. -/
private theorem regularClock_tendsto {q XR : ℝ} (hq : 0 < q) (hXR : 0 < XR) :
    Tendsto (regularClock q XR) atTop atTop :=
  Real.tendsto_log_atTop.comp ((tendsto_id.atTop_div_const hq).atTop_div_const hXR)

/-- `√(2(r²/2)/q) = r/√q`. -/
private theorem sqrt_radius_quotient {q r : ℝ} (hr : 0 < r) :
    Real.sqrt (2*(r^2/2/q)) = r/Real.sqrt q := by
  rw [show 2*(r^2/2/q)=r^2/q by ring, Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr.le]

/-- The angular weight at physical time, height and radius, with its similarity factor `q^{-h}`. -/
noncomputable def physicalThetaWeight (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (t z r : ℝ) : ℝ :=
  let q := SimilarityProfile.q F.data.h (t, (0, z))
  let η := SimilarityProfile.eta F.data.h (t, (0, z))
  q^(-F.data.h)*thetaWeight F XR c (radiusClock q XR r, η)

/-- The axial weight at physical time, height and regular radius `s`, with its similarity factor
`q^{-A}`. -/
noncomputable def physicalAxialWeight (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (t z s : ℝ) : ℝ :=
  let q := SimilarityProfile.q F.data.h (t, (0, z))
  let η := SimilarityProfile.eta F.data.h (t, (0, z))
  q^(-TerminalPressure.amplitudeExponent F.data.h)*axialWeight F XR c (regularClock q XR s, η)

/-- On the full switched interval, `∂_r` of the physical angular weight is `-r² R_θ`. -/
private theorem physicalThetaWeight_hasDerivAt (F : Profile) {XR C t r z : ℝ}
    (w : CompensationWitness F XR C) (ht : t < 1) (hr : 0 < r)
    (hfull : 1 / 2 < Real.log (SimilarityProfile.X F.data.h (TerminalStress.radiusPoint t r z) /
      OutgoingDilation.switchRadius F XR) + 1 / 5) :
    HasDerivAt (physicalThetaWeight F XR w.coefficients t z)
      (-(r^2*TerminalStress.leadingResidual (normalization F XR) F.data.h
        (TerminalPressure.outgoingTaper F.data (shift F XR)) t r z)) r := by
  let q := SimilarityProfile.q F.data.h (t, (0, z))
  let η := SimilarityProfile.eta F.data.h (t, (0, z))
  have hq : 0 < q := SimilarityProfile.q_pos F.data.h_pos F.data.h_lt_half ht
  have heta : η ∈ Ioo (-1) 1 := eta_mem_interior F.data.h_pos F.data.h_lt_half ht
  have hclock : HasDerivAt (radiusClock q XR) (2/r) r := by
    cas using w.radius_pos
  have hd := ((thetaWeight_hasDerivAt F w (p := (radiusClock q XR r, η)) heta).comp r
    hclock).const_mul (q^(-F.data.h))
  have hs : 0 < (TerminalStress.radiusPoint t r z).2.1 := by
    dsimp [TerminalStress.radiusPoint]
    positivity
  have hpow : q^(-F.data.h) = q^(-TerminalPressure.amplitudeExponent F.data.h-1)*q*Real.sqrt q := by
    unfold TerminalPressure.amplitudeExponent
    cas
  apply hd.congr_deriv
  rw [← terminalAmplitude_operator (normalization F XR) F.data (shift F XR) ht hr,
    ← amplitudeOperator_congr (terminal_germs F w ht hs hfull).1,
        physicalLog_angularResidual F w ht hs]
  change q^(-F.data.h) *
    ((-(XR*Real.exp (radiusClock q XR r))*Real.sqrt (2*(XR*Real.exp (radiusClock q XR r)))*
      angularResidual F XR w.coefficients (radiusClock q XR r, η))*(2/r)) =
    -(r^2*(q^(-TerminalPressure.amplitudeExponent F.data.h-1)*
      angularResidual F XR w.coefficients (radiusClock q XR r, η)))
  rw [radiusClock, exp_regularClock hq w.radius_pos (by positivity : 0 < r^2/2),
    sqrt_radius_quotient hr, hpow]
  cas

/-- On the full switched interval, `∂_s` of the physical axial weight is `-p_z`. -/
private theorem physicalAxialWeight_hasDerivAt (F : Profile) {XR C t s z : ℝ}
    (w : CompensationWitness F XR C) (ht : t < 1) (hs : 0 < s)
    (hfull : 1 / 2 < Real.log (SimilarityProfile.X F.data.h (t, (s, z)) /
      OutgoingDilation.switchRadius F XR) + 1 / 5) :
    HasDerivAt (physicalAxialWeight F XR w.coefficients t z)
      (-SimilarityProfile.partialZ
          (TerminalPressure.outgoingPressure (normalization F XR) F.data (shift F XR)) (t, (s, z)))
          s := by
  let q := SimilarityProfile.q F.data.h (t, (0, z))
  let η := SimilarityProfile.eta F.data.h (t, (0, z))
  have hq : 0 < q := SimilarityProfile.q_pos F.data.h_pos F.data.h_lt_half ht
  have heta : η ∈ Ioo (-1) 1 := eta_mem_interior F.data.h_pos F.data.h_lt_half ht
  have hx : 0 < s/q := div_pos hs hq
  have hy : F.data.core.endpoint ≤ regularClock q XR s :=
    (terminalStart_after_endpoint F).le.trans (full_switch_late F w.radius_pos hx hfull.le)
  have hd := ((axialWeight_hasDerivAt F w (p := (regularClock q XR s, η)) heta hy).comp s
    (regularClock_hasDerivAt hq w.radius_pos hs)).const_mul
        (q^(-TerminalPressure.amplitudeExponent F.data.h))
  apply hd.congr_deriv
  rw [show SimilarityProfile.partialZ (TerminalPressure.outgoingPressure (normalization F XR) F.data
      (shift F XR)) (t, (s, z)) = q^(-TerminalPressure.amplitudeExponent F.data.h-1) *
      axialResidual F XR w.coefficients
          (logPoint XR (SimilarityProfile.inner F.data.h (t, (s, z)))) by
    unfold SimilarityProfile.partialZ
    rw [← (terminal_germs F w ht hs hfull).2.fderiv_eq]
    exact physicalLog_axialResidual F w ht hs]
  change q^(-TerminalPressure.amplitudeExponent F.data.h)*
    ((-(XR*Real.exp (regularClock q XR s))*axialResidual F XR w.coefficients
        (regularClock q XR s, η))*(1/s)) =
    -(q^(-TerminalPressure.amplitudeExponent F.data.h-1)*axialResidual F XR w.coefficients
        (regularClock q XR s, η))
  rw [exp_regularClock hq w.radius_pos hs, Real.rpow_sub_one hq.ne']
  field_simp [hq.ne', hs.ne']

/-- The physical angular weight is the backward integral `∫_r^∞ u² R_θ du` of (A.46). -/
private theorem physicalThetaWeight_eq_tail (F : Profile) {XR C t r z : ℝ}
    (w : CompensationWitness F XR C) (ht : t < 1) (hr : 0 < r)
    (hfull : 1 / 2 < Real.log (SimilarityProfile.X F.data.h (TerminalStress.radiusPoint t r z) /
      OutgoingDilation.switchRadius F XR) + 1 / 5) :
    physicalThetaWeight F XR w.coefficients t z r =
      ∫ u in Ioi r, u^2*TerminalStress.leadingResidual (normalization F XR) F.data.h
        (TerminalPressure.outgoingTaper F.data (shift F XR)) t u z := by
  have hd : ∀ u ∈ Ici r, HasDerivAt (physicalThetaWeight F XR w.coefficients t z)
      (-(u^2*TerminalStress.leadingResidual (normalization F XR) F.data.h
        (TerminalPressure.outgoingTaper F.data (shift F XR)) t u z)) u := by
    intro u hu
    change r ≤ u at hu
    apply physicalThetaWeight_hasDerivAt F w ht (hr.trans_le hu)
    exact hfull.trans_le (switchClock_mono w.radius_pos ht
      (show 0 < (TerminalStress.radiusPoint t r z).2.1 by
        dsimp [TerminalStress.radiusPoint]; positivity)
      (u := u^2/2) (by dsimp [TerminalStress.radiusPoint]; nlinarith))
  have hi : IntegrableOn (fun u ↦ u^2*TerminalStress.leadingResidual (normalization F XR) F.data.h
      (TerminalPressure.outgoingTaper F.data (shift F XR)) t u z) (Ioi r) := by
    have hi :=
        TerminalPressure.terminal_forcing_integrable (normalization F XR) (z := z) F.data.h_pos
      F.data.h_lt_half ht hr (TerminalPressure.outgoingTaper_contDiff F.data (shift F XR))
      (TerminalPressure.outgoingTaper_plateau F.data (shift F XR))
    refine IntegrableOn.congr_fun (hi.2.2.add hi.1) (fun u _ ↦ ?_) measurableSet_Ioi
    rw [TerminalStress.leadingResidual_eq_time_add, mul_add]
    rfl
  have hq := SimilarityProfile.q_pos F.data.h_pos F.data.h_lt_half (p := (t, (0, z))) ht
  have hlim := ((thetaWeight_tendsto_zero F w (eta_mem_interior F.data.h_pos F.data.h_lt_half
    (p := (t, (0, z))) ht)).comp ((regularClock_tendsto hq w.radius_pos).comp
      ((tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).atTop_div_const
          (by norm_num : (0:ℝ) < 2)))).const_mul
    (SimilarityProfile.q F.data.h (t, (0, z))^(-F.data.h))
  rw [mul_zero] at hlim
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto' hd hi.neg hlim
  rw [integral_neg] at hh
  linarith

/-- The physical axial weight is the backward integral `∫_s^∞ p_z du`. -/
private theorem physicalAxialWeight_eq_tail (F : Profile) {XR C t s z : ℝ}
    (hF : OutgoingProfile.EnergyBalanced F) (w : CompensationWitness F XR C)
    (ht : t < 1) (hs : 0 < s)
    (hfull : 1 / 2 < Real.log (SimilarityProfile.X F.data.h (t, (s, z)) /
      OutgoingDilation.switchRadius F XR) + 1 / 5) :
    physicalAxialWeight F XR w.coefficients t z s =
      ∫ u in Ioi s, SimilarityProfile.partialZ
        (TerminalPressure.outgoingPressure (normalization F XR) F.data (shift F XR))
            (t, (u, z)) := by
  have hd : ∀ u ∈ Ici s, HasDerivAt (physicalAxialWeight F XR w.coefficients t z)
      (-SimilarityProfile.partialZ
        (TerminalPressure.outgoingPressure (normalization F XR) F.data (shift F XR)) (t, (u, z)))
            u :=
    fun u hu ↦ physicalAxialWeight_hasDerivAt F w ht (hs.trans_le hu)
      (hfull.trans_le (switchClock_mono w.radius_pos ht hs hu))
  have hC : 0 < normalization F XR := TerminalCone.normalization_pos F w.radius_pos
  have hi : IntegrableOn (fun u ↦ SimilarityProfile.partialZ
      (TerminalPressure.outgoingPressure (normalization F XR) F.data (shift F XR)) (t, (u, z)))
          (Ioi s) := by
    have hr : 0 < Real.sqrt (2*s) := Real.sqrt_pos.mpr (by positivity)
    have hev :=
        (TerminalStress.logX_radial_tendsto (z := z) F.data.h_pos F.data.h_lt_half ht).eventually
      (eventually_ge_atTop (shift F XR+3))
    obtain ⟨R, hY, hR⟩ := (hev.and (eventually_ge_atTop (Real.sqrt (2*s)))).exists
    have hi := (TerminalPressure.axialBackwardStress_bound hC F.data.h_pos F.data.h_lt_half ht hr hR
      (TerminalPressure.outgoingTaper_contDiff F.data _)
          (TerminalPressure.outgoingTaper_bounds F.data _)
      (TerminalPressure.outgoingTaper_deriv_nonneg F.data _)
      (TerminalPressure.outgoingTaper_plateau F.data _) hY).1
    simpa only [TerminalPressure.outgoingPressure, Real.sq_sqrt (by positivity : 0 ≤ 2*s),
      mul_div_cancel_left₀ s (by norm_num : (2:ℝ)≠0)] using hi
  have hq := SimilarityProfile.q_pos F.data.h_pos F.data.h_lt_half (p := (t, (0, z))) ht
  have hlim := ((axialWeight_tendsto_zero F hF w (eta_mem_interior F.data.h_pos F.data.h_lt_half
    (p := (t, (0, z))) ht)).comp (regularClock_tendsto hq w.radius_pos)).const_mul
    (SimilarityProfile.q F.data.h (t, (0, z))^(-TerminalPressure.amplitudeExponent F.data.h))
  rw [mul_zero] at hlim
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto' hd hi.neg hlim
  rw [integral_neg] at hh
  linarith

/-- The forward angular stress times `q^{-A-1/2}` equals the backward terminal stress `T_θ` of
(A.46). -/
private theorem physical_forwardTheta_eq_terminal (F : Profile) {XR C t r z : ℝ}
    (w : CompensationWitness F XR C) (ht : t < 1) (hr : 0 < r)
    (hfull : 1 / 2 < Real.log (SimilarityProfile.X F.data.h (TerminalStress.radiusPoint t r z) /
      OutgoingDilation.switchRadius F XR) + 1 / 5) :
    SimilarityProfile.q F.data.h
        (TerminalStress.radiusPoint t r z)^(-TerminalPressure.amplitudeExponent F.data.h-1/2) *
      forwardTheta F XR w.coefficients
          (logPoint XR (SimilarityProfile.inner F.data.h (TerminalStress.radiusPoint t r z))) =
        TerminalStress.terminalStress (normalization F XR) F.data.h
          (TerminalPressure.outgoingTaper F.data (shift F XR)) t z r := by
  let q := SimilarityProfile.q F.data.h (t, (0, z))
  let η := SimilarityProfile.eta F.data.h (t, (0, z))
  have hq : 0 < q := SimilarityProfile.q_pos F.data.h_pos F.data.h_lt_half ht
  have heta : η ∈ Ioo (-1) 1 := eta_mem_interior F.data.h_pos F.data.h_lt_half ht
  have hx : 0 < r^2/2/q := div_pos (by positivity) hq
  have hy : F.data.core.endpoint ≤ radiusClock q XR r :=
    (terminalStart_after_endpoint F).le.trans (full_switch_late F w.radius_pos hx hfull.le)
  have hw := thetaWeight_eq_forward F w (p := (radiusClock q XR r, η)) heta hy
  have he := physicalThetaWeight_eq_tail F w ht hr hfull
  change q^(-F.data.h)*thetaWeight F XR w.coefficients (radiusClock q XR r, η) = _ at he
  unfold TerminalStress.terminalStress TerminalStress.backwardStress
  rw [← he, hw]
  change q^(-TerminalPressure.amplitudeExponent F.data.h-1/2)*
    forwardTheta F XR w.coefficients (radiusClock q XR r, η) =
    q^(-F.data.h)*(2*(XR*Real.exp (radiusClock q XR r))*forwardTheta F XR w.coefficients
        (radiusClock q XR r, η))/r^2
  rw [show -TerminalPressure.amplitudeExponent F.data.h-1/2=-F.data.h-1 by
    unfold TerminalPressure.amplitudeExponent
    ring, Real.rpow_sub_one hq.ne', radiusClock, exp_regularClock hq w.radius_pos
        (by positivity : 0 < r^2/2)]
  cas

/-- The forward axial stress times `q^{-A-1/2}` equals the backward axial stress `T_z`. The
zero-energy identity fixes the integration constant. -/
private theorem physical_forwardAxial_eq_terminal (F : Profile) {XR C t r z : ℝ}
    (hF : OutgoingProfile.EnergyBalanced F) (w : CompensationWitness F XR C) (ht : t < 1)
    (hr : 0 < r)
    (hfull : 1 / 2 < Real.log (SimilarityProfile.X F.data.h (TerminalStress.radiusPoint t r z) /
      OutgoingDilation.switchRadius F XR) + 1 / 5) :
    SimilarityProfile.q F.data.h
        (TerminalStress.radiusPoint t r z)^(-TerminalPressure.amplitudeExponent F.data.h-1/2) *
      forwardAxial F XR w.coefficients
          (logPoint XR (SimilarityProfile.inner F.data.h (TerminalStress.radiusPoint t r z))) =
        TerminalPressure.axialBackwardStress (normalization F XR) F.data.h
          (TerminalPressure.outgoingTaper F.data (shift F XR)) t z r := by
  let q := SimilarityProfile.q F.data.h (t, (0, z))
  let η := SimilarityProfile.eta F.data.h (t, (0, z))
  have hq : 0 < q := SimilarityProfile.q_pos F.data.h_pos F.data.h_lt_half ht
  have hx : 0 < r^2/2/q := div_pos (by positivity) hq
  have hy : F.data.core.endpoint ≤ radiusClock q XR r :=
    (terminalStart_after_endpoint F).le.trans (full_switch_late F w.radius_pos hx hfull.le)
  have hw := axialWeight_eq_forward F w (p := (radiusClock q XR r, η)) hy
  have he := physicalAxialWeight_eq_tail F hF w ht (by positivity : 0 < r^2/2) hfull
  change q^(-TerminalPressure.amplitudeExponent F.data.h)*axialWeight F XR w.coefficients
      (radiusClock q XR r, η) = _ at he
  unfold TerminalPressure.axialBackwardStress
  change _ = (∫ u in Ioi (r^2/2), SimilarityProfile.partialZ
    (TerminalPressure.outgoingPressure (normalization F XR) F.data (shift F XR)) (t, (u, z)))/r
  rw [← he, hw]
  change q^(-TerminalPressure.amplitudeExponent F.data.h-1/2)*
    forwardAxial F XR w.coefficients (radiusClock q XR r, η) =
    q^(-TerminalPressure.amplitudeExponent F.data.h)*
      (Real.sqrt (2*XR*Real.exp (radiusClock q XR r))*forwardAxial F XR w.coefficients
          (radiusClock q XR r, η))/r
  rw [show 2*XR*Real.exp (radiusClock q XR r)=2*(XR*Real.exp (radiusClock q XR r)) by ring,
    radiusClock, exp_regularClock hq w.radius_pos (by positivity : 0 < r^2/2),
        sqrt_radius_quotient
        hr,
    Real.rpow_sub hq, ← Real.sqrt_eq_rpow]
  cas

/-- At time `η²` and the profile radius the scale is `q = 1` and the inner point is `(X_R e^y, η)`.
-/
private theorem normalized_inner (F : Profile) {XR : ℝ} (hXR : 0 < XR) (y : ℝ)
    {η : ℝ} (hη : η ^ 2 < 1) :
    SimilarityProfile.q F.data.h (TerminalStress.radiusPoint (η^2)
      (TerminalEdgeFactor.profileRadius (shift F XR) (TerminalCone.edgeDistance F y)) η) = 1 ∧
    SimilarityProfile.inner F.data.h (TerminalStress.radiusPoint (η^2)
      (TerminalEdgeFactor.profileRadius (shift F XR) (TerminalCone.edgeDistance F y)) η) =
          (XR*Real.exp y, η) := by
  let r := TerminalEdgeFactor.profileRadius (shift F XR) (TerminalCone.edgeDistance F y)
  have hq : SimilarityProfile.q F.data.h (TerminalStress.radiusPoint (η^2) r η) = 1 :=
    PhysicalHeatCoordinates.q_normalizedSection F.data.h_pos F.data.h_lt_half hη (r^2/2)
  have he : SimilarityProfile.eta F.data.h (TerminalStress.radiusPoint (η^2) r η) = η :=
    PhysicalHeatCoordinates.eta_normalizedSection F.data.h_pos F.data.h_lt_half hη (r^2/2)
  refine ⟨hq, ?_⟩
  change (SimilarityProfile.X F.data.h (TerminalStress.radiusPoint (η^2) r η),
    SimilarityProfile.eta F.data.h (TerminalStress.radiusPoint (η^2) r η)) = _
  rw [he]
  unfold SimilarityProfile.X
  rw [hq, div_one]
  change (r^2/2, η) = _
  have hr2 : r^2 = 2*(XR*Real.exp y) := by
    rw [TerminalEdgeFactor.profileRadius_square, TerminalCone.profileS_clock F hXR]
  rw [hr2]
  congr 1
  ring

/-- For `|η| < 1` on the terminal interval, the forward stresses equal the profile stresses `T_θ`,
`T_z` of the edge chart. -/
private theorem forward_stresses_eq_profile_interior (F : Profile) {XR C y η : ℝ}
    (hF : OutgoingProfile.EnergyBalanced F) (w : CompensationWitness F XR C)
    (hy : TerminalCone.terminalStart F.data < y) (hη : η ∈ Ioo (-1) 1) :
    forwardTheta F XR w.coefficients (y, η) =
      TerminalEdgeFactor.profileAngularStress (normalization F XR) F.data (shift F XR)
          (TerminalCone.profilePoint F y η) ∧
    forwardAxial F XR w.coefficients (y, η) =
      TerminalEdgeFactor.profileAxialStress (normalization F XR) F.data (shift F XR)
          (TerminalCone.profilePoint F y η) := by
  have he2 : η^2 < 1 := TerminalCone.eta_sq_lt_one hη
  let r := TerminalEdgeFactor.profileRadius (shift F XR) (TerminalCone.edgeDistance F y)
  have hr : 0 < r := TerminalEdgeFactor.profileRadius_pos _ _
  have hn := normalized_inner F w.radius_pos y he2
  have hfull : 1/2 < Real.log (SimilarityProfile.X F.data.h (TerminalStress.radiusPoint (η^2) r η)/
      OutgoingDilation.switchRadius F XR)+1/5 := by
    have hx := congrArg Prod.fst hn.2
    change SimilarityProfile.X F.data.h (TerminalStress.radiusPoint (η^2) r η) = XR*Real.exp y at hx
    rw [hx, TerminalCone.tailTime_clock F w.radius_pos y]
    unfold TerminalCone.terminalStart at hy
    linarith
  have ht := physical_forwardTheta_eq_terminal F w he2 hr hfull
  have hz := physical_forwardAxial_eq_terminal F hF w he2 hr hfull
  rw [hn.1, hn.2, logPoint_radius w.radius_pos, Real.one_rpow, one_mul,
    TerminalCone.normalized_angularStress _ F.data _ _ he2] at ht
  rw [hn.1, hn.2, logPoint_radius w.radius_pos, Real.one_rpow, one_mul,
    TerminalCone.normalized_axialStress _ F.data _ _ he2] at hz
  exact ⟨ht, hz⟩

/-- The closed log-radius domain `ℝ × [-1, 1]`. -/
noncomputable def closedLogDomain : Set (ℝ × ℝ) := univ ×ˢ HeatedOutgoing.parameterDomain

/-- `logE`, `Q_s`, `N_s` and the shear `a` are continuous on the closed log domain. -/
private theorem scalar_fields_continuousOn (F : Profile) {XR C : ℝ}
    (w : CompensationWitness F XR C) :
    ContinuousOn (logE F XR w.coefficients) closedLogDomain ∧
    ContinuousOn (HeatSwitchCone.Qs F XR w.coefficients) closedLogDomain ∧
    ContinuousOn (HeatSwitchCone.Ns F XR w.coefficients) closedLogDomain ∧
    ContinuousOn (HeatSwitchCone.radialA F XR w.coefficients) closedLogDomain := by
  let G : (ℝ × ℝ) → HeatSwitchCone.Control × (ℝ × ℝ) :=
      fun p ↦ (HeatSwitchCone.controls F w p.2, p)
  have hd := w.smooth.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num : (-1:ℝ)<1))
    (by exact WithTop.coe_le_coe.mpr le_top)
  have hc : ContinuousOn G closedLogDomain :=
    ((continuousOn_const.prodMk (w.smooth.continuousOn.prodMk hd) :
      ContinuousOn (HeatSwitchCone.controls F w) HeatedOutgoing.parameterDomain).comp
          continuousOn_snd (fun _ ↦ And.right)).prodMk continuousOn_id
  have he :
      ContinuousOn (fun p ↦ HeatSwitchCone.value (HeatSwitchCone.freeE F) (G p)) closedLogDomain :=
    (HeatSwitchCone.value_contDiff (HeatSwitchCone.freeE_contDiff F)).continuous.comp_continuousOn
        hc
  have heq (p : ℝ × ℝ) (hp : p ∈ closedLogDomain) :
      logE F XR w.coefficients p = HeatSwitchCone.value (HeatSwitchCone.freeE F) (G p) :=
    HeatSwitchCone.logE_eq_realize F XR w.coefficients w.radius_pos p hp.2
  have hen (p : ℝ × ℝ) (hp : p ∈ closedLogDomain) :
      HeatSwitchCone.value (HeatSwitchCone.freeE F) (G p) ≠ 0 := by
    rw [← heq p hp]
    exact (w.positive p.2 (XR*Real.exp p.1) hp.2 (mul_pos w.radius_pos (Real.exp_pos _))).ne'
  have hq : ContinuousOn (fun p ↦ HeatSwitchCone.familyQ F (G p)) closedLogDomain :=
    ((HeatSwitchCone.angularNumerator_contDiff F).continuous.comp_continuousOn hc).div
      (((continuousOn_const.mul continuousOn_fst).div_const 2).rexp.mul he)
      (fun p hp ↦ mul_ne_zero (Real.exp_ne_zero _) (hen p hp))
  have hn : ContinuousOn (fun p ↦ HeatSwitchCone.familyN F (G p)) closedLogDomain :=
    (HeatSwitchCone.familyN_contDiff F).continuous.comp_continuousOn hc
  have ha : ContinuousOn (fun p ↦ HeatSwitchCone.familyA F (G p)) closedLogDomain :=
    ((HeatSwitchCone.radialNumerator_contDiff F).continuous.comp_continuousOn hc).div he hen
  exact ⟨he.congr heq, hq.congr (fun p hp ↦ HeatSwitchCone.Qs_eq_family F w hp.2),
    hn.congr (fun p hp ↦ HeatSwitchCone.Ns_eq_family F w hp.2),
    ha.congr (fun p hp ↦ HeatSwitchCone.radialA_eq_family F w hp.2)⟩

/-- The forward stresses are continuous on the closed log domain. -/
private theorem forward_fields_continuousOn (F : Profile) {XR C : ℝ}
    (w : CompensationWitness F XR C) :
    ContinuousOn (forwardTheta F XR w.coefficients) closedLogDomain ∧
    ContinuousOn (forwardAxial F XR w.coefficients) closedLogDomain := by
  obtain ⟨he, hq, hn, ha⟩ := scalar_fields_continuousOn F w
  have hx : ContinuousOn (fun p : ℝ × ℝ ↦ XR*Real.exp p.1) closedLogDomain :=
    continuousOn_const.mul continuousOn_fst.rexp
  have hr : ContinuousOn (fun p : ℝ × ℝ ↦ Real.sqrt (2*XR*Real.exp p.1)) closedLogDomain :=
    ((continuousOn_const.mul continuousOn_const).mul continuousOn_fst.rexp).sqrt
  have hrn (p : ℝ × ℝ) : Real.sqrt (2*XR*Real.exp p.1) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) w.radius_pos) (Real.exp_pos _))).ne'
  have hl : ContinuousOn (fun p : ℝ × ℝ ↦ CoordinateAlgebra.L F.data.h p.2) closedLogDomain :=
    continuousOn_const.sub (continuousOn_const.mul (continuousOn_snd.pow 2))
  have hln (p : ℝ × ℝ) (hp : p ∈ closedLogDomain) : CoordinateAlgebra.L F.data.h p.2 ≠ 0 :=
    (CoordinateAlgebra.L_pos F.data.h_pos.le F.data.h_lt_half
        (TerminalEdgeFactor.eta_sq_le_one hp.2)).ne'
  exact ⟨(he.div hr (fun p _ ↦ hrn p)).mul (((hx.mul hq).div hl hln).sub ha),
    (hx.mul hn).div (hl.mul hr) (fun p hp ↦ mul_ne_zero (hln p hp) (hrn p))⟩

/-- The map `(y, η) ↦ (η, y_end - y)` to profile edge coordinates. -/
noncomputable def terminalMap (F : Profile) (p : ℝ × ℝ) : ℝ × ℝ :=
    (p.2, OutgoingTail.tailEnd F.data-p.1)

/-- The terminal map is continuous. -/
private theorem terminalMap_continuous (F : Profile) : Continuous (terminalMap F) :=
  continuous_snd.prodMk (continuous_const.sub continuous_fst)

/-- On the closed terminal interval, including `η = ±1` and the start point, the forward stresses
and shear equal the profile ones. Continuity extends the interior identity without evaluating
physical coordinates at `t = 1`. -/
theorem forward_stresses_eq_profile (F : Profile) {XR C y η : ℝ}
    (hF : OutgoingProfile.EnergyBalanced F) (w : CompensationWitness F XR C)
    (hy : TerminalCone.terminalStart F.data ≤ y) (hη : η ∈ HeatedOutgoing.parameterDomain) :
    forwardTheta F XR w.coefficients (y, η) =
      TerminalEdgeFactor.profileAngularStress (normalization F XR) F.data (shift F XR)
          (TerminalCone.profilePoint F y η) ∧
    forwardAxial F XR w.coefficients (y, η) =
      TerminalEdgeFactor.profileAxialStress (normalization F XR) F.data (shift F XR)
          (TerminalCone.profilePoint F y η) ∧
    HeatSwitchCone.radialA F XR w.coefficients (y, η) =
      TerminalEdgeFactor.profileSpeed (normalization F XR) F.data (shift F XR)
          (TerminalCone.profilePoint F y η) := by
  let S : Set (ℝ × ℝ) := Ioi (TerminalCone.terminalStart F.data) ×ˢ Ioo (-1) 1
  let T : Set (ℝ × ℝ) := Ici (TerminalCone.terminalStart F.data) ×ˢ HeatedOutgoing.parameterDomain
  have hST : S ⊆ T := prod_mono Ioi_subset_Ici_self Ioo_subset_Icc_self
  have hTc : T ⊆ closedLogDomain := fun p hp ↦ ⟨mem_univ _, hp.2⟩
  have hTS : T ⊆ closure S := by
    simp only [S, T, HeatedOutgoing.parameterDomain, closure_prod_eq, closure_Ioi,
      closure_Ioo (by norm_num : (-1:ℝ)≠1), subset_refl]
  have hs :=
      (TerminalEdgeFactor.profileStress_contDiff (normalization F XR) F.data
        (shift F XR)).continuous.comp
    (terminalMap_continuous F)
  have heΘ : EqOn (forwardTheta F XR w.coefficients)
      (fun p ↦ TerminalEdgeFactor.profileAngularStress (normalization F XR) F.data (shift F XR)
          (terminalMap F p)) S :=
    fun p hp ↦ (forward_stresses_eq_profile_interior F hF w hp.1 hp.2).1
  have heZ : EqOn (forwardAxial F XR w.coefficients)
      (fun p ↦ TerminalEdgeFactor.profileAxialStress (normalization F XR) F.data (shift F XR)
          (terminalMap F p)) S :=
    fun p hp ↦ (forward_stresses_eq_profile_interior F hF w hp.1 hp.2).2
  have heA : EqOn (HeatSwitchCone.radialA F XR w.coefficients)
      (fun p ↦ TerminalEdgeFactor.profileSpeed (normalization F XR) F.data (shift F XR)
          (terminalMap F p)) S :=
    fun p hp ↦ radialA_eq_profileSpeed F w hp.1 ⟨hp.2.1.le, hp.2.2.le⟩
  have hΘ :=
      heΘ.of_subset_closure ((forward_fields_continuousOn F w).1.mono hTc) hs.fst.continuousOn hST
        hTS
  have hZ :=
      heZ.of_subset_closure ((forward_fields_continuousOn F w).2.mono hTc) hs.snd.continuousOn hST
        hTS
  have hA := heA.of_subset_closure ((scalar_fields_continuousOn F w).2.2.2.mono hTc)
    ((TerminalEdgeFactor.profileSpeed_contDiffOn (normalization F XR) F.data
        (shift F XR)).continuousOn.comp
      (terminalMap_continuous F).continuousOn fun _ hp ↦
          TerminalEdgeFactor.profileDomain_contains_closed
        (TerminalCone.normalization_pos F w.radius_pos) F.data (shift F XR) ⟨hp.2, mem_univ _⟩) hST
            hTS
  have hT : (y, η) ∈ T := ⟨hy, hη⟩
  exact ⟨hΘ hT, hZ hT, hA hT⟩

/-- On the terminal interval `E/√(2X)` is the profile swirl coefficient `F`. -/
private theorem logSwirl_eq_profile (F : Profile) {XR C y η : ℝ} (w : CompensationWitness F XR C)
    (hy : TerminalCone.terminalStart F.data ≤ y) (hη : η ∈ HeatedOutgoing.parameterDomain) :
    logE F XR w.coefficients (y, η)/Real.sqrt (2*XR*Real.exp y) =
      TerminalEdgeFactor.profileSwirlCoefficient (normalization F XR) F.data (shift F XR)
          (TerminalCone.profilePoint F y η) := by
  have he := TerminalCone.E_eq_profileAngularVelocity F w.coefficients w.radius_pos hy hη
  have hr : Real.sqrt (2*XR*Real.exp y) =
      TerminalEdgeFactor.profileRadius (shift F XR) (TerminalCone.edgeDistance F y) := by
    have hs := TerminalEdgeFactor.profileRadius_square (shift F XR) (TerminalCone.edgeDistance F y)
    rw [TerminalCone.profileS_clock F w.radius_pos] at hs
    rw [show 2*XR*Real.exp y=2*(XR*Real.exp y) by ring, ← hs,
      Real.sqrt_sq (TerminalEdgeFactor.profileRadius_pos _ _).le]
  rw [hr]
  exact congrArg
      (fun a ↦ a/TerminalEdgeFactor.profileRadius (shift F XR) (TerminalCone.edgeDistance F y)) he

/-- On the terminal interval the switch-cone variable `P_c` is the profile cone variable. -/
private theorem normalP_eq_profile (F : Profile) {XR C y η : ℝ}
    (hF : OutgoingProfile.EnergyBalanced F) (w : CompensationWitness F XR C)
    (hy : TerminalCone.terminalStart F.data ≤ y) (hη : η ∈ HeatedOutgoing.parameterDomain) :
    HeatSwitchCone.normalP F XR w.coefficients (y, η) =
      TerminalEdgeFactor.profileP (normalization F XR) F.data (shift F XR)
          (TerminalCone.profilePoint F y η) := by
  have hafter := (terminalStart_after_endpoint F).trans_le hy
  have he := forward_stresses_eq_profile F hF w hy hη
  have hsw := logSwirl_eq_profile F w hy hη
  have hE : logE F XR w.coefficients (y, η)/Real.sqrt (2*XR*Real.exp y) ≠ 0 := by
    rw [hsw]
    exact (TerminalEdgeFactor.profileSwirlCoefficient_pos
        (TerminalCone.normalization_pos F w.radius_pos)
      F.data (shift F XR) (y := TerminalCone.profilePoint F y η) hη).ne'
  simp only [HeatSwitchCone.normalP, HeatSwitchCone.sourceC,
    radialB_after_endpoint F XR w.coefficients (p := (y, η)) hafter,
    zero_mul, zero_div, sub_zero, mul_one]
  rw [TerminalEdgeFactor.profileP, ← he.2.2, ← he.1, ← hsw]
  change HeatSwitchCone.stressScale F XR w.coefficients (y, η) = _
  unfold forwardTheta
  dsimp only
  rw [mul_div_cancel_left₀ _ hE]
  unfold HeatSwitchCone.stressScale
  ring

/-- On the terminal interval the compensated profile satisfies the strict switch cone, with `P_c`
and `J_c` given by the profile cone variables of Proposition A.10. -/
theorem terminal_forward_cone (F : Profile) {XR C y η : ℝ}
    (hF : OutgoingProfile.EnergyBalanced F) (w : CompensationWitness F XR C)
    (hsmall : TerminalCone.SmallTail F.data) (hXR : TerminalCone.radiusThreshold F ≤ XR)
    (hy : TerminalCone.terminalStart F.data ≤ y) (hy' : y < OutgoingTail.tailEnd F.data)
    (hη : η ∈ HeatedOutgoing.parameterDomain) :
    HeatSwitchCone.TrueAt F XR w.coefficients (y, η) ∧
    HeatSwitchCone.normalP F XR w.coefficients (y, η) =
      TerminalEdgeFactor.profileP (normalization F XR) F.data (shift F XR)
          (TerminalCone.profilePoint F y η) ∧
    HeatSwitchCone.normalJ F XR w.coefficients (y, η) =
      TerminalEdgeFactor.profileJ (normalization F XR) F.data (shift F XR)
          (TerminalCone.profilePoint F y η) := by
  have hafter := (terminalStart_after_endpoint F).trans_le hy
  have hB := radialB_after_endpoint F XR w.coefficients (p := (y, η)) hafter
  have he := forward_stresses_eq_profile F hF w hy hη
  have hP := normalP_eq_profile F hF w hy hη
  have htrue := TerminalCone.full_interval_admissible_cone F hsmall hXR hy hy' hη
  have hspeed := (TerminalCone.full_interval_direction_margin F hsmall hXR hy hy'.le hη).1
  change 2+F.data.h < TerminalEdgeFactor.profileSpeed (normalization F XR) F.data (shift F XR)
    (TerminalCone.profilePoint F y η) at hspeed
  have hP2 : 2 < HeatSwitchCone.normalP F XR w.coefficients (y, η) := by rw [hP]; exact htrue.1
  have hscale : HeatSwitchCone.normalP F XR w.coefficients (y, η) =
      XR*Real.exp y*HeatSwitchCone.Qs F XR w.coefficients (y, η)/CoordinateAlgebra.L F.data.h
          η := by
    simp only [HeatSwitchCone.normalP, HeatSwitchCone.sourceC, hB, zero_mul, zero_div, sub_zero,
        mul_one, HeatSwitchCone.stressScale]
  have hL : 0 < CoordinateAlgebra.L F.data.h η :=
    CoordinateAlgebra.L_pos F.data.h_pos.le F.data.h_lt_half (TerminalEdgeFactor.eta_sq_le_one hη)
  have hQ : 0 < HeatSwitchCone.Qs F XR w.coefficients (y, η) := by
    have hp0 : 0 <
        XR*Real.exp y*HeatSwitchCone.Qs F XR w.coefficients (y, η)/CoordinateAlgebra.L F.data.h
        η := by linarith
    exact (mul_pos_iff_of_pos_left (mul_pos w.radius_pos (Real.exp_pos y))).mp
      ((div_pos_iff_of_pos_right hL).mp hp0)
  have hJ := (forward_normalization F w (p := (y, η)) hafter hη hQ.ne').2
  rw [he.2.1, logSwirl_eq_profile F w hy hη] at hJ
  have hJ' : HeatSwitchCone.normalJ F XR w.coefficients (y, η) =
      TerminalEdgeFactor.profileJ (normalization F XR) F.data (shift F XR)
          (TerminalCone.profilePoint F y η) := hJ
  have hV : HeatSwitchCone.normalV F XR w.coefficients (y, η) =
      TerminalEdgeFactor.profileSpeed (normalization F XR) F.data (shift F XR)
          (TerminalCone.profilePoint F y η) := by
    simp only [HeatSwitchCone.normalV, hB, zero_div, zero_pow (by decide : (2:ℕ)≠0), add_zero,
        mul_one]
    exact he.2.2
  have ha2 : 2 < HeatSwitchCone.radialA F XR w.coefficients (y, η) := by
    rw [he.2.2]
    linarith [F.data.h_pos]
  refine ⟨?_, hP, hJ'⟩
  unfold HeatSwitchCone.TrueAt
  refine ⟨hQ, by linarith, ?_, hP2, ?_⟩
  · rw [hV]
    linarith [F.data.h_pos]
  · rw [hV, hP, hJ']
    exact htrue.2

end NavierStokes.TerminalHistoryBridge

end
