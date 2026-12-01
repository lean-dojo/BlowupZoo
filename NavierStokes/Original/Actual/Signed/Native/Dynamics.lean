/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Original.Actual.Primary.Dynamics
-- Makes ℝ's operations and other definitions irreducible outside modules; proofs here need it.
import CAS.Irreducible

/-!
# Dynamics of the signed unit pulse

The unit pulse is the normalized primary pulse in the selected copy chart, before the scalar
signed amplitude and the compact cutoff are applied. It solves the homogeneous projected pulse
equation of Lemma 7.4 in the slot time, with the base shear of the chart as its action. It is
tangent to the phase level sets, including at the endpoints of its closed time interval. These
facts hold for either signed column, and the signed amplitude is multiplied in afterwards.

## Main definitions

* `nativeUnit`: the normalized primary pulse in native coordinates.
* `unitPulse`, `unitAction`: the copied unit pulse and its base operator; its phase velocity is
  `SelectedPrimaryDynamics.copyMotion`.

## Main results

* `unitPulse_ode`: the copied unit pulse solves the projected pulse equation.
* `unitPulse_tangent_germ`: near the closed clock core the copied unit pulse is orthogonal to
  the chart normal.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 7.4: the homogeneous pulse `thσ = B(z+, z−)ᵀ` of the `m = 1` problem.
-/

open NavierStokes.SelectedSignedGeometry (Native)

noncomputable section

namespace NavierStokes.SelectedSignedDynamics

open Set Function Filter HarmonicCalculus
open CorrectionInitialization CorrectionInitialization.SelectedPrimary
open SelectedPrimaryDynamics
open scoped ContDiff Topology InnerProductSpace BigOperators

variable {B N0 : ℕ}

/-- The normalized primary pulse of column `j` in native coordinates, before choosing a copy. -/
noncomputable def nativeUnit (j : Fin 2) (L : Label B N0) (x : Native) : ℝ^3 :=
  PrimaryPulseBounds.normalizedPulse ((phases B N0 j).frame L)
    ((phases B N0 j).lam L) ((phases B N0 j).u L) ((phases B N0 j).L L)
    (pulseCoordinates L x)

/-- The native unit pulse transported to the free lift through copy `k` on band `n`. -/
noncomputable def unitPulse (j : Fin 2) (L : Label B N0) (n : ℕ)
    (k : TorusInverse.Frequency) (x : FullPoint) : ℝ^3 :=
  nativeUnit j L (copyPoint j L n k x)

/-- The base operator of the copied unit, scaled by the clock scale. -/
noncomputable def unitAction (j : Fin 2) (L : Label B N0) (n : ℕ)
    (k : TorusInverse.Frequency) (x : FullPoint) : ℝ^3 →L[ℝ] ℝ^3 :=
  clockScale L n • PrimaryCopyBridge.baseOperator
    ((phases B N0 j).phase.F L (copyPoint j L n k x).1)
    ((phases B N0 j).phase.shear L (phasePoint L (copyPoint j L n k x)))

/-- The copied unit pulse is smooth where its native point lies in the carrier with slot time in
`(0, 1)`. -/
private theorem unitPulse_contDiffAt (j : Fin 2) (L : Label B N0) (n : ℕ)
    (k : TorusInverse.Frequency) {x : FullPoint}
    (hp : (copyPoint j L n k x).1 ∈
      (PrimaryGeometryAssembly.domain nominal (choice B N0).prepared.N).carrier L)
    (ht : (copyPoint j L n k x).2.2 / (phases B N0 j).L L ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ ∞ (unitPulse j L n k) x := by
  have hz : pulseCoordinates L (copyPoint j L n k x) ∈
      (PrimaryPulseBounds.productDomain
        (PrimaryGeometryAssembly.domain nominal (choice B N0).prepared.N)
        (fun _ ↦ Ioo (0 : ℝ) 1) (fun _ ↦ isOpen_Ioo)).carrier L :=
    ⟨hp, by simpa only [pulseCoordinates, length_sign] using ht⟩
  exact ((((phases B N0 j).pulse_jets.smooth L).contDiffAt
    ((PrimaryPulseBounds.productDomain _ _ _).isOpen L |>.mem_nhds hz)).comp _
      (contDiff_fst.prodMk (contDiff_snd.snd.div_const _)).contDiffAt).comp x
        (copyPoint_smooth j L n k).contDiffAt

/-- The native unit pulse solves the homogeneous projected pulse equation in the unnormalized slot
time. -/
private theorem nativeUnit_hasDerivAt (j : Fin 2) (L : Label B N0) {x : Native}
    (hp : x.1 ∈ (PrimaryGeometryAssembly.domain nominal (choice B N0).prepared.N).carrier L)
    (ht : x.2.2 / (phases B N0 j).L L ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t ↦ nativeUnit j L (x.1, (x.2.1,t)))
      (TangentProjection.projectedRhs
        ((phases B N0 j).phase.normal L (phasePoint L x))
        ((phases B N0 j).phase.velocity L (phasePoint L x))
        (nativeUnit j L x)
        (PrimaryCopyBridge.baseOperator ((phases B N0 j).phase.F L x.1)
          ((phases B N0 j).phase.shear L (phasePoint L x)) (nativeUnit j L x))
        0 (((phases B N0 j).frame L).viscosity (phasePoint L x))) x.2.2 := by
  let P := phases B N0 j
  let ell := P.L L
  have hL : 0 < ell := P.L_pos L
  have hθ : x.2.2 / ell ∈ Ioo (0 : ℝ) 1 := ht
  have hd := PrimaryPulseBounds.normalizedPulse_hasDerivAt (P.frame L) (P.lam L) (P.u L) hL
    ((PrimaryGeometryAssembly.domain nominal (choice B N0).prepared.N).carrier L)
    ((sourcePair L x.1 hp).coefficient_continuous j) hp ((sourcePair L x.1 hp).kinematics j) hθ
  have hv : ell * (x.2.2 / ell) = x.2.2 := mul_div_cancel₀ _ hL.ne'
  have htime : x.2.2 ∈ Icc (0 : ℝ) ell :=
    ⟨hv ▸ mul_nonneg hL.le hθ.1.le, (div_le_one hL).mp hθ.2.le⟩
  have hz : phasePoint L x ∈
      ((PrimaryGeometryAssembly.domain nominal (choice B N0).prepared.N).slot P.V
        P.openV).carrier L :=
    ⟨hp, P.interval L htime⟩
  have hd' := hd.scomp x.2.2 ((hasDerivAt_id x.2.2).div_const ell)
  simp only [hv, one_div, smul_smul, inv_mul_cancel₀ hL.ne', one_smul] at hd'
  have he (t : ℝ) : nativeUnit j L (x.1,(x.2.1,t)) =
      PrimaryPulseBounds.normalizedPulse (P.frame L) (P.lam L) (P.u L) ell (x.1,t/ell) := by rfl
  simp only [he]
  convert! hd' using 1
  rw [show (P.frame L).normal (x.1,x.2.2) = P.phase.normal L (phasePoint L x) from
    frame_normal P L hz,
    show (P.frame L).normalMotion (x.1,x.2.2) = P.phase.velocity L (phasePoint L x) from
    frame_motion P L hz]
  rfl

/-- The copied unit pulse solves the projected pulse equation along the fast field, with the motion,
action and viscosity used by the signed principal part. -/
theorem unitPulse_ode (j : Fin 2) (L : Label B N0) (n : ℕ)
    (U : LocalSignedRequest.SlowRegion (2 * h)) (k : TorusInverse.Frequency) {x : FullPoint}
    (hR : 0 < x.1.1) (hT : 0 < x.1.2.1.1)
    (hp : (copyPoint j L n k x).1 ∈
      (PrimaryGeometryAssembly.domain nominal (choice B N0).prepared.N).carrier L)
    (ht : (copyPoint j L n k x).2.2 / (phases B N0 j).L L ∈ Ioo (0 : ℝ) 1)
    (hc : (copyPoint j L n k x).2 ∈ (clockWindow L).core) :
    along ((PrimaryResidualClass.directions (commonContext B)).fastField n)
      (unitPulse j L n k) x =
      TangentProjection.projectedRhs
        ((chartCoefficients j L).normal
          (HarmonicWaveInteraction.productStrip (BaseContextAssembly.nativeStrip nominal U))
          (PrimaryResidualClass.directions (commonContext B)) n x)
        (copyMotion j L n k x) (unitPulse j L n k x)
        (unitAction j L n k x (unitPulse j L n k x)) 0
        (ChartScales.epsilon h n * (ChartScales.carrier h n : ℝ)^2 *
          ‖(chartCoefficients j L).normal
            (HarmonicWaveInteraction.productStrip (BaseContextAssembly.nativeStrip nominal U))
            (PrimaryResidualClass.directions (commonContext B)) n x‖^2) := by
  have hd := nativeUnit_hasDerivAt j L hp ht
  have ha := along_copy j L n k (nativeUnit j L) hd
    ((unitPulse_contDiffAt j L n k hp ht).differentiableAt (by simp))
  change along _ (unitPulse j L n k) x = _ at ha
  rw [ha, normal_eq_copy j L n U k hR hT hc, damping_scale, frame_viscosity]
  have hs := NormalScaling.projectedRhs_rescale
    ((phases B N0 j).phase.normal L (phasePoint L (copyPoint j L n k x)))
    ((phases B N0 j).phase.velocity L (phasePoint L (copyPoint j L n k x)))
    (nativeUnit j L (copyPoint j L n k x))
    (PrimaryCopyBridge.baseOperator ((phases B N0 j).phase.F L (copyPoint j L n k x).1)
      ((phases B N0 j).phase.shear L (phasePoint L (copyPoint j L n k x)))
      (nativeUnit j L (copyPoint j L n k x)))
    (0 : ℝ^3) (clockScale L n) 1
    (ChartScales.epsilon h (BaseChartJets.cellBand L) *
      (ChartScales.carrier h (BaseChartJets.cellBand L) : ℝ)^2 *
      ‖(phases B N0 j).phase.normal L (phasePoint L (copyPoint j L n k x))‖^2)
    (normalScale_pos L n).ne'
  simpa only [copyMotion, unitPulse, unitAction, _root_.smul_apply,
    mul_one, one_smul, smul_zero] using hs.symm

/-- The action in the unit pulse equation is the base shear of the chart. -/
theorem unitPulse_action (j : Fin 2) (L : Label B N0) (n : ℕ)
    (k : TorusInverse.Frequency) {x : FullPoint}
    (hR : 0 < x.1.1) (hT : 0 < x.1.2.1.1) :
    CurlClassBounds.complexify (unitAction j L n k x (unitPulse j L n k x)) =
      LinearWaveResidual.shear ((chartCoefficients j L).radius n)
        ((chartCoefficients j L).frequencyBase n) ((chartCoefficients j L).axialBase n)
        ((PrimaryResidualClass.directions (commonContext B)).radialField n)
        (fun y ↦ CurlClassBounds.complexify (unitPulse j L n k y)) x := by
  have hh := copy_shear_function j L n k (nativeUnit j L) hR hT
  rw [SignedWaveUpdate.shear_smul] at hh
  apply (smul_right_injective _ (velocityScale_pos L n).ne')
  simpa only [unitAction, unitPulse, _root_.smul_apply,
    map_smul, smul_smul, mul_comm] using hh.symm

/-- The native unit pulse is orthogonal to the phase normal on the closed slot-time interval. -/
private theorem nativeUnit_tangent (j : Fin 2) (L : Label B N0) {x : Native}
    (hp : x.1 ∈ (PrimaryGeometryAssembly.domain nominal (choice B N0).prepared.N).carrier L)
    (ht : x.2.2 / (phases B N0 j).L L ∈ Icc (0 : ℝ) 1) :
    ⟪(phases B N0 j).phase.normal L (phasePoint L x), nativeUnit j L x⟫_ℝ = 0 := by
  let P := phases B N0 j
  let ell := P.L L
  have hL : 0 < ell := P.L_pos L
  have hθ : x.2.2 / ell ∈ Icc (0 : ℝ) 1 := ht
  have hv : ell * (x.2.2 / ell) = x.2.2 := mul_div_cancel₀ _ hL.ne'
  have htime : x.2.2 ∈ Icc (0 : ℝ) ell := by
    have hz := mul_nonneg hL.le hθ.1
    rw [hv] at hz
    exact ⟨hz, (div_le_one hL).mp hθ.2⟩
  have hz : phasePoint L x ∈
      ((PrimaryGeometryAssembly.domain nominal (choice B N0).prepared.N).slot P.V
        P.openV).carrier L :=
    ⟨hp, P.interval L htime⟩
  change ⟪P.phase.normal L (phasePoint L x),
    PrimaryPulseBounds.normalizedPulse (P.frame L) (P.lam L) (P.u L) ell
      (x.1, x.2.2 / ell)⟫_ℝ = 0
  rw [← frame_normal P L hz]
  unfold PrimaryPulseBounds.normalizedPulse
  simp only [hv]
  exact (P.frame L).ambient_tangent _ _

/-- Near every point of the closed clock core, the chart normal equals the copied native phase
normal times the normal scale. The proof differentiates the phase germ of the padded plateau, so the
core need not be open. -/
theorem normal_eq_copy_germ (j : Fin 2) (L : Label B N0) (n : ℕ)
    (U : LocalSignedRequest.SlowRegion (2 * h)) (k : TorusInverse.Frequency) {x : FullPoint}
    (hR : 0 < x.1.1) (hT : 0 < x.1.2.1.1)
    (hc : (copyPoint j L n k x).2 ∈ (clockWindow L).core) :
    (chartCoefficients j L).normal
      (HarmonicWaveInteraction.productStrip (BaseContextAssembly.nativeStrip nominal U))
      (PrimaryResidualClass.directions (commonContext B)) n =ᶠ[𝓝 x]
      fun y ↦ normalScale L n •
        (phases B N0 j).phase.normal L (phasePoint L (copyPoint j L n k y)) := by
  filter_upwards [(phase_germ j L n k hc).eventuallyEq_nhds,
    (isOpen_lt continuous_const continuous_fst.fst).mem_nhds hR,
    (isOpen_lt continuous_const continuous_fst.snd.fst.fst).mem_nhds hT] with y hy hyR hyT
  exact normal_eq_copy_of_germ j L n U k hyR hyT hy

/-- Near every admissible point of the closed clock core, the copied unit pulse is orthogonal to the
chart normal. -/
theorem unitPulse_tangent_germ (j : Fin 2) (L : Label B N0) (n : ℕ)
    (U : LocalSignedRequest.SlowRegion (2 * h)) (k : TorusInverse.Frequency) {x : FullPoint}
    (hR : 0 < x.1.1) (hT : 0 < x.1.2.1.1)
    (hp : (copyPoint j L n k x).1 ∈
      (PrimaryGeometryAssembly.domain nominal (choice B N0).prepared.N).carrier L)
    (ht : (copyPoint j L n k x).2.2 / (phases B N0 j).L L ∈ Ioo (0 : ℝ) 1)
    (hc : (copyPoint j L n k x).2 ∈ (clockWindow L).core) :
    (fun y ↦ ⟪(chartCoefficients j L).normal
      (HarmonicWaveInteraction.productStrip (BaseContextAssembly.nativeStrip nominal U))
      (PrimaryResidualClass.directions (commonContext B)) n y, unitPulse j L n k y⟫_ℝ)
      =ᶠ[𝓝 x] fun _ ↦ 0 := by
  have hp' := (copyPoint_smooth j L n k).continuous.fst.continuousAt.eventually
    ((PrimaryGeometryAssembly.domain nominal (choice B N0).prepared.N).isOpen L |>.mem_nhds hp)
  have ht' := ((copyPoint_smooth j L n k).continuous.snd.snd.div_const
    ((phases B N0 j).L L)).continuousAt.eventually (isOpen_Ioo.mem_nhds ht)
  filter_upwards [normal_eq_copy_germ j L n U k hR hT hc, hp', ht'] with y hy hyp hyt
  rw [hy, inner_smul_left, unitPulse, nativeUnit_tangent j L hyp ⟨hyt.1.le, hyt.2.le⟩, mul_zero]

end NavierStokes.SelectedSignedDynamics
