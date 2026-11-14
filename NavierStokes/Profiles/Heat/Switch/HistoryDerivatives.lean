/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Heat.Switch.Cone

/-!
# Derivatives of the compensated heat histories

In the logarithmic radial coordinate `y = log(X/X_R)` the compensated heat profile of
Proposition A.7 has the histories `logI`, `logS`, `logPi`: the incoming histories plus finite
integrals of the profile change. Their radial derivatives are the weights
`e^{3y/2}E`, `e^{y}(U² - E²/2)` and `E²/2` (`logI_hasDerivAt`, `logS_hasDerivAt`,
`logPi_hasDerivAt`), the defining equations of the cumulative integrals (4.15). Joint smoothness
on the open band `ℝ × (-1, 1)` then lets the `η`-derivative pass through the radial derivative
(`history_parameter_mixed_within`), which gives the mixed identities needed by the moment formulas
(4.16) (`logI_eta_hasDerivAt`, `logS_eta_hasDerivAt`, `logPi_eta_hasDerivAt`).

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition A.7: the integrals (4.15) of the compensated profile and the mixed
  derivatives that enter (4.16).
-/

public section

open NavierStokes.TerminalCompensation (Coeff)

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology
open NavierStokes.OutgoingProfile (Profile)
open NavierStokes.HeatSwitchCone

namespace NavierStokes.HeatSwitchHistoryDerivatives

/-- The open band `ℝ × (-1, 1)` as a radial domain. -/
noncomputable def interiorDomain : ProfileHistories.RadialDomain where
  carrier := univ ×ˢ Ioo (-1) 1
  isOpen := isOpen_univ.prod isOpen_Ioo
  scale_mem := fun _ hp _ _ ↦ ⟨mem_univ _, hp.2⟩

/-- An interior parameter `η ∈ (-1, 1)` lies in the closed band `[-1, 1]`. -/
private theorem interior_to_band {eta : ℝ} (heta : eta ∈ Ioo (-1) 1) :
    eta ∈ HeatedOutgoing.parameterDomain := ⟨heta.1.le, heta.2.le⟩

/-- Realizing a smooth raw field with smooth coefficients `c(η)` gives a smooth function on the open
band. -/
private theorem realize_contDiffOn {f : Raw → ℝ} (hf : ContDiff ℝ ∞ f) (delta : ℝ)
    {c : ℝ → Coeff} (hc : ContDiffOn ℝ ∞ c HeatedOutgoing.parameterDomain) :
    ContDiffOn ℝ ∞ (realize f delta c) interiorDomain.carrier := by
  have hc' : ContDiffOn ℝ ∞ (fun p : Point ↦ c p.2) interiorDomain.carrier :=
    hc.comp contDiffOn_snd (fun p hp ↦ interior_to_band hp.2)
  have hg : ContDiffOn ℝ ∞ (fun p : Point ↦ ((delta, c p.2), p)) interiorDomain.carrier :=
    (contDiffOn_const.prodMk hc').prodMk contDiffOn_id
  exact hf.comp_contDiffOn hg

/-- The compensated angular profile `E(X_R e^y, η)` is smooth on the open band. -/
theorem logE_contDiffOn (F : Profile) {XR C : ℝ} (w : HeatedOutgoing.CompensationWitness F XR C) :
    ContDiffOn ℝ ∞ (logE F XR w.coefficients) interiorDomain.carrier :=
  (realize_contDiffOn (freeE_contDiff F) (1 / XR) w.smooth).congr
    (fun p hp ↦ logE_eq_realize F XR w.coefficients w.radius_pos p (interior_to_band hp.2))

/-- The compensated history `logI` is smooth on the open band. -/
theorem logI_contDiffOn (F : Profile) {XR C : ℝ} (w : HeatedOutgoing.CompensationWitness F XR C) :
    ContDiffOn ℝ ∞ (logI F XR w.coefficients) interiorDomain.carrier :=
  (realize_contDiffOn (freeI_contDiff F) (1 / XR) w.smooth).congr
    (fun p hp ↦ logI_eq_realize F XR w.coefficients w.radius_pos p (interior_to_band hp.2))

/-- The compensated history `logS` is smooth on the open band. -/
theorem logS_contDiffOn (F : Profile) {XR C : ℝ} (w : HeatedOutgoing.CompensationWitness F XR C) :
    ContDiffOn ℝ ∞ (logS F XR w.coefficients) interiorDomain.carrier :=
  (realize_contDiffOn (freeS_contDiff F) (1 / XR) w.smooth).congr
    (fun p hp ↦ logS_eq_realize F XR w.coefficients w.radius_pos p (interior_to_band hp.2))

/-- The compensated history `logPi` is smooth on the open band. -/
theorem logPi_contDiffOn (F : Profile) {XR C : ℝ} (w : HeatedOutgoing.CompensationWitness F XR C) :
    ContDiffOn ℝ ∞ (logPi F XR w.coefficients) interiorDomain.carrier :=
  (realize_contDiffOn (freePi_contDiff F) (1 / XR) w.smooth).congr
    (fun p hp ↦ logPi_eq_realize F XR w.coefficients w.radius_pos p (interior_to_band hp.2))

/-- `∂_y logI = e^{3y/2}E` for `η ∈ [-1, 1]`. -/
theorem logI_hasDerivAt (F : Profile) {XR C : ℝ} (w : HeatedOutgoing.CompensationWitness F XR C)
    (p : Point) (hp : p.2 ∈ HeatedOutgoing.parameterDomain) :
    HasDerivAt (fun y ↦ logI F XR w.coefficients (y, p.2))
      (Real.exp (3 * p.1 / 2) * logE F XR w.coefficients p) p.1 := by
  have he : Continuous (fun t : ℝ ↦ Real.exp (3 * t / 2)) := by fun_prop
  have hc : Continuous (fun t ↦ Real.exp (3 * t / 2) *
      (logE F XR w.coefficients (t, p.2) - F.logE (t, p.2))) :=
    he.mul ((logE_continuous_radial F w.radius_pos w.coefficients hp).sub
      (F.logE_contDiff.continuous.comp (continuous_id.prodMk continuous_const)))
  have hd := (OutgoingHistories.I_hasDerivAt F.reset p).add
    (hc.integral_hasStrictDerivAt (OutgoingDilation.patchClock F) p.1).hasDerivAt
  change HasDerivAt (fun y ↦ logI F XR w.coefficients (y, p.2)) _ p.1 at hd
  convert! hd using 1
  rw [show OutgoingHistories.X p * OutgoingHistories.H F.reset p =
      Real.exp (3 * p.1 / 2) * F.logE p from OutgoingHistories.angularWeight_eq F.reset p]
  simp only [Prod.mk.eta]
  ring

/-- `∂_y logS = e^{y}(U² - E²/2)` for `η ∈ [-1, 1]`. -/
theorem logS_hasDerivAt (F : Profile) {XR C : ℝ} (w : HeatedOutgoing.CompensationWitness F XR C)
    (p : Point) (hp : p.2 ∈ HeatedOutgoing.parameterDomain) :
    HasDerivAt (fun y ↦ logS F XR w.coefficients (y, p.2))
      (Real.exp p.1 * (F.logU p ^ 2 - logE F XR w.coefficients p ^ 2 / 2)) p.1 := by
  have hc : Continuous (fun t ↦ Real.exp t *
      (logE F XR w.coefficients (t, p.2) ^ 2 - F.logE (t, p.2) ^ 2)) :=
    Real.continuous_exp.mul (((logE_continuous_radial F w.radius_pos w.coefficients hp).pow 2).sub
      ((F.logE_contDiff.continuous.comp (continuous_id.prodMk continuous_const)).pow 2))
  have hd := (OutgoingHistories.S_hasDerivAt F.reset F.amp_contDiff p).sub
    ((hc.integral_hasStrictDerivAt (OutgoingDilation.patchClock F) p.1).hasDerivAt.const_mul
        (1 / 2 : ℝ))
  change HasDerivAt (fun y ↦ logS F XR w.coefficients (y, p.2)) _ p.1 at hd
  convert! hd using 1
  simp only [OutgoingHistories.X, OutgoingHistories.energyDensity, OutgoingHistories.U,
    OutgoingHistories.E, OutgoingProfile.Profile.logU, OutgoingProfile.Profile.logE, Prod.mk.eta]
  ring

/-- `∂_y logPi = E²/2` for `η ∈ [-1, 1]`. -/
theorem logPi_hasDerivAt (F : Profile) {XR C : ℝ} (w : HeatedOutgoing.CompensationWitness F XR C)
    (p : Point) (hp : p.2 ∈ HeatedOutgoing.parameterDomain) :
    HasDerivAt (fun y ↦ logPi F XR w.coefficients (y, p.2))
      (logE F XR w.coefficients p ^ 2 / 2) p.1 := by
  have hc : Continuous (fun t ↦ logE F XR w.coefficients (t, p.2) ^ 2 - F.logE (t, p.2) ^ 2) :=
    ((logE_continuous_radial F w.radius_pos w.coefficients hp).pow 2).sub
      ((F.logE_contDiff.continuous.comp (continuous_id.prodMk continuous_const)).pow 2)
  have hd := (OutgoingHistories.Pi_hasDerivAt F.reset p).add
    ((hc.integral_hasStrictDerivAt (OutgoingDilation.patchClock F) p.1).hasDerivAt.const_mul
        (1 / 2 : ℝ))
  change HasDerivAt (fun y ↦ logPi F XR w.coefficients (y, p.2)) _ p.1 at hd
  convert! hd using 1
  simp only [OutgoingHistories.E, OutgoingProfile.Profile.logE, Prod.mk.eta]
  ring

/-- On the open band the derivative within `[-1, 1]` in `η` equals the partial derivative. -/
theorem within_parameter_eq {H : Point → ℝ}
    (hH : ContDiffOn ℝ ∞ H interiorDomain.carrier)
    {p : Point} (hp : p ∈ interiorDomain.carrier) :
    derivWithin (fun eta ↦ H (p.1, eta)) HeatedOutgoing.parameterDomain p.2 =
      ProfileHistories.parameterPartial H p :=
  (ProfileHistories.parameterPartial_hasDerivAt interiorDomain hH hp).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc (by norm_num) p.2 (interior_to_band hp.2))

/-- If `H` and `G` are smooth on the open band and `∂_y H = G`, then `∂_y ∂_η H = ∂_η G`, with the
`η`-derivative of `H` taken within `[-1, 1]`. -/
private theorem history_parameter_mixed_within {H G : Point → ℝ}
    (hH : ContDiffOn ℝ ∞ H interiorDomain.carrier)
    (hG : ContDiffOn ℝ ∞ G interiorDomain.carrier)
    (hODE : ∀ p ∈ interiorDomain.carrier,
      HasDerivAt (fun y ↦ H (y, p.2)) (G p) p.1)
    {p : Point} (hp : p ∈ interiorDomain.carrier) :
    HasDerivAt (fun y ↦ derivWithin (fun eta ↦ H (y, eta)) HeatedOutgoing.parameterDomain p.2)
      (ProfileHistories.parameterPartial G p) p.1 := by
  have hq (y : ℝ) : (y, p.2) ∈ interiorDomain.carrier := ⟨mem_univ _, hp.2⟩
  have hrep {q : Point} (hq : q ∈ interiorDomain.carrier) :
      H q = H (0, q.2) + ProfileHistories.primitive G q := by
    have hg : ContDiff ℝ ∞ (fun y ↦ G (y, q.2)) :=
      hG.comp_contDiff (contDiff_id.prodMk contDiff_const) (fun y ↦ ⟨mem_univ _, hq.2⟩)
    have hd (t : ℝ) : HasDerivAt (fun y ↦ H (y, q.2)) (G (t, q.2)) t :=
      hODE (t, q.2) ⟨mem_univ _, hq.2⟩
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := q.1)
      (fun t _ ↦ hd t) (hg.continuous.intervalIntegrable 0 q.1)
    change H q = H (0, q.2) + ∫ t in (0 : ℝ)..q.1, G (t, q.2)
    simpa only [sub_eq_iff_eq_add, add_comm, Prod.mk.eta] using hi.symm
  have hprim := ProfileHistories.primitive_smooth interiorDomain hG
  have he (y : ℝ) : derivWithin (fun eta ↦ H (y, eta)) HeatedOutgoing.parameterDomain p.2 =
      ProfileHistories.parameterPartial H (0, p.2) +
        ProfileHistories.parameterPartial (ProfileHistories.primitive G) (y, p.2) := by
    rw [within_parameter_eq hH (hq y)]
    have hd : HasDerivAt (fun eta ↦ H (0, eta) + ProfileHistories.primitive G (y, eta))
        (ProfileHistories.parameterPartial H (0, p.2) +
          ProfileHistories.parameterPartial (ProfileHistories.primitive G) (y, p.2)) p.2 :=
      (ProfileHistories.parameterPartial_hasDerivAt interiorDomain hH (hq 0)).add
      (ProfileHistories.parameterPartial_hasDerivAt interiorDomain hprim (hq y))
    have heq : (fun eta ↦ H (y, eta)) =ᶠ[𝓝 p.2]
        (fun eta ↦ H (0, eta) + ProfileHistories.primitive G (y, eta)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hp.2] with eta heta
      exact hrep ⟨mem_univ _, heta⟩
    exact (ProfileHistories.parameterPartial_hasDerivAt interiorDomain hH (hq y)).unique
      (hd.congr_of_eventuallyEq heq)
  rw [funext he]
  simpa only [zero_add] using
    (ProfileHistories.parameterPartial_primitive_hasDerivAt interiorDomain hG hp).const_add
      (ProfileHistories.parameterPartial H (0, p.2))

/-- `∂_y ∂_η logI = e^{3y/2}∂_η E` for `η ∈ (-1, 1)`. -/
theorem logI_eta_hasDerivAt (F : Profile) {XR C : ℝ}
    (w : HeatedOutgoing.CompensationWitness F XR C) (p : Point) (hp : p.2 ∈ Ioo (-1) 1) :
    HasDerivAt (fun y ↦ derivWithin (fun eta ↦ logI F XR w.coefficients (y, eta))
      HeatedOutgoing.parameterDomain p.2)
      (Real.exp (3 * p.1 / 2) * derivWithin (fun eta ↦ logE F XR w.coefficients (p.1, eta))
        HeatedOutgoing.parameterDomain p.2) p.1 := by
  have hmem : p ∈ interiorDomain.carrier := ⟨mem_univ _, hp⟩
  have hE := logE_contDiffOn F w
  have hG : ContDiffOn ℝ ∞ (fun q : Point ↦ Real.exp (3 * q.1 / 2) * logE F XR w.coefficients q)
      interiorDomain.carrier := (((contDiffOn_const.mul contDiffOn_fst).div_const 2).exp).mul hE
  have hd := history_parameter_mixed_within (logI_contDiffOn F w) hG
    (fun p hp ↦ logI_hasDerivAt F w p (interior_to_band hp.2)) hmem
  rwa [(ProfileHistories.parameterPartial_hasDerivAt interiorDomain hG hmem).unique
    ((ProfileHistories.parameterPartial_hasDerivAt interiorDomain hE hmem).const_mul
      (Real.exp (3 * p.1 / 2))),
    ← within_parameter_eq hE hmem] at hd

/-- `∂_y ∂_η logS = e^{y}(2U∂_η U - E∂_η E)` for `η ∈ (-1, 1)`. -/
theorem logS_eta_hasDerivAt (F : Profile) {XR C : ℝ}
    (w : HeatedOutgoing.CompensationWitness F XR C) (p : Point) (hp : p.2 ∈ Ioo (-1) 1) :
    HasDerivAt (fun y ↦ derivWithin (fun eta ↦ logS F XR w.coefficients (y, eta))
      HeatedOutgoing.parameterDomain p.2)
      (Real.exp p.1 * (2 * F.logU p * OutgoingHistories.dEta F.logU p -
        logE F XR w.coefficients p *
          derivWithin (fun eta ↦ logE F XR w.coefficients (p.1, eta))
            HeatedOutgoing.parameterDomain p.2)) p.1 := by
  have hmem : p ∈ interiorDomain.carrier := ⟨mem_univ _, hp⟩
  have hE := logE_contDiffOn F w
  have hG : ContDiffOn ℝ ∞
      (fun q : Point ↦ Real.exp q.1 * (F.logU q ^ 2 - logE F XR w.coefficients q ^ 2 / 2))
      interiorDomain.carrier :=
    contDiffOn_fst.exp.mul
      ((F.logU_contDiff.contDiffOn.pow 2).sub ((hE.pow 2).div_const 2))
  have hd := history_parameter_mixed_within (logS_contDiffOn F w) hG
    (fun p hp ↦ logS_hasDerivAt F w p (interior_to_band hp.2)) hmem
  have hu := OutgoingHistories.dEta_hasDerivAt F.logU_contDiff p
  have he := ProfileHistories.parameterPartial_hasDerivAt interiorDomain hE hmem
  rw [(ProfileHistories.parameterPartial_hasDerivAt interiorDomain hG hmem).unique
    (((hu.pow 2).sub ((he.pow 2).div_const 2)).const_mul (Real.exp p.1)),
    ← within_parameter_eq hE hmem] at hd
  convert hd using 1
  ring

/-- `∂_y ∂_η logPi = E∂_η E` for `η ∈ (-1, 1)`. -/
theorem logPi_eta_hasDerivAt (F : Profile) {XR C : ℝ}
    (w : HeatedOutgoing.CompensationWitness F XR C) (p : Point) (hp : p.2 ∈ Ioo (-1) 1) :
    HasDerivAt (fun y ↦ derivWithin (fun eta ↦ logPi F XR w.coefficients (y, eta))
      HeatedOutgoing.parameterDomain p.2)
      (logE F XR w.coefficients p *
        derivWithin (fun eta ↦ logE F XR w.coefficients (p.1, eta))
          HeatedOutgoing.parameterDomain p.2) p.1 := by
  have hmem : p ∈ interiorDomain.carrier := ⟨mem_univ _, hp⟩
  have hE := logE_contDiffOn F w
  have hG : ContDiffOn ℝ ∞ (fun q : Point ↦ logE F XR w.coefficients q ^ 2 / 2)
      interiorDomain.carrier := (hE.pow 2).div_const 2
  have hd := history_parameter_mixed_within (logPi_contDiffOn F w) hG
    (fun p hp ↦ logPi_hasDerivAt F w p (interior_to_band hp.2)) hmem
  have he := ProfileHistories.parameterPartial_hasDerivAt interiorDomain hE hmem
  rw [(ProfileHistories.parameterPartial_hasDerivAt interiorDomain hG hmem).unique
    ((he.pow 2).div_const 2), ← within_parameter_eq hE hmem] at hd
  convert hd using 1
  ring

end NavierStokes.HeatSwitchHistoryDerivatives
