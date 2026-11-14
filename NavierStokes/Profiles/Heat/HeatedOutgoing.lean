/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Outgoing.Dilation
public import NavierStokes.Profiles.Terminal.ParametricCompensation
public import NavierStokes.Profiles.Heat.ProfileExtension
import PDE.Analysis.Integration.Primitive.Parametric

/-!
# The physical heat continuation with exact terminal compensation

Proposition A.7 replaces the exterior power law of the outgoing profile by the heat flow
of Lemma A.6 and compensates the three changed moments with three additive bumps on the
second reserved patch. One normalized outgoing profile `F`, dilated to radius `X_R`, supplies the
angular reset and axial amplitude. The fields live on the physical band `η ∈ [-1, 1]`;
`NavierStokes.ExtendedHeatedOutgoing` builds the same profile on an open neighborhood of it.

## Main definitions

* `heatE`: the dilated angular profile times the heat factor with diffusion `d = 1 - η²` beyond
  `switchRadius`, the terminal replacement (A.39).
* `E`: the compensated angular profile `heatE + patchIncrement`.
* `CompensationWitness`: coefficients `c(η)` with `‖c‖, ‖∂_η c‖ ≤ C/switchRadius` that cancel
  the three moment debts (A.40) to (A.42).

## Main results

* `CompensationWitness.positive`: the compensated angular profile is positive.
* `CompensationWitness.axisDatum_eq`: the pressure datum is unchanged.
* `CompensationWitness.energy_zero`: `S(∞) = 0` when `F` is energy balanced.
* `CompensationWitness.renormalized_zero`: the renormalized angular moment
  `∫ (H - H_pow) dX` vanishes.
* `J_unchanged`: the moment `J` equals that of the dilated outgoing profile.
* `CompensationWitness.Pi_exp_primitive`: in the coordinate `y = log X` the pressure is a
  primitive of `E² / 2`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition A.7: the terminal replacement (A.39), compensated by three additive bumps, and the
  moments that the complete edit preserves.
-/

public section

open NavierStokes.TerminalCompensation (Coeff)

noncomputable section

open Set Filter Function MeasureTheory
open scoped ContDiff Topology BigOperators
open NavierStokes.OutgoingProfile (Profile)
open NavierStokes.OutgoingDilation
    (switchRadius patchRadius patchRatio compensationPatch shapedPatchAmplitude)

namespace NavierStokes.HeatedOutgoing

/-- The physical parameter band `[-1, 1]`. -/
@[expose] def parameterDomain : Set ℝ := Icc (-1) 1
/-- The physical domain `(0, ∞) × [-1, 1]`. -/
@[expose] def domain : Set (ℝ × ℝ) := Ioi 0 ×ˢ parameterDomain

/-- The dilated angular profile times the heat multiplier with diffusion `1 - η²` beyond the switch
radius. -/
noncomputable def heatE (F : Profile) (XR : ℝ) (p : ℝ × ℝ) : ℝ :=
  OutgoingDilation.E F XR p * HeatTailEdit.multiplier F.data.h
    (ParametricHeatTail.diffusion p.2) (switchRadius F XR) p.1

/-- The compensating increment `Amp(η)·Σ cᵢ(η)βᵢ(X/X_patch)` on the second reserved patch. -/
@[expose] noncomputable def patchIncrement (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (p : ℝ × ℝ) : ℝ :=
  shapedPatchAmplitude F p.2 * SeparatedBumps.correction compensationPatch (c p.2)
    (p.1 / patchRadius F XR)

/-- The compensated angular profile `E = heatE + patchIncrement`. -/
@[expose]
noncomputable def E (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (p : ℝ × ℝ) : ℝ :=
  heatE F XR p + patchIncrement F XR c p

/-- The axial profile `U` of the dilated outgoing profile, unchanged by the heat edit. -/
@[expose] noncomputable def U (F : Profile) (XR : ℝ) : ℝ × ℝ → ℝ := OutgoingDilation.U F XR
/-- The angular momentum profile `H = √(2X)·E`. -/
@[expose] noncomputable def H (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (2 * p.1) * E F XR c p

/-- The pressure kernel `E²/X`. -/
@[expose]
noncomputable def canonicalKernel (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (eta X : ℝ) : ℝ :=
  E F XR c (X, eta) ^ 2 / X
/-- The pressure normalized at radial infinity, `Π(X, η) = -(1/2)∫_X^∞ E²/x dx`. -/
@[expose] noncomputable def Pi (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (p : ℝ × ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∫ X in Ioi p.1, canonicalKernel F XR c p.2 X
/-- The axis pressure datum `-(1/2)∫_0^∞ E²/X dX`. -/
@[expose] noncomputable def axisDatum (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (eta : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∫ X in Ioi 0, canonicalKernel F XR c eta X
/-- The energy density `U² - E²/2` of the moment `S`. -/
@[expose] noncomputable def energyDensity (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (eta X : ℝ) : ℝ :=
  U F XR (X, eta) ^ 2 - E F XR c (X, eta) ^ 2 / 2
/-- The total energy moment `S(∞) = ∫_0^∞ (U² - E²/2) dX`. -/
@[expose] noncomputable def totalS (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (eta : ℝ) : ℝ :=
  ∫ X in Ioi 0, energyDensity F XR c eta X
/-- The angular-axial moment `J(X) = ∫_0^X HU`. -/
noncomputable def J (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (eta X : ℝ) : ℝ :=
  ∫ u in Ioc 0 X, H F XR c (u, eta) * U F XR (u, eta)

/-- The heated profile with the heat factor replaced by its smooth extension, defined off the
physical band as well. -/
@[expose] noncomputable def extendedHeatE (F : Profile) (XR : ℝ) (p : ℝ × ℝ) : ℝ :=
  OutgoingDilation.E F XR p * (1 + HeatTailEdit.switch (switchRadius F XR) p.1 *
    (HeatProfileExtension.physicalProfile (1 + F.data.h) p.1 p.2 - 1))

/-- On the physical domain `heatE` equals its extension `extendedHeatE`. -/
theorem heatE_eq_extended (F : Profile) (XR : ℝ) {p : ℝ × ℝ} (hp : p ∈ domain) :
    heatE F XR p = extendedHeatE F XR p := by
  rw [extendedHeatE, HeatProfileExtension.physicalProfile_eq_profile (1 + F.data.h) hp.1 hp.2]
  rfl

/-- For `X_R > 0` the extended heated profile is smooth on the outgoing profile domain. -/
theorem extendedHeatE_contDiffOn (F : Profile) (XR : ℝ) (hXR : 0 < XR) :
    ContDiffOn ℝ ∞ (extendedHeatE F XR) OutgoingProfile.domain := by
  have hs := (HeatTailEdit.switch_contDiffOn (OutgoingDilation.switchRadius_pos F XR hXR)).comp
    contDiffOn_fst (fun p (hp : p ∈ OutgoingProfile.domain) ↦ hp.1)
  have hp := HeatProfileExtension.physicalProfile_contDiffOn
    (show 1 < 1 + F.data.h by linarith [F.data.h_pos])
  exact (OutgoingDilation.E_contDiffOn F XR hXR).mul
    (contDiffOn_const.add (hs.mul (hp.sub contDiffOn_const)))

/-- Up to the switch radius the heated profile equals the dilated profile. -/
theorem heatE_before (F : Profile) (XR eta X : ℝ) (hXR : 0 < XR) (hX : 0 < X)
    (hXK : X ≤ switchRadius F XR) : heatE F XR (X, eta) = OutgoingDilation.E F XR (X, eta) :=
  HeatTailEdit.edit_before (fun u ↦ OutgoingDilation.E F XR (u, eta)) F.data.h _
    (OutgoingDilation.switchRadius_pos F XR hXR) hX hXK

/-- Beyond the switch radius the heated profile is the physical heat edit. -/
private theorem heatE_after (F : Profile) (XR eta X : ℝ) (hXR : 0 < XR)
    (hXK : switchRadius F XR ≤ X) :
    heatE F XR (X, eta) = ParametricHeatTail.physicalEdit F.data (switchRadius F XR) eta X := by
  unfold heatE ParametricHeatTail.physicalEdit HeatTailEdit.outgoingEdit HeatTailEdit.edit
  rw [OutgoingDilation.E_eq_clean_switch_profile F XR eta X hXR hXK]

/-- Beyond the switch radius the compensated profile is the physical heat edit. -/
theorem E_after_switch (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (eta X : ℝ) (hXR : 0 < XR)
    (hXK : switchRadius F XR ≤ X) :
    E F XR c (X, eta) = ParametricHeatTail.physicalEdit F.data (switchRadius F XR) eta X := by
  rw [E, patchIncrement, OutgoingDilation.correction_zero_after_switch F XR X hXR (c eta) hXK,
    mul_zero, add_zero, heatE_after F XR eta X hXR hXK]

/-- The second reserved patch lies below the switch radius. -/
private theorem patch_below_switch (F : Profile) (XR X : ℝ) (hXR : 0 < XR)
    (hpatch : X / patchRadius F XR ∈ Icc compensationPatch.left compensationPatch.right) :
    X < switchRadius F XR :=
  ((div_le_iff₀' (OutgoingDilation.patchRadius_pos F XR hXR)).mp hpatch.2).trans_lt
    (OutgoingDilation.patch_before_switch F XR hXR)

/-- On the second reserved patch the compensated profile is the patch model with coefficients
`c(η)`. -/
private theorem E_on_patch (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (eta X : ℝ) (hXR : 0 < XR)
    (hX : 0 < X)
    (hpatch : X / patchRadius F XR ∈ Icc compensationPatch.left compensationPatch.right) :
    E F XR c (X, eta) = TerminalCompensation.physicalProfile compensationPatch F.data.core.lam
      (patchRadius F XR) (shapedPatchAmplitude F eta) (c eta) X := by
  rw [E, heatE_before F XR eta X hXR hX (patch_below_switch F XR X hXR hpatch).le,
    OutgoingDilation.patch_model F XR eta X hXR hpatch]
  unfold patchIncrement TerminalCompensation.physicalProfile TerminalCompensation.cleanProfile
  ring

/-- The patch increment is the patch model with coefficients minus the clean patch model. -/
private theorem patchIncrement_eq_difference (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (eta X : ℝ) :
    patchIncrement F XR c (X, eta) =
      TerminalCompensation.physicalProfile compensationPatch F.data.core.lam
        (patchRadius F XR) (shapedPatchAmplitude F eta) (c eta) X -
      TerminalCompensation.cleanProfile F.data.core.lam (patchRadius F XR)
          (shapedPatchAmplitude F eta) X := by
  unfold patchIncrement TerminalCompensation.physicalProfile TerminalCompensation.cleanProfile
  ring

/-- The bump correction vanishes outside the patch interval. -/
private theorem correction_zero_outside (c : Coeff) {x : ℝ}
    (hx : x ∉ Icc compensationPatch.left compensationPatch.right) :
    SeparatedBumps.correction compensationPatch c x = 0 :=
  not_not.mp fun hn ↦ hx (SeparatedBumps.correction_support compensationPatch c hn)

/-- The three moment integrands of the patch increment: `(A² - B²)/X`, `A² - B²` and `√(2X)(A - B)`.
-/
noncomputable def patchRow (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (eta : ℝ) (i : Fin 3) (X : ℝ) :
    ℝ :=
  let A := TerminalCompensation.physicalProfile compensationPatch F.data.core.lam
    (patchRadius F XR) (shapedPatchAmplitude F eta) (c eta) X
  let B :=
      TerminalCompensation.cleanProfile F.data.core.lam (patchRadius F XR)
        (shapedPatchAmplitude F eta) X
  ![(A ^ 2 - B ^ 2) / X, A ^ 2 - B ^ 2, Real.sqrt (2 * X) * (A - B)] i

/-- The patch rows are integrable on `(0, ∞)`. -/
private theorem patchRow_integrable (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (eta : ℝ)
    (i : Fin 3) (hXR : 0 < XR) : IntegrableOn (patchRow F XR c eta i) (Ioi 0) := by
  have hi := TerminalCompensation.physicalMoments_integrable compensationPatch F.data.core.lam
    (patchRadius F XR) (shapedPatchAmplitude F eta) (OutgoingDilation.patchRadius_pos F XR hXR)
        (c eta)
  fin_cases i
  exacts [hi.1.integrableOn, hi.2.1.integrableOn, hi.2.2.integrableOn]

/-- The integral of the `i`-th patch row is the `i`-th patch moment of the coefficients. -/
private theorem patchRow_integral (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (eta : ℝ)
    (i : Fin 3) (hXR : 0 < XR) :
    (∫ X in Ioi 0, patchRow F XR c eta i X) =
      TerminalCompensation.physicalMoments compensationPatch F.data.core.lam
        (patchRadius F XR) (shapedPatchAmplitude F eta) (c eta) i := by
  have he := TerminalCompensation.physicalMoments_positive_radius compensationPatch F.data.core.lam
    (patchRadius F XR) (shapedPatchAmplitude F eta) (OutgoingDilation.patchRadius_pos F XR hXR)
        (c eta)
  fin_cases i
  exacts [(congrFun he 0).symm, (congrFun he 1).symm, (congrFun he 2).symm]

/-- The three moment integrands of the change from the dilated profile to a profile `G`:
`(G² - E_dil²)/X`, `G² - E_dil²` and `√(2X)(G - E_dil)`. -/
@[expose]
noncomputable def momentRow (F : Profile) (XR : ℝ) (G : ℝ × ℝ → ℝ) (eta : ℝ) (i : Fin 3) (X : ℝ) :
    ℝ :=
  ![(G (X, eta) ^ 2 - OutgoingDilation.E F XR (X, eta) ^ 2) / X,
    G (X, eta) ^ 2 - OutgoingDilation.E F XR (X, eta) ^ 2,
    Real.sqrt (2 * X) * (G (X, eta) - OutgoingDilation.E F XR (X, eta))] i

/-- The three moment integrands of the total change `E - E_dil`. -/
@[expose]
noncomputable def changeRow (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (eta : ℝ) (i : Fin 3) (X : ℝ) :
    ℝ :=
  momentRow F XR (E F XR c) eta i X

/-- In the coordinate `y = log (X / X_R)`, `√(2 X_R e^y) = √(2 X_R) e^{y/2}`. -/
theorem sqrt_radius_exp (XR y : ℝ) :
    Real.sqrt (2 * (XR * Real.exp y)) = Real.sqrt (2 * XR) * Real.exp (y / 2) := by
  rw [← mul_assoc, Real.sqrt_mul' _ (Real.exp_pos y).le, Real.exp_half y]

section Compensated

/-! Both the physical profile `E` and its extension to an open band have the form
`G = heat + patchIncrement`, where `heat` agrees with the dilated profile up to the switch radius.
The moment bookkeeping of Proposition A.7 only uses this form. -/

variable {F : Profile} {XR : ℝ} {heat G : ℝ × ℝ → ℝ} {c : ℝ → Coeff} {eta : ℝ}

/-- Up to the patch radius `G = heat + patchIncrement` equals the dilated profile. -/
theorem compensated_before_patch (hXR : 0 < XR)
    (hG : ∀ X, G (X, eta) = heat (X, eta) + patchIncrement F XR c (X, eta))
    (hh : ∀ X, 0 < X → X ≤ switchRadius F XR → heat (X, eta) = OutgoingDilation.E F XR (X, eta))
    {X : ℝ} (hX : 0 < X) (hpatch : X ≤ patchRadius F XR) :
    G (X, eta) = OutgoingDilation.E F XR (X, eta) := by
  have hP := OutgoingDilation.patchRadius_pos F XR hXR
  have hK : X ≤ switchRadius F XR := hpatch.trans ((le_mul_of_one_le_right hP.le
    compensationPatch.ordered.le).trans (OutgoingDilation.patch_before_switch F XR hXR).le)
  have hc : SeparatedBumps.correction compensationPatch (c eta) (X / patchRadius F XR) = 0 := by
    by_contra hn
    have ht := SeparatedBumps.correction_tsupport compensationPatch (c eta) (subset_tsupport _ hn)
    exact (not_lt_of_ge ((div_le_one hP).mpr hpatch)) ht.1
  rw [hG, hh X hX hK, patchIncrement, hc, mul_zero, add_zero]

/-- If the patch moments of `c(η)` cancel the debts `D` of `heat` beyond the switch radius, then
the three moment changes of `G = heat + patchIncrement` are integrable on `(0, ∞)` with integral
zero. -/
theorem momentRow_compensated (hXR : 0 < XR)
    (hG : ∀ X, G (X, eta) = heat (X, eta) + patchIncrement F XR c (X, eta))
    (hh : ∀ X, 0 < X → X ≤ switchRadius F XR → heat (X, eta) = OutgoingDilation.E F XR (X, eta))
    {D : Coeff} (hi : ∀ i, IntegrableOn (momentRow F XR heat eta i) (Ioi (switchRadius F XR)))
    (hD : ∀ i, ∫ X in Ioi (switchRadius F XR), momentRow F XR heat eta i X = D i)
    (hm : TerminalCompensation.physicalMoments compensationPatch F.data.core.lam
      (patchRadius F XR) (shapedPatchAmplitude F eta) (c eta) + D = 0) (i : Fin 3) :
    IntegrableOn (momentRow F XR G eta i) (Ioi 0) ∧ ∫ X in Ioi 0, momentRow F XR G eta i X = 0 := by
  have hK := OutgoingDilation.switchRadius_pos F XR hXR
  have hz X (hX : 0 < X) (hXK : X ≤ switchRadius F XR) : momentRow F XR heat eta i X = 0 := by
    fin_cases i <;> simp [momentRow, hh X hX hXK]
  have hdec X (hX : 0 < X) :
      momentRow F XR G eta i X = momentRow F XR heat eta i X + patchRow F XR c eta i X := by
    have hl := patchIncrement_eq_difference F XR c eta X
    have hB : heat (X, eta) = TerminalCompensation.cleanProfile F.data.core.lam (patchRadius F XR)
          (shapedPatchAmplitude F eta) X ∨
        TerminalCompensation.physicalProfile compensationPatch F.data.core.lam (patchRadius F XR)
          (shapedPatchAmplitude F eta) (c eta) X = TerminalCompensation.cleanProfile
          F.data.core.lam (patchRadius F XR) (shapedPatchAmplitude F eta) X := by
      by_cases hp : X / patchRadius F XR ∈ Icc compensationPatch.left compensationPatch.right
      · exact .inl ((hh X hX (patch_below_switch F XR X hXR hp).le).trans
          (OutgoingDilation.patch_model F XR eta X hXR hp))
      · refine .inr ?_
        simp [TerminalCompensation.physicalProfile, TerminalCompensation.cleanProfile,
          correction_zero_outside (c eta) hp]
    fin_cases i <;> simp only [momentRow, patchRow, hG, hl] <;> norm_num <;>
      rcases hB with h | h <;> rw [h] <;> ring
  have hz' : ∀ X ∈ Ioi 0 \ Ioi (switchRadius F XR), momentRow F XR heat eta i X = 0 :=
    fun X hX ↦ hz X hX.1 (not_lt.mp hX.2)
  have hi0 := (hi i).of_forall_sdiff_eq_zero measurableSet_Ioi hz'
  have hp := patchRow_integrable F XR c eta i hXR
  refine ⟨(hi0.add hp).congr_fun (fun X hX ↦ (hdec X hX).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hdec, integral_add hi0 hp,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi (Ioi_subset_Ioi hK.le) hz',
    hD, patchRow_integral F XR c eta i hXR]
  rw [add_comm]
  exact congrFun hm i

/-- If `G` equals the dilated profile up to the patch radius and its first moment change is
integrable with integral zero, then in the coordinate `y = log X` its pressure
`-(1/2)∫_{e^y}^∞ G²/X dX` is the dilated pressure at the patch radius plus
`(1/2)∫_{log X_patch}^y G(e^t, η)² dt`. -/
theorem pressure_exp_primitive (hXR : 0 < XR)
    (hb : ∀ X, 0 < X → X ≤ patchRadius F XR → G (X, eta) = OutgoingDilation.E F XR (X, eta))
    (hi : IntegrableOn (momentRow F XR G eta 0) (Ioi 0))
    (hz : ∫ X in Ioi 0, momentRow F XR G eta 0 X = 0) (y : ℝ) :
    -(1 / 2 : ℝ) * ∫ X in Ioi (Real.exp y), G (X, eta) ^ 2 / X =
      OutgoingDilation.Pi F XR (patchRadius F XR, eta) +
        (1 / 2 : ℝ) * ∫ t in Real.log (patchRadius F XR)..y, G (Real.exp t, eta) ^ 2 := by
  have hP := OutgoingDilation.patchRadius_pos F XR hXR
  have hk : (fun u ↦ G (u, eta) ^ 2 / u) =
      fun u ↦ OutgoingDilation.canonicalKernel F XR eta u + momentRow F XR G eta 0 u := by
    funext u
    simp only [momentRow, OutgoingDilation.canonicalKernel, Matrix.cons_val_zero]
    ring
  have hkI : IntegrableOn (fun u ↦ G (u, eta) ^ 2 / u) (Ioi 0) := by
    rw [hk]
    exact (OutgoingDilation.canonicalKernel_integrable F XR eta hXR).add hi
  have he : -(1 / 2 : ℝ) * ∫ X in Ioi (patchRadius F XR), G (X, eta) ^ 2 / X =
      OutgoingDilation.Pi F XR (patchRadius F XR, eta) := by
    have hs : Ioi (patchRadius F XR) ⊆ Ioi (0 : ℝ) := fun u hu ↦ hP.trans hu
    have hz' : ∫ u in Ioi (patchRadius F XR), momentRow F XR G eta 0 u = 0 := by
      rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (Ioi_subset_Ioi hP.le) fun u hu ↦ ?_, hz]
      simp [momentRow, hb u hu.1 (not_lt.mp hu.2)]
    rw [hk, integral_add ((OutgoingDilation.canonicalKernel_integrable F XR eta hXR).mono_set hs)
      (hi.mono_set hs), hz', add_zero, OutgoingDilation.Pi_canonical F XR eta _ hXR hP]
    rfl
  have hsq (t : ℝ) : |Real.exp t| • (G (Real.exp t, eta) ^ 2 / Real.exp t) =
      G (Real.exp t, eta) ^ 2 := by cas
  have hPi (y : ℝ) : ∫ X in Ioi (Real.exp y), G (X, eta) ^ 2 / X =
      ∫ t in Ioi y, G (Real.exp t, eta) ^ 2 := by
    rw [← Real.image_exp_Ioi, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt) Real.exp_injective.injOn]
    simp_rw [hsq]
  have hI : Integrable (fun t ↦ G (Real.exp t, eta) ^ 2) := by
    rw [← Real.range_exp, ← image_univ] at hkI
    have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ
      (fun y _ ↦ (Real.hasDerivAt_exp y).hasDerivWithinAt) Real.exp_injective.injOn _).mp hkI
    simp_rw [hsq] at h
    simpa only [integrableOn_univ] using h
  have hy := intervalIntegral.integral_Iic_add_Ioi
    (hI.integrableOn (s := Iic y)) (hI.integrableOn (s := Ioi y))
  have ha := intervalIntegral.integral_Iic_add_Ioi
    (hI.integrableOn (s := Iic (Real.log (patchRadius F XR))))
    (hI.integrableOn (s := Ioi (Real.log (patchRadius F XR))))
  have hd := intervalIntegral.integral_Iic_sub_Iic
    (hI.integrableOn (s := Iic (Real.log (patchRadius F XR)))) (hI.integrableOn (s := Iic y))
  have hp := hPi (Real.log (patchRadius F XR))
  rw [Real.exp_log hP] at hp
  rw [hPi, ← he, hp]
  linarith

end Compensated

/-- Up to the patch radius the compensated profile equals the dilated profile. -/
theorem E_before_patch (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (eta X : ℝ)
    (hXR : 0 < XR) (hX : 0 < X) (hpatch : X ≤ patchRadius F XR) :
    E F XR c (X, eta) = OutgoingDilation.E F XR (X, eta) :=
  compensated_before_patch hXR (fun _ ↦ rfl) (fun X hX hK ↦ heatE_before F XR eta X hXR hX hK)
    hX hpatch

/-- Beyond the switch radius the moment changes of `heatE` are the physical heat-debt integrands. -/
private theorem momentRow_heatE_after (F : Profile) (XR eta : ℝ) (i : Fin 3) {X : ℝ} (hXR : 0 < XR)
    (hK : switchRadius F XR ≤ X) :
    momentRow F XR (heatE F XR) eta i X =
      ![HeatTailEdit.squareChange (HeatTailEdit.outgoingProfile F.data (switchRadius F XR) eta)
          F.data.h (ParametricHeatTail.diffusion eta) (switchRadius F XR) X / X,
        HeatTailEdit.squareChange (HeatTailEdit.outgoingProfile F.data (switchRadius F XR) eta)
          F.data.h (ParametricHeatTail.diffusion eta) (switchRadius F XR) X,
        Real.sqrt (2 * X) * HeatTailEdit.change
          (HeatTailEdit.outgoingProfile F.data (switchRadius F XR) eta)
          F.data.h (ParametricHeatTail.diffusion eta) (switchRadius F XR) X] i := by
  simp only [momentRow, heatE_after F XR eta X hXR hK,
    OutgoingDilation.E_eq_clean_switch_profile F XR eta X hXR hK]
  rfl

/-- Compensation data for `F` at radius `X_R`: smooth coefficients on `[-1, 1]` that cancel the
three heat debts, with `‖c‖, ‖∂_η c‖ ≤ C/switchRadius` and a positive patch profile. -/
structure CompensationWitness (F : Profile) (XR C : ℝ) where
  /-- The switch radius parameter is positive. -/
  radius_pos : 0 < XR
  /-- The bump coefficients `c(η)` as a function of the parameter. -/
  coefficients : ℝ → Coeff
  /-- The bump coefficients depend smoothly on the admissible parameter. -/
  smooth : ContDiffOn ℝ ∞ coefficients parameterDomain
  /-- The physical moments of the compensation patch cancel the physical debt. -/
  moments : ∀ eta ∈ parameterDomain,
    TerminalCompensation.physicalMoments compensationPatch F.data.core.lam
      (patchRadius F XR) (shapedPatchAmplitude F eta) (coefficients eta) +
      ParametricTerminalCompensation.physicalDebt F.data (switchRadius F XR) eta = 0
  /-- The coefficient norm is at most the bound divided by the switch radius. -/
  coefficient_bound : ∀ eta ∈ parameterDomain, ‖coefficients eta‖ ≤ C / switchRadius F XR
  /-- The coefficient parameter derivative obeys the same inverse-radius bound. -/
  derivative_bound : ∀ eta ∈ parameterDomain,
    ‖derivWithin coefficients parameterDomain eta‖ ≤ C / switchRadius F XR
  /-- The compensated physical profile is positive at every positive radius. -/
  patch_positive : ∀ eta ∈ parameterDomain, ∀ X : ℝ, 0 < X →
    0 < TerminalCompensation.physicalProfile compensationPatch F.data.core.lam
      (patchRadius F XR) (shapedPatchAmplitude F eta) (coefficients eta) X

namespace CompensationWitness

variable {F : Profile} {XR C : ℝ} (w : CompensationWitness F XR C)

/-- The compensated angular profile is positive on `(0, ∞) × [-1, 1]`. -/
theorem positive (eta X : ℝ) (heta : eta ∈ parameterDomain) (hX : 0 < X) :
    0 < E F XR w.coefficients (X, eta) := by
  by_cases hp : X / patchRadius F XR ∈ Icc compensationPatch.left compensationPatch.right
  · rw [E_on_patch F XR w.coefficients eta X w.radius_pos hX hp]
    exact w.patch_positive eta heta X hX
  · have hc := correction_zero_outside (w.coefficients eta) hp
    rw [E, patchIncrement, hc, mul_zero, add_zero]
    exact mul_pos (OutgoingDilation.E_pos F XR _) (HeatTailEdit.multiplier_bounds F.data.h_pos
      (ParametricHeatTail.diffusion_mem heta).1 hX).1

/-- On the physical band the moment changes of `E` are integrable with integral zero. -/
private theorem changeRow_compensated (eta : ℝ) (i : Fin 3) (heta : eta ∈ parameterDomain) :
    IntegrableOn (changeRow F XR w.coefficients eta i) (Ioi 0) ∧
      ∫ X in Ioi 0, changeRow F XR w.coefficients eta i X = 0 := by
  have hr i X (hX : X ∈ Ioi (switchRadius F XR)) := momentRow_heatE_after F XR eta i w.radius_pos
    (le_of_lt hX)
  have hi := ParametricHeatTail.physical_debts_integrable F.data
    (OutgoingDilation.switchRadius_pos F XR w.radius_pos) heta
  refine momentRow_compensated w.radius_pos (fun _ ↦ rfl)
    (fun X hX hXK ↦ heatE_before F XR eta X w.radius_pos hX hXK) (fun i ↦ ?_)
    (fun i ↦ (setIntegral_congr_fun measurableSet_Ioi (hr i)).trans ?_) (w.moments eta heta) i
  · refine IntegrableOn.congr_fun ?_ (fun X hX ↦ (hr i X hX).symm) measurableSet_Ioi
    fin_cases i
    exacts [hi.1, hi.2.1, hi.2.2]
  · fin_cases i <;> rfl

/-- On the physical band the change rows are integrable. -/
theorem changeRow_integrable (eta : ℝ) (i : Fin 3) (heta : eta ∈ parameterDomain) :
    IntegrableOn (changeRow F XR w.coefficients eta i) (Ioi 0) :=
  (w.changeRow_compensated eta i heta).1

end CompensationWitness

/-- The pressure kernel splits as the dilated kernel plus the first change row. -/
private theorem kernel_decomposition (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (eta X : ℝ) :
    canonicalKernel F XR c eta X =
        OutgoingDilation.canonicalKernel F XR eta X + changeRow F XR c eta 0 X := by
  change E F XR c (X, eta) ^ 2 / X = OutgoingDilation.E F XR (X, eta) ^ 2 / X +
    (E F XR c (X, eta) ^ 2 - OutgoingDilation.E F XR (X, eta) ^ 2) / X
  ring

/-- The energy density is the dilated energy density minus half the second change row. -/
private theorem energy_decomposition (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (eta X : ℝ) :
    energyDensity F XR c eta X =
        OutgoingDilation.energyDensity F XR eta X - changeRow F XR c eta 1 X / 2 := by
  change OutgoingDilation.U F XR (X, eta) ^ 2 - E F XR c (X, eta) ^ 2 / 2 =
    OutgoingDilation.U F XR (X, eta) ^ 2 - OutgoingDilation.E F XR (X, eta) ^ 2 / 2 -
      (E F XR c (X, eta) ^ 2 - OutgoingDilation.E F XR (X, eta) ^ 2) / 2
  ring

/-- `H - H_pow` is the dilated `H - H_pow` plus the third change row. -/
private theorem renormalized_decomposition (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (eta X : ℝ) :
    H F XR c (X, eta) - OutgoingDilation.powerH F XR X =
      (OutgoingDilation.H F XR (X, eta) - OutgoingDilation.powerH F XR X) +
          changeRow F XR c eta 2 X := by
  change Real.sqrt (2 * X) * E F XR c (X, eta) - _ =
    (Real.sqrt (2 * X) * OutgoingDilation.E F XR (X, eta) - _) +
      Real.sqrt (2 * X) * (E F XR c (X, eta) - OutgoingDilation.E F XR (X, eta))
  ring

/-- Beyond the switch radius `U = 0`. -/
theorem U_after_switch (F : Profile) (XR eta X : ℝ) (hXR : 0 < XR)
    (hK : switchRadius F XR ≤ X) : U F XR (X, eta) = 0 :=
  (OutgoingDilation.after_pulse F XR eta X hXR
    ((OutgoingDilation.switchRadius_pos F XR hXR).trans_le hK)
    ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      have hf := OutgoingTail.flattenEnd_gt_core F.data
      have hr := OutgoingTail.releaseStart_gt_flattenEnd F.data
      have ht := OutgoingTail.tailStart_gt_release F.data
      dsimp only [HeatTailEdit.switchStart]
      linarith : F.data.core.endpoint ≤ HeatTailEdit.switchStart F.data)) hXR.le).trans hK)).1

/-- The `J` integrand `HU` is unchanged by the edit. -/
private theorem J_integrand_eq (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (eta X : ℝ)
    (hXR : 0 < XR) (hX : 0 < X) :
    H F XR c (X, eta) * U F XR (X, eta) =
        OutgoingDilation.H F XR (X, eta) * OutgoingDilation.U F XR (X, eta) := by
  have hp : patchIncrement F XR c (X, eta) * U F XR (X, eta) = 0 := by
    rw [patchIncrement, mul_assoc, U, OutgoingDilation.correction_times_U_zero F XR eta X hXR,
      mul_zero]
  have hh : heatE F XR (X, eta) * U F XR (X, eta) =
      OutgoingDilation.E F XR (X, eta) * U F XR (X, eta) := by
    by_cases hle : X ≤ switchRadius F XR
    · rw [heatE_before F XR eta X hXR hX hle]
    · rw [U_after_switch F XR eta X hXR (lt_of_not_ge hle).le, mul_zero, mul_zero]
  have he : E F XR c (X, eta) * U F XR (X, eta) =
      OutgoingDilation.E F XR (X, eta) * U F XR (X, eta) := by
    rw [E, add_mul, hh, hp, add_zero]
  simpa only [H, OutgoingDilation.H, U, mul_assoc] using congrArg (Real.sqrt (2 * X) * ·) he

/-- The moment `J` equals that of the dilated outgoing profile. -/
theorem J_unchanged (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (eta X : ℝ) (hXR : 0 < XR) :
    J F XR c eta X = OutgoingDilation.J F XR eta X :=
  setIntegral_congr_fun measurableSet_Ioc (fun u hu ↦ J_integrand_eq F XR c eta u hXR hu.1)

/-- The entrance radius `X_R` lies below the patch radius. -/
theorem entrance_before_patch (F : Profile) (XR : ℝ) (hXR : 0 < XR) : XR < patchRadius F XR := by
  unfold patchRadius OutgoingDilation.radius
  exact lt_mul_of_one_lt_right hXR (Real.one_lt_exp_iff.mpr
    (F.data.core.holdStart_pos.trans (OutgoingDilation.patchClock_after_hold F)))

namespace CompensationWitness

variable {F : Profile} {XR C : ℝ} (w : CompensationWitness F XR C)

/-- On the physical band the pressure kernel is integrable on `(0, ∞)`. -/
theorem canonicalKernel_integrable (eta : ℝ) (heta : eta ∈ parameterDomain) :
    IntegrableOn (canonicalKernel F XR w.coefficients eta) (Ioi 0) := by
  rw [funext (kernel_decomposition F XR w.coefficients eta)]
  exact (OutgoingDilation.canonicalKernel_integrable F XR eta w.radius_pos).add
    (w.changeRow_integrable eta 0 heta)

/-- The total pressure integral `∫_0^∞ E²/X` is unchanged by the compensated edit. -/
private theorem pressure_integral_unchanged (eta : ℝ) (heta : eta ∈ parameterDomain) :
    (∫ X in Ioi 0, canonicalKernel F XR w.coefficients eta X) =
      ∫ X in Ioi 0, OutgoingDilation.canonicalKernel F XR eta X := by
  simp_rw [kernel_decomposition]
  rw [integral_add (OutgoingDilation.canonicalKernel_integrable F XR eta w.radius_pos)
    (w.changeRow_integrable eta 0 heta), (w.changeRow_compensated eta 0 heta).2, add_zero]

/-- The axis pressure datum equals that of the outgoing profile. -/
theorem axisDatum_eq (eta : ℝ) (heta : eta ∈ parameterDomain) :
    axisDatum F XR w.coefficients eta = F.axisDatum eta := by
  rw [axisDatum, w.pressure_integral_unchanged eta heta]
  change OutgoingDilation.axisDatum F XR eta = F.axisDatum eta
  rw [OutgoingDilation.axisDatum_unchanged F XR w.radius_pos]

/-- On the physical band the energy density is integrable. -/
theorem energy_integrable (eta : ℝ) (heta : eta ∈ parameterDomain) :
    IntegrableOn (energyDensity F XR w.coefficients eta) (Ioi 0) := by
  rw [funext (energy_decomposition F XR w.coefficients eta)]
  exact (OutgoingDilation.energy_integrable F XR eta w.radius_pos).sub
    ((w.changeRow_integrable eta 1 heta).div_const 2)

/-- If `F` is energy balanced, the total energy moment vanishes: `S(∞) = 0`. -/
theorem energy_zero (hF : OutgoingProfile.EnergyBalanced F) (eta : ℝ)
    (heta : eta ∈ parameterDomain) : totalS F XR w.coefficients eta = 0 := by
  unfold totalS
  simp_rw [energy_decomposition]
  rw [integral_sub (OutgoingDilation.energy_integrable F XR eta w.radius_pos)
    ((w.changeRow_integrable eta 1 heta).div_const 2), integral_div,
    (w.changeRow_compensated eta 1 heta).2, zero_div, sub_zero]
  exact OutgoingDilation.energy_zero hF XR eta w.radius_pos ((sq_le_one_iff_abs_le_one eta).mpr
      (abs_le.mpr heta))

/-- On the physical band `H - H_pow` is integrable on `(0, ∞)`. -/
theorem renormalized_integrable (eta : ℝ) (heta : eta ∈ parameterDomain) :
    IntegrableOn (fun X ↦ H F XR w.coefficients (X, eta) - OutgoingDilation.powerH F XR X)
        (Ioi 0) := by
  rw [funext (renormalized_decomposition F XR w.coefficients eta)]
  exact (OutgoingDilation.renormalized_integrable F XR eta w.radius_pos).add
      (w.changeRow_integrable eta 2 heta)

/-- On the physical band the renormalized angular moment vanishes: `∫_0^∞ (H - H_pow) dX = 0`. -/
theorem renormalized_zero (eta : ℝ) (heta : eta ∈ parameterDomain) :
    (∫ X in Ioi 0, H F XR w.coefficients (X, eta) - OutgoingDilation.powerH F XR X) = 0 := by
  simp_rw [renormalized_decomposition]
  rw [integral_add (OutgoingDilation.renormalized_integrable F XR eta w.radius_pos)
    (w.changeRow_integrable eta 2 heta), (w.changeRow_compensated eta 2 heta).2, add_zero]
  exact OutgoingDilation.renormalized_zero F XR eta w.radius_pos

include w in
/-- `U` is integrable on `(0, ∞)`. -/
theorem mass_integrable (eta : ℝ) : IntegrableOn (fun X ↦ U F XR (X, eta)) (Ioi 0) :=
  OutgoingDilation.mass_integrable F XR eta w.radius_pos

/-- `HU` is integrable on `(0, ∞)`. -/
theorem angular_integrable (eta : ℝ) :
    IntegrableOn (fun X ↦ H F XR w.coefficients (X, eta) * U F XR (X, eta)) (Ioi 0) :=
  IntegrableOn.congr_fun (OutgoingDilation.angular_integrable F XR eta w.radius_pos)
    (fun X hX ↦ (J_integrand_eq F XR w.coefficients eta X w.radius_pos hX).symm) measurableSet_Ioi

include w in
/-- `M(∞) = ∫_0^∞ U = 0`. -/
theorem mass_zero (eta : ℝ) : (∫ X in Ioi 0, U F XR (X, eta)) = 0 :=
  OutgoingDilation.mass_total_zero F XR eta w.radius_pos

/-- `J(∞) = ∫_0^∞ HU = 0`. -/
theorem angular_zero (eta : ℝ) :
    (∫ X in Ioi 0, H F XR w.coefficients (X, eta) * U F XR (X, eta)) = 0 :=
  (setIntegral_congr_fun measurableSet_Ioi fun X hX ↦
    J_integrand_eq F XR w.coefficients eta X w.radius_pos hX).trans
    (OutgoingDilation.angular_total_zero F XR eta w.radius_pos)

end CompensationWitness

/-! Pressure regularity is proved using finite integrals with free bump
coefficients, then composing with the constructed relative smooth branch. -/

/-- The compensated profile in the logarithmic coordinate `y = log X`, with free coefficients `c`.
-/
@[expose] noncomputable def freeLogE (F : Profile) (XR : ℝ) (z : (Coeff × ℝ) × ℝ) : ℝ :=
  extendedHeatE F XR (Real.exp z.2, z.1.2) + shapedPatchAmplitude F z.1.2 *
    SeparatedBumps.correction compensationPatch z.1.1 (Real.exp z.2 / patchRadius F XR)

/-- For `X_R > 0`, `freeLogE` is jointly smooth in `(c, η, y)`. -/
theorem freeLogE_contDiff (F : Profile) (XR : ℝ) (hXR : 0 < XR) :
    ContDiff ℝ ∞ (freeLogE F XR) := by
  have he : ContDiff ℝ ∞ (fun z : (Coeff × ℝ) × ℝ ↦
      extendedHeatE F XR (Real.exp z.2, z.1.2)) :=
    (extendedHeatE_contDiffOn F XR hXR).comp_contDiff
      (contDiff_snd.exp.prodMk contDiff_fst.snd) (fun z ↦ ⟨Real.exp_pos _, mem_univ _⟩)
  have hc : ContDiff ℝ ∞ (fun z : (Coeff × ℝ) × ℝ ↦
      SeparatedBumps.correction compensationPatch z.1.1 (Real.exp z.2 / patchRadius F XR)) :=
    (SeparatedBumps.correction_joint_contDiff compensationPatch).comp
      (contDiff_fst.fst.prodMk (contDiff_snd.exp.div_const _))
  exact he.add (((OutgoingDilation.shapedPatchAmplitude_contDiff F).comp contDiff_fst.snd).mul hc)

/-- On the physical band `freeLogE` at `c = c(η)` is `E(e^y, η)`. -/
theorem freeLogE_eq (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (eta y : ℝ)
    (heta : eta ∈ parameterDomain) :
    freeLogE F XR ((c eta, eta), y) = E F XR c (Real.exp y, eta) := by
  rw [E, heatE_eq_extended F XR (show (Real.exp y, eta) ∈ domain from ⟨Real.exp_pos _, heta⟩)]
  rfl

/-- A smooth function `f(z, t)` has a smooth primitive `(z, s) ↦ ∫_a^s f(z, t) dt`. -/
theorem anchoredPrimitive_contDiff {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (f : P × ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    ContDiff ℝ ∞ (fun z : P × ℝ ↦ ∫ t in a..z.2, f (z.1, t)) := by
  have h := PDE.Analysis.contDiff_backwardPrimitive (X := P)
    (hf.comp (contDiff_snd.prodMk contDiff_fst)) a
  convert (h.comp (contDiff_snd.prodMk contDiff_fst)).neg using 2 with z
  simp [PDE.Analysis.backwardPrimitive, intervalIntegral.integral_symm z.2 a]

namespace CompensationWitness

variable {F : Profile} {XR C : ℝ} (w : CompensationWitness F XR C)

/-- `Π(e^y, η)` is the dilated pressure at the patch radius plus `(1/2)∫_{log X_patch}^y E² dt`. -/
theorem Pi_exp_primitive (eta y : ℝ) (heta : eta ∈ parameterDomain) :
    Pi F XR w.coefficients (Real.exp y, eta) = OutgoingDilation.Pi F XR (patchRadius F XR, eta) +
      (1 / 2 : ℝ) * ∫ t in Real.log (patchRadius F XR)..y,
        freeLogE F XR ((w.coefficients eta, eta), t) ^ 2 := by
  simp_rw [freeLogE_eq F XR w.coefficients eta _ heta]
  exact pressure_exp_primitive w.radius_pos
    (fun X hX hp ↦ E_before_patch F XR _ eta X w.radius_pos hX hp)
    (w.changeRow_integrable eta 0 heta) ((w.changeRow_compensated eta 0 heta).2) y

end CompensationWitness

/-- Between the patch and the switch radius the compensated profile equals the dilated profile. -/
theorem E_between_patch_and_switch (F : Profile) (XR : ℝ) (c : ℝ → Coeff)
    (eta X : ℝ) (hXR : 0 < XR) (hX : 0 < X)
    (hpatch : patchRadius F XR * compensationPatch.right ≤ X)
    (hswitch : X ≤ switchRadius F XR) : E F XR c (X, eta) = OutgoingDilation.E F XR (X, eta) := by
  have hc : SeparatedBumps.correction compensationPatch (c eta) (X / patchRadius F XR) = 0 := by
    by_contra hn
    have ht := SeparatedBumps.correction_tsupport compensationPatch (c eta) (subset_tsupport _ hn)
    exact (not_lt_of_ge ((le_div_iff₀' (OutgoingDilation.patchRadius_pos F XR hXR)).mpr hpatch))
      ht.2
  rw [E, heatE_before F XR eta X hXR hX hswitch, patchIncrement, hc, mul_zero, add_zero]

/-- If `log(X/K) + 1/5 ≥ 1/2` and `K > 0`, then `X ≥ K`. -/
theorem full_switch_above_radius {K X : ℝ} (hK : 0 < K) (hX : 0 < X)
    (hfull : 1 / 2 ≤ Real.log (X / K) + 1 / 5) : K ≤ X :=
  (one_le_div hK).mp ((Real.log_nonneg_iff (div_pos hX hK)).mp (by linarith))

/-- Once the heat switch is complete the compensated profile is the carrier amplitude times the heat
profile times the tail shape. -/
theorem E_full_switch (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (eta X : ℝ)
    (hXR : 0 < XR) (hX : 0 < X)
    (hfull : 1 / 2 ≤ Real.log (X / switchRadius F XR) + 1 / 5) :
    E F XR c (X, eta) =
      (OutgoingDilation.carrierAmplitude F * (switchRadius F XR) ^ HeatTailEdit.exponent F.data.h) *
        RadialHeatProfile.spatialProfile (1 + F.data.h) (ParametricHeatTail.diffusion eta) X *
          OutgoingTail.tailShape F.data (Real.log (X / switchRadius F XR) + 1 / 5) := by
  rw [E_after_switch F XR c eta X hXR
    (full_switch_above_radius (OutgoingDilation.switchRadius_pos F XR hXR) hX hfull)]
  exact HeatTailEdit.outgoingEdit_heat_factorization F.data _ _
    (OutgoingDilation.switchRadius_pos F XR hXR) hX hfull

/-- Three units into the tail the compensated profile is the carrier amplitude times the spatial
heat profile. -/
theorem E_eventual_heat (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (eta X : ℝ)
    (hXR : 0 < XR) (hX : 0 < X)
    (hlate : 3 ≤ Real.log (X / switchRadius F XR) + 1 / 5) :
    E F XR c (X, eta) =
      (OutgoingDilation.carrierAmplitude F * (switchRadius F XR) ^ HeatTailEdit.exponent F.data.h) *
        RadialHeatProfile.spatialProfile (1 + F.data.h) (ParametricHeatTail.diffusion eta) X := by
  rw [E_full_switch F XR c eta X hXR hX (by linarith), OutgoingTail.tailShape_late F.data hlate,
      mul_one]

end NavierStokes.HeatedOutgoing
