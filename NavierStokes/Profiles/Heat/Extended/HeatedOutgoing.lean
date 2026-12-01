/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Heat.HeatedOutgoing
public import NavierStokes.Profiles.Heat.Extended.HeatDebts

/-!
# The compensated heated profile on an open parameter neighborhood

The profile of Proposition A.7 is built here on the open band `η ∈ (-3/2, 3/2)`, which the
smoothness statements need, instead of on the physical band `[-1, 1]` of
`Profiles/Heat/HeatedOutgoing.lean`. The compensation coefficients are solved once against the
extended heat debts on the enlarged band (`exists_witness`), with `‖c‖, ‖∂_η c‖ ≤ C/switchRadius`.
Restricting that one solution gives the physical `HeatedOutgoing.CompensationWitness`
(`Witness.physical`), so the physical and extended profiles share the same coefficients. The fields
`E`, `U`, `H` and `Π` are jointly smooth on `(0, ∞) × (-3/2, 3/2)` (`Witness.fields_contDiffAt`),
the three moment changes vanish (`Witness.momentRow_compensated`), and
`ScheduleBounds.energyBalanced` checks `S(∞) = 0` under `λ ≤ 1/120` and the wait `60 log(1/λ)` of
(A.9).

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Proposition A.7: the compensation coefficients and the compensated profile on an open band
  around `[-1, 1]`.
-/

public section

open NavierStokes.TerminalCompensation (Coeff)

noncomputable section

open Set Filter Function MeasureTheory
open scoped ContDiff Topology BigOperators
open NavierStokes.OutgoingProfile (Profile)
open NavierStokes.OutgoingDilation
    (switchRadius patchRadius patchRatio compensationPatch shapedPatchAmplitude)

namespace NavierStokes.ExtendedHeatedOutgoing

/-- The open parameter band `(-3/2, 3/2)`. -/
@[expose] def parameterDomain : Set ℝ := Ioo (-(3 / 2 : ℝ)) (3 / 2)
/-- The open domain `(0, ∞) × (-3/2, 3/2)`. -/
@[expose] def domain : Set (ℝ × ℝ) := Ioi 0 ×ˢ parameterDomain

/-- The band `(-3/2, 3/2)` is open. -/
theorem parameterDomain_open : IsOpen parameterDomain := isOpen_Ioo

/-- The open band lies in the enlarged compact band of the heat debts. -/
private theorem parameterDomain_subset : parameterDomain ⊆ ExtendedHeatDebts.enlargedBand :=
  fun _ h ↦ ⟨h.1.le, h.2.le⟩

/-- The physical band `[-1, 1]` lies in the open band. -/
theorem physicalBand_subset : HeatedOutgoing.parameterDomain ⊆ parameterDomain :=
  ExtendedHeatDebts.physicalBand_subset_openNeighborhood

/-- Every point of the open band has the enlarged band as a neighborhood. -/
private theorem enlargedBand_mem_nhds {eta : ℝ} (heta : eta ∈ parameterDomain) :
    ExtendedHeatDebts.enlargedBand ∈ 𝓝 eta :=
  mem_of_superset (parameterDomain_open.mem_nhds heta) parameterDomain_subset

/-- The heated angular profile, using the smooth extension of the heat factor. -/
noncomputable def heatE (F : Profile) (XR : ℝ) : ℝ × ℝ → ℝ := HeatedOutgoing.extendedHeatE F XR
/-- The compensated angular profile `E = heatE + patchIncrement`. -/
noncomputable def E (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (p : ℝ × ℝ) : ℝ :=
  heatE F XR p + HeatedOutgoing.patchIncrement F XR c p
/-- The axial profile `U`, the same as on the physical band. -/
noncomputable def U (F : Profile) (XR : ℝ) : ℝ × ℝ → ℝ := HeatedOutgoing.U F XR
/-- The angular momentum profile `H = √(2X)·E`. -/
noncomputable def H (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (2 * p.1) * E F XR c p
/-- The pressure kernel `E²/X`. -/
noncomputable def canonicalKernel (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (eta X : ℝ) : ℝ :=
  E F XR c (X, eta) ^ 2 / X
/-- The pressure normalized at radial infinity, `Π(X, η) = -(1/2)∫_X^∞ E²/x dx`. -/
noncomputable def Pi (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (p : ℝ × ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ∫ X in Ioi p.1, canonicalKernel F XR c p.2 X

/-- Coefficients solved once on the enlarged compact band: they cancel the extended heat debts, obey
`‖c‖, ‖∂_η c‖ ≤ C/switchRadius`, and keep the patch profile positive. -/
structure Witness (F : Profile) (XR C : ℝ) where
  /-- The chosen outgoing matching radius is positive. -/
  radius_pos : 0 < XR
  /-- The heat-switch radius is at least one. -/
  switch_large : 1 ≤ switchRadius F XR
  /-- The compensation coefficients as a function of the parameter `η`. -/
  coefficients : ℝ → Coeff
  /-- The compensation coefficients depend smoothly on the enlarged parameter band. -/
  smooth : ContDiffOn ℝ ∞ coefficients ExtendedHeatDebts.enlargedBand
  /-- The compensation moments exactly cancel the extended physical heat debt. -/
  moments : ∀ eta ∈ ExtendedHeatDebts.enlargedBand,
    TerminalCompensation.physicalMoments compensationPatch F.data.core.lam
      (patchRadius F XR) (shapedPatchAmplitude F eta) (coefficients eta) +
      ExtendedHeatDebts.physicalDebt F.data (switchRadius F XR) eta = 0
  /-- The compensation coefficients are bounded by `C` over the switch radius. -/
  coefficient_bound : ∀ eta ∈ ExtendedHeatDebts.enlargedBand,
    ‖coefficients eta‖ ≤ C / switchRadius F XR
  /-- Their within-band derivative is bounded by `C` over the switch radius. -/
  derivative_bound : ∀ eta ∈ ExtendedHeatDebts.enlargedBand,
    ‖derivWithin coefficients ExtendedHeatDebts.enlargedBand eta‖ ≤ C / switchRadius F XR
  /-- The compensated radial profile is positive at every positive radius. -/
  patch_positive : ∀ eta ∈ ExtendedHeatDebts.enlargedBand, ∀ X : ℝ, 0 < X →
    0 < TerminalCompensation.physicalProfile compensationPatch F.data.core.lam
      (patchRadius F XR) (shapedPatchAmplitude F eta) (coefficients eta) X

/-- There are `X_R₀, C > 0` such that a witness exists for every `X_R ≥ X_R₀`. -/
theorem exists_witness (F : Profile) :
    ∃ XR₀ C : ℝ, 0 < XR₀ ∧ 0 < C ∧ ∀ XR : ℝ, XR₀ ≤ XR → Nonempty (Witness F XR C) := by
  obtain ⟨B, hB, hb⟩ := ExtendedHeatDebts.exists_normalized_C1_within_bounds F.data
  obtain ⟨K₀, C, _, hC, hc⟩ :=
      ParametricTerminalCompensation.exists_compensation_for_switch_family
    compensationPatch F.data.core.lam F.data.core.lam_pos.le (patchRatio F)
    (OutgoingDilation.patchRatio_pos F) ExtendedHeatDebts.enlargedBand_isCompact
    ExtendedHeatDebts.enlargedBand_uniqueDiffOn (shapedPatchAmplitude F)
    (OutgoingDilation.shapedPatchAmplitude_contDiff F).contDiffOn
    (fun eta _ ↦ OutgoingDilation.shapedPatchAmplitude_pos F eta)
    (ExtendedHeatDebts.physicalDebt F.data) B hB
    (fun K hK ↦ (ExtendedHeatDebts.normalizedDebt_contDiff F.data hK).contDiffOn) hb
  let A : ℝ := Real.exp (HeatTailEdit.switchStart F.data)
  let XR₀ : ℝ := max K₀ 1 / A
  have hA : 0 < A := Real.exp_pos _
  have hXR₀ : 0 < XR₀ := div_pos (zero_lt_one.trans_le (le_max_right _ _)) hA
  refine ⟨XR₀, C, hXR₀, hC, ?_⟩
  intro XR hlarge
  have hXR : 0 < XR := hXR₀.trans_le hlarge
  have hK : max K₀ 1 ≤ switchRadius F XR := (div_le_iff₀ hA).mp hlarge
  obtain ⟨c, hs, hspec⟩ := hc (switchRadius F XR) ((le_max_left _ _).trans hK)
  have hr := OutgoingDilation.patchRadius_eq_ratio F XR
  refine ⟨{
    radius_pos := hXR
    switch_large := (le_max_right _ _).trans hK
    coefficients := c
    smooth := hs
    moments := fun eta heta ↦ by rw [hr]; exact (hspec eta heta).1
    coefficient_bound := fun eta heta ↦ (hspec eta heta).2.1
    derivative_bound := fun eta heta ↦ (hspec eta heta).2.2.1
    patch_positive := fun eta heta X hX ↦ by rw [hr]; exact (hspec eta heta).2.2.2.2 X hX }⟩

namespace Witness

variable {F : Profile} {XR C : ℝ} (w : Witness F XR C)

/-- The coefficients are smooth on the open band. -/
private theorem coefficients_contDiffOn : ContDiffOn ℝ ∞ w.coefficients parameterDomain :=
  w.smooth.mono parameterDomain_subset

/-- The physical witness obtained by restricting the extended coefficients to `[-1, 1]`. -/
@[expose] noncomputable def physical : HeatedOutgoing.CompensationWitness F XR C where
  radius_pos := w.radius_pos
  coefficients := w.coefficients
  smooth := by exact w.coefficients_contDiffOn.mono physicalBand_subset
  moments := by
    intro eta heta
    have h := w.moments eta (parameterDomain_subset (physicalBand_subset heta))
    rwa [ExtendedHeatDebts.physicalDebt_eq_original F.data
      (OutgoingDilation.switchRadius_pos F XR w.radius_pos) heta] at h
  coefficient_bound := by
    exact fun eta heta ↦ w.coefficient_bound eta (parameterDomain_subset (physicalBand_subset heta))
  derivative_bound := by
    intro eta heta
    have hn := enlargedBand_mem_nhds (physicalBand_subset heta)
    have hd := ((w.smooth.contDiffAt hn).differentiableAt (by simp)).hasDerivAt
    dsimp only [HeatedOutgoing.parameterDomain]
    rw [hd.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)) eta heta)]
    have h := w.derivative_bound eta (parameterDomain_subset (physicalBand_subset heta))
    rwa [derivWithin_of_mem_nhds hn] at h
  patch_positive := by
    exact fun eta heta ↦ w.patch_positive eta (parameterDomain_subset (physicalBand_subset heta))

end Witness

/-- For `X_R > 0` and coefficients smooth on the open band, `E` is smooth on the open domain. -/
theorem E_contDiffOn (F : Profile) (XR : ℝ) (hXR : 0 < XR) {c : ℝ → Coeff}
    (hc : ContDiffOn ℝ ∞ c parameterDomain) : ContDiffOn ℝ ∞ (E F XR c) domain := by
  have hr := (SeparatedBumps.correction_family_contDiffOn compensationPatch hc).comp
    (contDiffOn_snd.prodMk (contDiffOn_fst.div_const (patchRadius F XR)))
    (fun p (hp : p ∈ domain) ↦ ⟨hp.2, mem_univ _⟩)
  exact ((HeatedOutgoing.extendedHeatE_contDiffOn F XR hXR).mono
      fun _ hp ↦ ⟨And.left hp, mem_univ _⟩).add
    (((OutgoingDilation.shapedPatchAmplitude_contDiff F).comp_contDiffOn contDiffOn_snd).mul hr)

/-- On the physical band the extended and physical compensated profiles agree. -/
theorem E_eq_physical (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (eta X : ℝ)
    (heta : eta ∈ HeatedOutgoing.parameterDomain) (hX : 0 < X) :
    E F XR c (X, eta) = HeatedOutgoing.E F XR c (X, eta) := by
  rw [HeatedOutgoing.E, HeatedOutgoing.heatE_eq_extended F XR
    (show (X, eta) ∈ HeatedOutgoing.domain from ⟨hX, heta⟩)]
  rfl

/-- The heated profile is the extended heat edit of the dilated profile. -/
theorem heatE_eq_edit (F : Profile) (XR eta X : ℝ) :
    heatE F XR (X, eta) = ExtendedHeatDebts.edit (fun u ↦ OutgoingDilation.E F XR (u, eta))
      F.data.h (ParametricHeatTail.diffusion eta) (switchRadius F XR) X := by rfl

/-- Up to the switch radius the heated profile equals the dilated profile. -/
private theorem heatE_before (F : Profile) (XR eta X : ℝ) (hXR : 0 < XR) (hX : 0 < X)
    (hle : X ≤ switchRadius F XR) : heatE F XR (X, eta) = OutgoingDilation.E F XR (X, eta) := by
  simp only [heatE_eq_edit, ExtendedHeatDebts.edit, ExtendedHeatDebts.multiplier,
    ExtendedHeatDebts.correction,
    HeatTailEdit.switch_zero (OutgoingDilation.switchRadius_pos F XR hXR) hX hle, zero_mul,
    add_zero, mul_one]

/-- Up to the patch radius the compensated profile equals the dilated profile. -/
theorem E_before_patch (F : Profile) (XR : ℝ) (c : ℝ → Coeff) (eta X : ℝ)
    (hXR : 0 < XR) (hX : 0 < X) (hp : X ≤ patchRadius F XR) :
    E F XR c (X, eta) = OutgoingDilation.E F XR (X, eta) :=
  HeatedOutgoing.compensated_before_patch hXR (fun _ ↦ rfl)
    (fun X hX hK ↦ heatE_before F XR eta X hXR hX hK) hX hp

namespace Witness

variable {F : Profile} {XR C : ℝ} (w : Witness F XR C)

/-- On the open band the three moment changes of `E` are integrable with integral zero. -/
private theorem momentRow_compensated (eta : ℝ) (i : Fin 3) (heta : eta ∈ parameterDomain) :
    IntegrableOn (HeatedOutgoing.momentRow F XR (E F XR w.coefficients) eta i) (Ioi 0) ∧
      ∫ X in Ioi 0, HeatedOutgoing.momentRow F XR (E F XR w.coefficients) eta i X = 0 := by
  have hr i X (hX : X ∈ Ioi (switchRadius F XR)) :
      HeatedOutgoing.momentRow F XR (heatE F XR) eta i X =
        ![ExtendedHeatDebts.squareChange
            (HeatTailEdit.outgoingProfile F.data (switchRadius F XR) eta)
            F.data.h (ParametricHeatTail.diffusion eta) (switchRadius F XR) X / X,
          ExtendedHeatDebts.squareChange
              (HeatTailEdit.outgoingProfile F.data (switchRadius F XR) eta)
            F.data.h (ParametricHeatTail.diffusion eta) (switchRadius F XR) X,
          Real.sqrt (2 * X) * ExtendedHeatDebts.change
            (HeatTailEdit.outgoingProfile F.data (switchRadius F XR) eta)
            F.data.h (ParametricHeatTail.diffusion eta) (switchRadius F XR) X] i := by
    simp only [HeatedOutgoing.momentRow, heatE_eq_edit, ExtendedHeatDebts.squareChange,
      ExtendedHeatDebts.change, ExtendedHeatDebts.edit,
      OutgoingDilation.E_eq_clean_switch_profile F XR eta X w.radius_pos (le_of_lt hX)]
  have hi := ExtendedHeatDebts.physical_debts_integrable F.data w.switch_large eta
  refine HeatedOutgoing.momentRow_compensated w.radius_pos (fun _ ↦ rfl)
    (fun X hX hXK ↦ heatE_before F XR eta X w.radius_pos hX hXK) (fun i ↦ ?_)
    (fun i ↦ (setIntegral_congr_fun measurableSet_Ioi (hr i)).trans ?_)
    (w.moments eta (parameterDomain_subset heta)) i
  · refine IntegrableOn.congr_fun ?_ (fun X hX ↦ (hr i X hX).symm) measurableSet_Ioi
    fin_cases i
    exacts [hi.1, hi.2.1, hi.2.2]
  · fin_cases i <;> rfl

/-- The pressure is smooth on the open domain. In the logarithmic coordinate it is the dilated
pressure at the patch radius plus `(1/2)∫_{log X_patch}^y E(e^t, η)² dt`. -/
private theorem Pi_contDiffOn : ContDiffOn ℝ ∞ (Pi F XR w.coefficients) domain := by
  have hprim (eta y : ℝ) (heta : eta ∈ parameterDomain) :
      Pi F XR w.coefficients (Real.exp y, eta) = OutgoingDilation.Pi F XR (patchRadius F XR, eta) +
        (1 / 2 : ℝ) * ∫ t in Real.log (patchRadius F XR)..y,
          E F XR w.coefficients (Real.exp t, eta) ^ 2 :=
    HeatedOutgoing.pressure_exp_primitive w.radius_pos
      (fun X hX hp ↦ E_before_patch F XR _ eta X w.radius_pos hX hp)
      (w.momentRow_compensated eta 0 heta).1 (w.momentRow_compensated eta 0 heta).2 y
  have hf := (HeatedOutgoing.freeLogE_contDiff F XR w.radius_pos).pow 2
  have hi := HeatedOutgoing.anchoredPrimitive_contDiff _ hf (Real.log (patchRadius F XR))
  have hc : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ ((w.coefficients p.2, p.2), p.1))
      (univ ×ˢ parameterDomain) :=
    ((w.coefficients_contDiffOn.comp contDiffOn_snd (fun _ ↦ And.right)).prodMk
      contDiffOn_snd).prodMk contDiffOn_fst
  have hb : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ OutgoingDilation.Pi F XR (patchRadius F XR, p.2))
      (univ ×ˢ parameterDomain) :=
    (OutgoingDilation.Pi_contDiffOn F XR w.radius_pos).comp
      (contDiffOn_const.prodMk contDiffOn_snd)
      (fun _ _ ↦ ⟨OutgoingDilation.patchRadius_pos F XR w.radius_pos, mem_univ _⟩)
  have hlog : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ ↦ Pi F XR w.coefficients (Real.exp p.1, p.2)) (univ ×ˢ parameterDomain) :=
    (hb.add (contDiffOn_const.mul (hi.comp_contDiffOn hc))).congr fun p hp ↦ hprim p.2 p.1 hp.2
  have hl : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ (Real.log p.1, p.2)) domain :=
    (contDiffOn_fst.log (fun _ hp ↦ ne_of_gt (And.left hp))).prodMk contDiffOn_snd
  exact (hlog.comp hl fun _ hp ↦ ⟨mem_univ _, hp.2⟩).congr fun p hp ↦ by
    simp only [Function.comp_apply, Real.exp_log hp.1]

/-- `E`, `U`, `H` and `Π` are smooth at every point of the open domain. -/
theorem fields_contDiffAt {p : ℝ × ℝ} (hp : p ∈ domain) :
    ContDiffAt ℝ ∞ (E F XR w.coefficients) p ∧ ContDiffAt ℝ ∞ (U F XR) p ∧
      ContDiffAt ℝ ∞ (H F XR w.coefficients) p ∧ ContDiffAt ℝ ∞ (Pi F XR w.coefficients) p := by
  have hn := (isOpen_Ioi.prod parameterDomain_open).mem_nhds hp
  exact ⟨(E_contDiffOn F XR w.radius_pos w.coefficients_contDiffOn).contDiffAt hn,
    ((OutgoingDilation.U_contDiffOn F XR w.radius_pos).mono
      (fun _ hp ↦ ⟨And.left hp, mem_univ _⟩) |>.contDiffAt hn),
    (((contDiffOn_const.mul contDiffOn_fst).sqrt fun _ hp ↦ (mul_pos two_pos (And.left hp)).ne').mul
      (E_contDiffOn F XR w.radius_pos w.coefficients_contDiffOn)).contDiffAt hn,
    w.Pi_contDiffOn.contDiffAt hn⟩

end Witness

/-! The original amplitude is a globally smooth clamped formula. Its
energy equation holds on this explicit open set. The schedule bounds `ScheduleBounds`
place the entire physical band strictly inside that set. -/

/-- Schedule hypotheses: positive coefficient bound, `λ ≤ 1/120`, wait `60 log(1/λ)`, and combined
pulse scale at most `1/1000`. -/
structure ScheduleBounds (F : Profile) : Prop where
  /-- The compensation coefficient bound is positive. -/
  coefficient_pos : 0 < F.coefficientBound
  /-- The pulse parameter lambda is at most one over one hundred twenty. -/
  lambda_small : F.data.core.lam ≤ 1 / 120
  /-- The waiting time is sixty times the logarithm of reciprocal lambda. -/
  wait_eq : F.data.core.wait = 60 * Real.log (1 / F.data.core.lam)
  /-- The combined compensation scale is at most one thousandth. -/
  scale_small : CorrectedPulseAmplitude.combinedScale F.data F.coefficientBound ≤ 1 / 1000

/-- Under the schedule bounds the total energy moment vanishes on the physical band. -/
theorem ScheduleBounds.energyBalanced {F : Profile} (b : ScheduleBounds F) :
    OutgoingProfile.EnergyBalanced F := by
  intro eta heta
  rw [F.totalS_eq]
  exact ((CorrectedPulseAmplitude.amplitude_spec F.reset b.coefficient_pos
    b.lambda_small b.wait_eq b.scale_small).2 eta heta).2.2.1

/-- Between the patch and the switch radius the compensated profile equals the dilated profile. -/
theorem E_between_patch_and_switch (F : Profile) (XR : ℝ) (c : ℝ → Coeff)
    (eta X : ℝ) (hXR : 0 < XR) (hX : 0 < X)
    (hp : patchRadius F XR * compensationPatch.right ≤ X) (hK : X ≤ switchRadius F XR) :
    E F XR c (X, eta) = OutgoingDilation.E F XR (X, eta) := by
  have h := HeatedOutgoing.E_between_patch_and_switch F XR c eta X hXR hX hp hK
  rw [HeatedOutgoing.E, HeatedOutgoing.heatE_before F XR eta X hXR hX hK] at h
  rwa [E, heatE_before F XR eta X hXR hX hK]

/-- An open set containing `[-1, 1]` contains a symmetric interval `(-a, a)` with `1 < a < 3/2`. -/
theorem exists_symmetric_neighborhood {V : Set ℝ} (hV : IsOpen V)
    (hband : HeatedOutgoing.parameterDomain ⊆ V) :
    ∃ a : ℝ, 1 < a ∧ a < 3 / 2 ∧ Ioo (-a) a ⊆ V := by
  obtain ⟨r, hr, hL⟩ := Metric.isOpen_iff.mp hV (-1) (hband (by constructor <;> norm_num))
  obtain ⟨s, hs, hR⟩ := Metric.isOpen_iff.mp hV 1 (hband (by constructor <;> norm_num))
  obtain ⟨d, hd, hdr, hds, hd4⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ r ∧ d ≤ s ∧ d ≤ 1 / 4 :=
    ⟨min (min r s) (1 / 4), lt_min (lt_min hr hs) (by norm_num),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  refine ⟨1 + d, by linarith, by linarith, fun eta heta ↦ ?_⟩
  rw [Real.ball_eq_Ioo] at hL hR
  rcases lt_or_ge eta (-1) with hlow | hlow
  · exact hL ⟨by linarith [heta.1], by linarith⟩
  rcases le_or_gt eta 1 with hhigh | hhigh
  · exact hband ⟨hlow, hhigh⟩
  · exact hR ⟨by linarith, by linarith [heta.2]⟩

end NavierStokes.ExtendedHeatedOutgoing
