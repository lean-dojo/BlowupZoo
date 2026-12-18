/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import DeGregorio.Blowup
import DeGregorio.Comparator.PrincipalValue
import DeGregorio.Dynamics.Physical.Convergence
import DeGregorio.Dynamics.Physical.InitialTrace
import DeGregorio.Stability.Nonlocal.Canonical.Profile
import DeGregorio.Stability.TimeDerivative.Coercivity.Profile
import PDE.Analysis.Fourier.HilbertTransform.PrincipalValue
import PDE.Analysis.Fourier.HilbertTransform.PrincipalValue.Continuity
import PDE.Analysis.Fourier.HilbertTransform.RealPair
import PDE.Analysis.Fourier.HilbertTransform.Scaling
import PDE.Analysis.Fourier.HilbertTransform.SpectralL2
import PDE.Analysis.Fourier.HilbertTransform.Velocity
import PDE.Spaces.Sobolev.Calculus.Slicing.LineRepresentative.WeakDerivative
import PDE.Spaces.Sobolev.GraphSpace.RealLine.Representative
import PDE.Fluid.DeGregorio.DynamicRescaling.Stationary

/-!
# Solution of the De Gregorio Comparator challenge

`DeGregorioBlowup.deGregorio_blowup` states Theorem 1 of Chen, Hou and Huang, written from the
paper alone in `ComparatorChallenges/DeGregorioBlowup.lean`, in the readings recorded there; where
its readings (R3), (R5) and (R7) say so, it keeps less than the paper. It follows from
`DeGregorio.blowup`:

* the datum, lifetime and physical vorticity are those of `DeGregorio.blowup`; the velocity is
  the physical velocity, whose derivative is the principal value of the vorticity at every point;
* the profile is the continuous representative of the `H¹` limit, the two rates its common
  limiting rate;
* the evolving coordinates are the amplitude and length scale at the inverse clock;
* convergence in `L²((1 + x⁻⁴) dx)` combines the `L²` and singular weighted `L²` limits, the
  origin floor `c x⁻⁴ ≤ φ` of the canonical profile certificate, and oddness.
-/

noncomputable section

open Filter Set MeasureTheory PDE.Analysis
open scoped Topology ENNReal ContDiff

namespace DeGregorioBlowup

/-- The squared `L²` norm tends to zero with the norm. -/
theorem tendsto_lintegral_sq_of_eLpNorm {ι : Type*} {l : Filter ι} {μ : Measure ℝ}
    {F : ι → ℝ → ℝ} (hF : ∀ᶠ i in l, AEStronglyMeasurable (F i) μ)
    (h : Tendsto (fun i ↦ eLpNorm (F i) 2 μ) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫⁻ x, ENNReal.ofReal (F i x ^ 2) ∂μ) l (𝓝 0) := by
  have hpow : Tendsto (fun i ↦ eLpNorm (F i) 2 μ ^ (2 : ℝ)) l (𝓝 0) := by
    have h0 := ((ENNReal.continuous_rpow_const (y := (2 : ℝ))).tendsto 0).comp h
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 2)]
      using h0
  refine hpow.congr' ?_
  filter_upwards [hF] with i hi
  have h2 := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := F i) (p := (2 : NNReal))
    (by norm_num) hi
  simp only [ENNReal.coe_ofNat, NNReal.coe_ofNat] at h2
  rw [h2]
  congr 1
  funext x
  rw [Real.eNorm_eq_ofReal_abs]
  norm_cast
  rw [← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- For odd functions, convergence in `L²` and in the half-line weighted space `L²(φ)` on
`(0, 10)`, with `φ ≥ c x⁻⁴` there, gives convergence in `L²((1 + x⁻⁴) dx)` on the line. -/
theorem tendsto_lintegral_weight_of_odd {ι : Type*} {l : Filter ι} {D : ι → ℝ → ℝ}
    {φ : ℝ → ℝ} {c : ℝ} (hc : 0 < c) (hφm : Measurable φ)
    (hφ : ∀ x ∈ Ioo (0 : ℝ) 10, c / x ^ 4 ≤ φ x)
    (hgood : ∀ᶠ i in l, Measurable (D i) ∧ ∀ x, D i (-x) = -D i x)
    (hL2 : Tendsto (fun i ↦ ∫⁻ x, ENNReal.ofReal (D i x ^ 2)) l (𝓝 0))
    (hW : Tendsto (fun i ↦ ∫⁻ x in Ioo 0 10, ENNReal.ofReal (D i x ^ 2 * φ x)) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫⁻ x, ENNReal.ofReal ((1 + 1 / x ^ 4) * D i x ^ 2)) l (𝓝 0) := by
  set K : ℝ≥0∞ := 2 * ENNReal.ofReal (1 / c) with hK
  have hc' : 0 ≤ 1 / c := (one_div_pos.mpr hc).le
  have hbound : ∀ i, Measurable (D i) → (∀ x, D i (-x) = -D i x) →
      ∫⁻ x, ENNReal.ofReal ((1 + 1 / x ^ 4) * D i x ^ 2) ≤
        2 * (∫⁻ x, ENNReal.ofReal (D i x ^ 2)) +
          K * ∫⁻ x in Ioo 0 10, ENNReal.ofReal (D i x ^ 2 * φ x) := by
    intro i hmeas hi
    set W := ∫⁻ x in Ioo 0 10, ENNReal.ofReal (D i x ^ 2 * φ x) with hWdef
    set F : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (D i x ^ 2) with hFdef
    set G : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (D i x ^ 2 / x ^ 4) with hGdef
    have hFm : Measurable F := ENNReal.measurable_ofReal.comp (hmeas.pow_const 2)
    have hGm : Measurable G := ENNReal.measurable_ofReal.comp
      ((hmeas.pow_const 2).div (measurable_id.pow_const 4))
    have hsplit : (fun x ↦ ENNReal.ofReal ((1 + 1 / x ^ 4) * D i x ^ 2)) =
        fun x ↦ F x + G x := by
      funext x
      simp only [hFdef, hGdef]
      rw [← ENNReal.ofReal_add (sq_nonneg _) (div_nonneg (sq_nonneg _) (by positivity))]
      congr 1
      ring
    have hGeven : ∀ x, G (-x) = G x := by
      intro x
      simp only [hGdef]
      congr 1
      rw [hi x]
      ring
    have hout : ∫⁻ x in (Ioo (-1 : ℝ) 1)ᶜ, G x ≤ ∫⁻ x, F x := by
      refine (setLIntegral_mono hFm fun x hx ↦ ?_).trans (setLIntegral_le_lintegral _ _)
      simp only [hFdef, hGdef]
      apply ENNReal.ofReal_le_ofReal
      have h1 : 1 ≤ |x| := by
        by_contra hlt
        exact hx (abs_lt.mp (not_le.mp hlt))
      have h4 : 1 ≤ x ^ 4 := by
        have h := one_le_pow₀ (n := 4) h1
        rwa [pow_abs, abs_of_nonneg (by positivity)] at h
      exact div_le_self (sq_nonneg _) h4
    have hpos : ∫⁻ x in Ioo (0 : ℝ) 1, G x ≤ ENNReal.ofReal (1 / c) * W := by
      calc ∫⁻ x in Ioo (0 : ℝ) 1, G x
          ≤ ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / c) *
              ENNReal.ofReal (D i x ^ 2 * φ x) := by
            refine setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ?_
            simp only [hGdef]
            rw [← ENNReal.ofReal_mul hc']
            apply ENNReal.ofReal_le_ofReal
            have hx10 : x ∈ Ioo (0 : ℝ) 10 := ⟨hx.1, by linarith [hx.2]⟩
            have hx4 : 0 < x ^ 4 := by have := hx.1; positivity
            have hφx := hφ x hx10
            rw [div_le_iff₀ hx4] at hφx
            rw [div_le_iff₀ hx4]
            have hD := sq_nonneg (D i x)
            calc D i x ^ 2 = 1 / c * (D i x ^ 2 * c) := by field_simp
              _ ≤ 1 / c * (D i x ^ 2 * (φ x * x ^ 4)) := by gcongr
              _ = 1 / c * (D i x ^ 2 * φ x) * x ^ 4 := by ring
        _ = ENNReal.ofReal (1 / c) *
              ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (D i x ^ 2 * φ x) :=
            lintegral_const_mul _ (ENNReal.measurable_ofReal.comp
              ((hmeas.pow_const 2).mul hφm))
        _ ≤ ENNReal.ofReal (1 / c) * W := by
            gcongr
            exact lintegral_mono_set (Ioo_subset_Ioo_right (by norm_num))
    have hneg : ∫⁻ x in Ioo (-1 : ℝ) 0, G x = ∫⁻ x in Ioo (0 : ℝ) 1, G x := by
      have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage
        (measurableSet_Ioo (a := (-1 : ℝ)) (b := 0)) hGm
      have hpre : (Neg.neg ⁻¹' Ioo (-1 : ℝ) 0) = Ioo 0 1 := by
        ext x
        simp only [mem_preimage, mem_Ioo]
        constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
      rw [hpre] at h
      simp only [hGeven] at h
      exact h.symm
    have hin : ∫⁻ x in Ioo (-1 : ℝ) 1, G x ≤
        (∫⁻ x in Ioo (-1 : ℝ) 0, G x) + ∫⁻ x in Ioo (0 : ℝ) 1, G x := by
      have hsub : Ioo (-1 : ℝ) 1 ⊆ Ioo (-1 : ℝ) 0 ∪ Ico 0 1 := by
        intro x hx
        rcases lt_or_ge x 0 with h | h
        · exact Or.inl ⟨hx.1, h⟩
        · exact Or.inr ⟨h, hx.2⟩
      calc ∫⁻ x in Ioo (-1 : ℝ) 1, G x
          ≤ ∫⁻ x in Ioo (-1 : ℝ) 0 ∪ Ico 0 1, G x := lintegral_mono_set hsub
        _ ≤ (∫⁻ x in Ioo (-1 : ℝ) 0, G x) + ∫⁻ x in Ico (0 : ℝ) 1, G x :=
            lintegral_union_le _ _ _
        _ = (∫⁻ x in Ioo (-1 : ℝ) 0, G x) + ∫⁻ x in Ioo (0 : ℝ) 1, G x := by
            rw [setLIntegral_congr (Ioo_ae_eq_Ico (μ := volume)).symm]
    have hI : ∫⁻ x in Ioo (-1 : ℝ) 1, G x ≤ 2 * (ENNReal.ofReal (1 / c) * W) := by
      refine hin.trans ?_
      rw [hneg, ← two_mul]
      gcongr
    have e1 : ∫⁻ x, ENNReal.ofReal ((1 + 1 / x ^ 4) * D i x ^ 2) =
        (∫⁻ x, F x) + ((∫⁻ x in Ioo (-1 : ℝ) 1, G x) + ∫⁻ x in (Ioo (-1 : ℝ) 1)ᶜ, G x) := by
      rw [hsplit, lintegral_add_left hFm, lintegral_add_compl _ measurableSet_Ioo]
    rw [e1]
    calc (∫⁻ x, F x) + ((∫⁻ x in Ioo (-1 : ℝ) 1, G x) + ∫⁻ x in (Ioo (-1 : ℝ) 1)ᶜ, G x)
        ≤ (∫⁻ x, F x) + (2 * (ENNReal.ofReal (1 / c) * W) + ∫⁻ x, F x) :=
          add_le_add le_rfl (add_le_add hI hout)
      _ = 2 * (∫⁻ x, F x) + K * W := by rw [hK]; ring
  have hlim : Tendsto (fun i ↦ 2 * (∫⁻ x, ENNReal.ofReal (D i x ^ 2)) +
      K * ∫⁻ x in Ioo 0 10, ENNReal.ofReal (D i x ^ 2 * φ x)) l (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (a := 2) hL2 (Or.inr (by norm_num))
    have h2 := ENNReal.Tendsto.const_mul (a := K) hW (Or.inr (by
      rw [hK]; exact ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top))
    simpa only [mul_zero, add_zero] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hgood] with i hi
  exact hbound i hi.1 hi.2

open DeGregorio DeGregorio.Dynamics DeGregorio.DynamicRescalingData
open DeGregorio.Stability.EvolvedSpatial SobolevSpace.GraphSpace SobolevSpace.Slices
open PDE.Analysis.Evolution

section Witness

variable (p : Dynamics.LocalInitialization (Certificates.energyThreshold ^ 2))
  (g : GlobalNormalizedH2Trajectory p.datum)

local notation "ρ₀" => ofRates g.forwardRate g.forwardRate
local notation "ω₀" => physicallyReconstructedFields ρ₀ (actualFields g.fields.vorticity)

/-- The profile part of the conclusions: the continuous representative `Ω` of the limiting graph
has `H¹` derivative `Ω'`, the derivative `V` of the limiting velocity is locally integrable and is
almost everywhere the Hilbert transform of `Ω`, the pair solves the stationary equation almost
everywhere, and `Ω` is not almost everywhere zero. -/
private theorem solution_of_blowup_profile
    (blow : PhysicalStationaryBlowup (actualFields g.fields.vorticity) g.forwardRate g.forwardRate
      (Ioo 0 (ρ₀).lifetime)) :
    HasH1Derivative (realLineRepresentative blow.profile)
        (realLineCoordinateCLM (singleDerivIndex 1 0) blow.profile) ∧
      LocallyIntegrable (deriv blow.velocity) ∧
      (∀ᵐ x, HasHilbertTransformAt (realLineRepresentative blow.profile) x
        (deriv blow.velocity x)) ∧
      (∀ᵐ x, (blow.rate * x + ∫ y in (0 : ℝ)..x, deriv blow.velocity y) *
          (realLineCoordinateCLM (singleDerivIndex 1 0) blow.profile : ℝ → ℝ) x =
        (blow.rate + deriv blow.velocity x) * realLineRepresentative blow.profile x) ∧
      ¬ realLineRepresentative blow.profile =ᵐ[volume] 0 := by
  set Ω := realLineRepresentative blow.profile with hΩ
  set Ω' : ℝ → ℝ := (realLineCoordinateCLM (singleDerivIndex 1 0) blow.profile : ℝ → ℝ)
    with hΩ'
  have hΩ'2 : MemLp Ω' 2 := Lp.memLp _
  have hΩ'loc : LocallyIntegrable Ω' := hΩ'2.locallyIntegrable (by norm_num)
  have hinterval : ∀ a b : ℝ, IntervalIntegrable Ω' volume a b := fun a b ↦
    (hΩ'loc.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hH1 : HasH1Derivative Ω Ω' := by
    refine ⟨memLp_realLineRepresentative _, hΩ'2, fun a b ↦ ?_⟩
    change lineRepresentative _ Ω' b - lineRepresentative _ Ω' a = _
    simp only [lineRepresentative]
    rw [← intervalIntegral.integral_interval_sub_left (hinterval 0 b) (hinterval 0 a)]
    ring
  have hΩdiff : ∀ᵐ x, HasDerivAt Ω (Ω' x) x :=
    ae_hasDerivAt_lineRepresentative_of_locallyIntegrable hΩ'loc
  have hΩint : Integrable Ω :=
    blow.continuous_profile.integrable_of_hasCompactSupport blow.compact_profile
  set V := deriv blow.velocity with hV
  have hVloc : LocallyIntegrable V :=
    blow.hilbert_pair.memLp_right.locallyIntegrable (by norm_num)
  have hPVae : ∀ᵐ x, HasHilbertTransformAt Ω x (V x) := by
    obtain ⟨F, hF, hVF⟩ := blow.hilbert_pair
    have h := hasHilbertPV_hilbertTransform_re_ae_of_ae_differentiableAt hΩint
      (hΩdiff.mono fun x hx ↦ hx.differentiableAt) F hF
    filter_upwards [h, hVF] with x hx hvx
    have hre : V x = (hilbertTransform F x).re := by
      rw [← hvx, Complex.ofReal_re]
    rw [hre]
    exact hasHilbertTransformAt_iff.mpr hx
  have hvelint : ∀ x, blow.velocity x = ∫ y in (0 : ℝ)..x, V y := by
    have hcont := continuous_lineRepresentative (f := blow.velocity) hVloc
    have heq : blow.velocity = lineRepresentative blow.velocity V :=
      (blow.continuous_velocity.ae_eq_iff_eq volume hcont).mp
        blow.weak_derivative.ae_eq_lineRepresentative
    intro x
    have h0 := congrFun heq 0
    have hx := congrFun heq x
    rw [blow.velocity_zero] at h0
    simp only [lineRepresentative, intervalIntegral.integral_same] at h0 hx
    linarith
  have hstat : ∀ᵐ x, (blow.rate * x + ∫ y in (0 : ℝ)..x, V y) * Ω' x =
      (blow.rate + V x) * Ω x := by
    filter_upwards [blow.stationary, hΩdiff] with x hx hdx
    simp only [stationaryResidual, one_mul] at hx
    rw [← hV] at hx
    rw [← hvelint x, ← hdx.deriv]
    linarith
  have hne : ¬ Ω =ᵐ[volume] 0 := by
    intro h
    have hsq : (fun x ↦ Ω x ^ 2) =ᵐ[volume] fun _ ↦ (0 : ℝ) :=
      h.mono fun x hx ↦ by simp only [Pi.zero_apply] at hx; simp [hx]
    have hpos := blow.integral_sq_pos
    rw [← hΩ, integral_congr_ae hsq, integral_zero] at hpos
    exact lt_irrefl 0 hpos
  exact ⟨hH1, hVloc, hPVae, hstat, hne⟩

/-- The challenge's conclusions for the solution and the stationary limit of
`DeGregorio.blowup`, before the existential packaging: the physical vorticity is a classical
solution, and it is an expanding asymptotically self-similar singularity with the continuous
representative of the limiting graph as profile and the common limiting rate. -/
theorem solution_of_blowup
    (blow : PhysicalStationaryBlowup (actualFields g.fields.vorticity) g.forwardRate g.forwardRate
      (Ioo 0 (ρ₀).lifetime))
    (hw0 : (fun x ↦ (ω₀).vorticity x 0) = p.datum)
    (hC1 : ContDiffOn ℝ 1 (Function.uncurry (ω₀).vorticity) (univ ×ˢ Ico 0 (ρ₀).lifetime))
    (hinit : ∀ x, HasDerivWithinAt ((ω₀).vorticity x)
      (deriv (fun y ↦ (ω₀).velocity y 0) x * p.datum x -
        (ω₀).velocity x 0 * deriv p.datum x) (Ici 0) 0) :
    IsClassicalSolution (ρ₀).lifetime (ω₀).vorticity ∧
      IsExpandingAsymptoticallySelfSimilarSingularity (ρ₀).lifetime (ω₀).vorticity
        (realLineRepresentative blow.profile) blow.rate blow.rate ∧
      HasH1Derivative (realLineRepresentative blow.profile)
        (realLineCoordinateCLM (singleDerivIndex 1 0) blow.profile) := by
  revert blow hw0 hC1 hinit
  set ρ := g.forwardRate with hρdef
  have hρ : Continuous ρ := g.continuous_forwardRate
  set data := ofRates ρ ρ with hdata
  set physical := physicallyReconstructedFields data (actualFields g.fields.vorticity)
    with hphysical
  set T := data.lifetime with hT
  set G := g.fields.vorticity with hG
  intro blow hw0 hC1 hinit
  have hT0 : 0 < T := blow.lifetime_pos
  have herror := canonical_forcing_energy_le.trans_lt
    Certificates.stabilityBudget_valid.forcing_lt
  have hrate : ∀ τ ∈ Ici (0 : ℝ), ρ τ ≤ -(67 / 100) := fun τ hτ ↦ by
    rw [hρdef, g.forwardRate_of_nonneg hτ]
    exact (p.global_rate_le_neg g le_rfl
      Stability.Nonlocal.Canonical.profileCertificate.toNonlocalCertificate
      Stability.Refined.Canonical.refined_certificate herror hτ).trans_eq (by norm_num)
  have hτ : ∀ t ∈ Ico 0 T, 0 ≤ data.rescaledTime t := fun t ht ↦
    rescaledTime_ofRates_nonneg hρ (by norm_num) hrate ht
  -- The rescaled slices.
  have hslice : ∀ s, 0 ≤ s → ContDiff ℝ 1 (fun y ↦ G y s) := fun s hs ↦
    (g.trajectory (s + 1) (by linarith)).spatial_vorticity s ⟨hs, by linarith⟩
  have hcs : ∀ s, 0 ≤ s → HasCompactSupport (fun y ↦ G y s) := fun s hs ↦
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
      ((g.trajectory (s + 1) (by linarith)).support s ⟨hs, by linarith⟩)
  have hodd : ∀ s, 0 ≤ s → Function.Odd (fun y ↦ G y s) := fun s hs ↦
    ((g.trajectory (s + 1) (by linarith)).odd s ⟨hs, by linarith⟩).1
  -- The evolving amplitude and length scale.
  set A : ℝ → ℝ := fun t ↦ data.vorticityScale (data.rescaledTime t) with hA
  set L : ℝ → ℝ := fun t ↦ data.spatialScale (data.rescaledTime t) with hL
  have hApos : ∀ t, 0 < A t := fun t ↦ vorticityScale_ofRates_pos ρ ρ _
  have hLpos : ∀ t, 0 < L t := fun t ↦ spatialScale_ofRates_pos ρ ρ _
  have hwfun : ∀ t, (fun y ↦ physical.vorticity y t) =
      fun y ↦ (A t)⁻¹ * G ((L t)⁻¹ * y) (data.rescaledTime t) := fun t ↦ by
    funext y
    change (A t)⁻¹ * G (y / L t) (data.rescaledTime t) = _
    rw [div_eq_inv_mul]
  -- The velocity gradient, a principal value at every point.
  set ux : ℝ → ℝ → ℝ := fun x t ↦
    (A t)⁻¹ * hilbertPV (fun y ↦ G y (data.rescaledTime t)) ((L t)⁻¹ * x) with hux
  have hPV : ∀ t ∈ Ico 0 T, ∀ x,
      HasHilbertTransformAt (fun y ↦ physical.vorticity y t) x (ux x t) := by
    intro t ht x
    have hs := hτ t ht
    obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (hcs _ hs) (hslice _ hs)
      one_ne_zero
    have h1 := hasHilbertPV_of_lipschitzWith_compactSupport hK (hcs _ hs) ((L t)⁻¹ * x)
    have h2 := (h1.dilate (inv_pos.mpr (hLpos t))).const_mul (A t)⁻¹
    rw [hwfun t]
    exact hasHilbertTransformAt_iff.mpr h2
  have hvel : ∀ t ∈ Ico 0 T, ∀ x, HasDerivAt (fun y ↦ physical.velocity y t) (ux x t) x := by
    intro t ht x
    have hs := hτ t ht
    have hV := hasDerivAt_hilbertPVVelocity_of_contDiff_one_compactSupport (hslice _ hs)
      (hcs _ hs) (x / L t)
    have h2 := (hV.comp x ((hasDerivAt_id x).div_const (L t))).const_mul (L t / A t)
    have hfun : (fun y ↦ physical.velocity y t) = fun y ↦
        L t / A t * hilbertPVVelocity (fun z ↦ G z (data.rescaledTime t)) (y / L t) := rfl
    rw [hfun]
    simp only [Function.comp_def, id_eq] at h2
    convert h2 using 1
    have hL0 := (hLpos t).ne'
    have hA0 := (hApos t).ne'
    change (A t)⁻¹ * hilbertPV (fun y ↦ G y (data.rescaledTime t)) ((L t)⁻¹ * x) = _
    simp only [div_eq_inv_mul]
    field_simp
  have hu0 : ∀ t, physical.velocity 0 t = 0 := fun t ↦ by
    change L t / A t * hilbertPVVelocity (fun z ↦ G z (data.rescaledTime t)) (0 / L t) = 0
    rw [zero_div, hilbertPVVelocity_zero, mul_zero]
  -- The classical solution.
  have hclassical : IsClassicalSolution T physical.vorticity := by
    refine ⟨hC1, fun t ht ↦ ?_, physical.velocity, ux, hPV,
      fun t ht ↦ ⟨hu0 t, hvel t ht⟩, fun t ht x ↦ ?_⟩
    · have hs := hτ t ht
      rw [hwfun t]
      have h := (hcs _ hs).comp_smul (inv_ne_zero (hLpos t).ne')
      simp only [smul_eq_mul] at h
      exact HasCompactSupport.mul_left (f := fun _ ↦ (A t)⁻¹) h
    · rcases eq_or_lt_of_le ht.1 with h0 | hpos
      · subst h0
        have hx0 : physical.vorticity x 0 = p.datum x := congrFun hw0 x
        rw [(hinit x).derivWithin (uniqueDiffWithinAt_Ici 0), hw0, ← (hvel 0 ht x).deriv, hx0]
        ring
      · have htI : t ∈ Ioo 0 T := ⟨hpos, ht.2⟩
        rw [derivWithin_of_mem_nhds (Ici_mem_nhds hpos)]
        have htr := blow.physical_solution.transport (x := x) htI
        rw [(hvel t ht x).deriv, one_mul] at htr
        linarith
  -- Blowup of the uniform norm.
  have hblow : ∀ M : ℝ, ∀ᶠ t in 𝓝[<] T, ∃ x, M < |physical.vorticity x t| := by
    intro M
    filter_upwards [blow.norm_vorticity_tendsto.eventually_gt_atTop (max M 0),
      Ioo_mem_nhdsLT hT0] with t hnorm htI
    by_contra hcon
    simp only [not_exists, not_lt] at hcon
    have hle : ‖blow.states t‖ ≤ max M 0 :=
      (BoundedContinuousFunction.norm_le (le_max_right _ _)).mpr fun x ↦ by
        rw [blow.states_eq t ⟨htI.1.le, htI.2⟩ x, Real.norm_eq_abs]
        exact (hcon x).trans (le_max_left _ _)
    exact absurd hnorm (not_lt.mpr hle)
  -- The profile.
  obtain ⟨hH1, hVloc, hPVae, hstat, hne⟩ := solution_of_blowup_profile p g blow
  set Ω := realLineRepresentative blow.profile
  set Ω' : ℝ → ℝ := (realLineCoordinateCLM (singleDerivIndex 1 0) blow.profile : ℝ → ℝ)
  set V := deriv blow.velocity
  -- Convergence in the evolving coordinates.
  have hconv : Tendsto (fun t ↦ ∫⁻ x, ENNReal.ofReal
      (convergenceWeight x * (A t * physical.vorticity (L t * x) t - Ω x) ^ 2))
      (𝓝[<] T) (𝓝 0) := by
    set D : ℝ → ℝ → ℝ := fun t x ↦ A t * physical.vorticity (L t * x) t - Ω x with hD
    have hDG : ∀ t x, A t * physical.vorticity (L t * x) t = G x (data.rescaledTime t) :=
      fun t x ↦ vorticityScale_mul_physicallyReconstructedFields x t
    have hgood : ∀ᶠ t in 𝓝[<] T, Measurable (D t) ∧ ∀ x, D t (-x) = -D t x := by
      filter_upwards [Ioo_mem_nhdsLT hT0] with t ht
      have hs := hτ t ⟨ht.1.le, ht.2⟩
      have hDt : D t = fun x ↦ G x (data.rescaledTime t) - Ω x := funext fun x ↦ by
        simp only [hD, hDG]
      refine ⟨?_, fun x ↦ ?_⟩
      · rw [hDt]
        exact ((hslice _ hs).continuous.sub blow.continuous_profile).measurable
      · have hGx : G (-x) (data.rescaledTime t) = -G x (data.rescaledTime t) := hodd _ hs x
        have hΩx : Ω (-x) = -Ω x := blow.odd_profile x
        rw [hDt]
        change G (-x) (data.rescaledTime t) - Ω (-x) = -(G x (data.rescaledTime t) - Ω x)
        rw [hGx, hΩx]
        ring
    have hmeasL2 : ∀ᶠ t in 𝓝[<] T, AEStronglyMeasurable (D t) volume :=
      hgood.mono fun t ht ↦ ht.1.aestronglyMeasurable
    have hmeasW : ∀ᶠ t in 𝓝[<] T, AEStronglyMeasurable
        (fun x ↦ D t x * √(Stability.TimeDerivative.Coercivity.weight x))
        (volume.restrict (Ioo 0 10)) :=
      hgood.mono fun t ht ↦ (ht.1.mul
        (Stability.TimeDerivative.Coercivity.measurable_weight.sqrt)).aestronglyMeasurable
    have hL2 := tendsto_lintegral_sq_of_eLpNorm hmeasL2 blow.vorticity_L2_tendsto
    have hWraw := tendsto_lintegral_sq_of_eLpNorm hmeasW blow.vorticity_weighted_tendsto
    have hW : Tendsto (fun t ↦ ∫⁻ x in Ioo 0 10, ENNReal.ofReal
        (D t x ^ 2 * Stability.TimeDerivative.Coercivity.weight x)) (𝓝[<] T) (𝓝 0) := by
      refine hWraw.congr fun t ↦ setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      rw [mul_pow, Real.sq_sqrt (Stability.TimeDerivative.Coercivity.weight_pos hx).le]
    have h := tendsto_lintegral_weight_of_odd
      Stability.Nonlocal.Canonical.profileCertificate.originFloor_pos
      Stability.TimeDerivative.Coercivity.measurable_weight
      Stability.Nonlocal.Canonical.profileCertificate.origin_floor hgood hL2 hW
    simpa only [convergenceWeight, hD] using h
  have hexp : scalingExponent blow.rate blow.rate = -1 := blow.similarity_exponent
  exact ⟨hclassical, ⟨⟨hblow, ⟨Ω', V, hH1, hVloc, hPVae, hstat⟩, hne, blow.rate_neg,
    A, L, fun t _ ↦ ⟨hApos t, hLpos t⟩, hconv⟩, by rw [hexp]; norm_num⟩, hH1⟩

end Witness

/-- Theorem 1 of Chen, Hou and Huang, in the readings of the challenge, from
`DeGregorio.blowup`. -/
theorem deGregorio_blowup :
    ∃ w₀ : ℝ → ℝ, ContDiff ℝ ∞ w₀ ∧ HasCompactSupport w₀ ∧
      ∃ T > 0, ∃ w : ℝ → ℝ → ℝ, IsClassicalSolution T w ∧ (∀ x, w x 0 = w₀ x) ∧
        ∃ Ω : ℝ → ℝ, ∃ cl cω : ℝ,
          IsExpandingAsymptoticallySelfSimilarSingularity T w Ω cl cω ∧
          scalingExponent cl cω = -1 ∧ HasCompactSupport Ω ∧ ∃ Ω', HasH1Derivative Ω Ω' := by
  obtain ⟨p, g, h⟩ := DeGregorio.blowup
  dsimp only at h
  obtain ⟨-, ⟨blow⟩, hw0, -, -, -, -, hC1, hinit⟩ := h
  obtain ⟨hclassical, hsingular, hH1⟩ := solution_of_blowup p g blow hw0 hC1 hinit
  exact ⟨p.datum, p.smooth, p.compact, _, blow.lifetime_pos, _, hclassical,
    fun x ↦ congrFun hw0 x, _, blow.rate, blow.rate, hsingular, blow.similarity_exponent,
    blow.compact_profile, _, hH1⟩

end DeGregorioBlowup
