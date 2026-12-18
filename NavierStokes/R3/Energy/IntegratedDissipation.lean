/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Energy.ViscousBalance
import NavierStokes.R3.Energy.SpatialCauchySchwarz
import NavierStokes.R3.Energy.SharpBound
import NavierStokes.R3.Energy.ForceL2Norm
import CAS.CEGA

/-!
# Finite integrated dissipation up to the singular time

This is the dissipation part of Lemma 10.4 (`candidate_energy_estimates`): for a
candidate on `[0, 1)`, the dissipation is integrable in time, and
`‖u(T)‖² + 2ν ∫₀ᵀ ‖∇u‖² ≤ (∫₀ᵀ ‖f‖)²` for every `T < 1` and in the limit `T → 1`. The energy
balance is integrated on each `[0, T]`, and an exhaustion gives integrability on `[0, 1)`.

## Main results

* `integrated_energy_balance`: the energy identity integrated over `[0, T]`.
* `candidate_energy_dissipation_le`: the energy and dissipation inequality of Lemma 10.4.
* `candidate_energy_estimates`: all energy conclusions of Lemma 10.4 for one candidate.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 10.4: equation (10.13) and the finite dissipation on `[0, 1)`.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace NavierStokesR3.CompactEnergy

open NavierStokes.ProblemStatement
open NavierStokes.PeriodicUniqueness

/-- The exact energy identity integrated over any shorter time interval. -/
private theorem integrated_energy_balance {ν T : ℝ} {u f : VelocityField}
    {p : PressureField} {K : Set ℝ^3} (hT : 0 < T)
    (hK : IsCompact K) (hu : ContDiffOn ℝ ∞ u (slab 0 T))
    (hp : ContDiffOn ℝ ∞ p (slab 0 T)) (hf : Continuous f)
    (hsupp : ∀ r ∈ Icc (0 : ℝ) T, tsupport (fun x ↦ u (r, x)) ⊆ K)
    (hinitial : ∀ x : ℝ^3, u (0, x) = 0)
    (hdiv : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x, spatialDivergence u t x = 0)
    (hNS : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x,
      ProblemStatement.navierStokesResidual ν u p t x = f (t, x)) :
    l2Sq u T + 2 * ν * (∫ t in (0 : ℝ)..T, dissipation u t) =
      2 * ∫ t in (0 : ℝ)..T, ∫ x, ⟪u (t, x), f (t, x)⟫_ℝ := by
  have hd : IntervalIntegrable (dissipation u) volume 0 T :=
    (dissipation_continuousOn hK hu hsupp).intervalIntegrable_of_Icc hT.le
  have hw : IntervalIntegrable (fun t ↦ ∫ x, ⟪u (t, x), f (t, x)⟫_ℝ) volume 0 T :=
    (forceWork_continuousOn hK hu.continuousOn hf.continuousOn hsupp).intervalIntegrable_of_Icc
      hT.le
  have hb := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le
    (l2Sq_continuousOn hK hu hsupp)
    (fun t ht ↦ hasDerivAt_energy_balance_viscosity hK hu hp
      (hf.comp (continuous_const.prodMk continuous_id)) hsupp ht (hdiv t ht) (hNS t ht))
    ((hd.const_mul (-2 * ν)).add (hw.const_mul 2))
  rw [intervalIntegral.integral_add (hd.const_mul (-2 * ν)) (hw.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hb
  have hzero : l2Sq u 0 = 0 := by simp [l2Sq, hinitial]
  rw [hzero] at hb
  linarith

/-- A candidate restricted to a slab `[0, T] × ℝ³` with `T < 1` is smooth, with slices
supported in `K`. -/
private theorem candidate_on_slab {ν : ℝ} {u f : VelocityField} {p : PressureField}
    {K : Set ℝ^3} (hc : ProblemStatement.CandidateProperties ν u p f K) {T : ℝ} (hT : T < 1) :
    ContDiffOn ℝ ∞ u (slab 0 T) ∧ ContDiffOn ℝ ∞ p (slab 0 T) ∧
      ∀ t ∈ Icc (0 : ℝ) T, tsupport (fun x ↦ u (t, x)) ⊆ K := by
  have hsub : slab 0 T ⊆ preSingularDomain := fun z hz ↦ ⟨⟨hz.1.1, hz.1.2.trans_lt hT⟩, hz.2⟩
  exact ⟨hc.velocity_smooth.mono hsub, hc.pressure_smooth.mono hsub,
    fun t ht ↦ hc.velocity_support t ⟨ht.1, ht.2.trans_lt hT⟩⟩

/-- The dissipation of a paper candidate is integrable in time on the whole
interval before blowup. This is the finite total dissipation conclusion of
Lemma 10.4, in addition to the uniform kinetic-energy bound. -/
private theorem candidate_integrable_dissipation {ν : ℝ} (hν : 0 < ν)
    {u f : VelocityField} {p : PressureField} {K : Set ℝ^3}
    (hc : ProblemStatement.CandidateProperties ν u p f K) :
    IntegrableOn (dissipation u) (Ico (0 : ℝ) 1) := by
  obtain ⟨E, hE, henergy⟩ := hc.energy_bounded
  obtain ⟨C, hC, hforce⟩ := CompactForceBound.exists_uniform_l2sq_bound
    hc.force_smooth.continuous hc.force_support.1
  have hlocal (T : ℝ) (hT : T ∈ Ioo (0 : ℝ) 1) :
      IntegrableOn (dissipation u) (Ioc (0 : ℝ) T) ∧
      (∫ t in Ioc (0 : ℝ) T, ‖dissipation u t‖) ≤ (2 * E + C) / (2 * ν) := by
    obtain ⟨hu, hp, hsupp⟩ := candidate_on_slab hc hT.2
    have hdcont := dissipation_continuousOn hc.support_compact hu hsupp
    have hd : IntervalIntegrable (dissipation u) volume 0 T :=
      hdcont.intervalIntegrable_of_Icc hT.1.le
    refine ⟨hd.1, ?_⟩
    have hwork : IntervalIntegrable (fun t ↦ ∫ x, ⟪u (t, x), f (t, x)⟫_ℝ) volume 0 T :=
      (forceWork_continuousOn hc.support_compact hu.continuousOn
        hc.force_smooth.continuous.continuousOn hsupp).intervalIntegrable_of_Icc hT.1.le
    have hbal := integrated_energy_balance hT.1 hc.support_compact hu hp
      hc.force_smooth.continuous hsupp hc.zero_initial_velocity
      (fun t ht ↦ hc.divergence_free t ⟨ht.1.le, ht.2.trans hT.2⟩)
      (fun t ht ↦ hc.navier_stokes t ⟨ht.1, ht.2.trans hT.2⟩)
    have hworkbound : 2 * (∫ t in (0 : ℝ)..T, ∫ x, ⟪u (t, x), f (t, x)⟫_ℝ) ≤
        (2 * E + C) * T := by
      rw [← intervalIntegral.integral_const_mul]
      calc
        (∫ t in (0 : ℝ)..T, 2 * ∫ x, ⟪u (t, x), f (t, x)⟫_ℝ) ≤
            ∫ t in (0 : ℝ)..T, (2 * E + C) := by
          apply intervalIntegral.integral_mono_on hT.1.le (hwork.const_mul 2)
            intervalIntegrable_const
          intro t ht
          have ht1 : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_lt hT.2⟩
          have hfT := hforce t ⟨ht.1, ht1.2.le⟩
          have huT := henergy t ht1
          have hyoung := force_work_le (hu.contDiff_prodMk_right ht).continuous
            (hc.force_smooth.continuous.comp (continuous_const.prodMk continuous_id))
            (slice_compact hc.support_compact (hsupp t ht)) hfT.1
          change ProblemStatement.SquareIntegrableAtTime u t ∧ (1 / 2 : ℝ) * l2Sq u t ≤ E at huT
          change Integrable (fun x ↦ ‖f (t, x)‖ ^ 2) ∧ l2Sq f t ≤ C at hfT
          linarith [huT.2, hfT.2]
        _ = (2 * E + C) * T := by cas
    have hnonneg : 0 ≤ l2Sq u T := integral_nonneg (fun _ ↦ sq_nonneg _)
    have hd_bound : (∫ t in (0 : ℝ)..T, dissipation u t) ≤ (2 * E + C) / (2 * ν) := by
      apply (le_div_iff₀ (by positivity : 0 < 2 * ν)).2
      have hsize : (2 * E + C) * T ≤ 2 * E + C := by cas
      nlinarith
    simpa only [Real.norm_of_nonneg (dissipation_nonneg u _),
      intervalIntegral.integral_of_le hT.1.le] using hd_bound
  let b : Ioo (0 : ℝ) 1 → ℝ := fun t ↦ t.val
  have hb : Tendsto b (comap b (𝓝[<] (1 : ℝ))) (𝓝 1) := by
    exact tendsto_comap.trans nhdsWithin_le_nhds
  have : NeBot (comap b (𝓝[<] (1 : ℝ))) := by
    apply (inferInstance : NeBot (𝓝[<] (1 : ℝ))).comap_of_range_mem
    rw [show Set.range b = Ioo (0 : ℝ) 1 from Subtype.range_coe_subtype]
    exact Ioo_mem_nhdsLT zero_lt_one
  have hwhole : IntegrableOn (dissipation u) (Ioc (0 : ℝ) 1) :=
    integrableOn_Ioc_of_intervalIntegral_norm_bounded_right
      (l := comap b (𝓝[<] (1 : ℝ))) (b := b)
      (fun t ↦ (hlocal t.val t.property).1) hb
      (Filter.Eventually.of_forall (fun t ↦ (hlocal t.val t.property).2))
  exact (integrableOn_Ico_iff_integrableOn_Ioo).mpr
    ((integrableOn_Ioc_iff_integrableOn_Ioo).mp hwhole)

/-- The velocity's L² norm is at most the accumulated L² norm of its force. -/
private theorem candidate_l2Norm_le_cumulativeForceNorm {ν : ℝ} (hν : 0 < ν)
    {u f : VelocityField} {p : PressureField} {K : Set ℝ^3}
    (hc : ProblemStatement.CandidateProperties ν u p f K)
    {T : ℝ} (hT : T ∈ Ico (0 : ℝ) 1) :
    l2Norm u T ≤ cumulativeForceNorm f T := by
  obtain ⟨hu, hp, hsupp⟩ := candidate_on_slab hc hT.2
  obtain ⟨C, _, hforce⟩ := CompactForceBound.exists_uniform_l2sq_bound
    hc.force_smooth.continuous hc.force_support.1
  apply SharpEnergyBound.sqrt_energy_le_integral hT.1
    (l2Sq_continuousOn hc.support_compact hu hsupp)
    (fun t _ ↦ integral_nonneg (fun _ ↦ sq_nonneg _))
    (by simp [l2Sq, hc.zero_initial_velocity])
    (l2Norm_continuous hc.force_smooth.continuous hc.force_support.1).continuousOn
    (fun t _ ↦ l2Norm_nonneg f t)
    (fun t ht ↦ energy_hasDerivAt hc.support_compact hu hsupp ht)
  intro t ht
  have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hT.2⟩
  have htT : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2.le⟩
  have huT := hu.contDiff_prodMk_right htT
  have hpT := hp.contDiff_prodMk_right htT
  have hcompact := slice_compact hc.support_compact (hsupp t htT)
  have hfT : Continuous (fun x : ℝ^3 ↦ f (t, x)) :=
    hc.force_smooth.continuous.comp (continuous_const.prodMk continuous_id)
  have hwork := work_le_sqrt_l2Sq huT.continuous hfT hcompact
    (hforce t ⟨ht1.1.le, ht1.2.le⟩).1
  rw [energy_balance_viscosity huT hpT hfT hcompact
    (hc.divergence_free t ⟨ht1.1.le, ht1.2⟩) (hc.navier_stokes t ht1)]
  dsimp only [l2Norm]
  have hd := dissipation_nonneg u t
  have hνd : 0 ≤ ν * dissipation u t := mul_nonneg hν.le hd
  nlinarith

/-- The sharp energy and accumulated dissipation inequality from Lemma 10.4,
with the viscosity restored. Both norms use ordinary spatial volume. -/
theorem candidate_energy_dissipation_le {ν : ℝ} (hν : 0 < ν)
    {u f : VelocityField} {p : PressureField} {K : Set ℝ^3}
    (hc : ProblemStatement.CandidateProperties ν u p f K)
    {T : ℝ} (hT : T ∈ Ico (0 : ℝ) 1) :
    l2Sq u T + 2 * ν * (∫ t in (0 : ℝ)..T, dissipation u t) ≤
      (cumulativeForceNorm f T) ^ 2 := by
  rcases hT.1.eq_or_lt with hzero | hpos
  · subst T
    simp [l2Sq, hc.zero_initial_velocity]
  obtain ⟨hu, hp, hsupp⟩ := candidate_on_slab hc hT.2
  have hbal := integrated_energy_balance hpos hc.support_compact hu hp
    hc.force_smooth.continuous hsupp hc.zero_initial_velocity
    (fun t ht ↦ hc.divergence_free t ⟨ht.1.le, ht.2.trans hT.2⟩)
    (fun t ht ↦ hc.navier_stokes t ⟨ht.1, ht.2.trans hT.2⟩)
  rw [hbal, ← integral_l2Norm_cumulative_eq_sq hc.force_smooth.continuous hc.force_support.1,
    ← intervalIntegral.integral_const_mul]
  have hwork : IntervalIntegrable (fun t ↦ ∫ x, ⟪u (t, x), f (t, x)⟫_ℝ) volume 0 T :=
    (forceWork_continuousOn hc.support_compact hu.continuousOn
      hc.force_smooth.continuous.continuousOn hsupp).intervalIntegrable_of_Icc hT.1
  have hq := l2Norm_continuous hc.force_smooth.continuous hc.force_support.1
  have hF := cumulativeForceNorm_continuous hc.force_smooth.continuous hc.force_support.1
  apply intervalIntegral.integral_mono_on hT.1 (hwork.const_mul 2)
    (((continuous_const.mul hq).mul hF).intervalIntegrable 0 T)
  intro t ht
  have ht1 : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, ht.2.trans_lt hT.2⟩
  obtain ⟨C, _, hforce⟩ := CompactForceBound.exists_uniform_l2sq_bound
    hc.force_smooth.continuous hc.force_support.1
  have hcs := work_le_sqrt_l2Sq (hu.contDiff_prodMk_right ht).continuous
    (hc.force_smooth.continuous.comp (continuous_const.prodMk continuous_id))
    (slice_compact hc.support_compact (hsupp t ht)) (hforce t ⟨ht.1, ht1.2.le⟩).1
  have hb := mul_le_mul_of_nonneg_right
    (candidate_l2Norm_le_cumulativeForceNorm hν hc ht1) (l2Norm_nonneg f t)
  change (∫ x, ⟪u (t, x), f (t, x)⟫_ℝ) ≤ l2Norm u t * l2Norm f t at hcs
  dsimp only [Pi.mul_apply]
  nlinarith

/-- Passing to the singular endpoint retains the sharp bound on the total
viscous dissipation. Integrability has already been proved independently. -/
private theorem candidate_total_dissipation_le {ν : ℝ}
    {u f : VelocityField} {p : PressureField} {K : Set ℝ^3}
    (hc : ProblemStatement.CandidateProperties ν u p f K) :
    2 * ν * (∫ t in Ico (0 : ℝ) 1, dissipation u t) ≤
      (cumulativeForceNorm f 1) ^ 2 := by
  rcases le_or_gt ν 0 with hν | hν
  · have hI : 0 ≤ ∫ t in Ico (0 : ℝ) 1, dissipation u t :=
      setIntegral_nonneg measurableSet_Ico fun t _ ↦ dissipation_nonneg u t
    nlinarith [sq_nonneg (cumulativeForceNorm f 1)]
  have hint := candidate_integrable_dissipation hν hc
  have hicc : IntegrableOn (dissipation u) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (integrableOn_Icc_iff_integrableOn_Ico).mpr hint
  have hcont : ContinuousOn
      (fun T ↦ 2 * ν * ∫ t in (0 : ℝ)..T, dissipation u t) (Icc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using
      (intervalIntegral.continuousOn_primitive_interval hicc).const_mul (2 * ν)
  have hF := (cumulativeForceNorm_continuous hc.force_smooth.continuous hc.force_support.1).pow 2
  have hbound (T : ℝ) (hT : T ∈ Ico (0 : ℝ) 1) :
      2 * ν * (∫ t in (0 : ℝ)..T, dissipation u t) ≤ (cumulativeForceNorm f T) ^ 2 := by
    have h := candidate_energy_dissipation_le hν hc hT
    have hE : 0 ≤ l2Sq u T := integral_nonneg (fun _ ↦ sq_nonneg _)
    linarith
  have hlimit := le_on_closure hbound
    (by simpa only [closure_Ico (zero_ne_one : (0 : ℝ) ≠ 1)] using hcont)
    hF.continuousOn
    (show (1 : ℝ) ∈ closure (Ico (0 : ℝ) 1) by
      rw [closure_Ico zero_ne_one]
      exact ⟨zero_le_one, le_rfl⟩)
  simpa only [integral_Ico_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one] using hlimit

/-- The complete energy conclusions of Lemma 10.4 for one paper candidate:
finite accumulated force norm, total dissipation integrability, the
sharp inequality on every shorter interval, and its total-dissipation bound. -/
theorem candidate_energy_estimates {ν : ℝ} (hν : 0 < ν)
    {u f : VelocityField} {p : PressureField} {K : Set ℝ^3}
    (hc : ProblemStatement.CandidateProperties ν u p f K) :
    IntervalIntegrable (l2Norm f) volume 0 1 ∧
    IntegrableOn (dissipation u) (Ico (0 : ℝ) 1) ∧
    (∀ T ∈ Ico (0 : ℝ) 1,
      l2Sq u T + 2 * ν * (∫ t in (0 : ℝ)..T, dissipation u t) ≤
        (cumulativeForceNorm f T) ^ 2) ∧
    2 * ν * (∫ t in Ico (0 : ℝ) 1, dissipation u t) ≤
      (cumulativeForceNorm f 1) ^ 2 :=
  ⟨l2Norm_intervalIntegrable hc.force_smooth.continuous hc.force_support.1 0 1,
    candidate_integrable_dissipation hν hc,
    fun _ hT ↦ candidate_energy_dissipation_le hν hc hT,
    candidate_total_dissipation_le hc⟩

end NavierStokesR3.CompactEnergy
