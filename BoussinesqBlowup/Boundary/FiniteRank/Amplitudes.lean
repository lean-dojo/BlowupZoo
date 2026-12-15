/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.Certificates
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The amplitudes of the second correction by Duhamel's formula

## Motivation

The hypotheses ask the amplitudes `a_m(t)` of the second correction to be given by Duhamel's
formula (3.33) of Part II (`SpaceTimeSpec.amplitude_eq`). The proof uses their values at time zero
and the equations (3.21), `ȧ = M a - F`. Do these follow from the formula, and can the amplitudes
jump at a knot in time (question `bb-assumed`)?

## The idea

The formula is `a(t) = e^{tM} g(t)` with
`g(t) = a(0) - ∫₀ᵗ e^{-sM} F(s) ds + 1_{t ≥ T} e^{-TM} F_end(T)`. At time zero the integral is
zero and, as `T > 0`, so is the atom: `a(0)` is the initial amplitude. The forcing `F` is zero after
the stopping time `T`, so `s ↦ e^{-sM} F(s)` is integrable on every `[0, u]` once `F` is
integrable on `[0, T]`. Where `F` is continuous, the fundamental theorem of calculus gives
`g'(t) = -e^{-tM} F(t)`; away from `T` the atom is locally constant. The product rule with
`(e^{tM})' = M e^{tM}` and `e^{tM} e^{-tM} = 1` gives `a'(t) = M a(t) - F(t)`. Since the primitive
of an integrable function is continuous, `a` is continuous at every positive time other than `T`,
also at the knots where `F` jumps: the formula leaves no room for a jump there.

## Main results

* `FiniteRankData.duhamelAmplitude_zero`: at time zero the formula gives the initial amplitudes.
* `FiniteRankData.hasDerivAt_duhamelAmplitude`: the formula solves `ȧ = M a - F` where `F` is
  continuous, at positive times other than the stopping time.
* `FiniteRankData.continuousAt_duhamelAmplitude`: the formula is continuous at positive times
  other than the stopping time.
* `FiniteRankData.tendsto_duhamelAmplitude_stoppingTime`: at the stopping time the formula jumps by
  `F_end(T) = D²Ŵ^{(1)}(T, 0)`, from the atom `-F_end(T) δ_T` of the extended forcing.
* `SpaceTimeSpec.amplitude_deriv`, `SpaceTimeSpec.continuousAt_amplitude`,
  `SpaceTimeSpec.tendsto_amplitude_stoppingTime`, `SpaceTimeCertificates.amplitude_zero`: the same
  for the stored amplitudes, which the hypotheses ask to be given by the formula. The first and the
  last were fields of `SpaceTimeSpec` before; the fields `forcing_regular` and `amplitude_eq` give
  them, the last with the positive stopping times of `SpaceTimeCertificates` (`stoppingTime_pos`):
  with `T = 0` the formula adds the jump at time zero.

## Relations

`FiniteRank/Corrections.lean` uses `SpaceTimeCertificates.amplitude_zero` for the jets at time zero
(`SpaceTimeCertificates.originJet_solution_zero`), and `FiniteRank/KernelJets.lean` uses
`SpaceTimeSpec.amplitude_deriv` for the jet equations of the modes. The flow `e^{tM}` is
`FrozenProfile.jetFlow` of `Interfaces/JetFlow.lean`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology

namespace Boussinesq.BoundaryBlowup

namespace FiniteRankData

variable {D : FiniteRankData} {P : FrozenProfile} {m : D.Mode}

/-- After the stopping time the forcing of the amplitudes is zero. Proof: by its definition. -/
theorem amplitudeForcing_of_le {t : ℝ} (ht : D.stoppingTime m ≤ t) :
    D.amplitudeForcing P m t = 0 := by
  simp [amplitudeForcing, not_lt.2 ht]

/-- At time zero Duhamel's formula gives the initial amplitudes
`a(0) = D²F̄_m(0) - D²F̂_m^{(1)}(0)` when the stopping time is positive. Proof: the integral over
`[0, 0]` is zero, the atom is not yet there and `e^{0M} = 1`. -/
theorem duhamelAmplitude_zero (hT : 0 < D.stoppingTime m) :
    D.duhamelAmplitude P m 0 =
      (D.range P m).originJet - (D.computedRaw m 0).firstCorrection.originJet := by
  simp [duhamelAmplitude, not_le.2 hT, P.jetFlow_zero]

/-- The integrand `e^{-sM} F(s)` of Duhamel's formula is integrable on every `[0, u]` with
`u ≥ 0` if the forcing is integrable on `[0, T]`. Proof: on `[0, T]` the flow is bounded, and after
`T` the integrand is zero. -/
theorem intervalIntegrable_duhamelIntegrand
    (hint : IntervalIntegrable (D.amplitudeForcing P m) volume 0 (D.stoppingTime m)) {u : ℝ}
    (hu0 : 0 ≤ u) :
    IntervalIntegrable (fun s ↦ P.jetFlow (-s) (D.amplitudeForcing P m s)) volume 0 u := by
  set F := D.amplitudeForcing P m
  set T := D.stoppingTime m
  have hEc : Continuous fun s : ℝ ↦ P.jetFlow (-s) := P.continuous_jetFlow.comp continuous_neg
  have hF0 : ∀ s, T ≤ s → P.jetFlow (-s) (F s) = 0 := fun s hs ↦ by
    simp [F, amplitudeForcing_of_le hs]
  have hintT : IntervalIntegrable (fun s ↦ P.jetFlow (-s) (F s)) volume 0 T := by
    obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn (hEc.continuousOn (s := uIcc 0 T))
    have hF := intervalIntegrable_iff.1 hint
    rw [intervalIntegrable_iff]
    refine (hF.norm.const_mul C).mono' ?_ ?_
    · exact (isBoundedBilinearMap_apply.continuous).comp_aestronglyMeasurable
        ((hEc.aestronglyMeasurable).prodMk hF.aestronglyMeasurable)
    · refine (ae_restrict_mem measurableSet_uIoc).mono fun s hs ↦ ?_
      calc ‖P.jetFlow (-s) (F s)‖ ≤ ‖P.jetFlow (-s)‖ * ‖F s‖ := (P.jetFlow (-s)).le_opNorm _
        _ ≤ C * ‖F s‖ := by
          gcongr
          exact hC s (uIoc_subset_uIcc hs)
  rcases le_or_gt u T with hu | hu
  · refine hintT.mono_set (uIcc_subset_uIcc left_mem_uIcc ?_)
    rw [uIcc_of_le (hu0.trans hu)]
    exact ⟨hu0, hu⟩
  · refine hintT.trans (((continuous_const (y := (0 : Fin 3 → ℝ))).intervalIntegrable T u).congr_ae
      ?_)
    rw [uIoc_of_le hu.le]
    refine (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_
    exact (hF0 s hs.1.le).symm

/-- The atom `1_{t ≥ T} e^{-TM} F_end(T)` of Duhamel's formula is locally constant away from the
stopping time. Proof: near `t < T` it is zero, near `t > T` it is constant. -/
theorem hasDerivAt_duhamelAtom {t : ℝ} (hT : t ≠ D.stoppingTime m) :
    HasDerivAt (fun s ↦ if D.stoppingTime m ≤ s then
      P.jetFlow (-D.stoppingTime m) (D.raw m (D.stoppingTime m)).originJet else 0) 0 t := by
  rcases lt_or_gt_of_ne hT with hlt | hgt
  · refine (hasDerivAt_const t (0 : Fin 3 → ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hlt] with s hs
    simp [not_le.2 hs]
  · refine (hasDerivAt_const t
      (P.jetFlow (-D.stoppingTime m) (D.raw m (D.stoppingTime m)).originJet)).congr_of_eventuallyEq
      ?_
    filter_upwards [lt_mem_nhds hgt] with s hs
    simp [hs.le]

/-- Duhamel's formula is continuous at every positive time other than the stopping time, if the
forcing is integrable on `[0, T]`. Proof: the primitive of an integrable function is continuous,
the atom is locally constant and the flow is continuous. -/
theorem continuousAt_duhamelAmplitude
    (hint : IntervalIntegrable (D.amplitudeForcing P m) volume 0 (D.stoppingTime m)) {t : ℝ}
    (ht : 0 < t) (hT : t ≠ D.stoppingTime m) :
    ContinuousAt (D.duhamelAmplitude P m) t := by
  have hI : ContinuousAt
      (fun u ↦ ∫ s in (0 : ℝ)..u, P.jetFlow (-s) (D.amplitudeForcing P m s)) t := by
    have h := intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_duhamelIntegrand hint (u := t + 1) (by linarith)) left_mem_uIcc
    rw [uIcc_of_le (by linarith)] at h
    exact h.continuousAt (Icc_mem_nhds ht (by linarith))
  exact P.continuous_jetFlow.continuousAt.clm_apply
    ((continuousAt_const.sub hI).add (hasDerivAt_duhamelAtom (P := P) hT).continuousAt)

/-- At a positive stopping time Duhamel's formula jumps by the atom `D²Ŵ^{(1)}(T, 0)`: its limit
from the left is `a(T) - D²Ŵ^{(1)}(T, 0)`, if the forcing is integrable on `[0, T]`. Proof: before
`T` the formula is `e^{tM} (a(0) - ∫₀ᵗ e^{-sM} F(s) ds)`, which is continuous at `T`, and
`e^{TM} e^{-TM} = 1`. -/
theorem tendsto_duhamelAmplitude_stoppingTime
    (hint : IntervalIntegrable (D.amplitudeForcing P m) volume 0 (D.stoppingTime m))
    (hT : 0 < D.stoppingTime m) :
    Tendsto (D.duhamelAmplitude P m) (𝓝[<] D.stoppingTime m)
      (𝓝 (D.duhamelAmplitude P m (D.stoppingTime m) -
        (D.raw m (D.stoppingTime m)).originJet)) := by
  set G : ℝ → Fin 3 → ℝ := fun u ↦ P.jetFlow u ((D.range P m).originJet -
    (D.computedRaw m 0).firstCorrection.originJet -
    ∫ s in (0 : ℝ)..u, P.jetFlow (-s) (D.amplitudeForcing P m s)) with hG_def
  have hI : ContinuousAt
      (fun u ↦ ∫ s in (0 : ℝ)..u, P.jetFlow (-s) (D.amplitudeForcing P m s))
      (D.stoppingTime m) := by
    have h := intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_duhamelIntegrand hint (u := D.stoppingTime m + 1) (by linarith))
      left_mem_uIcc
    rw [uIcc_of_le (by linarith)] at h
    exact h.continuousAt (Icc_mem_nhds hT (by linarith))
  have hG : ContinuousAt G (D.stoppingTime m) :=
    P.continuous_jetFlow.continuousAt.clm_apply (continuousAt_const.sub hI)
  have hEE : P.jetFlow (D.stoppingTime m)
      (P.jetFlow (-D.stoppingTime m) (D.raw m (D.stoppingTime m)).originJet) =
      (D.raw m (D.stoppingTime m)).originJet := by
    rw [← mul_apply_eq_comp, P.jetFlow_mul_neg, one_apply_eq_self]
  have hval : G (D.stoppingTime m) =
      D.duhamelAmplitude P m (D.stoppingTime m) - (D.raw m (D.stoppingTime m)).originJet := by
    rw [duhamelAmplitude, ite_eq_left le_rfl, map_add, hEE, add_sub_cancel_right]
  have heq : G =ᶠ[𝓝[<] D.stoppingTime m] D.duhamelAmplitude P m := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp [G, duhamelAmplitude, not_le.2 (show s < D.stoppingTime m from hs)]
  rw [← hval]
  exact (hG.tendsto.mono_left nhdsWithin_le_nhds).congr' heq

/-- Duhamel's formula solves the equations (3.21) of the amplitudes, `ȧ = M a - F`, at every
positive time other than the stopping time at which the forcing is continuous, if the forcing is
integrable on `[0, T]`. Proof: the fundamental theorem of calculus for the integral, the atom is
locally constant, the product rule with `(e^{tM})' = M e^{tM}`, and `e^{tM} e^{-tM} = 1`. -/
theorem hasDerivAt_duhamelAmplitude
    (hint : IntervalIntegrable (D.amplitudeForcing P m) volume 0 (D.stoppingTime m)) {t : ℝ}
    (ht : 0 < t) (hT : t ≠ D.stoppingTime m)
    (hc : t < D.stoppingTime m → ContinuousAt (D.amplitudeForcing P m) t) :
    HasDerivAt (D.duhamelAmplitude P m)
      (P.jetMatrix (D.duhamelAmplitude P m t) - D.amplitudeForcing P m t) t := by
  set F := D.amplitudeForcing P m
  set T := D.stoppingTime m
  set h : ℝ → Fin 3 → ℝ := fun s ↦ P.jetFlow (-s) (F s) with h_def
  have hEc : Continuous fun s : ℝ ↦ P.jetFlow (-s) := P.continuous_jetFlow.comp continuous_neg
  have hint' : IntervalIntegrable h volume 0 t := intervalIntegrable_duhamelIntegrand hint ht.le
  have hmeas : StronglyMeasurableAtFilter h (𝓝 t) := by
    refine ⟨Ioo 0 (t + 1), Ioo_mem_nhds ht (by linarith), ?_⟩
    have := (intervalIntegrable_duhamelIntegrand hint (u := t + 1) (by linarith)).def'
    rw [uIoc_of_le (by linarith)] at this
    exact (this.mono_set Ioo_subset_Ioc_self).aestronglyMeasurable
  have hcont : ContinuousAt h t := by
    rcases lt_or_gt_of_ne hT with hlt | hgt
    · exact (hEc.continuousAt).clm_apply (hc hlt)
    · refine (continuousAt_const (y := (0 : Fin 3 → ℝ))).congr ?_
      filter_upwards [lt_mem_nhds hgt] with s hs
      simp [h_def, F, amplitudeForcing_of_le hs.le]
  have hI := intervalIntegral.integral_hasDerivAt_right hint' hmeas hcont
  have hg := ((hasDerivAt_const t ((D.range P m).originJet -
    (D.computedRaw m 0).firstCorrection.originJet)).sub hI).add
    (hasDerivAt_duhamelAtom (P := P) hT)
  have hd := (P.hasDerivAt_jetFlow t).clm_apply hg
  convert hd using 1
  · funext y
    rfl
  have hEE : P.jetFlow t (P.jetFlow (-t) (F t)) = F t := by
    rw [← mul_apply_eq_comp, P.jetFlow_mul_neg, one_apply_eq_self]
  rw [mul_apply_eq_comp, ← P.jetMatrixCLM_apply]
  simp only [h_def, zero_sub, add_zero, map_neg, hEE]
  rw [sub_eq_add_neg]
  rfl

end FiniteRankData

variable {P : FrozenProfile} {D : FiniteRankData} {b : SpaceTimeBudget D}

/-- The amplitudes of the second correction solve the equations of Part II (3.21),
`ȧ_m = M a_m - F_m`, with the forcing `F_m` of (3.22) (`FiniteRankData.amplitudeForcing`), at every
positive time other than the stopping time and the times of a countable set, the knots. Proof:
`FiniteRankData.hasDerivAt_duhamelAmplitude`, as the amplitudes are given by Duhamel's formula
near every positive time (`SpaceTimeSpec.amplitude_eq`). -/
theorem SpaceTimeSpec.amplitude_deriv (h : SpaceTimeSpec P D b) :
    ∃ S : Set ℝ, S.Countable ∧ ∀ m t, 0 < t → t ≠ D.stoppingTime m → t ∉ S →
      HasDerivAt (D.amplitude m) (P.jetMatrix (D.amplitude m t) - D.amplitudeForcing P m t) t := by
  obtain ⟨S, hS, hF⟩ := h.forcing_regular
  refine ⟨S, hS, fun m t ht hT hSt ↦ ?_⟩
  have heq : D.amplitude m =ᶠ[𝓝 t] D.duhamelAmplitude P m := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact h.amplitude_eq m s hs.le
  rw [h.amplitude_eq m t ht.le]
  exact (FiniteRankData.hasDerivAt_duhamelAmplitude (hF m).1 ht hT
    fun hlt ↦ (hF m).2 t ht hlt hSt).congr_of_eventuallyEq heq

/-- The amplitudes of the second correction are continuous at every positive time other than the
stopping time: they do not jump at the knots in time. Proof:
`FiniteRankData.continuousAt_duhamelAmplitude` and `SpaceTimeSpec.amplitude_eq`. -/
theorem SpaceTimeSpec.continuousAt_amplitude (h : SpaceTimeSpec P D b) (m : D.Mode) {t : ℝ}
    (ht : 0 < t) (hT : t ≠ D.stoppingTime m) : ContinuousAt (D.amplitude m) t := by
  obtain ⟨S, -, hF⟩ := h.forcing_regular
  have heq : D.duhamelAmplitude P m =ᶠ[𝓝 t] D.amplitude m := by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact (h.amplitude_eq m s hs.le).symm
  exact (FiniteRankData.continuousAt_duhamelAmplitude (hF m).1 ht hT).congr heq

/-- At a positive stopping time the amplitudes of the second correction jump by the jets
`D²Ŵ^{(1)}(T_m, 0)` of the numerical part, the atom of the extended forcing of Part II,
Section 3.5: their limit from the left is `a_m(T_m) - D²Ŵ^{(1)}(T_m, 0)`. Proof:
`FiniteRankData.tendsto_duhamelAmplitude_stoppingTime` and `SpaceTimeSpec.amplitude_eq`. -/
theorem SpaceTimeSpec.tendsto_amplitude_stoppingTime (h : SpaceTimeSpec P D b) (m : D.Mode)
    (hT : 0 < D.stoppingTime m) :
    Tendsto (D.amplitude m) (𝓝[<] D.stoppingTime m)
      (𝓝 (D.amplitude m (D.stoppingTime m) - (D.raw m (D.stoppingTime m)).originJet)) := by
  obtain ⟨S, -, hF⟩ := h.forcing_regular
  have heq : D.duhamelAmplitude P m =ᶠ[𝓝[<] D.stoppingTime m] D.amplitude m := by
    filter_upwards [Ioo_mem_nhdsLT hT] with s hs
    exact (h.amplitude_eq m s hs.1.le).symm
  rw [h.amplitude_eq m _ hT.le]
  exact (FiniteRankData.tendsto_duhamelAmplitude_stoppingTime (hF m).1 hT).congr' heq

/-- At time zero the amplitudes of the second correction are the jets at the origin of the range
of the mode minus those of the first correction of the computed part,
`a_m(0) = D²F̄_m(0) - D²F̂_m^{(1)}(0)`, Part II, Section 3.5, after (3.36). So `F̂_m(0)` has the
jets of `F̄_m` (`SpaceTimeCertificates.originJet_solution_zero`). Proof:
`FiniteRankData.duhamelAmplitude_zero`, with the positive stopping time of
`SpaceTimeBounds.stoppingTime_pos`. -/
theorem SpaceTimeCertificates.amplitude_zero {sd : ℝ} (h : SpaceTimeCertificates P D sd b)
    (m : D.Mode) :
    D.amplitude m 0 = (D.range P m).originJet - (D.computedRaw m 0).firstCorrection.originJet := by
  rw [h.amplitude_eq m 0 le_rfl]
  exact FiniteRankData.duhamelAmplitude_zero (h.stoppingTime_pos m)

end Boussinesq.BoundaryBlowup
