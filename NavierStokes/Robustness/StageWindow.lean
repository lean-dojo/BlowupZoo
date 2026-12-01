/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Robustness.ForceGevrey
import NavierStokes.Robustness.StageGaps
import NavierStokes.Robustness.StageOscillation
import Questions.NavierStokes

/-!
# The force of a blowup flow between two stages

## Motivation

Questions `analytic` (Hou's third question) and `force` (Hou's second question): could this
blowup be built with a real-analytic force, and can the force be removed near the singular
point? For the stage fields of the construction, summed with a suitable schedule of cutoff
scales, the answer is no (thought experiments `analytic-force`, `no-force`).

## The idea

The flow is a sum `∑ⱼ χ(aⱼ q) Aⱼ` of stages, each cut off at its own scale `aⱼ` (Proposition 9.9;
this library cuts the term `j = 0` too). Where the cutoffs of the stages up to `J` are one and
the later ones are zero, the flow is the partial sum of the stages up to `J`, and its force is
the residual of that sum, which the module on the stages bounds below in large bands with one
constant. So if whole bands lie between two consecutive cutoff scales, beyond the threshold of
each stage, the force is bounded below in one band for every stage. A flat function with such
lower bounds at points that tend to the flat point geometrically is of no Gevrey class and not
analytic. The fields fix the force before time one, so this holds for every force of the fields.

The schedule and the identity for the force come from `NavierStokes.Robustness.StageGaps`: for
every sequence `g` there is a schedule `b` with `2 ^ (g J + 1) b J ≤ b (J + 1)` for which,
between the cutoff scales of the stages `J` and `J + 1`, the force is the residual of the
partial sum of the stages up to `J`. This module takes `g J` above the band threshold of stage
`J`, so that `K₀ + 1` consecutive band strips of the plane `z = 0` beyond that threshold lie
between these two scales.

## Main results

* **definition** `NavierStokes.StageWindow.velocity`, `NavierStokes.StageWindow.pressure`: the
  compact fields of Proposition 10.1 for the stages summed with a schedule `b`.
* **construction** `NavierStokes.StageWindow.exists_stage_schedule` (with `exists_band_window`):
  with gaps chosen after thresholds `N_J`, the force is the residual of the uncut stage-`J`
  field at the points `point t r φ 0` (`r > 0`, profile radius below the right edge radius) of
  `K₀ + 1` band strips from some `n₀ ≥ max N_J J`. A scheduling statement, no lower bound.
* **all** `force_eq_of_candidate`, `flatAt_of_candidate`: two forces that give the same fields
  the properties of Theorem 1.1 agree for `0 < t < 1`; if one is flat at `(1, 0)`, both are.
* **general lemma** `NavierStokes.StageWindow.not_gevreyAt_of_point_lower`: let a vector field
  `f` on space-time be flat at `(1, 0)`, and let `X ≥ 0`, `c > 0` and `C` be real. If for every
  `L` there are a band `n ≥ L` and a point of the plane `z = 0` with `t < 1`, `r > 0`,
  `(1 - t) / Q_n ∈ (1/2, 2)` and `r² / 2 ≤ X (1 - t)` at which `‖f‖ ≥ c exp (-C n²)`, then `f`
  is of Gevrey class `s` near `(1, 0)` for no real `s` and is not real-analytic at `(1, 0)`.
* **construction** `NavierStokes.StageWindow.exists_schedule_force_lower` (viscosity one) and
  `NavierStokesR3.exists_gapped_flow_force_not_gevrey` (every viscosity `ν > 0`, rescaled
  fields): there are a schedule `b` and `C ≥ 1` such that the named fields have the properties
  of Theorem 1.1 for some force, and every force that gives them these properties is flat at
  `(1, 0)`, has norm at least `√ν exp (-C n²)` at a point with `t < 1` of the plane `z = 0` in
  infinitely many bands `n`, is in no Gevrey class near `(1, 0)` and is not real-analytic there.
* **construction** `NavierStokes.StageWindow.exists_force_oscillation_at` (viscosity one:
  `exists_force_oscillation`): a flow whose force oscillates in the angle by at least
  `√ν Q_n^(-(2A + 1/2)) exp (-C n²)` in `K₀ + 1` consecutive bands of stage zero (profile radius
  taken of `r / √ν`). This form bears on question `zoom` (Hou's fifth question).
* **construction** `NavierStokesR3.breakdown_force_not_gevrey`, `exists_stage_candidate`,
  `exists_force_band_lower_at`: existence forms, with the fields forgotten; alone they, and the
  two oscillation statements, are weak (see the docstring of the first).

## Relations

* Uses `exists_gapped_candidate` and `two_pow_le_of_gap` of `NavierStokes.Robustness.StageGaps`
  (in `exists_stage_schedule`; their namespace is `NavierStokes.StageWindow` too),
  `NavierStokes.StageOscillation.exists_physical_oscillation_ge` and
  `NavierStokes.ForceGevrey.not_gevreyAt_of_band_lower` (in `not_gevreyAt_of_point_lower`). The
  summation `NavierStokes.GermCandidateAssembly.exists_candidate_witness_of_finite_stages` is
  used in `NavierStokes.Robustness.StageGaps`.
* `NavierStokesR3.exists_gapped_flow_force_not_gevrey` is `exists_schedule_force_lower` rescaled
  by (10.22); `NavierStokesR3.breakdown_force_not_gevrey` and `exists_force_band_lower_at`
  are its corollaries. `exists_stage_schedule` is a corollary of `exists_gapped_candidate`.
* Later, for schedules with gaps: `NavierStokes.GappedFlow.exists_oscillation_of_gaps`,
  `NavierStokesR3.breakdown_quantitative`, `NavierStokes.ForceCurl.exists_not_gevreyAt_of_gaps`
  (the curl, for every pressure). No theorem derives the statements of this module from them.

## What stays open

The docstring of `NavierStokesR3.exists_gapped_flow_force_not_gevrey` says what it does not prove:
nothing for another pressure or the curl of the force; the classes are in `(t, x)` together, on
balls around `(1, 0)`, which contain times after one, while the lower bounds are at times before
one (no one-sided form); one point of one band for each stage; the flows are not claimed to be
the witness of `NavierStokesR3.breakdown`; the schedule, the bands and `C` are not computed.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 5.4: the cutoff scales; Proposition 9.9 and (9.21): the sum of the stages;
  Proposition 10.1: the compact fields; (10.22): the rescaling to viscosity `ν`.
-/

noncomputable section

open Set Filter

namespace NavierStokes.StageWindow

open ProblemStatement CorrectionInitialization
open DiagonalJetBounds (uncutPrefix)
open MixedDiagonalResidual (uncutVelocity)

/-! ## Bands inside a window -/

/-- The band scale times `2ⁿ` is one. This is `FirstBand.Q_eq_zpow` in product form; it is proved
here so that this file does not import `FirstBand`. -/
theorem Q_mul_pow (n : ℕ) : ChartScales.Q n * 2 ^ n = 1 := by
  change (2 : ℝ) ^ (-(n : ℝ)) * 2 ^ n = 1
  rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_mul_cancel₀ (by positivity)]

/-- **Bands inside the window of a stage.** Let `b` be a schedule with `2 ^ J ≤ b J` and
`2 ^ (N + K₀ + 4) b J ≤ b (J + 1)`. There is a band `n₀ ≥ N`, `n₀ ≥ J`, such that for every band
`n` with `n₀ ≤ n ≤ n₀ + K₀` every scale `q` of the strip `Q_n / 2 < q < 2 Q_n` satisfies
`b J q < 1/2` and `1 < b (J + 1) q`. -/
theorem exists_band_window {b : ℕ → ℕ} (J N K₀ : ℕ) (hbJ : 2 ^ J ≤ b J)
    (hgap : 2 ^ (N + K₀ + 4) * b J ≤ b (J + 1)) :
    ∃ n₀ : ℕ, N ≤ n₀ ∧ J ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → n ≤ n₀ + K₀ → ∀ q : ℝ,
      ChartScales.Q n / 2 < q → q < 2 * ChartScales.Q n →
        (b J : ℝ) * q < 1 / 2 ∧ 1 < (b (J + 1) : ℝ) * q := by
  have hb1 : 1 ≤ b J := Nat.one_le_two_pow.trans hbJ
  set c := b J with hc
  set m := Nat.clog 2 (4 * c) with hm
  have h4 : 4 * c ≤ 2 ^ m := Nat.le_pow_clog one_lt_two _
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, pow_zero] at h4
    omega
  have h8 : 2 ^ m < 8 * c := by
    have hlt := Nat.pow_pred_clog_lt_self 2 (show 1 < 4 * c by omega)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    rw [← hm, hk, Nat.pred_succ] at hlt
    rw [hk, pow_succ]
    omega
  refine ⟨max N m, le_max_left _ _, ?_, fun n hn hn' q hq1 hq2 ↦ ?_⟩
  · have h2 : 2 ^ J < 2 ^ m := lt_of_le_of_lt hbJ (by omega)
    exact ((Nat.pow_lt_pow_iff_right one_lt_two).1 h2).le.trans (le_max_right _ _)
  · have hQ := Q_mul_pow n
    have hP : (0 : ℝ) < 2 ^ n := by positivity
    have hQ' : ChartScales.Q n = 1 / 2 ^ n := by
      rw [eq_div_iff hP.ne']
      exact hQ
    rw [hQ'] at hq1 hq2
    have hmn : m ≤ n := (le_max_right _ _).trans hn
    have h4r : (4 : ℝ) * c ≤ 2 ^ n := by
      have h1 : 4 * c ≤ 2 ^ n := h4.trans (Nat.pow_le_pow_right two_pos hmn)
      exact_mod_cast h1
    have hnle : n + 1 ≤ N + K₀ + 1 + m := by
      have h1 : max N m ≤ N + m := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      omega
    have hbigr : (2 : ℝ) ^ (n + 1) ≤ b (J + 1) := by
      have h1 : 2 ^ (n + 1) ≤ 2 ^ (N + K₀ + 1 + m) := Nat.pow_le_pow_right two_pos hnle
      have h2 : 2 ^ (N + K₀ + 1 + m) ≤ 2 ^ (N + K₀ + 4) * c := by
        rw [pow_add]
        calc 2 ^ (N + K₀ + 1) * 2 ^ m ≤ 2 ^ (N + K₀ + 1) * (8 * c) :=
              Nat.mul_le_mul_left _ h8.le
          _ = 2 ^ (N + K₀ + 4) * c := by ring
      have h3 : 2 ^ (n + 1) ≤ b (J + 1) := h1.trans (h2.trans hgap)
      exact_mod_cast h3
    have hcr : (0 : ℝ) < c := by exact_mod_cast hb1
    have hbr : (0 : ℝ) < b (J + 1) := lt_of_lt_of_le (by positivity) hbigr
    constructor
    · calc (c : ℝ) * q < c * (2 * (1 / 2 ^ n)) := mul_lt_mul_of_pos_left hq2 hcr
        _ ≤ 1 / 2 := by
          rw [mul_one_div, mul_div_assoc', div_le_iff₀ hP]
          linarith
    · calc (1 : ℝ) ≤ b (J + 1) * (1 / 2 ^ n / 2) := by
            rw [div_div, mul_one_div, le_div_iff₀ (by positivity), one_mul]
            rw [pow_succ] at hbigr
            exact hbigr
        _ < b (J + 1) * q := mul_lt_mul_of_pos_left hq1 hbr

/-! ## Points of the plane `z = 0` -/

/-- On the plane `z = 0` the similarity scale is `1 - t`, for `0 < h < 1/2` and `t < 1`. -/
theorem physicalQ_of_plane {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) {t : ℝ} (ht : t < 1)
    {x : ℝ^3} (hx : x 2 = 0) : PhysicalWaveSum.physicalQ h (t, x) = 1 - t := by
  change SimilarityCoordinates.coordinateQ (2 * h) (1 - t, x 2) = 1 - t
  rw [hx]
  exact PhysicalOscillation.coordinateQ_zero (by linarith) (by linarith) (sub_pos.2 ht)

/-- The similarity scale at `point t r θ 0` is `1 - t`, for `t < 1`. -/
theorem physicalQ_point {t : ℝ} (ht : t < 1) (r θ : ℝ) :
    PhysicalWaveSum.physicalQ SelectedPrimary.h (PhysicalOscillation.point t r θ 0) = 1 - t :=
  physicalQ_of_plane SelectedPrimary.outgoing.data.h_pos SelectedPrimary.outgoing.data.h_lt_half
    ht (AxisymmetricResidual.pack_two _ _ _)

/-- A point of the plane `z = 0` with `r² < 1/32` lies on the plateau of the spatial cutoff. -/
theorem point_mem_plateau (t : ℝ) {r : ℝ} (hr : r ^ 2 < 1 / 32) (θ : ℝ) :
    (PhysicalOscillation.point t r θ 0).2 ∈ SpatialLocalization.plateau := by
  have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
  refine ⟨?_, ?_⟩
  · change (AxisymmetricResidual.pack (r * Real.cos θ) (r * Real.sin θ) 0) 0 ^ 2 +
      (AxisymmetricResidual.pack (r * Real.cos θ) (r * Real.sin θ) 0) 1 ^ 2 < 1 / 32
    rw [AxisymmetricResidual.pack_zero, AxisymmetricResidual.pack_one, hsq]
    exact hr
  · change |(AxisymmetricResidual.pack (r * Real.cos θ) (r * Real.sin θ) 0) 2| < 1 / 8
    rw [AxisymmetricResidual.pack_two, abs_zero]
    norm_num

/-- If the profile radius `Q^(-1/2) r / √T` is below `R`, then `r² < R² T Q`. -/
theorem sq_lt_of_profileRadius {Q T r R : ℝ} (hQ : 0 < Q) (hT : 0 < T) (hr : 0 < r)
    (hρ : Q ^ (-(1 / 2 : ℝ)) * r / Real.sqrt T < R) : r ^ 2 < R ^ 2 * T * Q := by
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have hc : 0 < Q ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hQ _
  have hexp : (-(1 / 2 : ℝ)) * ((2 : ℕ) : ℝ) = -1 := by norm_num
  have hc2 : (Q ^ (-(1 / 2 : ℝ))) ^ 2 * Q = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hQ.le, hexp, Real.rpow_neg_one,
      inv_mul_cancel₀ hQ.ne']
  have h1 : Q ^ (-(1 / 2 : ℝ)) * r < R * Real.sqrt T := (div_lt_iff₀ hs).1 hρ
  have h2 : (Q ^ (-(1 / 2 : ℝ)) * r) ^ 2 < (R * Real.sqrt T) ^ 2 :=
    pow_lt_pow_left₀ h1 (mul_pos hc hr).le two_ne_zero
  rw [mul_pow, mul_pow, Real.sq_sqrt hT.le] at h2
  have h3 : r ^ 2 = (Q ^ (-(1 / 2 : ℝ))) ^ 2 * r ^ 2 * Q := by
    calc r ^ 2 = ((Q ^ (-(1 / 2 : ℝ))) ^ 2 * Q) * r ^ 2 := by rw [hc2, one_mul]
      _ = (Q ^ (-(1 / 2 : ℝ))) ^ 2 * r ^ 2 * Q := by ring
  have h4 : (Q ^ (-(1 / 2 : ℝ))) ^ 2 * r ^ 2 * Q < R ^ 2 * T * Q :=
    mul_lt_mul_of_pos_right h2 hQ
  linarith

/-- **The points of the large bands lie near the singular point.** There is `N₁` such that for
every band `n ≥ N₁`, every `t < 1` and `r > 0` with `(1 - t) / Q_n ∈ (1/2, 2)` and profile radius
`Q_n^(-1/2) r / √((1 - t) / Q_n)` below the right edge radius satisfy `3/4 < t` and
`r² < 1/32`. -/
theorem exists_band_neighbourhood : ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n → ∀ t r : ℝ, t < 1 → 0 < r →
    (1 - t) / ChartScales.Q n ∈ Ioo (1 / 2 : ℝ) 2 →
    ChartScales.Q n ^ (-(1 / 2 : ℝ)) * r / Real.sqrt ((1 - t) / ChartScales.Q n) <
      PrimaryTargetBounds.rightRadius SelectedPrimary.nominal →
    3 / 4 < t ∧ r ^ 2 < 1 / 32 := by
  set R := PrimaryTargetBounds.rightRadius SelectedPrimary.nominal with hR
  refine ⟨max 3 (⌈64 * R ^ 2⌉₊ + 1), fun n hn t r _ hr hT hρ ↦ ?_⟩
  have hQ := Q_mul_pow n
  have hQpos := ChartScales.Q_pos n
  have hn3 : 3 ≤ n := (le_max_left _ _).trans hn
  have hnR : ⌈64 * R ^ 2⌉₊ + 1 ≤ n := (le_max_right _ _).trans hn
  have h8 : (8 : ℝ) ≤ 2 ^ n := by
    have h1 : (2 : ℝ) ^ 3 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn3
    linarith
  have hpow : (64 : ℝ) * R ^ 2 < 2 ^ n := by
    have h1 : 64 * R ^ 2 ≤ ⌈64 * R ^ 2⌉₊ := Nat.le_ceil _
    have h2 : ((⌈64 * R ^ 2⌉₊ : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hnR
    have h3 : (n : ℝ) < 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self : n < 2 ^ n)
    linarith
  have hQ8 : ChartScales.Q n ≤ 1 / 8 := by
    have h1 := mul_le_mul_of_nonneg_left h8 hQpos.le
    rw [hQ] at h1
    linarith
  have hTt : 1 - t < 2 * ChartScales.Q n := by
    have h1 := (div_lt_iff₀ hQpos).1 hT.2
    linarith
  have hT0 : 0 < (1 - t) / ChartScales.Q n := lt_trans (by norm_num) hT.1
  have hr2 := sq_lt_of_profileRadius hQpos hT0 hr hρ
  have h5 : R ^ 2 * ((1 - t) / ChartScales.Q n) * ChartScales.Q n ≤ R ^ 2 * 2 * ChartScales.Q n :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT.2.le (sq_nonneg R)) hQpos.le
  have h64 : 64 * R ^ 2 * ChartScales.Q n < 2 ^ n * ChartScales.Q n :=
    mul_lt_mul_of_pos_right hpow hQpos
  rw [mul_comm ((2 : ℝ) ^ n), hQ] at h64
  exact ⟨by linarith, by linarith⟩

/-! ## The fields of a schedule, and what they fix of the force -/

section Force

variable {B N0 : ℕ}

/-- The compact velocity of Proposition 10.1 for the stages of the construction with budget `B`
and threshold `N0`, summed with the schedule `b`: the velocity of `exists_gapped_candidate`. -/
abbrev velocity (B N0 : ℕ) (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (b : ℕ → ℕ) :
    VelocityField :=
  R3CompactCandidate.velocity
    (SolenoidalDiagonal.potentialSum (fun J ↦ ((b J : ℕ) : ℝ))
      (PhysicalWaveSum.physicalQ SelectedPrimary.h)
      (SelectedCandidateAssembly.potentialStages B N0 hN))
    (SolenoidalDiagonal.potentialSum (fun J ↦ ((b J : ℕ) : ℝ))
      (PhysicalWaveSum.physicalQ SelectedPrimary.h)
      (SelectedCandidateAssembly.directStages B N0 hN))

/-- The compact pressure of Proposition 10.1 for the stages of the construction with budget `B`
and threshold `N0`, summed with the schedule `b`: the pressure of `exists_gapped_candidate`. -/
abbrev pressure (B N0 : ℕ) (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) (b : ℕ → ℕ) :
    PressureField :=
  R3CompactCandidate.pressure
    (SolenoidalDiagonal.potentialSum (fun J ↦ ((b J : ℕ) : ℝ))
      (PhysicalWaveSum.physicalQ SelectedPrimary.h)
      (SelectedCandidateAssembly.pressureStages B N0 hN))

/-- **The fields fix the force before time one.** If two forces `f`, `f'` each give a velocity
`u` and a pressure `p` the properties of Theorem 1.1 at viscosity `ν` (the compact sets may
differ), then `f (t, x) = f' (t, x)` for `0 < t < 1`: both are the residual of `(u, p)` there. -/
theorem force_eq_of_candidate {ν : ℝ} {u : VelocityField} {p : PressureField}
    {f f' : VelocityField} {K K' : Set ℝ^3}
    (hc : NavierStokesR3.ProblemStatement.CandidateProperties ν u p f K)
    (hc' : NavierStokesR3.ProblemStatement.CandidateProperties ν u p f' K')
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (x : ℝ^3) : f (t, x) = f' (t, x) :=
  (hc.navier_stokes t ht x).symm.trans (hc'.navier_stokes t ht x)

/-- **The fields fix the flatness of the force.** If two forces each give a velocity and a
pressure the properties of Theorem 1.1 at viscosity `ν` and one is flat at `(1, 0)`, so is the
other: they are smooth and agree at the times `0 < t < 1`, whose closure contains `(1, 0)`. -/
theorem flatAt_of_candidate {ν : ℝ} {u : VelocityField} {p : PressureField}
    {f f' : VelocityField} {K K' : Set ℝ^3}
    (hc : NavierStokesR3.ProblemStatement.CandidateProperties ν u p f K)
    (hc' : NavierStokesR3.ProblemStatement.CandidateProperties ν u p f' K')
    (hflat : FlatAt f' ((1 : ℝ), (0 : ℝ^3))) : FlatAt f ((1 : ℝ), (0 : ℝ^3)) := by
  intro m
  have hclosed : IsClosed {z : SpaceTime | iteratedFDeriv ℝ m f z = iteratedFDeriv ℝ m f' z} :=
    isClosed_eq (hc.force_smooth.continuous_iteratedFDeriv (m := m) (mod_cast le_top))
      (hc'.force_smooth.continuous_iteratedFDeriv (m := m) (mod_cast le_top))
  have hsub : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ^3) ⊆
      {z : SpaceTime | iteratedFDeriv ℝ m f z = iteratedFDeriv ℝ m f' z} := fun z hz ↦
    ((eventuallyEq_of_mem ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz) fun y hy ↦
      force_eq_of_candidate hc hc' hy.1 y.2).iteratedFDeriv ℝ m).eq_of_nhds
  have hmem : ((1 : ℝ), (0 : ℝ^3)) ∈ closure (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ^3)) := by
    rw [closure_prod_eq, closure_Ioo (zero_ne_one' ℝ), closure_univ]
    exact ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩
  have heq : iteratedFDeriv ℝ m f ((1 : ℝ), (0 : ℝ^3)) =
      iteratedFDeriv ℝ m f' ((1 : ℝ), (0 : ℝ^3)) := closure_minimal hsub hclosed hmem
  exact heq.trans (hflat m)

/-- A time `t` with `(1 - t) / Q_n ∈ (1/2, 2)` for a band `n ≥ 1` is positive. -/
theorem pos_of_mem_strip {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (hT : (1 - t) / ChartScales.Q n ∈ Ioo (1 / 2 : ℝ) 2) : 0 < t := by
  have hQpos := ChartScales.Q_pos n
  have h1 := (div_lt_iff₀ hQpos).1 hT.2
  have h3 : (2 : ℝ) ^ 1 ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have h4 := mul_le_mul_of_nonneg_left h3 hQpos.le
  rw [Q_mul_pow n, pow_one] at h4
  linarith

/-! ## The force on band strips of the plane `z = 0` -/

/-- **A schedule for which the force is the residual of the uncut stages on band strips.** For
the stages of the construction with budget `B` and threshold `N0` above the geometric threshold,
all thresholds `Nst J` and every `K₀` there are a schedule `b` with `0 < b J`,
`2 b J ≤ b (J + 1)` and a force `f` such that the fields `velocity B N0 hN b`,
`pressure B N0 hN b` have the properties of Theorem 1.1 at viscosity one with force `f`, `f` is
flat at `(1, 0)`, and for every stage `J` there is a band `n₀ ≥ Nst J`, `n₀ ≥ J`, with: for every
band `n` with `n₀ ≤ n ≤ n₀ + K₀`, at every point `point t r φ 0` of the plane `z = 0` with `t < 1`,
`r > 0`, `(1 - t) / Q_n ∈ (1/2, 2)` and profile radius below the right edge radius, `f` is the
Navier–Stokes residual of the uncut stage-`J` field. The schedule is not computed.
Why it matters: on whole band strips the force is then the residual of one uncut stage field.
Proof idea: `exists_gapped_candidate` with gaps that `exists_band_window` turns into bands. -/
@[answers force : construction]
theorem exists_stage_schedule (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (Nst : ℕ → ℕ) (K₀ : ℕ) :
    ∃ b : ℕ → ℕ, (∀ J, 0 < b J) ∧ (∀ J, 2 * b J ≤ b (J + 1)) ∧ ∃ f : VelocityField,
      NavierStokesR3.ProblemStatement.CandidateProperties 1 (velocity B N0 hN b)
        (pressure B N0 hN b) f SpatialLocalization.supportCylinder ∧
      FlatAt f ((1 : ℝ), (0 : ℝ^3)) ∧
      ∀ J : ℕ, ∃ n₀ : ℕ, Nst J ≤ n₀ ∧ J ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → n ≤ n₀ + K₀ →
        ∀ t r φ : ℝ, t < 1 → 0 < r → (1 - t) / ChartScales.Q n ∈ Ioo (1 / 2 : ℝ) 2 →
        ChartScales.Q n ^ (-(1 / 2 : ℝ)) * r / Real.sqrt ((1 - t) / ChartScales.Q n) <
          PrimaryTargetBounds.rightRadius SelectedPrimary.nominal →
        f (PhysicalOscillation.point t r φ 0) =
          PhysicalResidualJetBounds.residual
            (uncutVelocity (SelectedCandidateAssembly.potentialStages B N0 hN)
              (SelectedCandidateAssembly.directStages B N0 hN) J)
            (uncutPrefix (SelectedCandidateAssembly.pressureStages B N0 hN) (J + 1))
            (PhysicalOscillation.point t r φ 0) := by
  obtain ⟨N₁, hN₁⟩ := exists_band_neighbourhood
  obtain ⟨b, hpos, hgap, f, hc, hflat, hwin⟩ :=
    exists_gapped_candidate (B := B) hN fun J ↦ max (Nst J) N₁ + K₀ + 3
  refine ⟨b, hpos, fun J ↦ ?_, f, hc, hflat, fun J ↦ ?_⟩
  · have h2 : 2 ^ 1 ≤ 2 ^ (max (Nst J) N₁ + K₀ + 3 + 1) :=
      Nat.pow_le_pow_right two_pos (by omega)
    rw [pow_one] at h2
    exact (Nat.mul_le_mul_right (b J) h2).trans (hgap J)
  obtain ⟨n₀, hn₀, hJ, hband⟩ := exists_band_window J (max (Nst J) N₁) K₀
    (two_pow_le_of_gap (hpos 0) hgap J) (hgap J)
  refine ⟨n₀, (le_max_left _ _).trans hn₀, hJ, fun n hn hn' t r φ ht hr hT hρ ↦ ?_⟩
  obtain ⟨ht34, hr2⟩ := hN₁ n (((le_max_right _ _).trans hn₀).trans hn) t r ht hr hT hρ
  have hQpos := ChartScales.Q_pos n
  have hq1 : ChartScales.Q n / 2 < 1 - t := by linarith [(lt_div_iff₀ hQpos).1 hT.1]
  have hq2 : 1 - t < 2 * ChartScales.Q n := by linarith [(div_lt_iff₀ hQpos).1 hT.2]
  obtain ⟨hlo, hhi⟩ := hband n hn hn' (1 - t) hq1 hq2
  have hqφ := physicalQ_point ht r φ
  exact hwin J t (AxisymmetricResidual.pack (r * Real.cos φ) (r * Real.sin φ) 0) ht34 ht
    (point_mem_plateau t hr2 φ) (by rw [← hqφ] at hlo; exact hlo) (by rw [← hqφ] at hhi; exact hhi)

/-- **The same without the names of the fields.** This is `exists_stage_schedule` with the
velocity and the pressure forgotten and "no global smooth solution of bounded energy" added. -/
theorem exists_stage_candidate (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0)
    (Nst : ℕ → ℕ) (K₀ : ℕ) :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, ∃ K : Set ℝ^3,
      NavierStokesR3.ProblemStatement.CandidateProperties 1 u p f K ∧
      ¬ Nonempty (NavierStokesR3.ProblemStatement.GlobalFiniteEnergySolution 1 f) ∧
      FlatAt f ((1 : ℝ), (0 : ℝ^3)) ∧
      ∀ J : ℕ, ∃ n₀ : ℕ, Nst J ≤ n₀ ∧ J ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n → n ≤ n₀ + K₀ →
        ∀ t r φ : ℝ, t < 1 → 0 < r → (1 - t) / ChartScales.Q n ∈ Ioo (1 / 2 : ℝ) 2 →
        ChartScales.Q n ^ (-(1 / 2 : ℝ)) * r / Real.sqrt ((1 - t) / ChartScales.Q n) <
          PrimaryTargetBounds.rightRadius SelectedPrimary.nominal →
        f (PhysicalOscillation.point t r φ 0) =
          PhysicalResidualJetBounds.residual
            (uncutVelocity (SelectedCandidateAssembly.potentialStages B N0 hN)
              (SelectedCandidateAssembly.directStages B N0 hN) J)
            (uncutPrefix (SelectedCandidateAssembly.pressureStages B N0 hN) (J + 1))
            (PhysicalOscillation.point t r φ 0) := by
  obtain ⟨b, -, -, f, hc, hflat, hstage⟩ := exists_stage_schedule (B := B) hN Nst K₀
  exact ⟨_, _, f, _, hc, hc.no_global_solution_one, hflat, hstage⟩

open SelectedCandidateConstruction in
/-- **A blowup flow whose force oscillates in the angle in consecutive bands.** For every `K₀`
there are a velocity `u`, a pressure `p`, a force `f` and a compact set `K` with the properties
of Theorem 1.1 at viscosity one, without a global smooth solution of bounded energy for `f`,
with `f` flat at `(1, 0)`, and there are `C ≥ 1` and a band `n₀` such that in every band `n` with
`n₀ ≤ n ≤ n₀ + K₀` there are a time `t < 1`, a radius `r > 0` and two different angles `θ`, `θ'`
with `exp (-C n²) ≤ Q_n^(2A + 1/2) (f(t, r, θ, 0) · e_r(θ) - f(t, r, θ', 0) · e_r(θ'))`, at
points of the plane `z = 0` with `(1 - t) / Q_n ∈ (1/2, 2)` and profile radius between the two
edge radii. The flow depends on `K₀`; the proof takes the fields of `exists_stage_schedule` for
the selected construction, and the statement does not name them. The bound holds in `K₀ + 1`
bands, not in all large bands; `C` and `n₀` are not computed. -/
theorem exists_force_oscillation (K₀ : ℕ) :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, ∃ K : Set ℝ^3,
      NavierStokesR3.ProblemStatement.CandidateProperties 1 u p f K ∧
      ¬ Nonempty (NavierStokesR3.ProblemStatement.GlobalFiniteEnergySolution 1 f) ∧
      FlatAt f ((1 : ℝ), (0 : ℝ^3)) ∧
      ∃ (C : ℝ) (n₀ : ℕ), 1 ≤ C ∧ ∀ n : ℕ, n₀ ≤ n → n ≤ n₀ + K₀ →
        ∃ t r θ θ' : ℝ, t < 1 ∧ 0 < r ∧ θ ≠ θ' ∧
          (1 - t) / ChartScales.Q n ∈ Ioo (1 / 2 : ℝ) 2 ∧
          ChartScales.Q n ^ (-(1 / 2 : ℝ)) * r / Real.sqrt ((1 - t) / ChartScales.Q n) ∈
            Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
              (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) ∧
          Real.exp (-(C * (n : ℝ) ^ 2)) ≤
            ChartScales.Q n ^ PhysicalResidualJetBounds.residualDegree SelectedPrimary.h *
              (PhysicalOscillation.radialComponent θ (f (PhysicalOscillation.point t r θ 0)) -
                PhysicalOscillation.radialComponent θ'
                  (f (PhysicalOscillation.point t r θ' 0))) := by
  obtain ⟨C, hC, hall⟩ := StageOscillation.exists_physical_oscillation_ge
    (B := selectedBudget) selectedThreshold_geometry
  obtain ⟨N, hosc⟩ := hall 0
  obtain ⟨u, p, f, K, hc, hno, hflat, hstage⟩ :=
    exists_stage_candidate (B := selectedBudget) selectedThreshold_geometry (fun _ ↦ N) K₀
  obtain ⟨n₀, hn₀, -, hforce⟩ := hstage 0
  refine ⟨u, p, f, K, hc, hno, hflat, C, n₀, hC, fun n hn hn' ↦ ?_⟩
  obtain ⟨t, r, θ, θ', ht, hr, hθ, hT, hρ, hb⟩ := hosc n (hn₀.trans hn)
  refine ⟨t, r, θ, θ', ht, hr, hθ, hT, hρ, ?_⟩
  rw [hforce n hn hn' t r θ ht hr hT hρ.2, hforce n hn hn' t r θ' ht hr hT hρ.2]
  exact hb

/-! ## Every viscosity -/

/-- The inverse dilation of a dilated horizontal vector. -/
theorem inv_smul_pack {s : ℝ} (hs : s ≠ 0) (a b : ℝ) :
    s⁻¹ • AxisymmetricResidual.pack (s * a) (s * b) 0 = AxisymmetricResidual.pack a b 0 := by
  simp only [AxisymmetricResidual.pack, smul_add, smul_smul, inv_mul_cancel_left₀ hs, mul_zero]

/-- The radial component of a multiple of a vector is the multiple of the radial component. -/
theorem radialComponent_smul (θ s : ℝ) (V : ℝ^3) :
    PhysicalOscillation.radialComponent θ (s • V) =
      s * PhysicalOscillation.radialComponent θ V := by
  simp only [PhysicalOscillation.radialComponent, PiLp.smul_apply, smul_eq_mul]
  ring

/-- The field rescaled to viscosity `ν` (10.22), at the dilated point: `scaledVelocity ν f` at
`point t (√ν r) θ 0` is `√ν • f (point t r θ 0)`. -/
theorem scaledVelocity_point {ν : ℝ} (hν : 0 < ν) (f : VelocityField) (t r θ : ℝ) :
    NavierStokesR3.ViscosityScaling.scaledVelocity ν f
        (PhysicalOscillation.point t (Real.sqrt ν * r) θ 0) =
      Real.sqrt ν • f (PhysicalOscillation.point t r θ 0) := by
  have hs : 0 < Real.sqrt ν := Real.sqrt_pos.2 hν
  change Real.sqrt ν • f (t, (Real.sqrt ν)⁻¹ •
    AxisymmetricResidual.pack (Real.sqrt ν * r * Real.cos θ) (Real.sqrt ν * r * Real.sin θ) 0) =
    _
  rw [mul_assoc, mul_assoc, inv_smul_pack hs.ne']
  rfl

/-- **A blowup flow whose force oscillates in the angle, at every viscosity.** For every
viscosity `ν > 0` and every `K₀` there are `u`, `p`, `f`, `K` with the properties of Theorem 1.1
at viscosity `ν`, without a global smooth solution of bounded energy for `f`, with `f` flat at
`(1, 0)`, and there are `C ≥ 1` and a band `n₀` such that in every band `n` with
`n₀ ≤ n ≤ n₀ + K₀` there are a time `t < 1`, a radius `r > 0` and two different angles `θ`, `θ'`
with `√ν exp (-C n²) ≤ Q_n^(2A + 1/2) (f(t, r, θ, 0) · e_r(θ) - f(t, r, θ', 0) · e_r(θ'))`, at
points of the plane `z = 0` with `(1 - t) / Q_n ∈ (1/2, 2)` and profile radius of `r / √ν`
between the two edge radii. The flow is the rescaling (10.22) of the flow of
`exists_force_oscillation`; the statement does not name the fields. The bound holds in `K₀ + 1`
bands, not in all large bands; `C` and `n₀` are not computed. So `f` is not axisymmetric there. -/
@[answers zoom : construction]
theorem exists_force_oscillation_at {ν : ℝ} (hν : 0 < ν) (K₀ : ℕ) :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, ∃ K : Set ℝ^3,
      NavierStokesR3.ProblemStatement.CandidateProperties ν u p f K ∧
      ¬ Nonempty (NavierStokesR3.ProblemStatement.GlobalFiniteEnergySolution ν f) ∧
      FlatAt f ((1 : ℝ), (0 : ℝ^3)) ∧
      ∃ (C : ℝ) (n₀ : ℕ), 1 ≤ C ∧ ∀ n : ℕ, n₀ ≤ n → n ≤ n₀ + K₀ →
        ∃ t r θ θ' : ℝ, t < 1 ∧ 0 < r ∧ θ ≠ θ' ∧
          (1 - t) / ChartScales.Q n ∈ Ioo (1 / 2 : ℝ) 2 ∧
          ChartScales.Q n ^ (-(1 / 2 : ℝ)) * (r / Real.sqrt ν) /
              Real.sqrt ((1 - t) / ChartScales.Q n) ∈
            Ioo (PrimaryTargetBounds.leftRadius SelectedPrimary.nominal)
              (PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) ∧
          Real.sqrt ν * Real.exp (-(C * (n : ℝ) ^ 2)) ≤
            ChartScales.Q n ^ PhysicalResidualJetBounds.residualDegree SelectedPrimary.h *
              (PhysicalOscillation.radialComponent θ (f (PhysicalOscillation.point t r θ 0)) -
                PhysicalOscillation.radialComponent θ'
                  (f (PhysicalOscillation.point t r θ' 0))) := by
  obtain ⟨u, p, f, K, hc, hno, hflat, C, n₀, hC, hb⟩ := exists_force_oscillation K₀
  have hs : 0 < Real.sqrt ν := Real.sqrt_pos.2 hν
  refine ⟨_, _, _, _, NavierStokesR3.ViscosityScaling.candidate_at_viscosity hc hν,
    fun ⟨v⟩ ↦ hno ⟨NavierStokesR3.ViscosityScaling.normalizedGlobalSolution hν v⟩,
    LateRest.flatAt_rescale hc.force_smooth hflat _ _, C, n₀, hC, fun n hn hn' ↦ ?_⟩
  obtain ⟨t, r, θ, θ', ht, hr, hθ, hT, hρ, hbound⟩ := hb n hn hn'
  have hval : ∀ φ : ℝ, NavierStokesR3.ViscosityScaling.scaledVelocity ν f
      (PhysicalOscillation.point t (Real.sqrt ν * r) φ 0) =
      Real.sqrt ν • f (PhysicalOscillation.point t r φ 0) :=
    fun φ ↦ scaledVelocity_point hν f t r φ
  refine ⟨t, Real.sqrt ν * r, θ, θ', ht, mul_pos hs hr, hθ, hT, ?_, ?_⟩
  · rw [mul_div_cancel_left₀ r hs.ne']
    exact hρ
  · rw [hval θ, hval θ', radialComponent_smul, radialComponent_smul]
    calc Real.sqrt ν * Real.exp (-(C * (n : ℝ) ^ 2))
        ≤ Real.sqrt ν *
          (ChartScales.Q n ^ PhysicalResidualJetBounds.residualDegree SelectedPrimary.h *
            (PhysicalOscillation.radialComponent θ (f (PhysicalOscillation.point t r θ 0)) -
              PhysicalOscillation.radialComponent θ'
                (f (PhysicalOscillation.point t r θ' 0)))) :=
          mul_le_mul_of_nonneg_left hbound hs.le
      _ = _ := by ring

/-! ## From the oscillation to the norm, and to every Gevrey class -/

/-- **From an oscillation to a value.** If `exp (-C n²) ≤ Q^d (V · e_r(θ) - V' · e_r(θ'))` with
`0 < Q ≤ 1`, `d ≥ 0` and `n ≥ 1`, then one of the two vectors has norm at least
`exp (-(C + 1) n²)`. -/
theorem exists_norm_ge_of_oscillation {C : ℝ} {n : ℕ} (hn : 1 ≤ n) {Q d : ℝ} (hQ : 0 < Q)
    (hQ1 : Q ≤ 1) (hd : 0 ≤ d) {θ θ' : ℝ} {V V' : ℝ^3}
    (hb : Real.exp (-(C * (n : ℝ) ^ 2)) ≤ Q ^ d *
      (PhysicalOscillation.radialComponent θ V - PhysicalOscillation.radialComponent θ' V')) :
    Real.exp (-(C + 1) * (n : ℝ) ^ 2) ≤ ‖V‖ ∨ Real.exp (-(C + 1) * (n : ℝ) ^ 2) ≤ ‖V'‖ := by
  have hQd : Q ^ d ≤ 1 := Real.rpow_le_one hQ.le hQ1 hd
  have hQd0 : 0 < Q ^ d := Real.rpow_pos_of_pos hQ d
  have hdiff : PhysicalOscillation.radialComponent θ V -
      PhysicalOscillation.radialComponent θ' V' ≤ ‖V‖ + ‖V'‖ := by
    have h1 := (le_abs_self _).trans (PhysicalOscillation.abs_radialComponent_le θ V)
    have h2 := (neg_le_abs _).trans (PhysicalOscillation.abs_radialComponent_le θ' V')
    linarith
  have hpos : 0 ≤ ‖V‖ + ‖V'‖ := by positivity
  have h3 : Real.exp (-(C * (n : ℝ) ^ 2)) ≤ ‖V‖ + ‖V'‖ :=
    calc Real.exp (-(C * (n : ℝ) ^ 2))
        ≤ Q ^ d * (PhysicalOscillation.radialComponent θ V -
          PhysicalOscillation.radialComponent θ' V') := hb
      _ ≤ Q ^ d * (‖V‖ + ‖V'‖) := mul_le_mul_of_nonneg_left hdiff hQd0.le
      _ ≤ 1 * (‖V‖ + ‖V'‖) := mul_le_mul_of_nonneg_right hQd hpos
      _ = ‖V‖ + ‖V'‖ := one_mul _
  have h4 : Real.exp (-(C + 1) * (n : ℝ) ^ 2) ≤ Real.exp (-(C * (n : ℝ) ^ 2)) / 2 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h5 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have he : Real.exp (-(C + 1) * (n : ℝ) ^ 2) =
        Real.exp (-(C * (n : ℝ) ^ 2)) * Real.exp (-((n : ℝ) ^ 2)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h6 : Real.exp (-((n : ℝ) ^ 2)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    have h7 : Real.exp (-1) ≤ 1 / 2 := by
      have h8 : (2 : ℝ) ≤ Real.exp 1 := by
        have h9 := Real.add_one_le_exp (1 : ℝ)
        linarith
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h8
    rw [he]
    have h10 := mul_le_mul_of_nonneg_left (h6.trans h7)
      (Real.exp_pos (-(C * (n : ℝ) ^ 2))).le
    linarith
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  linarith [hcon.1, hcon.2]

/-- The radial energy of `point t r θ 0` is `r² / 2`. -/
theorem radialEnergy_point (t r θ : ℝ) :
    AxisymmetricFields.radialEnergy (PhysicalOscillation.point t r θ 0).2 = r ^ 2 / 2 := by
  have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
  change ((AxisymmetricResidual.pack (r * Real.cos θ) (r * Real.sin θ) 0) 0 ^ 2 +
    (AxisymmetricResidual.pack (r * Real.cos θ) (r * Real.sin θ) 0) 1 ^ 2) / 2 = _
  rw [AxisymmetricResidual.pack_zero, AxisymmetricResidual.pack_one, hsq]

/-- A point of a band strip with profile radius below the right edge radius lies in the cone
`r² / 2 ≤ X_b (1 - t)`, with `X_b` the right end of the active annulus. -/
theorem sq_div_two_le_of_profileRadius {n : ℕ} {t r : ℝ} (hr : 0 < r)
    (hT : 0 < (1 - t) / ChartScales.Q n)
    (hρ : ChartScales.Q n ^ (-(1 / 2 : ℝ)) * r / Real.sqrt ((1 - t) / ChartScales.Q n) <
      PrimaryTargetBounds.rightRadius SelectedPrimary.nominal) :
    r ^ 2 / 2 ≤ NominalConeAssembly.activeRight SelectedPrimary.nominal * (1 - t) := by
  have hQ := ChartScales.Q_pos n
  have h1 := sq_lt_of_profileRadius hQ hT hr hρ
  have hR : PrimaryTargetBounds.rightRadius SelectedPrimary.nominal ^ 2 =
      2 * NominalConeAssembly.activeRight SelectedPrimary.nominal :=
    Real.sq_sqrt (mul_nonneg (by norm_num)
      (LeadingStressWeights.activeRight_pos SelectedPrimary.nominal).le)
  have hTQ : (1 - t) / ChartScales.Q n * ChartScales.Q n = 1 - t := div_mul_cancel₀ _ hQ.ne'
  rw [hR, mul_assoc, hTQ] at h1
  linarith

/-- **From a lower bound on the plane `z = 0` to every Gevrey class and to analyticity.** Let
`f` be a velocity field on space-time that is flat at the singular point `(1, 0)`. Suppose that
for some `X ≥ 0`, `c > 0` and `C`, for every `L` there are a band `n ≥ L` and a point of the plane
`z = 0` with `t < 1`, `r > 0`, `(1 - t) / Q_n ∈ (1/2, 2)`, `r² / 2 ≤ X (1 - t)` and
`c exp (-C n²) ≤ ‖f(t, r, θ, 0)‖`. Then `f`, as a function of `(t, x)` on balls of `ℝ × ℝ³`
around `(1, 0)`, is of Gevrey class `s` for no real `s`, and it is not real-analytic at `(1, 0)`.
The similarity scale is that of the selected construction; on the plane `z = 0` it is `1 - t`. -/
theorem not_gevreyAt_of_point_lower {f : VelocityField}
    (hflat : FlatAt f ((1 : ℝ), (0 : ℝ^3))) {X c C : ℝ} (hX : 0 ≤ X) (hc : 0 < c)
    (hb : ∀ L : ℕ, ∃ n : ℕ, L ≤ n ∧ ∃ t r θ : ℝ, t < 1 ∧ 0 < r ∧
      (1 - t) / ChartScales.Q n ∈ Ioo (1 / 2 : ℝ) 2 ∧ r ^ 2 / 2 ≤ X * (1 - t) ∧
      c * Real.exp (-(C * (n : ℝ) ^ 2)) ≤ ‖f (PhysicalOscillation.point t r θ 0)‖) :
    (∀ s : ℝ, ¬ GevreyAt s f ((1 : ℝ), (0 : ℝ^3))) ∧
      ¬ AnalyticAt ℝ f ((1 : ℝ), (0 : ℝ^3)) := by
  have hh := SelectedPrimary.outgoing.data.h_pos
  have hh1 := SelectedPrimary.outgoing.data.h_lt_half
  obtain ⟨K₀, hK₀, hK₀c⟩ : ∃ K₀ : ℝ, 0 ≤ K₀ ∧ Real.exp (-K₀) ≤ c := by
    refine ⟨max 0 (-Real.log c), le_max_left _ _, ?_⟩
    calc Real.exp (-max 0 (-Real.log c)) ≤ Real.exp (Real.log c) :=
          Real.exp_le_exp.2 (by linarith [le_max_right 0 (-Real.log c)])
      _ = c := Real.exp_log hc
  have hlow : ∃ᶠ l : ℕ in atTop, ∃ w : SpaceTime, w.1 < 1 ∧
      PhysicalWaveSum.physicalQ SelectedPrimary.h w ≤ 2 * ChartScales.Q l ∧
      AxisymmetricFields.radialEnergy w.2 ≤ X * PhysicalWaveSum.physicalQ SelectedPrimary.h w ∧
      Real.exp (-(C + K₀) * (l : ℝ) ^ 2) ≤ ‖f w‖ := by
    refine frequently_atTop.2 fun L ↦ ?_
    obtain ⟨n, hn, t, r, θ, ht, hr, hT, hcone, hbound⟩ := hb (L + 1)
    have hQpos := ChartScales.Q_pos n
    have hq2 : 1 - t ≤ 2 * ChartScales.Q n := by
      have h1 := (div_lt_iff₀ hQpos).1 hT.2
      linarith
    have hn1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h5 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      nlinarith
    refine ⟨n, by omega, PhysicalOscillation.point t r θ 0, ht, ?_, ?_, le_trans ?_ hbound⟩
    · rw [physicalQ_point ht]
      exact hq2
    · rw [physicalQ_point ht, radialEnergy_point]
      exact hcone
    · calc Real.exp (-(C + K₀) * (n : ℝ) ^ 2)
          = Real.exp (-(K₀ * (n : ℝ) ^ 2)) * Real.exp (-(C * (n : ℝ) ^ 2)) := by
            rw [← Real.exp_add]
            congr 1
            ring
        _ ≤ Real.exp (-K₀) * Real.exp (-(C * (n : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.2 (by nlinarith [mul_nonneg hK₀ (sub_nonneg.2 hn1)]))
              (Real.exp_pos _).le
        _ ≤ c * Real.exp (-(C * (n : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_right hK₀c (Real.exp_pos _).le
  refine ⟨fun s ↦ ForceGevrey.not_gevreyAt_of_band_lower hh hh1 hflat hX hlow s,
    ForceGevrey.not_analyticAt_of_band_ne_zero hh hh1 hflat hX (hlow.mono ?_)⟩
  rintro l ⟨w, hw, hq, hXw, hf⟩
  exact ⟨w, hw, hq, hXw, fun h0 ↦
    absurd (hf.trans_eq (by rw [h0, norm_zero])) (not_le.2 (Real.exp_pos _))⟩

/-- **The fields named, every force, at viscosity one.** For the stages of the construction with
budget `B` and threshold `N0` above the geometric threshold there is a schedule `b` with
`0 < b J`, `2 b J ≤ b (J + 1)` such that the fields `velocity B N0 hN b`, `pressure B N0 hN b`
have the properties of Theorem 1.1 at viscosity one for some force, and there is `C ≥ 1` such
that EVERY force `f` that gives them these properties (with any compact set) is flat at
`(1, 0)`; has `exp (-C n²) ≤ ‖f(t, r, θ, 0)‖` at a point of the plane `z = 0` with `t < 1`,
`r > 0`, `(1 - t) / Q_n ∈ (1/2, 2)` and `r² / 2 ≤ X_b (1 - t)` (`X_b` the right end of the active
annulus), for bands `n` beyond every `L`; and, as a function of `(t, x)`, is of Gevrey class `s`
near `(1, 0)` for no real `s` and is not real-analytic at `(1, 0)`. What this does not say is
listed at `NavierStokesR3.exists_gapped_flow_force_not_gevrey`, its form at every viscosity.
Why it matters: the conclusions hold for every force of the named fields. Proof idea: in a band
of each stage the force is the residual of that stage, which oscillates in the angle. -/
@[answers force analytic : construction]
theorem exists_schedule_force_lower (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) :
    ∃ b : ℕ → ℕ, (∀ J, 0 < b J) ∧ (∀ J, 2 * b J ≤ b (J + 1)) ∧
      (∃ f : VelocityField, NavierStokesR3.ProblemStatement.CandidateProperties 1
        (velocity B N0 hN b) (pressure B N0 hN b) f SpatialLocalization.supportCylinder) ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : VelocityField) (K : Set ℝ^3),
        NavierStokesR3.ProblemStatement.CandidateProperties 1 (velocity B N0 hN b)
          (pressure B N0 hN b) f K →
        FlatAt f ((1 : ℝ), (0 : ℝ^3)) ∧
        (∀ L : ℕ, ∃ n : ℕ, L ≤ n ∧ ∃ t r θ : ℝ, t < 1 ∧ 0 < r ∧
          (1 - t) / ChartScales.Q n ∈ Ioo (1 / 2 : ℝ) 2 ∧
          r ^ 2 / 2 ≤ NominalConeAssembly.activeRight SelectedPrimary.nominal * (1 - t) ∧
          Real.exp (-(C * (n : ℝ) ^ 2)) ≤ ‖f (PhysicalOscillation.point t r θ 0)‖) ∧
        (∀ s : ℝ, ¬ GevreyAt s f ((1 : ℝ), (0 : ℝ^3))) ∧
        ¬ AnalyticAt ℝ f ((1 : ℝ), (0 : ℝ^3)) := by
  obtain ⟨C, hC, hall⟩ := StageOscillation.exists_physical_oscillation_ge (B := B) hN
  choose Nst hNst using hall
  obtain ⟨b, hpos, hdouble, f₀, hc₀, hflat₀, hstage⟩ :=
    exists_stage_schedule (B := B) hN Nst 0
  have hdeg : 0 ≤ PhysicalResidualJetBounds.residualDegree SelectedPrimary.h := by
    unfold PhysicalResidualJetBounds.residualDegree CoordinateAlgebra.A
    linarith [SelectedPrimary.outgoing.data.h_pos]
  refine ⟨b, hpos, hdouble, ⟨f₀, hc₀⟩, C + 1, by linarith, fun f K hc ↦ ?_⟩
  have hflat : FlatAt f ((1 : ℝ), (0 : ℝ^3)) := flatAt_of_candidate hc hc₀ hflat₀
  refine ⟨hflat, (and_iff_left_of_imp fun hlow ↦ not_gevreyAt_of_point_lower hflat
    (LeadingStressWeights.activeRight_pos SelectedPrimary.nominal).le one_pos (C := C + 1)
    fun L ↦ ?_).2 fun L ↦ ?_⟩
  · obtain ⟨n, hn, t, r, θ, ht, hr, hT, hcone, hbound⟩ := hlow L
    exact ⟨n, hn, t, r, θ, ht, hr, hT, hcone, by rwa [one_mul]⟩
  obtain ⟨n₀, hn₀N, hn₀J, hforce⟩ := hstage (L + 1)
  obtain ⟨t, r, θ, θ', ht, hr, -, hT, hρ, hb⟩ := hNst (L + 1) n₀ hn₀N
  have hT0 : 0 < (1 - t) / ChartScales.Q n₀ := lt_trans (by norm_num) hT.1
  have hcone := sq_div_two_le_of_profileRadius hr hT0 hρ.2
  have hf : ∀ φ : ℝ, f (PhysicalOscillation.point t r φ 0) =
      f₀ (PhysicalOscillation.point t r φ 0) :=
    fun φ ↦ force_eq_of_candidate hc hc₀ ⟨pos_of_mem_strip (by omega) hT, ht⟩ _
  have hb' : Real.exp (-(C * (n₀ : ℝ) ^ 2)) ≤
      ChartScales.Q n₀ ^ PhysicalResidualJetBounds.residualDegree SelectedPrimary.h *
        (PhysicalOscillation.radialComponent θ (f (PhysicalOscillation.point t r θ 0)) -
          PhysicalOscillation.radialComponent θ' (f (PhysicalOscillation.point t r θ' 0))) := by
    rw [hf θ, hf θ', hforce n₀ le_rfl (Nat.le_add_right _ _) t r θ ht hr hT hρ.2,
      hforce n₀ le_rfl (Nat.le_add_right _ _) t r θ' ht hr hT hρ.2]
    exact hb
  rcases exists_norm_ge_of_oscillation (by omega : 1 ≤ n₀) (ChartScales.Q_pos n₀)
    (ChartScales.Q_le_one n₀) hdeg hb' with h | h
  · exact ⟨n₀, by omega, t, r, θ, ht, hr, hT, hcone, by rwa [neg_mul] at h⟩
  · exact ⟨n₀, by omega, t, r, θ', ht, hr, hT, hcone, by rwa [neg_mul] at h⟩

end Force

end NavierStokes.StageWindow

namespace NavierStokesR3

open ProblemStatement
open NavierStokes CorrectionInitialization StageWindow

/-- **A flow of the construction whose force is in no Gevrey class, with the fields named.**
Let `u_b`, `p_b` be the compact velocity and pressure of the stages of the construction (budget
`B`, threshold `N0` above the geometric threshold) summed with a schedule `b` of cutoff scales
(`NavierStokes.StageWindow.velocity`, `pressure`) and rescaled to the viscosity `ν > 0` by
(10.22). There is a schedule `b` with `0 < b J` and `2 b J ≤ b (J + 1)` such that:

* some force gives `(u_b, p_b)` the properties of Theorem 1.1 at viscosity `ν`, and for this
  force there is no global smooth solution of bounded energy from rest;
* there is `C ≥ 1` such that EVERY force `f` that gives `(u_b, p_b)` the properties of
  Theorem 1.1 at viscosity `ν` (with any compact set) has all derivatives zero at `(1, 0)`; has
  norm at least `√ν exp (-C n²)` at a point of the plane `z = 0` with `t < 1`, `r > 0`,
  `(1 - t) / Q_n ∈ (1/2, 2)` and `r² / 2 ≤ ν X_b (1 - t)`, for bands `n` beyond every `L`; is of
  Gevrey class `s` near `(1, 0)` for no real `s`; and is not real-analytic at `(1, 0)`.

Why every force: with the fields fixed, a force with the properties of Theorem 1.1 is their
residual at the times `0 < t < 1`, where the lower bounds are; later values are not used.

What it does not say. Gevrey class and analyticity are meant for `f` as a function of `(t, x)`
together, on balls of `ℝ × ℝ³` around `(1, 0)`; nothing is proved about `f` as a function of `x`
at a fixed time, about bounds for the space derivatives that are uniform in time, or away from
`(1, 0)`. The pressure is that of the construction: nothing is proved for the same velocity
with another pressure (the force then changes by a gradient), or about the curl of the force.
The bound comes from the terms that the time cutoff of the pulses leaves in the residual; it
holds at one point of one band for each stage, not in every large band. For the selected
budget and threshold the stages are those of the proof of Theorem 1.1; the flow is not claimed
to be the witness that the proof of `breakdown` takes: the two schedules come from existence
statements and are not compared. No lower bound is proved for the force of that witness, and
nothing about every force for which a blowup exists. That the speed blows up at `(1, 0)` is
not part of this statement. The schedule, the bands and `C` are not computed.
Why it matters: for these named fields no admissible force is real-analytic at `(1, 0)`.
Proof idea: `NavierStokes.StageWindow.exists_schedule_force_lower`, rescaled by (10.22). -/
@[answers analytic force : construction]
theorem exists_gapped_flow_force_not_gevrey {B N0 : ℕ}
    (hN : SelectedCarrierGeometry.geometricThreshold ≤ N0) {ν : ℝ} (hν : 0 < ν) :
    ∃ b : ℕ → ℕ, (∀ J, 0 < b J) ∧ (∀ J, 2 * b J ≤ b (J + 1)) ∧
      (∃ f : VelocityField, CandidateProperties ν
        (ViscosityScaling.scaledVelocity ν (velocity B N0 hN b))
        (ViscosityScaling.scaledPressure ν (pressure B N0 hN b)) f
        ((fun x : ℝ^3 ↦ Real.sqrt ν • x) '' SpatialLocalization.supportCylinder) ∧
        ¬ Nonempty (GlobalFiniteEnergySolution ν f)) ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ (f : VelocityField) (K : Set ℝ^3),
        CandidateProperties ν (ViscosityScaling.scaledVelocity ν (velocity B N0 hN b))
          (ViscosityScaling.scaledPressure ν (pressure B N0 hN b)) f K →
        FlatAt f ((1 : ℝ), (0 : ℝ^3)) ∧
        (∀ L : ℕ, ∃ n : ℕ, L ≤ n ∧ ∃ t r θ : ℝ, t < 1 ∧ 0 < r ∧
          (1 - t) / ChartScales.Q n ∈ Ioo (1 / 2 : ℝ) 2 ∧
          r ^ 2 / 2 ≤ ν * NominalConeAssembly.activeRight SelectedPrimary.nominal * (1 - t) ∧
          Real.sqrt ν * Real.exp (-(C * (n : ℝ) ^ 2)) ≤
            ‖f (PhysicalOscillation.point t r θ 0)‖) ∧
        (∀ s : ℝ, ¬ GevreyAt s f ((1 : ℝ), (0 : ℝ^3))) ∧
        ¬ AnalyticAt ℝ f ((1 : ℝ), (0 : ℝ^3)) := by
  obtain ⟨b, hpos, hdouble, ⟨f₀, hc₀⟩, C, hC, hall⟩ := exists_schedule_force_lower (B := B) hN
  obtain ⟨hflat₀, hlow₀, -, -⟩ := hall f₀ _ hc₀
  have hs : 0 < Real.sqrt ν := Real.sqrt_pos.2 hν
  have hcν := ViscosityScaling.candidate_at_viscosity hc₀ hν
  refine ⟨b, hpos, hdouble, ⟨_, hcν, fun ⟨v⟩ ↦ hc₀.no_global_solution_one
    ⟨ViscosityScaling.normalizedGlobalSolution hν v⟩⟩, C, hC, fun f K hc ↦ ?_⟩
  have hflat : FlatAt f ((1 : ℝ), (0 : ℝ^3)) :=
    flatAt_of_candidate hc hcν (LateRest.flatAt_rescale hc₀.force_smooth hflat₀ _ _)
  refine ⟨hflat, (and_iff_left_of_imp fun hlow ↦ not_gevreyAt_of_point_lower hflat
    (mul_nonneg hν.le (LeadingStressWeights.activeRight_pos SelectedPrimary.nominal).le) hs
    hlow).2 fun L ↦ ?_⟩
  obtain ⟨n, hn, t, r, θ, ht, hr, hT, hcone, hbound⟩ := hlow₀ (L + 1)
  have hf : f (PhysicalOscillation.point t (Real.sqrt ν * r) θ 0) =
      ViscosityScaling.scaledVelocity ν f₀ (PhysicalOscillation.point t (Real.sqrt ν * r) θ 0) :=
    force_eq_of_candidate hc hcν ⟨pos_of_mem_strip (by omega) hT, ht⟩ _
  refine ⟨n, by omega, t, Real.sqrt ν * r, θ, ht, mul_pos hs hr, hT, ?_, ?_⟩
  · calc (Real.sqrt ν * r) ^ 2 / 2 = ν * (r ^ 2 / 2) := by
          rw [mul_pow, Real.sq_sqrt hν.le]
          ring
      _ ≤ ν * (NominalConeAssembly.activeRight SelectedPrimary.nominal * (1 - t)) :=
          mul_le_mul_of_nonneg_left hcone hν.le
      _ = ν * NominalConeAssembly.activeRight SelectedPrimary.nominal * (1 - t) := by ring
  · rw [hf, scaledVelocity_point hν f₀ t r θ, norm_smul, Real.norm_of_nonneg hs.le]
    exact mul_le_mul_of_nonneg_left hbound hs.le

open SelectedCandidateConstruction in
/-- **A flow with the properties of Theorem 1.1 whose force is in no Gevrey class: the
existence form.** For every viscosity `ν > 0` there are a velocity, a pressure, a force `f` and
a compact set with the properties of Theorem 1.1, without a global smooth solution of bounded
energy for `f` and zero datum, such that `f` is flat at `(1, 0)` and, as a function of `(t, x)`,
of Gevrey class `s` near `(1, 0)` for no real `s` and not real-analytic at `(1, 0)`.

This is `exists_gapped_flow_force_not_gevrey` with the fields forgotten. As an existence
statement alone it is weak: it does not name the velocity and the pressure, and the properties
of Theorem 1.1 fix the force only at the times `0 < t < 1`, so a force changed after time one,
or a pressure changed by a function with a rough gradient, would satisfy it too. The statement
with content is `exists_gapped_flow_force_not_gevrey`. -/
@[answers analytic : construction]
theorem breakdown_force_not_gevrey (ν : ℝ) (hν : 0 < ν) :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, ∃ K : Set ℝ^3,
      CandidateProperties ν u p f K ∧
      ¬ Nonempty (GlobalFiniteEnergySolution ν f) ∧
      FlatAt f ((1 : ℝ), (0 : ℝ^3)) ∧
      (∀ s : ℝ, ¬ GevreyAt s f ((1 : ℝ), (0 : ℝ^3))) ∧
      ¬ AnalyticAt ℝ f ((1 : ℝ), (0 : ℝ^3)) := by
  obtain ⟨b, -, -, ⟨f, hc, hno⟩, C, -, hall⟩ :=
    exists_gapped_flow_force_not_gevrey (B := selectedBudget) selectedThreshold_geometry hν
  obtain ⟨hflat, -, hG, hA⟩ := hall f _ hc
  exact ⟨_, _, f, _, hc, hno, hflat, hG, hA⟩

end NavierStokesR3

namespace NavierStokes.StageWindow

open ProblemStatement CorrectionInitialization SelectedCandidateConstruction

/-- **The existence form at every viscosity, with the lower bound.** This is
`NavierStokesR3.exists_gapped_flow_force_not_gevrey` at the selected budget and threshold with
the velocity and the pressure forgotten; as an existence statement it says less. -/
theorem exists_force_band_lower_at {ν : ℝ} (hν : 0 < ν) :
    ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, ∃ K : Set ℝ^3,
      NavierStokesR3.ProblemStatement.CandidateProperties ν u p f K ∧
      ¬ Nonempty (NavierStokesR3.ProblemStatement.GlobalFiniteEnergySolution ν f) ∧
      FlatAt f ((1 : ℝ), (0 : ℝ^3)) ∧
      ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℕ, ∃ n : ℕ, L ≤ n ∧ ∃ t r θ : ℝ, t < 1 ∧ 0 < r ∧
        (1 - t) / ChartScales.Q n ∈ Ioo (1 / 2 : ℝ) 2 ∧
        r ^ 2 / 2 ≤ ν * NominalConeAssembly.activeRight SelectedPrimary.nominal * (1 - t) ∧
        Real.sqrt ν * Real.exp (-(C * (n : ℝ) ^ 2)) ≤
          ‖f (PhysicalOscillation.point t r θ 0)‖ := by
  obtain ⟨b, -, -, ⟨f, hc, hno⟩, C, hC, hall⟩ :=
    NavierStokesR3.exists_gapped_flow_force_not_gevrey (B := selectedBudget)
      selectedThreshold_geometry hν
  obtain ⟨hflat, hlow, -, -⟩ := hall f _ hc
  exact ⟨_, _, f, _, hc, hno, hflat, C, hC, hlow⟩

end NavierStokes.StageWindow
