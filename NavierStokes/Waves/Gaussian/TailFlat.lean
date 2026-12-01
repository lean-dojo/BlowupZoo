/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Profiles.Pulse.Envelope
import NavierStokes.Analysis.Smooth.Cutoffs
import NavierStokes.Torus.Coordinates.GraphBounds
import CAS.CEGA

/-!
# The Gaussian slot-cutoff errors

The temporal cutoff `ψ` of (6.16) equals one on `|v - L_s/2| ≤ L_s/5` and is
supported in `|v - L_s/2| < L_s/3`. Here it is a constructed smooth bump in the
normalized slot coordinate `θ = v / L_s`. Multiplying a pulse solution by `ψ`
leaves the two errors `(1 - ψ) f` and `ψ' t` on the right of (7.40), which
Section 7.4 keeps in the residual. No error field is set to zero. They vanish
on the plateau, off the plateau the Gaussian bound (7.16) makes them smaller
than every power of `Q = 2⁻ⁿ`, and all-order Leibniz estimates put them in the
wave classes of Section 6.4.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 7.4: the cutoff residual (7.40), with the cutoff `ψ` of (6.16) and the Gaussian
  bounds (7.16) that make its terms flat.
-/

noncomputable section

namespace NavierStokes.GaussianTailFlat

open Set Filter Function
open scoped ContDiff Topology BigOperators

/-- The fixed profile has plateau radius `1/5` and support radius `1/3`. -/
noncomputable def profileBump : ContDiffBump (1 / 2 : ℝ) where
  rIn := 1 / 5
  rOut := 1 / 3
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The fixed slot profile, the bump `profileBump` as a real function. -/
noncomputable def profile : ℝ → ℝ := profileBump

/-- The slot profile is smooth. -/
theorem profile_contDiff : ContDiff ℝ ∞ profile := profileBump.contDiff

/-- The slot profile takes values in `[0, 1]`. -/
theorem profile_mem_Icc (v : ℝ) : profile v ∈ Icc (0 : ℝ) 1 :=
  ⟨profileBump.nonneg, profileBump.le_one⟩

/-- The slot profile is one on the plateau `|v - 1/2| ≤ 1/5`. -/
private theorem profile_one {v : ℝ} (hv : |v - 1 / 2| ≤ 1 / 5) : profile v = 1 := by
  apply profileBump.one_of_mem_closedBall
  simpa [Metric.mem_closedBall, Real.dist_eq, profileBump] using hv

/-- The slot profile vanishes for `|v - 1/2| ≥ 1/3`. -/
theorem profile_zero {v : ℝ} (hv : 1 / 3 ≤ |v - 1 / 2|) : profile v = 0 := by
  apply profileBump.zero_of_le_dist
  simpa [Real.dist_eq, profileBump] using hv

/-- The slot profile is locally one inside the plateau. -/
theorem profile_eventually_one {v : ℝ} (hv : |v - 1 / 2| < 1 / 5) :
    profile =ᶠ[𝓝 v] fun _ ↦ 1 := by
  apply profileBump.eventuallyEq_one_of_mem_ball
  simpa [Metric.mem_ball, Real.dist_eq, profileBump] using hv

/-- The slot profile is locally zero outside its support. -/
theorem profile_eventually_zero {v : ℝ} (hv : 1 / 3 < |v - 1 / 2|) :
    profile =ᶠ[𝓝 v] fun _ ↦ 0 := by
  apply notMem_tsupport_iff_eventuallyEq.mp
  change v ∉ tsupport (profileBump : ℝ → ℝ)
  rw [profileBump.tsupport_eq]
  simpa [Metric.mem_closedBall, Real.dist_eq, profileBump] using (not_le.mpr hv)

/-- Every derivative of the slot profile has compact support. -/
private theorem profile_iteratedDeriv_compact (m : ℕ) :
    HasCompactSupport (iteratedDeriv m profile) := by
  induction m with
  | zero => exact profileBump.hasCompactSupport
  | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv

/-- Every derivative of the slot profile is bounded. -/
theorem profile_jet_bounded (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ, ‖iteratedFDeriv ℝ m profile v‖ ≤ C := by
  obtain ⟨C, hC⟩ := (profile_iteratedDeriv_compact m).exists_bound_of_continuous
    (profile_contDiff.continuous_iteratedDeriv m (by simp))
  refine ⟨max C 0, le_max_right _ _, fun v ↦ ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  exact (hC v).trans (le_max_left _ _)

/-- The cutoff `ψ(v) = profile (v / L)` on a slot of length `L`. -/
noncomputable def slotCutoff (L : ℝ) (v : ℝ) : ℝ := profile (v / L)

/-- The slot cutoff is smooth. -/
theorem slotCutoff_contDiff (L : ℝ) : ContDiff ℝ ∞ (slotCutoff L) :=
  profile_contDiff.comp (contDiff_id.div_const L)

/-- Distance to the slot midpoint in the normalized coordinate. -/
private theorem slot_normalized_distance {L : ℝ} (hL : 0 < L) (v : ℝ) :
    |v / L - 1 / 2| = |v - L / 2| / L := by
  have he : v / L - 1 / 2 = (v - L / 2) / L := by grind
  rw [he, abs_div, abs_of_pos hL]

/-- The slot cutoff is one on `|v - L/2| ≤ L/5`, as in (6.16). -/
theorem slotCutoff_one {L v : ℝ} (hL : 0 < L) (hv : |v - L / 2| ≤ L / 5) :
    slotCutoff L v = 1 := by
  apply profile_one
  rw [slot_normalized_distance hL]
  apply (div_le_iff₀ hL).2
  linarith

/-- The slot cutoff vanishes for `|v - L/2| ≥ L/3`, as in (6.16). -/
theorem slotCutoff_zero {L v : ℝ} (hL : 0 < L) (hv : L / 3 ≤ |v - L / 2|) :
    slotCutoff L v = 0 := by
  apply profile_zero
  rw [slot_normalized_distance hL]
  apply (le_div_iff₀ hL).2
  linarith

/-! ## Exponential decay along the bands -/

/-- An elementary global bound, including the finite initial part of a sequence. -/
private theorem polynomial_exp_bound {c : ℝ} (hc : 0 < c) (p : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x) ^ p * Real.exp (-c * x) ≤
      ((p.factorial : ℝ) / c ^ p) * Real.exp c := by
  have hfac : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
  have hb := (div_le_iff₀ hfac).1
    (Real.pow_div_factorial_le_exp (c * (1 + x))
      (mul_nonneg hc.le (by linarith : 0 ≤ 1 + x)) p)
  have hp : 0 < c ^ p := pow_pos hc p
  calc
    _ = ((c * (1 + x)) ^ p / c ^ p) * Real.exp (-c * x) := by cas
    _ ≤ ((Real.exp (c * (1 + x)) * p.factorial) / c ^ p) * Real.exp (-c * x) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hb hp.le) (Real.exp_pos _).le
    _ = ((p.factorial : ℝ) / c ^ p) *
        (Real.exp (c * (1 + x)) * Real.exp (-c * x)) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

/-- A real power of `Q_n = 2⁻ⁿ` as an exponential in `n`. -/
private theorem Q_rpow_eq_exp (N : ℝ) (n : ℕ) :
    ChartScales.Q n ^ N = Real.exp (-(N * Real.log 2) * (n : ℝ)) := by
  unfold ChartScales.Q SlotColoring.dyadicQ
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

/-- Every polynomial in `S=n²` times a Gaussian tail is bounded by every
real power of the dyadic `Q=2⁻ⁿ`. No asymptotic surrogate is used. -/
theorem gaussian_beats_Q_power {c : ℝ} (hc : 0 < c) (p : ℕ) (N : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (1 + ChartScales.S n) ^ p * Real.exp (-c * ChartScales.S n) ≤
        C * ChartScales.Q n ^ N := by
  let A : ℝ := N * Real.log 2
  let K : ℝ := A ^ 2 / (2 * c)
  let B : ℝ := ((p.factorial : ℝ) / (c / 2) ^ p) * Real.exp (c / 2)
  refine ⟨B * Real.exp K, by dsimp [B]; positivity, ?_⟩
  intro n
  have hlin : A * (n : ℝ) ≤ c / 2 * (n : ℝ) ^ 2 + K := by
    have hs := sq_nonneg (c * (n : ℝ) - A)
    have hc2 : 0 < 2 * c := by positivity
    suffices A * (n : ℝ) - c / 2 * (n : ℝ) ^ 2 ≤ K by linarith
    dsimp [K]
    apply (le_div_iff₀ hc2).2
    nlinarith
  have hexp : Real.exp (-c * ChartScales.S n) ≤
      Real.exp (-(c / 2) * ChartScales.S n) * Real.exp K * ChartScales.Q n ^ N := by
    rw [Q_rpow_eq_exp, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    dsimp [ChartScales.S, A] at *
    linarith
  calc
    _ ≤ (1 + ChartScales.S n) ^ p *
        (Real.exp (-(c / 2) * ChartScales.S n) * Real.exp K * ChartScales.Q n ^ N) :=
      mul_le_mul_of_nonneg_left hexp (by unfold ChartScales.S; positivity)
    _ = ((1 + ChartScales.S n) ^ p * Real.exp (-(c / 2) * ChartScales.S n)) *
        Real.exp K * ChartScales.Q n ^ N := by ring
    _ ≤ B * Real.exp K * ChartScales.Q n ^ N := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos (ChartScales.Q_pos n) _).le
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact polynomial_exp_bound (by linarith : 0 < c / 2) p (sq_nonneg (n : ℝ))
    _ = _ := by ring

/-- A Gaussian tail in the slot length is bounded by one in `S` when `κ S ≤ L`. -/
theorem gaussian_length_comparison {c κ L S : ℝ} (hc : 0 ≤ c) (hL : κ * S ≤ L) :
    Real.exp (-(c / 25) * L) ≤ Real.exp (-(c * κ / 25) * S) := by cas

/-! ## The cutoff products and all their stripped derivatives -/

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Bounds on each derivative give one bound for all derivatives up to order `m`. -/
theorem finite_jet_bounds {g : ℝ → ℝ}
    (hb : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ C)
    (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ m, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ C := by
  classical
  choose C hC hb using hb
  refine ⟨∑ j ∈ Finset.range (m + 1), C j, Finset.sum_nonneg (fun j _ ↦ hC j), ?_⟩
  intro j hj x
  exact (hb j x).trans (Finset.single_le_sum (fun i _ ↦ hC i)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

open WeightedClasses

/-- The band scales of a strip are a real power of the chart scales, `εₙ = Qₙ ^ power`. -/
structure BandScaleControl (s : StripData D) where
  /-- The exponent `p` in `εₙ = Qₙ ^ p`. -/
  power : ℝ
  /-- The band strip scale is the prescribed real power of the chart band scale. -/
  epsilon_eq : ∀ n, s.epsilon n = ChartScales.Q n ^ power

/-- The reference Gaussian envelope, extended by zero away from its slot.
This is a weight, not a redefinition of either retained error. -/
noncomputable def referenceSlotEnvelope (lam u L θ : ℝ) : ℝ :=
  if θ ∈ Icc (0 : ℝ) 1 then
    GaussianEnvelope.envelope (GaussianEnvelope.referenceRate lam u L) (L / 2) (L * θ)
  else 0

/-- The reference slot envelope has the Gaussian upper bound (7.16) in `θ`. -/
theorem referenceSlotEnvelope_bound {lam u L : ℝ}
    (hlam : 0 < lam) (hL : 0 < L) (θ : ℝ) :
    referenceSlotEnvelope lam u L θ ≤
      Real.exp (-(u * GaussianEnvelope.referenceMinSlope lam u / 2) * (θ - 1 / 2) ^ 2 * L) := by
  by_cases hθ : θ ∈ Icc (0 : ℝ) 1
  · rw [referenceSlotEnvelope, ite_eq_left hθ]
    have ht : L * θ ∈ Icc (0 : ℝ) L := ⟨mul_nonneg hL.le hθ.1, by nlinarith [hθ.2]⟩
    apply (GaussianEnvelope.reference_gaussian_bounds hlam hL ht).2.trans_eq
    congr 1
    field_simp [hL.ne']
  · rw [referenceSlotEnvelope, ite_eq_right hθ]
    exact (Real.exp_pos _).le

end NavierStokes.GaussianTailFlat
