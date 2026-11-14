/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Base.Construction.ModifiedSlowBase

/-!
# Stress confinement for the coherent repaired slow sequence

Lemma 5.2 and Step 1 of the proof of Proposition 5.3: once the five moments (5.10) and (5.11)
of the repaired sequence from `GlobalSlowProfiles` vanish, the stresses `T_{n,θ}` and
`T_{n,z}` of (5.9) vanish past the outer radius `B` for every `n ≥ 2`.

## Main definitions

* `axialHistory`, `angularHistory`, `fluxHistory`, `pressureField`: the coefficients pulled
  back to signed radius.

## Main results

* `conservative_moments_zero`: the four conservative moments vanish at positive order.
* `raw_stresses_exterior`: for `n ≥ 2` both stresses vanish past `B`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 5.2: the support of the stresses (5.9) for `n ≥ 2`.
-/

noncomputable section

open Set Filter Function MeasureTheory
open scoped ContDiff Topology BigOperators

namespace NavierStokes.GlobalStressSupport

open GlobalSlowProfiles
open SlowStressSupport (Exterior Field Smooth region)

/-- The axial coefficients pulled back from `X` to signed radius. -/
noncomputable def axialHistory {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) (n : ℕ) : Field :=
  SlowResidualMatching.toRadius ((asSlowProfiles s).axial n)

/-- The angular velocity coefficients in signed radius. -/
noncomputable def angularHistory {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) (n : ℕ) : Field :=
  SlowResidualMatching.swirlRadius C ((asSlowProfiles s).phi n)

/-- The divergence variable is `V = X β = R² β/2`. -/
noncomputable def fluxHistory {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) (n : ℕ) : Field :=
  SlowResidualMatching.toRadius ((asSlowProfiles s).flux n)

/-- The pressure coefficients pulled back from `X` to signed radius. -/
noncomputable def pressureField {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) (n : ℕ) : Field :=
  SlowResidualMatching.toRadius ((asSlowProfiles s).pressure n)

/-- The full preceding radial residual, including both viscous terms. -/
noncomputable def previousOmega {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) (n : ℕ)
    (w : ℝ × ℝ) : ℝ :=
  w.1 ^ 2 / 2 * previousOmegaDivX s.domain
    (fun j ↦ (profiles s j).axial) (fun j ↦ (profiles s j).beta) n w

/-- Pulling an even profile back to `X` and then to signed radius returns it. -/
private theorem toRadius_xProfile {S : Set ℝ} (f : EvenProfile S) {w : ℝ × ℝ}
    (hw : w.2 ∈ S) : SlowResidualMatching.toRadius (xProfile f) w = f w := by
  change f (Real.sqrt (2 * (w.1 ^ 2 / 2)), w.2) = f (w.1, w.2)
  rw [show 2 * (w.1 ^ 2 / 2) = w.1 ^ 2 by ring, Real.sqrt_sq_eq_abs]
  rcases le_total 0 w.1 with hp | hn
  · rw [abs_of_nonneg hp]
  · rw [abs_of_nonpos hn, f.even hw]

/-- On the slab the axial history is the axial profile. -/
theorem axialHistory_eq {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) (n : ℕ)
    {w : ℝ × ℝ} (hw : w.2 ∈ S) : axialHistory s n w = (profiles s n).axial w :=
  toRadius_xProfile _ hw

/-- On the slab the angular history is the angular field of `phi`. -/
theorem angularHistory_eq {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) (n : ℕ)
    {w : ℝ × ℝ} (hw : w.2 ∈ S) : angularHistory s n w = angularField C (profiles s n).phi w := by
  change w.1 / C * SlowResidualMatching.toRadius (xProfile (profiles s n).phi) w = _
  rw [toRadius_xProfile _ hw]
  rfl

/-- On the slab the flux history is `R² β / 2`. -/
private theorem fluxHistory_eq {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) (n : ℕ)
    {w : ℝ × ℝ} (hw : w.2 ∈ S) : fluxHistory s n w = w.1 ^ 2 / 2 * (profiles s n).beta w := by
  change w.1 ^ 2 / 2 * SlowResidualMatching.toRadius (xProfile (profiles s n).beta) w = _
  rw [toRadius_xProfile _ hw]

/-- On the slab the pressure field is the pressure profile. -/
private theorem pressureField_eq {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) (n : ℕ)
    {w : ℝ × ℝ} (hw : w.2 ∈ S) : pressureField s n w = (profiles s n).pressure w :=
  toRadius_xProfile _ hw

/-- The axial history is smooth. -/
theorem axialHistory_smooth {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) (n : ℕ) :
    Smooth S (axialHistory s n) :=
  (profiles s n).axial.smooth.congr (fun _ hw ↦ axialHistory_eq s n hw.2)

/-- The angular history is smooth. -/
theorem angularHistory_smooth {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) (n : ℕ) :
    Smooth S (angularHistory s n) :=
  (angularField_smooth C (profiles s n).phi).congr
    (fun _ hw ↦ angularHistory_eq s n hw.2)

/-- The flux history is smooth. -/
theorem fluxHistory_smooth {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) (n : ℕ) :
    Smooth S (fluxHistory s n) :=
  (((contDiffOn_fst.pow 2).div_const 2).mul (profiles s n).beta.smooth).congr
    (fun _ hw ↦ fluxHistory_eq s n hw.2)

/-- The pressure field is smooth. -/
theorem pressureField_smooth {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) (n : ℕ) :
    Smooth S (pressureField s n) :=
  (profiles s n).pressure.smooth.congr (fun _ hw ↦ pressureField_eq s n hw.2)

/-- The axial history vanishes past the outer radius `B`. -/
theorem axialHistory_exterior {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) (n : ℕ) :
    SlowStressSupport.Exterior s.B S (axialHistory s n) := by
  intro eta heta R hR
  rw [axialHistory_eq s n heta]
  exact profiles_axial_exterior s n eta heta R hR

/-- At positive order the angular history vanishes past `B`. -/
theorem angularHistory_exterior {S : Set ℝ} {h C : ℝ} (s : Scheme S h C)
    {n : ℕ} (hn : 0 < n) : SlowStressSupport.Exterior s.B S (angularHistory s n) := by
  intro eta heta R hR
  rw [angularHistory_eq s n heta]
  simp only [angularField, profiles_phi_exterior s hn eta heta R hR, mul_zero]

/-- The flux history vanishes past `B`. -/
theorem fluxHistory_exterior {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) (n : ℕ) :
    SlowStressSupport.Exterior s.B S (fluxHistory s n) := by
  intro eta heta R hR
  rw [fluxHistory_eq s n heta, profiles_beta_exterior s n eta heta R hR, mul_zero]

/-- At positive order the pressure field vanishes past `B`. -/
theorem pressureField_exterior {S : Set ℝ} {h C : ℝ} (s : Scheme S h C)
    {n : ℕ} (hn : 0 < n) : SlowStressSupport.Exterior s.B S (pressureField s n) := by
  intro eta heta R hR
  rw [pressureField_eq s n heta]
  exact profiles_pressure_exterior s hn eta heta R hR

/-- The joint pressure gradient only sees the angular histories on the slab. -/
private theorem pressureGradient_eq {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) (n : ℕ)
    {w : ℝ × ℝ} (hw : w.2 ∈ S) :
    PositiveOrderMoments.jointPressureGradient n (angularHistory s) (previousOmega s n) w =
      PositiveOrderMoments.jointPressureGradient n
        (fun j ↦ angularField C (profiles s j).phi) (previousOmega s n) w := by
  simp only [PositiveOrderMoments.jointPressureGradient, PositiveOrderMoments.pressureGradient,
    PositiveOrderMoments.cauchy, PositiveAxisSystem.convolution, PositiveOrderMoments.slice,
    angularHistory_eq s _ hw]

/-- The four conservative moments vanish at positive order.  Pressure integration
by parts converts the fifth repaired row into the axial pressure/transport flux
moment. -/
theorem conservative_moments_zero {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) {n : ℕ}
    (hn : 0 < n) {eta : ℝ} (heta : eta ∈ S) :
    SlowStressSupport.moment s.B 1 (axialHistory s n) eta = 0 ∧
    SlowStressSupport.moment s.B 2 (angularHistory s n) eta = 0 ∧
    SlowStressSupport.moment s.B 2 (SlowStressSupport.conv n (axialHistory s)
      (angularHistory s)) eta = 0 ∧
    SlowStressSupport.moment s.B 1
      (fun w ↦ SlowStressSupport.conv n (axialHistory s) (axialHistory s) w +
        pressureField s n w) eta = 0 := by
  have hm := SlowStressSupport.repaired_moment_data s.domain.isOpen
    (fun j _ ↦ axialHistory_smooth s j)
    ((jointPressureGradient_smooth C (fun j ↦ (profiles s j).phi)
      (previousOmegaDivX s.domain (fun j ↦ (profiles s j).axial)
        (fun j ↦ (profiles s j).beta) n) n).congr (fun _ hw ↦ pressureGradient_eq s n hw.2))
    s.B_pos.le
    (fun eta heta R hR ↦ PositiveOrderMoments.jointRowDensity_exterior hn _ _ _ _
      (fun j _ ↦ axialHistory_exterior s j eta heta R hR)
      (fun _ hj _ ↦ angularHistory_exterior s hj eta heta R hR)
      (by simp only [previousOmega, exterior_previousOmegaDivX s.domain
        (fun j ↦ (profiles s j).axial) (fun j ↦ (profiles s j).beta) n s.B_pos
        (fun j _ ↦ profiles_beta_exterior s j) eta heta R hR, mul_zero]))
    (fun eta heta ↦ by
      rw [← profiles_moments s hn heta]
      apply moments_congr_prefix
      exacts [fun R _ j _ ↦ axialHistory_eq s j heta, fun R _ j _ ↦ angularHistory_eq s j heta,
        fun R _ ↦ rfl]) heta
  refine ⟨hm.1, hm.2.1, hm.2.2.1, ?_⟩
  rw [← hm.2.2.2]
  refine intervalIntegral.integral_congr fun R _ ↦ ?_
  have hp : pressureField s n (R, eta) =
      PositiveOrderMoments.pressureHistory n (angularHistory s) (previousOmega s n) (R, eta) := by
    rw [pressureField_eq s n heta, congrFun (profiles_pressureHistory s hn)]
    exact intervalIntegral.integral_congr fun r _ ↦ (pressureGradient_eq s n
      (w := (r, eta)) heta).symm
  dsimp only
  rw [hp]

/-- The flux history vanishes on the axis. -/
theorem fluxHistory_axis {S : Set ℝ} {h C : ℝ} (s : Scheme S h C) (n : ℕ)
    {eta : ℝ} : fluxHistory s n (0, eta) = 0 := by
  change (0 : ℝ) ^ 2 / 2 * SlowResidualMatching.toRadius (xProfile (profiles s n).beta) (0, eta) = 0
  simp only [zero_pow (by decide : 2 ≠ 0), zero_div, zero_mul]

/-- At order zero the same divergence reconstruction is the only additional
generic input.  At every positive order it is part of the proved recursion. -/
private theorem radial_divergence {S : Set ℝ} {h C : ℝ} (s : Scheme S h C)
    (hbase : s.base.beta = betaFromU s.domain 0 s.base.axial) (n : ℕ)
    {w : ℝ × ℝ} (hw : w.2 ∈ S) :
    SlowStressSupport.dr (fluxHistory s n) w =
      -w.1 * SlowStressSupport.axialOp h (SlowStressSupport.orderExponent h n)
        (axialHistory s n) w := by
  have hb : (profiles s n).beta =
      betaFromU s.domain (AxisSourceRegularity.slowOrder h n) (profiles s n).axial := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa only [profiles_zero, AxisSourceRegularity.slowOrder, Nat.cast_zero, mul_zero, zero_mul]
        using hbase
    · exact profiles_beta_eq s hn
  have hd := reconstructed_flux_derivative s.domain (AxisSourceRegularity.slowOrder h n)
    (profiles s n).axial (R := w.1) hw
  rw [← hb] at hd
  have hg := SlowStressSupport.radial_hasDerivAt s.domain.isOpen (fluxHistory_smooth s n) hw
  have he : (fun R ↦ fluxHistory s n (R, w.2)) =
      fun R ↦ R ^ 2 / 2 * (profiles s n).beta (R, w.2) :=
    funext (fun R ↦ fluxHistory_eq s n (w := (R, w.2)) hw)
  rw [he] at hg
  rw [hg.unique hd]
  have hu : axialHistory s n =ᶠ[𝓝 w] ((profiles s n).axial : Field) := by
    filter_upwards [(isOpen_univ.prod s.domain.isOpen).mem_nhds ⟨mem_univ _, hw⟩] with p hp
    exact axialHistory_eq s n hp.2
  rw [SlowResidualMatching.axialOp_congr_germ h _ hu]
  rfl

/-- At positive order the angular residual density is the conservative angular density. -/
theorem thetaDensity_eq {S : Set ℝ} {h C : ℝ} (s : Scheme S h C)
    (hbase : s.base.beta = betaFromU s.domain 0 s.base.axial) {n : ℕ} (hn : 0 < n) :
    EqOn (SlowResidualMatching.thetaDensity h C (asSlowProfiles s) n)
      (SlowStressSupport.angularDensity h n (fluxHistory s) (axialHistory s) (angularHistory s))
      (region S) := by
  apply SlowResidualMatching.thetaDensity_eq_angularDensity s.domain.isOpen h C s.nonzero_scale
    (asSlowProfiles s) hn
  · exact fun j _ ↦ fluxHistory_smooth s j
  · exact fun j _ ↦ axialHistory_smooth s j
  · exact fun j _ ↦ angularHistory_smooth s j
  · intro w hw hR j _
    exact (xProfile_contDiffAt s.domain.isOpen (profiles s j).phi
      (w := SlowResidualMatching.radiusPoint w)
      (div_pos (sq_pos_of_ne_zero hR) (by norm_num)) hw).of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  · exact s.domain.denominator
  · exact fun _ hw j _ ↦ radial_divergence s hbase j hw

/-- At positive order the axial residual density is the conservative axial density. -/
theorem zDensity_eq {S : Set ℝ} {h C : ℝ} (s : Scheme S h C)
    (hbase : s.base.beta = betaFromU s.domain 0 s.base.axial) {n : ℕ} (hn : 0 < n) :
    EqOn (SlowResidualMatching.zDensity h (asSlowProfiles s) n)
      (SlowStressSupport.axialDensity h n (fluxHistory s) (axialHistory s) (pressureField s n))
      (region S) := by
  apply SlowResidualMatching.zDensity_eq_axialDensity s.domain.isOpen h (asSlowProfiles s) hn
  · exact fun j _ ↦ fluxHistory_smooth s j
  · exact fun j _ ↦ axialHistory_smooth s j
  · exact pressureField_smooth s n
  · intro w hw hR j _
    exact (xProfile_contDiffAt s.domain.isOpen (profiles s j).axial
      (w := SlowResidualMatching.radiusPoint w)
      (div_pos (sq_pos_of_ne_zero hR) (by norm_num)) hw).of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)
  · intro w hw hR
    exact (xProfile_contDiffAt s.domain.isOpen (profiles s n).pressure
      (w := SlowResidualMatching.radiusPoint w)
      (div_pos (sq_pos_of_ne_zero hR) (by norm_num)) hw).differentiableAt (by simp)
  · exact s.domain.denominator
  · exact fun _ hw j _ ↦ radial_divergence s hbase j hw

/-- For `n ≥ 2` both canonical negative radial primitives vanish past `B`: the
conservative densities vanish there and have zero radial integral. -/
theorem raw_stresses_exterior {S : Set ℝ} {h C : ℝ} (s : Scheme S h C)
    (hbase : s.base.beta = betaFromU s.domain 0 s.base.axial) {n : ℕ} (hn : 2 ≤ n) :
    Exterior s.B S (SlowStressSupport.stress 2
      (SlowResidualMatching.thetaDensity h C (asSlowProfiles s) n)) ∧
    Exterior s.B S (SlowStressSupport.stress 1
      (SlowResidualMatching.zDensity h (asSlowProfiles s) n)) := by
  have hn0 : 0 < n := by omega
  have hprev : 0 < n - 1 := by omega
  have hθ := thetaDensity_eq s hbase hn0
  have hz := zDensity_eq s hbase hn0
  constructor
  · refine fun eta heta R hR ↦ SlowStressSupport.stress_exterior 2 s.B_pos.le
      (fun e he r hr ↦ ?_) (fun e he ↦ ?_) hR heta
    · rw [hθ ⟨mem_univ r, he⟩]
      exact SlowStressSupport.exterior_angularDensity s.domain.isOpen h s.B
        (fun j _ ↦ fluxHistory_exterior s j) (fun j _ ↦ axialHistory_exterior s j)
        (angularHistory_exterior s hn0)
        (SlowStressSupport.exterior_axialOp2 s.domain.isOpen
          (angularHistory_exterior s hprev) h _) e he r hr
    · rw [← SlowStressSupport.angular_integral_zero s.domain.isOpen
        (fun j _ ↦ fluxHistory_smooth s j) (fun j _ ↦ axialHistory_smooth s j)
        (fun j _ ↦ angularHistory_smooth s j) h s.B s.domain.denominator
        (angularHistory_exterior s hn0) (fun j _ ↦ fluxHistory_exterior s j)
        (fun _ he ↦ (conservative_moments_zero s hn0 he).2.1)
        (fun _ he ↦ (conservative_moments_zero s hn0 he).2.2.1)
        (SlowStressSupport.exterior_conv_left (fun j _ ↦ axialHistory_exterior s j))
        (angularHistory_exterior s hprev)
        (fun _ he ↦ (conservative_moments_zero s hprev he).2.1) he]
      exact intervalIntegral.integral_congr fun r _ ↦ by rw [hθ ⟨mem_univ r, he⟩]
  · refine fun eta heta R hR ↦ SlowStressSupport.stress_exterior 1 s.B_pos.le
      (fun e he r hr ↦ ?_) (fun e he ↦ ?_) hR heta
    · rw [hz ⟨mem_univ r, he⟩]
      exact SlowStressSupport.exterior_axialDensity s.domain.isOpen h s.B
        (fun j _ ↦ fluxHistory_exterior s j) (fun j _ ↦ axialHistory_exterior s j)
        (pressureField_exterior s hn0)
        (SlowStressSupport.exterior_axialOp2 s.domain.isOpen
          (axialHistory_exterior s (n - 1)) h _) e he r hr
    · rw [← SlowStressSupport.axial_integral_zero s.domain.isOpen
        (fun j _ ↦ fluxHistory_smooth s j) (fun j _ ↦ axialHistory_smooth s j)
        (pressureField_smooth s n) h s.B s.domain.denominator
        (axialHistory_exterior s n) (fun j _ ↦ fluxHistory_exterior s j)
        (fun z _ ↦ by
          simp only [SlowStressSupport.conv, fluxHistory_axis s _, zero_mul,
            Finset.sum_const_zero])
        (fun _ he ↦ (conservative_moments_zero s hn0 he).1)
        (fun _ he ↦ (conservative_moments_zero s hn0 he).2.2.2)
        (fun z hz ↦ by
          rw [SlowStressSupport.exterior_conv_left (fun j _ ↦ axialHistory_exterior s j) z hz
            s.B le_rfl, pressureField_exterior s hn0 z hz s.B le_rfl, zero_add])
        (axialHistory_exterior s (n - 1))
        (fun _ he ↦ (conservative_moments_zero s hprev he).1) he]
      exact intervalIntegral.integral_congr fun r _ ↦ by rw [hz ⟨mem_univ r, he⟩]

section Nominal

open AssembledSlowBase

variable {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F)

/-- The nominal scheme uses the mass reconstruction already at
order zero, so the generic extra input is discharged definitionally. -/
theorem nominal_base_beta : (nominalScheme W).base.beta =
    betaFromU (nominalScheme W).domain 0 (nominalScheme W).base.axial := rfl

end Nominal

end NavierStokes.GlobalStressSupport
