/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Base

/-!
# Angular growth of the slow base

Along the ray `r = √(2Xτ)`, `z = 0` with fixed similarity radius `X ∈ (0, boxRadius]`, `τ^A`
times the angular velocity at time `1 - τ` differs from `leadingAmplitude v X` by at most
`C τ^(2h)` for `0 < τ ≤ 1` (`normalized_velocity_ray_bound`). The leading amplitude is positive
(`leadingAmplitude_pos`).

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Proposition 9.9, Step 5: along the ray `r = √(2Xτ)` at `z = 0` the normalized swirl
  is its leading value plus `O(τ^{2h})`, which gives Theorem 3.1(iv).
-/

noncomputable section

open Set
open scoped Topology ContDiff

namespace NavierStokes.BaseAngularGrowth

open ProblemStatement

/-- The point on the first coordinate axis at distance `√(2 X τ)` from the axis. -/
def ray (X τ : ℝ) : ℝ^3 := Real.sqrt (2 * X * τ) • coordinateVector 0

/-- The first coordinate of the ray. -/
@[simp] theorem ray_apply_zero (X τ : ℝ) : ray X τ 0 = Real.sqrt (2 * X * τ) := by
  simp [ray, coordinateVector]

/-- The second coordinate of the ray is zero. -/
@[simp] theorem ray_apply_one (X τ : ℝ) : ray X τ 1 = 0 := by
  simp [ray, coordinateVector]

/-- The third coordinate of the ray is zero. -/
@[simp] theorem ray_apply_two (X τ : ℝ) : ray X τ 2 = 0 := by
  simp [ray, coordinateVector]

/-- The radial energy of the ray is `X τ`. -/
private theorem radialEnergy_ray {X τ : ℝ} (hX : 0 ≤ X) (hτ : 0 ≤ τ) :
    AxisymmetricFields.radialEnergy (ray X τ) = X * τ := by
  simp only [AxisymmetricFields.radialEnergy, ray_apply_zero, ray_apply_one, zero_pow,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, add_zero]
  rw [Real.sq_sqrt (by positivity)]
  ring

/-- At time `1 - τ` the physical similarity scale of the ray is `τ`. -/
theorem physicalQ_ray {h X τ : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (hτ : 0 < τ) :
    NaturalCore.physicalQ h (AxisymmetricFields.profilePoint (1 - τ) (ray X τ)) = τ := by
  simp only [AxisymmetricFields.profilePoint, ray_apply_two]
  rw [NaturalCore.physicalQ_at_zero_z hh hh1 (by linarith)]
  ring

/-- At time `1 - τ` the Cartesian chart sends the ray to `(τ, (X, 0))`. -/
theorem cartesianChart_ray {h X τ : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (hX : 0 ≤ X) (hτ : 0 < τ) :
    SlowBorelBase.cartesianChart h (1 - τ, ray X τ) = (τ, (X, 0)) := by
  have hq := physicalQ_ray (X := X) hh hh1 hτ
  change (NaturalCore.physicalQ h (AxisymmetricFields.profilePoint (1 - τ) (ray X τ)),
    (AxisymmetricFields.radialEnergy (ray X τ) /
      NaturalCore.physicalQ h (AxisymmetricFields.profilePoint (1 - τ) (ray X τ)),
      NaturalCore.physicalEta h (AxisymmetricFields.profilePoint (1 - τ) (ray X τ)))) = _
  rw [hq, radialEnergy_ray hX hτ.le, mul_div_cancel_right₀ _ hτ.ne']
  simp [AxisymmetricFields.profilePoint, NaturalCore.physicalEta_at_zero_z]

section Base

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld)

/-- The leading angular amplitude `√(2X) f(X, 0)` at similarity radius `X`. -/
def leadingAmplitude (X : ℝ) : ℝ := Real.sqrt (2 * X) * v.profiles.f (X, 0)

/-- The leading amplitude is positive at positive radius. -/
theorem leadingAmplitude_pos {X : ℝ} (hX : 0 < X) : 0 < leadingAmplitude v X := by
  apply mul_pos (Real.sqrt_pos.mpr (by positivity))
  exact v.positive_f hX (by constructor <;> norm_num)

/-- Along the ray, `τ^A` times the angular velocity is the normalized swirl at `(τ, (X, 0))`. -/
private theorem normalized_velocity_ray (upper : ℝ) (B : ℕ) {X τ : ℝ}
    (hX : 0 < X) (hτ : 0 < τ) :
    τ ^ CoordinateAlgebra.A F.data.h *
      AnnularSlowBase.velocity H v upper B (1 - τ, ray X τ) 1 =
      SlowBorelBase.normalizedSwirl (AnnularSlowBase.scales H v upper B)
        F.data.h W.axis.normalization (AnnularSlowBase.coefficients H v) (τ, (X, 0)) := by
  have he := SlowBorelBase.baseVelocity_one_eq_normalizedSwirl
    (AnnularSlowBase.scales_strictMono H v upper B) F.data.h_pos F.data.h_lt_half
    (AnnularSlowBase.coefficients_smooth H v) W.axis.normalization
    (t := 1 - τ) (by linarith) (ray X τ) (ray_apply_one X τ) (by rw [ray_apply_zero]; positivity)
  rw [cartesianChart_ray F.data.h_pos F.data.h_lt_half hX.le hτ] at he
  change AnnularSlowBase.velocity H v upper B (1 - τ, ray X τ) 1 =
    τ ^ (-CoordinateAlgebra.A F.data.h) *
      SlowBorelBase.normalizedSwirl (AnnularSlowBase.scales H v upper B)
        F.data.h W.axis.normalization (AnnularSlowBase.coefficients H v) (τ, (X, 0)) at he
  rw [he, ← mul_assoc, ← Real.rpow_add hτ, add_neg_cancel, Real.rpow_zero, one_mul]

/-- Inside the box, the normalized swirl differs from the leading amplitude by `O(τ^(2h))`. -/
private theorem normalized_swirl_estimate (upper : ℝ) (B : ℕ) {X : ℝ}
    (hX : 0 < X) (hXhi : X ≤ AnnularSlowBase.boxRadius W upper) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
      |SlowBorelBase.normalizedSwirl (AnnularSlowBase.scales H v upper B)
        F.data.h W.axis.normalization (AnnularSlowBase.coefficients H v) (τ, (X, 0)) -
        leadingAmplitude v X| ≤ C * τ ^ (2 * F.data.h) := by
  obtain ⟨C, hC, hb⟩ := SlowBorelBase.normalized_tangential_bounds F.data.h_pos hX
    (AnnularSlowBase.coefficients_smooth H v)
    (AnnularSlowBase.scales_admissible_on H v upper B (lo := X) (hi := X) hX.le hXhi) 0
  refine ⟨C, hC, ?_⟩
  intro τ hτ hτ1
  have hx : (X, (0 : ℝ)) ∈ SlowBorelBase.innerBox X X := by
    constructor
    · exact ⟨le_rfl, le_rfl⟩
    · constructor <;> norm_num
  have he := (hb τ hτ hτ1 (X, 0) hx).1
  have hlead : SlowBorelBase.leadingSwirl W.axis.normalization
      (AnnularSlowBase.coefficients H v) (X, 0) = leadingAmplitude v X := by
    unfold SlowBorelBase.leadingSwirl AnnularSlowBase.coefficients leadingAmplitude
    rw [(EntranceAlignedBase.modulated_zero_fields H v (p := (X, 0)) hX.le (by norm_num)).1]
    dsimp only
    field_simp [W.axis.normalization_pos.ne']
  simpa only [SlowBorelBase.blownJet, norm_iteratedFDeriv_zero, Function.comp_apply,
    SlowBorelBase.scaleMap_apply, mul_one, hlead, Real.norm_eq_abs] using he

/-- For every `X ∈ (0, boxRadius]`, `τ^A` times the angular velocity along the ray differs from
`leadingAmplitude v X` by at most `C τ^(2h)` for `0 < τ ≤ 1`. The amplitude is positive by
`leadingAmplitude_pos`. -/
theorem normalized_velocity_ray_bound (upper : ℝ) (B : ℕ) {X : ℝ}
    (hX : 0 < X) (hXhi : X ≤ AnnularSlowBase.boxRadius W upper) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
      |τ ^ CoordinateAlgebra.A F.data.h *
        AnnularSlowBase.velocity H v upper B (1 - τ, ray X τ) 1 - leadingAmplitude v X| ≤
        C * τ ^ (2 * F.data.h) := by
  obtain ⟨C, hC, hb⟩ := normalized_swirl_estimate H v upper B hX hXhi
  refine ⟨C, hC, fun τ hτ hτ1 ↦ ?_⟩
  rw [normalized_velocity_ray H v upper B hX hτ]
  exact hb τ hτ hτ1

end Base

end NavierStokes.BaseAngularGrowth
