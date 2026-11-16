import Euler.Amplification.Stability.Perturbation
import HouLuo.Blowup
import NavierStokes.Analysis.Moments.ExactStressCorrection

/-!
# Interface and axiom checks for the proof reductions

The examples check the original Euler theorem types through their compatibility import.
The diagnostic commands at the end report the axioms of the revised proof chain.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
-- Diagnostic commands are intentional in this test file.
set_option linter.hashCommand false

noncomputable section

open Set Real Euler.PacketGrowth Euler.PacketPerturbation

/- Each expected type below follows the baseline source at
0964eac2dfb8a882a8a3f864e754890eb3904c89. The theorem constant must inhabit
that type without extra assumptions. Unused proof-binder names have an underscore
prefix; this does not change their types. The old compatibility import is checked too. -/

-- Baseline type: Euler.PacketGrowth.scalarODE_propagator_le
example : ∀ {ε a b : ℝ} {U U₁ Y Y₁ : ℝ → ℝ}
    (_hε : 0 < ε) (_hεsmall : ε ≤ 1 / 4) (_ha : 0 ≤ a) (_hab : a ≤ b)
    (_hU : ∀ t, 0 ≤ t → HasDerivAt U (U₁ t) t)
    (_hfluxU : ∀ t, 0 ≤ t →
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * U₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * U t) t)
    (_hU0 : U 0 = 1) (_hU₁0 : U₁ 0 = 0)
    (_hY : ∀ t ∈ Icc a b, HasDerivAt Y (Y₁ t) t)
    (_hfluxY : ∀ t ∈ Icc a b,
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * Y₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * Y t) t),
    |Y b| + |Y₁ b| ≤ 12 * √(1 + (ε ^ 2 * a ^ 2) ^ 2) * (U b / U a) * (|Y a| + |Y₁ a|) :=
  @Euler.PacketGrowth.scalarODE_propagator_le

-- Baseline type: Euler.PacketGrowth.scalarODE_relative_propagator
example : ∀ {ε Θ a b : ℝ} {U U₁ Y Y₁ : ℝ → ℝ}
    (_hε : 0 < ε) (_hεsmall : ε ≤ 1 / 4) (_hΘ : 1 ≤ Θ)
    (_ha : 0 ≤ a) (_hab : a ≤ b) (_hb : b ≤ Θ)
    (_hU : ∀ t, 0 ≤ t → HasDerivAt U (U₁ t) t)
    (_hfluxU : ∀ t, 0 ≤ t →
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * U₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * U t) t)
    (_hU0 : U 0 = 1) (_hU₁0 : U₁ 0 = 0)
    (_hY : ∀ t ∈ Icc a b, HasDerivAt Y (Y₁ t) t)
    (_hfluxY : ∀ t ∈ Icc a b,
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * Y₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * Y t) t),
    |Y b| + |Y₁ b| ≤ 20 * Θ ^ 8 * (U b / U a) * (|Y a| + |Y₁ a|) :=
  @Euler.PacketGrowth.scalarODE_relative_propagator

-- Baseline type: Euler.PacketPerturbation.integral_absorb
example : ∀ {g : ℝ → ℝ} {a b A K : ℝ}
    (_hab : a ≤ b) (_hg : ContinuousOn g (Icc a b))
    (_hgn : ∀ t ∈ Icc a b, 0 ≤ g t) (_hK : 0 ≤ K)
    (_hsmall : K * (b - a) ≤ 1 / 2)
    (_hineq : ∀ t ∈ Icc a b, g t ≤ A + K * ∫ s in a..t, g s),
    ∀ t ∈ Icc a b, g t ≤ 2 * A :=
  @Euler.PacketPerturbation.integral_absorb

-- Baseline type: Euler.PacketPerturbation.forced_variation_of_constants
example : ∀ {D c u u₁ v v₁ Y Y₁ f g : ℝ → ℝ} {a b : ℝ}
    (_hu : ∀ t ∈ Icc a b, HasDerivAt u (u₁ t) t)
    (_hv : ∀ t ∈ Icc a b, HasDerivAt v (v₁ t) t)
    (_hfu : ∀ t ∈ Icc a b, HasDerivAt (fun s ↦ D s * u₁ s) (c t * u t) t)
    (_hfv : ∀ t ∈ Icc a b, HasDerivAt (fun s ↦ D s * v₁ s) (c t * v t) t)
    (_hY : ∀ t ∈ Icc a b, HasDerivAt Y (Y₁ t + f t) t)
    (_hfY : ∀ t ∈ Icc a b,
      HasDerivAt (fun s ↦ D s * Y₁ s) (c t * Y t + D t * g t) t)
    (_hDc : ContinuousOn D (Icc a b)) (_hu₁c : ContinuousOn u₁ (Icc a b))
    (_hv₁c : ContinuousOn v₁ (Icc a b))
    (_hfc : ContinuousOn f (Icc a b)) (_hgc : ContinuousOn g (Icc a b))
    (_hW0 : u a * (D a * v₁ a) - (D a * u₁ a) * v a = 1),
    ∀ t ∈ Icc a b,
      let A := u a * (D a * Y₁ a) - (D a * u₁ a) * Y a +
        ∫ s in a..t, D s * (u s * g s - u₁ s * f s)
      let B := v a * (D a * Y₁ a) - (D a * v₁ a) * Y a +
        ∫ s in a..t, D s * (v s * g s - v₁ s * f s)
      Y t = v t * A - u t * B ∧ Y₁ t = v₁ t * A - u₁ t * B :=
  @Euler.PacketPerturbation.forced_variation_of_constants

-- Baseline type: Euler.PacketPerturbation.scalarODE_perturbed_bound
example : ∀ {ε Θ a b δ : ℝ} {U U₁ V V₁ Y Y₁ f g : ℝ → ℝ}
    (_hε : 0 < ε) (_hεsmall : ε ≤ 1 / 4) (_hΘ : 1 ≤ Θ)
    (_ha : 0 ≤ a) (_hab : a ≤ b) (_hb : b ≤ Θ) (_hδ : 0 ≤ δ)
    (_hsmall : 20 * Θ ^ 8 * δ * (b - a) ≤ 1 / 2)
    (_hU : ∀ t, 0 ≤ t → HasDerivAt U (U₁ t) t)
    (_hV : ∀ t, 0 ≤ t → HasDerivAt V (V₁ t) t)
    (_hfluxU : ∀ t, 0 ≤ t →
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * U₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * U t) t)
    (_hfluxV : ∀ t, 0 ≤ t →
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * V₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * V t) t)
    (_hU0 : U 0 = 1) (_hU₁0 : U₁ 0 = 0) (_hV₁0 : V₁ 0 = 1)
    (_hY : ∀ t ∈ Icc a b, HasDerivAt Y (Y₁ t + f t) t)
    (_hfluxY : ∀ t ∈ Icc a b,
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * Y₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * Y t + (1 + (ε ^ 2 * t ^ 2) ^ 2) * g t) t)
    (_hfc : ContinuousOn f (Icc a b)) (_hgc : ContinuousOn g (Icc a b))
    (_hforcing : ∀ t ∈ Icc a b, |f t| + |g t| ≤ δ * (|Y t| + |Y₁ t|)),
    ∀ t ∈ Icc a b,
      |Y t| + |Y₁ t| ≤ 40 * Θ ^ 8 * (U t / U a) * (|Y a| + |Y₁ a|) :=
  @Euler.PacketPerturbation.scalarODE_perturbed_bound

-- Baseline type: Euler.PacketPerturbation.scalarODE_perturbed_difference_bound
example : ∀ {ε Θ a b δ : ℝ} {U U₁ V V₁ Y Y₁ Z Z₁ f g : ℝ → ℝ}
    (_hε : 0 < ε) (_hεsmall : ε ≤ 1 / 4) (_hΘ : 1 ≤ Θ)
    (_ha : 0 ≤ a) (_hab : a ≤ b) (_hb : b ≤ Θ) (_hδ : 0 ≤ δ)
    (_hsmall : 20 * Θ ^ 8 * δ * (b - a) ≤ 1 / 2)
    (_hU : ∀ t, 0 ≤ t → HasDerivAt U (U₁ t) t)
    (_hV : ∀ t, 0 ≤ t → HasDerivAt V (V₁ t) t)
    (_hfluxU : ∀ t, 0 ≤ t →
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * U₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * U t) t)
    (_hfluxV : ∀ t, 0 ≤ t →
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * V₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * V t) t)
    (_hU0 : U 0 = 1) (_hU₁0 : U₁ 0 = 0) (_hV₁0 : V₁ 0 = 1)
    (_hY : ∀ t ∈ Icc a b, HasDerivAt Y (Y₁ t + f t) t)
    (_hfluxY : ∀ t ∈ Icc a b,
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * Y₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * Y t + (1 + (ε ^ 2 * t ^ 2) ^ 2) * g t) t)
    (_hZ : ∀ t ∈ Icc a b, HasDerivAt Z (Z₁ t) t)
    (_hfluxZ : ∀ t ∈ Icc a b,
      HasDerivAt (fun s ↦ (1 + (ε ^ 2 * s ^ 2) ^ 2) * Z₁ s)
        (2 * (1 - ε ^ 2 * (ε ^ 2 * t ^ 2)) * Z t) t)
    (_hfc : ContinuousOn f (Icc a b)) (_hgc : ContinuousOn g (Icc a b))
    (_hforcing : ∀ t ∈ Icc a b, |f t| + |g t| ≤ δ * (|Y t| + |Y₁ t|)),
    ∀ t ∈ Icc a b,
      |Y t - Z t| + |Y₁ t - Z₁ t| ≤
        20 * Θ ^ 8 * (U t / U a) * (|Y a - Z a| + |Y₁ a - Z₁ a|) +
          800 * δ * Θ ^ 17 * (U t / U a) * (|Y a| + |Y₁ a|) :=
  @Euler.PacketPerturbation.scalarODE_perturbed_difference_bound

-- The check runner rejects any axiom outside the standard Lean foundations.
#print axioms Euler.PacketGrowth.scalarODE_propagator_le_positive
#print axioms Euler.PacketGrowth.scalarODE_relative_propagator_quadratic
#print axioms Euler.PacketGrowth.scalarODE_propagator_le
#print axioms Euler.PacketGrowth.scalarODE_relative_propagator
#print axioms Euler.PacketPerturbation.scalarODE_perturbed_reference_bounds
#print axioms Euler.PacketPerturbation.scalarODE_perturbed_bound_quadratic
#print axioms Euler.PacketPerturbation.scalarODE_perturbed_difference_bound_quadratic
#print axioms Euler.PacketPerturbation.scalarODE_perturbed_difference_bound_zero
#print axioms Euler.PacketPerturbation.scalarODE_perturbed_bound
#print axioms Euler.PacketPerturbation.scalarODE_perturbed_difference_bound
#print axioms HouLuo.ScalarComparison.right_endpoint_lt_arctan_of_deriv_ge
#print axioms HouLuo.lifespan_lt_arctan
#print axioms HouLuo.lifespan_lt
#print axioms HouLuo.blowup
#print axioms HouLuo.sine_lifespan_lt_one_arctan
#print axioms HouLuo.exists_blowup
#print axioms NavierStokes.MomentRepair.exists_unique_exact_covariance_correction
