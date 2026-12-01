/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.MeasureTheory.Lp.WeightedL2.InverseSquare
public import DeGregorio.Profiles.Data.Replay
public import DeGregorio.Profiles.EnergyWeights.Definitions
public import DeGregorio.Profiles.Reconstruction.Spline
public import DeGregorio.Stability.TimeDerivative.Coercivity.Velocity
public import DeGregorio.LinearStability.Estimates.HigherOrder
public import PDE.Spaces.Sobolev.GraphSpace.Evolution.WeightedLimit
public import PDE.Spaces.Sobolev.GraphSpace.RealLine.WeakConvergence
public import PDE.Spaces.Sobolev.GraphSpace.RealLine.WeightedEnergy
public import PDE.Spaces.Sobolev.Inequalities.Morrey.FiniteExponent.OneDimensional.WeightedBound


/-!
# H¹ bounds and nonvanishing near the reference profile

The certified energy floors control the full H¹ norm. Weighted pointwise
estimates then keep nearby profiles nonzero, and retain that conclusion under
the strong L² limits used in the convergence argument.
-/

/-!
## The paper energy controls the full H¹ norm

The two certified weight floors bound the global L² norms of a perturbation
and its derivative. Adding the fixed reference then gives a uniform H¹ bound
for every compact odd classical slice with bounded paper energy. This is the
bound used to retain an H¹ profile after taking a strong L² limit.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set PDE.Analysis SobolevSpace.GraphSpace
open scoped Sobolev

namespace DeGregorio.Profiles

open _root_.DeGregorio.LinearStability Certificates Stability Stability.TimeDerivative
open Stability.TimeDerivative.Coercivity

local notation "f₀" => interpolatedProfile exactSlopes

/-- The H¹ reconstruction represents the same continuous spline, including
the exterior endpoints where its derivative can jump. -/
private theorem realLineRepresentative_interpolatedProfileH1 (slopes : Fin 8001 → ℝ) :
  realLineRepresentative (interpolatedProfileH1 slopes) = interpolatedProfile slopes :=
  realLineRepresentative_mkW12OfLipschitzCompactSupport
    (exists_lipschitzWith_interpolatedProfile slopes).choose_spec
    (hasCompactSupport_interpolatedProfile slopes)

/-- Finite paper energy bounds the full H¹ norm by a fixed reference norm
and a constant times the perturbation energy amplitude. -/
theorem norm_le_of_weightedEnergySquared
    (U : W^{1,2}(ℝ^1)) {g : ℝ → ℝ} {E : ℝ}
    (hrep : realLineRepresentative U = g)
    (hg : ContDiff ℝ 1 g) (hgodd : Function.Odd g) (hgsupport : ∀ x, 10 ≤ x → g x = 0)
    (hE : 0 ≤ E)
    (hspatial : WeightedEnergyIntegrable originCutoff rightCutoff f₀ (fun x ↦ g x - f₀ x))
    (henergy : weightedEnergySquared originCutoff rightCutoff f₀
      (fun x ↦ g x - f₀ x) ≤ E ^ 2) :
    ‖U‖ ≤ ‖interpolatedProfileH1 exactSlopes‖ +
      (√(1300 : ℝ) + √(500000 / 97 : ℝ)) * E := by
  have hgc := hasCompactSupport_of_odd hgodd hgsupport
  let V := U - interpolatedProfileH1 exactSlopes
  have hV : realLineRepresentative V = fun x ↦ g x - f₀ x := by
    rw [realLineRepresentative_sub, hrep, realLineRepresentative_interpolatedProfileH1]
    rfl
  obtain ⟨K, hK⟩ := exists_lipschitzWith_sub_canonical hg hgc
  have hcompact : HasCompactSupport (fun x ↦ g x - f₀ x) :=
    hgc.sub (hasCompactSupport_interpolatedProfile exactSlopes)
  have hodd : Function.Odd (fun x ↦ g x - f₀ x) := odd_sub_interpolatedProfile hgodd exactSlopes
  have hsupport : ∀ x, 10 ≤ x → g x - f₀ x = 0 :=
    sub_interpolatedProfile_eq_zero hgsupport exactSlopes
  have hderiv : IntegrableOn
      (fun x ↦ deriv (fun y ↦ g y - f₀ y) x ^ 2 * derivativeWeight x) (Ioo 0 10) :=
    integrableOn_deriv_sq_mul_derivativeWeight hspatial.derivative
  have hbound : ‖V‖ ≤ (√(2 / (1 / 650 : ℝ)) + √(2 / (97 / 250000 : ℝ))) * E := by
    apply norm_le_of_odd_lipschitz_weighted_energy V
      (φ := weight) (σ := derivativeWeight) (L := 10)
      (by norm_num) (by norm_num) hE
    · simpa only [hV] using hK
    · simpa only [hV] using hcompact
    · simpa only [hV] using hodd
    · simpa only [hV] using hsupport
    · exact fun _ hx ↦ Stability.TimeCoercivity.one_div_650_le_weight hx
    · exact fun _ hx ↦ derivativeWeight_uniform_floor hx
    · simpa only [hV, weight] using hspatial.vorticity
    · simpa only [hV] using hderiv
    · rw [weightedEnergySquared_eq_weak_energies] at henergy
      simpa only [hV] using henergy
  have hdecomp : U = V + interpolatedProfileH1 exactSlopes := by
    simp only [V, sub_add_cancel]
  calc
    ‖U‖ ≤ ‖V‖ + ‖interpolatedProfileH1 exactSlopes‖ := hdecomp ▸ norm_add_le _ _
    _ ≤ (√(2 / (1 / 650 : ℝ)) + √(2 / (97 / 250000 : ℝ))) * E +
        ‖interpolatedProfileH1 exactSlopes‖ := add_le_add hbound le_rfl
    _ = _ := by norm_num; cas

end DeGregorio.Profiles
end
end

/-!
## Nonvanishing near the reference profile

The reference profile has a checked negative value at its first interior knot.
Weighted error estimates keep that value negative, with a fixed margin, for
nearby functions and for their strong L² limits; these facts rule out a zero
stationary limit.
-/

/-!
## The first interior value of the reconstructed profile

The first interior knot has a strictly negative value after all thirty
smoothing sweeps. Its exact dyadic value comes from the checked binary64
replay. Every Hermite reconstruction passes through that knot, regardless
of the shared slopes.
-/

@[expose] public section

open MeasureTheory

namespace DeGregorio.Profiles

/-- The reconstructed function attains the checked first interior value. -/
private theorem interpolatedProfile_first_value (slopes : Fin 8001 → ℝ) :
    interpolatedProfile slopes (1 / 800) =
      (-5764596871675169 : ℝ) / 4611686018427387904 := by
  have h := interpolatedProfile_knot slopes 1
  norm_num only [Fin.val_one, Nat.cast_one] at h
  exact h.trans EndpointReplay.sourceRoundedValues_one

end DeGregorio.Profiles
end

/-!
## Keeping a nearby profile nonzero

The reference has a checked negative value at its first interior knot.
An inverse-square derivative energy controls the perturbation there,
provided the two functions agree at the origin. The comparison uses weak
derivatives, so it applies to a continuous candidate once its weak derivative
and weighted error bound are established.

This is a criterion for a proposed limit. The weak derivative and its
weighted error bound have to come from an evolution argument.
-/

@[expose] public section

open MeasureTheory Set

namespace DeGregorio.Profiles

/-- A weighted derivative error at most one keeps the first knot below `-1/1000`.
The bound is deliberately coarse. Its uniform margin can be used at each time
along a trajectory, or for a limit after passing the weighted error to it. -/
private theorem first_value_le_neg_of_weighted_derivative_error
    (slopes : Fin 8001 → ℝ) {f g : ℝ → ℝ}
    (hweak : PDE.Analysis.Evolution.HasWeakTimeDerivativeOn univ f g)
    (hf : Continuous f) (hzero : f 0 = 0)
    (herror : MemLp (fun x ↦ (g x - deriv (interpolatedProfile slopes) x) / x)
      2 (volume.restrict (Ioo 0 10)))
    (hbound : (∫ x in Ioo 0 10,
      ((g x - deriv (interpolatedProfile slopes) x) / x) ^ 2) ≤ 1) :
    f (1 / 800) ≤ -(1 / 1000 : ℝ) := by
  have hprofile := PDE.Analysis.Calculus.hasWeakTimeDerivativeOn_of_lipschitzWith_compactSupport
    (exists_lipschitzWith_interpolatedProfile slopes).choose_spec
    (hasCompactSupport_interpolatedProfile slopes)
  have hcontinuous := (exists_lipschitzWith_interpolatedProfile slopes).choose_spec.continuous
  have hpzero : interpolatedProfile slopes 0 = 0 := by
    have h := interpolatedProfile_knot slopes 0
    norm_num only [Fin.val_zero, Nat.cast_zero, zero_div] at h
    exact h.trans EndpointReplay.sourceRoundedValues_zero
  have htrace := (hweak.sub hprofile).sq_sub_zero_le_integral_div_sq
    (hf.sub hcontinuous) (x := 1 / 800) (by norm_num) (by norm_num) herror
  simp only [hzero, hpzero, sub_self, sub_zero, interpolatedProfile_first_value] at htrace
  have hsmall :
      (1 / 800 : ℝ) ^ 3 / 3 *
        (∫ x in Ioo 0 10, ((g x - deriv (interpolatedProfile slopes) x) / x) ^ 2) ≤
        (1 / 800 : ℝ) ^ 3 / 3 :=
    (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq (mul_one _)
  have hsquare := htrace.trans hsmall
  by_contra hnonnegative
  have hfnonnegative : -(1 / 1000 : ℝ) < f (1 / 800) := lt_of_not_ge hnonnegative
  nlinarith [sq_nonneg (f (1 / 800) + (1 / 1000 : ℝ))]

end DeGregorio.Profiles
end

/-!
## Nonvanishing from the paper's derivative comparison weight

The explicit lower comparison for `ψ` contains `0.97 / x²`. Thus a weighted
derivative error at most `0.97` keeps the first interior value below `-1/1000`.
The same margin works throughout a trajectory satisfying the bound. The
stability argument aims for a much smaller error.

The comparison with the profile-dependent weight is a hypothesis, to be
certified for the chosen reference.
-/

@[expose] public section

open MeasureTheory Set

namespace DeGregorio.Profiles

/-- The lower comparison for the derivative weight gives a fixed negative
amplitude at the first knot. -/
private theorem first_value_le_neg_of_comparisonPsi_error
    (slopes : Fin 8001 → ℝ) {f g ψ : ℝ → ℝ}
    (hweak : PDE.Analysis.Evolution.HasWeakTimeDerivativeOn univ f g)
    (hf : Continuous f) (hzero : f 0 = 0)
    (hfloor : ∀ x ∈ Ioo (0 : ℝ) 10, comparisonPsi x ≤ ψ x)
    (henergy : IntegrableOn
      (fun x ↦ (g x - deriv (interpolatedProfile slopes) x) ^ 2 * ψ x) (Ioo 0 10))
    (hbound : (∫ x in Ioo 0 10,
      (g x - deriv (interpolatedProfile slopes) x) ^ 2 * ψ x) ≤ 97 / 100) :
    f (1 / 800) ≤ -(1 / 1000 : ℝ) := by
  have hgmeas : AEStronglyMeasurable g volume :=
    (locallyIntegrableOn_univ.mp hweak.locallyIntegrable_g).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable
      (fun x ↦ g x - deriv (interpolatedProfile slopes) x)
      (volume.restrict (Ioo 0 10)) :=
    (hgmeas.sub (aestronglyMeasurable_deriv _ volume)).restrict
  have hcompare : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 10),
      (97 / 100) / x ^ 2 ≤ ψ x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    refine le_trans ?_ (hfloor x hx)
    unfold comparisonPsi
    have h : (97 / 100 : ℝ) / x ^ 2 ≤
        (97 / 100) * (1 / x ^ 2 + 1 / 100) := by
      ring_nf
      linarith
    exact h
  obtain ⟨herror, hcontrol⟩ :=
    memLp_div_and_integral_sq_le_of_weight_lower_bound hmeas (by norm_num)
      hcompare henergy
  apply first_value_le_neg_of_weighted_derivative_error slopes hweak hf hzero herror
  calc
    (∫ x in Ioo 0 10, ((g x - deriv (interpolatedProfile slopes) x) / x) ^ 2) ≤
        (97 / 100 : ℝ)⁻¹ *
          (∫ x in Ioo 0 10, (g x - deriv (interpolatedProfile slopes) x) ^ 2 * ψ x) :=
      hcontrol
    _ ≤ (97 / 100 : ℝ)⁻¹ * (97 / 100) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = 1 := by norm_num

end DeGregorio.Profiles
end


/-!
## The paper amplitude bound under strong L² convergence and bounded H¹

The paper's derivative comparison and perturbation energy bound give the same
negative first-knot value on every sufficiently late slice. Bounded H¹ and
strong convergence of the real L² bases then pass this value bound to the
continuous representative of the same limiting graph.

The derivative comparison with the canonical profile-dependent weight is a
fixed-profile certificate hypothesis.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set SobolevSpace.GraphSpace
open scoped Topology Sobolev

namespace DeGregorio.Profiles

open _root_.DeGregorio.LinearStability

local notation "f₀" => interpolatedProfile exactSlopes
local notation "ψ" => derivativeEnergyWeight 10 f₀

/-- The paper derivative bound keeps the first knot of a strong L² limit
below `-1/1000`. Spatial derivatives need only remain bounded in L². -/
theorem first_value_le_neg_of_weighted_L2_limit
    {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : ι → W^{1,2}(ℝ^1)} {F : W^{1,2}(ℝ^1)} {B : ℝ}
    (hbound : ∀ n, ‖f n‖ ≤ B)
    (hf : Tendsto (fun n ↦ realLineCoordinateCLM (baseIndex 1 1) (f n)) l
      (𝓝 (realLineCoordinateCLM (baseIndex 1 1) F)))
    (hzero : ∀ᶠ n in l, realLineRepresentative (f n) 0 = 0)
    (hfloor : ∀ x ∈ Ioo (0 : ℝ) 10, comparisonPsi x ≤ ψ x)
    (henergy : ∀ᶠ n in l, IntegrableOn
      (fun x ↦ (realLineCoordinateCLM (singleDerivIndex 1 0) (f n) x -
        deriv f₀ x) ^ 2 * ψ x) (Ioo 0 10))
    (hweighted : ∀ᶠ n in l, (∫ x in Ioo 0 10,
      (realLineCoordinateCLM (singleDerivIndex 1 0) (f n) x -
        deriv f₀ x) ^ 2 * ψ x) ≤ 97 / 100) :
    realLineRepresentative F (1 / 800) ≤ -(1 / 1000 : ℝ) := by
  apply le_of_tendsto (tendsto_realLineRepresentative_eval_of_L2_tendsto hbound hf (1 / 800))
  filter_upwards [hzero, henergy, hweighted] with n hn he hw
  exact first_value_le_neg_of_comparisonPsi_error exactSlopes
    (hasWeakTimeDerivativeOn_realLineRepresentative (f n))
    (continuous_realLineRepresentative (f n)) hn hfloor he hw

end DeGregorio.Profiles
end
end
