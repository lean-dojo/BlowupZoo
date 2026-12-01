/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Actual.Cycle.ResidualBounds
import NavierStokes.Iteration.Endpoint.BaseError
import NavierStokes.Quantitative.ForceClass
import NavierStokes.Quantitative.ScaleMoments
import Questions.NavierStokes

/-!
# The residual of the base flow alone: the threshold `(5/2 - h) / (3/2 + h)` of its local moments

## Motivation

Questions `force` (Hou's second question; thought experiment `no-force`) and `truncation`
(Hou's fourth question; thought experiment `truncate`): in which Lebesgue classes `L^p` of
space-time, near the singular point, is the force that the base flow alone needs? This module
answers with an equivalence. For the profile of the construction, on small cylinders that end
at the singular time, the residual of the base flow with its own pressure is in `L^p` if and
only if `p < (5/2 - h) / (3/2 + h)`. For `h > 0` this threshold is below `5/3`, the exponent for
which the `L^p` norm of a force over space-time is invariant under the scaling of the equations.

`NavierStokes/Quantitative/ForceClass.lean` bounds the Navier–Stokes residual `R` of the base
flow `(u_B, p_B)` of Proposition 5.5, taken alone and at viscosity one, from below on a region,
and shows that the iterated lower integral of `‖R‖ ^ p`, over space and then over the times
before the singular time, is infinite for `p ≥ (5/2 - h) / (3/2 + h)`; this is proved on a full
true cone (Theorem 4.6). This module proves the other half near the singular point, for every
base flow of the family (every cone certificate and every modulation) with `FarBounded`. The paper
states the scale `q ^ (-3/2 - h)` of the stress divergence (Section 3.3); it states no Lebesgue
class.

## The idea

The residual of the base flow is the force of its stress plus an error. The stress force is at
most a constant times the power `q ^ (-(3/2 + h))` of the similarity scale `q`, and it vanishes
outside the active annulus `X_a ≤ r² / (2 q) ≤ X_b`. The error is bounded in the cone
`r² / (2 q) ≤ X_b`. Beyond the cone the residual is the error alone, and for the profile of the
construction it is bounded there. So near the singular point the residual is at most a constant
times `q ^ (-(3/2 + h))` in the cone and bounded beyond it. At a time `t` the points of the cone
with similarity scale about `q` lie in a box of volume of the order `q ^ (3/2 - h)`, and
`q ≥ 1 - t`. A count over the dyadic values of `q`, and then the integral over the time, show
that the `p`-th moment of such a field over a small cylinder is finite when
`p (3/2 + h) < 5/2 - h`. With the lower bound of `NavierStokes.ForceClass` this is an
equivalence.

In formulas: the bound is `‖R‖ ≤ C q ^ (-(3/2 + h))` before time one where `r² / (2 q) ≤ X_b`,
and, when `R` is also bounded there beyond the cone (`FarBounded`), the iterated lower integral
over a small cylinder is finite for `0 ≤ p < (5/2 - h) / (3/2 + h)`. Together, on a full true
cone, under `FarBounded` and for exponents `p ≥ 0`: over the closed ball of radius `ρ` around
the origin and then over the times `T < t < 1`, for `T` close to `1` and `ρ` small, the iterated
lower integral of `‖R‖ ^ p` is finite if and only if `p < (5/2 - h) / (3/2 + h)`. As the
residual is continuous before time one, for `p > 0` this says that `R` is in `L^p` of the
cylinder, for the Lebesgue measure of space-time, exactly for these `p` (`memLp_residual_iff`).
`FarBounded` is proved for the profile of the construction.

In Lean the steps are the following.
By (5.41) the residual is the stress force plus the error `E_B`. The stress force is at most
three times `q ^ (-(3/2 + h))` times the weighted radial divergences of the normalized stress
`T̂ (q, ·)` at `(X, η)` (`stressForce_le`), and it vanishes outside `X_a ≤ X ≤ X_b`. For
`X_a ≤ X ≤ X_b`, `|η| ≤ 1` and `0 < q ≤ 1` the stress `T̂` and its derivative in `X` are bounded
(`exists_stress_le`): by the comparison (5.43) they differ from the leading stress `T₀` and its
derivative by at most a constant, uniformly up to the edges of the annulus
(`StressComparison.exists_stress_sub_le`), and `T₀` is smooth on the profile plane, so it is bounded
with its derivative on the compact set `[X_a, X_b] × [-1, 1]`. The full true cone is not needed
for this. The error is bounded where `X ≤ X_b` (`ForceClass.exists_error_le`). Where `X > X_b`
the stress force is zero, and the boundedness of the residual there is the premise `FarBounded`.
It holds for the profile of the construction.

For the integral the count of `NavierStokes.ScaleMoments` is used: a field with `‖g‖ ≤ C q ^ (-α)`
in the cone `X ≤ X_b` and bounded beyond it, near the singular point, has finite moments for
`p ≥ 0` with `p α < 5/2 - h` (`ScaleMoments.lintegral_lt_top_of_log_bound`, without a
logarithm). For the residual `α = 3/2 + h`.

## Main results

The statements are for a cone certificate `H`, a finite modulation `v`, every `upper` and every
`B`, as in `NavierStokes.AnnularSlowBase`: this is the family of the base flows. The bounds from
above and the finiteness do not assume a full true cone; `hcone`, a full true cone
(Theorem 4.6), is a premise of the bound from below, of the divergence and of the equivalences
only. `R` is the Navier–Stokes residual of `(u_B, p_B)` at viscosity one, `q` is the similarity
scale of a space-time point, `X = r² / (2 q)` its radial similarity variable and
`η = z q ^ (-(1/2 - h))` its axial similarity variable. After the first name of a line the
names are short; they are in the namespace `NavierStokes.ForceThreshold`.

* **definition** `NavierStokes.ForceThreshold.FarBounded`: `FarBounded H v upper B` says that
  the residual of the base flow is bounded near the singular point, before time one, at the
  points with `r² / (2 q) > X_b`.
* **family** `NavierStokes.ForceThreshold.stressForce_le`: for every base flow, at every point
  with `t < 1` the stress force is at most three times `q ^ (-(3/2 + h))` times the norm of the
  weighted radial divergences of `T̂ (q, ·)` at `(X, η)`. `ForceClass.stressForce_ge` is the
  bound from below.
* **family** `NavierStokes.ForceThreshold.exists_stress_le`: for every base flow, the value and
  the derivative in `X` of the normalized stress are bounded for `0 < q ≤ 1`, `X_a ≤ X ≤ X_b`,
  `|η| ≤ 1` (from the comparison `StressComparison.exists_stress_sub_le` and the continuity of
  the leading stress). `exists_stressForce_le`: so `‖stress force‖ ≤ C q ^ (-(3/2 + h))` at
  every point with `t < 1` and `q ≤ 1`.
* **construction** `NavierStokes.ForceThreshold.selected_farBounded`: `FarBounded` holds for the
  profile `SelectedPrimary` of the construction of Theorem 1.1.
* **family** `NavierStokes.ForceThreshold.exists_residual_le_cone`: for every base flow there
  are `C` and `ε > 0` such that for `1 - ε < t < 1` and `‖x‖ < ε`: `q ≤ 1`, and
  `‖R‖ ≤ C q ^ (-(3/2 + h))` where `X ≤ X_b`. `exists_region_residual_bounds`: so, on a full
  true cone, `c q ^ (-(3/2 + h)) ≤ ‖R‖ ≤ C q ^ (-(3/2 + h))` on the region `|X - X₀| ≤ δ`,
  `|η| ≤ η₀` of `ForceClass.exists_region_residual_ge`, near the singular point.
* **family** `NavierStokes.ForceThreshold.lintegral_residual_lt_top`: for every base flow with
  `FarBounded` there are `T₀ < 1` and `ρ₀ > 0` such that for every `p ≥ 0` with
  `p < (5/2 - h) / (3/2 + h)` the iterated lower integral of `‖R‖ ^ p` over `‖x‖ ≤ ρ₀` and then
  over `T₀ < t < 1` is finite. `lintegral_residual_closedBall_eq_top`: on a full true cone, for
  `p ≥ (5/2 - h) / (3/2 + h)` it is infinite for every `T₀ < 1` and `ρ₀ > 0`.
* **family** `NavierStokes.ForceThreshold.lintegral_residual_lt_top_iff`: for every base flow
  on a full true cone, with `FarBounded`, there are `T₀ < 1` and `ρ₀ > 0` such that for all
  `T₀ ≤ T < 1`, `0 < ρ ≤ ρ₀` and `p ≥ 0` the iterated lower integral of `‖R‖ ^ p` over
  `‖x‖ ≤ ρ` and then over `T < t < 1` is finite if and only if `p < (5/2 - h) / (3/2 + h)`.
* **family** `NavierStokes.ForceThreshold.lintegral_force_lt_top_iff`: the same for every force
  that equals `R` at the points with `t < 1` of a neighbourhood of the singular point.
* **construction** `NavierStokes.ForceThreshold.selected_lintegral_residual_lt_top_iff`: the
  equivalence for the profile `SelectedPrimary` of the construction of Theorem 1.1, without
  further premises.
* **family** `NavierStokes.ForceThreshold.continuousOn_residual`: for every base flow, `R` is
  continuous on the set `t < 1` of space-time.
* **family** `NavierStokes.ForceThreshold.not_memLp_residual`: for every base flow on a full
  true cone, for `p ≥ (5/2 - h) / (3/2 + h)`, every `T < 1` and every `ρ > 0`, `R` is not in
  `L^p` of the cylinder `T < t < 1`, `‖x‖ ≤ ρ`. `not_memLp_residual_five_thirds` is the case
  `p = 5/3`.
* **family** `NavierStokes.ForceThreshold.memLp_residual_iff`: for every base flow on a full
  true cone, with `FarBounded`, there are `T₀ < 1` and `ρ₀ > 0` such that for all `T₀ ≤ T < 1`,
  `0 < ρ ≤ ρ₀` and `p > 0`, `R` is in `L^p` of the cylinder `T < t < 1`, `‖x‖ ≤ ρ` if and only
  if `p < (5/2 - h) / (3/2 + h)`.
* **construction** `NavierStokes.ForceThreshold.selected_memLp_residual_iff`: the equivalence
  of `memLp_residual_iff` for the profile `SelectedPrimary` of the construction of Theorem 1.1,
  with its own pressure and at viscosity one, without further premises. So this residual is in
  `L^(5/3)` of no such cylinder.

## Relations

* Adds the other half to `NavierStokes.ForceClass`, which has the bound from below
  (`NavierStokes.ForceClass.exists_region_residual_ge`) and the divergence of the moments
  (`NavierStokes.ForceClass.lintegral_force_eq_top`). `lintegral_residual_closedBall_eq_top` is
  that divergence on a cylinder, and `exists_region_residual_bounds` joins the two bounds.
* Uses `NavierStokes.StressComparison.exists_stress_sub_le` (the comparison (5.43) up to the
  edges of the annulus), `NavierStokes.BaseForce.norm_divergencePair_le_of_mem`,
  `NavierStokes.ForceClass.exists_error_le` and `NavierStokes.ForceClass.divergence_line`,
  `NavierStokes.AnnularSlowBase.residual_identity`,
  `NavierStokes.AnnularSlowBase.stressForce_core_germ` and
  `NavierStokes.AnnularSlowBase.stressForce_zero_right` (the stress force vanishes outside the
  active annulus), `NavierStokes.ScaleMoments.lintegral_lt_top_of_log_bound` (the count over
  the dyadic scales), `NavierStokes.ScaleMoments.memLp_iff_of_continuousOn` (Tonelli for a
  continuous field) and `NavierStokes.SelectedCycleResidualBounds.base_exterior_jetRate` (for
  `selected_farBounded`).
* Inside the module, `lintegral_residual_lt_top_iff` joins `lintegral_residual_lt_top` and
  `lintegral_residual_closedBall_eq_top`. `memLp_residual_iff` is
  `lintegral_residual_lt_top_iff` for a continuous field, and `not_memLp_residual` is
  `lintegral_residual_closedBall_eq_top` in the same way. `not_memLp_residual_five_thirds` is
  the case `p = 5/3` of `not_memLp_residual`. `lintegral_force_lt_top_iff` follows from
  `lintegral_residual_lt_top_iff`. `selected_lintegral_residual_lt_top_iff` and
  `selected_memLp_residual_iff` are the two equivalences for the profile of the construction,
  with `selected_farBounded`.
* Used later: `NavierStokes.Experiments.Circulation` uses `continuousOn_residual`.
* The tag `answers` names the questions of `Questions.NavierStokes`.

## What stays open

* These are statements about the base flow alone, with its own pressure `p_B`, at viscosity
  one, before the waves and the correction cycles are added. They are not statements about the
  flow of Theorem 1.1 or about its force, all of whose derivatives vanish at the singular point.
* The finiteness and the equivalence are for the cylinders `T < t < 1`, `‖x‖ ≤ ρ` with `T`
  close to `1` and `ρ` small. The numbers `T₀` and `ρ₀` come from an existence statement.
  Nothing is said about the finiteness of the integral over all of space or over earlier times.
  (The divergence for `p` at or above the threshold holds for every `T₀ < 1`, every radius and
  over all of space: `lintegral_residual_closedBall_eq_top`,
  `ForceClass.lintegral_residual_eq_top`.)
* The statements with `lintegral` in their names are for iterated lower integrals, first over
  space and then over time, and need no measurability. The statements with `MemLp` are for the
  Lebesgue measure of space-time restricted to a cylinder and for `p > 0`; they use that the
  residual is continuous before time one. `MemLp` asks for almost everywhere strong
  measurability and a finite `L^p` functional, which is a quasinorm for `p < 1`. There is no
  statement in terms of `MemLp` for a force that only equals `R` near the singular point.
* Only the value of the residual is bounded, not its derivatives. The constant is not
  evaluated. The bound is matched from below only on the region of
  `ForceClass.exists_region_residual_ge`, and only on a full true cone.
* The finiteness and the equivalence for a general profile have the premise `FarBounded`; the
  bounds inside the cone and the divergence do not. It is proved only for the profile of the
  construction (`selected_farBounded`).
* The divergence, and so the equivalence, has the premise of a full true cone. Without it only
  the bounds from above and the finiteness below the threshold are proved; whether the integral
  is finite at or above the threshold is then not decided here.
* For another pressure nothing is proved here. `NavierStokes.Experiments.Circulation` proves
  the divergence of the moments at and above the threshold for every pressure whose space
  slices are `C¹` near the singular point; for another pressure no bound from above is proved.
* The exponents are `p ≥ 0`. For `p < 0` the integrand is infinite where the residual vanishes.
* `lintegral_force_lt_top_iff` has as a premise that the force equals `R` near the singular
  point. No flow that keeps finitely many scales of waves is constructed here.

## Implementation notes

The comparison of the normalized stress with the leading stress is
`StressComparison.exists_stress_sub_le`, which also serves the bound from below; this file adds
the bound for the leading stress on the closed annulus, by compactness. `norm_stressForce_le` is
the companion of the private `norm_divergence_le` of `NavierStokes.ForceClass`, and the weighted
divergences are bounded by `BaseForce.norm_divergencePair_le_of_mem`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 3.3: the scale of the stress divergence; Theorem 4.6 (ii): the support of the leading
  stress; (4.29): the exact exterior; Proposition 5.5: the residual identity (5.41), the bound
  for `E_B` and the comparison (5.43).
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace NavierStokes.ForceThreshold

open ProblemStatement SlowBorelBase AnnularSlowBase CorrectionInitialization AxisymmetricFields
open BaseForce (divergencePair norm_divergencePair_le_of_mem)
open StressComparison (exists_stress_sub_le)
open ScaleMoments (dist_singular_lt eventually_mem_cylinder lintegral_lt_top_of_log_bound
  memLp_iff_of_continuousOn ofReal_five_thirds)
open ForceClass

/-! ### The stress force from above -/

/-- The stress force is bounded by the two weighted radial divergences of the stresses: each
horizontal component is the angular divergence times a factor of modulus at most one, and the
vertical component is minus the axial divergence. -/
private theorem norm_stressForce_le (theta axial : Chart → ℝ) (z : SpaceTime) :
    ‖BaseResidual.stressForce theta axial z‖ ≤
      3 * ‖(LeadingStress.radialDivergence 2 theta (profilePoint z.1 z.2),
        LeadingStress.radialDivergence 1 axial (profilePoint z.1 z.2))‖ := by
  have he : BaseResidual.stressForce theta axial z =
      AxisymmetricResidual.pack
        (z.2 1 / Real.sqrt (2 * radialEnergy z.2) *
          LeadingStress.radialDivergence 2 theta (profilePoint z.1 z.2))
        (-z.2 0 / Real.sqrt (2 * radialEnergy z.2) *
          LeadingStress.radialDivergence 2 theta (profilePoint z.1 z.2))
        (-LeadingStress.radialDivergence 1 axial (profilePoint z.1 z.2)) := rfl
  generalize LeadingStress.radialDivergence 2 theta (profilePoint z.1 z.2) = a at he ⊢
  generalize LeadingStress.radialDivergence 1 axial (profilePoint z.1 z.2) = b at he ⊢
  have hre : 2 * radialEnergy z.2 = z.2 0 ^ 2 + z.2 1 ^ 2 := by
    unfold radialEnergy
    ring
  have hfrac : ∀ y : ℝ, y ^ 2 ≤ z.2 0 ^ 2 + z.2 1 ^ 2 →
      |y / Real.sqrt (2 * radialEnergy z.2)| ≤ 1 := by
    intro y hy
    rcases (Real.sqrt_nonneg (2 * radialEnergy z.2)).eq_or_lt with h0 | hpos
    · rw [← h0, div_zero, abs_zero]
      exact zero_le_one
    · rw [abs_div, abs_of_pos hpos, div_le_one hpos]
      exact Real.abs_le_sqrt (by rw [hre]; exact hy)
  have h1 : |z.2 1 / Real.sqrt (2 * radialEnergy z.2)| ≤ 1 :=
    hfrac _ (by nlinarith [sq_nonneg (z.2 0)])
  have h0 : |-z.2 0 / Real.sqrt (2 * radialEnergy z.2)| ≤ 1 :=
    hfrac _ (by nlinarith [sq_nonneg (z.2 1)])
  have hab : |a| ≤ ‖(a, b)‖ := by
    rw [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs]
    exact le_max_left _ _
  have hbb : |b| ≤ ‖(a, b)‖ := by
    rw [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs]
    exact le_max_right _ _
  have h3 := norm_le_abs_add (BaseResidual.stressForce theta axial z)
  rw [he] at h3 ⊢
  simp only [AxisymmetricResidual.pack_zero, AxisymmetricResidual.pack_one,
    AxisymmetricResidual.pack_two, abs_mul, abs_neg] at h3
  have i1 := mul_le_mul_of_nonneg_right h1 (abs_nonneg a)
  have i0 := mul_le_mul_of_nonneg_right h0 (abs_nonneg a)
  linarith

section Base

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) {ld : ModulatedProfileAssembly.LoopData W}
  (v : ModulatedProfileAssembly.Witness ld)

/-- **The stress force, from above.** At a point `(t, x)` with `t < 1` the stress force of the
base flow is at most three times `q ^ (-(3/2 + h))` times the norm of the weighted radial
divergences of the normalized stress `T̂ (q, ·)` at `(X, η)`, where `q`, `X = r² / (2 q)` and
`η` are the similarity scale and the radial and axial similarity variables of the point.

Why it matters: with `ForceClass.stressForce_ge` the stress force is comparable to
`q ^ (-(3/2 + h))` times the weighted divergences of the normalized stress. A bound for these
divergences then gives the bound from above for the residual.
Proof idea: each horizontal component of the stress force is the angular divergence times a
factor of modulus at most one, and the vertical component is minus the axial divergence.
`ForceClass.divergence_line` writes both divergences in the similarity variables. -/
theorem stressForce_le (upper : ℝ) (B : ℕ) {t : ℝ} (ht : t < 1) (x : ℝ^3) :
    ‖AnnularSlowBase.stressForce H v upper B (t, x)‖ ≤
      3 * (PhysicalWaveSum.physicalQ F.data.h (t, x) ^ (-(3 / 2 + F.data.h)) *
        ‖divergencePair (radialEnergy x / PhysicalWaveSum.physicalQ F.data.h (t, x))
          (normalizedStress H v upper B (PhysicalWaveSum.physicalQ F.data.h (t, x),
            (radialEnergy x / PhysicalWaveSum.physicalQ F.data.h (t, x),
              SimilarityProfile.eta F.data.h (profilePoint t x))))
          (fderiv ℝ (normalizedStress H v upper B) (PhysicalWaveSum.physicalQ F.data.h (t, x),
            (radialEnergy x / PhysicalWaveSum.physicalQ F.data.h (t, x),
              SimilarityProfile.eta F.data.h (profilePoint t x))) (0, (1, 0)))‖) := by
  have hq : 0 < SimilarityCoordinates.coordinateQ (2 * F.data.h) (1 - t, x 2) :=
    lineQ_pos F.data.h_pos F.data.h_lt_half ht (x 2)
  have hle := norm_stressForce_le
    (baseStressTheta (scales H v upper B) F.data.h W.axis.normalization (coefficients H v))
    (baseStressAxial (scales H v upper B) F.data.h W.axis.normalization (coefficients H v))
    (t, x)
  have hmul : SimilarityCoordinates.coordinateQ (2 * F.data.h) (1 - t, x 2) *
      (radialEnergy x / SimilarityCoordinates.coordinateQ (2 * F.data.h) (1 - t, x 2)) =
      radialEnergy x := by
    field_simp
  have hpt : profilePoint t x =
      (t, (SimilarityCoordinates.coordinateQ (2 * F.data.h) (1 - t, x 2) *
        (radialEnergy x / SimilarityCoordinates.coordinateQ (2 * F.data.h) (1 - t, x 2)),
          x 2)) := by
    rw [hmul]
    rfl
  change ‖BaseResidual.stressForce _ _ (t, x)‖ ≤ _ at hle
  rw [show profilePoint ((t, x) : SpaceTime).1 ((t, x) : SpaceTime).2 = profilePoint t x from rfl,
    hpt, divergence_line H v upper B ht, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg hq.le _)] at hle
  exact hle

/-! ### The normalized stress is bounded up to the edges of the annulus -/

/-- **The normalized stress and its radial derivative are bounded.** There is `K ≥ 0` such that
for `0 < q ≤ 1`, `X_a ≤ X ≤ X_b` and `|η| ≤ 1` the normalized stress `T̂ (q, (X, η))` and its
derivative in `X` have norm at most `K`. A full true cone is not assumed.

Why it matters: it bounds the weighted divergences of the normalized stress on the whole closed
annulus, uniformly in `q`. `exists_stressForce_le` follows.
Proof idea: the stress and its derivative differ from the leading stress `T₀` and its
derivative by at most a constant (`StressComparison.exists_stress_sub_le`), and `T₀` is smooth
on the profile plane, so it is bounded with its derivative on the compact set
`[X_a, X_b] × [-1, 1]`. -/
theorem exists_stress_le (upper : ℝ) (B : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ w : Inner,
      w.1 ∈ Icc (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W) →
      w.2 ∈ Icc (-1 : ℝ) 1 →
      ‖normalizedStress H v upper B (q, w)‖ ≤ K ∧
      ‖fderiv ℝ (normalizedStress H v upper B) (q, w) (0, (1, 0))‖ ≤ K := by
  obtain ⟨K, hK, hcmp⟩ := exists_stress_sub_le H v upper B
  have hT := BaseResidual.stressPair_smooth (coefficients_smooth H v) 0
  have hcpt : IsCompact (Icc (NominalConeAssembly.activeLeft W)
      (NominalConeAssembly.activeRight W) ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hcpt.exists_bound_of_continuousOn hT.continuous.continuousOn
  obtain ⟨M₁, hM₁⟩ := hcpt.exists_bound_of_continuousOn
    ((hT.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
  refine ⟨K + max |M₀| |M₁|, add_nonneg hK ((abs_nonneg _).trans (le_max_left _ _)),
    fun q hq hq1 w hw hη ↦ ?_⟩
  obtain ⟨h0, h1⟩ := hcmp q hq hq1 w hw hη
  have hKq : K * q ^ F.data.h ≤ K :=
    mul_le_of_le_one_right hK (Real.rpow_le_one hq.le hq1 F.data.h_pos.le)
  have hm0 : ‖BaseResidual.stressPair (coefficients H v) 0 w‖ ≤ max |M₀| |M₁| :=
    (hM₀ w ⟨hw, hη⟩).trans ((le_abs_self _).trans (le_max_left _ _))
  have hm1 : ‖fderiv ℝ (BaseResidual.stressPair (coefficients H v) 0) w (1, 0)‖ ≤
      max |M₀| |M₁| :=
    (hM₁ w ⟨hw, hη⟩).trans ((le_abs_self _).trans (le_max_right _ _))
  exact ⟨(norm_le_insert' _ (BaseResidual.stressPair (coefficients H v) 0 w)).trans
      (by linarith),
    (norm_le_insert' _ (fderiv ℝ (BaseResidual.stressPair (coefficients H v) 0) w
      (1, 0))).trans (by linarith)⟩

/-- **The stress force of the base flow, from above.** There is `C ≥ 0` such that
`‖stress force‖ ≤ C q ^ (-(3/2 + h))` at every point `(t, x)` with `t < 1` and similarity scale
`q ≤ 1`. A full true cone is not assumed.

Why it matters: it is the bound from above for the leading part of the residual, with the
power of `q` of the bound from below of `NavierStokes.ForceClass`.
Proof idea: inside the active annulus `stressForce_le`, `exists_stress_le` and
`BaseForce.norm_divergencePair_le_of_mem` give the bound. Outside `X_a ≤ r² / (2 q) ≤ X_b` the
stress force vanishes (`AnnularSlowBase.stressForce_core_germ`,
`AnnularSlowBase.stressForce_zero_right`). -/
theorem exists_stressForce_le (upper : ℝ) (B : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, t < 1 → ∀ x : ℝ^3,
      PhysicalWaveSum.physicalQ F.data.h (t, x) ≤ 1 →
      ‖AnnularSlowBase.stressForce H v upper B (t, x)‖ ≤
        C * PhysicalWaveSum.physicalQ F.data.h (t, x) ^ (-(3 / 2 + F.data.h)) := by
  obtain ⟨K, hK, hb⟩ := exists_stress_le H v upper B
  have hC : 0 ≤ (Real.sqrt (2 * NominalConeAssembly.activeRight W) +
      2 / Real.sqrt (2 * NominalConeAssembly.activeLeft W)) * K :=
    mul_nonneg (add_nonneg (Real.sqrt_nonneg _)
      (div_nonneg zero_le_two (Real.sqrt_nonneg _))) hK
  refine ⟨3 * ((Real.sqrt (2 * NominalConeAssembly.activeRight W) +
      2 / Real.sqrt (2 * NominalConeAssembly.activeLeft W)) * K),
    mul_nonneg (by norm_num) hC, fun t ht x hq1 ↦ ?_⟩
  have hqpos : 0 < PhysicalWaveSum.physicalQ F.data.h (t, x) :=
    PhysicalWaveSum.physicalQ_pos F.data.h_pos F.data.h_lt_half (w := (t, x)) ht
  have hpow : 0 ≤ PhysicalWaveSum.physicalQ F.data.h (t, x) ^ (-(3 / 2 + F.data.h)) :=
    Real.rpow_nonneg hqpos.le _
  -- inside the active annulus the weighted divergences are bounded; outside it the stress
  -- force vanishes
  by_cases hX : radialEnergy x / PhysicalWaveSum.physicalQ F.data.h (t, x) ∈
      Icc (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W)
  · have hηlt : |SimilarityProfile.eta F.data.h (profilePoint t x)| < 1 :=
      SimilarityCoordinates.coordinateEta_abs_lt_one (a := 2 * F.data.h)
        (by linarith [F.data.h_pos]) (by linarith [F.data.h_lt_half]) (p := (1 - t, x 2))
        (sub_pos.2 ht)
    have hη : SimilarityProfile.eta F.data.h (profilePoint t x) ∈ Icc (-1 : ℝ) 1 :=
      ⟨(abs_lt.1 hηlt).1.le, (abs_lt.1 hηlt).2.le⟩
    obtain ⟨h0, h1⟩ := hb _ hqpos hq1 (_, _) hX hη
    calc ‖AnnularSlowBase.stressForce H v upper B (t, x)‖
        ≤ 3 * (PhysicalWaveSum.physicalQ F.data.h (t, x) ^ (-(3 / 2 + F.data.h)) *
            ((Real.sqrt (2 * NominalConeAssembly.activeRight W) +
              2 / Real.sqrt (2 * NominalConeAssembly.activeLeft W)) * K)) :=
          (stressForce_le H v upper B ht x).trans
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (norm_divergencePair_le_of_mem (NominalConeAssembly.activeLeft_pos W) hX h0 h1)
              hpow) (by norm_num))
      _ = 3 * ((Real.sqrt (2 * NominalConeAssembly.activeRight W) +
            2 / Real.sqrt (2 * NominalConeAssembly.activeLeft W)) * K) *
            PhysicalWaveSum.physicalQ F.data.h (t, x) ^ (-(3 / 2 + F.data.h)) := by ring
  · have h0 : AnnularSlowBase.stressForce H v upper B (t, x) = 0 := by
      rcases not_and_or.1 hX with h | h
      · exact (stressForce_core_germ H v upper B (z := (t, x)) ht (not_le.1 h)).self_of_nhds
      · exact stressForce_zero_right H v upper B (z := (t, x)) ht (not_le.1 h)
    rw [h0, norm_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hC) hpow

/-! ### The residual near the singular point -/

/-- The Navier–Stokes residual of the base flow `(u_B, p_B)` is bounded near the singular point
`(1, 0)`, before time one, at the points whose radial similarity variable `r² / (2 q)` exceeds
the right end `X_b` of the active annulus. There the stress force vanishes, so this is a
statement about the error of the residual identity (5.41) outside the cone `r² / (2 q) ≤ X_b`.
It holds for the profile of the construction (`selected_farBounded`). -/
def FarBounded (upper : ℝ) (B : ℕ) : Prop :=
  ∃ C : ℝ, ∀ᶠ z in GlobalBaseError.originPast,
    NominalConeAssembly.activeRight W < (cartesianChart F.data.h z).2.1 →
    ‖navierStokesResidual (AnnularSlowBase.velocity H v upper B)
      (AnnularSlowBase.pressure H v upper B) z.1 z.2‖ ≤ C

/-- **The residual of the base flow in the cone, from above.** For every base flow of the
family (every cone certificate and modulation) there are `C ≥ 0` and `ε > 0` such that at every
point `(t, x)` with `1 - ε < t < 1` and `‖x‖ < ε` the similarity scale is at most one, and the
Navier–Stokes residual `R` of the base flow `(u_B, p_B)` satisfies `‖R‖ ≤ C q ^ (-(3/2 + h))`
if `r² / (2 q) ≤ X_b`.

Why it matters: it is the bound from above with the power of `q` of the bound from below
(`ForceClass.exists_region_residual_ge`). With `FarBounded` it gives the finite moments
(`lintegral_residual_lt_top`).
Proof idea: the residual is the stress force plus the error (5.41). Near the singular point
`q ≤ 1`, the stress force is at most a constant times `q ^ (-(3/2 + h))`
(`exists_stressForce_le`), and the error is bounded where `r² / (2 q) ≤ X_b`
(`ForceClass.exists_error_le`). A bound for the error is at most itself times
`q ^ (-(3/2 + h))`, because `q ≤ 1`. -/
theorem exists_residual_le_cone (upper : ℝ) (B : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 1 - ε < t → t < 1 → ∀ x : ℝ^3, ‖x‖ < ε →
      PhysicalWaveSum.physicalQ F.data.h (t, x) ≤ 1 ∧
      (radialEnergy x / PhysicalWaveSum.physicalQ F.data.h (t, x) ≤
          NominalConeAssembly.activeRight W →
        ‖navierStokesResidual (AnnularSlowBase.velocity H v upper B)
          (AnnularSlowBase.pressure H v upper B) t x‖ ≤
          C * PhysicalWaveSum.physicalQ F.data.h (t, x) ^ (-(3 / 2 + F.data.h))) := by
  obtain ⟨Cs, hCs, hs⟩ := exists_stressForce_le H v upper B
  obtain ⟨Ce, hCe, q₁, hq₁, he⟩ := exists_error_le H v upper B 1
    (Xmax := NominalConeAssembly.activeRight W) (le_max_right _ _)
  have hq := GlobalBaseError.originPast_q_tendsto_zero F.data.h_pos F.data.h_lt_half
  have hev := hq.eventually (eventually_lt_nhds (lt_min hq₁ one_pos))
  rw [GlobalBaseError.originPast, eventually_nhdsWithin_iff] at hev
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨Cs + Ce, add_nonneg hCs hCe, min ε 1, lt_min hε one_pos, fun t ht1 ht x hx ↦ ?_⟩
  have hqlt : PhysicalWaveSum.physicalQ F.data.h (t, x) < min q₁ 1 :=
    hball (dist_singular_lt (by linarith [min_le_left ε 1]) ht (hx.trans_le (min_le_left _ _)))
      (show ((t, x) : SpaceTime) ∈ SpacetimeEndpoint.openPast 1 from ⟨ht, mem_univ _⟩)
  have hqpos : 0 < PhysicalWaveSum.physicalQ F.data.h (t, x) :=
    PhysicalWaveSum.physicalQ_pos F.data.h_pos F.data.h_lt_half (w := (t, x)) ht
  have hq1 : PhysicalWaveSum.physicalQ F.data.h (t, x) ≤ 1 :=
    (hqlt.trans_le (min_le_right _ _)).le
  refine ⟨hq1, fun hX ↦ ?_⟩
  have hone : 1 ≤ PhysicalWaveSum.physicalQ F.data.h (t, x) ^ (-(3 / 2 + F.data.h)) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hqpos hq1 (by linarith [F.data.h_pos])
  have herr : ‖AnnularSlowBase.error H v upper B (t, x)‖ ≤ Ce :=
    he t x ht (by linarith [min_le_right ε 1]) (hx.le.trans (min_le_right _ _))
      ⟨div_nonneg (radialEnergy_nonneg x) hqpos.le, hX⟩ (hqlt.trans_le (min_le_left _ _))
  have hres := residual_identity H v upper B (t, x)
  change navierStokesResidual (AnnularSlowBase.velocity H v upper B)
    (AnnularSlowBase.pressure H v upper B) t x = _ at hres
  rw [hres]
  calc ‖AnnularSlowBase.stressForce H v upper B (t, x) +
        AnnularSlowBase.error H v upper B (t, x)‖
      ≤ Cs * PhysicalWaveSum.physicalQ F.data.h (t, x) ^ (-(3 / 2 + F.data.h)) + Ce :=
        (norm_add_le _ _).trans (add_le_add (hs t ht x hq1) herr)
    _ ≤ (Cs + Ce) * PhysicalWaveSum.physicalQ F.data.h (t, x) ^ (-(3 / 2 + F.data.h)) := by
        nlinarith

/-- **The residual of the base flow on a region, from both sides.** On a full true cone there
are a radius `X₀` in the active annulus, `δ, η₀, c, ε > 0` and `C` such that at every point
`(t, x)` with `1 - ε < t < 1`, `‖x‖ < ε`, radial similarity variable `X = r² / (2 q)` within `δ`
of `X₀` and axial similarity variable `|η| ≤ η₀` the Navier–Stokes residual `R` of the base
flow `(u_B, p_B)` satisfies `c q ^ (-(3/2 + h)) ≤ ‖R‖ ≤ C q ^ (-(3/2 + h))`. The lower bound is
`exists_region_residual_ge`; only it needs the full true cone. The upper bound is
`exists_residual_le_cone`. For `t < 1` close to `1` the point of the plane `z = 0` at the
distance `√(2 X₀ (1 - t))` from the axis is such a point: there `q = 1 - t`, `X = X₀` and
`η = 0`.

Why it matters: on this region the residual of the base flow has the order `q ^ (-(3/2 + h))`
from both sides, so the exponent of neither bound can be improved.
Proof idea: the two bounds, on the points near the singular point at which both hold. -/
theorem exists_region_residual_bounds (hcone : LeadingStressWeights.FullTrueCone v)
    (upper : ℝ) (B : ℕ) :
    ∃ X₀ ∈ Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W),
      ∃ δ η₀ c C ε : ℝ, 0 < δ ∧ 0 < η₀ ∧ 0 < c ∧ 0 < ε ∧
        ∀ t : ℝ, 1 - ε < t → t < 1 → ∀ x : ℝ^3, ‖x‖ < ε →
        |radialEnergy x / PhysicalWaveSum.physicalQ F.data.h (t, x) - X₀| ≤ δ →
        |SimilarityProfile.eta F.data.h (profilePoint t x)| ≤ η₀ →
        c * PhysicalWaveSum.physicalQ F.data.h (t, x) ^ (-(3 / 2 + F.data.h)) ≤
          ‖navierStokesResidual (AnnularSlowBase.velocity H v upper B)
            (AnnularSlowBase.pressure H v upper B) t x‖ ∧
        ‖navierStokesResidual (AnnularSlowBase.velocity H v upper B)
          (AnnularSlowBase.pressure H v upper B) t x‖ ≤
          C * PhysicalWaveSum.physicalQ F.data.h (t, x) ^ (-(3 / 2 + F.data.h)) := by
  obtain ⟨X₀, hX₀, δ, η₀, q₀, c, hδ, -, hhi, hη₀, hq₀, hc, hge⟩ :=
    exists_region_residual_ge H v hcone upper B
  obtain ⟨C, -, ε₁, hε₁, hle⟩ := exists_residual_le_cone H v upper B
  have hq := GlobalBaseError.originPast_q_tendsto_zero F.data.h_pos F.data.h_lt_half
  have hev := hq.eventually (eventually_le_nhds hq₀)
  rw [GlobalBaseError.originPast, eventually_nhdsWithin_iff] at hev
  obtain ⟨ε₂, hε₂, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨X₀, hX₀, δ, η₀, c, C, min ε₁ ε₂, hδ, hη₀, hc, lt_min hε₁ hε₂,
    fun t ht1 ht x hx hX hη ↦ ⟨?_, ?_⟩⟩
  · exact hge t ht x (hball (dist_singular_lt (by linarith [min_le_right ε₁ ε₂]) ht
      (hx.trans_le (min_le_right _ _)))
      (show ((t, x) : SpaceTime) ∈ SpacetimeEndpoint.openPast 1 from ⟨ht, mem_univ _⟩)) hX hη
  · exact (hle t (by linarith [min_le_left ε₁ ε₂]) ht x (hx.trans_le (min_le_left _ _))).2
      (by linarith [(abs_le.1 hX).2])

/-! ### The moments of the residual -/

/-- **Below the threshold the `p`-th moment of the residual of the base flow is finite near
the singular point.** For every base flow of the family with `FarBounded` there are `T₀ < 1`
and `ρ₀ > 0` such that for every `p ≥ 0` with `p < (5/2 - h) / (3/2 + h)` the iterated lower
integral of the `p`-th power of the Navier–Stokes residual of the base flow `(u_B, p_B)`, over
the closed ball of radius `ρ₀` around the origin and then over the times `T₀ < t < 1`, is
finite. A full true cone is not assumed.

Why it matters: it is the half of the threshold that needs no full true cone: below the
exponent `(5/2 - h) / (3/2 + h)` the moments over a small cylinder are finite.
Proof idea: `ScaleMoments.lintegral_lt_top_of_log_bound` with the bound
`C q ^ (-(3/2 + h))` in the cone (`exists_residual_le_cone`) and the bound of `FarBounded`
beyond it. Its condition `p (3/2 + h) < 5/2 - h` is `p < (5/2 - h) / (3/2 + h)`. -/
theorem lintegral_residual_lt_top (upper : ℝ) (B : ℕ) (hfar : FarBounded H v upper B) :
    ∃ T₀ : ℝ, T₀ < 1 ∧ ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ p : ℝ, 0 ≤ p →
      p < (5 / 2 - F.data.h) / (3 / 2 + F.data.h) →
      ∫⁻ t in Ioo T₀ 1, ∫⁻ x in Metric.closedBall (0 : ℝ^3) ρ₀,
        ‖navierStokesResidual (AnnularSlowBase.velocity H v upper B)
          (AnnularSlowBase.pressure H v upper B) t x‖ₑ ^ p < ∞ := by
  obtain ⟨C, hC, ε, hε, hb⟩ := exists_residual_le_cone H v upper B
  obtain ⟨D, hout⟩ := hfar
  have hnear := eventually_mem_cylinder hε
  have hin : ∀ᶠ w in GlobalBaseError.originPast,
      radialEnergy w.2 / PhysicalWaveSum.physicalQ F.data.h w ≤
          NominalConeAssembly.activeRight W →
        ‖navierStokesResidual (AnnularSlowBase.velocity H v upper B)
          (AnnularSlowBase.pressure H v upper B) w.1 w.2‖ ≤
          C * PhysicalWaveSum.physicalQ F.data.h w ^ (-(3 / 2 + F.data.h)) *
            (1 + |Real.log (PhysicalWaveSum.physicalQ F.data.h w)|) ^ 0 := by
    filter_upwards [hnear] with w hw hX
    rw [pow_zero, mul_one]
    exact (hb w.1 hw.1 hw.2.1 w.2 hw.2.2).2 hX
  obtain ⟨T₀, hT₀, ρ₀, hρ₀, hfin⟩ := lintegral_lt_top_of_log_bound F.data.h_pos
    F.data.h_lt_half (LeadingStressWeights.activeRight_pos W).le hC
    (g := fun z : SpaceTime ↦ navierStokesResidual (AnnularSlowBase.velocity H v upper B)
      (AnnularSlowBase.pressure H v upper B) z.1 z.2) hin hout
  refine ⟨T₀, hT₀, ρ₀, hρ₀, fun p hp hlt ↦ hfin p hp ?_⟩
  rw [neg_neg]
  exact (lt_div_iff₀ (by linarith [F.data.h_pos])).1 hlt

/-- **At and above the threshold the `p`-th moment is infinite on every such region.** On a
full true cone, for `p ≥ (5/2 - h) / (3/2 + h)`, every `T₀ < 1` and every `ρ₀ > 0` the iterated
lower integral of the `p`-th power of the residual of the base flow, over the closed ball of
radius `ρ₀` and then over the times `T₀ < t < 1`, is infinite.

Why it matters: the divergence holds on every cylinder at the singular point, however small.
It is the other half of the equivalence `lintegral_residual_lt_top_iff`.
Proof idea: this is `lintegral_force_eq_top` for the neighbourhood `ℝ × closedBall 0 ρ₀` of the
singular point, with the residual itself as the force. -/
theorem lintegral_residual_closedBall_eq_top (hcone : LeadingStressWeights.FullTrueCone v)
    (upper : ℝ) (B : ℕ) {p : ℝ} (hp : (5 / 2 - F.data.h) / (3 / 2 + F.data.h) ≤ p) {T₀ : ℝ}
    (hT₀ : T₀ < 1) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∫⁻ t in Ioo T₀ 1, ∫⁻ x in Metric.closedBall (0 : ℝ^3) ρ₀,
      ‖navierStokesResidual (AnnularSlowBase.velocity H v upper B)
        (AnnularSlowBase.pressure H v upper B) t x‖ₑ ^ p = ∞ := by
  have h := lintegral_force_eq_top H v hcone upper B
    (f := fun z : SpaceTime ↦ navierStokesResidual (AnnularSlowBase.velocity H v upper B)
      (AnnularSlowBase.pressure H v upper B) z.1 z.2)
    (U := (univ : Set ℝ) ×ˢ Metric.closedBall (0 : ℝ^3) ρ₀)
    (prod_mem_nhds univ_mem (Metric.closedBall_mem_nhds 0 hρ₀)) (fun z _ _ ↦ rfl) hp hT₀
  have hset : ∀ t : ℝ, {x : ℝ^3 | ((t, x) : SpaceTime) ∈
      (univ : Set ℝ) ×ˢ Metric.closedBall (0 : ℝ^3) ρ₀} = Metric.closedBall (0 : ℝ^3) ρ₀ :=
    fun t ↦ by
      ext x
      simp
  simp_rw [hset] at h
  exact h

/-- **The moments of the residual of the base flow alone.** On a full true cone, with
`FarBounded`, there are `T₀ < 1` and `ρ₀ > 0` such that for all `T₀ ≤ T < 1`, `0 < ρ ≤ ρ₀` and
`p ≥ 0`: the iterated lower integral of the `p`-th power of the Navier–Stokes residual of the
base flow `(u_B, p_B)`, over the closed ball of radius `ρ` around the origin and then over the
times `T < t < 1`, is finite if and only if `p < (5/2 - h) / (3/2 + h)`. The base flow is taken
alone, with its own pressure and at viscosity one.

Why it matters: it gives the threshold of the local moments of the residual:
`(5/2 - h) / (3/2 + h)`, which is below `5/3` for `h > 0`.
Proof idea: below the threshold `lintegral_residual_lt_top` gives the finiteness on the larger
cylinder, and the integral over a smaller cylinder is smaller. At and above the threshold
`lintegral_residual_closedBall_eq_top` gives the divergence. -/
theorem lintegral_residual_lt_top_iff (hcone : LeadingStressWeights.FullTrueCone v)
    (upper : ℝ) (B : ℕ) (hfar : FarBounded H v upper B) :
    ∃ T₀ : ℝ, T₀ < 1 ∧ ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ T : ℝ, T₀ ≤ T → T < 1 → ∀ ρ : ℝ, 0 < ρ →
      ρ ≤ ρ₀ → ∀ p : ℝ, 0 ≤ p →
      (∫⁻ t in Ioo T 1, ∫⁻ x in Metric.closedBall (0 : ℝ^3) ρ,
        ‖navierStokesResidual (AnnularSlowBase.velocity H v upper B)
          (AnnularSlowBase.pressure H v upper B) t x‖ₑ ^ p < ∞ ↔
        p < (5 / 2 - F.data.h) / (3 / 2 + F.data.h)) := by
  obtain ⟨T₀, hT₀, ρ₀, hρ₀, hfin⟩ := lintegral_residual_lt_top H v upper B hfar
  refine ⟨T₀, hT₀, ρ₀, hρ₀, fun T hT hT1 ρ hρ hρle p hp ↦ ⟨fun hlt ↦ ?_, fun hlt ↦ ?_⟩⟩
  · by_contra hge
    rw [lintegral_residual_closedBall_eq_top H v hcone upper B (not_lt.1 hge) hT1 hρ] at hlt
    exact lt_irrefl _ hlt
  · refine lt_of_le_of_lt ?_ (hfin p hp hlt)
    exact (lintegral_mono fun t ↦
      lintegral_mono_set (Metric.closedBall_subset_closedBall hρle)).trans
        (lintegral_mono_set (Ioo_subset_Ioo hT le_rfl))

/-- **The moments of a force that sustains the base flow near the singular point.** Let a
force `f` equal the Navier–Stokes residual of the base flow `(u_B, p_B)` at the points with
`t < 1` of a neighbourhood `U` of the singular point `(1, 0)`. On a full true cone, with
`FarBounded`, there are `T₀ < 1` and `ρ₀ > 0` such that for all `T₀ ≤ T < 1`, `0 < ρ ≤ ρ₀` and
`p ≥ 0` the iterated lower integral of `‖f‖ ^ p`, over the closed ball of radius `ρ` around the
origin and then over the times `T < t < 1`, is finite if and only if
`p < (5/2 - h) / (3/2 + h)`. The pressure is that of the base flow; viscosity one.

Why it matters: the threshold belongs to every force that sustains the base flow near the
singular point before time one, whatever the force is elsewhere.
Proof idea: on a small cylinder inside `U` the force equals the residual at the times `t < 1`,
so the two iterated integrals are equal, and `lintegral_residual_lt_top_iff` applies. -/
theorem lintegral_force_lt_top_iff (hcone : LeadingStressWeights.FullTrueCone v) (upper : ℝ)
    (B : ℕ) (hfar : FarBounded H v upper B) {f : VelocityField} {U : Set SpaceTime}
    (hU : U ∈ 𝓝 ((1 : ℝ), (0 : ℝ^3)))
    (hf : ∀ z ∈ U, z.1 < 1 → navierStokesResidual (AnnularSlowBase.velocity H v upper B)
      (AnnularSlowBase.pressure H v upper B) z.1 z.2 = f z) :
    ∃ T₀ : ℝ, T₀ < 1 ∧ ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ T : ℝ, T₀ ≤ T → T < 1 → ∀ ρ : ℝ, 0 < ρ →
      ρ ≤ ρ₀ → ∀ p : ℝ, 0 ≤ p →
      (∫⁻ t in Ioo T 1, ∫⁻ x in Metric.closedBall (0 : ℝ^3) ρ, ‖f (t, x)‖ₑ ^ p < ∞ ↔
        p < (5 / 2 - F.data.h) / (3 / 2 + F.data.h)) := by
  obtain ⟨T₁, hT₁, ρ₁, hρ₁, hiff⟩ := lintegral_residual_lt_top_iff H v hcone upper B hfar
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  refine ⟨max T₁ (1 - ε), max_lt hT₁ (by linarith), min ρ₁ (ε / 2),
    lt_min hρ₁ (by positivity), fun T hT hT1 ρ hρ hρle p hp ↦ ?_⟩
  have hcongr : ∫⁻ t in Ioo T 1, ∫⁻ x in Metric.closedBall (0 : ℝ^3) ρ, ‖f (t, x)‖ₑ ^ p =
      ∫⁻ t in Ioo T 1, ∫⁻ x in Metric.closedBall (0 : ℝ^3) ρ,
        ‖navierStokesResidual (AnnularSlowBase.velocity H v upper B)
          (AnnularSlowBase.pressure H v upper B) t x‖ₑ ^ p := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦
      setLIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun x hx ↦ ?_
    have hmem : ((t, x) : SpaceTime) ∈ U := by
      have h3 : ‖x‖ ≤ ρ := mem_closedBall_zero_iff.1 hx
      exact hball (Metric.mem_ball.2 (dist_singular_lt
        (by linarith [(le_max_right T₁ (1 - ε)).trans hT, ht.1]) ht.2
        (by linarith [hρle.trans (min_le_right ρ₁ (ε / 2))])))
    rw [← hf (t, x) hmem ht.2]
  rw [hcongr]
  exact hiff T ((le_max_left _ _).trans hT) hT1 ρ hρ (hρle.trans (min_le_left _ _)) p hp

/-! ### The Lebesgue classes of the residual -/

/-- **The residual of the base flow is continuous before time one**, jointly in `(t, x)`: the
base velocity and pressure are smooth there.

Why it matters: for a field that is continuous on a cylinder the finiteness of the iterated
integral is membership in `L^p` for the Lebesgue measure of space-time
(`ScaleMoments.memLp_iff_of_continuousOn`). So the statements on iterated integrals become
statements with `MemLp`. `NavierStokes.Experiments.Circulation` also uses the continuity.
Proof idea: the base velocity and the base pressure are smooth on the open set `t < 1`, so the
residual is smooth there (`ResidualRegularity.contDiffOn_residual`). -/
theorem continuousOn_residual (upper : ℝ) (B : ℕ) :
    ContinuousOn (fun z : SpaceTime ↦ navierStokesResidual (AnnularSlowBase.velocity H v upper B)
      (AnnularSlowBase.pressure H v upper B) z.1 z.2) (Iio (1 : ℝ) ×ˢ (univ : Set ℝ^3)) :=
  (ResidualRegularity.contDiffOn_residual BaseResidual.past_isOpen
    (AnnularSlowBase.velocity_smooth H v upper B)
    (AnnularSlowBase.pressure_smooth H v upper B)).continuousOn

/-- **At and above the threshold the residual of the base flow is not in `L^p` of any cylinder
at the singular point.** On a full true cone, for `p ≥ (5/2 - h) / (3/2 + h)`, every
`T < 1` and every `ρ > 0` the Navier–Stokes residual of the base flow `(u_B, p_B)` is not in
`L^p` of the cylinder `T < t < 1`, `‖x‖ ≤ ρ` for the Lebesgue measure of space-time. The
residual is continuous on the cylinder, so this is the divergence of the integral of `‖R‖ ^ p`,
not a failure of measurability.

Why it matters: it is the divergence in the usual Lebesgue classes of space-time, on every
cylinder at the singular point and with no premise beyond the full true cone.
Proof idea: `lintegral_residual_closedBall_eq_top` with
`ScaleMoments.memLp_iff_of_continuousOn`. -/
theorem not_memLp_residual (hcone : LeadingStressWeights.FullTrueCone v) (upper : ℝ) (B : ℕ)
    {p : ℝ} (hp : (5 / 2 - F.data.h) / (3 / 2 + F.data.h) ≤ p) {T : ℝ} (hT : T < 1) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ¬ MemLp (fun z : SpaceTime ↦ navierStokesResidual (AnnularSlowBase.velocity H v upper B)
        (AnnularSlowBase.pressure H v upper B) z.1 z.2) (ENNReal.ofReal p)
        (volume.restrict (Ioo T 1 ×ˢ Metric.closedBall (0 : ℝ^3) ρ)) := by
  have hpos : 0 < p := lt_of_lt_of_le
    (div_pos (by linarith [F.data.h_lt_half]) (by linarith [F.data.h_pos])) hp
  rw [memLp_iff_of_continuousOn measurableSet_Ioo measurableSet_closedBall
    ((continuousOn_residual H v upper B).mono (prod_mono Ioo_subset_Iio_self (subset_univ _)))
    hpos, lintegral_residual_closedBall_eq_top H v hcone upper B hp hT hρ]
  exact lt_irrefl _

/-- **The residual of the base flow is not in `L^(5/3)` of any cylinder at the singular
point.** On a full true cone, for every `T < 1` and every `ρ > 0`. The exponent `5/3` is the
one for which the `L^p` norm of a force over space-time is invariant under the scaling of the
equations; the threshold `(5/2 - h) / (3/2 + h)` is below it.

Why it matters: the force that the base flow alone needs with its own pressure is not in the
scale-invariant Lebesgue class of a force, on any cylinder at the singular point.
Proof idea: `not_memLp_residual` at `p = 5/3`, which is above the threshold because `h > 0`. -/
theorem not_memLp_residual_five_thirds (hcone : LeadingStressWeights.FullTrueCone v)
    (upper : ℝ) (B : ℕ) {T : ℝ} (hT : T < 1) {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ MemLp (fun z : SpaceTime ↦ navierStokesResidual (AnnularSlowBase.velocity H v upper B)
        (AnnularSlowBase.pressure H v upper B) z.1 z.2) (5 / 3 : ℝ≥0∞)
        (volume.restrict (Ioo T 1 ×ˢ Metric.closedBall (0 : ℝ^3) ρ)) := by
  have hden : 0 < 3 / 2 + F.data.h := by linarith [F.data.h_pos]
  exact ofReal_five_thirds ▸ not_memLp_residual H v hcone upper B
    ((div_le_iff₀ hden).2 (by linarith [F.data.h_pos])) hT hρ

/-- **The Lebesgue classes of the residual of the base flow alone.** On a full true cone, with
`FarBounded`, there are `T₀ < 1` and `ρ₀ > 0` such that for all `T₀ ≤ T < 1`, `0 < ρ ≤ ρ₀` and
`p > 0`: the Navier–Stokes residual of the base flow `(u_B, p_B)` is in `L^p` of the cylinder
`T < t < 1`, `‖x‖ ≤ ρ`, for the Lebesgue measure of space-time, if and only if
`p < (5/2 - h) / (3/2 + h)`. The base flow is taken alone, with its own pressure and at
viscosity one.

Why it matters: it is the threshold in the usual Lebesgue classes: on small cylinders at the
singular point the residual is in `L^p` exactly below `(5/2 - h) / (3/2 + h)`.
Proof idea: `lintegral_residual_lt_top_iff` with `ScaleMoments.memLp_iff_of_continuousOn`; the
residual is continuous on the cylinder (`continuousOn_residual`). -/
theorem memLp_residual_iff (hcone : LeadingStressWeights.FullTrueCone v)
    (upper : ℝ) (B : ℕ) (hfar : FarBounded H v upper B) :
    ∃ T₀ : ℝ, T₀ < 1 ∧ ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ T : ℝ, T₀ ≤ T → T < 1 → ∀ ρ : ℝ, 0 < ρ →
      ρ ≤ ρ₀ → ∀ p : ℝ, 0 < p →
      (MemLp (fun z : SpaceTime ↦ navierStokesResidual (AnnularSlowBase.velocity H v upper B)
          (AnnularSlowBase.pressure H v upper B) z.1 z.2) (ENNReal.ofReal p)
          (volume.restrict (Ioo T 1 ×ˢ Metric.closedBall (0 : ℝ^3) ρ)) ↔
        p < (5 / 2 - F.data.h) / (3 / 2 + F.data.h)) := by
  obtain ⟨T₀, hT₀, ρ₀, hρ₀, hiff⟩ := lintegral_residual_lt_top_iff H v hcone upper B hfar
  refine ⟨T₀, hT₀, ρ₀, hρ₀, fun T hT hT1 ρ hρ hρle p hp ↦ ?_⟩
  rw [memLp_iff_of_continuousOn measurableSet_Ioo measurableSet_closedBall
    ((continuousOn_residual H v upper B).mono (prod_mono Ioo_subset_Iio_self (subset_univ _)))
    hp]
  exact hiff T hT hT1 ρ hρ hρle p hp.le

end Base

/-! ### The profile of the construction -/

/-- **The far region for the profile of the construction.** For the profile `SelectedPrimary`
of the construction of Theorem 1.1, with `upper = SelectedPrimary.upper` and every `B`, the
residual of the base flow is bounded near the singular point outside the cone
`r² / (2 q) ≤ X_b`.

Why it matters: it removes the premise `FarBounded` for the profile of the construction, so the
two equivalences hold for it without a premise.
Proof idea: `SelectedCycleResidualBounds.base_exterior_jetRate` at order zero bounds the
residual of the base flow near the singular point outside the active cone. -/
theorem selected_farBounded (B : ℕ) :
    FarBounded SelectedPrimary.certificate SelectedPrimary.modulation SelectedPrimary.upper B := by
  obtain ⟨C, -, hb⟩ := SelectedCycleResidualBounds.base_exterior_jetRate B 0 0
  rw [eventually_inf_principal] at hb
  refine ⟨C, ?_⟩
  filter_upwards [hb] with z hz hX
  have h := hz fun hmem : z ∈ SelectedPolarCoverage.active ↦ absurd hmem.2 (not_le.2 hX)
  have h' : ‖PhysicalResidualJetBounds.residual
      (AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
        SelectedPrimary.upper B)
      (AnnularSlowBase.pressure SelectedPrimary.certificate SelectedPrimary.modulation
        SelectedPrimary.upper B) z‖ ≤ C := by
    simpa only [norm_iteratedFDeriv_zero, Real.rpow_zero, mul_one] using h
  exact h'

/-- **The moments of the residual of the base flow of the construction.**
`lintegral_residual_lt_top_iff` for the profile `SelectedPrimary` of the construction of
Theorem 1.1, with `upper = SelectedPrimary.upper` and every `B`: there are `T₀ < 1` and
`ρ₀ > 0` such that for all `T₀ ≤ T < 1`, `0 < ρ ≤ ρ₀` and `p ≥ 0` the iterated lower integral of
the `p`-th power of the Navier–Stokes residual of the base flow alone, with its pressure and at
viscosity one, over the closed ball of radius `ρ` and then over the times `T < t < 1`, is
finite if and only if `p < (5/2 - h) / (3/2 + h)`. This is not a statement about the flow of
Theorem 1.1 or about its force.

Why it matters: for the base flow of the construction the threshold of the moments holds with
no premise.
Proof idea: `lintegral_residual_lt_top_iff` with the full true cone of the profile
(`SelectedPrimary.profile.fullTrueCone`) and `selected_farBounded`. -/
theorem selected_lintegral_residual_lt_top_iff (B : ℕ) :
    ∃ T₀ : ℝ, T₀ < 1 ∧ ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ T : ℝ, T₀ ≤ T → T < 1 → ∀ ρ : ℝ, 0 < ρ →
      ρ ≤ ρ₀ → ∀ p : ℝ, 0 ≤ p →
      (∫⁻ t in Ioo T 1, ∫⁻ x in Metric.closedBall (0 : ℝ^3) ρ,
        ‖navierStokesResidual
          (AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
            SelectedPrimary.upper B)
          (AnnularSlowBase.pressure SelectedPrimary.certificate SelectedPrimary.modulation
            SelectedPrimary.upper B) t x‖ₑ ^ p < ∞ ↔
        p < (5 / 2 - SelectedPrimary.h) / (3 / 2 + SelectedPrimary.h)) :=
  lintegral_residual_lt_top_iff SelectedPrimary.certificate SelectedPrimary.modulation
    SelectedPrimary.profile.fullTrueCone SelectedPrimary.upper B (selected_farBounded B)

/-- **The Lebesgue classes of the residual of the base flow of the construction.**
`memLp_residual_iff` for the profile `SelectedPrimary` of the construction of Theorem 1.1, with
`upper = SelectedPrimary.upper` and every `B`: there are `T₀ < 1` and `ρ₀ > 0` such that for all
`T₀ ≤ T < 1`, `0 < ρ ≤ ρ₀` and `p > 0` the Navier–Stokes residual of the base flow alone, with
its pressure and at viscosity one, is in `L^p` of the cylinder `T < t < 1`, `‖x‖ ≤ ρ` if and
only if `p < (5/2 - h) / (3/2 + h)`. This is not a statement about the flow of Theorem 1.1 or
about its force.

The statement is for the profile of the construction and for the pressure of the base flow.
For another pressure with `C¹` space slices near the singular point only the divergence of the
moments at and above the threshold is proved (`NavierStokes.Experiments.Circulation`).

Why it matters: the force that the base flow of the construction needs by itself, without the
waves and the corrections, is in `L^p` near the singular point exactly for
`p < (5/2 - h) / (3/2 + h)`. This number is below `5/3`, the exponent of the Lebesgue norm of a
force that is invariant under the scaling of the equations. So that force is in `L^(5/3)` of no
cylinder at the singular point (`not_memLp_residual_five_thirds`).
Proof idea: `memLp_residual_iff` with the full true cone of the profile
(`SelectedPrimary.profile.fullTrueCone`) and `selected_farBounded`. -/
@[answers force truncation : construction]
theorem selected_memLp_residual_iff (B : ℕ) :
    ∃ T₀ : ℝ, T₀ < 1 ∧ ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ T : ℝ, T₀ ≤ T → T < 1 → ∀ ρ : ℝ, 0 < ρ →
      ρ ≤ ρ₀ → ∀ p : ℝ, 0 < p →
      (MemLp (fun z : SpaceTime ↦ navierStokesResidual
          (AnnularSlowBase.velocity SelectedPrimary.certificate SelectedPrimary.modulation
            SelectedPrimary.upper B)
          (AnnularSlowBase.pressure SelectedPrimary.certificate SelectedPrimary.modulation
            SelectedPrimary.upper B) z.1 z.2) (ENNReal.ofReal p)
          (volume.restrict (Ioo T 1 ×ˢ Metric.closedBall (0 : ℝ^3) ρ)) ↔
        p < (5 / 2 - SelectedPrimary.h) / (3 / 2 + SelectedPrimary.h)) :=
  memLp_residual_iff SelectedPrimary.certificate SelectedPrimary.modulation
    SelectedPrimary.profile.fullTrueCone SelectedPrimary.upper B (selected_farBounded B)

end NavierStokes.ForceThreshold
