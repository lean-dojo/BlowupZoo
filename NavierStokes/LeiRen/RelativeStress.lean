/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Base
import NavierStokes.Base.Bounds.ChartJets
import NavierStokes.Iteration.Correction.Initialization.CommonWindow
import Questions.NavierStokes

/-!
# The complete stress of the base flow relative to the leading stress

## Motivation

How large is the complete stress of the base flow relative to its leading term, up to the edges
of the active annulus, where the leading term vanishes? The base flow of the default library
(`NavierStokes/Base.lean`, Proposition 5.5 of the paper formalized there) has a normalized
stress `T̂ (q, w)`, `w = (X, η)` (`NavierStokes.AnnularSlowBase.normalizedStress`), called the
complete stress below. It is the sum over the orders `j` of the expansion in `q ^ (2 h)` of the
stress coefficients; the term of order `j ≥ 1` carries the factor `χ (a_j q) q ^ (2 h j)`, with
the cutoff `χ` and the cutoff scales `a_j`. Its term of order zero is the order-zero coefficient
stress `BaseResidual.stressPair (coefficients H v) 0 w`. For `X ≥ 0`, `|η| ≤ 1` this is the
leading stress `T₀ w` (`NavierStokes.AnnularSlowBase.leadingStress`,
`NavierStokes.AnnularSlowBase.leading_stress_eq`). In the band `X ≥ 0`, `|η| ≤ 1` the leading
stress vanishes outside the annulus `X_a < X < X_b`, and on a full true cone it does not vanish
inside.

The default library compares the two stresses with weights: for `0 < q ≤ 1` the difference of
`T̂` and the order-zero coefficient stress is at most `D q ^ h ζ δ ^ (-N)` on the annulus, with
the flat edge weight `ζ`, the edge distance `δ` and an exponent `N` that is not known
(`NavierStokes.AnnularSlowBase.weighted_jets` at order zero). On a full true cone its lower bound
for `‖T₀‖` is a multiple of `ζ` (`NavierStokes.AnnularSlowBase.leading_lowerBound`). These two
bounds do not control the relative error `‖T̂ - T₀‖ / ‖T₀‖` near the edges. This module proves
the relative bound uniformly up to both edges: on a full true cone there is `C` such that
`‖T̂ (q, w) - T₀ w‖ ≤ C q ^ (2 h) ‖T₀ w‖` for every `q > 0` and every point `w` of the annulus
`X_a < X < X_b`, `|η| ≤ 1`; in particular the bound holds with `q ^ h` for `0 < q ≤ 1`.

The module belongs to question `perturbation` (Hou's first question, thought experiment
`perturb`). The waves of the default library match the leading stress, and the complete stress
is the leading stress changed by the terms of higher order of the base flow. The relative bound
says that this change is small against the leading stress itself, uniformly on the annulus, so
for small `q` the complete stress keeps the size of the leading stress and does not vanish. It
is a statement about the base flow alone, not about a perturbed flow.

## The idea

The annulus is cut into three regions. Near the inner edge every term of positive order of the
stress vanishes, so the two stresses agree. Near the outer edge only the term of order one
remains, and it carries the same flat factor as the leading stress; what is left of the leading
stress after this factor is bounded below, and what is left of the term of order one is
bounded. In between, the leading stress is continuous and does not vanish on a compact
rectangle, so it is bounded below there, while the difference of the two stresses is at most a
constant times `q ^ (2 h)`.

In Lean: on the inner collar every stress coefficient of positive order vanishes. Past the
radius `FirstOrderBaseEdge.terminalInner W` the coefficients of order two and more vanish, and
the coefficient of order one is purely angular with the flat factor of the leading stress; the
angular component of the factor `B₀` of the leading stress is positive at the edge, so by
continuity and compactness it is bounded below on a collar, where `B₁` is bounded. In between,
`T₀` is continuous and does not vanish on a compact rectangle, so it is bounded below there, and
`T̂ - T₀` is at most `K q ^ (2 h)` because the cutoff scales are admissible for the stress pairs
(`scales_admissible_stress`, `NavierStokes.BaseChartJets.normalized_correction_bound`). The full
true cone is used only through `LeadingStressWeights.stress_ne_zero`: the leading stress does
not vanish in the open annulus. For `q > 1` every term of positive order vanishes and the
difference is zero (`NavierStokes.BaseChartJets.correction_blownJet_eq_zero`), so the content is
in `q ≤ 1`.

## Main results

Notation: `h = F.data.h`, `X_a = NominalConeAssembly.activeLeft W`,
`X_b = NominalConeAssembly.activeRight W`, the annulus is `AnnularSlowBase.annulus W`, and the
profile rectangle is `0 ≤ X ≤ X_max`, `|η| ≤ 1` with
`X_max = AnnularSlowBase.boxRadius W upper ≥ X_b`. All norms of stress pairs are the sup norm of
`ℝ × ℝ`. Where a statement is about the order-zero coefficient stress, the list below still
writes `T₀`; the two agree for `X ≥ 0`, `|η| ≤ 1`.

The statements marked **family** are for every base flow of the family of
`NavierStokes.AnnularSlowBase`: every cone certificate `H`, every finite modulation `v`, every
`upper` and every `B`. A hypothesis `hcone` is the full true cone of `v`
(`NavierStokes.LeadingStressWeights.FullTrueCone`). The statements marked **construction** are
for the selected profile.

* **definition** `NavierStokes.LeiRen.RelativeStress.outerDistance`: `outerDistance W w` is the
  logarithmic distance `x = log X_b - log X` of the point `w = (X, η)` to the outer edge; for
  `X > 0` it is `log (X_b / X)`. `NavierStokes.LeiRen.RelativeStress.outerFlat`: `outerFlat W w`
  is the flat factor `E(x)` at this distance, with `E(x) = e^{-4/x²} / x³` for `x > 0` and
  `E(x) = 0` for `x ≤ 0`. All formulas below use this function `E`.
* **definition** `NavierStokes.LeiRen.RelativeStress.leadingFactor`: `leadingFactor W w` is the
  factor `B₀` of the leading stress at the outer edge, a pair whose first component is the
  angular one. The underlying factor is smooth in `(η, x)`; as a function of `w = (X, η)` it is
  smooth where `X > 0`. `NavierStokes.LeiRen.RelativeStress.firstFactor`: `firstFactor W w` is
  the factor `B₁` of the angular stress of order one at the outer edge, smooth in the same
  sense.
* **family** `NavierStokes.LeiRen.RelativeStress.normalizedStress_eq_leading`: the inner collar.
  For every `q` and every point with `X ≤ EntranceAlignedBase.zeroEnd W H ld.modulation.left`
  the complete stress equals its term of order zero (`normalizedStress_eq_coefficient`), so
  `T̂ (q, w) = T₀ w` there for `0 ≤ X`, `|η| ≤ 1`. This radius is larger than `X_a`
  (`activeLeft_lt_zeroEnd`).
* **family** `NavierStokes.LeiRen.RelativeStress.exists_coefficient_sub_le`: the profile
  rectangle. `‖T̂ (q, w) - T₀ w‖ ≤ K q ^ (2 h)` for every `q > 0` and every point of the profile
  rectangle, with no weight.
* **family** `NavierStokes.LeiRen.RelativeStress.exists_middle_sub_le`: the relative bound with
  the rate `q ^ (2 h)`, for every `q > 0`, on every rectangle `X₁ ≤ X ≤ X₂`, `|η| ≤ 1` with
  `0 < X₁` and `X₂ ≤ X_max` on which `T₀` does not vanish (if it is not empty, such a rectangle
  lies in the open annulus).
* **family** `NavierStokes.LeiRen.RelativeStress.exists_inner_sub_le` (with `hcone`): the same
  relative bound for `0 ≤ X ≤ X₂`, for every `X₂ < X_b`.
* **family** `NavierStokes.LeiRen.RelativeStress.exists_outer_collar`,
  `NavierStokes.LeiRen.RelativeStress.exists_outer_sub_le`: the outer collar. For every `q` and
  every point with `X` past `FirstOrderBaseEdge.terminalInner W` and `|η| ≤ 1`,
  `normalizedStress_sub_eq_flat_smul` gives `T̂ - T₀ = E(x) (μ B₁, 0)` with
  `μ = χ (a₁ q) q ^ (2 h)`. If moreover `x < LeadingStressWeights.outerWidth v`, then
  `leadingStress_eq_flat_smul` gives `T₀ = E(x) B₀`, so that `T̂ = E(x) (B₀ + (μ B₁, 0))`.
  `exists_outer_collar`: on a collar `X₂ ≤ X < X_b` these conditions hold, the angular component
  of `B₀` is at least `b > 0`, so `b ≤ ‖B₀‖`, and `|B₁| ≤ M`. `exists_outer_sub_le`: there are a
  collar `X₂ ≤ X < X_b` and `C ≥ 0`, the same for every `upper` and every `B`, with
  `‖T̂ (q, w) - T₀ w‖ ≤ C q ^ (2 h) ‖T₀ w‖` for every `q > 0` (the proof takes the collar of
  `exists_outer_collar` and `C = M / b`). No `hcone` is needed.
* **family** `NavierStokes.LeiRen.RelativeStress.exists_relative_sub_le` (with `hcone`): the
  whole annulus. There is `C ≥ 0` with `‖T̂ (q, w) - T₀ w‖ ≤ C q ^ (2 h) ‖T₀ w‖` for every
  `q > 0` and `w` in the annulus. One constant serves the whole open annulus, although `T₀`
  vanishes at the edges. `C` is existential and may depend on the profile, `upper` and `B`.
* **family** `NavierStokes.LeiRen.RelativeStress.exists_relative_sub_le_of_le_one` (with
  `hcone`): the same with `q ^ h`, for `0 < q ≤ 1`.
* **family** `NavierStokes.LeiRen.RelativeStress.exists_norm_bounds` (with `hcone`): for every
  `q > 0` the norm of `T̂ (q, w)` lies between `(1 - C q ^ (2 h)) ‖T₀ w‖` and
  `(1 + C q ^ (2 h)) ‖T₀ w‖`, and `T̂ (q, w) ≠ 0` if `C q ^ (2 h) < 1`.
* **family** `NavierStokes.LeiRen.RelativeStress.exists_ne_zero` (with `hcone`): there is `q₀`
  in `(0, 1]` such that `‖T₀ w‖ / 2 ≤ ‖T̂ (q, w)‖` and `T̂ (q, w) ≠ 0` for `0 < q ≤ q₀` and `w`
  in the annulus.
* **construction** `NavierStokes.LeiRen.RelativeStress.selected_exists_relative_sub_le`,
  `NavierStokes.LeiRen.RelativeStress.selected_exists_relative_sub_le_of_le_one`,
  `NavierStokes.LeiRen.RelativeStress.selected_exists_ne_zero`: these statements for the profile
  `SelectedPrimary.profile` of the construction of Theorem 1.1, with
  `upper = SelectedPrimary.upper` and every `B`.

## Relations

* The module uses the bound `NavierStokes.BaseChartJets.normalized_correction_bound` for the
  terms of positive order of the base expansion, the identity
  `NavierStokes.AnnularSlowBase.leading_stress_eq` and the fact
  `NavierStokes.LeadingStressWeights.stress_ne_zero` that the leading stress does not vanish in
  the open annulus on a full true cone. It also uses the lemmas of the default library that the
  implementation notes list.
* It sharpens the weighted comparison of the default library
  (`NavierStokes.AnnularSlowBase.weighted_jets` at order zero with
  `NavierStokes.AnnularSlowBase.leading_lowerBound`), which does not control the relative error
  near the edges. `exists_coefficient_sub_le` improves the bound `K q ^ h` for the value, on the
  closed annulus and for `0 < q ≤ 1`, of `NavierStokes.StressComparison.exists_stress_sub_le` in
  `NavierStokes/Robustness`, which this module does not use:
  `NavierStokes.LeiRen.Relations.exists_stress_value_sub_le` proves that clause from
  `exists_coefficient_sub_le`.
* Inside the module, `exists_inner_sub_le` follows from `exists_middle_sub_le` and
  `normalizedStress_eq_leading`, `exists_outer_sub_le` from `exists_outer_collar`, and
  `exists_relative_sub_le` joins the two. `exists_relative_sub_le_of_le_one` and
  `exists_norm_bounds` are corollaries of `exists_relative_sub_le`, and `exists_ne_zero` is a
  corollary of `exists_norm_bounds`. `selected_exists_relative_sub_le`,
  `selected_exists_relative_sub_le_of_le_one` and `selected_exists_ne_zero` are the instances
  for the selected profile, whose full true cone is a field of
  `NavierStokes.AnnularSlowBase.ProfileData`.
* `exists_relative_sub_le` is the estimate (8.86) of Lemma 8.6 of Lei and Ren, Part I (relative
  stress control at both edges; with `q = λ²` and `δ = 2 h` their rate `λ^(2δ)` is
  `q ^ (2 h)`), proved here for the base flow of the default library.
* Used later: `NavierStokes.LeiRen.CompleteCone.exists_admissible` uses
  `exists_relative_sub_le`.

## What stays open

* Nothing here about derivatives of `T̂ - T₀`; for the derivative in `X` see
  `NavierStokes.StressComparison.exists_stress_sub_le` (at most `K q ^ h` on the closed annulus).
* Nothing about the shear of the base flow or about cone conditions for `T̂`; these are the
  subjects of `NavierStokes.LeiRen.CompleteShear` and `NavierStokes.LeiRen.CompleteCone`.
* The comparison is for the base flow and the leading stress of the default library. The
  construction of Lei and Ren is not formalized here. The further bounds (8.87) of their
  Lemma 8.6, for the leading stress alone, are not statements of this module.
* No constant is computed. The constants `K`, `C`, `b`, `M`, `q₀` and the radius `X₂` of the
  outer collar are existential: they come from compactness and from existence statements of the
  default library. The end of the inner collar is the radius `zeroEnd` of the default library,
  which is defined from the left end of the modulation, a width chosen from the certificate and
  the reference width of the nominal witness; it is not a computed number either. The radius and
  the constants of the outer collar do not depend on `upper` and `B`; the constant on the whole
  annulus may depend on them.

## Implementation notes

In the docstrings, "Theorem 1.1" without an author is the theorem of the default library
(`NavierStokesR3.breakdown`).

The file uses these lemmas of the default library:

* `logRight_eq` of `NavierStokes.Base`: the logarithm of the outer radius `X_b` is
  `ConstructedSlowBase.activeRight W`, the terminal shift plus three;
* `compact_positive_collar` of `NavierStokes.Profiles.Annulus.Weight`: a continuous real function
  that is positive on `K × {0}`, with `K` compact, has a positive lower bound on a collar
  `K × [0, d]`;
* `aligned_positive_stress_zero`, `aligned_stress_zero_right`, `aligned_first_pair_eq` and
  `window_order` of `NavierStokes.Base.Construction.EntranceAlignedBase`: the stress coefficients
  of positive order vanish on the inner collar; those of order two and more vanish past the outer
  radius of the recursion; the coefficient of order one is the first-order edge stress, with
  zero axial component, on the terminal collar for `|η| < 1`, when the angular row of the profile
  at the outer radius is the nominal one (true for every finite modulation,
  `ModulatedProfileAssembly.Witness.slow_outer_angular`); and the radii of the inner window are
  ordered;
* `modulated_terminal_stress` and `outerWidth_pos` of
  `NavierStokes.Profiles.Residual.Leading.StressWeights`: the leading stress is the terminal
  profile stress at logarithmic distance less than `outerWidth v` from the outer edge, and this
  width is positive;
* `stressFactor_contDiff` of `NavierStokes.Base.Slow.Residual.FirstOrderEdge`: the factor of the
  first-order edge stress is smooth;
* `first_pair_jets_of_interior_equality` of `NavierStokes.Base.Geometry.FirstOrderBaseEdge`: a
  smooth pair that equals the first-order edge stress for `|η| < 1` has the same jets for
  `|η| ≤ 1`.

## References

* Z. Lei and X. Ren, *Finite-Time Blowup for Navier-Stokes with Smooth Forcing, Part I*,
  arXiv:2609.35406v3, Section 8.5, Lemma 8.6 (relative stress control at both edges), estimate
  (8.86).
-/

noncomputable section

open Set

namespace NavierStokes.LeiRen.RelativeStress

open SlowBorelBase AnnularSlowBase CorrectionInitialization
open LeadingStressWeights (rightEdge)

open NavierStokes.ActiveAnnulusWeight (compact_positive_collar)

open NavierStokes.EntranceAlignedBase (aligned_positive_stress_zero aligned_stress_zero_right
  aligned_first_pair_eq window_order)

open NavierStokes.LeadingStressWeights (modulated_terminal_stress outerWidth_pos)

open NavierStokes.SlowFirstOrderEdge (stressFactor_contDiff)

open NavierStokes.FirstOrderBaseEdge (first_pair_jets_of_interior_equality)

/-! ### The outer edge in the logarithmic distance -/

section Geometry

variable {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F)

/-- The logarithmic distance `x = log X_b - log X` from the point `w = (X, η)` to the outer edge
`X = X_b` of the active annulus. For `X > 0` it is `log (X_b / X)`, and it is positive for
`0 < X < X_b`. -/
def outerDistance (w : Inner) : ℝ := rightEdge W - Real.log w.1

/-- The flat factor `E(x)` of the stresses at the outer edge, in the distance
`x = outerDistance W w`: `E(x) = e^{-4/x²} / x³` for `x > 0` and `E(x) = 0` for `x ≤ 0`. -/
def outerFlat (w : Inner) : ℝ := FlatCutoff.edge 4 (outerDistance W w) / outerDistance W w ^ 3

/-- The factor `B₀` of the leading stress at the outer edge: the direction factor
`TerminalEdgeFactor.profileStressFactor` of the terminal profile at `(η, x)`, with
`x = outerDistance W w`. Its first component is the angular one. The direction factor is smooth
in `(η, x)`; as a function of `w = (X, η)` this is smooth where `X > 0`. -/
def leadingFactor (w : Inner) : ℝ × ℝ :=
  TerminalEdgeFactor.profileStressFactor (FirstOrderBaseEdge.terminalAmplitude W) F.data
    (FirstOrderBaseEdge.terminalShift W) (w.2, outerDistance W w)

/-- The factor `B₁` of the angular stress of order one at the outer edge: the factor
`SlowFirstOrderEdge.stressFactor`, smooth in `(η, x)`, at `(η, x)` with `x = outerDistance W w`. -/
def firstFactor (w : Inner) : ℝ :=
  SlowFirstOrderEdge.stressFactor (FirstOrderBaseEdge.terminalAmplitude W) F.data
    (FirstOrderBaseEdge.terminalShift W) (w.2, outerDistance W w)

/-- The logarithm of the outer radius `X_b` is the terminal shift plus three. (The default
library proves this as the lemma `logRight_eq`, with `ConstructedSlowBase.activeRight W` for the
right side.) -/
theorem rightEdge_eq_terminalShift_add :
    rightEdge W = FirstOrderBaseEdge.terminalShift W + 3 := logRight_eq W

/-- The distance to the outer edge is positive for `0 < X < X_b`. -/
theorem outerDistance_pos {w : Inner} (h0 : 0 < w.1)
    (h : w.1 < NominalConeAssembly.activeRight W) : 0 < outerDistance W w :=
  sub_pos.2 (Real.log_lt_log h0 h)

/-- The flat factor is positive where the distance to the outer edge is positive. -/
theorem outerFlat_pos {w : Inner} (hx : 0 < outerDistance W w) : 0 < outerFlat W w :=
  div_pos (FlatCutoff.edge_pos 4 hx) (pow_pos hx 3)

/-- A point with `X > 0` at logarithmic distance less than `2` from the outer edge lies past the
inner edge `FirstOrderBaseEdge.terminalInner W` of the terminal collar. -/
theorem terminalInner_lt_of_outerDistance_lt {w : Inner} (h0 : 0 < w.1)
    (hx : outerDistance W w < 2) : FirstOrderBaseEdge.terminalInner W < w.1 := by
  have h := rightEdge_eq_terminalShift_add W
  unfold outerDistance at hx
  rw [FirstOrderBaseEdge.terminalInner, ← Real.lt_log_iff_exp_lt h0]
  linarith

end Geometry

section Base

variable {F : OutgoingProfile.Profile} {W : NominalProfile.Witness F}
  (H : NominalConeAssembly.Certificate W) (ld : ModulatedProfileAssembly.LoopData W)

/-! ### The inner collar -/

/-- The inner collar is not empty: the entrance radius `X_a` lies below the radius
`EntranceAlignedBase.zeroEnd W H ld.modulation.left`, up to which every stress coefficient of
positive order vanishes.

Why it matters: the region where the two stresses agree reaches into the annulus, so the middle
region of the proof stays away from the inner edge, where the leading stress vanishes.
Proof idea: the order of the radii of the inner window, the lemma `window_order` of the default
library. -/
theorem activeLeft_lt_zeroEnd :
    NominalConeAssembly.activeLeft W < EntranceAlignedBase.zeroEnd W H ld.modulation.left :=
  (window_order W H ld.after_initial).1

variable {ld} (v : ModulatedProfileAssembly.Witness ld)

/-- **The complete stress is its term of order zero on the inner collar.** For every base flow of
the family, every `q` and every point `w = (X, η)` with
`X ≤ EntranceAlignedBase.zeroEnd W H ld.modulation.left`, the normalized stress `T̂ (q, w)` equals
the order-zero coefficient stress at `w`: every stress coefficient of positive order vanishes
there. No bound on `η` is needed.

Why it matters: near the inner edge there is nothing to estimate, for every `q`.
Proof idea: the sum over the orders reduces to its first term, because the default library
proves that the stress coefficients of positive order vanish up to the radius `zeroEnd`. -/
theorem normalizedStress_eq_coefficient (upper : ℝ) (B : ℕ) (q : ℝ) {w : Inner}
    (hw : w.1 ≤ EntranceAlignedBase.zeroEnd W H ld.modulation.left) :
    normalizedStress H v upper B (q, w) = BaseResidual.stressPair (coefficients H v) 0 w :=
  BaseResidual.slowSum_eq_leading_of_positive_zero (scales H v upper B) F.data.h q fun _ hj ↦
    Prod.ext
      (aligned_positive_stress_zero W H v.profiles v.finiteModification ld.after_initial hj hw).1
      (aligned_positive_stress_zero W H v.profiles v.finiteModification ld.after_initial hj hw).2

/-- **The complete stress is the leading stress on the inner collar.** For every base flow of the
family, every `q` and every point `w = (X, η)` with
`0 ≤ X ≤ EntranceAlignedBase.zeroEnd W H ld.modulation.left` and `|η| ≤ 1`: `T̂ (q, w) = T₀ w`.

Why it matters: the relative bound is trivial on the inner collar, which contains the inner
edge `X = X_a` of the annulus, where the leading stress vanishes.
Proof idea: `normalizedStress_eq_coefficient`, and the order-zero coefficient stress is the
leading stress for `X ≥ 0`, `|η| ≤ 1` (`AnnularSlowBase.leading_stress_eq`). -/
theorem normalizedStress_eq_leading (upper : ℝ) (B : ℕ) (q : ℝ) {w : Inner} (h0 : 0 ≤ w.1)
    (hw : w.1 ≤ EntranceAlignedBase.zeroEnd W H ld.modulation.left)
    (hη : w.2 ∈ Icc (-1 : ℝ) 1) :
    normalizedStress H v upper B (q, w) = leadingStress v w :=
  (normalizedStress_eq_coefficient H v upper B q hw).trans
    (leading_stress_eq H v h0 (abs_le.mpr hη))

/-! ### The absolute comparison with the rate `q ^ (2 h)` -/

/-- For every base flow of the family, the cutoff scales are admissible, in the sense of
`SlowBorelBase.AdmissibleScales`, for the family of the stress pairs on the profile rectangle
`0 ≤ X ≤ boxRadius W upper`, `|η| ≤ 1`: the two stress coefficients are two of the seven
components of the coefficient bundle for which the scales were chosen. -/
theorem scales_admissible_stress (upper : ℝ) (B : ℕ) :
    AdmissibleScales F.data.h (BaseResidual.stressPair (coefficients H v))
      (innerBox 0 (boxRadius W upper)) (scales H v upper B) := by
  have hL : ‖(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) 3).prod
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) 4)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul, Prod.norm_def]
    exact max_le (norm_le_pi_norm x 3) (norm_le_pi_norm x 4)
  exact (scales_admissible H v upper B).map
    (coefficientBundle_smooth (coefficients_smooth H v) W.axis.normalization) _ hL

/-- **The complete stress minus its term of order zero is `O(q ^ (2 h))` on the profile
rectangle.** For every base flow of the family there is `K ≥ 0` such that for every `q > 0` and
every point `w = (X, η)` with `0 ≤ X ≤ boxRadius W upper` and `|η| ≤ 1` the normalized stress
`T̂ (q, w)` differs from the order-zero coefficient stress at `w` by at most `K q ^ (2 h)`. No
weight and no full true cone are involved. The constant comes from compactness and is not
computed. This is `BaseChartJets.normalized_correction_bound` at order zero for the stress
pairs; for `q > 1` the difference is zero (`BaseChartJets.correction_blownJet_eq_zero`). It
improves the bound `K q ^ h` for the value, on the closed annulus and for `0 < q ≤ 1`, of
`NavierStokes.StressComparison.exists_stress_sub_le` in `NavierStokes/Robustness`, which this
file does not use.

Why it matters: this absolute bound with the rate `q ^ (2 h)` is the numerator of the relative
bound wherever the leading stress is bounded below.
Proof idea: the stress pairs are two components of the coefficient bundle for which the cutoff
scales are admissible (`scales_admissible_stress`), so the bound of the default library for the
terms of positive order applies at order zero on the compact profile rectangle. -/
theorem exists_coefficient_sub_le (upper : ℝ) (B : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ q : ℝ, 0 < q → ∀ w ∈ innerBox 0 (boxRadius W upper),
      ‖normalizedStress H v upper B (q, w) - BaseResidual.stressPair (coefficients H v) 0 w‖ ≤
        K * q ^ (2 * F.data.h) := by
  obtain ⟨K, hK, hb⟩ := BaseChartJets.normalized_correction_bound F.data.h_pos
    (BaseResidual.stressPair_smooth (coefficients_smooth H v))
    (innerBox_isCompact 0 (boxRadius W upper)) (scales_admissible_stress H v upper B) 0
  refine ⟨K, hK.le, fun q hq w hw ↦ ?_⟩
  have h := hb q hq w hw
  simp only [blownJet, norm_iteratedFDeriv_zero, Function.comp_apply, scaleMap_apply,
    mul_one] at h
  exact h

/-! ### The middle region -/

/-- **The relative comparison on a compact rectangle where the leading stress does not vanish.**
For every base flow of the family: let `0 < X₁` and `X₂ ≤ boxRadius W upper`, and suppose that
`T₀ (X, η) ≠ 0` for `X₁ ≤ X ≤ X₂` and `|η| ≤ 1`. Then there is `C ≥ 0` such that for every
`q > 0`, `X₁ ≤ X ≤ X₂` and `|η| ≤ 1`: `‖T̂ (q, w) - T₀ w‖ ≤ C q ^ (2 h) ‖T₀ w‖`. No full true
cone is assumed. Since `T₀` vanishes for `0 ≤ X ≤ X_a` and for `X ≥ X_b`, a nonempty rectangle
with this property lies in `X_a < X < X_b`, where `X₂ ≤ boxRadius W upper` holds; for `X₁ > X₂`
the statement is empty. The constant may depend on `X₁`, `X₂`, `upper` and `B`; it comes from
compactness and is not computed: it is the constant of `exists_coefficient_sub_le` divided by
the least value of `‖T₀‖` on the rectangle.

Why it matters: it gives the relative bound away from both edges, where compactness is enough.
Proof idea: `‖T₀‖` is continuous and positive on the compact rectangle, so it has a positive
minimum there; divide the absolute bound of `exists_coefficient_sub_le` by it. -/
theorem exists_middle_sub_le (upper : ℝ) (B : ℕ) {X₁ X₂ : ℝ} (h₁ : 0 < X₁)
    (h₂ : X₂ ≤ boxRadius W upper)
    (hne : ∀ w : Inner, w.1 ∈ Icc X₁ X₂ → w.2 ∈ Icc (-1 : ℝ) 1 → leadingStress v w ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 0 < q → ∀ w : Inner, w.1 ∈ Icc X₁ X₂ →
      w.2 ∈ Icc (-1 : ℝ) 1 →
      ‖normalizedStress H v upper B (q, w) - leadingStress v w‖ ≤
        C * q ^ (2 * F.data.h) * ‖leadingStress v w‖ := by
  by_cases h12 : X₁ ≤ X₂
  swap
  · exact ⟨0, le_rfl, fun q _ w hw _ ↦ absurd (hw.1.trans hw.2) h12⟩
  obtain ⟨K, hK, hcmp⟩ := exists_coefficient_sub_le H v upper B
  have hc : ContinuousOn (fun w : Inner ↦ ‖leadingStress v w‖)
      (Icc X₁ X₂ ×ˢ Icc (-1 : ℝ) 1) := fun w hw ↦
    (leadingStress_smoothAt v (h₁.trans_le hw.1.1) hw.2).continuousAt.norm.continuousWithinAt
  obtain ⟨p₀, hp₀, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    ⟨((X₁, 0) : Inner), ⟨le_rfl, h12⟩, by norm_num, by norm_num⟩ hc
  have hm : 0 < ‖leadingStress v p₀‖ := norm_pos_iff.mpr (hne p₀ hp₀.1 hp₀.2)
  refine ⟨K / ‖leadingStress v p₀‖, div_nonneg hK hm.le, fun q hq w hw hη ↦ ?_⟩
  have hw0 : 0 < w.1 := h₁.trans_le hw.1
  have hT : ‖leadingStress v p₀‖ ≤ ‖leadingStress v w‖ := isMinOn_iff.mp hmin w ⟨hw, hη⟩
  have hsub := hcmp q hq w ⟨⟨hw0.le, hw.2.trans h₂⟩, hη⟩
  rw [leading_stress_eq H v hw0.le (abs_le.mpr hη)] at hsub
  rw [show K / ‖leadingStress v p₀‖ * q ^ (2 * F.data.h) * ‖leadingStress v w‖ =
    K * q ^ (2 * F.data.h) * ‖leadingStress v w‖ / ‖leadingStress v p₀‖ by ring,
    le_div_iff₀ hm]
  exact (mul_le_mul_of_nonneg_right hsub hm.le).trans
    (mul_le_mul_of_nonneg_left hT (mul_nonneg hK (Real.rpow_nonneg hq.le _)))

/-- **The relative comparison up to the inner edge.** For every base flow of the family with a
full true cone and every `X₂ < X_b` there is `C ≥ 0` such that for every `q > 0`, `0 ≤ X ≤ X₂`
and `|η| ≤ 1`: `‖T̂ (q, w) - T₀ w‖ ≤ C q ^ (2 h) ‖T₀ w‖`. On the inner collar the left side is
zero. The constant may depend on `X₂`, `upper` and `B`; it comes from compactness and is not
computed.

Why it matters: this is the relative bound up to the inner edge, one of the two edges at which
the leading stress vanishes.
Proof idea: on the inner collar the two stresses agree (`normalizedStress_eq_leading`). Between
the end of the inner collar and `X₂` the leading stress does not vanish, by the full true cone,
so `exists_middle_sub_le` applies. -/
theorem exists_inner_sub_le (hcone : LeadingStressWeights.FullTrueCone v) (upper : ℝ) (B : ℕ)
    {X₂ : ℝ} (h₂ : X₂ < NominalConeAssembly.activeRight W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 0 < q → ∀ w : Inner, 0 ≤ w.1 → w.1 ≤ X₂ →
      w.2 ∈ Icc (-1 : ℝ) 1 →
      ‖normalizedStress H v upper B (q, w) - leadingStress v w‖ ≤
        C * q ^ (2 * F.data.h) * ‖leadingStress v w‖ := by
  have hz₀ := activeLeft_lt_zeroEnd H ld
  obtain ⟨C, hC, hmid⟩ := exists_middle_sub_le H v upper B
    ((NominalConeAssembly.activeLeft_pos W).trans hz₀) (h₂.le.trans (le_max_right _ _))
    fun w hw hη ↦ LeadingStressWeights.stress_ne_zero v hcone (hz₀.trans_le hw.1)
      (hw.2.trans_lt h₂) hη
  refine ⟨C, hC, fun q hq w hw0 hw hη ↦ ?_⟩
  rcases le_total w.1 (EntranceAlignedBase.zeroEnd W H ld.modulation.left) with hz | hz
  · rw [normalizedStress_eq_leading H v upper B q hw0 hz hη, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hq.le _)) (norm_nonneg _)
  · exact hmid q hq w ⟨hz, hw⟩ hη

/-! ### The outer collar -/

/-- **The leading stress at the outer edge.** For every finite modulation `v`: at a point
`w = (X, η)` with `X > 0`, `|η| ≤ 1` and logarithmic distance `x = log (X_b / X)` to the outer
edge less than `LeadingStressWeights.outerWidth v`, the leading stress is the flat factor
`E(x) = outerFlat W w` (zero for `x ≤ 0`) times the factor `B₀ = leadingFactor W w`.

Why it matters: the vanishing of the leading stress at the outer edge is carried by the flat
factor alone; the other factor is smooth and, in its angular component, positive at the edge.
Proof idea: near the outer edge the leading stress is the terminal profile stress
(`modulated_terminal_stress` of the default library), which factors in this way. -/
theorem leadingStress_eq_flat_smul {w : Inner} (h0 : 0 < w.1)
    (hx : outerDistance W w < LeadingStressWeights.outerWidth v) (hη : w.2 ∈ Icc (-1 : ℝ) 1) :
    leadingStress v w = outerFlat W w • leadingFactor W w := by
  have he := modulated_terminal_stress v hx hη
  have hh : ActiveAnnulusWeight.rightChart (rightEdge W)
      (LeadingStressWeights.logStress v.profiles F.data.h) (w.2, outerDistance W w) =
      leadingStress v w := by
    simp only [ActiveAnnulusWeight.rightChart, LeadingStressWeights.logStress,
      LeadingStressWeights.logPoint, Function.comp_apply, outerDistance, sub_sub_cancel,
      Real.exp_log h0, Prod.mk.eta, leadingStress]
  rw [← hh, he, TerminalEdgeFactor.profileStress_factorization]
  rfl

/-- **The stress of order one on the terminal collar.** For every base flow of the family: at a
point `w = (X, η)` with `X` past `FirstOrderBaseEdge.terminalInner W` and `|η| ≤ 1`, endpoints
included, the stress coefficient of order one is purely angular and equals the first-order edge
stress `SlowFirstOrderEdge.stressX`. The default library proves this for `|η| < 1`; the endpoints
follow by continuity. -/
theorem stressPair_one_eq {w : Inner} (hw : FirstOrderBaseEdge.terminalInner W < w.1)
    (hη : w.2 ∈ Icc (-1 : ℝ) 1) :
    BaseResidual.stressPair (coefficients H v) 1 w =
      (SlowFirstOrderEdge.stressX (FirstOrderBaseEdge.terminalAmplitude W) F.data
        (FirstOrderBaseEdge.terminalShift W) w, 0) := by
  have hj := first_pair_jets_of_interior_equality W
    (BaseResidual.stressPair_smooth (coefficients_smooth H v) 1)
    (aligned_first_pair_eq W H v.profiles v.finiteModification ld.after_initial
      fun _ he ↦ v.slow_outer_angular he) 0 hw hη
  have heq := congrArg (fun T ↦ T 0) hj
  simpa only [iteratedFDeriv_zero_apply] using heq

/-- **The stress of order one at the outer edge.** For every base flow of the family: at a point
`w = (X, η)` with `X` past `FirstOrderBaseEdge.terminalInner W` and `|η| ≤ 1`, the stress
coefficient of order one is the flat factor `E(x) = outerFlat W w` of the leading stress (zero
for `x ≤ 0`, that is, for `X ≥ X_b`) times `(B₁, 0)`, with the factor `B₁ = firstFactor W w`. -/
theorem stressPair_one_eq_flat_smul {w : Inner} (hw : FirstOrderBaseEdge.terminalInner W < w.1)
    (hη : w.2 ∈ Icc (-1 : ℝ) 1) :
    BaseResidual.stressPair (coefficients H v) 1 w =
      outerFlat W w • ((firstFactor W w, (0 : ℝ)) : Inner) := by
  rw [stressPair_one_eq H v hw hη, SlowFirstOrderEdge.stressX,
    SlowFirstOrderEdge.profileStress_factorization]
  simp only [SlowFirstOrderEdge.xChart, outerFlat, firstFactor, outerDistance,
    rightEdge_eq_terminalShift_add W, Prod.smul_mk, smul_eq_mul, mul_zero]

/-- **Only the term of order one remains past the inner edge of the terminal collar.** For every
base flow of the family, every `q` and every point `w = (X, η)` with `X` past
`FirstOrderBaseEdge.terminalInner W`, the normalized stress minus the order-zero coefficient
stress is the cut term of order one, `χ (a₁ q) q ^ (2 h)` times the stress coefficient of order
one: the coefficients of order two and more vanish there. No bound on `η` is needed. -/
theorem normalizedStress_sub_eq_first (upper : ℝ) (B : ℕ) (q : ℝ) {w : Inner}
    (hw : FirstOrderBaseEdge.terminalInner W < w.1) :
    normalizedStress H v upper B (q, w) - BaseResidual.stressPair (coefficients H v) 0 w =
      (SmoothCutoffs.scaledCutoff (scales H v upper B 1) q * q ^ (2 * F.data.h)) •
        BaseResidual.stressPair (coefficients H v) 1 w := by
  have hz : ∀ j, 2 ≤ j → BaseResidual.stressPair (coefficients H v) j w = 0 := fun j hj ↦ by
    have h := aligned_stress_zero_right W H v.profiles v.finiteModification ld.after_initial hj
      (p := w) (FirstOrderBaseEdge.terminalInner_full W hw).1.le
    exact Prod.ext h.1 h.2
  have hs : ∀ j, j ≠ 1 → slowStage (scales H v upper B) F.data.h
      (BaseResidual.stressPair (coefficients H v)) j (q, w) = 0 := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hpos
    · simp
    · rw [slowStage_eq hpos.ne']
      simp [powerStage, powerCoefficient, hz j (by omega)]
  have hsum : normalizedStress H v upper B (q, w) =
      BaseResidual.stressPair (coefficients H v) 0 w +
        ∑' j, slowStage (scales H v upper B) F.data.h
          (BaseResidual.stressPair (coefficients H v)) j (q, w) := rfl
  rw [hsum, tsum_eq_single 1 fun j hj ↦ hs j hj, add_sub_cancel_left, slowStage_eq one_ne_zero]
  simp only [powerStage, powerCoefficient, Nat.cast_one, mul_one, smul_smul]

/-- **The stress correction at the outer edge.** For every base flow of the family, every `q`
and every point `w = (X, η)` with `X` past `FirstOrderBaseEdge.terminalInner W` and `|η| ≤ 1`,
the normalized stress minus the order-zero coefficient stress is the flat factor
`E(x) = outerFlat W w` (zero for `x ≤ 0`, that is, for `X ≥ X_b`) times `(μ B₁, 0)`, with
`μ = χ (a₁ q) q ^ (2 h)` and the factor `B₁ = firstFactor W w`.

Why it matters: near the outer edge the difference of the two stresses carries the same flat
factor as the leading stress, so the factor cancels in the relative error.
Proof idea: past the inner edge of the terminal collar only the term of order one remains
(`normalizedStress_sub_eq_first`), and its coefficient is the flat factor times `(B₁, 0)`
(`stressPair_one_eq_flat_smul`). -/
theorem normalizedStress_sub_eq_flat_smul (upper : ℝ) (B : ℕ) (q : ℝ) {w : Inner}
    (hw : FirstOrderBaseEdge.terminalInner W < w.1) (hη : w.2 ∈ Icc (-1 : ℝ) 1) :
    normalizedStress H v upper B (q, w) - BaseResidual.stressPair (coefficients H v) 0 w =
      outerFlat W w • ((SmoothCutoffs.scaledCutoff (scales H v upper B 1) q *
        q ^ (2 * F.data.h) * firstFactor W w, (0 : ℝ)) : Inner) := by
  rw [normalizedStress_sub_eq_first H v upper B q hw, stressPair_one_eq_flat_smul H v hw hη,
    smul_comm]
  simp only [Prod.smul_mk, smul_eq_mul, mul_zero]

/-- **The outer collar.** For every finite modulation `v` there are a radius `X₂` with
`X_a < X₂ < X_b` and constants `b > 0` and `M ≥ 0` such that every point `w = (X, η)` with
`X₂ ≤ X < X_b` and `|η| ≤ 1` lies past `FirstOrderBaseEdge.terminalInner W`, has logarithmic
distance `x = log (X_b / X)` to the outer edge in the interval
`(0, LeadingStressWeights.outerWidth v)`, and satisfies `b ≤ (B₀)_θ` and `|B₁| ≤ M`, where
`(B₀)_θ` is the angular (first) component of the smooth factor `B₀ = leadingFactor W w` and
`B₁ = firstFactor W w`. So on this collar the factorizations `leadingStress_eq_flat_smul` and
`normalizedStress_sub_eq_flat_smul` hold, with a positive flat factor, an angular factor of the
leading stress that is bounded below, in particular `b ≤ ‖B₀‖`, and a bounded factor of the
term of order one. The radius and the two constants come from compactness and are not computed.
No full true cone is needed.

Why it matters: it collects, on one collar at the outer edge, everything that the relative
bound there needs: the two factorizations and the bounds for the two smooth factors.
Proof idea: the angular component of `B₀` is positive at the edge `x = 0` for every `|η| ≤ 1`,
so by compactness it is at least some `b > 0` for `0 ≤ x ≤ d₀`; the factor `B₁` is continuous,
hence bounded for `0 ≤ x ≤ d`; and the collar `X_b e^(-d) ≤ X < X_b` is `0 < x ≤ d`. -/
theorem exists_outer_collar :
    ∃ X₂ ∈ Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W),
      ∃ b M : ℝ, 0 < b ∧ 0 ≤ M ∧ ∀ w : Inner, X₂ ≤ w.1 →
        w.1 < NominalConeAssembly.activeRight W → w.2 ∈ Icc (-1 : ℝ) 1 →
        FirstOrderBaseEdge.terminalInner W < w.1 ∧ 0 < outerDistance W w ∧
          outerDistance W w < LeadingStressWeights.outerWidth v ∧
          b ≤ (leadingFactor W w).1 ∧ |firstFactor W w| ≤ M := by
  have hXb := LeadingStressWeights.activeRight_pos W
  have hab := LeadingStressWeights.activeLeft_lt_activeRight W
  -- The angular component of `B₀` is at least `b > 0` at distances `0 ≤ x ≤ d₀` from the edge.
  obtain ⟨d₀, b, hd₀, hb, -, hlow⟩ := compact_positive_collar
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) isOpen_univ
    (TerminalEdgeFactor.profileStressFactor_contDiff (FirstOrderBaseEdge.terminalAmplitude W)
      F.data (FirstOrderBaseEdge.terminalShift W)).continuous.fst.continuousOn (subset_univ _)
    (fun η hη ↦ TerminalEdgeFactor.profileAngularFactor_zero_pos
      (TerminalCone.normalization_pos F W.controls.radius_pos) F.data _ hη)
  -- Shrink the distance to `d`, below the width of the leading factorization and at most `1`.
  obtain ⟨d, hd, hdd₀, hdw, hd1⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ d₀ ∧
      d < LeadingStressWeights.outerWidth v ∧ d ≤ 1 :=
    ⟨min d₀ (min (LeadingStressWeights.outerWidth v / 2) 1),
      lt_min hd₀ (lt_min (half_pos (outerWidth_pos v)) one_pos), min_le_left _ _,
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self (outerWidth_pos v)),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  -- The factor `B₁` is bounded at distances `0 ≤ x ≤ d`.
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) d)
    (stressFactor_contDiff (FirstOrderBaseEdge.terminalAmplitude W) F.data
      (FirstOrderBaseEdge.terminalShift W)).continuous.continuousOn
  have hcut : NominalConeAssembly.activeRight W * Real.exp (-d) <
      NominalConeAssembly.activeRight W := by
    have h := mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr (by linarith : -d < 0)) hXb
    rwa [mul_one] at h
  -- The collar starts at `X_b e^(-d)`, or at the middle of the annulus if that is larger.
  refine ⟨max (NominalConeAssembly.activeRight W * Real.exp (-d))
      ((NominalConeAssembly.activeLeft W + NominalConeAssembly.activeRight W) / 2),
    ⟨lt_max_of_lt_right (by linarith), max_lt hcut (by linarith)⟩, b, |M|, hb, abs_nonneg M,
    fun w hw hr hη ↦ ?_⟩
  have hcw : NominalConeAssembly.activeRight W * Real.exp (-d) ≤ w.1 := (le_max_left _ _).trans hw
  have hw0 : 0 < w.1 := (mul_pos hXb (Real.exp_pos _)).trans_le hcw
  have hx0 : 0 < outerDistance W w := outerDistance_pos W hw0 hr
  have hxd : outerDistance W w ≤ d := by
    have hl := Real.log_le_log (mul_pos hXb (Real.exp_pos _)) hcw
    rw [Real.log_mul hXb.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
    change rightEdge W - Real.log w.1 ≤ d
    change rightEdge W + -d ≤ Real.log w.1 at hl
    linarith
  exact ⟨terminalInner_lt_of_outerDistance_lt W hw0 (hxd.trans_lt (by linarith)), hx0,
    hxd.trans_lt hdw, hlow w.2 hη _ ⟨hx0.le, hxd.trans hdd₀⟩,
    ((Real.norm_eq_abs _).symm.le.trans
      (hM (w.2, outerDistance W w) ⟨hη, hx0.le, hxd⟩)).trans (le_abs_self M)⟩

/-- **The relative comparison on the outer collar.** For every cone certificate `H` and every
finite modulation `v` there are a radius `X₂` with `X_a < X₂ < X_b` and a constant `C ≥ 0` such
that for every `upper`, every `B`, every `q > 0` and every point `w = (X, η)` with
`X₂ ≤ X < X_b` and `|η| ≤ 1`: `‖T̂ (q, w) - T₀ w‖ ≤ C q ^ (2 h) ‖T₀ w‖`. The proof takes the
radius and the constants `b`, `M` of `exists_outer_collar` and `C = M / b`; they come from
compactness, are not computed, and do not depend on `upper` and `B`. No full true cone is
needed.

Why it matters: this is the relative bound up to the outer edge, where the leading stress
vanishes to infinite order and a bound by compactness alone fails.
Proof idea: on the collar `T̂ - T₀ = E(x) (μ B₁, 0)` and `T₀ = E(x) B₀` with the same positive
flat factor `E(x)`, `0 ≤ μ ≤ q ^ (2 h)`, `|B₁| ≤ M` and `‖B₀‖ ≥ b`; the flat factor cancels. -/
theorem exists_outer_sub_le :
    ∃ X₂ ∈ Ioo (NominalConeAssembly.activeLeft W) (NominalConeAssembly.activeRight W),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (upper : ℝ) (B : ℕ) (q : ℝ), 0 < q → ∀ w : Inner, X₂ ≤ w.1 →
        w.1 < NominalConeAssembly.activeRight W → w.2 ∈ Icc (-1 : ℝ) 1 →
        ‖normalizedStress H v upper B (q, w) - leadingStress v w‖ ≤
          C * q ^ (2 * F.data.h) * ‖leadingStress v w‖ := by
  obtain ⟨X₂, hX₂, b, M, hb, hM, hcol⟩ := exists_outer_collar v
  refine ⟨X₂, hX₂, M / b, div_nonneg hM hb.le, fun upper B q hq w hw hr hη ↦ ?_⟩
  obtain ⟨hin, hx0, hxw, hBθ, hB1⟩ := hcol w hw hr hη
  have hB0 : b ≤ ‖leadingFactor W w‖ :=
    hBθ.trans ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (norm_fst_le _)))
  have hw0 : 0 < w.1 := (Real.exp_pos _).trans hin
  have hE := outerFlat_pos W hx0
  have hT0 := leadingStress_eq_flat_smul v hw0 hxw hη
  have hsub := normalizedStress_sub_eq_flat_smul H v upper B q hin hη
  rw [leading_stress_eq H v hw0.le (abs_le.mpr hη)] at hsub
  have hQ : 0 ≤ q ^ (2 * F.data.h) := Real.rpow_nonneg hq.le _
  have hμ0 : 0 ≤ SmoothCutoffs.scaledCutoff (scales H v upper B 1) q * q ^ (2 * F.data.h) :=
    mul_nonneg (SmoothCutoffs.scaledCutoff_mem_Icc _ q).1 hQ
  have hμ1 : SmoothCutoffs.scaledCutoff (scales H v upper B 1) q * q ^ (2 * F.data.h) ≤
      q ^ (2 * F.data.h) :=
    mul_le_of_le_one_left hQ (SmoothCutoffs.scaledCutoff_mem_Icc _ q).2
  have hpair : ‖((SmoothCutoffs.scaledCutoff (scales H v upper B 1) q * q ^ (2 * F.data.h) *
      firstFactor W w, (0 : ℝ)) : Inner)‖ ≤ q ^ (2 * F.data.h) * M := by
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hμ0]
    exact mul_le_mul hμ1 hB1 (abs_nonneg _) hQ
  rw [show M / b * q ^ (2 * F.data.h) * ‖leadingStress v w‖ =
    M * q ^ (2 * F.data.h) * ‖leadingStress v w‖ / b by ring, le_div_iff₀ hb, hsub, hT0,
    norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hE]
  calc outerFlat W w * ‖((SmoothCutoffs.scaledCutoff (scales H v upper B 1) q *
        q ^ (2 * F.data.h) * firstFactor W w, (0 : ℝ)) : Inner)‖ * b
      ≤ outerFlat W w * (q ^ (2 * F.data.h) * M) * b :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpair hE.le) hb.le
    _ = M * q ^ (2 * F.data.h) * (outerFlat W w * b) := by ring
    _ ≤ M * q ^ (2 * F.data.h) * (outerFlat W w * ‖leadingFactor W w‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB0 hE.le) (mul_nonneg hM hQ)

/-! ### The whole annulus -/

/-- **The complete stress relative to the leading stress, uniformly on the annulus.** For every
base flow of the family with a full true cone there is `C ≥ 0` such that for every `q > 0` and
every point `w = (X, η)` of the active annulus `X_a < X < X_b`, `|η| ≤ 1`:
`‖T̂ (q, w) - T₀ w‖ ≤ C q ^ (2 h) ‖T₀ w‖`. The constant may depend on `upper` and `B`; it comes
from compactness and is not computed.

Why it matters: one constant serves the whole open annulus, although the leading stress
vanishes at both edges. The default library has a weighted bound with a negative power of the
edge distance, which does not control the relative error near the edges. This is the estimate
(8.86) of Lei and Ren, Part I, for the base flow of the default library.
Proof idea: take the collar of `exists_outer_sub_le` at the outer edge and apply
`exists_inner_sub_le` up to its inner radius; the larger of the two constants serves both
regions. -/
@[answers perturbation : family]
theorem exists_relative_sub_le (hcone : LeadingStressWeights.FullTrueCone v) (upper : ℝ)
    (B : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 0 < q → ∀ w ∈ annulus W,
      ‖normalizedStress H v upper B (q, w) - leadingStress v w‖ ≤
        C * q ^ (2 * F.data.h) * ‖leadingStress v w‖ := by
  obtain ⟨X₂, hX₂, C₂, hC₂, hout⟩ := exists_outer_sub_le H v
  obtain ⟨C₁, hC₁, hin⟩ := exists_inner_sub_le H v hcone upper B hX₂.2
  refine ⟨max C₁ C₂, hC₁.trans (le_max_left _ _), fun q hq w hw ↦ ?_⟩
  have hQ : 0 ≤ q ^ (2 * F.data.h) := Real.rpow_nonneg hq.le _
  have hn := norm_nonneg (leadingStress v w)
  rcases le_total w.1 X₂ with h | h
  · exact (hin q hq w ((NominalConeAssembly.activeLeft_pos W).trans hw.1.1).le h hw.2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hQ) hn)
  · exact (hout upper B q hq w h hw.1.2 hw.2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hQ) hn)

/-- **The complete stress relative to the leading stress, with the rate `q ^ h`.** For every
base flow of the family with a full true cone there is `C ≥ 0` such that for `0 < q ≤ 1` and
every point `w = (X, η)` of the active annulus `X_a < X < X_b`, `|η| ≤ 1`:
`‖T̂ (q, w) - T₀ w‖ ≤ C q ^ h ‖T₀ w‖`. This is `exists_relative_sub_le` with the same constant,
since `q ^ (2 h) ≤ q ^ h` for `0 < q ≤ 1`. The constant comes from compactness and is not
computed.

Why it matters: `q ^ h` is the rate of the comparisons of the default library, so this is the
form in which the relative bound can stand beside them.
Proof idea: `exists_relative_sub_le` and `q ^ (2 h) ≤ q ^ h` for `0 < q ≤ 1`. -/
theorem exists_relative_sub_le_of_le_one (hcone : LeadingStressWeights.FullTrueCone v) (upper : ℝ)
    (B : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ w ∈ annulus W,
      ‖normalizedStress H v upper B (q, w) - leadingStress v w‖ ≤
        C * q ^ F.data.h * ‖leadingStress v w‖ := by
  obtain ⟨C, hC, hrel⟩ := exists_relative_sub_le H v hcone upper B
  refine ⟨C, hC, fun q hq hq1 w hw ↦ (hrel q hq w hw).trans ?_⟩
  have hpow : q ^ (2 * F.data.h) ≤ q ^ F.data.h :=
    Real.rpow_le_rpow_of_exponent_ge hq hq1 (by linarith [F.data.h_pos])
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hC) (norm_nonneg _)

/-- **The size of the complete stress on the annulus.** For every base flow of the family with a
full true cone there is `C ≥ 0` such that for every `q > 0` and every point `w` of the active
annulus: `‖T̂ (q, w) - T₀ w‖ ≤ C q ^ (2 h) ‖T₀ w‖`, the norm of `T̂ (q, w)` lies between
`(1 - C q ^ (2 h)) ‖T₀ w‖` and `(1 + C q ^ (2 h)) ‖T₀ w‖`, and `T̂ (q, w) ≠ 0` if
`C q ^ (2 h) < 1`. The proof takes the constant of `exists_relative_sub_le`; it is not
computed.

Why it matters: the complete stress has the size of the leading stress, up to the factor
`1 ± C q ^ (2 h)`, at every point of the open annulus.
Proof idea: the triangle inequality with the relative bound; the leading stress does not vanish
in the open annulus on a full true cone. -/
theorem exists_norm_bounds (hcone : LeadingStressWeights.FullTrueCone v) (upper : ℝ) (B : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 0 < q → ∀ w ∈ annulus W,
      ‖normalizedStress H v upper B (q, w) - leadingStress v w‖ ≤
        C * q ^ (2 * F.data.h) * ‖leadingStress v w‖ ∧
      (1 - C * q ^ (2 * F.data.h)) * ‖leadingStress v w‖ ≤
        ‖normalizedStress H v upper B (q, w)‖ ∧
      ‖normalizedStress H v upper B (q, w)‖ ≤
        (1 + C * q ^ (2 * F.data.h)) * ‖leadingStress v w‖ ∧
      (C * q ^ (2 * F.data.h) < 1 → normalizedStress H v upper B (q, w) ≠ 0) := by
  obtain ⟨C, hC, hrel⟩ := exists_relative_sub_le H v hcone upper B
  refine ⟨C, hC, fun q hq w hw ↦ ?_⟩
  have h := hrel q hq w hw
  have hlow : (1 - C * q ^ (2 * F.data.h)) * ‖leadingStress v w‖ ≤
      ‖normalizedStress H v upper B (q, w)‖ := by
    have h1 := norm_sub_norm_le (leadingStress v w) (normalizedStress H v upper B (q, w))
    rw [norm_sub_rev] at h1
    linarith
  have hup : ‖normalizedStress H v upper B (q, w)‖ ≤
      (1 + C * q ^ (2 * F.data.h)) * ‖leadingStress v w‖ := by
    have h1 := norm_sub_norm_le (normalizedStress H v upper B (q, w)) (leadingStress v w)
    linarith
  refine ⟨h, hlow, hup, fun hlt hzero ↦ ?_⟩
  have hpos : 0 < ‖leadingStress v w‖ :=
    norm_pos_iff.mpr (LeadingStressWeights.stress_ne_zero v hcone hw.1.1 hw.1.2 hw.2)
  rw [hzero, norm_zero] at hlow
  have hp := mul_pos (sub_pos.mpr hlt) hpos
  linarith

/-- **The complete stress does not vanish in the annulus for small `q`.** For every base flow of
the family with a full true cone there is `q₀` with `0 < q₀ ≤ 1` such that for `0 < q ≤ q₀` and
every point `w` of the active annulus: `‖T₀ w‖ / 2 ≤ ‖T̂ (q, w)‖` and `T̂ (q, w) ≠ 0`. With the
constant `C` of `exists_relative_sub_le`, the proof takes `q₀ = (2 (C + 1)) ^ (-1 / (2 h))`;
`C` is not computed, so `q₀` is not computed either.

Why it matters: for small `q` the complete stress of the base flow does not vanish in the open
annulus, and it is at least half of the leading stress there. The admissible cone of
`NavierStokes.LeiRen.CompleteCone` contains the condition that the complete stress does not
vanish.
Proof idea: for `q ≤ q₀` the factor `C q ^ (2 h)` is at most `1/2`, and `exists_norm_bounds`
gives both claims. -/
@[answers perturbation : family]
theorem exists_ne_zero (hcone : LeadingStressWeights.FullTrueCone v) (upper : ℝ) (B : ℕ) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ ≤ 1 ∧ ∀ q : ℝ, 0 < q → q ≤ q₀ → ∀ w ∈ annulus W,
      ‖leadingStress v w‖ / 2 ≤ ‖normalizedStress H v upper B (q, w)‖ ∧
      normalizedStress H v upper B (q, w) ≠ 0 := by
  obtain ⟨C, hC, hb⟩ := exists_norm_bounds H v hcone upper B
  have hh := F.data.h_pos
  have hh2 : 0 < 2 * F.data.h := by positivity
  have hr0 : 0 < 1 / (2 * (C + 1)) := by positivity
  have hr1 : 1 / (2 * (C + 1)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have hq₀ : (1 / (2 * (C + 1))) ^ (1 / (2 * F.data.h)) ≤ 1 :=
    Real.rpow_le_one hr0.le hr1 (by positivity)
  refine ⟨(1 / (2 * (C + 1))) ^ (1 / (2 * F.data.h)), Real.rpow_pos_of_pos hr0 _, hq₀,
    fun q hq hq0 w hw ↦ ?_⟩
  have hpow : q ^ (2 * F.data.h) ≤ 1 / (2 * (C + 1)) := by
    calc q ^ (2 * F.data.h)
        ≤ ((1 / (2 * (C + 1))) ^ (1 / (2 * F.data.h))) ^ (2 * F.data.h) :=
          Real.rpow_le_rpow hq.le hq0 hh2.le
      _ = 1 / (2 * (C + 1)) := by
          rw [← Real.rpow_mul hr0.le, one_div_mul_cancel hh2.ne', Real.rpow_one]
  have hCq : C * q ^ (2 * F.data.h) ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left hpow hC).trans ?_
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨-, hlow, -, hne⟩ := hb q hq w hw
  refine ⟨?_, hne (by linarith)⟩
  have hp := mul_nonneg (sub_nonneg.mpr hCq) (norm_nonneg (leadingStress v w))
  linarith

end Base

/-! ### The profile of the construction -/

/-- **The complete stress of the base flow of the construction relative to its leading stress.**
`exists_relative_sub_le` for the profile `SelectedPrimary.profile` of the construction of
Theorem 1.1, whose full true cone is a field of `NavierStokes.AnnularSlowBase.ProfileData`, with
`upper = SelectedPrimary.upper` and every `B` (the construction uses
`B = SelectedCandidateConstruction.selectedBudget`): there is `C ≥ 0` such that for every
`q > 0` and every point `w` of the active annulus `‖T̂ (q, w) - T₀ w‖ ≤ C q ^ (2 h) ‖T₀ w‖`. This
is a statement about the base flow alone, not about the flow of Theorem 1.1. The constant is not
computed.

Why it matters: the hypothesis of a full true cone holds for the profile that the construction
selects, so the relative bound is a statement about the base flow of Theorem 1.1.
Proof idea: `exists_relative_sub_le` with the full true cone of the selected profile. -/
@[answers perturbation : construction]
theorem selected_exists_relative_sub_le (B : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 0 < q → ∀ w ∈ annulus SelectedPrimary.nominal,
      ‖normalizedStress SelectedPrimary.certificate SelectedPrimary.modulation
          SelectedPrimary.upper B (q, w) - leadingStress SelectedPrimary.modulation w‖ ≤
        C * q ^ (2 * SelectedPrimary.h) * ‖leadingStress SelectedPrimary.modulation w‖ :=
  exists_relative_sub_le SelectedPrimary.certificate SelectedPrimary.modulation
    SelectedPrimary.profile.fullTrueCone SelectedPrimary.upper B

/-- **The complete stress of the base flow of the construction relative to its leading stress,
with the rate `q ^ h`.** `exists_relative_sub_le_of_le_one` for the profile
`SelectedPrimary.profile` of the construction of Theorem 1.1, with
`upper = SelectedPrimary.upper` and every `B`: there is `C ≥ 0` such that for `0 < q ≤ 1` and
every point `w` of the active annulus `‖T̂ (q, w) - T₀ w‖ ≤ C q ^ h ‖T₀ w‖`. This is a statement
about the base flow alone, not about the flow of Theorem 1.1. The constant is not computed.

Why it matters: it is the relative bound with the rate `q ^ h` for the base flow of the
construction.
Proof idea: `exists_relative_sub_le_of_le_one` with the full true cone of the selected
profile. -/
theorem selected_exists_relative_sub_le_of_le_one (B : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 0 < q → q ≤ 1 → ∀ w ∈ annulus SelectedPrimary.nominal,
      ‖normalizedStress SelectedPrimary.certificate SelectedPrimary.modulation
          SelectedPrimary.upper B (q, w) - leadingStress SelectedPrimary.modulation w‖ ≤
        C * q ^ SelectedPrimary.h * ‖leadingStress SelectedPrimary.modulation w‖ :=
  exists_relative_sub_le_of_le_one SelectedPrimary.certificate SelectedPrimary.modulation
    SelectedPrimary.profile.fullTrueCone SelectedPrimary.upper B

/-- **The complete stress of the base flow of the construction does not vanish in the annulus
for small `q`.** `exists_ne_zero` for the profile `SelectedPrimary.profile` of the construction
of Theorem 1.1, with `upper = SelectedPrimary.upper` and every `B`: there is `q₀` with
`0 < q₀ ≤ 1` such that for `0 < q ≤ q₀` and every point `w` of the active annulus
`‖T₀ w‖ / 2 ≤ ‖T̂ (q, w)‖` and `T̂ (q, w) ≠ 0`. This is a statement about the base flow alone,
not about the flow of Theorem 1.1. The number `q₀` is not computed.

Why it matters: for small `q` the complete stress of the base flow of the construction does not
vanish in the open annulus.
Proof idea: `exists_ne_zero` with the full true cone of the selected profile. -/
theorem selected_exists_ne_zero (B : ℕ) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ q₀ ≤ 1 ∧ ∀ q : ℝ, 0 < q → q ≤ q₀ →
      ∀ w ∈ annulus SelectedPrimary.nominal,
        ‖leadingStress SelectedPrimary.modulation w‖ / 2 ≤
          ‖normalizedStress SelectedPrimary.certificate SelectedPrimary.modulation
            SelectedPrimary.upper B (q, w)‖ ∧
        normalizedStress SelectedPrimary.certificate SelectedPrimary.modulation
          SelectedPrimary.upper B (q, w) ≠ 0 :=
  exists_ne_zero SelectedPrimary.certificate SelectedPrimary.modulation
    SelectedPrimary.profile.fullTrueCone SelectedPrimary.upper B

end NavierStokes.LeiRen.RelativeStress

end
