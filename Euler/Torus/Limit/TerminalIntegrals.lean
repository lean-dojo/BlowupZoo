/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalIntegrals.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Affine.WaveCurl
public import Euler.Torus.Limit.Maximality
public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# From a solution with its terminal properties to the statement of Theorem 1.1

The clauses of the final statement on the datum, on maximality and on the gradient integral follow
from the others. `TorusEuler.theorem11Witness_of_solution_and_terminal_bounds` proves
`EulerSingularityWitness (u 0) T u p` for a bounded odd Euler solution `(u, p)` on `[0, T)` with
`‖curl (u t) 0‖ → ∞`, limits of `u` and `∂ₜu` away from the lattice, and an infinite vorticity
integral. The gradient integral comes from
`TorusEuler.gradientIntegral_eq_top_of_curlIntegral_eq_top`, and
`Euler.Torus.Limit.InductiveStages` applies the theorem to the limit of the stages.

## Motivation

Which facts about a solution suffice for all the conclusions of Theorem 1.1, as the statement
file lists them? Seven do: the solution is a smooth periodic Euler solution on `[0, T)`, it is
odd, its velocity is bounded, its vorticity at the origin tends to infinity, the velocity and
its time derivative have limits away from the lattice, and the vorticity integral is infinite.
This module derives the remaining clauses: the properties of the datum, the maximality, and the
divergence of the gradient integral, which is the last assertion of Corollary 8.3 of the paper
(Section 8.2).
Questions `euler-blowup` and `euler-singular-time` of the site.

## The idea

The datum is `u 0`. The time zero belongs to `[0, T)`, so the datum is smooth, periodic and
divergence free because the solution is, and it is odd because every time slice is. Maximality
follows from the blowup of the vorticity at the origin. For the gradient integral, the curl is
a linear function of the gradient, so `|curl v(x)| ≤ A |∇v(x)|` with `A` the norm of that linear
map. The same inequality holds for the essential suprema over the cell. If the integral of the
sup norm of `∇u` were finite, the integral of the sup norm of `curl u` would be finite.

## Main results

* **all** `TorusEuler.theorem11Witness_of_solution_and_terminal_bounds`: for every smooth
  periodic Euler solution `(u, p)` on `[0, T)` such that `u t` is odd for `t ∈ [0, T)`, the sup
  norm of `u t` is bounded on `[0, T)`, `|curl u(t, 0)| → ∞` as `t ↑ T`, the fields `u` and
  `timeDerivative T u` have limits away from the lattice, and the integral of the sup norm of
  `curl u` over `[0, T)` is infinite: `EulerSingularityWitness (u 0) T u p` holds.
* **all** `TorusEuler.finiteTimeSingularity_of_solution_and_terminal_bounds`: under the same
  hypotheses the proposition `FiniteTimeSingularity` holds.
* **lemma** `TorusEuler.gradientIntegral_eq_top_of_curlIntegral_eq_top`: for every velocity `u`
  and every `T`: if the integral over `[0, T)` of `torusLInf (curl (u t))` is infinite, so is
  that of `torusLInf (fderiv ℝ (u t))`.
* **lemma** `TorusEuler.torusLInf_curl_le`: for every `v`,
  `torusLInf (curl v) ≤ ‖curlOfDerivativeCLM‖ * torusLInf (fderiv ℝ v)`.
* **definition** `TorusEuler.curlOfDerivativeCLM`: the curl as a bounded linear map of the
  velocity gradient.

## Relations

Maximality is `TorusEuler.IsEulerSolution.isMaximal_of_tendsto_curl_atTop`
(`Euler.Torus.Limit.Maximality`); the homogeneity of the curl is
`TorusEuler.curlOfDerivative_smul` (`Euler.Torus.Affine.WaveCurl`).
`TorusEuler.exists_theorem11Witness_of_inductiveEulerStages`
(`Euler.Torus.Limit.InductiveStages`) applies the first theorem to the limit of the
stages, and `TorusEuler.finiteTimeSingularity_of_quantitative_activation_bounds`
(`Euler.Torus.Limit.TerminalVorticityTransfer`) applies the second. The map `curlOfDerivativeCLM`
is used wherever the curl of a gradient is estimated, in this folder
(`Euler.Torus.Limit.InductiveVorticityBounds`) and in the folders `Hierarchy/` and `Launch/`.

## What stays open

The seven properties are hypotheses. They are proved for the limit of the stages in the other
modules of this folder and put together in `Euler.Torus.Limit.InductiveStages`. The
gradient integral is derived from the vorticity integral; no separate lower bound for the
gradient is proved.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TorusEuler

/-- Curl as a bounded linear function of the velocity gradient: the map `curlOfDerivative` of
the statement file, which reads the curl off the matrix of a gradient, as a continuous linear
map on the linear maps of `ℝ³`. Its operator norm is the constant in `|curl v| ≤ A |∇v|`, and it
appears in the lower bound for the vorticity at the origin. -/
noncomputable def curlOfDerivativeCLM : (Vec3 →L[ℝ] Vec3) →L[ℝ] Vec3 where
  toFun := curlOfDerivative
  map_add' D₁ D₂ := by
    ext i
    fin_cases i <;> simp [curlOfDerivative] <;> ring
  map_smul' c D := curlOfDerivative_smul c D
  cont := continuous_curlOfDerivative

/-- The sup norm of the vorticity over the cell is at most `‖curlOfDerivativeCLM‖` times the sup
norm of the gradient, for every field `v`; both sup norms are essential suprema with values in
`[0, ∞]`. The proof is the pointwise bound `‖curl v x‖ ≤ ‖curlOfDerivativeCLM‖ ‖fderiv ℝ v x‖`. -/
theorem torusLInf_curl_le (v : Vec3 → Vec3) :
    torusLInf (curl v) ≤ ENNReal.ofReal ‖curlOfDerivativeCLM‖ * torusLInf (fderiv ℝ v) := by
  refine eLpNormEssSup_le_nnreal_smul_eLpNormEssSup_of_ae_le_mul'
    (Eventually.of_forall fun x => ?_)
  have h : ‖curl v x‖ ≤ ‖curlOfDerivativeCLM‖ * ‖fderiv ℝ v x‖ :=
    curlOfDerivativeCLM.le_opNorm (fderiv ℝ v x)
  simpa only [ENNReal.ofReal_mul (norm_nonneg curlOfDerivativeCLM),
    ofReal_norm (curl v x), ofReal_norm (fderiv ℝ v x)] using ENNReal.ofReal_le_ofReal h

/-- The second integral conclusion of Corollary 8.3 follows from curl divergence in time: for
every velocity `u` and every `T`, if the integral over `[0, T)` of `torusLInf (curl (u t))` is
infinite, then the integral over `[0, T)` of `torusLInf (fderiv ℝ (u t))` is infinite. This gives
the first of the two integrals of Theorem 1.1 from the second. The proof integrates
`torusLInf_curl_le`: a finite gradient integral would bound the vorticity integral. -/
theorem gradientIntegral_eq_top_of_curlIntegral_eq_top {T : ℝ} {u : Velocity}
    (hcurl : (∫⁻ t in Ico 0 T, torusLInf (curl (u t))) = ⊤) :
    (∫⁻ t in Ico 0 T, torusLInf (fderiv ℝ (u t))) = ⊤ := by
  by_contra hgrad
  have hbound : (∫⁻ t in Ico 0 T, torusLInf (curl (u t))) ≤
      ∫⁻ t in Ico 0 T, ENNReal.ofReal ‖curlOfDerivativeCLM‖ * torusLInf (fderiv ℝ (u t)) :=
    lintegral_mono fun t => torusLInf_curl_le (u t)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hcurl] at hbound
  exact (not_le_of_gt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.2 hgrad))) hbound

/-- Certify the exact solution used in the terminal bounds.

Let `(u, p)` be a smooth periodic Euler solution on `[0, T)` (`IsEulerSolution T u p`). Suppose
that `u t` is odd for every `t ∈ [0, T)`; that `torusLInf (u t)` is bounded on `[0, T)`; that
`‖curl (u t) 0‖ → ∞` as `t ↑ T`; that `u` and `timeDerivative T u` have limits away from the
lattice at `T`; and that the integral over `[0, T)` of `torusLInf (curl (u t))` is infinite.
Then `EulerSingularityWitness (u 0) T u p` holds, that is, all conclusions of Theorem 1.1 for the
datum `u 0`. The limit theorem ends with this step. The proof reads the properties of the datum
off the solution at time zero, takes maximality from `isMaximal_of_tendsto_curl_atTop` and the
gradient integral from `gradientIntegral_eq_top_of_curlIntegral_eq_top`. -/
theorem theorem11Witness_of_solution_and_terminal_bounds {T : ℝ} {u : Velocity} {p : Pressure}
    (hu : IsEulerSolution T u p)
    (hodd : ∀ t ∈ Ico 0 T, Function.Odd (u t))
    (hbounded : ∃ C : ℝ, ∀ t ∈ Ico 0 T, torusLInf (u t) ≤ ENNReal.ofReal C)
    (hcentral : Tendsto (fun t => ‖curl (u t) 0‖) (𝓝[Ico 0 T] T) atTop)
    (huLimit : HasOffOriginLimits T u) (hdtLimit : HasOffOriginLimits T (timeDerivative T u))
    (hcurl : (∫⁻ t in Ico 0 T, torusLInf (curl (u t))) = ⊤) : EulerSingularityWitness (u 0) T u p := by
  have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hu.time_pos⟩
  exact ⟨hu.contDiff_velocity_slice h0, hu.periodic_velocity 0 h0, hodd 0 h0,
    hu.incompressible 0 h0, hu.isMaximal_of_tendsto_curl_atTop hcentral, rfl, hodd,
    gradientIntegral_eq_top_of_curlIntegral_eq_top hcurl, hcurl, hbounded, hcentral, huLimit, hdtLimit⟩

/-- Assembles Theorem 1.1 from a constructed solution and its terminal bounds: under the
hypotheses of `theorem11Witness_of_solution_and_terminal_bounds` the proposition
`FiniteTimeSingularity` holds, with the datum `u 0`, the time `T` and the solution `(u, p)` as the
witness. `finiteTimeSingularity_of_quantitative_activation_bounds` ends with this step. -/
theorem finiteTimeSingularity_of_solution_and_terminal_bounds {T : ℝ} {u : Velocity} {p : Pressure}
    (hu : IsEulerSolution T u p)
    (hodd : ∀ t ∈ Ico 0 T, Function.Odd (u t))
    (hbounded : ∃ C : ℝ, ∀ t ∈ Ico 0 T, torusLInf (u t) ≤ ENNReal.ofReal C)
    (hcentral : Tendsto (fun t => ‖curl (u t) 0‖) (𝓝[Ico 0 T] T) atTop)
    (huLimit : HasOffOriginLimits T u) (hdtLimit : HasOffOriginLimits T (timeDerivative T u))
    (hcurl : (∫⁻ t in Ico 0 T, torusLInf (curl (u t))) = ⊤) : FiniteTimeSingularity :=
  ⟨u 0, T, u, p, theorem11Witness_of_solution_and_terminal_bounds hu hodd hbounded
    hcentral huLimit hdtLimit hcurl⟩

end TorusEuler
