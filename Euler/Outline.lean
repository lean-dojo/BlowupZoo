/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Mean
public import Euler.Breakdown
public import Euler.Breakdown.C1Limsup
import Euler.LocalTheory.Continuation.Nontriviality
public import Euler.LocalTheory.Continuation.BKM.Basic
public import Euler.LocalTheory.Continuation.Existence

-- OpenAI's sources state no copyright holder (see NOTICE), so the header above has no copyright
-- line in Mathlib's form.
set_option linter.style.header false

/-!
# Outline of the proof of Theorem 1.1

Theorem 1.1 of the Euler paper gives a smooth, compactly supported, divergence-free initial
velocity `u₀` on `ℝ³` whose smooth Euler solution has a finite maximal lifespan `T*`, with
`limsup_{t ↑ T*} ‖∇u(t)‖_∞ = ∞` and `∫₀^{T*} ‖curl u(t)‖_∞ dt = ∞`. The theorem
`EulerPacketInduction.initialDatum_blowup` states it for the constructed datum and proves it from
the results of the steps of the proof, which follow the order of §2.3 of the paper. The Comparator
solution `Euler.Comparator.Solution` uses it through `Euler.Breakdown.FiniteLifespan`. This is
OpenAI's unforced Euler blowup; the forced Euler blowup of Alpöge and Buckmaster is the library
`EulerBlowup`.

## How it works

We construct exact smooth odd Euler solutions `U_j` on nested time intervals: each child `U_j` is
its parent `U_{j-1}` plus a localized oscillation of high frequency, a packet, and the corrections
that make the sum an exact solution (§2). Craik and Criminale constructed exact waves on affine
background flows and Fabijonas and Holm proposed iterated superpositions of such waves, but Le Dizès
and Leblanc showed that these generally satisfy the equations only along a single trajectory, which
prevents their use as the background of the next iteration. The paper corrects each packet to an
exact smooth Euler solution (Proposition 3.1) and shows that its new gradient can amplify the next
packet (Proposition 4.1). Along the particle trajectories of the parent, the phase gradient `m` and
the velocity amplitude `v` of a packet obey the linear system (2.4), the leading equations that
Lifschitz and Hameiri and Friedlander and Vishik studied, and we use it to select packets whose
velocity gradients grow. The parents are odd, so the origin is a fixed trajectory, and there the
parent gradient contains a rank-one shear `h q pᵀ` that rotates `m` and amplifies `v`; Córdoba and
Martínez-Zoroa also use a vorticity layer to amplify a more localized layer in a forced
Euler construction. To build a packet we treat its phase as an independent angle and expand its
velocity in inverse powers of the frequency `k`: the mean inverse of §3.3 and the transverse inverse
of §3.4 cancel the coefficients one order at a time, and Lemma 3.2 bounds their derivatives.
Lemma 3.3 removes the remaining error with a correction that vanishes at time zero (§3.6).
Proposition 3.1 records what the iteration uses from the exact solution: its gradient and pressure
Hessian are those of the parent plus rank-one increments and small errors, its particle map obeys
factorial bounds, and its initial increment is small in every Sobolev norm. By Proposition 4.1 (§4),
the parent shear makes the transverse velocity grow by the factor `exp(b₀/√β)` before the target
time `t_j`, the sign `m · Mv > 0` of (4.9) holds after a short initial part of the amplification, so
that the large positive part of the profile derivative contributes a negative semidefinite leading
pressure increment, and at `t_j` the directions `m/|m|` and `v/|v|` form a frame of the same form
for the next packet. The amplitude of the packet is chosen so that its leading gradient at `t_j` is
the next shear (4.13). In §5 we choose the scales so that the exponentially small factor of the
history comparison (4.12) outweighs the parent bounds and the derivatives that the frequencies
introduce: the initial increments are summable in every Sobolev norm, while the central gradients
`|∇U_j(t_j, 0)|` tend to infinity. In §6 the initial data converge to a smooth, compactly supported,
divergence-free datum `u₀`. If its solution existed on the whole base horizon, which contains every
target time, stability would keep it close to every `U_j` up to `t_j`, against the growing
gradients, so `T*(u₀)` is finite. A bounded gradient near `T*`, or a finite vorticity integral,
would continue the solution past `T*`: this is the continuation argument of Beale, Kato and Majda,
which the paper proves in §6.3.

## The steps, in the order of §2.3

1. The packets (§3.3–§3.6, Lemmas 3.2 and 3.3, Proposition 3.1). `Euler.Mean` and
   `Euler.Transverse` are the inverses (3.19) and (3.29) of the mean and transverse problems, with
   the bounds `Euler.MeanPacketProvider.SobolevData.path_envelope_bounds` (Lemma 3.2(a)) and
   the six component estimates in `Euler.TransversePacketJoin.Budget` (Lemma 3.2(b) for
   `t₀ > 0`). In
   `Euler.Correction`, `Euler.DriftGlobalInviscidGevrey.exists_inviscid_correction` is Lemma 3.3
   at one Sobolev order. In `Euler.Packets`,
   `Euler.ParentPacketFrames.LabelData.joined_uniform_child` and, for a packet without history,
   `Euler.ParentPacketFrames.LabelData.forward_uniform_child` are Claims 1 and 2: the
   increments (3.13)–(3.14) of the gradient and the pressure Hessian up to `O(k^{-1/4})`, and the
   particle-map bounds (3.16). `Euler.PacketInitial.Input.initial_bounds` is the bound (3.17) on
   the initial increment `u_high,0 + u_mean,0`, whose parts are supported in `|a| ≤ ℓ/2` and
   `|a| ≤ 2` (`Euler.PacketTerminalDatum.initializedInitialHigh_support` and
   `Euler.PacketTerminalDatum.initializedInitialMean_support`).
2. The amplification (§4, Proposition 4.1).
   `Euler.PacketMovingFrame.PhysicalGeometryData.exists_geometry` (`Euler.Amplification`) gives
   the pressure sign (4.9), the size comparison (4.12) after activation and the propagator
   bound that Proposition 3.1 assumes in §3.2 (iii), and
   `Euler.PacketMovingFrame.PhysicalGeometryConclusion.next_frame` is the transfer (4.10) of the
   frame to the target time.
3. The construction (§5, `Euler.Construction`).
   `Euler.PacketInductionScales.exists_scales` chooses the scales (5.3) of §5.2, §5.3 and §5.5,
   fixed as `EulerPacketInduction.constructionScales`; they make the base horizon `S_base` at
   most one. The structure `EulerPacketInduction.Stage` is the invariant of §5.4,
   `Euler.PacketInductionScales.Scales.firstStage` is the first packet over the base flow (§5.1,
   §5.6), and `EulerPacketInduction.Stage.successor` is the inductive step of §5.7, which applies
   Proposition 4.1 and then Proposition 3.1 through
   `Euler.ParentPacketFrames.exists_geometryForwardChoice` or
   `Euler.ParentPacketFrames.exists_geometryJoinedChoice`. The central gradients of the family
   `EulerPacketInduction.packets` tend to infinity (`EulerPacketInduction.packets_gradient_atTop`).
4. The limiting datum (§6.1, `Euler.Breakdown`). The initial velocities converge in every `H^s`
   (`EulerPacketInduction.tendsto_derivativeSum_sub_initialDatum`) to
   `EulerPacketInduction.initialDatum`, which is smooth, supported in the closed ball of radius 2
   (`EulerPacketInduction.initialDatum_support`) and divergence free
   (`EulerPacketInduction.initialDatum_divergence`).
5. The breakdown (§6.2, `Euler.Breakdown`). No Euler evolution of the limit lives on the whole
   base horizon (`EulerPacketInduction.initialDatum_no_base`), since its gradient at the origin
   would follow the stage gradients to infinity. With local existence
   (`EulerPacketInduction.initialDatum_local`) this gives the finite lifespan
   `EulerPacketInduction.lifespan` with `0 < T* ≤ S_base` (`EulerPacketInduction.lifespan_le_base`,
   the bound (6.6)). The zero field has a solution on every interval, so `u₀ ≠ 0`
   (`EulerOrdinarySobolev.FiniteLifespan.initial_nonzero`,
   `Euler.LocalTheory.Continuation.Nontriviality`).
6. The lifespan (§6.3). A smooth solution exists on `[0, T]` exactly when `0 < T < T*`
   (`EulerOrdinarySobolev.FiniteLifespan.hasScalarEulerEvolution_iff`,
   `Euler.LocalTheory.Continuation.Existence`). At `T*` the gradient is unbounded
   (`EulerOrdinarySobolev.FiniteLifespan.maximalGradientNorm_limsup`, `Euler.Breakdown.C1Limsup`),
   and with the logarithmic bound (6.7) (`EulerOrdinarySobolev.logarithmic_gradient_bound`) the
   vorticity integral diverges (`EulerOrdinarySobolev.FiniteLifespan.vorticity_lintegral_eq_top`,
   `Euler.LocalTheory.Continuation.BKM.Basic`).

Steps 1 to 3 build the objects: `Stage.successor` applies Propositions 4.1 and 3.1 to define each
stage, and `initialDatum` and `lifespan` are defined from the stages. The proof of
`EulerPacketInduction.initialDatum_blowup` therefore starts from the scale bound of step 3 and
then uses the results of steps 4 to 6, in this order. `Euler.Breakdown.FiniteLifespan` derives
from it the three facts that `Euler.Comparator.Solution` uses by name.

## Main definitions

* `EulerPacketInduction.initialDatum`: the limiting initial velocity of §6.1.
* `EulerPacketInduction.lifespan`: its finite maximal lifespan.

## Main results

* `EulerPacketInduction.initialDatum_blowup`: Theorem 1.1 for the constructed datum.
* `EulerOrdinarySobolev.FiniteLifespan.maximalGradientNorm_limsup`: the gradient norm has
  infinite upper limit at `T*`.
* `EulerOrdinarySobolev.FiniteLifespan.vorticity_lintegral_eq_top`: the vorticity supremum has
  infinite integral over `[0, T*)`, the Beale–Kato–Majda alternative.
* `EulerOrdinarySobolev.FiniteLifespan.hasScalarEulerEvolution_iff`: a smooth solution with
  scalar pressure exists on `[0, T]` exactly when `0 < T < T*`.

## Layout

The directories follow the steps of the proof (§2.3 of the paper), in the paper's order. Each
step directory has a sibling module of the same name that states the step's main result and
describes its subdirectories.

* `Outline`: the proof told step by step, and Theorem 1.1 assembled from the steps.
* `Mean` (§3.3): the mean inverse and the mean bounds of Lemma 3.2.
* `Transverse` (§3.4): the transverse inverse and the transverse bounds of Lemma 3.2.
* `Correction` (§3.6): the inviscid correction of Lemma 3.3.
* `Packets` (§3, Proposition 3.1): the expansion of one packet, its exact solution, and the
  conclusions (3.13)–(3.17) that the later steps use.
* `Amplification` (§4, Proposition 4.1): activation, frame transport, growth and stability of
  the packet in the parent shear, and the frame at the next activation.
* `Construction` (§5): the base flow, the scales, the stage invariant, the first packet and the
  inductive step.
* `Breakdown` (§6): the limiting datum, its finite lifespan and the blowup at `T*`.

Background and transfer:

* `Analysis`: Sobolev, Gevrey and Lebesgue norms, cutoffs, calculus on the lifted cylinder,
  transport, pressure, energy and mollification estimates.
* `LocalTheory`: local existence, stability and continuation of smooth Euler flows, with the
  Beale–Kato–Majda criterion.
* `Comparator`, `Compactness`, `Vorticity`, `Scaling`: the transfer to the reference
  statements. `Euler.Comparator.Solution` proves the final results from the definitions of
  `Euler.Comparator.Definitions`. The reference statement, `ComparatorChallenges/Euler.lean`,
  was written for this project from the Formal Conjectures Navier–Stokes definitions with zero
  viscosity and zero force.

## The original steps

Three steps are proved differently from the paper: the viscous correction of Lemma 3.3 without
heat maximal regularity (`Correction`), the scalar estimates of §4.4 and §4.5 in one normal form
(`Amplification`), and Lemma 3.2 with forms that do not contain the pressure Hessian (`Mean`,
`Transverse`). The proofs they replaced are the library `EulerOriginal` in `Euler/Original/`,
which is not a default target. Its theorems `Euler.Original.exists_global_gevrey_correction` and
`Euler.Original.exists_geometry` are the propositions of
`Euler.DriftGlobalGevreyCorrection.exists_global_gevrey_correction` and
`Euler.PacketMovingFrame.PhysicalGeometryData.exists_geometry`. Its theorems
`Euler.Original.mean_grade_profile_bounds` and `Euler.Original.transverse_corrector_time_bound`
have, after the theorem name, the text of `Euler.MeanPacketProvider.Budget.grade_profile_bounds`
and `Euler.TransversePacketJoin.Budget.corrector_time_bound` and are the original statements:
the original budgets `Euler.MeanPacketProvider.Budget` and `Euler.TransversePacketJoin.Budget`
also bound the derivatives of the pressure Hessian and, for the mean inverse, of the initial
velocity gradient. The default proofs use the Jacobi equation, a hypothesis of both, to remove
the Hessian from the forms, and they still use its pointwise upper bound, for coercivity. The
modules of `EulerOriginal` keep their declaration names, so a module and the default module of
its path clash when they declare a common name.

## Implementation notes

Besides the conclusions of Theorem 1.1, the theorem records that `u₀ ≠ 0`, that `T* ≤ 1`, and
that a smooth solution with scalar pressure exists on `[0, T]` exactly when `0 < T < T*`. The
background results are in `Euler/Analysis` (Sobolev and Gevrey norms, cutoffs, calculus on
`ℝ³ × 𝕋`, transport and pressure estimates) and `Euler/LocalTheory` (local existence, stability
and continuation of smooth Euler flows). `Euler.Comparator.Solution` derives the statements of
`ComparatorChallenges/Euler.lean`, among them `Euler.exists_compact_smooth_euler_singularity`,
from the same steps. With `Euler/Comparator`, `Euler/Compactness`, `Euler/Vorticity` and
`Euler/Scaling`, it also excludes every global solution from the constructed datum in the class
`Euler.EulerExistenceAndSmoothnessR3`.

Routine calculations use SymLean. Its `cas` tactic proves derivatives and algebraic identities of
explicit expressions, such as the quotient derivative inside the arctangent profile in
`Euler.PeriodicProfile.profile_hasDerivAt`, and its `cega` tactic certifies interval bounds, such
as `exp x ≤ 2` on `[0, 1/2]` in `Euler.PacketPerturbation.integral_absorb`.
`Core.CertifiedBounds.euler_reduction_integral_lower`, proved with FloatLib's `interval` tactic,
gives `0.6257391613 < (256/257) tanh(√2)/√2`; with the Sturm comparison of the normal form,
`Euler.PacketGrowth.scalarODE_slope_uniform_lower_rational` turns it into the bound
`V_λ ≥ 0.6257391613 (1 + λ) V₀` of (4.26) after scaled time one.

Namespaces name the mathematical objects, such as `Euler.PacketGrowth`, `Euler.WeightedEnergy`
and `Euler.PacketCylinderField.Coefficient`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Theorem 1.1, Section 2 for the amplification mechanism and the order of the proof,
  and Sections 3 to 6 for the steps.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1).
  The same construction, reorganized. Its Section 1 derives the identities of one layer
  and introduces the stage parameters and clocks, Sections 2 to 5 prove the amplification and the
  target geometry, Sections 6 to 8 construct the history and the forced inverses, Sections 9 to 13
  construct the exact child and its estimates, Section 14 connects the two, Sections 15 to 17 choose
  the parameters, build the seed and close the induction, and Propositions 18.7, 19.8 and 20.12
  prove the theorem.
* J. T. Beale, T. Kato and A. Majda, *Remarks on the breakdown of smooth solutions for the 3-D Euler
  equations*, Comm. Math. Phys. 94 (1984), no. 1, 61–66,
  [doi:10.1007/BF01212349](https://doi.org/10.1007/BF01212349).
  The maximum norm of the vorticity controls the breakdown of smooth solutions: the continuation
  criterion stated in Section 1.1 of OpenAI's paper; the vorticity argument of its Section 6.3 is of
  this kind.
* T. Kato, *Nonstationary flows of viscous and ideal fluids in R³*, J. Funct. Anal. 9 (1972), no. 3,
  296–305, [doi:10.1016/0022-1236(72)90003-1](https://doi.org/10.1016/0022-1236(72)90003-1).
  Local existence of smooth solutions, `T*(u₀) > 0`, as cited in Section 1 of OpenAI's paper.
* A. D. D. Craik and W. O. Criminale, *Evolution of wavelike disturbances in shear flows: a class of
  exact solutions of the Navier–Stokes equations*, Proc. R. Soc. Lond. A 406 (1986), no. 1830,
  13–26, [doi:10.1098/rspa.1986.0061](https://doi.org/10.1098/rspa.1986.0061).
  Exact finite-amplitude waves on affine background flows (Section 1.1 of OpenAI's paper).
* B. R. Fabijonas and D. D. Holm, *Multi-frequency Craik–Criminale solutions of the Navier–Stokes
  equations*, [arXiv:nlin/0304049v2](https://arxiv.org/abs/nlin/0304049v2).
  Iterated superpositions of such waves (Section 1.1 of OpenAI's paper).
* S. Le Dizès and S. Leblanc, *Note on ‘Multi-frequency Craik–Criminale solutions of the
  Navier–Stokes equations’ by B. R. Fabijonas and D. D. Holm*, J. Fluid Mech. 550 (2006), 43–50,
  [doi:10.1017/S0022112005007949](https://doi.org/10.1017/S0022112005007949).
  These superpositions generally satisfy the equations only along a single trajectory (Section 1.1
  of OpenAI's paper).
* A. Lifschitz and E. Hameiri, *Local stability conditions in fluid dynamics*,
  Phys. Fluids A 3 (1991), no. 11, 2644–2651,
  [doi:10.1063/1.858153](https://doi.org/10.1063/1.858153).
  The WKB method for rapidly oscillating data, with transport equations along the flow whose
  unbounded solutions give instability; Section 1.1 of OpenAI's paper cites it for the leading
  equations for the phase gradient and the velocity amplitude perpendicular to it, which it writes
  as the linear system (2.4).
* S. Friedlander and M. M. Vishik, *Instability criteria for the flow of an inviscid incompressible
  fluid*, Phys. Rev. Lett. 66 (1991), no. 17, 2204–2206,
  [doi:10.1103/PhysRevLett.66.2204](https://doi.org/10.1103/PhysRevLett.66.2204).
  A lower bound on the growth rate of small perturbations of a steady ideal flow, and local
  instability criteria from it; Section 1.1 of OpenAI's paper cites it with Lifschitz and Hameiri
  for the same leading equations, the linear system (2.4).
* D. Córdoba and L. Martínez-Zoroa, *Blow-up for the incompressible 3D-Euler equations with uniform
  C^{1,1/2-ε} ∩ L² force*, [arXiv:2309.08495v1](https://arxiv.org/abs/2309.08495v1).
  Section 1.2, a vorticity layer amplifying a more localized layer in a forced Euler construction
  (Section 2.1 of OpenAI's paper).
-/

public section

noncomputable section

namespace EulerPacketInduction

open Set Filter MeasureTheory EulerSmoothLimit EulerOrdinarySobolev
open Euler.PacketBaseGuardScales (baseHorizon)
open scoped ContDiff

/-- **Theorem 1.1** for the constructed datum `u₀ = initialDatum`.

The datum is smooth, compactly supported, divergence free and nonzero, so it lies in the class
(1.2). Its maximal lifespan `T* = lifespan.duration` satisfies `0 < T* ≤ 1`, and a smooth solution
from `u₀` exists on `[0, T]` exactly when `0 < T < T*`. For the maximal solution `u` on `[0, T*)`,
`lifespan.maximalGradientNorm t` is `‖∇u(t)‖_∞`, `lifespan.maximalVorticityDensity t` is
`‖curl u(t)‖_∞`, and `lifespan.endpointFilter` is the limit `t ↑ T*`. The last two conclusions
are `limsup_{t ↑ T*} ‖∇u(t)‖_∞ = ∞` and `∫₀^{T*} ‖curl u(t)‖_∞ dt = ∞`. -/
theorem initialDatum_blowup :
    ContDiff ℝ ∞ initialDatum.field ∧ HasCompactSupport initialDatum.field ∧
      (∀ x, divergence initialDatum.field x = 0) ∧ initialDatum.field ≠ 0 ∧
      0 < lifespan.duration ∧ lifespan.duration ≤ 1 ∧
      (∀ T, HasScalarEulerEvolution initialDatum T ↔ 0 < T ∧ T < lifespan.duration) ∧
      Filter.limsup (fun t : lifespan.Time ↦ ENNReal.ofReal (lifespan.maximalGradientNorm t))
        lifespan.endpointFilter = ⊤ ∧
      (∫⁻ t in Ico (0 : ℝ) lifespan.duration,
        ENNReal.ofReal (lifespan.maximalVorticityDensity t)) = ⊤ := by
  -- Step 3, the construction: the scales make the base horizon `S_base` at most one.
  have hscales : baseHorizon constructionScales.J constructionScales.X ≤ 1 :=
    constructionScales.time_small
  -- Step 4, the limiting datum: smooth, supported in the closed ball of radius 2, divergence free.
  have hsmooth : ContDiff ℝ ∞ initialDatum.field := initialDatum.smooth
  have hsupp : tsupport initialDatum.field ⊆ Metric.closedBall 0 2 := initialDatum_support
  have hcompact : HasCompactSupport initialDatum.field :=
    (isCompact_closedBall (0 : ℝ^3) 2).of_isClosed_subset (isClosed_tsupport _) hsupp
  have hdiv : ∀ x, divergence initialDatum.field x = 0 := initialDatum_divergence
  -- Step 5, the breakdown: the finite lifespan `0 < T* ≤ S_base`, and `u₀ ≠ 0`.
  have hpos : 0 < lifespan.duration := lifespan.duration_pos
  have hbase : lifespan.duration ≤ baseHorizon constructionScales.J constructionScales.X :=
    lifespan_le_base
  have hne : initialDatum.field ≠ 0 := lifespan.initial_nonzero
  -- Step 6, the lifespan: existence exactly below `T*`, and the two blowup criteria at `T*`.
  have hiff : ∀ T, HasScalarEulerEvolution initialDatum T ↔ 0 < T ∧ T < lifespan.duration :=
    lifespan.hasScalarEulerEvolution_iff
  have hgrad : Filter.limsup
      (fun t : lifespan.Time ↦ ENNReal.ofReal (lifespan.maximalGradientNorm t))
      lifespan.endpointFilter = ⊤ :=
    lifespan.maximalGradientNorm_limsup
  have hvort : (∫⁻ t in Ico (0 : ℝ) lifespan.duration,
      ENNReal.ofReal (lifespan.maximalVorticityDensity t)) = ⊤ :=
    lifespan.vorticity_lintegral_eq_top
  exact ⟨hsmooth, hcompact, hdiv, hne, hpos, hbase.trans hscales, hiff, hgrad, hvort⟩

end EulerPacketInduction
