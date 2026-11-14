/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Gevrey.PeriodicProfile
import Euler.Analysis.Cutoffs.Spatial
public import Euler.Packets.Parent.Data.ParticleInverse
public import Euler.Packets.Parent.Data.JoinedInput
import Euler.Packets.Initialized.Uniform.Child
public import Euler.Packets.Scales.UniversalFrequency
public import Euler.Packets.Parent.Data.ForwardInput
public import Euler.Packets.Forward.Uniform.Child

/-!
# Proposition 3.1: one wave packet over a parent flow

Section 3 of the paper adds one high-frequency wave packet to a smooth odd Euler flow `u` with
pressure `p` and corrects the sum to an exact Euler solution `u_new`. Proposition 3.1 records what
the iteration of §5 needs from `u_new`. Claims 1 and 2 hold over a parent flow `A` with label
data `L`, in one theorem for each kind of activation time `t₀`, and the same theorems build the
next parent. §5 uses them through `Euler.ParentPacketFrames.exists_geometryJoinedChoice` (the
inductive step of §5.7), `Euler.ParentPacketFrames.exists_geometryForwardChoice` (the first normal
stage, §5.4 (ii)) and `Euler.BaseDatum.exists_firstPacketChoice` (the first packet, §5.6).

## How it works

We add the packet in the particle coordinates of the parent, as a velocity `ℓ W(t, y, θ)` at
`x = X(t, ℓy)`, and treat the phase `θ` as an independent periodic variable, restricting to the
graph `θ = k m₀·y` only at the end. We expand `W` in powers of `κ = k⁻¹` and cancel the residual
of (3.8) order by order. Products of zero-mean periodic functions need not have zero mean, so at
each order we solve the mean equation of §3.3 before the transverse equation of §3.4, and a curl
correction keeps the sum exactly divergence free. Lemma 3.2 loses a fixed number of derivatives
per order while the factorial bounds (3.1) keep one growth constant for the whole expansion, so
we can stop after `N_k = ⌊k^ϑ⌋` orders with a residual of size `exp(-0.7 k^ϑ log k)`. Lemma 3.3
removes this residual with a correction that vanishes at time zero, and the initial data keep
the supports of the expansion. The claims come from the leading term: it gives the rank-one
increments of the gradient and of the pressure Hessian (Claim 1); the new particle map is the
parent's composed with the flow of a small transport field on the graph (Claim 2); and the
initial increment is the expansion at time zero (Claim 3).

## The statement

A parent `A : Euler.ParentPacketFrames.Parent` is the particle map `X` of `u` on `[0, T]` (the
paper's `[0, S]`) with localization length `ℓ ∈ (0, 1]` and `det ∇X = 1`. The code works in the
normalized coordinates of §3.2: `A.packetPosition` is `Ξ(t, y) = ℓ⁻¹ X(t, ℓy)`, and
`Euler.ParentPacketFrames.ParticleInverse.normalized` returns the label `y` of a point `Ξ`. Then
`F = ∇_y Ξ`, `M` and `H` are the parent strain and pressure Hessian along the flow (3.5), with
`det F = 1`, `F_t = MF` and `F_tt = -HF` (3.6). The unit phase normal `m₀` is the variable `m` of
the code, the transported normal `m = F⁻ᵀ m₀` (3.7) is `(A.transverseData ..).normal.field`, and
`κ = 1/k`. The hypotheses of §3.2 enter as follows.

* (i) The coefficient bounds come from the label bound (3.15) of
  `Euler.ParentPacketFrames.LabelData`, whose constant `K` is the paper's `K_h`.
* (ii) The quadratic-form bounds and the coercivity condition (3.11) are the fields of
  `Euler.ParentPacketFrames.LowBounds`; its field `small` is (3.11).
* (iii) The propagator bound `C g(t)/g(s')` is the field `propagator` of the transverse budget
  `J.linear` of the packet inputs `J`, and `hprofile` is the amplitude bound `sup αg ≤ P^{c₀}`.

The inputs `J` (`Euler.ParentPacketFrames.JoinedInputs`, `Euler.ParentPacketFrames.ForwardInputs`)
hold the budgets of the mean inverse, of the transverse inverse and of the normal and pressure
coefficients at one common radius. The data bound `P` of the paper is the number `W` of
`Euler.PacketRadiusPolynomial.RadiusPrimitives` (forward branch:
`Euler.PacketForwardRadius.RadiusPrimitives`), which bounds the times and their inverses, the Gram
lower bound, the radii and constants of the budgets, `δ⁻¹` and `‖ξ‖`. The frequency condition
(3.12), `P^Q ≤ k^{ϑ/100}` with `ϑ = 10⁻⁶`, is the hypothesis `hfrequency`,
`uniformConstant * W ^ uniformPower ≤ smallPower k`. The structure
`Euler.PacketSourceFrequency.UniversalFrequency` collects the numerical lower bounds on `k` that do
not depend on the parent.

Under these hypotheses Proposition 3.1 gives a smooth odd exact Euler solution `u_new` with
pressure `p_new`, and three claims.

* Claim 1. At `x = X(t, ℓy)` and `θ = k m₀·y`, uniformly in space and in `t ∈ [0, S]`,
  `∇u_new - ∇u = αχ₁ v ⊗ m f_δ'(θ) + O(k^{-1/4})` (3.13) and
  `∇²p_new - ∇²p = -2αχ₁ (m·Mv) (m ⊗ m)/D_m f_δ'(θ) + O(k^{-1/4})` (3.14).
* Claim 2. If `X` obeys (3.15) with `1 ≤ K_h ≤ P^{c₀}`, the particle map `X_new` of `u_new` obeys
  `Σ_{|I|=n} sup_t ‖∂^I (X_new - id, X_new_t, X_new_tt)‖_{H^s} ≤ (k^{C*})^{n+1} (n!)²` (3.16)
  with `C* = 10(s + 2)`, which is `k^80` for `s = 6`.
* Claim 3. The initial increment splits as `u_high,0 + u_mean,0`, with supports in `|a| ≤ ℓ/2`
  and `|a| ≤ 2` and the `H^m` bounds (3.17). If `t₀ = 0` and `L = 0`, then `u_mean,0 = 0` and
  `u_high,0` is the curl (3.18).

In the conclusions, `χ₁ v` is `Euler.PacketPrimaryFactorization.canonicalVelocity` (forward branch:
`Euler.PacketForwardFactorization.canonicalVelocity`), `f_δ` is `Euler.PeriodicProfile.profile δ`,
and `-2α(m·Mv)/D_m` is `Euler.PacketPrimaryPressure.coefficient` (forward branch:
`Euler.PacketForwardShear.pressureCoefficient`).

## The proof, subsection by subsection

The proof runs through §3.1–§3.9 of the paper.

* §3.1. The shift convention (3.1) is the majorant `Euler.Gevrey.majorant R d n`, equal to
  `R^{n+d} ((n+d)!)²`. The cutoff `χ₁` is `Euler.SpatialCutoffs.innerCutoff`, and the profile `f_δ`
  of (3.4) is `Euler.PeriodicProfile.profile`. The product rule (3.2) and the factorial split (3.40)
  act on the cylinder fields of `Cylinder/` and the graded sums of `Grades/`.
* §3.2. The parent and the hypotheses are those of the statement. The primary `v` solves (3.9).
  On the history interval `[0, t₀]` it is `FR⊥ξ_t` for the stationary displacement with
  `ξ(t₀) = ξ_T`, built from the terminal datum `χ₁ f_δ ξ_T` of `Terminal/`. For `t₀ = 0`, `v(0)`
  is the frame `F R⊥` at time `0` applied to the coordinate vector `ξ`.
* §3.3. The mean inverse, Lemma 3.2(a), is `Euler.Mean`, with key lemma
  `Euler.MeanPacketProvider.SobolevData.path_envelope_bounds`.
* §3.4. The transverse inverse, Lemma 3.2(b), is `Euler.Transverse`. For `t₀ > 0`,
  `Euler.TransversePacketJoin.Budget.velocity_common_bound` and
  `Euler.TransversePacketJoin.Budget.derivative_common_bound` bound the velocity and its time
  derivative; `pressure_bound`, `pressure_gradient_bound`, `corrector_bound` and
  `corrector_time_bound` in the same namespace give the other four estimates.
* §3.5. The coefficients `A_p`, `B_p`, `C_p`, `π_p`, `q̄_p` of the expansion (3.34) are
  `Euler.PacketProfileRecursion.profiles`, built by (3.33)–(3.38) with `N_k = ⌊k^ϑ⌋`
  (`Euler.PacketSourceFrequency.truncation`). The grades up to `N_k` of the residual cancel by
  `Euler.PacketProfileRecursion.recursiveGrade_eq_zero`. The bounds (3.44) are
  `Euler.PacketCylinderField.sourcePacket_normalized_bound` and
  `Euler.PacketCylinderField.sourcePacket_normal_bound`, and the residual bound (3.45) is
  `Euler.PacketCylinderField.sourceResidual_normalized_bound`.
* §3.6. Lemma 3.3 is `Euler.DriftGlobalInviscidGevrey.exists_inviscid_correction`
  (`Euler.Correction`), applied to the packet data of `Correction/` and `Source/`. The corrected
  velocity and pressure (3.47)–(3.48) on the physical graph `θ = k m₀·y` solve Euler's equations
  by `Euler.PacketPhysicalTransform.exact_source_euler`.
* §3.7, Claim 1. The errors (3.13) and (3.14) are
  `Euler.PacketTerminalDatum.initializedExactPhysicalVelocity_global_gradient_error` and
  `Euler.PacketTerminalDatum.initializedExactPhysicalPressure_hessian_error`. They are made uniform
  in `Euler.PacketTerminalDatum.initialized_uniform_flow_and_shear` and
  `Euler.PacketTerminalDatum.forward_uniform_flow_and_shear`.
* §3.8, Claim 2. The amplitude `B ≤ 2k^{-1/2}` of the transport field `b = (κz, m₀·z)` and the
  bootstrap smallness are `Euler.PacketSourceFrequency.liftedAmplitude_small_of_costs`. The graph
  flow `Y` of (3.58) is a `Euler.PhysicalGraphFlowBounds.Data`, and `X_new = X ∘ Y` (3.59) is
  `Euler.ParentPacketFrames.Parent.child`. The label bound `k^{10(q+2)}` of (3.16) is
  `Euler.PhysicalChildFields.exists_source_child_fields`, applied with `q = 6` in
  `Euler.PacketTerminalDatum.initialized_uniform_child_label_bounds` and
  `Euler.PacketTerminalDatum.forward_uniform_child_label_bounds`.
  `Euler.ParentPacketFrames.LabelData.child` turns it into label data for the child.
* §3.9, Claim 3. The initial increments (3.60) live in `Initial/`: `Euler.PacketInitial.Input`
  carries the bounds (3.17) (`Euler.PacketInitial.Input.initial_bounds`) and the identity
  `u_new(0) - u(0) = u_high,0 + u_mean,0` (`Euler.PacketInitial.Input.sameQ_initial`). The supports
  are `Euler.PacketTerminalDatum.initializedInitialHigh_support` (`|a| ≤ ℓ/2`) and
  `Euler.PacketTerminalDatum.initializedInitialMean_support` (`|a| ≤ 2`). For `t₀ = 0` and `L = 0`,
  `Euler.PacketTerminalDatum.forwardInitializedInitialMean_zero` gives `u_mean,0 = 0`.

## Main results

* `Euler.ParentPacketFrames.LabelData.joined_uniform_child`: Claims 1 and 2 for a packet activated
  at `t₀ = τ > 0`, after its history on `[0, τ]`.
* `Euler.ParentPacketFrames.LabelData.forward_uniform_child`: Claims 1 and 2 for a packet with
  zero history, `t₀ = 0`.

## Layout

The subdirectories of `Euler/Packets/`, by the subsection of §3 they serve.

* §3.1, norms and factorial estimates.
  * `Cylinder/`: field witnesses on `ℝ³ × 𝕋` with word bounds in the sense of (3.1); products,
    advection, angle means, supports and parity; the mean step (3.37) and the admissible inputs of
    the transverse inverse.
  * `Grades/`: finite graded sums in `κ`, convolution grades, the majorant shifts and the
    factorial split (3.40), and the forcing bounds of the grades.
  * `Time/`: time derivatives of cylinder fields, the time profiles and shift arithmetic of (3.39),
    and the gluing of time paths at `t₀`.
  * `Coefficients/`: coefficient paths with Gevrey bounds, the cofactor inverse, and the bounds
    on `F⁻¹`, `M` and `H` behind hypothesis (i).
* §3.2, coordinates and hypotheses.
  * `Parent/`: the parent flow with its label data, restrictions, particle inverse and packet
    inputs (`Parent/Data/`), hypothesis (i) from the parent deformation and the label bound
    (3.15), the coercivity constants of the mean problem, and the joined, forward and normal
    budgets.
  * `Scales/`: the frequency conditions on `k`, the cost polynomials and the common radius behind
    (3.12).
  * `Terminal/`: the terminal datum `χ₁ f_δ ξ_T` of the history problem and its Gevrey bounds.
  * `Primary/`: the primary `v` of (3.9) and `A₁ = αχ₁ v f_δ`, its nonvanishing, and the rank-one
    shear and pressure tensors of (3.13)–(3.14).
* §3.5, the expansion.
  * `Profile/`: the recursion (3.33)–(3.38) for the coefficients, its budgets and tail estimates.
  * `Known/`: the known forcing `f_p^known` of (3.36) as a finite sum of named terms.
  * `Potential/`: the vector potential `Q_p`, the corrector `C_p = d × Q_p` of (3.33), and the
    Piola identity that makes `A_p + κC_p` divergence free.
  * `Pressure/`: the pressure jets and covectors of the expansion, the rank-one pressure Hessian
    of §3.7, and the sign `m·Mv > 0` of (4.9) for the first packet.
  * `Residual/`: the grade coefficients (3.35) of the residual, their cancellation, and the tail.
  * `Finite/`: the truncated sum (3.34) and its word bounds.
  * `Tail/`: the geometric tail of the grades `N_k + 1, …, 2N_k + 2`, which gives (3.45).
  * `Field/`: packet fields and their Sobolev towers, the coordinates `z = kF⁻¹W` of (3.42), and
    pointwise bounds on the graph.
  * `Joined/`: the grade bounds of the forced transverse grades (3.38) and the pressure gradient
    of the initialized packet.
  * `Source/`: the source packet over a parent: the admissible recursion, the bounds
    (3.44)–(3.45), and the correction data of §3.6.
* §3.6, the correction and the exact solution.
  * `Correction/`: the scalar choices `Δ_k` and `R_k`, the metrics `G = F⁻¹F⁻ᵀ` and `K = FᵀF` of
    (3.46), the coefficient budget and the growth constant of Lemma 3.3 for the packet.
  * `Flow/`: regularity of the inverse parent flow and Eulerian regularity of the correction.
  * `Exact/`: the exact packet: Euler's equations (3.47)–(3.48), and the pointwise errors of
    (3.13)–(3.14).
  * `Physical/`: the passage from the lifted equation (3.8) to Euler's equations in physical
    coordinates, the potential `q_e` of Lemma 3.3, and the physical bounds of §3.7.
* §3.8, the new particle map.
  * `Lifted/`: the transport coefficient `b = (κz, m₀·z)`, its weighted bounds (3.43)–(3.44), the
    smallness `B ≤ 2k^{-1/2}`, and the data of the graph flow.
  * `Graph/`: the bounds of the graph flow and the pressure gradient on the graph.
  * `Child/`: the child particle map `X(t, Y(t, a))` of (3.59) with its Gevrey bounds, the child
    as the next parent, and the particle-map bound (3.16).
* §3.9, the initial increment.
  * `Initial/`: the increments (3.60), their bounds (3.17) and their supports.
* The two branches.
  * `Initialized/`: the branch `t₀ = τ > 0`: correction data, the common radius and its
    polynomial bound, the uniform budget, the flow and shear bounds, the child label bound and the
    initial increment.
  * `Forward/`: the branch `t₀ = 0`: the zero-history primary, its budgets, the uniform child and
    the initial support with `L = 0`.

## Implementation notes

The formula (3.18) is not stated as a curl identity. §5 and §6 use Claim 3 through the supports,
the bounds (3.17) and the vanishing of `u_mean,0` for `t₀ = 0` and `L = 0`. The two theorems
also bound the displacement of the graph flow `Y` by `k^{-1/4}`, a conclusion that the
proposition does not state and that §5 uses.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3: Proposition 3.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1).
  Sections 1.1 to 1.7 and 9 to 12, the same construction in more detail, and Section 13, its
  conclusions collected in one conditional theorem.
* C. Cheverry, *Cascade of phases in turbulent flows*,
  [arXiv:math/0402408v1](https://arxiv.org/abs/math/0402408v1).
  Oscillatory approximate solutions of incompressible Euler and the phase corrections that their
  nonlinear evolution requires (Section 1.1 of OpenAI's paper).
* A. D. D. Craik and W. O. Criminale, *Evolution of wavelike disturbances in shear flows: a class of
  exact solutions of the Navier–Stokes equations*, Proc. R. Soc. Lond. A 406 (1986), no. 1830,
  13–26, [doi:10.1098/rspa.1986.0061](https://doi.org/10.1098/rspa.1986.0061).
  Exact finite-amplitude waves on affine background flows (Section 1.1 of OpenAI's paper).
-/

public section

noncomputable section

namespace Euler.ParentPacketFrames.LabelData

/-! ## The joined packet -/

section Joined

open Set InnerProductSpace Euler.SpatialCutoffs Euler.TransversePacketProvider
  Euler.PacketCylinderField Euler.PacketSourceFrequency Euler.AllOrderDriftCorrection
  Euler.GraphInvariantFlow Euler.PacketPrimaryFactorization Euler.PeriodicProfile
  Euler.PacketTerminalDatum
open scoped Gradient

variable {A : Parent} (L : LabelData A) (I : ParticleInverse A) (H : LowBounds A)
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (m : ℝ^3) (hm : ‖m‖ = 1) (R : U ≃ₗᵢ[ℝ] Euler.TransverseFrameCoordinates.referencePlane m)
  (S : Set ℝ^3) (hS : IsCompact S)
  (τ : ℝ) (hτ : 0 < τ) (hτT : τ < A.T)
  (J : JoinedInputs (A.meanData H) (A.transverseData m hm R S hS) τ hτ hτT)
  (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ξ : U)
  (hs : tsupport innerCutoff ⊆ S) (α : ℝ) (hα : 0 < α)
  (W : ℝ)
  (hW : Euler.PacketRadiusPolynomial.RadiusPrimitives J.mean J.linear J.normal
    (sourceCoefficientBudget (A.meanData H)
      (Solver.joined (P := period) τ hτ hτT (A.historyOn H m hm R S hS τ hτ hτT)) rfl J.normal)
      δ ξ W)
  (hprofile : ∀ t, α * J.linear.fullProfile t ≤ W)
  (k : ℝ) (hk : UniversalFrequency k)
  (hfrequency : Euler.PacketInitializedOutputCost.uniformConstant *
    W ^ Euler.PacketInitializedOutputCost.uniformPower ≤ smallPower k)
  (hKk : L.K ≤ k) (hinv : A.ell⁻¹ ≤ k ^ (3 / 4 : ℝ))
  (nextEll : ℝ) (hnext : 0 < nextEll) (hnext1 : nextEll ≤ 1)

include hδ1 hα J hW hprofile hfrequency hKk hinv in
/-- **Proposition 3.1, Claims 1 and 2, for a packet activated at `t₀ = τ > 0`.** The primary `v`
is the stationary history on `[0, τ]` with terminal coordinate `ξ_T = ξ`, continued by (3.9).

The hypotheses: `k` is a universal frequency (`hk`, the lower bounds on `k` that do not depend on
the parent); the radius polynomial `W` bounds the data of the packet (`hW`), and `α` times the
transverse profile (`1` on `[0, τ]`, then `g`) is at most `W` (`hprofile`); `W` and `k` satisfy
the frequency condition (3.12) (`hfrequency`); the label constant of the parent is at most the
frequency, `K ≤ k` (`hKk`); and `ℓ⁻¹ ≤ k^{3/4}` (`hinv`).

The conclusions: the truncation order `N_k` is at least `1`. There are a correction budget `Q`
of Lemma 3.3 for the truncated packet and graph-flow data `G` whose coefficient satisfies the
graph constraint and is the lifted transport coefficient `b = (κz, m₀·z)` of the corrected
packet (§3.8). At every time `t ∈ [0, T]` and normalized point `x` with label `y`, the gradient
of the velocity increment is `α f_δ'(k m₀·y) (χ₁v) ⊗ m` up to `k^{-1/4}` (3.13), and the Hessian
of the pressure increment is `-2α (m·M(χ₁v))/D_m f_δ'(k m₀·y) m ⊗ m` up to `k^{-1/4}` (3.14).
The graph flow `Y` moves points by at most `k^{-1/4}`. The child parent `X ∘ Y` of (3.59), with
localization length `nextEll`, has label data with `K = k^80`: the bound (3.16) with
`C* = 10(s + 2)` for `s = 6`. -/
theorem joined_uniform_child :
    ∃ (hn : 1 ≤ truncation k)
      (Q : Budget period A.T_pos
        (initializedCorrectionData (A.meanData H) (A.transverseData m hm R S hS)
          rfl τ hτ hτT (A.historyOn H m hm R S hS τ hτ hτT) δ hδ ξ hs α
          (A.sourceAgreement m hm R S hS H) (truncation k) hn k hk.four))
      (G : Euler.PhysicalGraphFlowBounds.Data period A.T)
      (hgraph : ∀ t z, graphConstraint k m (G.A.field t z)=0),
      G.A=Q.liftedPacketCoefficient period
        (initializedNormalizedField (A.meanData H) (A.transverseData m hm R S hS)
          rfl τ hτ hτT (A.historyOn H m hm R S hS τ hτ hτT) δ hδ ξ hs α (truncation k) k) ∧
      (∀ (t : Icc (0 : ℝ) A.T) (x : ℝ^3),
        ‖fderiv ℝ (initializedExactPhysicalVelocity (A.meanData H)
          (A.transverseData m hm R S hS) rfl τ hτ hτT (A.historyOn H m hm R S hS τ hτ hτT)
          δ hδ ξ hs α (A.sourceAgreement m hm R S hS H)
          (truncation k) hn k hk.four Q t (I.normalized t)) x-
          (α*deriv (profile δ) (k*⟪m,I.normalized t x⟫_ℝ)) •
            rankOne ℝ (canonicalVelocity τ hτ hτT (A.historyOn H m hm R S hS τ hτ hτT)
              ξ hs t (I.normalized t x))
              ((A.transverseData m hm R S hS).normal.field t (I.normalized t x))‖ ≤ k^(-(1/4 : ℝ)) ∧
        ‖fderiv ℝ (∇ (initializedExactPhysicalPressure (A.meanData H)
          (A.transverseData m hm R S hS) rfl τ hτ hτT (A.historyOn H m hm R S hS τ hτ hτT)
          δ hδ ξ hs α (A.sourceAgreement m hm R S hS H)
          (truncation k) hn k hk.four Q t (I.normalized t))) x-
          (Euler.PacketPrimaryPressure.coefficient τ hτ hτT (A.historyOn H m hm R S hS τ hτ hτT)
            ξ hs α t (I.normalized t x)*deriv (profile δ) (k*⟪m,I.normalized t x⟫_ℝ)) •
              rankOne ℝ ((A.transverseData m hm R S hS).normal.field t (I.normalized t x))
                ((A.transverseData m hm R S hS).normal.field t (I.normalized t x))‖ ≤
                  k^(-(1/4 : ℝ))) ∧
      (∀ (t : Icc (0 : ℝ) A.T) (x : ℝ^3),
        ‖(G.displacementField k m A.ell A.ell_pos t).field x‖ ≤ k^(-(1/4 : ℝ))) ∧
      ∃ LC : LabelData (A.child G k m hgraph nextEll hnext hnext1), LC.K=k^80 := by
  obtain ⟨hn,Q,G,E,_,_,hG,_,hgraph,_,herror,hmatch,hlabel,hdisplacement⟩ :=
    initialized_uniform_child_label_bounds (A.meanData H) (A.transverseData m hm R S hS) rfl
      τ hτ hτT (A.historyOn H m hm R S hS τ hτ hτT)
      δ hδ hδ1 ξ hs α hα J.linear J.normal (JoinedInputs.mean (U := U) J)
      (A.sourceAgreement m hm R S hS H) W hW hprofile k hk.four hk.expansion_bound hk.log_bound
      hfrequency hk.delta_bound hk.root_bound hk.trace_bound
      (fun t x ↦ A.packetPosition (t,x)) I.normalized
      A.packetPosition_contDiff (fun t x ↦ (A.packetPosition_spatial t x).fderiv)
      I.normalized_right I.normalized_continuous A.frame_det
      A.ell A.ell_pos A.ell_le_one L.displacement L.velocity L.acceleration L.K L.K_one
      L.displacement_bound L.velocity_bound L.acceleration_bound 6
      hk.child_bound hKk hk.embedding_bound hk.derivative_bound hinv
  let LC := L.child G k m hgraph nextEll hnext hnext1 E
    (fun t ↦ (hmatch t).1) (fun t ↦ (hmatch t).2.1) (fun t ↦ (hmatch t).2.2.1)
    (fun t ↦ (hmatch t).2.2.2.1) (fun t ↦ (hmatch t).2.2.2.2.1)
    (fun t ↦ (hmatch t).2.2.2.2.2.1)
    (k^80) (one_le_pow₀ hk.one_le) hlabel
  exact ⟨hn,Q,G,hgraph,hG,herror,hdisplacement,LC,rfl⟩

end Joined

/-! ## The forward packet -/

section Forward

open Set InnerProductSpace Euler.SpatialCutoffs Euler.TransversePacketProvider
  Euler.PacketCylinderField Euler.PacketSourceFrequency Euler.AllOrderDriftCorrection
  Euler.GraphInvariantFlow Euler.PacketForwardFactorization Euler.PeriodicProfile
  Euler.PacketTerminalDatum
open scoped Gradient

variable {A : Parent} (L : LabelData A) (I : ParticleInverse A) (H : LowBounds A)
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (m : ℝ^3) (hm : ‖m‖ = 1) (R : U ≃ₗᵢ[ℝ] Euler.TransverseFrameCoordinates.referencePlane m)
  (S : Set ℝ^3) (hS : IsCompact S)
  (J : ForwardInputs (A.meanData H) (A.transverseData m hm R S hS))
  (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ξ : U)
  (hs : tsupport innerCutoff ⊆ S) (α : ℝ) (hα : 0 < α)
  (W : ℝ)
  (hW : Euler.PacketForwardRadius.RadiusPrimitives J.linear J.mean J.normal
    (sourceCoefficientBudget (A.meanData H)
      (.forward (InitialData.zero period (A.transverseData m hm R S hS))) rfl J.normal) δ ξ W)
  (hprofile : ∀ t, α * J.linear.g t ≤ W)
  (k : ℝ) (hk : UniversalFrequency k)
  (hfrequency : Euler.PacketInitializedOutputCost.uniformConstant *
    W ^ Euler.PacketInitializedOutputCost.uniformPower ≤ smallPower k)
  (hKk : L.K ≤ k) (hinv : A.ell⁻¹ ≤ k ^ (3 / 4 : ℝ))
  (nextEll : ℝ) (hnext : 0 < nextEll) (hnext1 : nextEll ≤ 1)

include hδ1 hα J hW hprofile hfrequency hKk hinv in
/-- **Proposition 3.1, Claims 1 and 2, for a packet with `t₀ = 0`.** The history is zero, and the
primary `v` solves (3.9) from `v(0)`, the frame at time `0` applied to the coordinate vector `ξ`.

The hypotheses: `k` is a universal frequency (`hk`, the lower bounds on `k` that do not depend on
the parent); the radius polynomial `W` of the forward branch bounds the data of the packet
(`hW`), and `αg ≤ W` for the transverse profile `g` (`hprofile`); `W` and `k` satisfy the
frequency condition (3.12) (`hfrequency`); the label constant of the parent is at most the
frequency, `K ≤ k` (`hKk`); and `ℓ⁻¹ ≤ k^{3/4}` (`hinv`).

The conclusions: the truncation order `N_k` is at least `1`. There are a correction budget `Q`
of Lemma 3.3 for the truncated packet and graph-flow data `G` whose coefficient satisfies the
graph constraint and is the lifted transport coefficient `b = (κz, m₀·z)` of the corrected
packet (§3.8). At every time `t ∈ [0, T]` and normalized point `x` with label `y`, the gradient
of the velocity increment is `α f_δ'(k m₀·y) (χ₁v) ⊗ m` up to `k^{-1/4}` (3.13), and the Hessian
of the pressure increment is `-2α (m·M(χ₁v))/D_m f_δ'(k m₀·y) m ⊗ m` up to `k^{-1/4}` (3.14).
The graph flow `Y` moves points by at most `k^{-1/4}`. The child parent `X ∘ Y` of (3.59), with
localization length `nextEll`, has label data with `K = k^80`: the bound (3.16) with
`C* = 10(s + 2)` for `s = 6`. -/
theorem forward_uniform_child :
    ∃ (hn : 1 ≤ truncation k)
      (Q : Budget period A.T_pos
        (forwardInitializedCorrectionData (A.meanData H) (A.transverseData m hm R S hS)
          rfl δ hδ ξ hs α (A.sourceAgreement m hm R S hS H) (truncation k) hn k hk.four))
      (G : Euler.PhysicalGraphFlowBounds.Data period A.T)
      (hgraph : ∀ t z, graphConstraint k m (G.A.field t z)=0),
      G.A=Q.liftedPacketCoefficient period
        (forwardInitializedNormalizedField (A.meanData H) (A.transverseData m hm R S hS)
          rfl δ hδ ξ hs α (truncation k) k) ∧
      (∀ (t : Icc (0 : ℝ) A.T) (x : ℝ^3),
        ‖fderiv ℝ (forwardInitializedExactPhysicalVelocity (A.meanData H)
          (A.transverseData m hm R S hS) rfl δ hδ ξ hs α
          (A.sourceAgreement m hm R S hS H) (truncation k) hn k hk.four Q t (I.normalized t)) x-
          (α*deriv (profile δ) (k*⟪m,I.normalized t x⟫_ℝ)) •
            rankOne ℝ (canonicalVelocity (A.transverseData m hm R S hS) ξ t (I.normalized t x))
              ((A.transverseData m hm R S hS).normal.field t (I.normalized t x))‖ ≤ k^(-(1/4 : ℝ)) ∧
        ‖fderiv ℝ (∇ (forwardInitializedExactPhysicalPressure (A.meanData H)
          (A.transverseData m hm R S hS) rfl δ hδ ξ hs α
          (A.sourceAgreement m hm R S hS H) (truncation k) hn k hk.four Q t (I.normalized t))) x-
          (Euler.PacketForwardShear.pressureCoefficient (A.transverseData m hm R S hS) ξ α t
            (I.normalized t x)*deriv (profile δ) (k*⟪m,I.normalized t x⟫_ℝ)) •
              rankOne ℝ ((A.transverseData m hm R S hS).normal.field t (I.normalized t x))
                ((A.transverseData m hm R S hS).normal.field t (I.normalized t x))‖ ≤
                  k^(-(1/4 : ℝ))) ∧
      (∀ (t : Icc (0 : ℝ) A.T) (x : ℝ^3),
        ‖(G.displacementField k m A.ell A.ell_pos t).field x‖ ≤ k^(-(1/4 : ℝ))) ∧
      ∃ LC : LabelData (A.child G k m hgraph nextEll hnext hnext1), LC.K=k^80 := by
  obtain ⟨hn,Q,G,E,_,_,hG,_,hgraph,_,herror,hmatch,hlabel,hdisplacement⟩ :=
    forward_uniform_child_label_bounds (A.meanData H) (A.transverseData m hm R S hS) rfl
      δ hδ hδ1 ξ hs α hα J.linear J.normal (ForwardInputs.mean (U := U) J)
      (A.sourceAgreement m hm R S hS H) W hW hprofile k hk.four hk.expansion_bound hk.log_bound
      hfrequency hk.delta_bound hk.root_bound hk.trace_bound
      (fun t x ↦ A.packetPosition (t,x)) I.normalized
      A.packetPosition_contDiff (fun t x ↦ (A.packetPosition_spatial t x).fderiv)
      I.normalized_right I.normalized_continuous A.frame_det
      A.ell A.ell_pos A.ell_le_one L.displacement L.velocity L.acceleration L.K L.K_one
      L.displacement_bound L.velocity_bound L.acceleration_bound 6
      hk.child_bound hKk hk.embedding_bound hk.derivative_bound hinv
  let LC := L.child G k m hgraph nextEll hnext hnext1 E
    (fun t ↦ (hmatch t).1) (fun t ↦ (hmatch t).2.1) (fun t ↦ (hmatch t).2.2.1)
    (fun t ↦ (hmatch t).2.2.2.1) (fun t ↦ (hmatch t).2.2.2.2.1)
    (fun t ↦ (hmatch t).2.2.2.2.2.1)
    (k^80) (one_le_pow₀ hk.one_le) hlabel
  exact ⟨hn,Q,G,hgraph,hG,herror,hdisplacement,LC,rfl⟩

end Forward

end Euler.ParentPacketFrames.LabelData
