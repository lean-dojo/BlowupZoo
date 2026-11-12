/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Amplification.Growth

import Euler.Amplification.Frame.Scaled.Ray
public import Euler.Amplification.Guards
import Euler.Amplification.Stability
import Euler.Amplification.NextFrame.Compression
public import Euler.Amplification.Stability.EarlyPhysical
import Euler.Amplification.NextFrame.Propagator

/-!
# Proposition 4.1: amplification and transfer of the frame

Proposition 4.1 of the paper (§4.1) is the geometric half of one stage of the construction. Over
a parent flow whose gradient carries a strong shear in a frame `(p, q, n)`, it produces a
transverse velocity that grows by the factor `exp(b₀/√β)` before a target time, a new frame
`(p₂, q₂, n₂)` at the target of the same form as the old one, and the propagator and amplitude
bounds that Proposition 3.1 needs in §3.2 (iii). For one stage these conclusions are
`Euler.PacketMovingFrame.PhysicalGeometryData.exists_geometry`.

## How it works

The ray and velocity equations (2.4) are the leading equations for a rapidly varying phase that
Lifschitz and Hameiri and Friedlander and Vishik studied; we use them to select a velocity whose
gradient grows along the central trajectory and becomes the shear of the next stage. When
`t₀ > 0` the velocity at activation comes from the endpoint of a stationary history displacement
of (3.27). The endpoint map is symmetric, nonnegative and at most a multiple of the shear
strength, and a case analysis on its off-diagonal entry gives an endpoint whose velocity has
`v_p ≤ 0 < v_q`; normalizing gives (4.8). In the moving frame `(p, q, n)` of the older flow the
large shear `h q pᵀ` occupies a single matrix entry, and after the scaling `h∗ ε² = a` the
equations become the ideal ray system (4.17) and velocity system (4.20), up to coefficient
errors of at most `C e∗` and `C e∗ Θ¹²`. The ideal velocity solves the scalar equation (4.21),
whose right side stays positive for a scaled time `β^{-1/2}`: this long interval of growth gives
the factor `exp(b₀/√β)` of (4.22), and a reciprocal variable controls the direction ratio from
there to the target. A small coefficient error acts throughout this interval of exponential
growth, so we measure the exact propagator in units of the ideal growth `V₀(t)/V₀(s)`; the error
left is controlled by powers of `Θ`, which proves the pressure sign (4.9) and bounds the
propagator of Claim 4. At the target, normalizing the ray and the velocity gives the new frame
and its coefficients (4.10), the shear gives the compression (4.11), and the growth estimates give
the size comparisons of Claim 3 and the bounds on the normalization (4.13).

## Notation

Names without a namespace are in `Euler.PacketMovingFrame`. One stage is a record
`D : PhysicalGeometryData α` of `Euler.Amplification.Statement`, indexed by the labels `ξ : α`
of the packet support. Its fields `m, v` are a ray and a transverse velocity for the older
gradient `B`; their normalizations are the frame `p = m/|m|`, `q = v/|v|` of (4.2), and
`n = p × q`. Its fields `r ξ, w ξ` are a ray `ṙ = -Mᵀr` and a transverse velocity (4.1) for the
parent gradient `M ξ`; at the central label they are the `m(t, 0), v(t, 0)` of the paper. The
scalar `σ` is `√β`, the scalar `y` is `1/x_tar`, and `D.target = x_tar/σ` is the target in the
scaled time `τ = a(t - t₀)/ε` of (4.4). The stage error `D.error = 16(εΘ(4G)² + d)` plays the role
of `e∗`, and `K = neighborStabilityConstant`. The comparison parameter `x_prev` of (4.4) does not
appear: the bounds are stated through `σ`, and `1/σ` is comparable to `x_prev`.

## Hypotheses

The fields of `PhysicalGeometryData` are the hypotheses of §4.1, for one stage.

* Parent shear (4.3): `M ξ = B + h q pᵀ + E ξ` with `h = c|m||v|`, so that `ḣ/h = -B_pp - B_qq`,
  and `‖B‖ ≤ G`, `‖Ḃ‖ ≤ G²`, `‖E ξ‖ ≤ d` on the time set `S` (`parent_decomposition`, `B_bound`,
  `B_derivative_bound`, `E_bound`).
* Frozen coefficients (4.4): `B_pq(t₀) = a ≥ 1/2`, `B_nq(t₀) = aσ²` and `h(t₀) = a/ε²`
  (`initial_coupling`, `initial_tilt`, `initial_shear`, `a_lower`); `β = σ² ≤ 1/16` and
  `x_tar = 1/y ≥ 2` (`sigma_small`, `y_small`); the scaled interval `[0, H]` reaches the target,
  `x_tar/σ ≤ H ≤ Θ`, and extends at most one unit of `τ` beyond it (`target_le_horizon`,
  `horizon_le_Theta`, `short_extension`).
* Smallness (4.5): `10⁶ K e Θ⁴⁰ ≤ 1` (`small`), in place of `e∗ Θ⁶⁰ ≤ x_prev⁻¹⁰`. The bound `d`
  on the error at every label and the initial discrepancies, bounded by `e`, play the roles of
  `E∗` and `ℓK_h^c/ε` in (4.5).
* Activation data: at `τ = 0` the scaled ray (4.16) of every label is within `e` of `(0, 0, 1)`
  and its scaled velocity is within `e` of `(U, V) = (-λ, 1)` with `λ ≥ 0`, which is (4.8) in
  scaled form (`initial_ray_error`, `initial_velocity_error`, `slope_nonneg`). The history and
  activation conditions (4.6) and (4.7) are used only to choose these data, in §4.2.

## The four claims

The conclusions are the fields of `PhysicalGeometryConclusion D F F₁ Z Z₁`, where `F = V₀` and
`Z = V_λ` solve the scalar equation (4.21) with initial slopes `0` and `λ`.

* Claim 1, activation data and pressure sign. The data (4.8) are produced in §4.2 by
  `Euler.PacketActivationHistory.exists_activated_primary` and enter the record as hypotheses.
  The sign (4.9), `m · Mv > 0` for `τ ≥ 1`, is the field `positive_pressure`, proved in §4.5 by
  `physical_pressure_positive`.
* Claim 2, frame transfer and compression. The transfer (4.10) of `a₂` and `β₂` is the theorem
  `PhysicalGeometryConclusion.next_frame`, and the compression (4.11) is the field
  `compression_bound`; both are proved in §4.6, by `physical_frame_renewal` and
  `physical_target_compression`.
* Claim 3, relative sizes. The fields `target_positive` and `target_growth` give `A_tar > 0` and
  the growth (4.22) with `b₀ = 1/4` (§4.4, `physical_target_exponential_lower`); `horizon_size`
  is `|m||v| ≤ C A_tar` for `τ ≥ 1` and `early_size` is (4.12) for `0 ≤ τ ≤ 1` (§4.6,
  `physical_horizon_size_bound` and `early_physical_size_suppression`). The history interval of
  (4.12) is not part of this record.
* Claim 4, propagator and normalization. The field `tangent_propagator` is the propagator bound
  with `g(t) = V_λ(a(t - t₀)/ε)` (§4.5 and §4.6, `physical_tangent_propagator`), and
  `amplitude_normalization`, `amplitude_exponential` and `amplitude_profile` are (4.13),
  `α ≤ P^c e^{-b x_prev}` and `sup α g ≤ P^c` (`primaryAmplitude_profile_bound`).

The fields `F_flux` and `Z_flux` (equation (4.21), §4.4), `ray_control` (the ray estimate (4.18),
§4.3) and `state_error` (the relative estimate (4.28), §4.5) are the intermediate estimates. They
are proved for all labels at once by `physical_family_amplification_and_size`.

## Main definitions

* `Euler.PacketMovingFrame.PhysicalGeometryData`: the hypotheses of §4.1 for one stage.
* `Euler.PacketMovingFrame.PhysicalGeometryConclusion`: the conclusions of Proposition 4.1 for
  one stage.
* `Euler.PacketMovingFrame.scaledTime`: the rescaled time `τ = (a / ε)(t - t₀)`, inverse to
  `Euler.PacketMovingFrame.physicalTime`.
* `Euler.PacketMovingFrame.physicalProfile`: a profile of the rescaled time read in physical
  time.

## Main results

* `Euler.PacketMovingFrame.PhysicalGeometryData.exists_geometry`: Proposition 4.1 for one stage.
* `Euler.PacketMovingFrame.PhysicalGeometryConclusion.next_frame`: the frame transfer (4.10).
* `Euler.PacketMovingFrame.physical_propagation_of_scaled`: a propagator bound in rescaled time
  gives the same bound in physical time.

## Layout

* `Euler.Amplification.Statement`, `Euler.Amplification.Guards` (§4.1): the hypotheses
  `PhysicalGeometryData` and the consequences of the guards.
* `Euler.Amplification.Activation` (§4.2): the activation velocity and the data (4.8).
* `Euler.Amplification.Frame` (§4.3): the rotating frame, the scaled system and the ray
  estimate (4.18).
* `Euler.Amplification.Growth` (§4.4): growth of the ideal velocity, (4.21)–(4.24).
* `Euler.Amplification.Stability` (§4.5): the relative estimate (4.28) and the pressure sign (4.9).
* `Euler.Amplification.NextFrame` (§4.6): the next frame (4.10), the compression (4.11), the
  sizes of Claim 3 and the propagator of Claim 4.

## Implementation notes

Each successor stage of §5.7 builds a record from its stage invariant and applies
`Euler.PacketMovingFrame.PhysicalGeometryData.exists_geometry`. The frame (4.10) and the
compression (4.11) become the frame of the next stage, and the amplitude and propagator bounds
are the hypothesis §3.2 (iii) of Proposition 3.1.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 4: Proposition 4.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1).
  Sections 2 to 5, the same argument in more detail, Section 6 for the history and the activation
  data, and Section 14, which supplies from these the inputs of the new-layer theorem.
* A. Lifschitz and E. Hameiri, *Local stability conditions in fluid dynamics*,
  Phys. Fluids A 3 (1991), no. 11, 2644–2651,
  [doi:10.1063/1.858153](https://doi.org/10.1063/1.858153).
  The WKB method for rapidly oscillating data, with transport equations along the flow whose
  unbounded solutions give instability; Section 1.1 of OpenAI's paper cites it for the leading
  equations for the phase gradient and the velocity amplitude perpendicular to it, which it writes
  as the linear system (2.4) of rays and transverse velocities.
* S. Friedlander and M. M. Vishik, *Instability criteria for the flow of an inviscid incompressible
  fluid*, Phys. Rev. Lett. 66 (1991), no. 17, 2204–2206,
  [doi:10.1103/PhysRevLett.66.2204](https://doi.org/10.1103/PhysRevLett.66.2204).
  A lower bound on the growth rate of small perturbations of a steady ideal flow, and local
  instability criteria from it; Section 1.1 of OpenAI's paper cites it with Lifschitz and Hameiri
  for the same leading equations, the linear system (2.4).
* D. Córdoba and L. Martínez-Zoroa, *Blow-up for the incompressible 3D-Euler equations with uniform
  C^{1,1/2-ε} ∩ L² force*, [arXiv:2309.08495v1](https://arxiv.org/abs/2309.08495v1).
  Section 1.2, a precedent in a forced Euler construction, where a vorticity layer amplifies a more
  localized layer (Section 2.1 of OpenAI's paper).
-/

public section

noncomputable section

namespace Euler.PacketMovingFrame

open Set

/-- The rescaled time `τ = (a / ε)(t - t₀)` of (4.4); it inverts `physicalTime t₀ a ε`. -/
@[expose] def scaledTime (t₀ a ε t : ℝ) : ℝ := (a/ε)*(t-t₀)

/-- A profile `Z` of the rescaled time, read in physical time: `t ↦ Z ((a / ε)(t - t₀))`. -/
@[expose] def physicalProfile (Z : ℝ → ℝ) (t₀ a ε t : ℝ) : ℝ := Z (scaledTime t₀ a ε t)

/-- `physicalTime` undoes `scaledTime` (for `a, ε ≠ 0`). -/
theorem physicalTime_scaledTime {t₀ a ε t : ℝ} (ha : a ≠ 0) (hε : ε ≠ 0) :
    physicalTime t₀ a ε (scaledTime t₀ a ε t) = t := by
  cas [physicalTime, scaledTime]

/-- `scaledTime` undoes `physicalTime` (for `a, ε ≠ 0`). -/
private theorem scaledTime_physicalTime {t₀ a ε τ : ℝ} (ha : a ≠ 0) (hε : ε ≠ 0) :
    scaledTime t₀ a ε (physicalTime t₀ a ε τ) = τ := by
  cas [physicalTime, scaledTime]

/-- For `a, ε > 0` the rescaled time is strictly increasing in physical time. -/
private theorem scaledTime_strictMono {t₀ a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    StrictMono (scaledTime t₀ a ε) := by
  intro s t hst
  exact mul_lt_mul_of_pos_left (sub_lt_sub_right hst t₀) (div_pos ha hε)

/-- The physical interval `[t₀, physicalTime t₀ a ε T]` is carried onto `[0, T]`. -/
theorem scaledTime_mem {t₀ a ε T t : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (ht : t ∈ Icc t₀ (physicalTime t₀ a ε T)) :
    scaledTime t₀ a ε t ∈ Icc 0 T := by
  have hm := (scaledTime_strictMono (t₀ := t₀) ha hε).monotone
  have hl := hm ht.1
  have hr := hm ht.2
  simp only [scaledTime, sub_self, mul_zero] at hl
  rw [scaledTime_physicalTime (ne_of_gt ha) (ne_of_gt hε)] at hr
  exact ⟨hl, hr⟩

/-- A profile that is positive on `[0, T]` stays positive when read in physical time. -/
private theorem physicalProfile_pos {Z : ℝ → ℝ} {t₀ a ε T : ℝ}
    (ha : 0 < a) (hε : 0 < ε) (hZ : ∀ t ∈ Icc 0 T, 0 < Z t) :
    ∀ t ∈ Icc t₀ (physicalTime t₀ a ε T), 0 < physicalProfile Z t₀ a ε t := by
  intro t ht
  exact hZ _ (scaledTime_mem ha hε ht)

/-- A propagator bound `‖w(t)‖ ≤ C (Z t / Z s) ‖w(s)‖` stated in rescaled time transfers to the
same bound in physical time, with the profile replaced by `physicalProfile Z`. -/
private theorem physical_propagation_of_scaled {E : Type*} [NormedAddCommGroup E]
    (w : ℝ → E) (Z : ℝ → ℝ) {t₀ a ε T C : ℝ}
    (ha : 0 < a) (hε : 0 < ε)
    (hbound : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      ‖w (physicalTime t₀ a ε t)‖ ≤ C * (Z t / Z s) * ‖w (physicalTime t₀ a ε s)‖) :
    ∀ s t, s ∈ Icc t₀ (physicalTime t₀ a ε T) →
      t ∈ Icc t₀ (physicalTime t₀ a ε T) → s ≤ t →
      ‖w t‖ ≤ C*(physicalProfile Z t₀ a ε t/physicalProfile Z t₀ a ε s)*‖w s‖ := by
  intro s t hs ht hst
  have hs' := scaledTime_mem ha hε hs
  have ht' := scaledTime_mem ha hε ht
  have hst' := (scaledTime_strictMono (t₀ := t₀) ha hε).monotone hst
  have h := hbound _ _ hs'.1 hst' ht'.2
  simpa only [physicalTime_scaledTime (ne_of_gt ha) (ne_of_gt hε), physicalProfile] using h

open Real Euler.PacketRay InnerProductSpace PhysicalGeometryData

/-- The conclusions of Proposition 4.1 for one stage `D`, stated in the scaled time `τ`.

`F = V₀` and `Z = V_λ` (with derivatives `F₁`, `Z₁`) solve the scalar equation (4.21) with initial
slopes `0` and `λ = D.lam` (§4.4–§4.5). `F` bounds the error growth in (4.28), and `Z` is the
growth profile of the velocity; read in physical time it is the function
`g(t) = V_λ(a(t - t₀)/ε)` of Claim 4. The fields give the pressure sign (4.9) of Claim 1, the
compression (4.11) of Claim 2, the size bounds of Claim 3, and the propagator and amplitude bounds
of Claim 4, together with the intermediate estimates (4.18) and (4.28). The frame transfer (4.10)
of Claim 2 follows from them by `PhysicalGeometryConclusion.next_frame`. -/
structure PhysicalGeometryConclusion {α : Type*} (D : PhysicalGeometryData α)
    (F F₁ Z Z₁ : ℝ → ℝ) : Prop where
  /-- The initial values `F(0) = 1`, `F'(0) = 0`, `Z(0) = 1`, `Z'(0) = λ` of `V₀` and `V_λ`. -/
  initial_values : F 0 = 1 ∧ F₁ 0 = 0 ∧ Z 0 = 1 ∧ Z₁ 0 = D.lam
  /-- `F` has derivative `F₁`. -/
  F_derivative : ∀ t, HasDerivAt F (F₁ t) t
  /-- `Z` has derivative `Z₁`. -/
  Z_derivative : ∀ t, HasDerivAt Z (Z₁ t) t
  /-- `F` solves (4.21) in flux form, `(D F')' = 2(1 - βP₀)F`, with `D = 1 + P₀²` and
  `P₀ = βτ²`. -/
  F_flux : ∀ t, HasDerivAt (fun s ↦ (1+(D.σ^2*s^2)^2)*F₁ s)
    (2*(1-D.σ^2*(D.σ^2*t^2))*F t) t
  /-- `Z` solves (4.21) in the same flux form. -/
  Z_flux : ∀ t, HasDerivAt (fun s ↦ (1+(D.σ^2*s^2)^2)*Z₁ s)
    (2*(1-D.σ^2*(D.σ^2*t^2))*Z t) t
  /-- The ray estimate (4.18) at every label on `[0, H]`: the scaled ray `(P, Q, N)` of (4.16) is
  within `800 e Θ⁵` of the ideal ray `(βτ², -2βτ, 1)` of (4.17), `N ≥ 1/2`, and `r · w = 0`. -/
  ray_control : ∀ ξ τ, τ ∈ Icc 0 D.H →
    norm3 (D.ray ξ τ 0-D.σ^2*τ^2) (D.ray ξ τ 1+2*D.σ^2*τ) (D.ray ξ τ 2-1) ≤
      800*D.error*D.Θ^5 ∧ 1/2 ≤ D.ray ξ τ 2 ∧
      ⟪D.r ξ (D.time τ), D.w ξ (D.time τ)⟫_ℝ = 0
  /-- The relative estimate (4.28) at every label on `[0, H]`: the scaled velocity `(U, V)` of
  (4.16) satisfies `|V - V_λ| + |U - U_λ| ≤ 4·10⁸ e Θ²⁹ (1 + λ) V₀`, with `U_λ = -V_λ'`. -/
  state_error : ∀ ξ τ, τ ∈ Icc 0 D.H →
    |D.velocity ξ τ 1-Z τ|+|D.velocity ξ τ 0+Z₁ τ| ≤ 400000000*D.error*D.Θ^29*(1+D.lam)*F τ
  /-- The pressure sign (4.9) of Claim 1: `r · M w > 0` at every label for `1 ≤ τ ≤ H`. -/
  positive_pressure : ∀ ξ τ, τ ∈ Icc 1 D.H →
    0 < ⟪D.r ξ (D.time τ), (D.M ξ (D.time τ)) (D.w ξ (D.time τ))⟫_ℝ
  /-- The central target size `A_tar = |r||w|` of Claim 3 is positive. -/
  target_positive : 0 < D.targetSize
  /-- The growth (4.22) up to the target, with `b₀ = 1/4`: `s₀ exp(1/(4√β)) ≤ 4Θ A_tar`. -/
  target_growth : D.s₀*exp (1/(4*D.σ)) ≤ 4*D.Θ*D.targetSize
  /-- Claim 3 for `τ ≥ 1`: `|r||w| ≤ 64 exp(6) A_tar` at every label on `[1, H]`. -/
  horizon_size : ∀ ξ τ, τ ∈ Icc 1 D.H → D.size ξ τ ≤ 64*exp 6*D.targetSize
  /-- The bound (4.12) of Claim 3 after activation: at every label, for `0 ≤ τ ≤ 1`,
  `|r||w|/A_tar ≤ earlyPrefactor Θ⁵ exp(-1/(4√β))`. -/
  early_size : ∀ ξ τ, τ ∈ Icc 0 1 →
    D.size ξ τ/D.targetSize ≤ earlyPrefactor*D.Θ^5*exp (-(1/(4*D.σ)))
  /-- The compression (4.11) of Claim 2: `p₂ · M p₂ ≤ -h(t_tar) ε/(10 τ_tar) + 3(G + d)`, where
  `τ_tar = x_tar/√β` is the scaled target. -/
  compression_bound : D.nextCompression ≤ -(D.targetShear*D.ε)/(10*D.target)+3*(D.G+D.d)
  /-- The amplitude `α` of (4.13) is nonnegative. -/
  amplitude_nonneg : 0 ≤ D.amplitude
  /-- The normalization (4.13) of Claim 4: `α A_tar = δ h_child`. -/
  amplitude_normalization : D.amplitude*D.targetSize = D.δ*D.hchild
  /-- The bound `α ≤ P^c e^{-b x_prev}` of Claim 4, as `α ≤ (4Θδ h_child/s₀) exp(-1/(4√β))`. -/
  amplitude_exponential : D.amplitude ≤ (4*D.Θ*D.δ*D.hchild/D.s₀)*exp (-(1/(4*D.σ)))
  /-- The bound `sup α g ≤ P^c` of Claim 4, as `α V_λ(τ) ≤ 8 exp(6) δ h_child/s₀` on `[0, H]`. -/
  amplitude_profile : ∀ τ ∈ Icc 0 D.H, D.amplitude*Z τ ≤ 8*exp 6*D.δ*D.hchild/D.s₀
  /-- The profile `g(t) = V_λ(a(t - t₀)/ε)` of Claim 4 is positive on `[t₀, t₀ + εH/a]`. -/
  physical_profile_positive : ∀ t ∈ Icc D.t₀ (D.time D.H), 0 < physicalProfile Z D.t₀ D.a D.ε t
  /-- The propagator bound of Claim 4: at every label, every solution `u` of the transverse
  equation (4.1) for `M ξ` along the ray `r ξ` with `r · u = 0` at `t₀` satisfies
  `|u(t)| ≤ (560 Θ¹⁰/ε) (g(t)/g(s)) |u(s)|` for `t₀ ≤ s ≤ t ≤ t₀ + εH/a`. -/
  tangent_propagator : ∀ ξ (u : ℝ → ℝ^3),
    (∀ t ∈ D.S, HasDerivWithinAt u
      (-(D.M ξ t) (u t)+(2*⟪D.r ξ t, (D.M ξ t) (u t)⟫_ℝ/‖D.r ξ t‖^2) • D.r ξ t) D.S t) →
    ⟪D.r ξ D.t₀, u D.t₀⟫_ℝ = 0 →
    ∀ s t, s ∈ Icc D.t₀ (D.time D.H) → t ∈ Icc D.t₀ (D.time D.H) → s ≤ t →
      ‖u t‖ ≤ (560*D.Θ^10/D.ε)*
        (physicalProfile Z D.t₀ D.a D.ε t/physicalProfile Z D.t₀ D.a D.ε s)*‖u s‖

/-- Each entry is bounded by any bound on the `norm3` of the three entries. -/
private theorem abs_le_of_norm3_le {p q n c : ℝ} (h : norm3 p q n ≤ c) :
    |p| ≤ c ∧ |q| ≤ c ∧ |n| ≤ c := by
  dsimp only [norm3] at h
  exact ⟨by linarith only [h, abs_nonneg q, abs_nonneg n],
    by linarith only [h, abs_nonneg p, abs_nonneg n],
    by linarith only [h, abs_nonneg p, abs_nonneg q]⟩

/-- Claim 2 of Proposition 4.1, the frame transfer (4.10). At the central label and the target
time, let `p₂ = r/|r|`, `q₂ = w/|w|`, `n₂ = p₂ × q₂`, `a₂ = p₂ · M q₂` and `β₂ = (n₂ · M q₂)/a₂`
(`nextCoupling`, `nextTilt`). Then
`|a₂/a - 1| ≤ y⁴ + σ²y² + 8σy³ + 3·10⁷ K e Θ⁴⁰` and `|x_tar² β₂ - 1| ≤ 1500 σ + 3·10⁷ K e Θ⁴⁰`,
where `y = 1/x_tar`, `σ = √β`, `e` is the stage error and `K = neighborStabilityConstant`. These
are the two estimates of (4.10) with explicit constants; the proof is the substitution (4.30) of
§4.6, carried out in `physical_frame_renewal`. -/
theorem PhysicalGeometryConclusion.next_frame
    {α : Type*} {D : PhysicalGeometryData α} {F F₁ Z Z₁ : ℝ → ℝ}
    (J : PhysicalGeometryConclusion D F F₁ Z Z₁) :
    |D.nextCoupling / D.a - 1| ≤ D.y ^ 4 + D.σ ^ 2 * D.y ^ 2 + 8 * D.σ * D.y ^ 3 +
      30000000 * neighborStabilityConstant * D.error * D.Θ ^ 40 ∧
    |(D.y⁻¹) ^ 2 * D.nextTilt - 1| ≤
      1500 * D.σ + 30000000 * neighborStabilityConstant * D.error * D.Θ ^ 40 := by
  have htarget : D.target ∈ Icc 0 D.H := ⟨D.target_pos.le, D.target_le_horizon⟩
  have hray := J.ray_control D.center D.target htarget
  -- Relative velocity bounds at the target, with the sharp constant from the reduction
  -- integral lower bound `625739/10⁶`.
  have hrel : 0 < D.velocity D.center D.target 1 ∧
      |D.velocity D.center D.target 1 / Z D.target - 1| ≤
        neighborStabilityConstant * D.error * D.Θ ^ 29 ∧
      |D.velocity D.center D.target 0 / D.velocity D.center D.target 1 +
        Z₁ D.target / Z D.target| ≤
        10 * (neighborStabilityConstant * D.error * D.Θ ^ 29) := by
    obtain ⟨hF0, hF₁0, hZ0, hZ₁0⟩ := J.initial_values
    have h := Euler.PacketFrameStability.scalarODE_relative_state_consequences
      D.sigma_pos D.sigma_small D.slope_nonneg D.target_one
      (show 0 ≤ 400000000 * D.error * D.Θ ^ 29 by
        positivity [D.error_nonneg, D.Theta_pos])
      D.scalar_error_small
      (fun t _ ↦ J.F_derivative t) (fun t _ ↦ J.Z_derivative t)
      (fun t _ ↦ J.F_flux t) (fun t _ ↦ J.Z_flux t) hF0 hF₁0 hZ0 hZ₁0
      (J.state_error D.center D.target htarget)
    simpa only [neighborStabilityConstant, mul_assoc, mul_left_comm, mul_comm] using h
  have hPeq : D.σ ^ 2 * D.target ^ 2 = (D.y⁻¹) ^ 2 := by
    dsimp [target]
    field_simp [ne_of_gt D.sigma_pos]
  have hQeq : 2 * D.σ ^ 2 * D.target = 2 * D.σ * D.y⁻¹ := by
    dsimp [target]
    field_simp [ne_of_gt D.sigma_pos]
  have hcoords := hray.1
  rw [hPeq, hQeq] at hcoords
  obtain ⟨h0, h1, h2⟩ := abs_le_of_norm3_le hcoords
  have htframes := D.target_time_mem
  exact physical_frame_renewal (D.M D.center D.targetTime) D.m D.v
    (D.r D.center) (D.w D.center) (ne_of_gt D.a_pos) D.ray_scale_pos D.epsilon_pos
    (D.old_ray_nonzero _ htframes) (D.old_velocity_nonzero _ htframes)
    (D.old_tangent _ htframes) hray.2.2 hrel.1 D.sigma_pos D.sigma_small D.y_pos D.y_small
    D.one_le_Theta (le_trans (by norm_num) neighborStabilityConstant_ge)
    D.epsilon_le_error D.target_le_Theta D.small (fun t _ ↦ J.Z_derivative t)
    (fun t _ ↦ J.Z_flux t) J.initial_values.2.2.1 (J.initial_values.2.2.2 ▸ D.slope_nonneg)
    h0 h1 h2 hrel.2.2 (D.action_error D.center htarget)

/-- Proposition 4.1 for one stage. For every record `D` of the hypotheses of §4.1 there are
profiles `F = V₀` and `Z = V_λ`, solutions of (4.21) with slopes `0` and `λ` at `τ = 0`, for which
all fields of `PhysicalGeometryConclusion` hold: the pressure sign (4.9) of Claim 1, the
compression (4.11) of Claim 2, the size bounds of Claim 3, and the propagator and amplitude bounds
of Claim 4. The frame transfer (4.10) of Claim 2 then follows by
`PhysicalGeometryConclusion.next_frame`. -/
theorem PhysicalGeometryData.exists_geometry {α : Type*} (D : PhysicalGeometryData α) :
    ∃ F F₁ Z Z₁ : ℝ → ℝ, PhysicalGeometryConclusion D F F₁ Z Z₁ := by
  have hK : 1 ≤ neighborStabilityConstant :=
    (by norm_num : (1:ℝ) ≤ 600000000).trans neighborStabilityConstant_ge
  obtain ⟨F, F₁, Z, Z₁, hF0, hF₁0, hZ0, hZ₁0, hF, hZ, hfluxF, hfluxZ, hray, herr, hrel, _⟩ :=
    physical_family_amplification_and_size D.center D.sigma_pos D.sigma_small D.horizon_one
      D.horizon_le_Theta D.a_lower D.epsilon_pos D.G_lower D.d_nonneg
      D.ray_scale_pos D.slope_nonneg D.small D.time_maps D.M_continuous D.B_derivative
      D.old_ray_equation D.old_velocity_equation D.ray_equation D.velocity_equation
      D.old_ray_nonzero D.old_velocity_nonzero D.old_tangent D.initial_tangent D.B_bound
      D.B_derivative_bound D.E_bound D.parent_decomposition D.initial_coupling D.initial_tilt
      D.initial_shear D.initial_ray_error D.initial_velocity_error
  have hZ₁pos : 0 ≤ Z₁ 0 := hZ₁0 ▸ D.slope_nonneg
  have hZpos := Euler.PacketGrowth.scalarODE_global_positive
    (fun t _ ↦ hZ t) (fun t _ ↦ hfluxZ t) hZ0 hZ₁pos
  have hsub : Icc (1:ℝ) D.H ⊆ Icc 0 D.H := fun _ ht ↦ ⟨by linarith only [ht.1], ht.2⟩
  have htarget : D.target ∈ Icc 0 D.H := ⟨D.target_pos.le, D.target_le_horizon⟩
  have htarget1 : D.target ∈ Icc 1 D.H := ⟨D.target_one, D.target_le_horizon⟩
  have hcoords (ξ : α) (τ : ℝ) (hτ : τ ∈ Icc 0 D.H) :
      |D.ray ξ τ 0-D.σ^2*τ^2| ≤ 800*D.error*D.Θ^5 ∧
      |D.ray ξ τ 1-(-2*D.σ^2*τ)| ≤ 800*D.error*D.Θ^5 ∧
      |D.ray ξ τ 2-1| ≤ 800*D.error*D.Θ^5 := by
    rw [show D.ray ξ τ 1-(-2*D.σ^2*τ) = D.ray ξ τ 1+2*D.σ^2*τ by ring]
    exact abs_le_of_norm3_le (hray ξ τ hτ).1
  have htcoords := hcoords D.center D.target htarget
  have htstate := hrel D.center D.target htarget1
  have htframes := D.target_time_mem
  have hsizeTarget := physical_ideal_size_comparison D.m D.v (D.r D.center) (D.w D.center)
    D.ray_scale_pos D.epsilon_pos D.sigma_pos D.sigma_small
    (D.old_ray_nonzero _ htframes) (D.old_velocity_nonzero _ htframes) (D.old_tangent _ htframes)
    (hray D.center D.target htarget).2.2 hK D.epsilon_le_error D.small
    D.target_one D.target_le_Theta (fun t _ ↦ hZ t) (fun t _ ↦ hfluxZ t) hZ0 hZ₁pos
    htcoords.1 htcoords.2.1 htcoords.2.2 htstate.2.1 htstate.2.2
  have hgrowth := physical_target_exponential_lower D.m D.v (D.r D.center) (D.w D.center)
    D.ray_scale_pos (ne_of_gt D.epsilon_pos) D.sigma_pos D.sigma_small D.target_from_sigma
    D.target_le_Theta
    (D.old_ray_nonzero _ htframes) (D.old_velocity_nonzero _ htframes) (D.old_tangent _ htframes)
    (hray D.center D.target htarget).2.1 (htstate.2.1.trans D.relative_error_small)
    (fun t _ ↦ hZ t) (fun t _ ↦ hfluxZ t) hZ0 hZ₁pos
  have hsize := physical_horizon_size_bound D.center (fun _ ↦ D.m) (fun _ ↦ D.v) D.r D.w
    D.ray_scale_pos D.epsilon_pos D.sigma_pos D.sigma_small D.target_one D.target_le_horizon
    D.horizon_le_Theta D.short_extension hK D.epsilon_le_error
    D.small
    (fun _ τ hτ ↦ D.old_ray_nonzero _ (D.time_mem (hsub hτ)))
    (fun _ τ hτ ↦ D.old_velocity_nonzero _ (D.time_mem (hsub hτ)))
    (fun _ τ hτ ↦ D.old_tangent _ (D.time_mem (hsub hτ)))
    (fun ξ τ hτ ↦ (hray ξ τ (hsub hτ)).2.2)
    (fun t _ ↦ hZ t) (fun t _ ↦ hfluxZ t) hZ0 hZ₁pos
    (fun ξ τ hτ ↦ (hcoords ξ τ (hsub hτ)).1)
    (fun ξ τ hτ ↦ (hcoords ξ τ (hsub hτ)).2.1)
    (fun ξ τ hτ ↦ (hcoords ξ τ (hsub hτ)).2.2)
    (fun ξ τ hτ ↦ (hrel ξ τ hτ).2.1) (fun ξ τ hτ ↦ (hrel ξ τ hτ).2.2)
  have htoH : Icc (0:ℝ) D.target ⊆ Icc 0 D.H := fun _ ht ↦ ⟨ht.1, ht.2.trans D.target_le_horizon⟩
  have hearly := early_physical_size_suppression D.center D.m D.v D.r D.w
    D.ray_scale_pos D.epsilon_pos D.epsilon_le_one D.sigma_pos D.sigma_small D.one_le_Theta
    D.target_le_Theta D.target_from_sigma D.slope_nonneg
    (show 0 ≤ 400000000*D.error*D.Θ^29 by positivity [D.error_nonneg, D.Theta_pos])
    D.scalar_error_small
    (show 0 ≤ 800*D.error*D.Θ^5 by positivity [D.error_nonneg, D.Theta_pos]) D.ray_error_small
    (fun τ hτ ↦ D.old_ray_nonzero _ (D.time_mem (htoH hτ)))
    (fun τ hτ ↦ D.old_velocity_nonzero _ (D.time_mem (htoH hτ)))
    (fun τ hτ ↦ D.old_tangent _ (D.time_mem (htoH hτ)))
    (fun ξ τ hτ ↦ (hray ξ τ (htoH hτ)).2.2)
    (fun ξ τ hτ ↦ (hcoords ξ τ (htoH hτ)).1)
    (fun ξ τ hτ ↦ (hcoords ξ τ (htoH hτ)).2.1)
    (fun ξ τ hτ ↦ (hcoords ξ τ (htoH hτ)).2.2)
    hF hZ hfluxF hfluxZ hF0 hF₁0 hZ0 hZ₁0 (fun ξ τ hτ ↦ herr ξ τ (htoH hτ))
  have hcomp := physical_target_compression (D.B D.targetTime) (D.M D.center D.targetTime)
    (D.E D.center D.targetTime) D.targetShear D.m D.v (D.r D.center)
    (ne_of_gt D.ray_scale_pos) D.epsilon_pos
    (D.old_ray_nonzero _ htframes) (D.old_velocity_nonzero _ htframes) (D.old_tangent _ htframes)
    (D.parent_decomposition D.center _ htframes) (sq_pos_of_pos D.sigma_pos)
    (by nlinarith only [D.sigma_pos, D.sigma_small] : D.σ^2 ≤ 1) D.target_pos D.target_le_Theta
    D.one_le_Theta hK D.epsilon_le_error D.target_shear_pos.le D.small D.target_scale
    htcoords.1 (abs_le_of_norm3_le (hray D.center D.target htarget).1).2.1 htcoords.2.2
  have hampProfile := primaryAmplitude_profile_bound (D.r D.center) (D.w D.center)
    (targetTime := D.targetTime) D.delta_nonneg D.child_nonneg D.ray_scale_pos D.sigma_pos
    D.sigma_small D.target_one D.short_extension (fun t _ ↦ hZ t) (fun t _ ↦ hfluxZ t) hZ0 hZ₁pos
    hsizeTarget.1
  refine ⟨F, F₁, Z, Z₁, {
    initial_values := ⟨hF0, hF₁0, hZ0, hZ₁0⟩
    F_derivative := hF
    Z_derivative := hZ
    F_flux := hfluxF
    Z_flux := hfluxZ
    ray_control := hray
    state_error := herr
    positive_pressure := ?_
    target_positive := hgrowth.1
    target_growth := hgrowth.2
    horizon_size := hsize
    early_size := hearly.2
    compression_bound := ?_
    amplitude_nonneg := primaryAmplitude_nonneg _ _ _ _ _ D.delta_nonneg D.child_nonneg
    amplitude_normalization := primaryAmplitude_target_identity _ _ _ _ _ hgrowth.1
    amplitude_exponential := primaryAmplitude_exponential_bound _ _ D.delta_nonneg
      D.child_nonneg D.ray_scale_pos D.Theta_pos hgrowth.2
    amplitude_profile := hampProfile
    physical_profile_positive :=
      physicalProfile_pos D.a_pos D.epsilon_pos (fun t ht ↦ hZpos t ht.1)
    tangent_propagator := ?_ }⟩
  · intro ξ τ hτ
    have hp := hcoords ξ τ (hsub hτ)
    have hv := hrel ξ τ hτ
    exact (physical_pressure_positive (D.M ξ (D.time τ)) D.m D.v (D.r ξ) (D.w ξ)
      D.a_pos D.ray_scale_pos D.epsilon_pos
      (D.old_ray_nonzero _ (D.time_mem (hsub hτ))) (D.old_velocity_nonzero _ (D.time_mem (hsub hτ)))
      (D.old_tangent _ (D.time_mem (hsub hτ))) (hray ξ τ (hsub hτ)).2.2 hv.1
      D.sigma_pos D.sigma_small hK D.error_nonneg D.one_le_sigma_mul_Theta hτ.1
      (hτ.2.trans D.horizon_le_Theta) D.small (fun t _ ↦ hZ t) (fun t _ ↦ hfluxZ t) hZ0 hZ₁pos
      hp.1 hp.2.1 hp.2.2 hv.2.2 (D.action_error ξ (hsub hτ))).2
  · have hn := add_le_add (D.B_bound _ htframes) (D.E_bound D.center _ htframes)
    exact hcomp.1.trans (by nlinarith only [hn])
  · intro ξ u hu hutangent
    have hp := physical_tangent_propagator D.sigma_pos D.sigma_small D.horizon_pos
      D.horizon_le_Theta D.a_lower D.epsilon_pos D.one_le_Theta D.G_lower D.d_nonneg
      (ne_of_gt D.ray_scale_pos) D.propagator_small D.time_maps (D.M_continuous ξ) D.B_derivative
      D.old_ray_equation D.old_velocity_equation (D.ray_equation ξ) hu D.old_ray_nonzero
      D.old_velocity_nonzero D.old_tangent hutangent D.B_bound D.B_derivative_bound (D.E_bound ξ)
      (D.parent_decomposition ξ) D.initial_coupling D.initial_tilt D.initial_shear
      (D.initial_ray_error ξ) (fun t _ ↦ hZ t) (fun t _ ↦ hfluxZ t) hZ0 hZ₁pos
    exact physical_propagation_of_scaled u Z D.a_pos D.epsilon_pos hp.2.2

end Euler.PacketMovingFrame
