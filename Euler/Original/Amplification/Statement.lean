/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Amplification.NextFrame.Sizes.HorizonSize
import Euler.Original.Amplification.Growth
public import Euler.Original.Amplification.Stability.Family

/-!
# The hypotheses of Proposition 4.1 for one stage

The structure `PhysicalGeometryData` records the hypotheses of Proposition 4.1 (§4.1 of the
paper) for one stage, at every label `ξ` of the packet support:

* the parent shear (4.3), `M ξ = B + h q pᵀ + E ξ` with `h = c|m||v|`, where `m, v` are a ray and
  a transverse velocity (4.1) for the older gradient `B` and `p = m/|m|`, `q = v/|v|` is the
  frame of (4.2);
* a ray `r ξ` and a transverse velocity `w ξ` for the parent gradient `M ξ`;
* the frozen coefficients (4.4), through `B_pq(t₀) = a`, `B_nq(t₀) = aσ²` with `σ = √β`, and
  `h(t₀) = a/ε²`, together with the bounds `β ≤ 1/16` and `x_tar = 1/y ≥ 2`, and the scaled
  interval `[0, H] ⊆ [0, Θ]`, which reaches the target and extends at most one unit of `τ` past
  it, in place of the window `Θ⁻⁶⁰` of §4.1 (iii);
* the smallness hypothesis `10⁶ K e Θ⁴⁰ ≤ 1` for the stage error `e = 16(εΘ(4G)² + d)` and
  `K = neighborStabilityConstant`, in place of the smallness condition (4.5);
* the activation data (4.8), in the scaled coordinates (4.16).

The record holds no conclusions. Its elementary consequences are in
`Euler.Amplification.Guards`, and Proposition 4.1 for the record is
`PhysicalGeometryData.exists_geometry` in `Euler.Amplification`.

The amplitude `α = δ h_child/A_tar` of (4.13) is `primaryAmplitude`. The key lemma is
`primaryAmplitude_profile_bound`, the bound `sup α g ≤ P^c` of Claim 4, which follows from the
growth of the target size and the comparison of sizes in §4.6.

## Main definitions

* `PhysicalGeometryData`: the hypotheses of §4.1 for one stage.
* `PhysicalGeometryData.error`: the stage error `e = 16 (ε Θ (4G)² + d)`, in the role of `e∗` in
  (4.5).
* `PhysicalGeometryData.target`: the scaled target time `τ_tar = x_tar/√β`.
* `primaryAmplitude`, `PhysicalGeometryData.amplitude`: the amplitude `α` of (4.13).
* `PhysicalGeometryData.nextCoupling`, `PhysicalGeometryData.nextTilt`,
  `PhysicalGeometryData.nextCompression`: the quantities `a₂`, `β₂` and `p₂ · M p₂` of Claim 2.

## Main results

* `primaryAmplitude_target_identity`: the normalization (4.13), `α A_tar = δ h_child`.
* `primaryAmplitude_exponential_bound`: `α ≤ (4 Θ δ h_child / s₀) exp(-x)` when
  `s₀ exp(x) ≤ 4 Θ A_tar`, the bound `α ≤ P^c e^{-b x_prev}` of Claim 4.
* `primaryAmplitude_profile_bound`: `α V_λ ≤ 8 exp(6) δ h_child / s₀` on `[0, H]`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 4.1 and 4.6; Proposition 4.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2 to 6.
-/

public section

noncomputable section

namespace Euler.PacketMovingFrame

open Set Real Euler.PacketGrowth

/-- The primary amplitude `α(t) = δ hchild / (|r(t)| |w(t)|)` of (4.13), which rescales the
primary velocity so that its shear at the target time is `hchild`. -/
@[expose] def primaryAmplitude (δ hchild : ℝ) (r w : ℝ → ℝ^3) (t : ℝ) : ℝ :=
  δ*hchild/(‖r t‖*‖w t‖)

/-- The primary amplitude is nonnegative. -/
theorem primaryAmplitude_nonneg (δ hchild : ℝ) (r w : ℝ → ℝ^3) (t : ℝ)
    (hδ : 0 ≤ δ) (hh : 0 ≤ hchild) : 0 ≤ primaryAmplitude δ hchild r w t := by cas

/-- The normalization (4.13): `α |r||w| = δ hchild` whenever `|r||w| > 0`. -/
theorem primaryAmplitude_target_identity (δ hchild : ℝ) (r w : ℝ → ℝ^3) (t : ℝ)
    (ht : 0 < ‖r t‖ * ‖w t‖) :
    primaryAmplitude δ hchild r w t*(‖r t‖*‖w t‖) = δ*hchild := by
  unfold primaryAmplitude
  exact div_mul_cancel₀ _ (ne_of_gt ht)

/-- Exponential smallness of the amplitude, the bound `α ≤ P^c e^{-b x_prev}` of Claim 4: if the
target size grows like `s₀ exp x ≤ 4 Θ |r||w|`, then `α ≤ (4 Θ δ hchild / s₀) exp (-x)`. -/
theorem primaryAmplitude_exponential_bound (r w : ℝ → ℝ^3)
    {δ hchild s₀ Θ x t : ℝ} (hδ : 0 ≤ δ) (hh : 0 ≤ hchild) (hs₀ : 0 < s₀) (hΘ : 0 < Θ)
    (hgrowth : s₀ * exp x ≤ 4 * Θ * (‖r t‖ * ‖w t‖)) :
    primaryAmplitude δ hchild r w t ≤ (4*Θ*δ*hchild/s₀)*exp (-x) := by
  have hb := (ratio_bound_from_target_growth hs₀ hΘ (mul_nonneg hδ hh) le_rfl hgrowth).2
  simpa only [primaryAmplitude, mul_assoc] using hb

/-- The bound `sup α g ≤ P^c` of Claim 4 (§4.6): `α Z(τ) ≤ 8 exp(6) δ h_child / s₀` on the whole
interval `[0, H]`, including `τ < 1`, where `Z = V_λ` solves (4.21). The inputs are the lower
bound `|r||w| ≥ s₀ √(1 + P₀²) Z / 4` at the target time `T` and the bound of the ideal size
`√(1 + P₀²) Z` on `[0, H]` by `2 exp(6)` times its target value. -/
theorem primaryAmplitude_profile_bound (r w : ℝ → ℝ^3)
    {δ hchild s₀ σ T H targetTime : ℝ} {Z Z₁ : ℝ → ℝ}
    (hδ : 0 ≤ δ) (hh : 0 ≤ hchild) (hs₀ : 0 < s₀)
    (hσ : 0 < σ) (hσsmall : σ ≤ 1 / 4) (hT : 1 ≤ T) (hshort : H - T ≤ 1)
    (hZ : ∀ t, 0 ≤ t → HasDerivAt Z (Z₁ t) t)
    (hfluxZ : ∀ t, 0 ≤ t → HasDerivAt (fun s ↦ (1 + (σ ^ 2 * s ^ 2) ^ 2) * Z₁ s)
      (2 * (1 - σ ^ 2 * (σ ^ 2 * t ^ 2)) * Z t) t)
    (hZ0 : Z 0 = 1) (hZ₁0 : 0 ≤ Z₁ 0)
    (hlower : s₀ * idealPrimarySize σ Z T / 4 ≤ ‖r targetTime‖ * ‖w targetTime‖) :
    ∀ τ ∈ Icc 0 H, primaryAmplitude δ hchild r w targetTime*Z τ ≤ 8*exp 6*δ*hchild/s₀ := by
  let A := primaryAmplitude δ hchild r w targetTime
  have hA : 0 ≤ A := primaryAmplitude_nonneg δ hchild r w targetTime hδ hh
  have hZpos := scalarODE_global_positive hσ hσsmall hZ hfluxZ hZ0 hZ₁0
  have hT0 : 0 ≤ T := by linarith only [hT]
  have hIpos : 0 < idealPrimarySize σ Z T :=
    mul_pos (sqrt_pos.mpr (by positivity)) (hZpos T hT0)
  have htarget : 0 < ‖r targetTime‖*‖w targetTime‖ :=
    lt_of_lt_of_le (div_pos (mul_pos hs₀ hIpos) (by norm_num)) hlower
  have hid : A*(‖r targetTime‖*‖w targetTime‖) = δ*hchild :=
    primaryAmplitude_target_identity δ hchild r w targetTime htarget
  have hl : s₀*A*idealPrimarySize σ Z T ≤ 4*δ*hchild := by nlinarith
  intro τ hτ
  have hroot : 1 ≤ sqrt (1+(σ^2*τ^2)^2) := one_le_sqrt.mpr (by nlinarith [sq_nonneg (σ^2*τ^2)])
  have hz : Z τ ≤ idealPrimarySize σ Z τ := by
    have hb := mul_le_mul_of_nonneg_right hroot (hZpos τ hτ.1).le
    simpa only [one_mul, idealPrimarySize] using hb
  have hi := idealPrimarySize_le_two_exp_mul_of_le_horizon hσ hσsmall hZ hfluxZ hZ0 hZ₁0 hT
      hshort hτ.1 hτ.2
  have hz' := hz.trans hi
  have h1 := mul_le_mul_of_nonneg_left hz' (mul_nonneg hs₀.le hA)
  have h2 := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*exp (6:ℝ) by positivity)
  apply (le_div_iff₀ hs₀).mpr
  change A*Z τ*s₀ ≤ 8*exp 6*δ*hchild
  nlinarith only [h1, h2]

open Euler.PacketNormalizedPrimary Euler.PacketRay InnerProductSpace ContinuousLinearMap

/-- The hypotheses of Proposition 4.1 (§4.1) for one stage, at the labels `ξ : α` of the packet
support.

* Fields: the older gradient `B`, with derivative `B₁`; the parent gradient `M ξ` and its error
  `E ξ` in the decomposition (4.3); a ray `m` and a transverse velocity `v` for `B`, whose
  normalizations are the frame `p, q` of (4.2); a ray `r ξ` and a transverse velocity `w ξ` for
  `M ξ`, which at the central label are the `m(t, 0), v(t, 0)` of Proposition 4.1. The equations
  hold on the physical time set `S`.
* Scalars: `c` (the shear is `h = c|m||v|`), `s₀` (the ray scale of §4.2), `t₀` (the activation
  time), `a, ε` (the frozen coupling and small parameter of (4.4)), `σ = √β`, `y = 1/x_tar`,
  `Θ, H` (the scaled interval is `[0, H] ⊆ [0, Θ]`), `G` and `d` (the bounds `CG∗` on `‖B‖`
  and `E∗` on `‖E‖`), `lam` (the activation slope `λ`), and `δ, hchild` (the packet width and
  the child shear of (4.13)).
* Guards: `β ≤ 1/16`, `x_tar ≥ 2`, `x_tar/σ ≤ H ≤ Θ` with `H - x_tar/σ ≤ 1`, `a ≥ 1/2`,
  `Θ, G ≥ 1`, and the smallness hypothesis `small` in place of (4.5).
* Equations: `ṁ = -Bᵀm` and (4.1) for `B`, the same equations for `M ξ`, nonvanishing and
  `m · v = 0`, the decomposition (4.3), and the identities `B_pq(t₀) = a`, `B_nq(t₀) = aσ²` and
  `h(t₀) = a/ε²` of (4.4). At `τ = 0` the scaled ray and velocity (4.16) are within the stage
  error `e = 16 (ε Θ (4G)² + d)` of `(0, 0, 1)` and of `(U, V) = (-λ, 1)`, the activation
  data (4.8). -/
structure PhysicalGeometryData (α : Type*) where
  /-- The central label of the packet, the label `0` of the paper. -/
  center : α
  /-- The older gradient `B(t)` of (4.3), the gradient at the origin of an older Euler
  solution. -/
  B : ℝ → ℝ^3 →L[ℝ] ℝ^3
  /-- The time derivative `Ḃ` of the older gradient. -/
  B₁ : ℝ → ℝ^3 →L[ℝ] ℝ^3
  /-- The parent gradient `M ξ (t)` at label `ξ`. -/
  M : α → ℝ → ℝ^3 →L[ℝ] ℝ^3
  /-- The error `E ξ` of the parent gradient in the decomposition (4.3). -/
  E : α → ℝ → ℝ^3 →L[ℝ] ℝ^3
  /-- A ray `ṁ = -Bᵀm` for the older gradient `B`; `p = m/|m|`. -/
  m : ℝ → ℝ^3
  /-- A transverse velocity (4.1) for the older gradient `B`; `q = v/|v|`. -/
  v : ℝ → ℝ^3
  /-- The ray `r ξ (t)` of the parent gradient `M ξ` at label `ξ`. -/
  r : α → ℝ → ℝ^3
  /-- The transverse velocity `w ξ (t)` of the parent gradient `M ξ` at label `ξ`. -/
  w : α → ℝ → ℝ^3
  /-- The shear coefficient `c`, so that the shear of (4.3) is `h = c |m||v|`. -/
  c : ℝ
  /-- The ray scale `s₀` of §4.2, which normalizes the scaled ray (4.16). -/
  s₀ : ℝ
  /-- The activation time `t₀`. -/
  t₀ : ℝ
  /-- The frozen coupling `a = B_pq(t₀)` of (4.4). -/
  a : ℝ
  /-- The small parameter `ε = √(a/h∗)` of (4.4). -/
  ε : ℝ
  /-- The square root `σ = √β` of the normalized tilt `β = B_nq(t₀)/a` of (4.4). -/
  σ : ℝ
  /-- The reciprocal `y = 1/x_tar` of the target `x_tar` of (4.4). -/
  y : ℝ
  /-- The bound `Θ` of the scaled time, `0 ≤ τ ≤ Θ` in (4.4). -/
  Θ : ℝ
  /-- The end `H` of the scaled interval `[0, H]` on which the conclusions hold. -/
  H : ℝ
  /-- The bound `G` for `‖B‖`, in the role of `CG∗` in §4.1 (i). -/
  G : ℝ
  /-- The bound `d` for `‖E‖`, the `E∗` of (4.3). -/
  d : ℝ
  /-- The activation slope `λ`: at `τ = 0` the scaled velocity is near `(U, V) = (-λ, 1)`. -/
  lam : ℝ
  /-- The packet width `δ` of (4.13). -/
  δ : ℝ
  /-- The child shear `h_child` of (4.13), required of the next stage. -/
  hchild : ℝ
  /-- The physical time set on which the equations hold. -/
  S : Set ℝ
  /-- `σ > 0`, that is `β > 0`. -/
  sigma_pos : 0 < σ
  /-- `σ ≤ 1/4`, that is `β ≤ 1/16`: the smallness `β ≤ β₀` of §4.1 (iii). -/
  sigma_small : σ ≤ 1/4
  /-- `y > 0`. -/
  y_pos : 0 < y
  /-- `y ≤ 1/2`, that is `x_tar ≥ 2`. -/
  y_small : y ≤ 1/2
  /-- The scaled interval reaches the target: `τ_tar = x_tar/σ ≤ H`. -/
  target_le_horizon : y⁻¹/σ ≤ H
  /-- `H ≤ Θ`. -/
  horizon_le_Theta : H ≤ Θ
  /-- `H - τ_tar ≤ 1` with `τ_tar = y⁻¹/σ`: the scaled interval extends at most one unit of `τ`
  past the target, in place of the window `Θ⁻⁶⁰` of §4.1 (iii). -/
  short_extension : H-y⁻¹/σ ≤ 1
  /-- `a ≥ 1/2`, from `a ∈ [1/2, 2]` in (4.4). -/
  a_lower : 1/2 ≤ a
  /-- `ε > 0`. -/
  epsilon_pos : 0 < ε
  /-- `Θ ≥ 1`. -/
  one_le_Theta : 1 ≤ Θ
  /-- `G ≥ 1`, as `G∗ ≥ 1` in §4.1 (i). -/
  G_lower : 1 ≤ G
  /-- `d ≥ 0`. -/
  d_nonneg : 0 ≤ d
  /-- `s₀ > 0`. -/
  ray_scale_pos : 0 < s₀
  /-- `λ ≥ 0`, the sign `v_p(t₀, 0) ≤ 0` of (4.8). -/
  slope_nonneg : 0 ≤ lam
  /-- `δ ≥ 0`. -/
  delta_nonneg : 0 ≤ δ
  /-- `h_child ≥ 0`. -/
  child_nonneg : 0 ≤ hchild
  /-- The smallness hypothesis `10⁶ K e Θ⁴⁰ ≤ 1`, with `K = neighborStabilityConstant` and the
  stage error `e = 16 (ε Θ (4G)² + d)`, in place of the smallness condition (4.5). -/
  small : 1000000*neighborStabilityConstant*(16*(ε*Θ*(4*G)^2+d))*Θ^40 ≤ 1
  /-- The scaled interval `[0, Θ]` maps into `S` under `τ ↦ t₀ + (ε/a)τ`. -/
  time_maps : MapsTo (physicalTime t₀ a ε) (Icc 0 Θ) S
  /-- Each parent gradient `M ξ` is continuous on `S`. -/
  M_continuous : ∀ ξ, ContinuousOn (M ξ) S
  /-- `B` has derivative `B₁` on `S`. -/
  B_derivative : ∀ t ∈ S, HasDerivWithinAt B (B₁ t) S t
  /-- `m` is a ray for `B`: `ṁ = -Bᵀm`. -/
  old_ray_equation : ∀ t ∈ S, HasDerivWithinAt m (-(B t).adjoint (m t)) S t
  /-- `v` is a transverse velocity (4.1) for `B`. -/
  old_velocity_equation : ∀ t ∈ S, HasDerivWithinAt v
    (-(B t) (v t)+(2*⟪m t, (B t) (v t)⟫_ℝ/‖m t‖^2) • m t) S t
  /-- `r ξ` is a ray for `M ξ`: `ṙ = -(M ξ)ᵀ r`. -/
  ray_equation : ∀ ξ t, t ∈ S → HasDerivWithinAt (r ξ) (-(M ξ t).adjoint (r ξ t)) S t
  /-- `w ξ` is a transverse velocity (4.1) for `M ξ`. -/
  velocity_equation : ∀ ξ t, t ∈ S → HasDerivWithinAt (w ξ)
    (-(M ξ t) (w ξ t)+(2*⟪r ξ t, (M ξ t) (w ξ t)⟫_ℝ/‖r ξ t‖^2) • r ξ t) S t
  /-- `m ≠ 0` on `S`. -/
  old_ray_nonzero : ∀ t ∈ S, m t ≠ 0
  /-- `v ≠ 0` on `S`. -/
  old_velocity_nonzero : ∀ t ∈ S, v t ≠ 0
  /-- `m · v = 0` on `S`. -/
  old_tangent : ∀ t ∈ S, ⟪m t, v t⟫_ℝ = 0
  /-- `r ξ · w ξ = 0` at `t₀`; (4.1) preserves it. -/
  initial_tangent : ∀ ξ, ⟪r ξ t₀, w ξ t₀⟫_ℝ = 0
  /-- `‖B‖ ≤ G` on `S`, as in §4.1 (i). -/
  B_bound : ∀ t ∈ S, ‖B t‖ ≤ G
  /-- `‖Ḃ‖ ≤ G²` on `S`, as in §4.1 (i). -/
  B_derivative_bound : ∀ t ∈ S, ‖B₁ t‖ ≤ G^2
  /-- `‖E ξ‖ ≤ d` on `S`, as in (4.3). -/
  E_bound : ∀ ξ t, t ∈ S → ‖E ξ t‖ ≤ d
  /-- The parent shear (4.3): `M ξ = B + h q pᵀ + E ξ` with `h = c|m||v|`, `p = m/|m|` and
  `q = v/|v|`. -/
  parent_decomposition : ∀ ξ t, t ∈ S → M ξ t = B t+
    primaryShear c m v t • rankOne ℝ (unit (v t)) (unit (m t))+E ξ t
  /-- `B_pq(t₀) = a`, the frozen coupling of (4.4). -/
  initial_coupling : rescaledFrame B m v t₀ a ε 0 0 1 = a
  /-- `B_nq(t₀) = aσ² = aβ`, the frozen tilt of (4.4). -/
  initial_tilt : rescaledFrame B m v t₀ a ε 0 2 1 = a*σ^2
  /-- `h(t₀) = a/ε²`, that is `ε = √(a/h∗)` with `h∗ = h(t₀)`, as in (4.3) and (4.4). -/
  initial_shear : rescaledShear c m v t₀ a ε 0 = a/ε^2
  /-- At `τ = 0` the scaled ray (4.16) of every label is within `e` of `(P, Q, N) = (0, 0, 1)`. -/
  initial_ray_error : ∀ ξ,
    norm3 (scaledRay m v (r ξ) s₀ t₀ a ε 0 0) (scaledRay m v (r ξ) s₀ t₀ a ε 0 1)
      (scaledRay m v (r ξ) s₀ t₀ a ε 0 2-1) ≤ 16*(ε*Θ*(4*G)^2+d)
  /-- At `τ = 0` the scaled velocity (4.16) of every label is within `e` of `(U, V) = (-λ, 1)`:
  the activation data (4.8). -/
  initial_velocity_error : ∀ ξ, |scaledVelocity m v (w ξ) t₀ a ε 0 1-1|+
    |scaledVelocity m v (w ξ) t₀ a ε 0 0+lam| ≤ 16*(ε*Θ*(4*G)^2+d)

namespace PhysicalGeometryData

variable {α : Type*}

/-- The stage error `e = 16 (ε Θ (4G)² + d)`, in the role of `e∗` in (4.5). -/
@[expose] def error (D : PhysicalGeometryData α) : ℝ := 16*(D.ε*D.Θ*(4*D.G)^2+D.d)

/-- The scaled target time `τ_tar = x_tar/σ = y⁻¹/σ`, the target `x = x_tar` in the time `τ`. -/
@[expose] def target (D : PhysicalGeometryData α) : ℝ := D.y⁻¹/D.σ

/-- Rescaled time `τ` converted to physical time `t₀ + (ε/a) τ`. -/
@[expose] def time (D : PhysicalGeometryData α) (τ : ℝ) : ℝ := physicalTime D.t₀ D.a D.ε τ

/-- The physical target time `t_tar = t₀ + (ε/a) τ_tar`. -/
@[expose] def targetTime (D : PhysicalGeometryData α) : ℝ := D.time D.target

/-- The scaled ray `(P, Q, N)` of (4.16) at label `ξ` and scaled time `τ`, in the frame
`(p, q, n)`. -/
@[expose] def ray (D : PhysicalGeometryData α) (ξ : α) (τ : ℝ) : Fin 3 → ℝ :=
  scaledRay D.m D.v (D.r ξ) D.s₀ D.t₀ D.a D.ε τ

/-- The scaled velocity `(U, V, W)` of (4.16) at label `ξ` and scaled time `τ`. -/
@[expose] def velocity (D : PhysicalGeometryData α) (ξ : α) (τ : ℝ) : Fin 3 → ℝ :=
  scaledVelocity D.m D.v (D.w ξ) D.t₀ D.a D.ε τ

/-- The size `|r ξ||w ξ|` of label `ξ` at rescaled time `τ`. -/
@[expose] def size (D : PhysicalGeometryData α) (ξ : α) (τ : ℝ) : ℝ :=
  ‖D.r ξ (D.time τ)‖*‖D.w ξ (D.time τ)‖

/-- The target size `A_tar = |r(t_tar)||w(t_tar)|` of Claim 3, at the central label. -/
@[expose] def targetSize (D : PhysicalGeometryData α) : ℝ := D.size D.center D.target

/-- The amplitude `α = δ hchild / A_tar` of (4.13). -/
@[expose] def amplitude (D : PhysicalGeometryData α) : ℝ :=
  primaryAmplitude D.δ D.hchild (D.r D.center) (D.w D.center) D.targetTime

/-- The next coupling `a₂ = p₂ · M q₂` of Claim 2, with `p₂ = r/|r|` and `q₂ = w/|w|` at the
central label and the target time. -/
@[expose] def nextCoupling (D : PhysicalGeometryData α) : ℝ :=
  normalizedCoupling (D.M D.center D.targetTime)
    (D.r D.center D.targetTime) (D.w D.center D.targetTime)

/-- The next tilt `β₂ = (n₂ · M q₂)/a₂` of Claim 2, with `n₂ = p₂ × q₂`. -/
@[expose] def nextTilt (D : PhysicalGeometryData α) : ℝ :=
  normalizedTilt (D.M D.center D.targetTime)
    (D.r D.center D.targetTime) (D.w D.center D.targetTime)

/-- The compression `p₂ · M p₂` along the next ray, bounded in (4.11) of Claim 2. -/
@[expose] def nextCompression (D : PhysicalGeometryData α) : ℝ :=
  normalizedCoupling (D.M D.center D.targetTime)
    (D.r D.center D.targetTime) (D.r D.center D.targetTime)

/-- The shear `h(t_tar) = c |m||v|` of (4.3) at the physical target time. -/
@[expose] def targetShear (D : PhysicalGeometryData α) : ℝ :=
  primaryShear D.c D.m D.v D.targetTime

end PhysicalGeometryData

end Euler.PacketMovingFrame
