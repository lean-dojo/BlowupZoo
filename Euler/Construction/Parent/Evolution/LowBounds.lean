/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Parent.Evolution.State
import Euler.Packets.Physical.Bounds.LowBounds

/-!
# Low-order source guards along the iteration

A `LowBounds` record holds one-sided lower bounds for the symmetric part of the initial velocity
gradient, `-Be` outside the core `|x| ≥ r` and `-Bc` inside it, together with an upper bound `K` for
the pressure Hessian and a smallness condition on `T`. These are the hypotheses (3.11) of the
packet construction, maintained from stage to stage as the bounds of §5.4 (iii) of the paper. This
file builds such a record from a physical Euler evolution, and carries it from one parent to the
next: if the new initial gradient differs from the old one by at most `e` in operator norm, both
lower bounds degrade by `e`. The only other input for the update is the pressure Hessian bound of
the new evolution.

## Main definitions

* `Euler.ParentPacketFrames.Evolution.lowBoundsFromPhysical`: the low bounds of a parent carrying an
  Euler evolution.
* `Euler.ParentPacketFrames.Evolution.updateLowBounds`: the low bounds of the next parent.

## Main results

* `Euler.PacketPhysicalLowBounds.quadratic_lower_of_difference`: a lower quadratic bound survives a
  perturbation of norm `e` with loss `e`.
* `Euler.ParentPacketFrames.Evolution.initial_gradient_lower_exterior`,
  `Euler.ParentPacketFrames.Evolution.initial_gradient_lower_core`: the exterior and core lower
  bounds on the initial Eulerian velocity gradient.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 17.1.
-/

public section

noncomputable section

namespace Euler.PacketPhysicalLowBounds

open InnerProductSpace ContinuousLinearMap
open Euler.PacketCofactor (EndSpace)

/-- A matrix of norm at most `e` satisfies `-e‖z‖² ≤ ⟪M z, z⟫`. -/
theorem quadratic_lower_of_norm (M : EndSpace) (e : ℝ) (he : ‖M‖ ≤ e) (z : ℝ^3) :
    -e*‖z‖^2 ≤ ⟪M z,z⟫_ℝ := by
  have h := (quadratic_le_norm (-M) z).trans
    (mul_le_mul_of_nonneg_right (by simpa only [norm_neg] using he) (sq_nonneg ‖z‖))
  simp only [neg_apply,inner_neg_left] at h
  linarith only [h]

/-- A lower quadratic bound `-C‖z‖²` for `M` gives the bound `-(C+e)‖z‖²` for any `N` with
`‖N - M‖ ≤ e`. -/
private theorem quadratic_lower_of_difference (M N : EndSpace) (C e : ℝ)
    (hC : ∀ z, -C * ‖z‖ ^ 2 ≤ ⟪M z, z⟫_ℝ) (he : ‖N - M‖ ≤ e) (z : ℝ^3) :
    -(C+e)*‖z‖^2 ≤ ⟪N z,z⟫_ℝ := by
  have h := quadratic_lower_of_norm (N-M) e he z
  simp only [sub_apply,inner_sub_left] at h
  nlinarith only [h,hC z]

end Euler.PacketPhysicalLowBounds

namespace Euler.ParentPacketFrames.Evolution

open Set InnerProductSpace EulerMeanHarmonic Euler.PacketPhysicalLowBounds

variable {A : Parent} (E : Evolution A)

/-- The stored initial strain of the parent is the Eulerian velocity gradient at time zero,
evaluated at the rescaled label `ℓ x`. -/
theorem initialStrain_eq (x : ℝ^3) :
    A.initialStrain.field x=fderiv ℝ (fun y ↦ E.velocity (0,y)) (A.ell • x) :=
  A.initialStrain_physical (fun t y ↦ E.velocity (t,y))
    (fun t _ ↦ (E.velocity_smooth t).differentiable (by simp) |>.differentiableAt)
    E.velocity_match x

/-- Outside the core, `|x| ≥ r`, the initial Eulerian velocity gradient obeys the exterior lower
bound `-Be‖z‖²` of `H`. -/
private theorem initial_gradient_lower_exterior (H : LowBounds A) (x : ℝ^3)
    (hx : H.r ≤ ‖x‖) (z : ℝ^3) :
    -H.Be*‖z‖^2 ≤ ⟪fderiv ℝ (fun y ↦ E.velocity (0,y)) x z,z⟫_ℝ := by
  have hx' : H.r ≤ ‖A.ell • (A.ell⁻¹ • x)‖ := by
    simpa only [smul_smul,mul_inv_cancel₀ A.ell_pos.ne',one_smul] using hx
  have h := H.exterior_lower (A.ell⁻¹ • x) hx' z
  rw [E.initialStrain_eq] at h
  simpa only [smul_smul,mul_inv_cancel₀ A.ell_pos.ne',one_smul] using h

/-- Inside the core, `|x| < r`, the initial Eulerian velocity gradient obeys the core lower bound
`-Bc‖z‖²` of `H`. -/
private theorem initial_gradient_lower_core (H : LowBounds A) (x : ℝ^3)
    (hx : ‖x‖ < H.r) (z : ℝ^3) :
    -H.Bc*‖z‖^2 ≤ ⟪fderiv ℝ (fun y ↦ E.velocity (0,y)) x z,z⟫_ℝ := by
  have hx' : ‖A.ell • (A.ell⁻¹ • x)‖ < H.r := by
    simpa only [smul_smul,mul_inv_cancel₀ A.ell_pos.ne',one_smul] using hx
  have h := H.core_lower (A.ell⁻¹ • x) hx' z
  rw [E.initialStrain_eq] at h
  simpa only [smul_smul,mul_inv_cancel₀ A.ell_pos.ne',one_smul] using h

/-- The low-order bounds of a parent carrying an Euler evolution, built from explicit exterior
and core lower bounds of the initial velocity gradient, an upper bound `K` on the force
Hessian, and the smallness condition `K T²/2 + Be T + C₂ Bc r³ T ≤ 1/2`. -/
@[expose] def lowBoundsFromPhysical (Be Bc L r K : ℝ)
    (hBe : 0 ≤ Be) (hBc : 0 ≤ Bc) (hL : boundaryLocalizationC1 * Bc ≤ L)
    (hr : 0 ≤ r) (hrq : r ≤ 1 / 4) (hK : 0 ≤ K)
    (hexterior : ∀ x, r ≤ ‖x‖ → ∀ z : ℝ^3,
      -Be*‖z‖^2 ≤ ⟪fderiv ℝ (fun y ↦ E.velocity (0,y)) x z,z⟫_ℝ)
    (hcore : ∀ x, ‖x‖ < r → ∀ z : ℝ^3,
      -Bc*‖z‖^2 ≤ ⟪fderiv ℝ (fun y ↦ E.velocity (0,y)) x z,z⟫_ℝ)
    (hpressure : ∀ t x z, ⟪fderiv ℝ (E.force t) x z,z⟫_ℝ ≤ K*‖z‖^2)
    (hsmall : K*(A.T^2/2)+Be*A.T+boundaryLocalizationC2*Bc*r^3*A.T ≤ 1/2) :
    LowBounds A :=
  A.lowBoundsOfPhysical (fun t y ↦ E.velocity (t,y)) E.force
    (fun t _ ↦ (E.velocity_smooth t).differentiable (by simp) |>.differentiableAt)
    (fun t _ ↦ (E.force_smooth t).differentiable (by simp) |>.differentiableAt)
    E.velocity_match E.acceleration_match Be Bc L r K hBe hBc hL hr hrq hK
    hexterior hcore hpressure hsmall

/-- The low-order bounds of the next parent `N`. The old bounds `Be`, `Bc` grow to `Be + e`,
`Bc + e` when the initial velocity gradients of the two evolutions differ by at most `e`; the
pressure bound `K` and the smallness condition are hypotheses on the new evolution. -/
@[expose] def updateLowBounds {N : Parent} (F : Evolution N) (H : LowBounds A)
    (e K : ℝ) (he : 0 ≤ e) (hK : 0 ≤ K)
    (herror : ∀ x, ‖fderiv ℝ (fun y ↦ F.velocity (0, y)) x -
      fderiv ℝ (fun y ↦ E.velocity (0, y)) x‖ ≤ e)
    (hpressure : ∀ t x z, ⟪fderiv ℝ (F.force t) x z, z⟫_ℝ ≤ K * ‖z‖ ^ 2)
    (hsmall : K * (N.T ^ 2 / 2) + (H.Be + e) * N.T +
      boundaryLocalizationC2 * (H.Bc + e) * H.r ^ 3 * N.T ≤ 1 / 2) : LowBounds N :=
  F.lowBoundsFromPhysical (H.Be+e) (H.Bc+e)
    (boundaryLocalizationC1*(H.Bc+e)+1) H.r K
    (add_nonneg H.Be_nonneg he) (add_nonneg H.Bc_nonneg he)
    (by linarith) H.r_nonneg H.r_le_quarter hK
    (fun x hx z ↦ by
      exact quadratic_lower_of_difference _ _ H.Be e
        (E.initial_gradient_lower_exterior H x hx) (herror x) z)
    (fun x hx z ↦ by
      exact quadratic_lower_of_difference _ _ H.Bc e
        (E.initial_gradient_lower_core H x hx) (herror x) z)
    hpressure hsmall

end Euler.ParentPacketFrames.Evolution
