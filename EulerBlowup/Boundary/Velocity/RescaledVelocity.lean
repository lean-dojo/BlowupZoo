/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Velocity.MainTerms
public import PDE.Fluid.Incompressible.StreamFunction
import PDE.FDeriv.Calculus
import PDE.FDeriv.Reflection.Coordinate

/-!
# The main term of the 3D velocity (Part I, (6.44)-(6.49))

## Motivation

The main stream `Ψ` of (6.40) solves the Poisson equation of the half-plane. How is the 3D
velocity near the wall written in terms of `Ψ`? The answer is the split `u = u_M + u_R` into the
planar velocity of `Ψ` and a remainder, which every later comparison with the 2D velocity
estimates (step 2 of the Euler outline, the elliptic estimates; question `bb-euler`).

## The idea

Near the origin the rescaled stream function `φ` of the axisymmetric Euler equations is recovered
from the main stream `Ψ` of (6.40): inside the disc `|x| < R₄` where `χ₄ = 1`,
`φ r^{1/2} = Ψ + Ψ₂` with `Ψ₂ = -a C_l² φ_xy(0) κ`, `a = 3/4` (`streamCorrection`), so
`φ = r^{-1/2} (Ψ + Ψ₂)` (`eq_mul_inverseFactor`; `inverseFactor c = r^{-1/2}`). Since
`∂_x r = 0` and `∂_y r = -C_l`, the velocity `u = -φ_y + (C_l/r) φ`, `v = φ_x` of (6.13) is

`u = -(Ψ + Ψ₂)_y r^{-1/2} + (C_l/2) (Ψ + Ψ₂) r^{-3/2}`, `v = (Ψ + Ψ₂)_x r^{-1/2}`

(`rescaledVelocity_zero_eq`, `rescaledVelocity_one_eq`), that is (6.45)-(6.49),
`u = u_M + u_R`, `v = v_M + v_R` with `(u_M, v_M) = ∇^⊥Ψ` and

`u_R = -Ψ_y (r^{-1/2} - 1) + (C_l/2) r^{-3/2} Ψ - (Ψ₂ r^{-1/2})_y + C_l r^{-3/2} Ψ₂`,
`v_R = (r^{-1/2} - 1) Ψ_x + r^{-1/2} Ψ₂,x`

(`velocityRemainder`, `rescaledVelocity_eq`). The identities hold on the whole disc, so they hold
for the velocity gradient as well (`partialDeriv_rescaledVelocity_zero`,
`partialDeriv_rescaledVelocity_one`), and the strain of the 3D velocity at the origin is
`u_x(0) = -φ_xy(0)` (`partialDeriv_rescaledVelocity_zero_zero`). The proofs are the product rule
and algebra, with `χ₄ = 1` and `r ≥ 255/256` on the disc; the formula at the origin uses that `φ`
vanishes on the wall.

## Main results

* `streamCorrection c φ`, `nearStream c φ`, `inverseFactor c`, `velocityRemainder c φ`
  (definitions): the correction `Ψ₂`, the stream `P = Ψ + Ψ₂`, the factor `w = r^{-1/2}` and the
  remainder `(u_R, v_R)`.
* `eq_mul_inverseFactor`: `φ = (Ψ + Ψ₂) r^{-1/2}` on the closed disc `|x| ≤ R₄`, for **all**
  `C_l > 0` and all functions `φ`.
* `rescaledVelocity_zero_eq`, `rescaledVelocity_one_eq` ((6.45), (6.49)): the two components of
  the velocity on `B(0, R₄)`, for all `C_l > 0` and all `C²` functions `φ`.
* `rescaledVelocity_eq`: `(u, v) = ∇^⊥Ψ + (u_R, v_R)` on `B(0, R₄)`, the same scope.
* `partialDeriv_rescaledVelocity_zero`, `partialDeriv_rescaledVelocity_one`: the gradient of the
  two components on `B(0, R₄)` in terms of `P`, `w` and their derivatives.
* `partialDeriv_rescaledVelocity_zero_zero`: `u_x(0) = -φ_xy(0)` for every rescaled stream
  (`IsRescaledStream c ω φ`).
* The factor `w`: `le_radius_of_norm_lt` (`r ≥ 255/256` inside `B(0, R₄)`),
  `mul_abs_le_of_norm_lt` (`C_l |x_j| ≤ 1/256` there), `inverseFactor_le_two`,
  `abs_inverseFactor_sub_one_le` (`|w - 1| ≤ 2 |1 - r|` where `r ≥ 1/4`),
  `contDiffAt_inverseFactor`, `partialDeriv_inverseFactor` (`∂_x w = 0`,
  `∂_y w = (C_l/2) w³`).
* `contDiff_nearStream`, `contDiff_streamCorrection`: `P` is `C²` and `Ψ₂` is smooth.

## Relations

The main stream and the identity `φ† χ₄ = Ψ + Ψ₂` (`localizedStream_eq_mainStream_sub`) are in
`MainTerms.lean`; the cutoff `χ₄` and its radius `R₄` in `Localized/Setting.lean`; the profile `κ`
in `Localized/CorrectionProfile.lean`; the velocity `rescaledVelocity` and the class
`IsRescaledStream` in `Interfaces/Statements.lean`.

The rest of the folder builds on these identities: `RescaledVelocityBounds.lean` (the bounds
(6.61b)), `RescaledVelocityHolder.lean`, `RescaledVelocityComparison.lean` and
`RescaledVelocityExpansion.lean` (the comparison with the 2D velocity), and
`RemainderPowerBounds.lean`, `RemainderDecomposition.lean` (the remainder). In `Stability/`,
`Stability/CouplingIdentity.lean` uses `rescaledVelocity_eq` and
`partialDeriv_rescaledVelocity_zero_zero`, and `Stability/LowerOperatorTerms.lean` and
`Stability/LowerComparison.lean` use the remainder. The factor `inverseFactor` is used by more
than seventy declarations of other modules.

## What stays open

Nothing in this module. The identities hold inside the disc `|x| < R₄`, where `χ₄ = 1`; no bound
of the velocity or of the remainder is proved here.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.40)-(6.49).
-/

@[expose] public section

noncomputable section

open PDE (laplacian)
open Set Filter Metric
open scoped Topology

open PDE (contDiffAt_partialDeriv partialDeriv_add partialDeriv_congr_nhds partialDeriv_const_smul
  partialDeriv_inv partialDeriv_neg)

open PDE (partialDeriv_mul)

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

/-! ### Definitions -/

/-- The correction `Ψ₂ = -a C_l² φ_xy(0) κ`, `a = 3/4`, of Part I (6.40), so that
`φ† χ₄ = Ψ + Ψ₂`. -/
def streamCorrection (c : ℝ) (φ : ℝ^2 → ℝ) (x : ℝ^2) : ℝ :=
  -(3 / 4 * c ^ 2 * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0) * correctionProfile x

/-- The stream `Ψ + Ψ₂` of the main stream and its correction, which equals `φ r^{1/2}` on the disc
`|x| ≤ R₄`. -/
def nearStream (c : ℝ) (φ : ℝ^2 → ℝ) (x : ℝ^2) : ℝ :=
  mainStream c φ x + streamCorrection c φ x

/-- The inverse integrating factor `r^{-1/2} = (1 - C_l y)^{-1/2}`. -/
def inverseFactor (c : ℝ) (x : ℝ^2) : ℝ :=
  (integratingFactor c x)⁻¹

/-- The remainder `(u_R, v_R)` of the 3D velocity, Part I (6.46) and (6.49):
`u_R = -Ψ_y (r^{-1/2} - 1) + (C_l/2) r^{-3/2} Ψ - Ψ₂,y r^{-1/2} + (C_l/2) r^{-3/2} Ψ₂` (which is
`-(Ψ₂ r^{-1/2})_y + C_l r^{-3/2} Ψ₂` in the last two terms) and
`v_R = (r^{-1/2} - 1) Ψ_x + r^{-1/2} Ψ₂,x`, with `Ψ = mainStream c φ` and
`Ψ₂ = streamCorrection c φ`. -/
def velocityRemainder (c : ℝ) (φ : ℝ^2 → ℝ) (x : ℝ^2) : ℝ^2 :=
  WithLp.toLp 2 ![
    -(∂[(1 : Fin 2)] (mainStream c φ)) x * (inverseFactor c x - 1) +
      c / 2 * mainStream c φ x * inverseFactor c x ^ 3 -
      (∂[(1 : Fin 2)] (streamCorrection c φ)) x * inverseFactor c x +
      c / 2 * streamCorrection c φ x * inverseFactor c x ^ 3,
    (inverseFactor c x - 1) * (∂[(0 : Fin 2)] (mainStream c φ)) x +
      (∂[(0 : Fin 2)] (streamCorrection c φ)) x * inverseFactor c x]

variable {c : ℝ} {ω φ : ℝ^2 → ℝ}

/-! ### The inverse integrating factor -/

/-- Inside `B(0, R₄)` the radius is at least `255/256`: `C_l |y| ≤ 1/256`. -/
theorem mul_abs_le_of_norm_lt (hc : 0 < c) {x : ℝ^2} (hx : ‖x‖ < cutoffRadius c 4) (j : Fin 2) :
    c * |x j| ≤ 1 / 256 := by
  have h1 : |x j| ≤ ‖x‖ := by simpa using PiLp.norm_apply_le x j
  have h2 : c * cutoffRadius c 4 = 1 / 256 := by
    rw [mul_cutoffRadius hc.ne']; norm_num
  nlinarith

/-- Inside `B(0, R₄)` the radius `r = 1 - C_l y` satisfies `255/256 ≤ r`. -/
theorem le_radius_of_norm_lt (hc : 0 < c) {x : ℝ^2} (hx : ‖x‖ < cutoffRadius c 4) :
    255 / 256 ≤ radius c x := by
  have h := mul_abs_le_of_norm_lt hc hx 1
  have h' : c * x 1 ≤ c * |x 1| := mul_le_mul_of_nonneg_left (le_abs_self _) hc.le
  unfold radius
  linarith

/-- The radius is positive inside `B(0, R₄)`. -/
theorem radius_pos_of_norm_lt_cutoffRadius (hc : 0 < c) {x : ℝ^2}
    (hx : ‖x‖ < cutoffRadius c 4) : 0 < radius c x :=
  lt_of_lt_of_le (by norm_num) (le_radius_of_norm_lt hc hx)

/-- The inverse integrating factor is positive where the radius is. -/
theorem inverseFactor_pos {x : ℝ^2} (hx : 0 < radius c x) : 0 < inverseFactor c x :=
  inv_pos.mpr (Real.sqrt_pos.mpr hx)

/-- `r^{-1/2} ≤ 2` where `r ≥ 1/4`. -/
theorem inverseFactor_le_two {x : ℝ^2} (hx : 1 / 4 ≤ radius c x) : inverseFactor c x ≤ 2 := by
  unfold inverseFactor integratingFactor
  have hs : 1 / 2 ≤ Real.sqrt (radius c x) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  rw [inv_le_comm₀ (by linarith) (by norm_num)]
  linarith

/-- `|r^{-1/2} - 1| ≤ 2 |1 - r|` where `r ≥ 1/4`. -/
theorem abs_inverseFactor_sub_one_le {x : ℝ^2} (hx : 1 / 4 ≤ radius c x) :
    |inverseFactor c x - 1| ≤ 2 * |1 - radius c x| := by
  unfold inverseFactor integratingFactor
  set q := Real.sqrt (radius c x)
  have hq : 1 / 2 ≤ q := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hq2 : q ^ 2 = radius c x := Real.sq_sqrt (by linarith)
  have hqne : q ≠ 0 := by positivity
  rw [show q⁻¹ - 1 = (1 - q ^ 2) / (q * (1 + q)) by field_simp; ring, hq2, abs_div,
    abs_of_pos (by positivity : 0 < q * (1 + q))]
  rw [div_le_iff₀ (by positivity)]
  have hq1 : 1 / 2 ≤ q * (1 + q) := by nlinarith
  nlinarith [abs_nonneg (1 - radius c x)]

/-- The inverse integrating factor is differentiable where the radius is positive. -/
theorem differentiableAt_inverseFactor {x : ℝ^2} (hx : 0 < radius c x) :
    DifferentiableAt ℝ (inverseFactor c) x :=
  ((contDiffAt_integratingFactor hx).differentiableAt (by norm_num)).inv
    (Real.sqrt_pos.mpr hx).ne'

/-- The inverse integrating factor is `C²` where the radius is positive. -/
theorem contDiffAt_inverseFactor {x : ℝ^2} (hx : 0 < radius c x) :
    ContDiffAt ℝ 2 (inverseFactor c) x :=
  (contDiffAt_integratingFactor hx).inv (Real.sqrt_pos.mpr hx).ne'

/-- `∂_x r^{-1/2} = 0` and `∂_y r^{-1/2} = (C_l/2) r^{-3/2}`. -/
theorem partialDeriv_inverseFactor {x : ℝ^2} (hx : 0 < radius c x) (k : Fin 2) :
    (∂[k] (inverseFactor c)) x = if k = 1 then c / 2 * inverseFactor c x ^ 3 else 0 := by
  have hq : integratingFactor c x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have h := partialDeriv_inv k (integratingFactor c) x
    ((contDiffAt_integratingFactor hx).differentiableAt (by norm_num)) hq
  change (∂[k] (fun y ↦ (integratingFactor c y)⁻¹)) x = _
  rw [h, partialDeriv_integratingFactor hx k]
  unfold inverseFactor
  split_ifs
  · field_simp
  · simp

/-- `C_l / r = C_l r^{-1/2} r^{-1/2}`. -/
theorem div_radius_eq {x : ℝ^2} (hx : 0 < radius c x) :
    c / radius c x = c * inverseFactor c x ^ 2 := by
  unfold inverseFactor integratingFactor
  rw [inv_pow, Real.sq_sqrt hx.le, div_eq_mul_inv]

/-! ### The velocity near the origin -/

/-- **`φ = r^{-1/2} (Ψ + Ψ₂)` near the origin.** On the closed disc `|x| ≤ R₄`, where `χ₄ = 1`,
`φ = (Ψ + Ψ₂) r^{-1/2}`, the second identity of Part I (6.41). It is the link between the stream
of the cylinder and the main stream, from which the formulas of the velocity follow. Proof: the
definition of the main stream gives `φ r^{1/2} χ₄ = Ψ + Ψ₂`, and `r > 0` on the disc. -/
theorem eq_mul_inverseFactor (hc : 0 < c) (φ : ℝ^2 → ℝ) {x : ℝ^2}
    (hx : ‖x‖ ≤ cutoffRadius c 4) :
    φ x = nearStream c φ x * inverseFactor c x := by
  have hr : 0 < radius c x := by
    refine radius_pos_of_norm_lt hc (hx.trans_lt ?_)
    have h2 : c * cutoffRadius c 4 = 1 / 256 := by rw [mul_cutoffRadius hc.ne']; norm_num
    rw [lt_div_iff₀ hc]; linarith
  have hq : integratingFactor c x ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have h := localizedStream_eq_mainStream_sub c φ x
  rw [localCutoff_eq_one hc hx, mul_one, weightedStream] at h
  unfold nearStream streamCorrection inverseFactor
  rw [show mainStream c φ x + -(3 / 4 * c ^ 2 * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0) *
      correctionProfile x = φ x * integratingFactor c x by rw [h]; ring]
  field_simp

/-- The near stream `Ψ + Ψ₂` is `C²`. -/
theorem contDiff_nearStream (hc : 0 < c) (hφ : ContDiff ℝ 2 φ) :
    ContDiff ℝ 2 (nearStream c φ) := by
  have h2 : ContDiff ℝ 2 correctionProfile := by exact_mod_cast contDiff_correctionProfile 2
  exact (contDiff_mainStream hc hφ).add (contDiff_const.mul h2)

/-- The correction `Ψ₂` is smooth. -/
theorem contDiff_streamCorrection (c : ℝ) (φ : ℝ^2 → ℝ) (k : ℕ) :
    ContDiff ℝ k (streamCorrection c φ) :=
  contDiff_const.mul (contDiff_correctionProfile k)

/-- On the open disc `B(0, R₄)`, `φ` and `(Ψ + Ψ₂) r^{-1/2}` have the same germ. -/
theorem eventuallyEq_mul_inverseFactor (hc : 0 < c) (φ : ℝ^2 → ℝ) {x : ℝ^2}
    (hx : ‖x‖ < cutoffRadius c 4) :
    φ =ᶠ[𝓝 x] fun y ↦ nearStream c φ y * inverseFactor c y := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
  exact eq_mul_inverseFactor hc φ (mem_ball_zero_iff.mp hy).le

/-- The partial derivatives of `φ` on `B(0, R₄)`:
`∂ₖφ = ∂ₖ(Ψ + Ψ₂) r^{-1/2} + (Ψ + Ψ₂) ∂ₖ r^{-1/2}`. -/
theorem partialDeriv_eq_of_norm_lt (hc : 0 < c) (hφ : ContDiff ℝ 2 φ) {x : ℝ^2}
    (hx : ‖x‖ < cutoffRadius c 4) (k : Fin 2) :
    (∂[k] φ) x = (∂[k] (nearStream c φ)) x *
        inverseFactor c x +
      nearStream c φ x *
        (if k = 1 then c / 2 * inverseFactor c x ^ 3 else 0) := by
  have hr := radius_pos_of_norm_lt_cutoffRadius hc hx
  rw [partialDeriv_congr_nhds k (eventuallyEq_mul_inverseFactor hc φ hx),
    partialDeriv_mul ((contDiff_nearStream hc hφ).differentiable (by norm_num) x)
      (differentiableAt_inverseFactor hr), partialDeriv_inverseFactor hr k]

/-- **The horizontal 3D velocity near the origin**, Part I (6.45):
`u = -(Ψ + Ψ₂)_y r^{-1/2} + (C_l/2) (Ψ + Ψ₂) r^{-3/2}` on `B(0, R₄)`. -/
theorem rescaledVelocity_zero_eq (hc : 0 < c) (hφ : ContDiff ℝ 2 φ) {x : ℝ^2}
    (hx : ‖x‖ < cutoffRadius c 4) :
    rescaledVelocity c φ x 0 =
      -(∂[(1 : Fin 2)] (nearStream c φ)) x *
          inverseFactor c x +
        c / 2 * nearStream c φ x * inverseFactor c x ^ 3 := by
  have hr := radius_pos_of_norm_lt_cutoffRadius hc hx
  simp only [rescaledVelocity, PiLp.toLp_apply, Matrix.cons_val_zero]
  rw [partialDeriv_eq_of_norm_lt hc hφ hx 1, div_radius_eq hr,
    eq_mul_inverseFactor hc φ hx.le]
  simp only [ite_true]
  ring

/-- **The vertical 3D velocity near the origin**, Part I (6.49): `v = (Ψ + Ψ₂)_x r^{-1/2}` on
`B(0, R₄)`. -/
theorem rescaledVelocity_one_eq (hc : 0 < c) (hφ : ContDiff ℝ 2 φ) {x : ℝ^2}
    (hx : ‖x‖ < cutoffRadius c 4) :
    rescaledVelocity c φ x 1 =
      (∂[(0 : Fin 2)] (nearStream c φ)) x *
        inverseFactor c x := by
  simp only [rescaledVelocity, PiLp.toLp_apply, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [partialDeriv_eq_of_norm_lt hc hφ hx 0]
  simp

/-- **The decomposition `u = u_M + u_R` of Part I (6.45)-(6.49)**: on `B(0, R₄)` the 3D velocity
is `∇^⊥Ψ = (-Ψ_y, Ψ_x)` plus the remainder `(u_R, v_R)`. The first term is a planar velocity, to
which the estimates of the half-plane apply; the remainder carries a factor `C_l`. Proof: the two
formulas `rescaledVelocity_zero_eq` and `rescaledVelocity_one_eq` with `P = Ψ + Ψ₂`, and
algebra. -/
theorem rescaledVelocity_eq (hc : 0 < c) (hφ : ContDiff ℝ 2 φ) {x : ℝ^2}
    (hx : ‖x‖ < cutoffRadius c 4) :
    rescaledVelocity c φ x =
      IncompressibleFlow.planarStreamVelocity (mainStream c φ) x + velocityRemainder c φ x := by
  have hd1 : DifferentiableAt ℝ (mainStream c φ) x :=
    (contDiff_mainStream hc hφ).differentiable (by norm_num) x
  have hd2 : DifferentiableAt ℝ (streamCorrection c φ) x :=
    (contDiff_streamCorrection c φ 1).differentiable (by norm_num) x
  ext j
  fin_cases j
  · change rescaledVelocity c φ x 0 = (IncompressibleFlow.planarStreamVelocity (mainStream c φ) x +
      velocityRemainder c φ x) 0
    rw [rescaledVelocity_zero_eq hc hφ hx, nearStream, show nearStream c φ =
      fun y ↦ mainStream c φ y + streamCorrection c φ y from rfl, partialDeriv_add hd1 hd2]
    simp only [IncompressibleFlow.planarStreamVelocity, velocityRemainder, PiLp.add_apply,
      Matrix.cons_val_zero]
    ring
  · change rescaledVelocity c φ x 1 = (IncompressibleFlow.planarStreamVelocity (mainStream c φ) x +
      velocityRemainder c φ x) 1
    rw [rescaledVelocity_one_eq hc hφ hx, show nearStream c φ =
      fun y ↦ mainStream c φ y + streamCorrection c φ y from rfl, partialDeriv_add hd1 hd2]
    simp only [IncompressibleFlow.planarStreamVelocity, velocityRemainder, PiLp.add_apply,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

/-- The partial derivatives of a cube. -/
private theorem partialDeriv_pow_three {g : ℝ^2 → ℝ} {x : ℝ^2} (hg : DifferentiableAt ℝ g x)
    (k : Fin 2) : (∂[k] (fun y ↦ g y ^ 3)) x = 3 * g x ^ 2 * (∂[k] g) x := by
  change fderiv ℝ (fun y ↦ g y ^ 3) x (EuclideanSpace.single k 1) =
    3 * g x ^ 2 * fderiv ℝ g x (EuclideanSpace.single k 1)
  rw [fderiv_fun_pow 3 hg]
  norm_num [smul_eq_mul]

/-- The partial derivatives of a negative. -/
private theorem partialDeriv_fun_neg (g : ℝ^2 → ℝ) (k : Fin 2) (x : ℝ^2) :
    (∂[k] (fun y ↦ -g y)) x = -(∂[k] g) x :=
  partialDeriv_neg (f := g)

/-- A constant factor passes through a partial derivative. -/
theorem partialDeriv_const_mul_apply (a : ℝ) (g : ℝ^2 → ℝ) (k : Fin 2) (x : ℝ^2) :
    (∂[k] (fun y ↦ a * g y)) x = a * (∂[k] g) x :=
  partialDeriv_const_smul a (f := g)

/-- **The gradient of the horizontal 3D velocity** on `B(0, R₄)`: with `P = Ψ + Ψ₂` and
`w = r^{-1/2}`, `∂ₖu = -(∂ₖ∂_y P) w - ∂_y P ∂ₖw + (C_l/2)(∂ₖP w³ + 3 P w² ∂ₖw)`. -/
theorem partialDeriv_rescaledVelocity_zero (hc : 0 < c) (hφ : ContDiff ℝ 2 φ) {x : ℝ^2}
    (hx : ‖x‖ < cutoffRadius c 4) (k : Fin 2) :
    (∂[k] (fun y ↦ rescaledVelocity c φ y 0)) x =
      -((∂[k] (∂[(1 : Fin 2)] (nearStream c φ))) x * inverseFactor c x +
          (∂[(1 : Fin 2)] (nearStream c φ)) x * (∂[k] (inverseFactor c)) x) +
        c / 2 * ((∂[k] (nearStream c φ)) x * inverseFactor c x ^ 3 +
          nearStream c φ x * (3 * inverseFactor c x ^ 2 * (∂[k] (inverseFactor c)) x)) := by
  have hr := radius_pos_of_norm_lt_cutoffRadius hc hx
  have hev : (fun y ↦ rescaledVelocity c φ y 0) =ᶠ[𝓝 x] fun y ↦
      -(∂[(1 : Fin 2)] (nearStream c φ)) y * inverseFactor c y +
        c / 2 * (nearStream c φ y * inverseFactor c y ^ 3) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
    rw [rescaledVelocity_zero_eq hc hφ (mem_ball_zero_iff.mp hy)]
    ring
  have hP := contDiff_nearStream hc hφ
  have hPd : DifferentiableAt ℝ (nearStream c φ) x := hP.differentiable (by norm_num) x
  have hP1 : DifferentiableAt ℝ (∂[(1 : Fin 2)] (nearStream c φ)) x :=
    ((contDiffAt_partialDeriv 1 hP.contDiffAt 1).differentiableAt (by norm_num))
  have hw := differentiableAt_inverseFactor hr
  have hw3 : DifferentiableAt ℝ (fun y ↦ inverseFactor c y ^ 3) x := hw.fun_pow 3
  have hA : DifferentiableAt ℝ
      (fun y ↦ -(∂[(1 : Fin 2)] (nearStream c φ)) y * inverseFactor c y) x := hP1.fun_neg.fun_mul hw
  have hB : DifferentiableAt ℝ
      (fun y ↦ c / 2 * (nearStream c φ y * inverseFactor c y ^ 3)) x :=
    (hPd.fun_mul hw3).const_mul _
  rw [partialDeriv_congr_nhds k hev, partialDeriv_add hA hB,
    partialDeriv_const_mul_apply (c / 2) (fun y ↦ nearStream c φ y * inverseFactor c y ^ 3),
    partialDeriv_mul hP1.fun_neg hw, partialDeriv_mul hPd hw3, partialDeriv_pow_three hw,
    partialDeriv_fun_neg]
  ring

/-- **The gradient of the vertical 3D velocity** on `B(0, R₄)`: `∂ₖv = (∂ₖ∂_x P) w + ∂_x P ∂ₖw`. -/
theorem partialDeriv_rescaledVelocity_one (hc : 0 < c) (hφ : ContDiff ℝ 2 φ) {x : ℝ^2}
    (hx : ‖x‖ < cutoffRadius c 4) (k : Fin 2) :
    (∂[k] (fun y ↦ rescaledVelocity c φ y 1)) x =
      (∂[k] (∂[(0 : Fin 2)] (nearStream c φ))) x * inverseFactor c x +
        (∂[(0 : Fin 2)] (nearStream c φ)) x * (∂[k] (inverseFactor c)) x := by
  have hr := radius_pos_of_norm_lt_cutoffRadius hc hx
  have hev : (fun y ↦ rescaledVelocity c φ y 1) =ᶠ[𝓝 x] fun y ↦
      (∂[(0 : Fin 2)] (nearStream c φ)) y * inverseFactor c y := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hx)] with y hy
    exact rescaledVelocity_one_eq hc hφ (mem_ball_zero_iff.mp hy)
  have hP := contDiff_nearStream hc hφ
  have hP0 : DifferentiableAt ℝ (∂[(0 : Fin 2)] (nearStream c φ)) x :=
    ((contDiffAt_partialDeriv 1 hP.contDiffAt 0).differentiableAt (by norm_num))
  rw [partialDeriv_congr_nhds k hev, partialDeriv_mul hP0 (differentiableAt_inverseFactor hr)]

/-- **The strain of the 3D velocity at the origin**: `u_x(0) = -φ_xy(0)`, Part I (6.43) and the
normalization `c_ω = c_l/2 + u_x(0)`. It holds for every rescaled stream, with no hypothesis on
the support. Proof: `u = -φ_y + (C_l/r) φ`, and `φ` and `φ_x` vanish at the origin because `φ`
vanishes on the wall. -/
theorem partialDeriv_rescaledVelocity_zero_zero (hφ : IsRescaledStream c ω φ) :
    (∂[(0 : Fin 2)] (fun y ↦ rescaledVelocity c φ y 0)) 0 =
      -(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 := by
  have hφ2 := hφ.contDiff
  have hwall : PDE.Common.VanishesOnCoordinateHyperplane (1 : Fin 2) φ := fun y hy ↦
    hφ.boundary y (Or.inl hy)
  have h0 : (0 : ℝ^2) ∈ PDE.Common.coordinateHyperplane (1 : Fin 2) := by
    simp [PDE.Common.coordinateHyperplane]
  have hφd : Differentiable ℝ φ := hφ2.differentiable (by norm_num)
  have hφ0 : (∂[(0 : Fin 2)] φ) 0 = 0 :=
    PDE.Common.VanishesOnCoordinateHyperplane.partialDeriv_eq_zero_of_ne (by decide) hwall h0
      (hφd 0)
  have hφz : φ 0 = 0 := hφ.boundary 0 (Or.inl (by simp))
  have hr : DifferentiableAt ℝ (fun y : ℝ^2 ↦ c / radius c y) 0 := by
    have hl : DifferentiableAt ℝ (fun y : ℝ^2 ↦ radius c y) 0 := by
      unfold radius
      exact (differentiableAt_const _).sub ((differentiableAt_const _).mul
        (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt)
    have hne : radius c 0 ≠ 0 := by simp [radius]
    simpa [div_eq_mul_inv] using (hl.fun_inv hne).const_mul c
  have h1 : DifferentiableAt ℝ (∂[(1 : Fin 2)] φ) 0 :=
    ((contDiffAt_partialDeriv 1 hφ2.contDiffAt 1).differentiableAt (by norm_num))
  have hfun : (fun y ↦ rescaledVelocity c φ y 0) =
      fun y ↦ -(∂[(1 : Fin 2)] φ) y + c / radius c y * φ y := by
    funext y
    simp [rescaledVelocity]
  rw [hfun, partialDeriv_add h1.fun_neg (hr.fun_mul (hφd 0)), partialDeriv_mul hr (hφd 0), hφ0,
    hφz, partialDeriv_fun_neg]
  ring

end Euler.BoundaryBlowup
