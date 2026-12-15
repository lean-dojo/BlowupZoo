/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.Norms
public import BoussinesqBlowup.Boundary.Interfaces.Velocity
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import PDE.Elliptic.PotentialTheory.FundamentalSolution.PlanarGradient
public import PDE.Elliptic.PotentialTheory.GreenFunction.HalfSpace.BiotSavartKernel
public import PDE.Elliptic.PotentialTheory.GreenFunction.HalfSpace.SymmetrizedLogKernelTaylor

/-!
# The modes of the velocity approximation of Part I

## Motivation

The finite-rank approximation of the velocity (`VelocityApproximation`) is the approximation of
Part I, Section 4.3, whose fields are given by formulas in a few stored numbers: the points of
the cutoffs near the boundary and the radii of the far field (Appendix C.2). What are these
fields, so that their smoothness and their vanishing at the origin can be proved rather than
assumed? (question `bb-assumed`)

## The idea

Part I builds the cutoffs from `χ = χ_e` of (C.6), which is `Real.smoothTransition`, and
`χ̃ = 1 - χ` (4.30a). Near the boundary the cutoffs `χᵢ` of (4.30b), with points
`0 < x₀ < x₁ < … < x_{n+1}` and a height `y₀`, are extended as even functions in `x`; the
telescoped form (4.44) uses their partial sums `S_j = ∑_{i ≤ j} χᵢ`, which on `x ≥ 0` are
`S_j = χ̃((x - x_j)/(x_{j+1} - x_j)) χ̃((y - y₀)/y₀)`. In the far field, with radii
`R₀ < R₁ < … < R_m`, the telescoped form (4.45) uses
`S^R_i = 1 - χ̃((x - R_{i-1})/(R_i - R_{i-1})) χ̃((y - R_{i-1})/(R_i - R_{i-1}))` of (4.39a).
The fields multiplying the functionals are these cutoffs times the coefficients `C_{f0}` and `C_f`
of (4.28):

* the far modes `C_{f0} (1 - χ_{tot,f}) S^R_i`, `1 ≤ i ≤ m`, for all five quantities, where
  `χ_{tot,f}` is the last partial sum of the cutoffs of `f` near the boundary ((4.40) and the
  formulas of `û_x` and `v̂` after (4.43));
* one mode `C_f χ_{f,0}` for `v`, `v_x` and `u_y`, whose cutoff `χ₀` has its own points (4.33);
* the modes `C_{u_x} S_j` of `u_x` and `C_u S_j` of `u`, `0 ≤ j ≤ n`, each family with its points.

The even extension is written as the product `χ̃((x - a)/d) χ̃((-x - a)/d)`, which equals
`χ̃((|x| - a)/d)` for `a ≥ 0` and `d > 0` and is smooth. The modes are listed in the order of
the labels of Part I, Appendix C.2.1, after the strain mode: the far modes, the mode of `v`,
`v_x`, `u_y`, the modes of `u_x`, the modes of `u` (`VelocityModeParameters.mode`, the index is
the label minus 2).

The kernels of the functionals are given by the same numbers and the widths `tᵢ` of (4.32): the
far mode `i` has `Iᵢ - I_{i-1}` of (4.35), with `I₀ = u_x(0)`, the mode of `v`, `v_x`, `u_y` has
`K₀₀` of (4.26), and the mode `j` of `u_x` or `u` has `g_j - g_{j+1}` of (4.44), with `g₀ = K₀₀`,
`gᵢ = f̂_NS(ω)(xᵢ, 0)/C_f(xᵢ, 0)` and `g_{n+1} = 0` (`VelocityModeParameters.kernel`).

## Main results

* `cutoffComplement`, `evenCutoffComplement`: `χ̃` and its even extension (definitions).
* `boundaryPartialSum`, `farPartialSum`: the partial sums `S_j` of (4.44) and `S^R_i` of (4.39a)
  (definitions).
* `originCoefficient`, `taylorCoefficient`: the coefficients `C_{f0}` and `C_f` of (4.28)
  (definitions).
* `velocityKernel`, `truncatedVelocityKernel`: the kernels `K_f` of (4.32) and their truncations
  (definitions).
* `truncatedStrainKernel`, `originKernel`, `nonsingularKernel`, `boundaryLevelKernel`: the kernels
  of `Iᵢ` (4.35), `K₀₀` (4.26), `f̂_NS(ω)(x, 0)` (4.32) and `g_j` (4.44) (definitions).
* `VelocityModeParameters`: the stored numbers of the approximation (structure).
* `VelocityModeParameters.rank`, `VelocityModeParameters.mode`: the number of modes and the
  modes (definitions).
* `VelocityModeParameters.farKernel`, `uxKernel`, `uKernel`, `kernel`: the kernels of the
  functionals (definitions).
* `VelocityModeParameters.HasIncreasingRadii`: `0 < R₀ < R₁ < … < R_m` (definition).
* `VelocityApproximation.HasModes`: the modes and the kernels of an approximation are those of
  the parameters (definition).

## Relations

The module uses `Interfaces/Velocity.lean`. `Interfaces/FiniteRank.lean` stores the parameters
in `FiniteRankData` beside the approximation, and the fields `FiniteRankData.Spec.modes` and
`FiniteRankData.Spec.radii` of `Interfaces/Bundle.lean` ask `HasModes` and `HasIncreasingRadii`;
`Stability/VelocityModes.lean` proves that the modes are smooth and that their ranges vanish to
third order at the origin (`VelocityApproximation.IsRegular`).

## What stays open

The functionals are stored as linear maps; `VelocityCertificates.functional_eq` asks that they
are the integrals against their kernels on the vorticities odd in `x₁` of finite energy, and
`HasModes.kernel_eq` that the kernels are those defined here. The admissibility conditions of
Section 4.3 on the points and widths are not asked. The values of the parameters are those of
Part I, Appendix C.2, in an instance; no instance is built here.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

set_option linter.missingDocs true

/-- The cutoff `χ̃ = 1 - χ` of Part I (4.30a), with `χ = Real.smoothTransition` (C.6). -/
def cutoffComplement (t : ℝ) : ℝ :=
  1 - Real.smoothTransition t

/-- The even extension `χ̃((s - a)/d) χ̃((-s - a)/d)` of `s ↦ χ̃((s - a)/d)`, which equals
`χ̃((|s| - a)/d)` for `a ≥ 0` and `d > 0`. -/
def evenCutoffComplement (a d s : ℝ) : ℝ :=
  cutoffComplement ((s - a) / d) * cutoffComplement ((-s - a) / d)

/-- The partial sum `S_j = ∑_{i ≤ j} χᵢ` of the cutoffs of Part I (4.30b) with points
`x₀ < x₁ < … < x_{n+1}` and height `y₀`, extended as an even function in `x`, in the closed form
`χ̃((|x| - x_j)/(x_{j+1} - x_j)) χ̃((y - y₀)/y₀)` of (4.44). -/
def boundaryPartialSum {n : ℕ} (x : Fin (n + 2) → ℝ) (y₀ : ℝ) (j : Fin (n + 1)) (z : ℝ^2) : ℝ :=
  evenCutoffComplement (x j.castSucc) (x j.succ - x j.castSucc) (z 0) *
    cutoffComplement ((z 1 - y₀) / y₀)

/-- The partial sum
`S^R_i = 1 - χ̃((x - R_{i-1})/(R_i - R_{i-1})) χ̃((y - R_{i-1})/(R_i - R_{i-1}))`
of the far cutoffs of Part I (4.39a), `1 ≤ i ≤ m`, extended as an even function in `x`; the
index `i : Fin m` is the paper's `i - 1`. -/
def farPartialSum {m : ℕ} (R : Fin (m + 1) → ℝ) (i : Fin m) (z : ℝ^2) : ℝ :=
  1 - evenCutoffComplement (R i.castSucc) (R i.succ - R i.castSucc) (z 0) *
    cutoffComplement ((z 1 - R i.castSucc) / (R i.succ - R i.castSucc))

/-- The coefficient `C_{f0}` of Part I (4.28): `x` for `u`, `-y` for `v`, `1` for `u_x` and `0`
for `u_y` and `v_x`. -/
def originCoefficient : VelocityComponent → ℝ^2 → ℝ
  | .u, z => z 0
  | .v, z => -z 1
  | .ux, _ => 1
  | .uy, _ => 0
  | .vx, _ => 0

/-- The coefficient `C_f` of Part I (4.28): `-(x³/3 - x y²)` for `u`, `x² y - y³/3` for `v`,
`-(x² - y²)` for `u_x` and `2 x y` for `u_y` and `v_x`. -/
def taylorCoefficient : VelocityComponent → ℝ^2 → ℝ
  | .u, z => -(z 0 ^ 3 / 3 - z 0 * z 1 ^ 2)
  | .v, z => z 0 ^ 2 * z 1 - z 1 ^ 3 / 3
  | .ux, z => -(z 0 ^ 2 - z 1 ^ 2)
  | .uy, z => 2 * z 0 * z 1
  | .vx, z => 2 * z 0 * z 1

/-- The Biot–Savart kernel `K_f` of Part I (4.32) of the quantity `f`, for the stream function
`ψ = G * ω` with `G = -(1/2π) log |·|` and `u = -∂_y ψ`, `v = ∂_x ψ`: `K_u = -∂₂G = s₂/(2π|s|²)`,
`K_v = ∂₁G`, `K_{u_x} = -∂₁∂₂G = -s₁ s₂/(π|s|⁴)`, `K_{u_y} = -∂₂∂₂G` and `K_{v_x} = ∂₁∂₁G`, with
PDEAtlas's planar `gradientKernel` (`∂ᵢG`) and `hessianKernel` (`π ∂ᵢ∂ⱼG` off the pole). -/
def velocityKernel : VelocityComponent → ℝ^2 → ℝ
  | .u, s => -PotentialTheory.Planar.gradientKernel 1 s
  | .v, s => PotentialTheory.Planar.gradientKernel 0 s
  | .ux, s => -(PotentialTheory.Planar.hessianKernel 0 1 s / Real.pi)
  | .uy, s => -(PotentialTheory.Planar.hessianKernel 1 1 s / Real.pi)
  | .vx, s => PotentialTheory.Planar.hessianKernel 0 0 s / Real.pi

/-- The kernel `K_f(s) 1_{max(|s₁|, |s₂|) ≥ t}`, with the singular square of half-width `t`
removed, of Part I (4.32). -/
def truncatedVelocityKernel (f : VelocityComponent) (t : ℝ) (s : ℝ^2) : ℝ :=
  if t ≤ max |s 0| |s 1| then velocityKernel f s else 0

/-- The kernel `-(4/π) y₁ y₂/|y|⁴ 1_{max(y₁, y₂) ≥ R}` over the quadrant of the truncated integral
`Iᵢ(ω)` of Part I (4.35) with threshold `R`. At `R = 0` it is, on the quadrant, the kernel of
`u_x(ω)(0)` (`strainAtOrigin`). -/
def truncatedStrainKernel (R : ℝ) (y : ℝ^2) : ℝ :=
  if R ≤ max (y 0) (y 1) then -(4 / Real.pi) * strainKernel y else 0

/-- The kernel `π⁻¹ K₀₀(y) = π⁻¹ 24 y₁ y₂ (y₁² - y₂²)/|y|⁸` over the quadrant of the functional
`K₀₀(ω)` of Part I (4.26): twice PDEAtlas's `quarticKernel` `12 y₁ y₂ (y₁² - y₂²)/|y|⁸`, over
`π`. -/
def originKernel (y : ℝ^2) : ℝ :=
  2 * GreenFunction.quarticKernel y / Real.pi

/-- The kernel over the quadrant of the non-singular part `f̂_NS(ω)(x, 0)` of Part I (4.32): the
integral of `K_f((x, 0) - y) ω_ext(y)` over `max(|y₁ - x|, |y₂|) ≥ t`, minus
`C_{f0}(x, 0) u_x(ω)(0)`. For `ω` odd in `x₁` the odd extension `ω_ext` in `y₂` has
`ω_ext(ε₁ y₁, ε₂ y₂) = ε₁ ε₂ ω(y)`, so the first part is the odd-odd symmetrization
`GreenFunction.symmetrizedKernel` at `(x, 0)` of the truncated kernel. -/
def nonsingularKernel (f : VelocityComponent) (x t : ℝ) (y : ℝ^2) : ℝ :=
  GreenFunction.symmetrizedKernel (truncatedVelocityKernel f t) !₂[x, 0] y -
    originCoefficient f !₂[x, 0] * truncatedStrainKernel 0 y

/-- The kernels of the functionals `g₀ = K₀₀`, `gᵢ = f̂_NS(ω)(xᵢ, 0)/C_f(xᵢ, 0)` for `1 ≤ i ≤ n`
and `g_{n+1} = 0` of the telescoped form (4.44), whose differences `g_j - g_{j+1}` multiply the
partial sums `C_f S_j`, for the points `x₀ < … < x_{n+1}` and the widths `t₁, …, t_n` (indexed by
`i - 1`). -/
def boundaryLevelKernel (f : VelocityComponent) {n : ℕ} (x : Fin (n + 2) → ℝ) (t : Fin n → ℝ) :
    Fin (n + 2) → ℝ^2 → ℝ :=
  Fin.cases (motive := fun _ ↦ ℝ^2 → ℝ) originKernel
    (Fin.lastCases (motive := fun _ ↦ ℝ^2 → ℝ) 0 fun i y ↦
      nonsingularKernel f (x i.succ.castSucc) (t i) y /
        taylorCoefficient f !₂[x i.succ.castSucc, 0])

/-- The stored numbers of the velocity approximation of Part I, Section 4.3 (values in
Appendix C.2): the height `y₀` of the boundary cutoffs, the points `x₀ < x₁` of the cutoff `χ₀`
of `v`, `v_x` and `u_y` (4.33), the points `x₀ < … < x_{n+1}` of the cutoffs of `u_x` and of `u`
(4.30b) with the widths `tᵢ` of the singular regions of (4.32), and the radii `R₀ < … < R_m` of
the far field (4.39a), (C.11). -/
structure VelocityModeParameters where
  /-- The height `y₀` of the boundary cutoffs (4.30b). -/
  height : ℝ
  /-- The points `x₀, x₁` of the cutoff `χ₀` of `v`, `v_x` and `u_y`. -/
  originPoint : Fin 2 → ℝ
  /-- The number `n` of the cutoffs `χ₁, …, χ_n` of `u_x`. -/
  uxCount : ℕ
  /-- The points `x₀ < … < x_{n+1}` of the cutoffs of `u_x`. -/
  uxPoint : Fin (uxCount + 2) → ℝ
  /-- The widths `t₁, …, t_n` of the singular regions of the functionals `û_{x,NS}(ω)(xᵢ, 0)`
  (4.32), indexed by `i - 1`. -/
  uxWidth : Fin uxCount → ℝ
  /-- The number `n` of the cutoffs `χ₁, …, χ_n` of `u`. -/
  uCount : ℕ
  /-- The points `x₀ < … < x_{n+1}` of the cutoffs of `u`. -/
  uPoint : Fin (uCount + 2) → ℝ
  /-- The widths `t₁, …, t_n` of the singular regions of the functionals `û_NS(ω)(xᵢ, 0)` (4.32),
  indexed by `i - 1`. -/
  uWidth : Fin uCount → ℝ
  /-- The number `m` of the far cutoffs. -/
  farCount : ℕ
  /-- The radii `R₀ < … < R_m` of the far cutoffs. -/
  radius : Fin (farCount + 1) → ℝ

namespace VelocityModeParameters

variable (p : VelocityModeParameters)

/-- The partial sum `S₀ = χ₀` of the cutoff of `v`, `v_x` and `u_y`. -/
def originCutoff (z : ℝ^2) : ℝ :=
  boundaryPartialSum (n := 0) p.originPoint p.height 0 z

/-- The sum `χ_{tot,f}` of the cutoffs of `f` near the boundary: the last partial sum `S_n` of
the cutoffs of `u` for `u` and of `u_x` for `u_x`, and `χ₀` for `v`, `v_x` and `u_y`
((4.40) and the formulas after (4.43)). -/
def boundaryTotal : VelocityComponent → ℝ^2 → ℝ
  | .u, z => boundaryPartialSum p.uPoint p.height (Fin.last _) z
  | .ux, z => boundaryPartialSum p.uxPoint p.height (Fin.last _) z
  | .v, z => p.originCutoff z
  | .uy, z => p.originCutoff z
  | .vx, z => p.originCutoff z

/-- The far mode `C_{f0} (1 - χ_{tot,f}) S^R_i` of (4.45). -/
def farMode (i : Fin p.farCount) (f : VelocityComponent) (z : ℝ^2) : ℝ :=
  originCoefficient f z * (1 - p.boundaryTotal f z) * farPartialSum p.radius i z

/-- The mode `C_f χ₀` of `v`, `v_x` and `u_y` (4.33), zero for `u` and `u_x`. -/
def originMode : VelocityComponent → ℝ^2 → ℝ
  | .u, _ => 0
  | .ux, _ => 0
  | .v, z => taylorCoefficient .v z * p.originCutoff z
  | .uy, z => taylorCoefficient .uy z * p.originCutoff z
  | .vx, z => taylorCoefficient .vx z * p.originCutoff z

/-- The mode `C_{u_x} S_j` of `u_x` of (4.44), zero for the other quantities. -/
def uxMode (j : Fin (p.uxCount + 1)) : VelocityComponent → ℝ^2 → ℝ
  | .ux, z => taylorCoefficient .ux z * boundaryPartialSum p.uxPoint p.height j z
  | _, _ => 0

/-- The mode `C_u S_j` of `u` of (4.44), zero for the other quantities. -/
def uMode (j : Fin (p.uCount + 1)) : VelocityComponent → ℝ^2 → ℝ
  | .u, z => taylorCoefficient .u z * boundaryPartialSum p.uPoint p.height j z
  | _, _ => 0

/-- The number of modes besides the strain mode, `n_lin - 1` of Part I, Appendix C.2.1. -/
def rank : ℕ :=
  p.farCount + (1 + ((p.uxCount + 1) + (p.uCount + 1)))

/-- The modes in the order of the labels of Part I, Appendix C.2.1 (index = label - 2): the far
modes, the mode of `v`, `v_x`, `u_y`, the modes of `u_x`, the modes of `u`. -/
def mode (k : Fin p.rank) : VelocityComponent → ℝ^2 → ℝ :=
  Fin.addCases p.farMode (Fin.addCases (fun _ ↦ p.originMode) (Fin.addCases p.uxMode p.uMode)) k

/-- The kernel of the functional of the far mode `i` of (4.45) (the paper's `i + 1`):
`I₁(ω) - u_x(ω)(0)` for `i = 0` and `I_{i+1}(ω) - Iᵢ(ω)` for `i ≥ 1`, with the thresholds `Rᵢ` of
(4.35). -/
def farKernel (i : Fin p.farCount) (y : ℝ^2) : ℝ :=
  truncatedStrainKernel (p.radius i.succ) y -
    truncatedStrainKernel (if (i : ℕ) = 0 then 0 else p.radius i.castSucc) y

/-- The kernel of the functional `g_j - g_{j+1}` of the mode `C_{u_x} S_j` of (4.44). -/
def uxKernel (j : Fin (p.uxCount + 1)) (y : ℝ^2) : ℝ :=
  boundaryLevelKernel .ux p.uxPoint p.uxWidth j.castSucc y -
    boundaryLevelKernel .ux p.uxPoint p.uxWidth j.succ y

/-- The kernel of the functional `g_j - g_{j+1}` of the mode `C_u S_j` of (4.44). -/
def uKernel (j : Fin (p.uCount + 1)) (y : ℝ^2) : ℝ :=
  boundaryLevelKernel .u p.uPoint p.uWidth j.castSucc y -
    boundaryLevelKernel .u p.uPoint p.uWidth j.succ y

/-- The kernels of the functionals of the modes, in the order of `VelocityModeParameters.mode`:
the far modes (4.45), `K₀₀` for the mode of `v`, `v_x`, `u_y`, the modes of `u_x` and of `u`
(4.44). -/
def kernel (k : Fin p.rank) : ℝ^2 → ℝ :=
  Fin.addCases p.farKernel
    (Fin.addCases (fun _ ↦ originKernel) (Fin.addCases p.uxKernel p.uKernel)) k

/-- The radii of the far field are positive and increasing, `0 < R₀ < R₁ < … < R_m`, as in
Part I (4.39a) and (C.11). -/
structure HasIncreasingRadii : Prop where
  /-- `0 < R₀`. -/
  pos : 0 < p.radius 0
  /-- The radii increase. -/
  strictMono : StrictMono p.radius

end VelocityModeParameters

/-- The modes of the velocity approximation `A` are those of the parameters `p`, in the same
order, and so are the kernels of its functionals: `A` has `p.rank` modes, its mode `i` is
`p.mode i` and its kernel `i` is `p.kernel i`. With `VelocityCertificates.functional_eq` the
functionals are then those of Part I, Section 4.3, on the vorticities odd in `x₁` of finite
energy. -/
structure VelocityApproximation.HasModes (A : VelocityApproximation)
    (p : VelocityModeParameters) : Prop where
  /-- The number of modes. -/
  rank_eq : A.rank = p.rank
  /-- The modes. -/
  mode_eq : ∀ i, A.mode i = p.mode (Fin.cast rank_eq i)
  /-- The kernels of the functionals. -/
  kernel_eq : ∀ i, A.kernel i = p.kernel (Fin.cast rank_eq i)

end Boussinesq.BoundaryBlowup
