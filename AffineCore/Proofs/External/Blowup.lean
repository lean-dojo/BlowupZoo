/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
import AffineCore.Statement.External
import AffineCore.Assembly
import AffineCore.Assembly.Proofs.Blowup
import AffineCore.Outline

/-!
# Theorem 1 in the challenge's vocabulary

The proof of Theorem 1 is written against the shared Boussinesq library, while the challenge
states it with its own copies of the planar definitions (namespace `ChainPlanar`) and of the
kernel, potential, Biot–Savart velocity and datum (namespace `AffineCore.External`). The plain
definitions agree by `rfl`. The three structures are separate types with the same fields, so they
agree up to `Iff`. With these bridges `AffineCore.BlowupStatement` becomes the challenge's
`AffineCore.External.ForcedBoussinesqBlowup`.

## Main results

* `ChainPlanar.smoothForce_iff`, `ChainPlanar.classicalBoussinesq_iff` and
  `ChainPlanar.inLipschitzClass_iff`: the challenge's three structures agree with the library's.
* `AffineCore.External.ForcedBoussinesqBlowup.proof`: Theorem 1 as the challenge states it.

## How it works

The construction is Alpöge and Buckmaster's, and it follows the multiscale program of Córdoba and
Martínez-Zoroa: layers of ever smaller scale are added one after another, and each grows through the
instability that the temperature gradient of the earlier ones creates. The fluid starts at rest on a
sine layering, warm below cold. Up to time `1` a force swaps the sine for a profile that is exactly
linear near the origin; after that the base temperature is linear and the base velocity a rigid
rotation on a small core (`AffineCore.Assembly.BaseProfileSwapStatement`). On that core each new
layer is a plane wave on the affine background of the base and the earlier layers, so the equations
there hold exactly and reduce to an ordinary differential equation
(`AffineCore.StageField.fieldWith`): the layer grows, is steered, and is kicked so that its
vorticity amplitude lands at zero while it keeps the temperature gradient it gained. Away from the
core each layer is corrected to an order that grows with the stage, so that its forces are at most
`N_m ^ (-1/2)` in ever more derivatives (`AffineCore.Cascade.CascadeLemma`) and the forces of all
layers add up to one smooth force (`AffineCore.Assembly.ForcesAdmissibleStatement`). The gradient
and the vorticity are read off at the origin (`AffineCore.Assembly.BlowupReadoutStatement`), and
uniqueness among Lipschitz solutions is the energy argument of the library
(`BoussinesqBlowup.SolutionConstruction.uniqueness_lipschitz`). What we add is the Lean form of this
argument, assembled in `AffineCore.StaircaseBlowupStatement.proof`: each step is a statement with a
proof of its own, and each constant that has to be large or small enough is a letter whose
conditions are listed and proved satisfiable (`AffineCore.DesignParams.AdmissibleInhabited.proof`,
`AffineCore.Interface.ThresholdExists.proof`).

## Implementation notes

Alpöge and Buckmaster credit the organization in layers and the corrections of growing order to
the IPM construction of Córdoba and Martínez-Zoroa. They point out that an ODE ansatz for the
growth of a layer is also central to the Boussinesq construction of Córdoba, Laín-Sanclemente and
Martínez-Zoroa, whose localization of the temperature and stream function they follow, and they
draw on the smooth-forcing IPM construction of Alpöge, Buckmaster and Coiculescu.

The proof is built on Mathlib, on the `BoussinesqBlowup` library of the same project (the planar
definitions, curl inversion, potential theory and the uniqueness argument), on LeanPDE
(https://github.com/Robertboy18/PDEAtlas) for partial derivatives, the regularity of the Laplacian,
integration by parts for compactly supported functions and the smoothness of integrals in a
parameter, and on SymLean (https://github.com/Robertboy18/SymLean), whose `cega` tactic proves
numerical facts such as `Real.exp 1 ≤ 3` and `0 ≤ Real.log (3 / 4) + Real.log (3 / 2)`. SymLean
evaluates elementary functions with interval kernels from FloatLib
(https://github.com/lean-dojo/FloatLib). Our bounds for derivatives of compositions start from
Mathlib's Faà di Bruno formula over ordered partitions
(`iteratedDerivWithin_comp_eq_sum_orderedFinpartition`). Mathlib, LeanPDE and SymLean are released
under the Apache 2.0 license and FloatLib under the MIT license.

## References

* D. Córdoba and L. Martínez-Zoroa, *Finite time singularities of smooth solutions for the 2D
  incompressible porous media (IPM) equation with a smooth source*,
  [arXiv:2410.22920v3](https://arxiv.org/abs/2410.22920v3).
  Section 1.2: layers at different scales, each growing through the instability that the earlier
  ones generate (1.2.1), an approximation order that tends to infinity with the frequency so that
  the source is smooth (1.2.2), and corrections iterated until the error is small (1.2.4).
* D. Córdoba, A. Laín-Sanclemente and L. Martínez-Zoroa, *Finite-time singularity via multi-layer
  degenerate pendula for the 2D Boussinesq equation with uniform C^{1,√(4/3)-1-ε} ∩ L² force*,
  Adv. Math. 480 (2025), Part A, article 110480,
  [doi:10.1016/j.aim.2025.110480](https://doi.org/10.1016/j.aim.2025.110480).
  The Boussinesq construction of the same program, with compactly supported forces in the
  density and vorticity equations.
* L. Alpöge, T. Buckmaster and M. P. Coiculescu, *Extending the Córdoba–Martínez-Zoroa IPM blow-up
  to uniformly space-time smooth forcing*, [arXiv:2609.16470v1](https://arxiv.org/abs/2609.16470v1).
  Blowup for IPM on the torus with a force smooth in space and time.
* The mathlib Community, *The Lean mathematical library*, in Proceedings of the 9th ACM SIGPLAN
  International Conference on Certified Programs and Proofs (CPP 2020), ACM, 2020, 367–381,
  [doi:10.1145/3372885.3373824](https://doi.org/10.1145/3372885.3373824).
-/

namespace ChainPlanar


/-- The challenge's `SmoothForce` and the library's are the same condition, by repacking the fields.
-/
theorem smoothForce_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ}
    {F : ℝ × E → ℝ} : SmoothForce T F ↔ BoussinesqBlowup.SmoothForce T F :=
  ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- The challenge's `ClassicalBoussinesq` and the library's are the same condition, by repacking the
seven fields. -/
theorem classicalBoussinesq_iff {κ T : ℝ} {θ p fθ : ℝ → R2 → ℝ} {u fu : ℝ → R2 → R2} :
    ClassicalBoussinesq κ T θ p u fu fθ ↔ BoussinesqBlowup.ClassicalBoussinesq κ T θ p u fu fθ :=
  ⟨fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩⟩

/-- The challenge's `InLipschitzClass` and the library's are the same condition, by repacking the
six fields. -/
theorem inLipschitzClass_iff {κ T' : ℝ} {θ fθ : ℝ → R2 → ℝ} {u fu : ℝ → R2 → R2} :
    InLipschitzClass κ T' θ u fθ fu ↔ BoussinesqBlowup.InLipschitzClass κ T' θ u fθ fu :=
  ⟨fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩⟩

end ChainPlanar

namespace AffineCore.External


open ChainPlanar in
/-- Theorem 1 in the challenge's vocabulary from `AffineCore.BlowupStatement`, which is stated with
the library's definitions: rewrite the five clauses that mention a classical solution, a smooth
force or the Lipschitz class with the three bridges. -/
theorem ForcedBoussinesqBlowup.of_blowupStatement (hB : AffineCore.BlowupStatement) :
    ForcedBoussinesqBlowup := by
  intro A₀ hA χ₀ hχ
  obtain ⟨T, hT, θ, p, fθ, u, fu, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄,
    h₁₅, h₁₆, h₁₇⟩ := hB A₀ hA χ₀ hχ
  exact ⟨T, hT, θ, p, fθ, u, fu, classicalBoussinesq_iff.2 h₁, h₂, h₃,
    fun T' hT' hT'₀ ↦ inLipschitzClass_iff.2 (h₄ T' hT' hT'₀), h₅, h₆, h₇, h₈,
    smoothForce_iff.2 h₉, fun i ↦ smoothForce_iff.2 (h₁₀ i), h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆,
    fun T' hT' hT'₀ θ' u' h ↦ h₁₇ T' hT' hT'₀ θ' u' (inLipschitzClass_iff.1 h)⟩

/-- Theorem 1 in the challenge's vocabulary: `ForcedBoussinesqBlowup.of_blowupStatement` applied to
`BlowupStatement.proof StaircaseBlowupStatement.proof`, the theorem of `AffineCore.Outline`. -/
theorem ForcedBoussinesqBlowup.proof : ForcedBoussinesqBlowup :=
  ForcedBoussinesqBlowup.of_blowupStatement (BlowupStatement.proof StaircaseBlowupStatement.proof)

end AffineCore.External
