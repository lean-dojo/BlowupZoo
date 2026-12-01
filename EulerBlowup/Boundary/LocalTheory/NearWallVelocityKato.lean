/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.LocalTheory.NearWallVelocityWeights
public import PDE.Fluid.HalfPlaneSystem.BiotSavartLaw
public import PDE.Analysis.Calculus.OsgoodBounds

/-!
# The Kato bounds of the velocity near the wall

## Motivation

How does the gradient of the velocity of the cell depend on the size and on the Hölder norm of
the vorticity? The local theory asks two bounds of a velocity law: the logarithmic (Kato) bound
of the gradient, and its homogeneous form with the Osgood modulus, which is the one that applies
to the difference of two data (step 1 of the Euler outline, the local theory near the wall;
question `bb-euler`).

## The idea

On the closed upper half-plane inside the disc of radius `a` of a cutoff `χ`, the velocity of
the weighted stream `ψ = φ r^{1/2}` is `∇^⊥ψ = u[χ Ω†] - ∇^⊥G[Z] - u[p]`, with `u[·]` the
half-plane Biot-Savart velocity and `G[Z]` harmonic there. Differentiating,

```text
D∇^⊥ψ = D u[χ Ω†] - D∇^⊥G[Z] - D u[p],
```

where `|D∇^⊥G[Z]| ≤ C B` by the interior estimates and the two Biot-Savart terms obey the Kato
bounds of the half-plane law for the Hölder data `χ Ω†` and `p`. For data `f` vanishing outside
the disc of radius `1/8`, bounded by `B` and `α`-Hölder with constant `M` on the closed upper
half-plane, so that also `|f| ≤ M`, this gives on the closed upper half-plane inside the disc of
radius `3/8`

* `|Du| ≤ C (1 + B log (2 + M) + B)`;
* `|Du| ≤ C (φ_{2A+M}(η) + η)` for `|f| ≤ η ≤ A`, with `φ` the Osgood modulus,

with constants depending only on `α`. The logarithms of the Hölder constants of the two
sources, which are multiples of `M`, are absorbed in `log (2 + M)` and in the Osgood modulus of
the datum.

## Main results

* `exists_norm_fderivWithin_rescaledVelocity_le`: the Kato bound of `Du`, for **all**
  `α ∈ (0, 1)`, all data continuous on the closed upper half-plane, vanishing there outside a
  disc of radius `R ≤ 1/8`, `α`-Hölder with constant `M` and bounded by `B`, and all cell streams
  of the data at the scale one.
* `exists_norm_fderivWithin_rescaledVelocity_le_osgood`: the homogeneous Kato bound of `Du`, for
  **all** `α ∈ (0, 1)` and all data with `|f| ≤ η ≤ A` and Hölder constant `M` (no condition on
  the support).
* `exists_norm_fderiv_planarStreamVelocity_weightedStream_le_kato`,
  `exists_norm_fderiv_planarStreamVelocity_weightedStream_le_osgood`: the same two bounds for
  `D∇^⊥ψ` inside the disc of radius `ρ < a`, for **all** pairs of nested cutoffs.
* `fderiv_planarStreamVelocity_weightedStream_eq`: the representation of `D∇^⊥ψ` (**all**
  cutoffs and cell streams of continuous data).
* `norm_fderiv_planarStreamVelocity_greenPotential_wallCommutator_le`:
  `|D∇^⊥G[Z]| ≤ 128 (c_b + 1/4) B / (a - ρ)²` inside the disc of radius `ρ < a`, and
  `norm_fderiv_planarStreamVelocity_weightedStream_le`: the bound of `D∇^⊥ψ` by the two Biot-Savart
  terms plus this constant (**all** cutoffs and cell streams of continuous data bounded by `B`).
* `contDiffAt_planarStreamVelocity_greenPotential_wallCommutator`: `∇^⊥G[Z]` is smooth inside the
  disc of radius `a` (**all** cutoffs and `C²` streams).

## Relations

The representation of `∇^⊥ψ` is `planarStreamVelocity_weightedStream_eq` and the interior
estimate is `norm_iteratedFDeriv_greenPotential_wallCommutator_le`
(`NearWallVelocityStream.lean`). The Hölder bounds of the sources are
`exists_abs_cutoffVorticity_sub_le` and `exists_abs_wallPotential_sub_le_rpow`, and the passage
from `ψ` to the velocity is `exists_norm_fderiv_rescaledVelocity_le`
(`NearWallVelocityWeights.lean`). The Kato bounds of the Biot-Savart terms are fields of
`HalfPlaneSystem.isVelocityLaw_halfPlaneVelocity`. The velocity is `C¹` below the axis for every
`C²` stream by `contDiffAt_rescaledVelocity` (`NearWallVelocitySize.lean`).

`WallLawVelocity.lean` transfers the two bounds of `Du` to the cut-off velocity.
`NearWallVelocityHolder.lean` and `NearWallVelocityLogLipschitz.lean` use the representation and
the homogeneous bound, `NearWallVelocityExterior.lean` the bound
`norm_fderiv_planarStreamVelocity_weightedStream_le`, and `Stability/GradientBound.lean` the
Kato bound of `Du`.

## What stays open

The constants `C` are not computed; they depend on `α` and on the cutoffs. The bounds hold
inside the disc of radius `3/8`.
-/

@[expose] public noncomputable section

open Set Filter Metric GreenFunction SobolevSpace IncompressibleFlow
open scoped Topology
open PDE.Analysis (evenReflection evenReflection_of_nonneg continuous_evenReflection)

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

set_option quotPrecheck false in
local notation "H̄" => {y : ℝ^2 | 0 ≤ y 1}

variable {χ χ' f φ : ℝ^2 → ℝ} {a b a' b' B : ℝ}

/-- The velocity of the commutator potential is smooth inside the disc of radius `a`. -/
theorem contDiffAt_planarStreamVelocity_greenPotential_wallCommutator (hχ : IsWallCutoff χ a b)
    (hφ : ContDiff ℝ 2 φ) {x : ℝ^2} (hx : ‖x‖ < a) (n : ℕ) :
    ContDiffAt ℝ n (planarStreamVelocity (halfSpaceGreenPotential (wallCommutator χ φ))) x :=
  contDiffAt_planarStreamVelocity
    (((contDiffOn_greenPotential_wallCommutator hχ hφ).contDiffAt
      (isOpen_ball.mem_nhds (by simpa using hx))).of_le (by exact_mod_cast le_top))

/-- **The derivative of the velocity of the commutator potential**: inside the disc of radius
`ρ < a`, `|D∇^⊥G[Z]| ≤ 128 (c_b + 1/4) B / (a - ρ)²`. -/
theorem norm_fderiv_planarStreamVelocity_greenPotential_wallCommutator_le
    (hχ : IsWallCutoff χ a b) (hφ : IsRescaledStream 1 f φ) (hf : Continuous f)
    (hB : ∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B) {ρ : ℝ} (hρ : ρ < a) {x : ℝ^2} (hxρ : ‖x‖ ≤ ρ) :
    ‖fderiv ℝ (planarStreamVelocity (halfSpaceGreenPotential (wallCommutator χ φ))) x‖ ≤
      128 * (wallSourceConst b + 1 / 4) / (a - ρ) ^ 2 * B := by
  have haρ : 0 < a - ρ := by linarith
  have hr : 0 < (a - ρ) / 4 := by linarith
  have hball : closedBall x (((2 : ℕ) : ℝ) * ((a - ρ) / 4)) ⊆ ball 0 a := by
    intro z hz
    rw [mem_closedBall] at hz
    rw [mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' z x
    rw [← dist_eq_norm] at this
    push_cast at hz
    linarith
  have hZ := norm_iteratedFDeriv_greenPotential_wallCommutator_le hχ hφ hf hB 2 hr hball
  have hG : ContDiffAt ℝ (((1 : ℕ) : WithTop ℕ∞) + 1)
      (halfSpaceGreenPotential (wallCommutator χ φ)) x :=
    ((contDiffOn_greenPotential_wallCommutator hχ hφ.contDiff).contDiffAt
      (isOpen_ball.mem_nhds (by simpa using hxρ.trans_lt hρ))).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have h := norm_iteratedFDeriv_planarStreamVelocity_le hG
  rw [norm_iteratedFDeriv_one] at h
  have hB0 : 0 ≤ (wallSourceConst b + 1 / 4) * B := by
    have := wallSourceConst_nonneg b
    have : 0 ≤ B := (abs_nonneg _).trans (hB 0 (by simp))
    positivity
  calc _ ≤ 2 * ‖iteratedFDeriv ℝ (1 + 1) (halfSpaceGreenPotential (wallCommutator χ φ)) x‖ := h
    _ ≤ 2 * (2 ^ 2 * ((wallSourceConst b + 1 / 4) * B) / ((a - ρ) / 4) ^ 2) := by
      gcongr
    _ = 128 * (wallSourceConst b + 1 / 4) / (a - ρ) ^ 2 * B := by
      field_simp
      ring

/-- **The derivative of the velocity of the localized stream**: on the closed upper half-plane
inside the disc of radius `a`, `D∇^⊥ψ = D u[χ Ω†] - D∇^⊥G[Z] - D u[p]`, the derivatives of the
Biot-Savart velocities taken within the closed upper half-plane. The Kato, Schauder and
log-Lipschitz bounds of the velocity are read off from this identity. Proof: the representation
of `∇^⊥ψ` holds on the half-disc near the point, `∇^⊥ψ` and `∇^⊥G[Z]` are differentiable there,
and derivatives within the closed half-plane are unique. -/
theorem fderiv_planarStreamVelocity_weightedStream_eq (hχ : IsWallCutoff χ a b)
    (hφ : IsRescaledStream 1 f φ) (hf : Continuous f) {x : ℝ^2} (hx : 0 ≤ x 1)
    (hxa : ‖x‖ < a)
    (hg : DifferentiableWithinAt ℝ
      (halfPlaneVelocity fun y ↦ χ y * weightedVorticity 1 f y) H̄ x)
    (hp : DifferentiableWithinAt ℝ (halfPlaneVelocity (wallPotential χ φ)) H̄ x) :
    fderiv ℝ (planarStreamVelocity (weightedStream 1 φ)) x =
      fderivWithin ℝ (halfPlaneVelocity fun y ↦ χ y * weightedVorticity 1 f y) H̄ x -
        fderiv ℝ (planarStreamVelocity (halfSpaceGreenPotential (wallCommutator χ φ))) x -
        fderivWithin ℝ (halfPlaneVelocity (wallPotential χ φ)) H̄ x := by
  have hx1 : ‖x‖ < 1 / 1 := by linarith [hχ.lt, hχ.lt_one]
  have huds := uniqueDiffOn_closedUpper x hx
  have hPd : DifferentiableAt ℝ (planarStreamVelocity (weightedStream 1 φ)) x :=
    (contDiffAt_planarStreamVelocity (n := 1)
      ((contDiffAt_weightedStream one_pos hφ.contDiff hx1).of_le (by norm_num))).differentiableAt
      one_ne_zero
  have hZd : DifferentiableAt ℝ
      (planarStreamVelocity (halfSpaceGreenPotential (wallCommutator χ φ))) x :=
    (contDiffAt_planarStreamVelocity_greenPotential_wallCommutator hχ hφ.contDiff hxa
      1).differentiableAt one_ne_zero
  have heq : planarStreamVelocity (weightedStream 1 φ) =ᶠ[𝓝[H̄] x] fun y ↦
      halfPlaneVelocity (fun y ↦ χ y * weightedVorticity 1 f y) y -
        planarStreamVelocity (halfSpaceGreenPotential (wallCommutator χ φ)) y -
        halfPlaneVelocity (wallPotential χ φ) y := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((isOpen_lt continuous_norm continuous_const).mem_nhds hxa)] with y hy hya
    exact planarStreamVelocity_weightedStream_eq hχ hφ hf hy hya
  have hgZ : DifferentiableWithinAt ℝ (fun y ↦
      halfPlaneVelocity (fun y ↦ χ y * weightedVorticity 1 f y) y -
        planarStreamVelocity (halfSpaceGreenPotential (wallCommutator χ φ)) y) H̄ x :=
    hg.sub hZd.differentiableWithinAt
  rw [← hPd.fderivWithin huds, heq.fderivWithin_eq
    (planarStreamVelocity_weightedStream_eq hχ hφ hf hx hxa),
    fderivWithin_fun_sub huds hgZ hp,
    fderivWithin_fun_sub huds hg hZd.differentiableWithinAt, hZd.fderivWithin huds]

/-- The derivative of the velocity of the localized stream is at most the derivatives of the
two Biot-Savart velocities plus `128 (c_b + 1/4) B / (a - ρ)²`, inside the disc of radius
`ρ < a`. -/
theorem norm_fderiv_planarStreamVelocity_weightedStream_le (hχ : IsWallCutoff χ a b)
    (hφ : IsRescaledStream 1 f φ) (hf : Continuous f) (hB : ∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B)
    {ρ : ℝ} (hρ : ρ < a) {x : ℝ^2} (hx : 0 ≤ x 1) (hxρ : ‖x‖ ≤ ρ)
    (hg : DifferentiableWithinAt ℝ
      (halfPlaneVelocity fun y ↦ χ y * weightedVorticity 1 f y) H̄ x)
    (hp : DifferentiableWithinAt ℝ (halfPlaneVelocity (wallPotential χ φ)) H̄ x) :
    ‖fderiv ℝ (planarStreamVelocity (weightedStream 1 φ)) x‖ ≤
      ‖fderivWithin ℝ (halfPlaneVelocity fun y ↦ χ y * weightedVorticity 1 f y) H̄ x‖ +
        ‖fderivWithin ℝ (halfPlaneVelocity (wallPotential χ φ)) H̄ x‖ +
        128 * (wallSourceConst b + 1 / 4) / (a - ρ) ^ 2 * B := by
  rw [fderiv_planarStreamVelocity_weightedStream_eq hχ hφ hf hx (hxρ.trans_lt hρ) hg hp]
  have hZ := norm_fderiv_planarStreamVelocity_greenPotential_wallCommutator_le hχ hφ hf hB hρ hxρ
  calc _ ≤ _ := norm_sub_le _ _
    _ ≤ _ := add_le_add (norm_sub_le _ _) le_rfl
    _ ≤ _ := by linarith

private theorem kato_absorb {B B' L X c l : ℝ} (hB : 0 ≤ B) (hB' : 0 ≤ B') (hBc : B' ≤ c * B)
    (hL : 0 ≤ L) (hc : 0 ≤ c) (hl : 0 ≤ l) (hX : X ≤ l + L) :
    1 + B' * X + B' ≤ (1 + c) * (1 + l) * (1 + B * L + B) := by
  have h1 : B' * X ≤ B' * (l + L) := mul_le_mul_of_nonneg_left hX hB'
  have h2 : B' * (l + L) ≤ c * B * (l + L) := mul_le_mul_of_nonneg_right hBc (by linarith)
  nlinarith [mul_nonneg hB hL, mul_nonneg hc (mul_nonneg hB hL), mul_nonneg hl (mul_nonneg hB hL),
    mul_nonneg (mul_nonneg hc hl) (mul_nonneg hB hL), mul_nonneg hc hB, mul_nonneg hl hB,
    mul_nonneg (mul_nonneg hc hl) hB, mul_nonneg hc hl]

/-- **The Kato bound of the velocity of the localized stream**, inside the disc of radius
`ρ < a`, for a cutoff `χ` and a second cutoff `χ'` whose inner disc contains the support of `χ`:
for continuous data with `|f| ≤ B`, `|f| ≤ M` and `α`-Hölder constant `M` on the closed upper
half-plane, `|D∇^⊥ψ| ≤ C (1 + B log (2 + M) + B)`. Proof: the representation of `D∇^⊥ψ`, the
Kato bound of the half-plane law for the two Hölder sources, whose Hölder constants are
multiples of `M`, and the interior bound of the commutator term. -/
theorem exists_norm_fderiv_planarStreamVelocity_weightedStream_le_kato
    (hχ : IsWallCutoff χ a b) (hχ' : IsWallCutoff χ' a' b') (hba : b < a') {ρ : ℝ}
    (hρ : ρ < a) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f φ : ℝ^2 → ℝ} {B M : ℝ}, Continuous f → 0 ≤ M →
      (∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B) → (∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ M) →
      (∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |f y - f z| ≤ M * ‖y - z‖ ^ α) →
      IsRescaledStream 1 f φ → ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ ρ →
        ‖fderiv ℝ (planarStreamVelocity (weightedStream 1 φ)) x‖ ≤
          C * (1 + B * Real.log (2 + M) + B) := by
  -- Hölder constants of the localized vorticity and of the potential source.
  obtain ⟨cg, hcg, hgH⟩ := exists_abs_cutoffVorticity_sub_le hχ hα hα1.le
  obtain ⟨cp, hcp, hpH⟩ := exists_abs_wallPotential_sub_le_rpow hχ hχ' hba hα hα1.le
  have hL := HalfPlaneSystem.isVelocityLaw_halfPlaneVelocity 1
  set CL := HalfPlaneSystem.biotSavartConst 1 0 α
  have hCL : 0 ≤ CL := hL.const_nonneg 0 α
  set c₀ := 3 / (16 * (1 - b) ^ 2)
  have hc₀ : 0 ≤ c₀ := by positivity
  set K₂ := 128 * (wallSourceConst b + 1 / 4) / (a - ρ) ^ 2
  have hK₂ : 0 ≤ K₂ := by
    have := wallSourceConst_nonneg b
    positivity
  set l₁ := Real.log (1 + 2 * cg)
  set l₂ := Real.log (1 + cp)
  have hl₁ : 0 ≤ l₁ := Real.log_nonneg (by linarith)
  have hl₂ : 0 ≤ l₂ := Real.log_nonneg (by linarith)
  refine ⟨CL * (2 * (1 + l₁)) + CL * ((1 + c₀) * (1 + l₂)) + K₂, by positivity, ?_⟩
  intro f φ B M hf hM hB hfM hfH hφ x hx hxρ
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x hx)
  have hb1 : b ≤ 1 := hχ.lt_one.le
  have hgc : ContinuousOn (fun y ↦ χ y * weightedVorticity 1 f y) H̄ :=
    (continuous_cutoffVorticity hχ hf).continuousOn
  have hgR : ∀ y : ℝ^2, 0 ≤ y 1 → b < ‖y‖ → χ y * weightedVorticity 1 f y = 0 :=
    fun _ _ hy ↦ cutoffVorticity_eq_zero hχ f hy.le
  have hgH' := hgH hM hfM hfH
  have hpc : ContinuousOn (wallPotential χ φ) H̄ :=
    (contDiff_wallPotential hχ hφ.contDiff).continuous.continuousOn
  have hpR : ∀ y : ℝ^2, 0 ≤ y 1 → b < ‖y‖ → wallPotential χ φ y = 0 :=
    fun _ _ hy ↦ wallPotential_eq_zero hχ φ hy.le
  have hpH' := hpH hf hfM hφ
  have hdg := (hL.contDiffOn_one hα hα1 hb1 hgc hgR hgH').differentiableOn one_ne_zero x hx
  have hdp := (hL.contDiffOn_one hα hα1 hb1 hpc hpR hpH').differentiableOn one_ne_zero x hx
  -- The Kato bound of the half-plane law for the two Biot-Savart terms.
  have hKg := hL.norm_fderivWithin_le hα hα1 hb1 hgc hgR hgH' (by positivity)
    (fun y hy ↦ abs_cutoffVorticity_le hχ hB hy) x hx
  have hKp := hL.norm_fderivWithin_le hα hα1 hb1 hpc hpR hpH' (by positivity)
    (fun y hy ↦ abs_wallPotential_le hχ hφ hB hy) x hx
  have hcore := norm_fderiv_planarStreamVelocity_weightedStream_le hχ hφ hf hB hρ hx hxρ hdg hdp
  set L := Real.log (2 + M)
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  -- The logarithms of the Hölder constants of the sources are absorbed in `log (2 + M)`.
  have hlogg : Real.log (2 + cg * (M + M)) ≤ l₁ + L := by
    rw [show cg * (M + M) = 2 * cg * M by ring]
    exact PDE.Analysis.log_two_add_mul_le (by positivity) hM
  have hlogp : Real.log (2 + cp * M) ≤ l₂ + L := PDE.Analysis.log_two_add_mul_le hcp hM
  have hT1 := kato_absorb (c := 1) hB0 hB0 (by linarith) hL0 zero_le_one hl₁ hlogg
  have hT2 := kato_absorb (c := c₀) hB0 (by positivity) le_rfl hL0 hc₀ hl₂ hlogp
  have hD : B ≤ 1 + B * L + B := by nlinarith [mul_nonneg hB0 hL0]
  calc _ ≤ _ := hcore
    _ ≤ CL * (1 + B * Real.log (2 + cg * (M + M)) + B) +
        CL * (1 + c₀ * B * Real.log (2 + cp * M) + c₀ * B) + K₂ * B := by
      gcongr
    _ ≤ CL * ((1 + 1) * (1 + l₁) * (1 + B * L + B)) +
        CL * ((1 + c₀) * (1 + l₂) * (1 + B * L + B)) + K₂ * (1 + B * L + B) := by
      gcongr
    _ = _ := by ring

/-- **The homogeneous Kato bound of the velocity of the localized stream**, inside the disc of
radius `ρ < a`, with two cutoffs as in the Kato bound: for continuous data with
`|f| ≤ η ≤ A` and `α`-Hölder constant `M` on the closed upper half-plane,
`|D∇^⊥ψ| ≤ C (φ_{2A+M}(η) + η)`. Proof: as for the Kato bound, with the homogeneous Kato bound of
the half-plane law; the Osgood moduli of the two sources are bounded by the modulus of the
datum. -/
theorem exists_norm_fderiv_planarStreamVelocity_weightedStream_le_osgood
    (hχ : IsWallCutoff χ a b) (hχ' : IsWallCutoff χ' a' b') (hba : b < a') {ρ : ℝ}
    (hρ : ρ < a) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f φ : ℝ^2 → ℝ} {M η A : ℝ}, Continuous f → 0 ≤ M →
      (∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ η) → η ≤ A →
      (∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |f y - f z| ≤ M * ‖y - z‖ ^ α) →
      IsRescaledStream 1 f φ → ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ ρ →
        ‖fderiv ℝ (planarStreamVelocity (weightedStream 1 φ)) x‖ ≤
          C * (PDE.Analysis.osgoodModulus (2 * A + M) η + η) := by
  -- Hölder constants of the localized vorticity and of the potential source.
  obtain ⟨cg, hcg, hgH⟩ := exists_abs_cutoffVorticity_sub_le hχ hα hα1.le
  obtain ⟨cp, hcp, hpH⟩ := exists_abs_wallPotential_sub_le_rpow hχ hχ' hba hα hα1.le
  have hL := HalfPlaneSystem.isVelocityLaw_halfPlaneVelocity 1
  set CL := HalfPlaneSystem.biotSavartConst 1 0 α
  have hCL : 0 ≤ CL := hL.const_nonneg 0 α
  set c₀ := 3 / (16 * (1 - b) ^ 2)
  have hc₀ : 0 ≤ c₀ := by positivity
  set l₀ := 1 + c₀
  have hl₀ : 1 ≤ l₀ := by linarith
  set K₂ := 128 * (wallSourceConst b + 1 / 4) / (a - ρ) ^ 2
  have hK₂ : 0 ≤ K₂ := by
    have := wallSourceConst_nonneg b
    positivity
  set k₁ := Real.log (1 + cg)
  set k₂ := Real.log (l₀ + cp)
  have hk₁ : 0 ≤ k₁ := Real.log_nonneg (by linarith)
  have hk₂ : 0 ≤ k₂ := Real.log_nonneg (by linarith)
  refine ⟨CL * (1 + k₁) + CL * l₀ * (1 + k₂) + K₂, by positivity, ?_⟩
  intro f φ M η A hf hM hη hηA hfH hφ x hx hxρ
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hη x hx)
  have hA0 : 0 ≤ A := hη0.trans hηA
  have hb1 : b ≤ 1 := hχ.lt_one.le
  have hgc : ContinuousOn (fun y ↦ χ y * weightedVorticity 1 f y) H̄ :=
    (continuous_cutoffVorticity hχ hf).continuousOn
  have hgR : ∀ y : ℝ^2, 0 ≤ y 1 → b < ‖y‖ → χ y * weightedVorticity 1 f y = 0 :=
    fun _ _ hy ↦ cutoffVorticity_eq_zero hχ f hy.le
  have hgH' := hgH hM hη hfH
  have hpc : ContinuousOn (wallPotential χ φ) H̄ :=
    (contDiff_wallPotential hχ hφ.contDiff).continuous.continuousOn
  have hpR : ∀ y : ℝ^2, 0 ≤ y 1 → b < ‖y‖ → wallPotential χ φ y = 0 :=
    fun _ _ hy ↦ wallPotential_eq_zero hχ φ hy.le
  have hpH' := hpH hf hη hφ
  have hpB : ∀ y : ℝ^2, 0 ≤ y 1 → |wallPotential χ φ y| ≤ l₀ * η := fun y hy ↦
    (abs_wallPotential_le hχ hφ hη hy).trans (by nlinarith)
  have hdg := (hL.contDiffOn_one hα hα1 hb1 hgc hgR hgH').differentiableOn one_ne_zero x hx
  have hdp := (hL.contDiffOn_one hα hα1 hb1 hpc hpR hpH').differentiableOn one_ne_zero x hx
  -- The homogeneous Kato bound of the half-plane law for the two Biot-Savart terms.
  have hKg := hL.norm_fderivWithin_le_osgood hα hα1 hb1 hgc hgR hgH' (by positivity)
    (fun y hy ↦ abs_cutoffVorticity_le hχ hη hy) hηA x hx
  have hKp := hL.norm_fderivWithin_le_osgood hα hα1 hb1 hpc hpR hpH' (by positivity) hpB
    (mul_le_mul_of_nonneg_left hηA (by linarith)) x hx
  have hcore := norm_fderiv_planarStreamVelocity_weightedStream_le hχ hφ hf hη hρ hx hxρ hdg hdp
  set Φ := PDE.Analysis.osgoodModulus (2 * A + M) η
  have hΦ : 0 ≤ Φ := PDE.Analysis.osgoodModulus_nonneg hη0 (by linarith)
  -- The Osgood moduli of the two sources are bounded by the modulus `Φ` of the datum.
  have hOg : PDE.Analysis.osgoodModulus (2 * A + cg * (M + η)) η ≤ 1 * (Φ + η * k₁) := by
    have h := PDE.Analysis.osgoodModulus_le_of_le_mul (K := 2 * A + cg * (M + η)) (κ := 1 + cg)
      (l := 1) hη0 hηA hM (by linarith) le_rfl (by nlinarith) (by nlinarith)
    rwa [one_mul] at h
  have hOp : PDE.Analysis.osgoodModulus (2 * (l₀ * A) + cp * η) (l₀ * η) ≤
      l₀ * (Φ + η * k₂) :=
    PDE.Analysis.osgoodModulus_le_of_le_mul (κ := l₀ + cp) hη0 hηA hM (by linarith) hl₀
      (by nlinarith) (by nlinarith)
  calc _ ≤ _ := hcore
    _ ≤ CL * (PDE.Analysis.osgoodModulus (2 * A + cg * (M + η)) η + η) +
        CL * (PDE.Analysis.osgoodModulus (2 * (l₀ * A) + cp * η) (l₀ * η) + l₀ * η) +
          K₂ * η := by
      gcongr
    _ ≤ CL * (1 * (Φ + η * k₁) + η) + CL * (l₀ * (Φ + η * k₂) + l₀ * η) + K₂ * η := by
      gcongr
    _ ≤ (CL * (1 + k₁) + CL * l₀ * (1 + k₂) + K₂) * (Φ + η) := by
      nlinarith [mul_nonneg hCL (mul_nonneg hk₁ hΦ), mul_nonneg (mul_nonneg hCL (by linarith :
        (0 : ℝ) ≤ l₀)) (mul_nonneg hk₂ hΦ), mul_nonneg hK₂ hΦ]

/-! ### The velocity -/

private theorem abs_le_of_holder {f : ℝ^2 → ℝ} {R M α : ℝ} (hR : R ≤ 1 / 8) (hM : 0 ≤ M)
    (hα : 0 < α) (hfR : ∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → f y = 0)
    (hfH : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |f y - f z| ≤ M * ‖y - z‖ ^ α) {y : ℝ^2}
    (hy : 0 ≤ y 1) : |f y| ≤ M := by
  by_cases hyR : R < ‖y‖
  · rw [hfR y hy hyR, abs_zero]
    exact hM
  set e : ℝ^2 := EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)
  have he : ‖e‖ = 1 / 2 := by simp [e]
  have hz : 0 ≤ (y + e) 1 := by simpa [e] using hy
  have hzR : R < ‖y + e‖ := by
    have := norm_sub_norm_le e (-y)
    rw [norm_neg, sub_neg_eq_add, add_comm] at this
    linarith [not_lt.mp hyR]
  have h := hfH y (y + e) hy hz
  rw [hfR _ hz hzR, sub_zero, show y - (y + e) = -e by abel, norm_neg, he] at h
  have hpow : (1 / 2 : ℝ) ^ α ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) hα.le
  nlinarith

/-- **The Kato bound of the velocity near the wall.** For data `f` continuous on the closed
upper half-plane, vanishing there outside a disc of radius `R ≤ 1/8`, `α`-Hölder with constant
`M` and bounded by `B` there, the velocity of the cell stream satisfies
`|Du| ≤ C (1 + B log (2 + M) + B)` on the closed upper half-plane inside the disc of radius
`3/8`, the derivative taken within the closed upper half-plane.

The Hölder norm enters only through a logarithm, which is what a continuation criterion in
terms of the sup norm needs. Proof: the Kato bound of `D∇^⊥ψ` for two nested cutoffs, the
bounds of `∇^⊥ψ` and of `ψ`, and the formula for `Du` in terms of the weighted stream. -/
theorem exists_norm_fderivWithin_rescaledVelocity_le {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f φ : ℝ^2 → ℝ} {R B M : ℝ}, R ≤ 1 / 8 → ContinuousOn f H̄ →
      (∀ y : ℝ^2, 0 ≤ y 1 → R < ‖y‖ → f y = 0) →
      (∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |f y - f z| ≤ M * ‖y - z‖ ^ α) → 0 ≤ M →
      (∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ B) → IsRescaledStream 1 f φ →
      ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 3 / 8 →
        ‖fderivWithin ℝ (rescaledVelocity 1 φ) H̄ x‖ ≤ C * (1 + B * Real.log (2 + M) + B) := by
  -- Two nested cutoffs: the inner disc of the second contains the support of the first.
  obtain ⟨χ₁, hχ₁⟩ := exists_isWallCutoff (a := 11 / 16) (b := 3 / 4) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨χ₀, hχ₀⟩ := exists_isWallCutoff (a := 13 / 16) (b := 7 / 8) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨CP, hCP, hP⟩ := exists_norm_fderiv_planarStreamVelocity_weightedStream_le_kato hχ₁ hχ₀
    (by norm_num) (by norm_num : (3 / 8 : ℝ) < 11 / 16) hα hα1
  obtain ⟨Cw, hCw, hw⟩ := exists_norm_fderiv_rescaledVelocity_le
  set K := wallSourceConst (3 / 4) + 4 * (wallSourceConst (3 / 4) + 1 / 4) / (11 / 16 - 3 / 8)
  have hK : 0 ≤ K := by norm_num [K, wallSourceConst]
  refine ⟨Cw * (CP + K + 1), by positivity, ?_⟩
  intro f φ R B M hR hf hfR hfH hM hB hφ x hx hxρ
  -- The even extension of the datum is continuous on the plane and has the same cell stream.
  have hF : Continuous (evenReflection f) :=
    continuous_evenReflection hf
  have hFe : ∀ y : ℝ^2, 0 ≤ y 1 → evenReflection f y = f y := fun _ hy ↦
    evenReflection_of_nonneg hy
  have hFB : ∀ y : ℝ^2, 0 ≤ y 1 → |evenReflection f y| ≤ B := fun y hy ↦ by
    rw [hFe y hy]; exact hB y hy
  have hFM : ∀ y : ℝ^2, 0 ≤ y 1 → |evenReflection f y| ≤ M := fun y hy ↦ by
    rw [hFe y hy]; exact abs_le_of_holder hR hM hα hfR hfH hy
  have hFH : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
      |evenReflection f y - evenReflection f z| ≤ M * ‖y - z‖ ^ α :=
    fun y z hy hz ↦ by rw [hFe y hy, hFe z hz]; exact hfH y z hy hz
  have hφF := hφ.evenReflection
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x hx)
  have hx1 : x 1 < 1 := by
    have := (le_abs_self (x 1)).trans (by simpa using PiLp.norm_apply_le x 1 : |x 1| ≤ ‖x‖)
    linarith
  rw [((contDiffAt_rescaledVelocity hφ.contDiff hx1).differentiableAt one_ne_zero).fderivWithin
    (uniqueDiffOn_closedUpper x hx)]
  -- `|Du| ≤ C (|D∇^⊥ψ| + |∇^⊥ψ| + |ψ|)`, and the bounds of the three terms.
  have h1 := hw hφ.contDiff x hxρ
  have h2 := hP hF hM hFB hFM hFH hφF x hx hxρ
  have h3 := norm_planarStreamVelocity_weightedStream_le hχ₁ hφF hF hFB
    (by norm_num : (3 / 8 : ℝ) < 11 / 16) hx hxρ
  have h4 := abs_weightedStream_le hφF hFB hx (by linarith)
  have hL0 : 0 ≤ B * Real.log (2 + M) := mul_nonneg hB0 (Real.log_nonneg (by linarith))
  have hD : B ≤ 1 + B * Real.log (2 + M) + B := by linarith
  calc _ ≤ _ := h1
    _ ≤ Cw * (CP * (1 + B * Real.log (2 + M) + B) + K * B + B / 4) := by gcongr
    _ ≤ Cw * ((CP + K + 1) * (1 + B * Real.log (2 + M) + B)) := by
      gcongr
      nlinarith
    _ = _ := by ring

/-- **The homogeneous Kato bound of the velocity near the wall.** For data `f` continuous on
the closed upper half-plane, `α`-Hölder with constant `M` there and with `|f| ≤ η ≤ A` there,
the velocity of the cell stream satisfies `|Du| ≤ C (φ_{2A+M}(η) + η)` on the closed upper
half-plane inside the disc of radius `3/8`, the derivative taken within the closed upper
half-plane.

The right side tends to zero with `η` for fixed `A` and `M`, so the bound controls the velocity
gradient of a small difference of two data. Proof: as for the Kato bound, with the homogeneous
Kato bound of the half-plane law for the two Biot-Savart terms. -/
theorem exists_norm_fderivWithin_rescaledVelocity_le_osgood {α : ℝ} (hα : 0 < α)
    (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f φ : ℝ^2 → ℝ} {M η A : ℝ}, ContinuousOn f H̄ →
      (∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 → |f y - f z| ≤ M * ‖y - z‖ ^ α) → 0 ≤ M →
      (∀ y : ℝ^2, 0 ≤ y 1 → |f y| ≤ η) → η ≤ A → IsRescaledStream 1 f φ →
      ∀ x : ℝ^2, 0 ≤ x 1 → ‖x‖ ≤ 3 / 8 →
        ‖fderivWithin ℝ (rescaledVelocity 1 φ) H̄ x‖ ≤
          C * (PDE.Analysis.osgoodModulus (2 * A + M) η + η) := by
  obtain ⟨χ₁, hχ₁⟩ := exists_isWallCutoff (a := 11 / 16) (b := 3 / 4) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨χ₀, hχ₀⟩ := exists_isWallCutoff (a := 13 / 16) (b := 7 / 8) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨CP, hCP, hP⟩ := exists_norm_fderiv_planarStreamVelocity_weightedStream_le_osgood hχ₁
    hχ₀ (by norm_num) (by norm_num : (3 / 8 : ℝ) < 11 / 16) hα hα1
  obtain ⟨Cw, hCw, hw⟩ := exists_norm_fderiv_rescaledVelocity_le
  set K := wallSourceConst (3 / 4) + 4 * (wallSourceConst (3 / 4) + 1 / 4) / (11 / 16 - 3 / 8)
  have hK : 0 ≤ K := by norm_num [K, wallSourceConst]
  refine ⟨Cw * (CP + K + 1), by positivity, ?_⟩
  intro f φ M η A hf hfH hM hη hηA hφ x hx hxρ
  -- The even extension of the datum is continuous on the plane and has the same cell stream.
  have hF : Continuous (evenReflection f) :=
    continuous_evenReflection hf
  have hFe : ∀ y : ℝ^2, 0 ≤ y 1 → evenReflection f y = f y := fun _ hy ↦
    evenReflection_of_nonneg hy
  have hFη : ∀ y : ℝ^2, 0 ≤ y 1 → |evenReflection f y| ≤ η := fun y hy ↦ by
    rw [hFe y hy]; exact hη y hy
  have hFH : ∀ y z : ℝ^2, 0 ≤ y 1 → 0 ≤ z 1 →
      |evenReflection f y - evenReflection f z| ≤ M * ‖y - z‖ ^ α :=
    fun y z hy hz ↦ by rw [hFe y hy, hFe z hz]; exact hfH y z hy hz
  have hφF := hφ.evenReflection
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hη x hx)
  have hA0 : 0 ≤ A := hη0.trans hηA
  have hx1 : x 1 < 1 := by
    have := (le_abs_self (x 1)).trans (by simpa using PiLp.norm_apply_le x 1 : |x 1| ≤ ‖x‖)
    linarith
  rw [((contDiffAt_rescaledVelocity hφ.contDiff hx1).differentiableAt one_ne_zero).fderivWithin
    (uniqueDiffOn_closedUpper x hx)]
  -- `|Du| ≤ C (|D∇^⊥ψ| + |∇^⊥ψ| + |ψ|)`, and the bounds of the three terms.
  have h1 := hw hφ.contDiff x hxρ
  have h2 := hP hF hM hFη hηA hFH hφF x hx hxρ
  have h3 := norm_planarStreamVelocity_weightedStream_le hχ₁ hφF hF hFη
    (by norm_num : (3 / 8 : ℝ) < 11 / 16) hx hxρ
  have h4 := abs_weightedStream_le hφF hFη hx (by linarith)
  have hΦ : 0 ≤ PDE.Analysis.osgoodModulus (2 * A + M) η :=
    PDE.Analysis.osgoodModulus_nonneg hη0 (by linarith)
  calc _ ≤ _ := h1
    _ ≤ Cw * (CP * (PDE.Analysis.osgoodModulus (2 * A + M) η + η) + K * η + η / 4) := by
      gcongr
    _ ≤ Cw * ((CP + K + 1) * (PDE.Analysis.osgoodModulus (2 * A + M) η + η)) := by
      gcongr
      nlinarith [mul_nonneg hK hΦ]
    _ = _ := by ring

end Euler.BoundaryBlowup
