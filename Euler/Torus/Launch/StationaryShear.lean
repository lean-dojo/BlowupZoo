/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/StationaryShear.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Affine.Wave
public import Euler.Torus.Statement
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The stationary shear from which the construction starts

The field `U₀(x) = sin(2π x₁) (e₀ + s e₂)` is a smooth, odd, periodic, divergence-free shear that
does not advect itself. `TorusEuler.isEulerSolution_stationaryShear` shows that, for every real `s`
and every `T > 0`, it is a solution of the Euler equations on `[0, T)` with pressure zero. We also
define its gradient at the origin, `B_s = 2π (e₀ + s e₂) ⊗ e₁`, and its flow
`X₀(t, a) = a + t U₀(a)`, and `Euler.Torus.Induction.StageConstruction` takes the shear as the first
stage of the induction.

## Motivation

From which flow does the construction start? Subsection 6.1 of the paper starts from the
stationary shear (6.1), `U₀(x) = sin(2π x₂) (e₁ + s e₃)` with `0 < s ≤ 1`. It is a smooth, odd,
divergence-free field on the torus that solves the Euler equations with zero pressure. Its
gradient at the origin, `B_s = 2π (e₁ + s e₃) ⊗ e₂`, has the two couplings `ν = 2π` and
`η = 2π s` that the first amplification needs, see (6.4). This module defines the shear, its
gradient and its flow (6.2), and proves these facts. The shear is the field `U₀` of the
sequence of approximate solutions in the proof of Theorem 1.1.

## The idea

Lean numbers the coordinates from zero, so the shear is `sin(2π x₁) (e₀ + s e₂)`. It depends on
`x₁` only and has no component along `e₁`. So its gradient is `cos(2π x₁) B_s` with
`B_s = 2π (e₀ + s e₂) ⊗ e₁`, its divergence vanishes, and `(U₀·∇)U₀ = 0`: the field is a
stationary solution of the Euler equations with pressure zero. A particle keeps its coordinate
`x₁` and hence its velocity, so the flow is `X₀(t, a) = a + t U₀(a)`, with the inverse
`X₀(-t, ·)` and the Jacobian `Id + t cos(2π a₁) B_s`. The matrix `B_s` has square zero. For
`|s| ≤ 1` the direction `e₀ + s e₂` has length at most `2`, which gives `|U₀| ≤ 2` and
`‖B_s‖ ≤ 4π`.

## Main results

All statements hold for every real parameter `s` unless a bound on `s` is named.

* **definition** `TorusEuler.stationaryShear`, `TorusEuler.stationaryShearGradient` and
  `TorusEuler.stationaryShearFlow`: the field `U₀`, the matrix `B_s` and the map
  `X₀(t, a) = a + t U₀(a)`.
* **one example** `TorusEuler.isEulerSolution_stationaryShear`: for every `T > 0` the velocity
  `U₀`, constant in time, with the pressure zero is a solution of the Euler equations on
  `[0, T)` in the sense of `IsEulerSolution`.
* **one example** `TorusEuler.hasFDerivAt_stationaryShear`: the gradient of the shear at `x` is
  `cos(2π x₁) B_s`.
* **one example** `TorusEuler.hasFDerivAt_stationaryShearFlow`: the Jacobian of `X₀(t, ·)` at
  `a` is `Id + t cos(2π a₁) B_s`, for every real `t`.
* **one example** `TorusEuler.stationaryShearGradient_couplings`: `(B_s e₁)·e₀ = 2π` and
  `(B_s e₁)·e₂ = 2π s`, the couplings (6.4).
* **one example** `TorusEuler.norm_stationaryShearGradient_le`: for `|s| ≤ 1` the operator norm
  of `B_s` is at most `4π`.

## Relations

The gradient is computed with `hasFDerivAt_planeWave` (`Euler.Torus.Affine.Wave`), since the
shear is a plane wave. The notions of solution, divergence and periodicity are those of
`Euler.Torus.Statement`.

`Euler.Torus.Launch.BaseParentData` shows that `X₀` is the flow of the shear and proves the
properties (T1) to (T3) of Theorem 7.1 for it. `Euler.Torus.Launch.FirstWaveInitialization`
launches the first wave over `B_s` and proves Lemma 6.1, and
`Euler.Torus.Launch.FirstWaveLocalized` and `Euler.Torus.Launch.FirstWaveHierarchyInput` build
the first wave at all labels. The induction takes the shear as its first stage in
`stationaryInductiveEulerStage` (`Euler.Torus.Induction.StageConstruction`).

## What stays open

The shear is a solution on `[0, T)` for every `T`; nothing blows up. It is the first field of
the construction and not the datum of Theorem 1.1, which is the limit at time zero of the
fields built on it. The parameter `s` is arbitrary here. The induction takes for `s` the first
ratio `ε₁` of the schedule, and the paper assumes `0 < s ≤ 1`.
-/

@[expose] public section

open Set ContinuousLinearMap
open scoped ContDiff InnerProductSpace

namespace TorusEuler

noncomputable section

/-- The direction `e₀ + s e₂` of the shear. -/
def seedDirection (s : ℝ) : Vec3 :=
  EuclideanSpace.single 0 1 + s • EuclideanSpace.single 2 1

/-- The linear functional `x ↦ x₁`, the inner product with `e₁`. -/
def seedCovector : Vec3 →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single 1 1 : Vec3)

@[simp] private theorem seedCovector_apply (x : Vec3) : seedCovector x = x 1 := by
  simp [seedCovector, EuclideanSpace.inner_single_left]

@[simp] private theorem seedDirection_second (s : ℝ) : seedDirection s 1 = 0 := by
  simp [seedDirection]

/-- The stationary shear in (6.1): `U₀(x) = sin(2π x₁) (e₀ + s e₂)` in the coordinates of Lean,
which are numbered from zero. In the paper it is `sin(2π x₂) (e₁ + s e₃)`. It is the field from
which the construction starts, and the parameter `s` is the ratio of its two couplings. -/
def stationaryShear (s : ℝ) (x : Vec3) : Vec3 :=
  Real.sin (2 * Real.pi * x 1) • seedDirection s

/-- The gradient of the initial shear at the origin, (6.1): `B_s = 2π (e₀ + s e₂) ⊗ e₁`, the map
`v ↦ 2π v₁ (e₀ + s e₂)`. The first wave solves its two wave equations over this matrix. -/
def stationaryShearGradient (s : ℝ) : Vec3 →L[ℝ] Vec3 :=
  (2 * Real.pi : ℝ) • seedCovector.smulRight (seedDirection s)

/-- The gradient of the shear at every point: `∇U₀(x) = cos(2π x₁) B_s`, for every real `s`. In
particular the gradient at the origin is `B_s`. The gradient along the flow, the pressure of the
shear and the wave equations of the first wave are computed from this formula. The proof: the
shear is a plane wave `g(e₁·x) (e₀ + s e₂)`, and `hasFDerivAt_planeWave` differentiates plane
waves. -/
theorem hasFDerivAt_stationaryShear (s : ℝ) (x : Vec3) :
    HasFDerivAt (stationaryShear s)
      (Real.cos (2 * Real.pi * x 1) • stationaryShearGradient s) x := by
  let k : Vec3 := EuclideanSpace.single 1 1
  let g : ℝ → ℝ := fun z => Real.sin (2 * Real.pi * z)
  have hx : ⟪k, x⟫_ℝ = x 1 := seedCovector_apply x
  have hg : HasDerivAt g (2 * Real.pi * Real.cos (2 * Real.pi * x 1)) ⟪k, x⟫_ℝ := by
    rw [hx]
    simpa only [g, id_eq, mul_one, mul_comm (Real.cos _)] using
      (((hasDerivAt_id (x 1)).const_mul (2 * Real.pi)).sin)
  have h := hasFDerivAt_planeWave g (seedDirection s) k x _ hg
  have hf : (fun y => g ⟪k, y⟫_ℝ • seedDirection s) = stationaryShear s := by
    funext y
    rw [show ⟪k, y⟫_ℝ = y 1 from seedCovector_apply y]
    rfl
  rw [hf] at h
  have hmap : ((2 * Real.pi * Real.cos (2 * Real.pi * x 1)) • innerSL ℝ k).smulRight
      (seedDirection s) = Real.cos (2 * Real.pi * x 1) • stationaryShearGradient s := by
    apply ContinuousLinearMap.ext
    intro y
    change ((2 * Real.pi * Real.cos (2 * Real.pi * x 1)) * seedCovector y) • seedDirection s = _
    simp only [stationaryShearGradient, smul_apply, smulRight_apply, smul_smul]
    congr 1
    ring
  exact hmap ▸ h

/-- The shear is invariant under the translations by the vectors of `ℤ³`. -/
theorem spatiallyPeriodic_stationaryShear (s : ℝ) : SpatiallyPeriodic (stationaryShear s) := by
  intro n x
  have hs : 2 * Real.pi * (x + latticeVector n) 1 =
      2 * Real.pi * x 1 + (n 1 : ℝ) * (2 * Real.pi) := by
    simp only [PiLp.add_apply, latticeVector]
    ring
  unfold stationaryShear
  rw [hs, Real.sin_add_int_mul_two_pi]

/-- The shear is an odd field: `U₀(-x) = -U₀(x)`. -/
theorem odd_stationaryShear (s : ℝ) : Function.Odd (stationaryShear s) := by
  intro x
  simp [stationaryShear, mul_neg, Real.sin_neg, neg_smul]

/-- The shear has no component along `e₁`, the direction in which it varies. -/
theorem stationaryShear_second (s : ℝ) (x : Vec3) : stationaryShear s x 1 = 0 := by
  simp [stationaryShear]

/-- The matrix `B_s` has square zero. This gives the formula for the inverse Jacobian in (6.2)
and makes the pressure of the shear vanish. -/
theorem stationaryShearGradient_sq (s : ℝ) :
    (stationaryShearGradient s).comp (stationaryShearGradient s) = 0 := by
  ext x
  simp [stationaryShearGradient, ← smul_assoc]

/-- The shear is divergence free. -/
theorem divergence_stationaryShear (s : ℝ) (x : Vec3) : divergence (stationaryShear s) x = 0 := by
  rw [divergence, (hasFDerivAt_stationaryShear s x).fderiv]
  simp [Fin.sum_univ_three, stationaryShearGradient]

/-- The shear does not advect itself: `(U₀·∇)U₀ = 0` at every point, because it varies in the
direction `e₁` only and has no component in that direction. -/
theorem stationaryShear_advection (s : ℝ) (x : Vec3) :
    fderiv ℝ (stationaryShear s) x (stationaryShear s x) = 0 := by
  rw [(hasFDerivAt_stationaryShear s x).fderiv]
  simp [stationaryShearGradient, stationaryShear_second]

/-- The base shear solves unforced Euler with zero pressure and residual. For every real `s` and
every `T > 0`, the velocity `u(t) = U₀` with the pressure zero is a solution of the Euler
equations on `[0, T)` in the sense of `IsEulerSolution`: smooth, periodic, with a pressure of
mean zero, divergence free, and with `∂ₜu + (u·∇)u + ∇p = 0` at every point. So the construction
starts from a solution of the equations, and the notion of solution has an instance besides
the fluid at rest. The proof uses `(U₀·∇)U₀ = 0` and `div U₀ = 0`. -/
theorem isEulerSolution_stationaryShear (s : ℝ) {T : ℝ} (hT : 0 < T) :
    IsEulerSolution T (fun _ => stationaryShear s) (fun _ _ => 0) where
  time_pos := hT
  smooth_velocity := by
    have h : ContDiff ℝ ∞ (fun x : Vec3 =>
        Real.sin (2 * Real.pi * seedCovector x) • seedDirection s) := by fun_prop
    change ContDiffOn ℝ ∞ ((stationaryShear s) ∘ Prod.snd) _
    have hs : ContDiff ℝ ∞ (stationaryShear s) := by
      change ContDiff ℝ ∞ (fun x : Vec3 => Real.sin (2 * Real.pi * x 1) • seedDirection s)
      simpa only [seedCovector_apply] using h
    exact (hs.comp contDiff_snd).contDiffOn
  smooth_pressure := contDiffOn_const
  periodic_velocity := fun _ _ => spatiallyPeriodic_stationaryShear s
  periodic_pressure := fun _ _ _ _ => rfl
  mean_zero_pressure := by simp
  momentum := by simp [timeDerivative, stationaryShear_advection]
  incompressible := fun _ _ => divergence_stationaryShear s

/-- Explicit trajectory in (6.2), extended to all real times: `X₀(t, a) = a + t U₀(a)`. A
particle of the shear keeps its coordinate `a₁`, so it moves with the constant velocity `U₀(a)`.
`stationaryShear_isLabelFlowOn` shows that this is the flow of the shear, and the first wave is
carried by it. -/
def stationaryShearFlow (s t : ℝ) (a : Vec3) : Vec3 := a + t • stationaryShear s a

/-- A particle of the shear keeps its coordinate `a₁`. -/
theorem stationaryShearFlow_second (s t : ℝ) (a : Vec3) : stationaryShearFlow s t a 1 = a 1 := by
  simp [stationaryShearFlow, stationaryShear_second]

/-- The velocity of the shear is constant along each particle path: `U₀(X₀(t, a)) = U₀(a)`. -/
theorem stationaryShear_on_flow (s t : ℝ) (a : Vec3) :
    stationaryShear s (stationaryShearFlow s t a) = stationaryShear s a := by
  simp [stationaryShear, stationaryShearFlow_second]

/-- The explicit trajectory solves the particle equation at every real time:
`∂ₜX₀(t, a) = U₀(X₀(t, a))`. -/
theorem hasDerivAt_stationaryShearFlow (s t : ℝ) (a : Vec3) :
    HasDerivAt (fun r => stationaryShearFlow s r a) (stationaryShear s (stationaryShearFlow s t a)) t := by
  rw [stationaryShear_on_flow]
  simpa only [id_eq, one_smul, stationaryShearFlow] using
    (((hasDerivAt_id t).smul_const (stationaryShear s a)).const_add a)

/-- The flow map at the time `-t` inverts the flow map at the time `t`: `X₀(-t, X₀(t, a)) = a`. -/
theorem stationaryShearFlow_inverse (s t : ℝ) (a : Vec3) :
    stationaryShearFlow s (-t) (stationaryShearFlow s t a) = a := by
  unfold stationaryShearFlow at ⊢
  rw [show stationaryShear s (a + t • stationaryShear s a) = stationaryShear s a from
    stationaryShear_on_flow s t a, neg_smul]
  abel

/-- The Jacobian of the flow of the shear: `DₐX₀(t, a) = Id + t cos(2π a₁) B_s`, for all real
`s` and `t` and all labels `a`. This is the first formula of (6.2); with the inverse `X₀(-t, ·)`
it gives the second. The wave vector of the first wave and the bounds for the deformation of
the first parent come from it. It is the derivative of `a ↦ a + t U₀(a)`. -/
theorem hasFDerivAt_stationaryShearFlow (s t : ℝ) (a : Vec3) :
    HasFDerivAt (stationaryShearFlow s t)
      (ContinuousLinearMap.id ℝ Vec3 +
        (t * Real.cos (2 * Real.pi * a 1)) • stationaryShearGradient s) a := by
  change HasFDerivAt (fun x => x + t • stationaryShear s x) _ a
  simpa only [Pi.add_def, Pi.smul_def, id_eq, smul_smul] using
    (hasFDerivAt_id a).add ((hasFDerivAt_stationaryShear s a).const_smul t)

/-- The gradient of the shear at the origin is `B_s`. -/
theorem stationaryShearGradient_origin (s : ℝ) :
    fderiv ℝ (stationaryShear s) 0 = stationaryShearGradient s := by
  rw [(hasFDerivAt_stationaryShear s 0).fderiv]
  simp

/-- The origin is a fixed particle of the shear: `X₀(t, 0) = 0`. -/
theorem stationaryShearFlow_origin (s t : ℝ) : stationaryShearFlow s t 0 = 0 := by
  simp [stationaryShearFlow, stationaryShear]

/-- The two entries of `B_s` that drive the amplification: `(B_s e₁)·e₀ = 2π` and
`(B_s e₁)·e₂ = 2π s`. These are the couplings (6.4) of the paper, `ν = 2π` and `η = 2π s`, in the
coordinate frame `(e₀, e₁, e₂)` of Lean. Their ratio `s` is the first of the small ratios of the
construction. `FirstWaveOrigin.initial_couplings` identifies the coordinate frame with the frame
of the first wave at time zero. The proof is the computation `B_s e₁ = 2π (e₀ + s e₂)`. -/
theorem stationaryShearGradient_couplings (s : ℝ) :
    (stationaryShearGradient s (EuclideanSpace.single 1 1)) 0 = 2 * Real.pi ∧
    (stationaryShearGradient s (EuclideanSpace.single 1 1)) 2 = 2 * Real.pi * s := by
  simp [stationaryShearGradient, seedDirection]

private theorem norm_seedDirection_le {s : ℝ} (hs : |s| ≤ 1) : ‖seedDirection s‖ ≤ 2 := by
  unfold seedDirection
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, EuclideanSpace.single, PiLp.norm_single, abs_one,
    mul_one]
  linarith

/-- For `|s| ≤ 1` the shear is at most `2` in norm at every point. -/
theorem norm_stationaryShear_le {s : ℝ} (hs : |s| ≤ 1) (x : Vec3) : ‖stationaryShear s x‖ ≤ 2 := by
  rw [stationaryShear, norm_smul, Real.norm_eq_abs]
  calc
    _ ≤ 1 * ‖seedDirection s‖ :=
      mul_le_mul_of_nonneg_right (abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩)
        (norm_nonneg _)
    _ ≤ 2 := by simpa only [one_mul] using norm_seedDirection_le hs

/-- For `|s| ≤ 1` the operator norm of `B_s` is at most `4π`. This is the bound `|B_s| ≤ 4π` of
§6.1 of the paper. It turns the hypothesis `T |B_s| ≤ 1/8` of Lemma 6.1 into a condition on `T`,
and it bounds the Jacobians of the flow by `1 + 4π` on `[0, 1]`. The proof: `B_s` is `2π` times a
map of rank one whose two vectors have the lengths `1` and at most `2`. -/
theorem norm_stationaryShearGradient_le {s : ℝ} (hs : |s| ≤ 1) :
    ‖stationaryShearGradient s‖ ≤ 4 * Real.pi := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have hcov : ‖seedCovector‖ = 1 := by
    rw [seedCovector, innerSL_apply_norm]
    simp only [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, abs_one]
  rw [stationaryShearGradient, norm_smul, Real.norm_eq_abs, abs_of_pos hπ, norm_smulRight_apply,
    hcov, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left (norm_seedDirection_le hs) hπ.le]

end
end TorusEuler
