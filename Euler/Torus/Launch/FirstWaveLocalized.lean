/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/FirstWaveLocalized.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Launch.BaseParentData
public import Euler.Torus.Launch.FirstWaveInitialization
public import Euler.Torus.Limit.TerminalIntegrals
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The first wave at every label: the seed over the stationary shear in closed form

The seed of the first wave has a closed form at every label `a` of the stationary shear:
`𝐚 = c (z e₀ + e₁)/(1 + z²) - s c arctan(z) e₂` with the accumulated shear `z = 2π t cos(2π a₁)`.
`TorusEuler.hasDerivAt_firstWaveSmoothSeed` shows that this seed, `firstWaveSmoothSeed`, solves the
amplitude equation at every label when `freq ≠ 0`.
`TorusEuler.FirstWaveOrigin.amplitude_eq_smoothSeed` identifies it at the label zero with the
amplitude of a first wave at the origin on `[0, T]`, and
`Euler.Torus.Launch.FirstWaveHierarchyInput` builds the leading profiles from it.

## Motivation

What is the seed of the first wave away from the origin? In Subsection 3.1 of the paper the seed
solves the amplitude equation (3.2) along the path of every particle of the parent, and by (5.4)
it starts at each label from the projection of the vector at the origin onto the plane
perpendicular to the wave vector. For the first wave over the stationary shear (Subsection 6.1)
the wave vector at time zero is the same at every label, so the projection changes nothing and
the seed starts from the same vector everywhere. This module solves the equation in closed form
at every label. It proves that the solution is smooth in time and label together, perpendicular
to the wave vector and even in the label, and that at the origin it is the normalized seed of
Lemma 6.1. The leading oscillation `A₁ = g 𝐚 F_h` of the first wave is defined with it.

## The idea

Lean numbers the coordinates from zero. Along the path of the particle with label `a` the
gradient of the shear is the constant matrix `ξ (e₀ + s e₂) ⊗ e₁`, with the shear rate
`ξ = 2π cos(2π a₁)`. Put `z = t ξ`, the shear accumulated up to the time `t`. The wave vector is
`κ = λ (e₀ - z e₁)`, of length `λ √(1 + z²)`: the shear tilts it from `e₀` towards `-e₁`. The
seed is

  `𝐚 = c (z e₀ + e₁) / (1 + z²) - s c arctan(z) e₂`,

where `c` is its size at time zero. Differentiating in `z` shows that it solves
`𝐚' = -M 𝐚 + 2 κ (κ·M𝐚) / |κ|²`, and `κ·𝐚 = 0` is read off the formula. Since `1 + z²` does not
vanish, the formula is smooth, also at the labels where the shear rate is zero. It depends on
the label through `cos(2π a₁)` only, so the seed is even and periodic in the label. At the
origin, uniqueness for linear equations identifies it with the seed of the record
`FirstWaveOrigin`, with `c` the scale of that record. Two facts about symmetry are proved here
for use with every wave: the periodic extension of a function on the label cell keeps a
reflection symmetry when the function vanishes on the walls of the cell, and the primitive of
mean zero of the odd profile `F_h` is even.

## Main results

* **definition** `TorusEuler.firstWaveSmoothSeed`: the seed above, with
  `z = firstWaveSweep t a = 2π t cos(2π a₁)`.
* **family** `TorusEuler.hasDerivAt_firstWaveSmoothSeed`: for all real `s`, `c`, `t`, every
  label and every `freq ≠ 0`, the seed solves the amplitude equation at that label, with the
  gradient `cos(2π a₁) B_s` and the wave vector of the first wave.
* **family** `TorusEuler.inner_firstWaveTransportedCovector_smoothSeed` and
  `TorusEuler.contDiff_firstWaveSmoothSeed`: the seed is perpendicular to the wave vector at
  every time and label, and it is smooth in time and label together.
* **family** `TorusEuler.firstWaveTransportedCovector_eq` and
  `TorusEuler.norm_sq_firstWaveTransportedCovector`: the wave vector is `freq (e₀ - z e₁)` and
  its squared length is `freq² (1 + z²)`.
* **family** `TorusEuler.FirstWaveOrigin.amplitude_eq_smoothSeed`: for `T ≥ 0` and `freq ≠ 0`
  the amplitude of a first wave at the origin equals the seed above at the label zero, with `c`
  the scale of the record, on `[0, T]`.
* **definition** `TorusEuler.firstWaveLeadingProfile`: the leading oscillation
  `g(a) F_h(φ) 𝐚(t, a)` of the first wave on the label cell.
* **lemma** `TorusEuler.periodizeCentered_neg_equivariant`: if `f(-a) = L(f(a))` with
  `L(0) = 0`, and `f` vanishes at the labels with a coordinate equal to `-1/2`, then the periodic
  extension of `f` from the cell satisfies the same identity.
* **lemma** `TorusEuler.even_wavePressurePrimitive`: for `0 < h ≤ 1` the primitive of mean zero
  `P_h` of the profile is an even function.

## Relations

The wave vector `firstWaveTransportedCovector`, the record `FirstWaveOrigin` and
`FirstWaveOrigin.covector_eq_transported` are in `Euler.Torus.Launch.FirstWaveInitialization`,
the matrix `B_s` in `Euler.Torus.Launch.StationaryShear`, and uniqueness is
`linearODE_unique_of_mem` (`Euler.Torus.Affine.LinearFlow`). The periodic extension is
`periodizeCentered` (`Euler.Torus.Flow.WaveDivergence`), and the profile and its primitive are
`waveProfile` and `wavePressurePrimitive` (`Euler.Torus.Phase.WaveProfile`).

`Euler.Torus.Launch.FirstWaveHierarchyInput` builds the leading profiles of the first wave from
the seed and proves the leading equation with `hasDerivAt_firstWaveSmoothSeed`.
`Euler.Torus.Launch.FirstWaveDerivativeBudgets` and
`Euler.Torus.Launch.FirstWavePrimaryPressureBound` bound them, using the closed form.
`periodizeCentered_neg_equivariant` is used in `Euler.Torus.Amplification.LocalizedSeedRegularity`
for the profiles of every wave.

## What stays open

The module contains no estimate, and it does not build the divergence correction (3.5) of the
first wave: the expansion of the folder `Hierarchy` builds it from the leading profile. The
closed form is special to the shear. The paper does not write it; it says only that the seed
equation is solved at each label. For a wave after the first the seed over a general parent is
the record `LocalizedAmplitude.SeedOn`.
-/

@[expose] public section

open Filter Set ContinuousLinearMap
open scoped ContDiff InnerProductSpace

namespace TorusEuler

noncomputable section

private theorem firstAxisSimp :
    coordinateDirection 0 0 = 1 ∧ coordinateDirection 0 1 = 0 ∧ coordinateDirection 0 2 = 0 := by
  norm_num [coordinateDirection_apply, show (1 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 0 by decide]

private theorem secondAxisSimp :
    coordinateDirection 1 0 = 0 ∧ coordinateDirection 1 1 = 1 ∧ coordinateDirection 1 2 = 0 := by
  norm_num [coordinateDirection_apply, show (0 : Fin 3) ≠ 1 by decide,
    show (2 : Fin 3) ≠ 1 by decide]

private theorem thirdAxisSimp :
    coordinateDirection 2 0 = 0 ∧ coordinateDirection 2 1 = 0 ∧ coordinateDirection 2 2 = 1 := by
  norm_num [coordinateDirection_apply, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide]

/-- The scalar shear rate seen by the particle with label `a`. -/
def firstWaveShearRate (a : Vec3) : ℝ := 2 * Real.pi * Real.cos (2 * Real.pi * a 1)

/-- The amount of shear accumulated along a stationary-shear trajectory. -/
def firstWaveSweep (t : ℝ) (a : Vec3) : ℝ := t * firstWaveShearRate a

/-- The seed of the first wave as a function of the accumulated shear `z`:
`c (z e₀ + e₁) / (1 + z²) - s c arctan(z) e₂`. -/
def firstWaveSeedAtSweep (s c z : ℝ) : Vec3 :=
  (c * z / (1 + z ^ 2)) • coordinateDirection 0 +
    (c / (1 + z ^ 2)) • coordinateDirection 1 + (-s * c * Real.arctan z) • coordinateDirection 2

/-- The explicit first-wave amplitude over the stationary shear. The
denominator never vanishes, including on labels of zero local shear. It is
`𝐚(t, a) = c (z e₀ + e₁) / (1 + z²) - s c arctan(z) e₂` with `z = 2π t cos(2π a₁)`, the shear that
the particle with label `a` has accumulated at time `t`; `s` is the parameter of the shear and
`c` the size of the seed at time zero. It is the solution of the seed equation (3.2) at each
label that starts from `c · e₁`, and the leading oscillation of the first wave is built on
it. -/
def firstWaveSmoothSeed (s c t : ℝ) (a : Vec3) : Vec3 :=
  firstWaveSeedAtSweep s c (firstWaveSweep t a)

/-- At time zero the explicit seed is `c · e₁` at every label. -/
theorem firstWaveSmoothSeed_zero (s c : ℝ) (a : Vec3) :
    firstWaveSmoothSeed s c 0 a = c • EuclideanSpace.single 1 1 := by
  simp [firstWaveSmoothSeed, firstWaveSeedAtSweep, firstWaveSweep, coordinateDirection]

/-- The accumulated shear `2π t cos(2π a₁)` is smooth in time and label together. -/
theorem contDiff_firstWaveSweep : ContDiff ℝ ∞ (fun p : ℝ × Vec3 => firstWaveSweep p.1 p.2) := by
  have hproj : ContDiff ℝ ∞ (fun p : ℝ × Vec3 => p.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp contDiff_snd
  unfold firstWaveSweep firstWaveShearRate
  fun_prop

/-- The explicit seed is smooth in time and label together, for every shear parameter `s` and
every scale `c`. The leading profiles of the first wave inherit their smoothness from this. The
proof: the seed is a smooth function of the accumulated shear `z`, because `1 + z²` does not
vanish, and `z` is smooth in time and label. -/
theorem contDiff_firstWaveSmoothSeed (s c : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (firstWaveSmoothSeed s c)) := by
  change ContDiff ℝ ∞ (fun p : ℝ × Vec3 =>
    firstWaveSeedAtSweep s c (firstWaveSweep p.1 p.2))
  have hSeed : ContDiff ℝ ∞ (firstWaveSeedAtSweep s c) := by
    unfold firstWaveSeedAtSweep
    have hd : ContDiff ℝ ∞ (fun z : ℝ => 1 + z ^ 2) := by fun_prop
    have hd₀ (z : ℝ) : 1 + z ^ 2 ≠ 0 := by positivity
    have h₀ : ContDiff ℝ ∞ (fun z : ℝ => c * z) := by fun_prop
    have h₁ : ContDiff ℝ ∞ (fun _ : ℝ => c) := contDiff_const
    have h₂ : ContDiff ℝ ∞ (fun z : ℝ => -s * c * Real.arctan z) :=
      contDiff_const.mul Real.contDiff_arctan
    exact (((h₀.div hd hd₀).smul contDiff_const).add
      ((h₁.div hd hd₀).smul contDiff_const)).add (h₂.smul contDiff_const)
  exact hSeed.comp contDiff_firstWaveSweep

private theorem firstWaveSeedAtSweep_components (s c z : ℝ) :
    firstWaveSeedAtSweep s c z 0 = c * z / (1 + z ^ 2) ∧
      firstWaveSeedAtSweep s c z 1 = c / (1 + z ^ 2) ∧
      firstWaveSeedAtSweep s c z 2 = -s * c * Real.arctan z := by
  simp only [firstWaveSeedAtSweep, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    firstAxisSimp.1, firstAxisSimp.2.1, firstAxisSimp.2.2, secondAxisSimp.1,
    secondAxisSimp.2.1, secondAxisSimp.2.2, thirdAxisSimp.1, thirdAxisSimp.2.1,
    thirdAxisSimp.2.2, mul_zero, mul_one, add_zero, zero_add, and_self]

private theorem hasDerivAt_firstWaveSeedAtSweep (s c z : ℝ) :
    HasDerivAt (firstWaveSeedAtSweep s c)
      ((c * (1 - z ^ 2) / (1 + z ^ 2) ^ 2) • coordinateDirection 0 +
        (-2 * z * c / (1 + z ^ 2) ^ 2) • coordinateDirection 1 +
        (-s * c / (1 + z ^ 2)) • coordinateDirection 2) z := by
  have hz := hasDerivAt_id z
  have hd : HasDerivAt (fun u : ℝ => 1 + u ^ 2) (2 * z) z := by
    have hp : (id ^ 2 : ℝ → ℝ) = (fun u : ℝ => u ^ 2) := rfl
    simpa only [hp, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
      (hz.pow 2).const_add 1
  have h₀ : HasDerivAt (fun u : ℝ => c * u / (1 + u ^ 2))
      (c * (1 - z ^ 2) / (1 + z ^ 2) ^ 2) z := by
    refine ((hz.const_mul c).div hd (by positivity)).congr_deriv ?_
    simp only [id_eq, mul_one]
    ring
  have h₁ : HasDerivAt (fun u : ℝ => c / (1 + u ^ 2))
      (-2 * z * c / (1 + z ^ 2) ^ 2) z := by
    refine ((hasDerivAt_const z c).div hd (by positivity)).congr_deriv ?_
    simp only [zero_mul, zero_sub]
    ring
  have h₂ : HasDerivAt (fun u : ℝ => -s * c * Real.arctan u)
      (-s * c / (1 + z ^ 2)) z := by
    simpa only [mul_one_div] using (Real.hasDerivAt_arctan z).const_mul (-s * c)
  exact ((h₀.smul_const (coordinateDirection 0)).add (h₁.smul_const (coordinateDirection 1))).add
    (h₂.smul_const (coordinateDirection 2))

/-- The matrix `B_s` applied to a vector: `B_s v = 2π v₁ (e₀ + s e₂)`. -/
theorem stationaryShearGradient_apply (s : ℝ) (v : Vec3) :
    stationaryShearGradient s v =
      (2 * Real.pi * v 1) • (coordinateDirection 0 + s • coordinateDirection 2) := by
  change (2 * Real.pi : ℝ) •
    (⟪coordinateDirection 1, v⟫_ℝ • (coordinateDirection 0 + s • coordinateDirection 2)) = _
  rw [show ⟪coordinateDirection 1, v⟫_ℝ = v 1 by
    simp [coordinateDirection, EuclideanSpace.inner_single_left], smul_smul]

/-- The transpose of `B_s` sends `c · e₀` to `2π c · e₁`. -/
theorem stationaryShearGradient_adjoint_firstAxis (s c : ℝ) :
    (stationaryShearGradient s).adjoint (c • coordinateDirection 0) =
      (2 * Real.pi * c) • coordinateDirection 1 := by
  apply ext_inner_left ℝ
  intro v
  rw [adjoint_inner_right, stationaryShearGradient_apply]
  have h00 : ⟪coordinateDirection 0, coordinateDirection 0⟫_ℝ = 1 := by
    simp [coordinateDirection]
  have h20 : ⟪coordinateDirection 2, coordinateDirection 0⟫_ℝ = 0 := by
    norm_num [coordinateDirection, EuclideanSpace.inner_single_left, PiLp.single_apply]
  have hv : ⟪v, coordinateDirection 1⟫_ℝ = v 1 := by
    calc
      ⟪v, coordinateDirection 1⟫_ℝ = ⟪coordinateDirection 1, v⟫_ℝ := real_inner_comm _ _
      _ = v 1 := by simp [coordinateDirection, EuclideanSpace.inner_single_left]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left,
    h00, h20, hv, mul_one, mul_zero, add_zero]
  ring

/-- The wave vector of the first wave in closed form: `κ(t, a) = freq (e₀ - z e₁)`, with the
accumulated shear `z = firstWaveSweep t a`. The shear tilts the wave vector from `e₀` towards
`-e₁`. The seed and the pressure coefficient of the first wave are computed from this formula.
It follows from the definition of `κ` and from the value of the transpose of `B_s` on `e₀`. -/
theorem firstWaveTransportedCovector_eq (s freq t : ℝ) (a : Vec3) :
    firstWaveTransportedCovector s freq t a =
      freq • coordinateDirection 0 + (-(freq * firstWaveSweep t a)) • coordinateDirection 1 := by
  let k₀ : Vec3 := freq • coordinateDirection 0
  let γ : ℝ := t * Real.cos (2 * Real.pi * a 1)
  change (ContinuousLinearMap.id ℝ Vec3 - γ • stationaryShearGradient s).adjoint k₀ = _
  have h : (ContinuousLinearMap.id ℝ Vec3 - γ • stationaryShearGradient s).adjoint k₀ =
      k₀ - γ • (stationaryShearGradient s).adjoint k₀ := by
    simp only [map_sub, map_smul, sub_apply, smul_apply, adjoint_id, id_apply]
  rw [h]
  change freq • coordinateDirection 0 -
    γ • (stationaryShearGradient s).adjoint (freq • coordinateDirection 0) = _
  rw [stationaryShearGradient_adjoint_firstAxis, sub_eq_add_neg, smul_smul, ← neg_smul]
  rw [show γ * (2 * Real.pi * freq) = freq * firstWaveSweep t a by
    dsimp [γ, firstWaveSweep, firstWaveShearRate]
    ring]

/-- The inner product of the wave vector of the first wave with a vector `v` is
`freq v₀ - freq z v₁`, with `z = firstWaveSweep t a`. -/
theorem inner_firstWaveTransportedCovector (s freq t : ℝ) (a v : Vec3) :
    ⟪firstWaveTransportedCovector s freq t a, v⟫_ℝ =
      freq * v 0 - freq * firstWaveSweep t a * v 1 := by
  rw [firstWaveTransportedCovector_eq]
  simp only [inner_add_left, real_inner_smul_left, coordinateDirection,
    EuclideanSpace.inner_single_left, map_one, one_mul]
  ring

/-- The squared length of the wave vector of the first wave is `freq² (1 + z²)`, with
`z = firstWaveSweep t a`. So the wave vector does not vanish when `freq ≠ 0`, and its length
grows with the accumulated shear. The pressure coefficient of the first wave is computed with
this formula. It follows from `firstWaveTransportedCovector_eq`. -/
theorem norm_sq_firstWaveTransportedCovector (s freq t : ℝ) (a : Vec3) :
    ‖firstWaveTransportedCovector s freq t a‖ ^ 2 = freq ^ 2 * (1 + firstWaveSweep t a ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, inner_firstWaveTransportedCovector,
    firstWaveTransportedCovector_eq]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, coordinateDirection, PiLp.single_apply,
    show (0 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide,
    ite_false, ite_true, mul_one, mul_zero, zero_add, add_zero]
  ring

/-- The wave vector of the first wave is smooth in time and label together. -/
theorem contDiff_firstWaveTransportedCovector (s freq : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (firstWaveTransportedCovector s freq)) := by
  change ContDiff ℝ ∞ (fun p : ℝ × Vec3 => firstWaveTransportedCovector s freq p.1 p.2)
  simp only [firstWaveTransportedCovector_eq]
  have h : ContDiff ℝ ∞ (fun p : ℝ × Vec3 => -(freq * firstWaveSweep p.1 p.2)) :=
    (contDiff_const.mul contDiff_firstWaveSweep).neg
  exact contDiff_const.add (h.smul_const (coordinateDirection 1))

/-- The explicit label-dependent seed satisfies the affine amplitude equation at
every time. Its strain is the actual stationary-shear gradient along the label. For all real
`s`, `c`, `t`, every label `a` and every `freq ≠ 0`, the derivative of `u ↦ 𝐚(u, a)` at `t` is
`-M 𝐚 + 2 κ (κ·M𝐚) / |κ|²` with `M = cos(2π a₁) B_s` and `κ` the wave vector of the first wave at
`(t, a)`. This is the seed equation (3.2) of the paper along the path of the particle `a`; the
leading equation of the first wave follows from it. The proof differentiates the closed form in
the accumulated shear and compares the three components. -/
theorem hasDerivAt_firstWaveSmoothSeed (s c freq t : ℝ) (a : Vec3) (hf : freq ≠ 0) :
    HasDerivAt (fun u => firstWaveSmoothSeed s c u a)
      (affineWaveAmplitudeOperator
        (Real.cos (2 * Real.pi * a 1) • stationaryShearGradient s)
        (firstWaveTransportedCovector s freq t a) (firstWaveSmoothSeed s c t a)) t := by
  let B := Real.cos (2 * Real.pi * a 1) • stationaryShearGradient s
  let z := firstWaveSweep t a
  let ξ := firstWaveShearRate a
  let k := firstWaveTransportedCovector s freq t a
  let u := firstWaveSmoothSeed s c t a
  -- the accumulated shear `z` has the derivative `ξ` in time
  have hw : HasDerivAt (fun v => firstWaveSweep v a) ξ t := by
    simpa only [firstWaveSweep, ξ, id_eq, one_mul] using
      (hasDerivAt_id t).mul_const ξ
  -- the three ingredients of the right side: `B u`, `κ·B u` and `‖κ‖²`
  have hdu : B u =
      (ξ * (c / (1 + z ^ 2))) • (coordinateDirection 0 + s • coordinateDirection 2) := by
    dsimp only [B]
    rw [smul_apply, stationaryShearGradient_apply, smul_smul]
    change (Real.cos (2 * Real.pi * a 1) * (2 * Real.pi * firstWaveSeedAtSweep s c z 1)) •
      (coordinateDirection 0 + s • coordinateDirection 2) = _
    rw [(firstWaveSeedAtSweep_components s c z).2.1]
    congr 1
    dsimp only [ξ, firstWaveShearRate]
    ring
  have hdot : ⟪k, B u⟫_ℝ = freq * (ξ * (c / (1 + z ^ 2))) := by
    rw [hdu, show k = firstWaveTransportedCovector s freq t a by rfl,
      inner_firstWaveTransportedCovector]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, firstAxisSimp.1,
      firstAxisSimp.2.1, thirdAxisSimp.1, thirdAxisSimp.2.1, mul_zero, mul_one,
      add_zero, sub_zero]
  have hn : ‖k‖ ^ 2 = freq ^ 2 * (1 + z ^ 2) :=
    norm_sq_firstWaveTransportedCovector s freq t a
  have hk : k = freq • coordinateDirection 0 + (-(freq * z)) • coordinateDirection 1 :=
    firstWaveTransportedCovector_eq s freq t a
  -- chain rule in `z`, then compare the two sides component by component
  change HasDerivAt (fun v => firstWaveSeedAtSweep s c (firstWaveSweep v a))
    (affineWaveAmplitudeOperator B k u) t
  refine ((hasDerivAt_firstWaveSeedAtSweep s c z).scomp t hw).congr_deriv ?_
  rw [affineWaveAmplitudeOperator_apply, hdot, hn, hdu, hk]
  have hd : 1 + z ^ 2 ≠ 0 := by positivity
  apply PiLp.ext
  intro i
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
    coordinateDirection_apply]
  fin_cases i <;> simp (config := { decide := true }) <;> field_simp [hf, hd]
  ring

/-- For `freq ≠ 0` the wave vector of the first wave vanishes at no time and at no label. -/
theorem firstWaveTransportedCovector_ne_zero (s freq t : ℝ) (a : Vec3) (hf : freq ≠ 0) :
    firstWaveTransportedCovector s freq t a ≠ 0 := by
  intro hk
  have hn := norm_sq_firstWaveTransportedCovector s freq t a
  rw [hk, norm_zero, zero_pow (by decide)] at hn
  exact (mul_ne_zero (pow_ne_zero 2 hf) (by positivity)) hn.symm

/-- The explicit seed is perpendicular to the wave vector at every time and every label:
`κ(t, a)·𝐚(t, a) = 0`, for all values of the parameters. So the leading oscillation of the first
wave is perpendicular to `κ`, as the expansion requires of an oscillatory level. The proof: the
components of the seed along `e₀` and `e₁` are in the ratio `z : 1`, and `κ` is a multiple of
`e₀ - z e₁`. -/
theorem inner_firstWaveTransportedCovector_smoothSeed (s c freq t : ℝ) (a : Vec3) :
    ⟪firstWaveTransportedCovector s freq t a, firstWaveSmoothSeed s c t a⟫_ℝ = 0 := by
  rw [inner_firstWaveTransportedCovector]
  unfold firstWaveSmoothSeed
  rw [(firstWaveSeedAtSweep_components s c _).1, (firstWaveSeedAtSweep_components s c _).2.1]
  ring

/-- The jointly smooth seed restricts at the origin to the affine solution
with the manuscript's attained peak normalization: for a first wave at the origin `w` with
`T ≥ 0` and `freq ≠ 0`, `w.amplitude t = firstWaveSmoothSeed s w.scale t 0` for `t ∈ [0, T]`. So
the closed form extends the normalized seed of Lemma 6.1 to all labels, and bounds for the seed
can be stated with its size at the origin. The proof: both sides solve the amplitude equation at
the origin with the value `w.scale · e₁` at time zero, and solutions are unique. -/
theorem FirstWaveOrigin.amplitude_eq_smoothSeed {s T freq : ℝ} (w : FirstWaveOrigin s T freq)
    (hT : 0 ≤ T) (hf : freq ≠ 0) :
    EqOn w.amplitude (fun t => firstWaveSmoothSeed s w.scale t 0) (Icc 0 T) := by
  apply linearODE_unique_of_mem
    (A := fun t => affineWaveAmplitudeOperator (stationaryShearGradient s) (w.covector t))
    ordConnected_Icc (left_mem_Icc.mpr hT)
  · exact continuousOn_affineWaveAmplitudeOperator continuousOn_const
      (HasDerivWithinAt.continuousOn w.covector_equation)
      (fun t ht => (w.transverse t ht).1)
  · exact w.amplitude_equation
  · intro t ht
    rw [w.covector_eq_transported hT ht]
    simpa only [PiLp.zero_apply, mul_zero, Real.cos_zero, one_smul] using
      (hasDerivAt_firstWaveSmoothSeed s w.scale freq t 0 hf).hasDerivWithinAt (s := Icc 0 T)
  · rw [w.amplitude_initial, firstWaveSmoothSeed_zero]

/-- The inverse flow of the shear, `(t, x) ↦ X₀(-t, x)`, is smooth in time and position
together. -/
theorem contDiff_stationaryShearFlow_inverse (s : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × Vec3 => stationaryShearFlow s (-p.1) p.2) := by
  have hx : ContDiff ℝ ∞ (fun p : ℝ × Vec3 => p.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp contDiff_snd
  have hsin : ContDiff ℝ ∞ (fun p : ℝ × Vec3 => Real.sin (2 * Real.pi * p.2 1)) :=
    (contDiff_const.mul hx).sin
  unfold stationaryShearFlow stationaryShear
  exact contDiff_snd.add (contDiff_fst.neg.smul (hsin.smul contDiff_const))

/-- The centered periodic extension preserves reflection symmetries when the
profile vanishes on the walls where the half-open cell breaks reflection symmetry. Let `f` be a
function of the label with `f(-a) = L(f(a))` for a map `L` with `L(0) = 0`, and suppose that `f`
vanishes at every label with a coordinate equal to `-1/2`. Then the periodic extension of `f`
from the cell `[-1/2, 1/2)³` satisfies the same identity at every point. With `L = -Id` or
`L = Id` this is how odd velocities and even pressures keep their parity after localization.
The proof: for a point that is not on a wall, the representative in the cell of the reflected
point is the reflection of the representative; on a wall both values vanish. -/
theorem periodizeCentered_neg_equivariant {F : Type*} [Zero F]
    {f : Vec3 → F} {L : F → F} (hL : L 0 = 0)
    (hf : ∀ a, f (-a) = L (f a))
    (hwall : ∀ a, (∃ i : Fin 3, a i = -(1 / 2 : ℝ)) → f a = 0)
    (x : Vec3) : periodizeCentered f (-x) = L (periodizeCentered f x) := by
  have hneg (i : Fin 3) :
      Int.fract ((-x) i + 1 / 2) = Int.fract (-(x i + 1 / 2)) := by
    calc
      _ = Int.fract (-(x i + 1 / 2) + (1 : ℤ)) := by
        congr 1
        simp [PiLp.neg_apply]
        ring
      _ = _ := Int.fract_add_intCast _ _
  change f (centeredLabel (-x)) = L (f (centeredLabel x))
  by_cases h : ∃ i : Fin 3, Int.fract (x i + 1 / 2) = 0
  · obtain ⟨i, hi⟩ := h
    have hxi : centeredLabel x i = -(1 / 2 : ℝ) := by
      change Int.fract (x i + 1 / 2) - 1 / 2 = _
      rw [hi, zero_sub]
    have hni : centeredLabel (-x) i = -(1 / 2 : ℝ) := by
      change Int.fract ((-x) i + 1 / 2) - 1 / 2 = _
      rw [hneg i, Int.fract_neg_eq_zero.mpr hi, zero_sub]
    rw [hwall _ ⟨i, hxi⟩, hwall _ ⟨i, hni⟩, hL]
  · have heq : centeredLabel (-x) = -centeredLabel x := by
      apply PiLp.ext
      intro i
      change Int.fract ((-x) i + 1 / 2) - 1 / 2 = -(Int.fract (x i + 1 / 2) - 1 / 2)
      rw [hneg i, Int.fract_neg (fun hi => h ⟨i, hi⟩)]
      ring
    rw [heq, hf]

/-- The zero-mean primitive of the odd wave profile is even: for `0 < h ≤ 1` the function `P_h`
(`wavePressurePrimitive h`) satisfies `P_h(-s) = P_h(s)`. The leading pressure `-p_w g P_h` of a
wave is therefore even under the reflection of label and phase, which the parity of the pressure
in the expansion needs. The proof substitutes `s ↦ -s` in the integral of the odd profile. -/
theorem even_wavePressurePrimitive {h : ℝ} (hh : 0 < h) (hle : h ≤ 1) :
    Function.Even (wavePressurePrimitive h) := by
  intro s
  unfold wavePressurePrimitive phasePrimitive phaseOscillation
  have hneg := intervalIntegral.integral_comp_neg (f := waveProfile h) (a := 0) (b := s)
  simp only [odd_waveProfile hh hle _, intervalIntegral.integral_neg, neg_zero] at hneg
  congr 1
  calc
    _ = -(∫ x in -s..0, waveProfile h x) := intervalIntegral.integral_symm _ _
    _ = _ := by rw [← hneg, neg_neg]

/-- The accumulated shear is an even function of the label. -/
theorem even_firstWaveSweep (t : ℝ) : Function.Even (firstWaveSweep t) := by
  intro a
  simp only [firstWaveSweep, firstWaveShearRate, PiLp.neg_apply, mul_neg, Real.cos_neg]

/-- The explicit seed is an even function of the label, at every time. -/
theorem even_firstWaveSmoothSeed (s c t : ℝ) : Function.Even (firstWaveSmoothSeed s c t) := by
  intro a
  simp only [firstWaveSmoothSeed, even_firstWaveSweep t a]

/-- The wave vector of the first wave is an even function of the label, at every time. -/
theorem even_firstWaveTransportedCovector (s freq t : ℝ) :
    Function.Even (firstWaveTransportedCovector s freq t) := by
  intro a
  simp only [firstWaveTransportedCovector_eq, even_firstWaveSweep t a]

/-- The first leading oscillation in label and phase coordinates: `g(a) F_h(φ) 𝐚(t, a)`, with the
envelope `g` of radius `r`, the profile `F_h` of width `h` and the explicit seed of scale `c`
over the shear with parameter `s`. This is `A₁` of (3.3) for the first wave, as a function on
the label cell; `firstWaveHierarchyLeadingVelocity` extends it to all labels. -/
def firstWaveLeadingProfile (s c r h t : ℝ) (a : Vec3) (φ : ℝ) : Vec3 :=
  (radialEnvelope r a * waveProfile h φ) • firstWaveSmoothSeed s c t a

end
end TorusEuler
