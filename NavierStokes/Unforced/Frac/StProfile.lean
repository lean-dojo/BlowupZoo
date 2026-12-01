/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StRealize
public import NavierStokes.Unforced.Frac.ScaledStatements
public import PDE.Analysis.Complex.Definitions

/-!
# Statements for the step from a rotating fractional profile to an orbit

## Motivation

The hypothesis of the fractional chain is a steady profile in a frame that rotates about an
axis. The transfer theorem needs an orbit of the flow in self-similar variables. How does the
profile become one? This module defines the objects of that step and states its lemmas as
propositions. It serves the analogue with fractional dissipation of the step "a profile gives
an orbit" (question `unforced`); the cell layer of the unforced equations also reaches it.

## The idea

A rotating profile `(U, P)` with rate `a` and viscosity `ν` solves
`(1 - 1/(2α)) U + (1/(2α)) (y·∇)U + a ((e₃×y)·∇U - e₃×U) + ν (-Δ)^α U + (U·∇)U + ∇P = 0`,
with decay of all derivatives. In the fixed frame the profile turns: `rotatingSlice a U s` is
`U` turned by the angle `-a s` about the third axis. With `μ = (1-t)⁻¹` the field
`selfSimilarField α a U s₀ t` is `μ^(1 - 1/(2α)) W(μ^(1/(2α)) x)`, where `W` is the slice at
`s₀ - log(1-t)`. The propositions follow the plan of the folder `Profile`: this field is a
classical solution for `t < 1`, so a weak one, so a mild one in `Freq.X`, and a change of
variables gives the flow identity of an orbit. The slices only turn, so the curve of slices
is periodic up to a rotation for every period `P' > 0`. A rescaling brings the viscosity to
one. The last proposition is the conclusion of the transfer theorem for this orbit.

## Main results

Apart from the basic lemmas of its last section, the module has only definitions: one structure,
five objects and twelve propositions.

* **definition** `Breakdown.IsRotatingProfile`: the hypothesis for given `α`, `a`, `ν`, `U`,
  `P`: `ν > 0`; `U`, `P` and `(-Δ)^α U` smooth; the profile equation; `div U = 0`; `U` not
  identically zero; and for every `j` the bounds `|∇ʲU| ≤ C (1+|y|)^(-(2α-1+j))` and
  `|∇ʲ⁺¹P|`, `|∇ʲ (-Δ)^α U| ≤ C (1+|y|)^(-(4α-1+j))`.
* **definition** `Breakdown.axialRotation`: the rotation by the angle `θ` about the third
  axis, as a linear isometry. It is defined by choice, with the identity as default;
  `Breakdown.AxialRotationSpec` says that it has the formula, the group law, continuity in
  `θ` and the derivative `e₃ × (rotated point)`.
* **definition** `Breakdown.rotatingSlice`, `Breakdown.selfSimilarField`,
  `Breakdown.selfSimilarPressure`: the turned profile, and the field and the pressure in the
  variables `(t, x)` with final time one.
* **definition** `Breakdown.UnitViscosity`: for `1 < α < 5/4`, if `(U, P)` is a profile with
  viscosity `ν`, then `ν^(-1/(2α)) U(ν^(1/(2α)) y)` and `ν^(-1/α) P(ν^(1/(2α)) y)` form a
  profile with viscosity one and the same rate.
* **definition** `Breakdown.SelfSimilarMomentum`, `Breakdown.SelfSimilarWeak`: for a profile
  with viscosity one and `1 < α < 5/4`: at every point and every `t < 1` the field solves
  `∂ₜu = -(-Δ)^α u - (u·∇)u - ∇p`; and it is a weak solution on `[0, T]` for `0 < T < 1`
  (`Freq.FracIsWeakSolution`).
* **definition** `Breakdown.ScaledFlowOfMild`: in every scaled framework, if `u` is mild on
  `[0, 1 - e^(-(s-s₀))]` and `u(r) = D((1-r)⁻¹) w(s₀ - log(1-r))` there, then
  `w(s) = S(s-s₀) w(s₀) + ∫ Ks(s-σ)(w(σ), w(σ)) dσ` over `[s₀, s]`.
* **definition** `Breakdown.FracProfileOrbit`: for `1 < α < 5/4`, a profile with viscosity
  one, and a scaled framework on `Freq.X` with exponent `dilExponent α` whose operators are
  the fractional heat flow, bilinear term and dilation: for every `P' > 0` the curve
  `s ↦ embedX (rotatingSlice a U s)` is an orbit of period `P'` for the rotation by `-a P'`.
* **definition** `Breakdown.FracMildBlowup`: for `1 < α < 5/4`, if a rotating profile
  exists, there are a profile `(U, P)` with viscosity one and such a framework, and for
  every `ε > 0` a test field `φ` and a mild solution `u` on `[0, 1)` with `u(0) = embedX φ`,
  `‖u(0) - embedX U‖ < ε` and
  `‖D(1-t) u(t) - embedX (rotatingSlice a U (-log(1-t)))‖ ≤ C (1-t)^κ'` for some `κ' > 0`.
* and 6 further definitions and propositions: the formula of the rotation, the equivalence
  of the structure with the hypothesis `RotatingFractionalProfileExists`, decay and
  continuity of the slices, a Lipschitz bound in time, and joint continuity of the dilation.
* **general lemma** `Breakdown.axialFormula_norm`, `Breakdown.axialFormula_map_smul`,
  `Breakdown.turn_comm`, `Breakdown.rot_zero`, `Breakdown.rotatingSlice_zero`, in the last section
  of the file: basic facts that several modules use. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.Frac.StRealize` (the operators on `Freq.X`, weak
solutions) and `NavierStokes.Unforced.Frac.ScaledStatements`. The propositions are proved in
`NavierStokes.Unforced.Frac.PAxial`, `NavierStokes.Unforced.Frac.PProfileIff`,
`NavierStokes.Unforced.Frac.PUnitViscosity`, `NavierStokes.Unforced.Frac.PSlice`,
`NavierStokes.Unforced.Frac.PMomentum`, `NavierStokes.Unforced.Frac.PTimeBound`,
`NavierStokes.Unforced.Frac.PWeak`, `NavierStokes.Unforced.Frac.PFlow`,
`NavierStokes.Unforced.Frac.POrbit` and `NavierStokes.Unforced.Frac.PBlowup`.
`NavierStokes.Unforced.Frac.SpaceUnitBreakdown` and `NavierStokes.Unforced.Frac.TorusAssembly`
use the orbit; the torus modules use `Breakdown.rotatingSlice` and the structure.

## What stays open

Apart from the basic lemmas of the last section, nothing is proved here. Every proposition is about
a given rotating profile. That one exists is the hypothesis
`Breakdown.RotatingFractionalProfileExists` of the fractional chain, which Lean does not prove. -/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown

def axialRotationFormula (θ : ℝ) (y : Space) : Space :=
  EuclideanSpace.single 0 (Real.cos θ * y 0 - Real.sin θ * y 1) +
    EuclideanSpace.single 1 (Real.sin θ * y 0 + Real.cos θ * y 1) + EuclideanSpace.single 2 (y 2)

open Classical in
def axialRotation (θ : ℝ) : Space ≃ₗᵢ[ℝ] Space :=
  if h : ∃ E : Space ≃ₗᵢ[ℝ] Space, ∀ y, E y = axialRotationFormula θ y then h.choose
  else LinearIsometryEquiv.refl ℝ Space

def AxialRotationSpec : Prop :=
  (∀ θ y, axialRotation θ y = axialRotationFormula θ y) ∧
  axialRotation 0 = LinearIsometryEquiv.refl ℝ Space ∧
  (∀ θ θ' y, axialRotation (θ + θ') y = axialRotation θ (axialRotation θ' y)) ∧
  (∀ θ, (axialRotation θ).symm = axialRotation (-θ)) ∧
  (∀ y, Continuous (fun θ => axialRotation θ y)) ∧
  (∀ θ y, HasDerivAt (fun θ' => axialRotation θ' y) (axialTurn (axialRotation θ y)) θ)

structure IsRotatingProfile (α a ν : ℝ) (U : Space → Space) (P : Space → ℝ) : Prop where
  pos : 0 < ν
  smooth : ContDiff ℝ ∞ U
  smooth_pressure : ContDiff ℝ ∞ P
  smooth_power : ContDiff ℝ ∞ (fractionalPowerAt α U)
  residual : ∀ y, rotatingProfileResidual α a ν U P y = 0
  div : ∀ y, divergenceAt U y = 0
  nonzero : ∃ y, U y ≠ 0
  decay : ∀ j : ℕ, ∃ C : ℝ, ∀ y : Space,
    ‖iteratedFDeriv ℝ j U y‖ ≤ C * (1 + ‖y‖) ^ (-(2 * α - 1 + j)) ∧
    ‖iteratedFDeriv ℝ (j + 1) P y‖ ≤ C * (1 + ‖y‖) ^ (-(4 * α - 1 + j)) ∧
    ‖iteratedFDeriv ℝ j (fractionalPowerAt α U) y‖ ≤ C * (1 + ‖y‖) ^ (-(4 * α - 1 + j))

def ProfileExistsIff : Prop :=
  ∀ α : ℝ, RotatingFractionalProfileExists α ↔ ∃ U P a ν, IsRotatingProfile α a ν U P

def UnitViscosity : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a ν : ℝ) (U : Space → Space) (P : Space → ℝ),
    IsRotatingProfile α a ν U P →
    IsRotatingProfile α a 1 (fun y => ν ^ (-(1 / (2 * α))) • U (ν ^ (1 / (2 * α)) • y))
      (fun y => ν ^ (-(1 / α)) * P (ν ^ (1 / (2 * α)) • y))

def rotatingSlice (a : ℝ) (U : Space → Space) (s : ℝ) : Space → Space :=
  pushForward (axialRotation (-(a * s))) U

def selfSimilarField (α a : ℝ) (U : Space → Space) (s₀ t : ℝ) : Space → Space :=
  scaleField α ((1 - t)⁻¹) (rotatingSlice a U (s₀ - Real.log (1 - t)))

def selfSimilarPressure (α a : ℝ) (P : Space → ℝ) (s₀ t : ℝ) : Space → ℝ :=
  fun x => ((1 - t)⁻¹) ^ (2 - 1 / α) *
    P (axialRotation (a * (s₀ - Real.log (1 - t))) (((1 - t)⁻¹) ^ (1 / (2 * α)) • x))

def RotatingSliceDecay : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (U : Space → Space) (P : Space → ℝ),
    IsRotatingProfile α a 1 U P → ∀ s, IsDecayField (rotatingSlice a U s) ∧
      ∀ j ≤ 3, ∃ C : ℝ, ∀ y, ‖iteratedFDeriv ℝ j (rotatingSlice a U s) y‖ ≤ C

def RotatingSliceContinuous : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (U : Space → Space) (P : Space → ℝ),
    IsRotatingProfile α a 1 U P → Continuous (fun s => Freq.embedX (rotatingSlice a U s))

def SelfSimilarMomentum : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (U : Space → Space) (P : Space → ℝ),
    IsRotatingProfile α a 1 U P → ∀ s₀ t : ℝ, t < 1 → ∀ x : Space,
      HasDerivAt (fun τ => selfSimilarField α a U s₀ τ x)
        (-fractionalPowerAt α (selfSimilarField α a U s₀ t) x
          - advectionAt (selfSimilarField α a U s₀ t) x
          - gradientAt (selfSimilarPressure α a P s₀ t) x) t

def SelfSimilarTimeBound : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (U : Space → Space) (P : Space → ℝ),
    IsRotatingProfile α a 1 U P → ∀ s₀ T : ℝ, T < 1 → ∃ K : ℝ,
      ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, ∀ x : Space,
        ‖selfSimilarField α a U s₀ t x - selfSimilarField α a U s₀ t' x‖ ≤
          K * |t - t'| * (1 + ‖x‖) ^ (-(4 * α - 1))

def SelfSimilarWeak : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (U : Space → Space) (P : Space → ℝ),
    IsRotatingProfile α a 1 U P → ∀ s₀ T : ℝ, 0 < T → T < 1 →
      Freq.FracIsWeakSolution α (selfSimilarField α a U s₀) 0 T

def ScaledDilateJointContinuous : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] (κ : ℝ)
    (F : ScaledMildFramework X κ), ContinuousOn (fun p : ℝ × X => F.D p.1 p.2) (Ioi 0 ×ˢ univ)

def ScaledFlowOfMild : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] (κ : ℝ)
    (F : ScaledMildFramework X κ) (w u : ℝ → X) (s₀ s : ℝ), s₀ < s →
    F.IsMildOnIcc u 0 (1 - exp (-(s - s₀))) →
    (∀ r ∈ Icc 0 (1 - exp (-(s - s₀))), u r = F.D (1 - r)⁻¹ (w (s₀ - Real.log (1 - r)))) →
      IntervalIntegrable (fun σ => F.Ks (s - σ) (w σ) (w σ)) volume s₀ s ∧
      w s = F.S (s - s₀) (w s₀) + ∫ σ in s₀..s, F.Ks (s - σ) (w σ) (w σ)

def FracProfileOrbit : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (U : Space → Space) (P : Space → ℝ),
    IsRotatingProfile α a 1 U P →
    ∀ F : ScaledMildFramework Freq.X (dilExponent α), F.G = Freq.fracHeatX α →
      F.K = Freq.fracBilinX α → F.D = Freq.fracDilX α → ∀ P' : ℝ, 0 < P' →
      F.IsOrbit (Freq.rotX (axialRotation (-(a * P')))) (fun s => Freq.embedX (rotatingSlice a U s)) P'

def FracMildBlowup : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → RotatingFractionalProfileExists α →
    ∃ (a : ℝ) (U : Space → Space) (P : Space → ℝ), IsRotatingProfile α a 1 U P ∧
    ∃ F : ScaledMildFramework Freq.X (dilExponent α),
      F.G = Freq.fracHeatX α ∧ F.K = Freq.fracBilinX α ∧ F.D = Freq.fracDilX α ∧
      ∀ ε : ℝ, 0 < ε → ∃ (φ : Space → Space) (u : ℝ → Freq.X),
        IsTestField φ ∧ u 0 = Freq.embedX φ ∧ ‖u 0 - Freq.embedX U‖ < ε ∧ F.IsMildOn u 0 1 ∧
        ∃ C κ' : ℝ, 0 < κ' ∧ ∀ t ∈ Ico (0 : ℝ) 1,
          ‖F.D (1 - t) (u t) - Freq.embedX (rotatingSlice a U (-Real.log (1 - t)))‖ ≤
            C * (1 - t) ^ κ'

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown

section

open MeasureTheory Real
open scoped ContDiff ENNReal

/-- The rotation formula about the third axis commutes with scalar multiplication:
`axialRotationFormula θ (c • y) = c • axialRotationFormula θ y` for all real `θ`, `c` and
every `y` in `ℝ³`. -/
theorem axialFormula_map_smul (θ c : ℝ) (y : Space) : axialRotationFormula θ (c • y) = c • axialRotationFormula θ y := by
  ext i
  fin_cases i <;> simp [axialRotationFormula] <;> ring

/-- The rotation formula about the third axis preserves the norm:
`‖axialRotationFormula θ y‖ = ‖y‖` for every real `θ` and every `y` in `ℝ³`. The squares of
the first two coordinates add up to `y 0 ^ 2 + y 1 ^ 2`, because
`Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1`. -/
theorem axialFormula_norm (θ : ℝ) (y : Space) : ‖Breakdown.axialRotationFormula θ y‖ = ‖y‖ := by
  have h0 : Breakdown.axialRotationFormula θ y 0 = Real.cos θ * y 0 - Real.sin θ * y 1 := by simp [Breakdown.axialRotationFormula]
  have h1 : Breakdown.axialRotationFormula θ y 1 = Real.sin θ * y 0 + Real.cos θ * y 1 := by simp [Breakdown.axialRotationFormula]
  have h2 : Breakdown.axialRotationFormula θ y 2 = y 2 := by simp [Breakdown.axialRotationFormula]
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, h0, h1, h2]
  linear_combination (y 0 ^ 2 + y 1 ^ 2) * Real.sin_sq_add_cos_sq θ

/-- At angle zero the rotation formula about the third axis is the identity:
`axialRotationFormula 0 y = y` for every `y` in `ℝ³`. -/
theorem rot_zero (y : Space) : axialRotationFormula 0 y = y := by
  ext i
  fin_cases i <;> simp [axialRotationFormula]

end

open MeasureTheory Set Real in
open scoped ContDiff in
/-- Assuming `AxialRotationSpec`, the map `axialTurn` commutes with the rotations about the third
axis: `axialTurn (axialRotation θ y) = axialRotation θ (axialTurn y)` for every real `θ` and
every `y` in `ℝ³`. Both sides are the derivative at `σ = 0` of
`σ ↦ axialRotation σ (axialRotation θ y)`. -/
theorem turn_comm (hA : AxialRotationSpec) (θ : ℝ) (y : Space) :
    axialTurn (axialRotation θ y) = axialRotation θ (axialTurn y) := by
  have h1 := hA.2.2.2.2.2 0 (axialRotation θ y)
  have hfun : (fun σ => axialRotation σ (axialRotation θ y)) =
      fun σ => axialRotation θ (axialRotation σ y) := by
    funext σ
    rw [← hA.2.2.1, ← hA.2.2.1, add_comm]
  rw [hfun] at h1
  have h2 : HasDerivAt (fun σ => axialRotation θ (axialRotation σ y))
      (axialRotation θ (axialTurn (axialRotation 0 y))) 0 :=
    ((axialRotation θ).toContinuousLinearEquiv : Space →L[ℝ] Space).hasFDerivAt.comp_hasDerivAt 0
      (hA.2.2.2.2.2 0 y)
  have h := h1.unique h2
  rw [hA.2.1] at h
  simpa using h

open MeasureTheory Set Real Filter Topology in
open scoped ENNReal ContDiff in
/-- For every real `a` and every `U : ℝ³ → ℝ³`, the rotating slice at `s = 0` is the profile
itself: `rotatingSlice a U 0 = U`. The rotation `axialRotation 0` is the identity. -/
theorem rotatingSlice_zero (a : ℝ) (U : Space → Space) : rotatingSlice a U 0 = U := by
  have h0 : ∀ y, Breakdown.axialRotation 0 y = y := by
    intro y
    unfold Breakdown.axialRotation
    split_ifs with h
    · rw [h.choose_spec]
      ext i
      fin_cases i <;> simp [axialRotationFormula]
    · rfl
  funext y
  have h1 : (Breakdown.axialRotation 0).symm y = y := by
    have := h0 ((Breakdown.axialRotation 0).symm y)
    rw [LinearIsometryEquiv.apply_symm_apply] at this
    exact this.symm
  simp only [rotatingSlice, pushForward, mul_zero, neg_zero]
  rw [h1, h0]

end Breakdown
