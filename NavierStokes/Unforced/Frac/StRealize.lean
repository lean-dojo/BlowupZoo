/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FreqTr.Statements
public import NavierStokes.Unforced.Frac.ScaledDefs
public import NavierStokes.Unforced.Frac.Defs
public import PDE.Analysis.Complex.Definitions

/-!
# The fractional realization on the Fourier side: operators, nice fields, weak and mild solutions

## Motivation

The transfer theorem is abstract: it needs a Hilbert space with a heat semigroup, a bilinear
term and a dilation. Which operators play these roles for the fractional equation, and what
has to be shown about them? This module defines the operators on `Freq.X` and states each
property as a proposition. It serves the analogue with fractional dissipation of the step
"the realization" (question `unforced`); the cell layer of the unforced equations also
reaches it.

## The idea

The space is the same `Freq.X` as for the Navier-Stokes equations: divergence-free fields
with square integrable gradient, on the Fourier side. The heat flow multiplies by
`exp(-t (2π|ξ|)^(2α))`. The dilation comes from the scaling of the fractional equation,
`scaleField α μ f = μ^(1 - 1/(2α)) f(μ^(1/(2α)) ·)`; on `X` it multiplies norms by `μ^κ` with
`κ = 1 - 3/(4α)` (`dilExponent`). The bilinear term `B(τ)` is defined by duality:
`⟨B(τ)(u, v), ψ⟩ = -½ (T(u, v, Φψ) + T(v, u, Φψ))`, where `T` is the trilinear form of the
advection and `Φ` multiplies by `2π|ξ| exp(-τ (2π|ξ|)^(2α))`. It stands for the heat flow at
time `τ` applied to the projected nonlinear term. Nice fields are the fields whose Fourier
transform is smooth with compact support away from zero. They serve as test fields in the
weak formulation: the class is closed under `(-Δ)^α`, and the class of test fields with
compact support is not. The propositions state the semigroup, dilation and rotation laws,
the bound `‖B(τ)‖ ≤ C τ^(-3/(4α))`, compactness, and that a weak solution is a mild one.

## Main results

Apart from the basic lemmas of its last section, the module has only definitions.

* **definition** `Breakdown.scaleField`, `Breakdown.dilExponent`: the scaling of a field and
  the exponent `κ = 1 - 3/(4α)`.
* **definition** `Breakdown.Freq.fracHeatX`, `Breakdown.Freq.fracDilX`: the heat flow and the
  dilation on `X`; the dilation is zero for `μ ≤ 0`.
* **definition** `Breakdown.Freq.fracBilinX`: the bilinear term, for `τ > 0` some bounded
  bilinear map with the pairing `Breakdown.Freq.fracBilinForm` if one exists, and zero
  otherwise. `Breakdown.Freq.FracBilinExists` says that one exists.
* **definition** `Breakdown.Freq.IsNiceField`: the real part of the inverse Fourier transform
  of a nice symbol (smooth, compactly supported, zero near the origin, with the symmetry of
  a real field, orthogonal to `ξ`).
* **definition** `Breakdown.Freq.FracIsWeakSolution`: a curve of decaying fields on `[a, b]`,
  continuous into `X` and in `L²` differences, whose pairing with every nice field `φ` is
  continuous and has the derivative `-⟨v, (-Δ)^α φ⟩ - ⟨(v·∇)v, φ⟩` on `(a, b)`.
* **definition** `Breakdown.Freq.IsFracMildX`: a continuous curve in `X` on `[a, b]` with
  `u(t) = G(t-a) u(a) + ∫ B(t-s)(u(s), u(s)) ds` over `[a, t]`.
* **definition** `Breakdown.Freq.FracBilinBound`: there is `C ≥ 0` with
  `‖B(τ)(u, v)‖ ≤ C τ^(-3/(4α)) ‖u‖ ‖v‖` for all `τ > 0`.
* **definition** `Breakdown.Freq.FracFrameworkSpec`, `Breakdown.Freq.FracCommutes`: there is
  a scaled framework with exponent `dilExponent α` whose operators are these three; and in
  every such framework the rotations of `X` commute with them.
* **definition** `Breakdown.Freq.FracMildOfWeak`: for `a < b`, the embedding of a weak
  solution on `[a, b]` is a mild solution in `X`.
* and 30 further definitions and propositions: the factors and the operators on `L²`, the
  semigroup, dilation and rotation laws, the bounds of `Φ`, the shift, continuity, dilation,
  rotation and compactness of `B`, the properties of nice fields and their density.
* **general lemma** `Breakdown.Freq.factor_pos`, `Breakdown.Freq.fracPhiFactor_nonneg`,
  `Breakdown.dilExponent_pos`, `Breakdown.Freq.factor_le_one`, `Breakdown.Freq.aesm_factor` and 10
  more, in the last section of the file: basic facts that several modules use. Each has its own
  docstring.

## Relations

The module builds on the space and the operators of the folder `FreqTr`
(`NavierStokes.Unforced.FreqTr.Statements`: `Breakdown.Freq.velocity`,
`Breakdown.Freq.embedX`, `Breakdown.Freq.trilinear`) and on `Breakdown.ScaledMildFramework`
of `NavierStokes.Unforced.Frac.ScaledDefs`. The propositions are proved in the modules
`Frac.R*` and `Frac.N*`, for example `NavierStokes.Unforced.Frac.RHeat`,
`NavierStokes.Unforced.Frac.RBilin`, `NavierStokes.Unforced.Frac.RFrame`,
`NavierStokes.Unforced.Frac.RMildOfWeak` and `NavierStokes.Unforced.Frac.NNiceField`;
`NavierStokes.Unforced.Frac.RExports` collects them. The modules `Frac.P*`, `Frac.Space*`,
`Frac.Torus*` and the folder `FracCert` use the definitions.

## What stays open

Apart from the basic lemmas of the last section, nothing is proved here. `Breakdown.Freq.fracBilinX`
is defined by choice with the default zero, so it has the stated pairing only where
`Breakdown.Freq.FracBilinExists` is proved. -/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown

def scaleField (α μ : ℝ) (f : Space → Space) : Space → Space :=
  fun y => μ ^ (1 - 1 / (2 * α)) • f (μ ^ (1 / (2 * α)) • y)

def dilExponent (α : ℝ) : ℝ := 1 - 3 / (4 * α)

namespace Freq

def fracHeatFactor (α t : ℝ) (ξ : Space) : ℝ := Real.exp (-(max t 0 * (2 * π * ‖ξ‖) ^ (2 * α)))

def fracHeatL2 (α t : ℝ) : L2C →L[ℝ] L2C :=
  fieldOp id (fun ξ => fracHeatFactor α t ξ • ContinuousLinearMap.id ℝ Coef)

def fracHeatX (α t : ℝ) : X →L[ℝ] X := restrictX (fracHeatL2 α t)

def fracDilL2 (α μ : ℝ) : L2C →L[ℝ] L2C :=
  fieldOp (fun ξ => (μ ^ (-(1 / (2 * α)))) • ξ)
    (fun _ => (μ ^ (1 - 3 / (2 * α))) • ContinuousLinearMap.id ℝ Coef)

def fracDilX (α μ : ℝ) : X →L[ℝ] X := if 0 < μ then restrictX (fracDilL2 α μ) else 0

def fracPhiFactor (α τ : ℝ) (ξ : Space) : ℝ :=
  2 * π * ‖ξ‖ * Real.exp (-(τ * (2 * π * ‖ξ‖) ^ (2 * α)))

def fracPhiX (α τ : ℝ) : X →L[ℝ] L2R :=
  toPhys ∘L fieldOp id (fun ξ => fracPhiFactor α τ ξ • ContinuousLinearMap.id ℝ Coef) ∘L
    Sig.subtypeL

def fracBilinForm (α τ : ℝ) (u v ψ : X) : ℝ :=
  -(1 / 2 : ℝ) * (trilinear u v (fracPhiX α τ ψ) + trilinear v u (fracPhiX α τ ψ))

def FracBilinSpec (α τ : ℝ) (B : X →L[ℝ] X →L[ℝ] X) : Prop :=
  ∀ u v ψ, inner ℝ (B u v) ψ = fracBilinForm α τ u v ψ

open Classical in
def fracBilinX (α τ : ℝ) : X →L[ℝ] X →L[ℝ] X :=
  if h : 0 < τ ∧ ∃ B, FracBilinSpec α τ B then h.2.choose else 0

def fracHeatSolenoidal (α τ : ℝ) : L2R →L[ℝ] X :=
  projX ∘L fieldOp id (fun ξ => fracPhiFactor α τ ξ • ContinuousLinearMap.id ℝ Coef) ∘L
    freqTrR ∘L complexify

def niceField (m : Space → Coef) : Space → Space :=
  fun x => realVec (FourierTransform.fourierInv m x)

def IsNiceField (φ : Space → Space) : Prop := ∃ m, IsNiceSymbol m ∧ φ = niceField m

def IsFracOf (α : ℝ) (χ ψ : X) : Prop :=
  ∀ᵐ ξ ∂volume, (ψ : L2C) ξ = ((2 * π * ‖ξ‖) ^ (2 * α)) • (χ : L2C) ξ

def FracHeatSemigroup (α : ℝ) : Prop :=
  fracHeatX α 0 = ContinuousLinearMap.id ℝ X ∧
  (∀ s t, 0 ≤ s → 0 ≤ t → fracHeatX α (s + t) = (fracHeatX α s).comp (fracHeatX α t)) ∧
  (∀ t, 0 ≤ t → ‖fracHeatX α t‖ ≤ 1) ∧
  (∀ x, ContinuousOn (fun t => fracHeatX α t x) (Ici 0)) ∧
  (∀ t (x y : X), inner ℝ (fracHeatX α t x) y = inner ℝ x (fracHeatX α t y)) ∧
  (∀ t (x : X), (fracHeatX α t x : L2C) = fracHeatL2 α t x)

def FracDilationAlgebra (α : ℝ) : Prop :=
  (∀ μ, 0 < μ → ∀ x, ‖fracDilX α μ x‖ = μ ^ dilExponent α * ‖x‖) ∧
  fracDilX α 1 = ContinuousLinearMap.id ℝ X ∧
  (∀ μ ν, 0 < μ → 0 < ν → fracDilX α (μ * ν) = (fracDilX α μ).comp (fracDilX α ν)) ∧
  (∀ μ t, 0 < μ → 0 ≤ t →
    (fracDilX α μ).comp (fracHeatX α (μ * t)) = (fracHeatX α t).comp (fracDilX α μ)) ∧
  (∀ μ, 0 < μ → ∀ x : X, (fracDilX α μ x : L2C) = fracDilL2 α μ x)

def FracDilationContinuous (α : ℝ) : Prop :=
  ∀ x : X, ContinuousOn (fun μ => fracDilX α μ x) (Ioi 0)

def FracRotationAlgebra (α : ℝ) : Prop :=
  ∀ R : Space ≃ₗᵢ[ℝ] Space,
    (∀ t x, rotX R (fracHeatX α t x) = fracHeatX α t (rotX R x)) ∧
    (∀ μ x, rotX R (fracDilX α μ x) = fracDilX α μ (rotX R x))

def DecayFieldScale (α : ℝ) : Prop :=
  ∀ μ f, 0 < μ → IsDecayField f → IsDecayField (scaleField α μ f)

def FracEmbedDilate (α : ℝ) : Prop :=
  ∀ μ f, 0 < μ → IsDecayField f → fracDilX α μ (embedX f) = embedX (scaleField α μ f)

def FracVelocityDilate (α : ℝ) : Prop :=
  ∀ μ, 0 < μ → ∀ x : X,
    (velocity (fracDilX α μ x) : Space → Space) =ᵐ[volume] scaleField α μ (velocity x : Space → Space)

def FracPhiBounds (α : ℝ) : Prop :=
  ∃ C : ℝ, ∀ τ, 0 < τ → ∀ ψ : X, MemLp (fracPhiX α τ ψ : Space → Space) 6 volume ∧
    (eLpNorm (fracPhiX α τ ψ : Space → Space) 2 volume).toReal ≤ C * τ ^ (-(1 / (2 * α))) * ‖ψ‖ ∧
    (eLpNorm (fracPhiX α τ ψ : Space → Space) 6 volume).toReal ≤ C * τ ^ (-(1 / α)) * ‖ψ‖

def FracPhiVelocity (α : ℝ) : Prop :=
  ∀ τ, 0 < τ → ∀ ψ h : X, IsSspOf (fracHeatX α τ ψ) h →
    (fracPhiX α τ ψ : Space → Space) =ᵐ[volume] (velocity h : Space → Space)

def FracBilinExists (α : ℝ) : Prop := ∀ τ, 0 < τ → ∃ B, FracBilinSpec α τ B

def FracBilinBound (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ τ, 0 < τ → ∀ u v : X,
    ‖fracBilinX α τ u v‖ ≤ C * τ ^ (-(3 / (4 * α))) * ‖u‖ * ‖v‖

def FracBilinShift (α : ℝ) : Prop :=
  ∀ s τ, 0 ≤ s → 0 < τ → ∀ u v : X, fracHeatX α s (fracBilinX α τ u v) = fracBilinX α (s + τ) u v

def FracBilinContinuous (α : ℝ) : Prop :=
  ∀ u v : X, ContinuousOn (fun τ => fracBilinX α τ u v) (Ioi 0)

def FracBilinDilate (α : ℝ) : Prop :=
  ∀ μ τ, 0 < μ → 0 < τ → ∀ u v : X,
    μ • fracDilX α μ (fracBilinX α (μ * τ) u v) = fracBilinX α τ (fracDilX α μ u) (fracDilX α μ v)

def FracBilinRotate (α : ℝ) : Prop :=
  ∀ (R : Space ≃ₗᵢ[ℝ] Space) τ (u v : X),
    rotX R (fracBilinX α τ u v) = fracBilinX α τ (rotX R u) (rotX R v)

def FracBilinTestFormula (α : ℝ) : Prop :=
  ∀ φ, IsTestField φ → ∀ τ, 0 < τ → ∀ v : X,
    fracBilinX α τ (embedX φ) v = -(1 / 2 : ℝ) • fracHeatSolenoidal α τ (advectTest φ v)

def FracBilinCompact (α : ℝ) : Prop :=
  ∀ x ∈ testSpan, ∀ τ, 0 < τ → IsCompactOperator (fracBilinX α τ x)

def FracFrameworkSpec (α : ℝ) : Prop :=
  ∃ F : ScaledMildFramework X (dilExponent α),
    F.G = fracHeatX α ∧ F.K = fracBilinX α ∧ F.D = fracDilX α

def FracCommutes (α : ℝ) : Prop :=
  ∀ F : ScaledMildFramework X (dilExponent α), F.G = fracHeatX α → F.K = fracBilinX α →
    F.D = fracDilX α → ∀ R : Space ≃ₗᵢ[ℝ] Space, F.Commutes (rotX R)

def NiceFieldProps (α : ℝ) : Prop :=
  ∀ φ, IsNiceField φ →
    (∃ ψ : SchwartzMap Space Space, (ψ : Space → Space) = φ) ∧ IsDecayField φ ∧
    IsNiceField (negSsp φ) ∧ IsNiceField (fractionalPowerAt α φ) ∧
    fractionalPowerAt α (negSsp φ) = negSsp (fractionalPowerAt α φ)

def NiceEmbedSymbol : Prop :=
  ∀ m, IsNiceSymbol m → (embedX (niceField m) : L2C) =ᵐ[volume] fun ξ => (2 * π * ‖ξ‖) • m ξ

def NicePairingByParts : Prop :=
  ∀ f φ, IsDecayField f → IsNiceField φ → gradientPairing f φ = fieldPairing f (negSsp φ)

def NiceAdvectionTrilinear : Prop :=
  ∀ f w, IsDecayField f → IsNiceField w → advectionPairing f w = trilinear (embedX f) (embedX f) w

def FracNiceGraphDense (α : ℝ) : Prop :=
  ∀ χ ψ : X, IsFracOf α χ ψ → ∀ ε > 0, ∃ φ, IsNiceField φ ∧
    ‖embedX φ - χ‖ < ε ∧ ‖embedX (fractionalPowerAt α φ) - ψ‖ < ε

def FracIsWeakSolution (α : ℝ) (v : ℝ → Space → Space) (a b : ℝ) : Prop :=
  (∀ t ∈ Icc a b, IsDecayField (v t)) ∧
  ContinuousOn (fun t => embedX (v t)) (Icc a b) ∧
  (∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, Integrable (fun x => ‖v t x - v t' x‖ ^ 2)) ∧
  (∀ t₀ ∈ Icc a b, Filter.Tendsto (fun t => ∫ x, ‖v t x - v t₀ x‖ ^ 2)
    (nhdsWithin t₀ (Icc a b)) (nhds 0)) ∧
  (∀ φ, IsNiceField φ → ∀ t ∈ Ioo a b,
    HasDerivAt (fun τ => fieldPairing (v τ) φ)
      (-fieldPairing (v t) (fractionalPowerAt α φ) - advectionPairing (v t) φ) t) ∧
  (∀ φ, IsNiceField φ → ContinuousOn (fun τ => fieldPairing (v τ) φ) (Icc a b))

def FracWeakInX (α : ℝ) : Prop :=
  ∀ v a b, a < b → FracIsWeakSolution α v a b → ∀ φ, IsNiceField φ → ∀ t ∈ Icc a b,
    IntervalIntegrable (fun s => inner ℝ (embedX (v s)) (embedX (fractionalPowerAt α φ)) +
      trilinear (embedX (v s)) (embedX (v s)) (negSsp φ)) volume a t ∧
    inner ℝ (embedX (v t)) (embedX φ) = inner ℝ (embedX (v a)) (embedX φ) -
      ∫ s in a..t, (inner ℝ (embedX (v s)) (embedX (fractionalPowerAt α φ)) +
        trilinear (embedX (v s)) (embedX (v s)) (negSsp φ))

def IsFracMildX (α : ℝ) (u : ℝ → X) (a b : ℝ) : Prop :=
  ContinuousOn u (Icc a b) ∧
    ∀ t ∈ Icc a b, IntervalIntegrable (fun s => fracBilinX α (t - s) (u s) (u s)) volume a t ∧
      u t = fracHeatX α (t - a) (u a) + ∫ s in a..t, fracBilinX α (t - s) (u s) (u s)

def FracMildOfWeak (α : ℝ) : Prop :=
  ∀ v a b, a < b → FracIsWeakSolution α v a b → IsFracMildX α (fun t => embedX (v t)) a b

end Freq

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown

open MeasureTheory Set Real in
open scoped ENNReal in
/-- If `1 < α`, then the dilation exponent `dilExponent α = 1 - 3 / (4 * α)` is positive, because
`3 < 4 * α`. -/
theorem dilExponent_pos {α : ℝ} (hα : 1 < α) : 0 < dilExponent α := by
  unfold dilExponent
  have h4 : (0 : ℝ) < 4 * α := by linarith
  rw [sub_pos, div_lt_one h4]
  linarith

end Breakdown

namespace Breakdown.Freq

section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

/-- For all real `α`, `τ` and every `ξ` in `ℝ³`, the fractional heat factor
`fracHeatFactor α τ ξ = Real.exp (-(max τ 0 * (2 * π * ‖ξ‖) ^ (2 * α)))` is at most one. -/
theorem factor_le_one (α τ : ℝ) (ξ : Space) : fracHeatFactor α τ ξ ≤ 1 := by
  unfold fracHeatFactor
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (le_max_right τ 0) (Real.rpow_nonneg (by positivity) _)))

/-- For all real `α`, `t` and every `ξ` in `ℝ³`, the fractional heat factor `fracHeatFactor α t ξ`
is positive. -/
theorem factor_pos (α t : ℝ) (ξ : Space) : 0 < fracHeatFactor α t ξ := Real.exp_pos _

/-- The fractional heat factor is even in the frequency:
`fracHeatFactor α τ (-ξ) = fracHeatFactor α τ ξ` for all real `α`, `τ` and every `ξ` in `ℝ³`. -/
theorem heatF_neg (α τ : ℝ) (ξ : Space) : fracHeatFactor α τ (-ξ) = fracHeatFactor α τ ξ := by
  simp [fracHeatFactor, norm_neg]

/-- For all real `α`, `τ` and every `ξ` in `ℝ³`, `|fracHeatFactor α τ ξ| ≤ 1`. The factor is the
exponential of a nonpositive number. -/
theorem heatF_le (α τ : ℝ) (ξ : Space) : |fracHeatFactor α τ ξ| ≤ 1 := by
  unfold fracHeatFactor
  rw [abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_one_iff.mpr
  have : 0 ≤ max τ 0 * (2 * π * ‖ξ‖) ^ (2 * α) := by positivity
  linarith

/-- For all real `α`, `τ` and every `ξ` in `ℝ³`, `0 ≤ fracPhiFactor α τ ξ`, where
`fracPhiFactor α τ ξ = 2 * π * ‖ξ‖ * Real.exp (-(τ * (2 * π * ‖ξ‖) ^ (2 * α)))`. -/
theorem fracPhiFactor_nonneg (α τ : ℝ) (ξ : Space) : 0 ≤ fracPhiFactor α τ ξ := by
  unfold fracPhiFactor; positivity

/-- For all real `α` and `τ`, the map `ξ ↦ fracPhiFactor α τ ξ • ContinuousLinearMap.id ℝ Coef`,
from `ℝ³` to the operators on `ℂ³`, is almost everywhere strongly measurable for Lebesgue
measure. The scalar factor is a measurable function of `ξ`. -/
theorem aesm_factor (α τ : ℝ) :
    AEStronglyMeasurable (fun ξ => fracPhiFactor α τ ξ • ContinuousLinearMap.id ℝ Coef) volume := by
  have hm : Measurable (fun ξ : Breakdown.Space => fracPhiFactor α τ ξ) := by
    unfold fracPhiFactor; fun_prop
  exact hm.aestronglyMeasurable.smul aestronglyMeasurable_const

/-- The factor `fracPhiFactor` is even in the frequency:
`fracPhiFactor α τ (-ξ) = fracPhiFactor α τ ξ` for all real `α`, `τ` and every `ξ` in `ℝ³`. -/
theorem fracPhi_neg (α τ : ℝ) (ξ : Space) : fracPhiFactor α τ (-ξ) = fracPhiFactor α τ ξ := by
  simp [fracPhiFactor, norm_neg]

/-- For every `F : ScaledMildFramework X κ` and every `μ > 0`, the dilation `F.D μ` has operator
norm at most `μ ^ κ`. This follows from `‖F.D μ u‖ = μ ^ κ * ‖u‖` for all `u`. -/
theorem norm_scaledDil_le {κ : ℝ} (F : ScaledMildFramework X κ) {μ : ℝ} (hμ : 0 < μ) :
    ‖F.D μ‖ ≤ μ ^ κ :=
  ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg hμ.le _) fun u => (F.D_norm μ hμ u).le

end

open MeasureTheory Set Real in
open scoped ENNReal ContDiff FourierTransform in
/-- If `1 < α`, then for every real `τ` the map `ξ ↦ fracPhiFactor α τ ξ` is continuous on `ℝ³`.
The real power `x ↦ x ^ (2 * α)` is continuous because `0 ≤ 2 * α`. -/
theorem continuous_factor {α : ℝ} (hα : 1 < α) (τ : ℝ) : Continuous (fracPhiFactor α τ) := by
  have hc : Continuous (fun x : ℝ => x ^ (2 * α)) := Real.continuous_rpow_const (by linarith)
  unfold fracPhiFactor
  have hn : Continuous (fun ξ : Breakdown.Space => 2 * π * ‖ξ‖) := by fun_prop
  exact hn.mul (Real.continuous_exp.comp ((continuous_const.mul (hc.comp hn)).neg))

open MeasureTheory Set Real in
open scoped ENNReal ContDiff Nat in
/-- Assume `FracBilinExists α` and `0 < τ`. Then `fracBilinX α τ` satisfies `FracBilinSpec α τ`,
that is, `inner ℝ (fracBilinX α τ u v) ψ = fracBilinForm α τ u v ψ` for all `u`, `v`, `ψ`. The
operator is chosen from the existence statement. -/
theorem spec_of_exists {α : ℝ} (h1 : FracBilinExists α) {τ : ℝ} (hτ : 0 < τ) :
    Freq.FracBilinSpec α τ (fracBilinX α τ) := by
  have h : 0 < τ ∧ ∃ B, Freq.FracBilinSpec α τ B := ⟨hτ, h1 τ hτ⟩
  rw [fracBilinX, dite_eq_left h]
  exact h.2.choose_spec

open MeasureTheory Set Real in
open scoped ENNReal ContDiff SchwartzMap FourierTransform in
/-- If `0 < α`, then for every real `t` the map `ξ ↦ fracHeatFactor α t ξ` is continuous on `ℝ³`.
The real power `(2 * π * ‖ξ‖) ^ (2 * α)` is continuous in `ξ` because `0 ≤ 2 * α`. -/
theorem continuous_heatF {α : ℝ} (hα : 0 < α) (t : ℝ) :
    Continuous (fracHeatFactor α t) := by
  unfold fracHeatFactor
  have hc : Continuous fun ξ : Breakdown.Space => (2 * π * ‖ξ‖) ^ (2 * α) :=
    (by fun_prop : Continuous fun ξ : Breakdown.Space => 2 * π * ‖ξ‖).rpow_const
      (fun _ => Or.inr (by linarith))
  exact (continuous_const.mul hc).neg.rexp

open MeasureTheory Set Real Filter in
open scoped ContDiff ENNReal FourierTransform Topology in
/-- If `1 < α` and `0 < τ`, then `fracPhiFactor α τ ξ ≤ 1 + τ⁻¹` for every `ξ` in `ℝ³`. With
`s = 2 * π * ‖ξ‖`: if `s ≤ 1` the factor is at most one, and if `1 < s` then `s ≤ s ^ (2 * α)`
and `s * Real.exp (-(τ * s)) ≤ τ⁻¹`. -/
theorem factor_le {α τ : ℝ} (hα : 1 < α) (hτ : 0 < τ) (ξ : Space) :
    fracPhiFactor α τ ξ ≤ 1 + τ⁻¹ := by
  unfold fracPhiFactor
  set s := 2 * π * ‖ξ‖ with hs_def
  have hs : 0 ≤ s := by positivity
  have hpow : 0 ≤ s ^ (2 * α) := Real.rpow_nonneg hs _
  have he : Real.exp (-(τ * s ^ (2 * α))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  have hti : 0 < τ⁻¹ := inv_pos.mpr hτ
  rcases le_or_gt s 1 with h1 | h1
  · have : s * Real.exp (-(τ * s ^ (2 * α))) ≤ 1 * 1 :=
      mul_le_mul h1 he (Real.exp_pos _).le zero_le_one
    linarith
  · have hsp : s ≤ s ^ (2 * α) := by
      calc s = s ^ (1 : ℝ) := (Real.rpow_one s).symm
        _ ≤ s ^ (2 * α) := Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
    have he2 : Real.exp (-(τ * s ^ (2 * α))) ≤ Real.exp (-(τ * s)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hex : τ * s ≤ Real.exp (τ * s) := by
      have := Real.add_one_le_exp (τ * s)
      linarith
    have hkey : τ * (s * Real.exp (-(τ * s))) ≤ 1 := by
      rw [Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact hex
    have hk2 : s * Real.exp (-(τ * s)) ≤ τ⁻¹ := by
      calc s * Real.exp (-(τ * s)) = τ⁻¹ * (τ * (s * Real.exp (-(τ * s)))) := by
            field_simp
        _ ≤ τ⁻¹ * 1 := mul_le_mul_of_nonneg_left hkey hti.le
        _ = τ⁻¹ := mul_one _
    have : s * Real.exp (-(τ * s ^ (2 * α))) ≤ s * Real.exp (-(τ * s)) :=
      mul_le_mul_of_nonneg_left he2 hs
    linarith

section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

/-- If `1 < α` and `0 < τ`, then for every `ξ` in `ℝ³` the operator
`fracPhiFactor α τ ξ • ContinuousLinearMap.id ℝ Coef` on `ℂ³` has norm at most `1 + τ⁻¹`.
The scalar is nonnegative and at most `1 + τ⁻¹`, and the identity has norm at most one. -/
theorem norm_fracPhiOp_le {α τ : ℝ} (hα : 1 < α) (hτ : 0 < τ) (ξ : Space) :
    ‖fracPhiFactor α τ ξ • ContinuousLinearMap.id ℝ Coef‖ ≤ 1 + τ⁻¹ := by
  refine (norm_smul_le _ _).trans ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (fracPhiFactor_nonneg α τ ξ)]
  have := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Coef)
  have h2 := factor_le hα hτ ξ
  nlinarith [fracPhiFactor_nonneg α τ ξ]

set_option maxHeartbeats 2000000 in
/-- For every `F : ScaledMildFramework X κ`, every real `P`, every `k : ℕ` and every `θ > 0`,
`‖θ⁻¹ • (F.stepFree P k).comp (F.stepEnd P k)‖ ≤ Real.exp (-(P / k)) ^ κ / θ`. The free step
and the evaluation at the end of a piece have norm at most one, and `‖F.D μ‖ ≤ μ ^ κ` for
`0 < μ`. -/
theorem norm_fracR3Shift_entry {κ : ℝ} (F : ScaledMildFramework X κ) (P : ℝ) (k : ℕ) {θ : ℝ}
    (hθ : 0 < θ) :
    ‖θ⁻¹ • (F.stepFree P k).comp (F.stepEnd P k)‖ ≤ Real.exp (-(P / k)) ^ κ / θ := by
  have h1 : ‖F.stepFree P k‖ ≤ 1 := norm_pieceFree_le F.toHeatBilinear _
  have h2 : ‖F.stepEnd P k‖ ≤ Real.exp (-(P / k)) ^ κ := by
    show ‖(F.D (Real.exp (-(P / k)))).comp (pieceEnd (MildFramework.stepLength P k))‖ ≤ _
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc _ ≤ Real.exp (-(P / k)) ^ κ * 1 :=
          mul_le_mul (norm_scaledDil_le F (Real.exp_pos _)) (pieceEnd_norm_le _) (norm_nonneg _)
            (Real.rpow_nonneg (Real.exp_pos _).le _)
      _ = _ := mul_one _
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hθ.le, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hθ.le)
  calc _ ≤ ‖F.stepFree P k‖ * ‖F.stepEnd P k‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * Real.exp (-(P / k)) ^ κ := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

end

end Breakdown.Freq
