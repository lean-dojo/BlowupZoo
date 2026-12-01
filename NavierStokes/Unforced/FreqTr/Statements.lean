/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FreqTr.Basic
public import PDE.Analysis.Complex.Definitions

/-!
# The properties of the model on the Fourier side, stated as propositions

The proof that the model on the Fourier side is a realization of the Navier–Stokes equations is
split into about forty modules, and each proves one property from others as hypotheses. Here all
these properties are stated as propositions, such as `Breakdown.Freq.HeatSemigroup` and
`Breakdown.Freq.MildOfWeak`, so that the proof modules import the statements and not each other.
`NavierStokes.Unforced.FreqTr.Realization` composes the proofs, so that each statement holds without
hypotheses.

## Motivation

The proof that the model on the Fourier side is a realization of the Navier–Stokes equations
is split into about forty modules. Each proves one property and takes the properties it needs
as hypotheses. This module states all these properties in one place, so that the proof
modules import the statements and not each other. It serves the realization of the equations
(step 1 of the chain; question `unforced`). Every headline chain reaches it.

## The idea

Each definition is a proposition about the objects of `NavierStokes.Unforced.FreqTr.Basic`.
They follow the fields of `Breakdown.MildFramework` and `Breakdown.Realization`: the heat flow
is a contraction semigroup, the dilation has the norm rule `μ^(1/4)` and a group law, the
bilinear term is bounded by `τ^(-3/4)`, is continuous in `τ`, is shifted by the heat flow,
follows the dilation and the rotations, and is compact on symbols of test fields. Further
statements describe the embedding of fields (norm `‖∇f‖_{L²}`, linearity, rotation, dilation,
Laplacian), the density of test fields, the velocity in `L⁶`, the trilinear bound, and the
passage from a weak solution to a mild solution. The module also defines a few objects used in
the statements, such as the operator `heatDivFree τ : L² → X` and the nice symbols.

## Main results

Apart from the basic lemmas of its last section, the module has definitions only.

* **definition** `Breakdown.Freq.FieldOpRealized`: for a continuous linear equivalence `E` and
  a bounded measurable multiplier `F`, the operator `fieldOp E F` has its formula.
* **definition** `Breakdown.Freq.HeatSemigroup`, `Breakdown.Freq.DilationAlgebra`,
  `Breakdown.Freq.DilationContinuous`, `Breakdown.Freq.RotationAlgebra`: the rules for the
  heat flow, the dilation and the rotations on `X`.
* **definition** `Breakdown.Freq.EmbedMem`, `Breakdown.Freq.EmbedNorm`,
  `Breakdown.Freq.EmbedLinear`, `Breakdown.Freq.EmbedRot`, `Breakdown.Freq.EmbedDilate`,
  `Breakdown.Freq.EmbedNegSsp`: the rules for the embedding of decay fields and test fields.
* **definition** `Breakdown.Freq.TestDense`, `Breakdown.Freq.TestDenseGraph`,
  `Breakdown.Freq.TestSpanSpec`: symbols of test fields are dense in `X` and in the graph of
  `-Δ`, and their span consists of symbols of test fields.
* **definition** `Breakdown.Freq.VelocityExists`, `Breakdown.Freq.VelocityDecay`,
  `Breakdown.Freq.VelocityInvertsHalfSsp`, `Breakdown.Freq.VelocityInjective`,
  `Breakdown.Freq.VelocityRotate`, `Breakdown.Freq.VelocityDilate`: the rules for the velocity
  in `L⁶` of a symbol.
* **definition** `Breakdown.Freq.TrilinearBound`, `Breakdown.Freq.PhiBounds`:
  `|T(u, v, w)| ≤ C ‖u‖ ‖v‖ (‖w‖_{L²} ‖w‖_{L⁶})^{1/2}`, and the bounds `τ^(-1/2)` in `L²` and
  `τ⁻¹` in `L⁶` for `phiX τ ψ`.
* **definition** `Breakdown.Freq.BilinExists`, `Breakdown.Freq.BilinBound`,
  `Breakdown.Freq.BilinShift`, `Breakdown.Freq.BilinContinuous`, `Breakdown.Freq.BilinDilate`,
  `Breakdown.Freq.BilinRotate`, `Breakdown.Freq.BilinCompact`: the rules for the bilinear
  term.
* **definition** `Breakdown.Freq.IsWeakSolution`, `Breakdown.Freq.IsMildX`,
  `Breakdown.Freq.MildOfWeak`: a curve of decay fields that solves the equations against test
  fields; a mild solution in `X`; the statement that the first gives the second.
* **definition** `Breakdown.Freq.IsNiceSymbol`: a smooth symbol with compact support that
  vanishes near the origin, is conjugate symmetric and is orthogonal to `ξ`.

There are 20 further definitions, among them `Breakdown.Freq.heatDivFree`,
`Breakdown.Freq.advectTest`, `Breakdown.Freq.projX` and `Breakdown.Freq.gradHat`.

* **general lemma** `Breakdown.Freq.reflConj_ae`, `Breakdown.Freq.longitudinal_ae`,
  `Breakdown.Freq.scalar_ae`, `Breakdown.Freq.symbol_ae`, `Breakdown.Freq.velocity_spec` and 7 more,
  in the last section of the file: basic facts that several modules use. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.FreqTr.Basic`. It is imported by 43 modules, almost
all of them proof modules of this folder; `NavierStokes.Unforced.FreqTr.Assembly` and
`NavierStokes.Unforced.Frac.StRealize` are among them. `NavierStokes.Unforced.FreqTr.Realization`
proves every statement. `NavierStokes.Unforced.FreqTr.StatementsExport` and
`NavierStokes.Unforced.FreqTr.StatementsBilinFormula` add two statements for smooth fields of
class `H¹`.

## What stays open

Apart from the basic lemmas of the last section, nothing is claimed here: the rest only states. Each
proposition is proved, without hypotheses, in `NavierStokes.Unforced.FreqTr.Realization`. -/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Freq

/-- The proposition that `fieldOp E F` has its formula for every continuous linear equivalence `E`
and every bounded measurable multiplier `F`. That is, `fieldOp E F f` equals `ξ ↦ F ξ (f (E ξ))`
almost everywhere for every `f` in `L²`, when `F` is almost everywhere strongly measurable and
`‖F ξ‖ ≤ C` for all `ξ`. -/
def FieldOpRealized : Prop :=
  ∀ (E : Space ≃L[ℝ] Space) (F : Space → Coef →L[ℝ] Coef) (C : ℝ),
    AEStronglyMeasurable F volume → (∀ ξ, ‖F ξ‖ ≤ C) → IsRealizedBy (fieldOp E F) E F

def HeatSemigroup : Prop :=
  heatX 0 = ContinuousLinearMap.id ℝ X ∧
  (∀ s t, 0 ≤ s → 0 ≤ t → heatX (s + t) = (heatX s).comp (heatX t)) ∧
  (∀ t, 0 ≤ t → ‖heatX t‖ ≤ 1) ∧
  (∀ x, ContinuousOn (fun t => heatX t x) (Ici 0)) ∧
  (∀ t (x y : X), inner ℝ (heatX t x) y = inner ℝ x (heatX t y)) ∧
  (∀ t (x : X), (heatX t x : L2C) = heatL2 t x)

def DilationAlgebra : Prop :=
  (∀ μ, 0 < μ → ∀ x, ‖dilX μ x‖ = μ ^ (1 / 4 : ℝ) * ‖x‖) ∧
  dilX 1 = ContinuousLinearMap.id ℝ X ∧
  (∀ μ ν, 0 < μ → 0 < ν → dilX (μ * ν) = (dilX μ).comp (dilX ν)) ∧
  (∀ μ t, 0 < μ → 0 ≤ t → (dilX μ).comp (heatX (μ * t)) = (heatX t).comp (dilX μ)) ∧
  (∀ μ, 0 < μ → ∀ x : X, (dilX μ x : L2C) = dilL2 μ x)

def DilationContinuous : Prop := ∀ x : X, ContinuousOn (fun μ => dilX μ x) (Ioi 0)

def RotationAlgebra : Prop :=
  ∀ R : Space ≃ₗᵢ[ℝ] Space,
    (∀ x : X, (rotX R x : L2C) = rotL2 R x) ∧
    (∀ t x, rotX R (heatX t x) = heatX t (rotX R x)) ∧
    (∀ μ x, rotX R (dilX μ x) = dilX μ (rotX R x))

def EmbedMem : Prop := ∀ f, IsDecayField f → ofGrad f ∈ Sig

def EmbedLinear : Prop :=
  (∀ f g, IsDecayField f → IsDecayField g → embedX (f + g) = embedX f + embedX g) ∧
  (∀ f g, IsDecayField f → IsDecayField g → embedX (f - g) = embedX f - embedX g) ∧
  (∀ (c : ℝ) f, IsDecayField f → embedX (c • f) = c • embedX f)

def EmbedNorm : Prop :=
  ∀ f, IsDecayField f → ‖embedX f‖ ^ 2 = ∫ y, ∑ i : Fin 3, ‖fderiv ℝ f y (unitVector i)‖ ^ 2

def EmbedNeZero : Prop := ∀ f, IsDecayField f → (∃ y, f y ≠ 0) → embedX f ≠ 0

def EmbedRot : Prop :=
  ∀ R f, IsDecayField f → rotX R (embedX f) = embedX (pushForward R f)

def EmbedDilate : Prop :=
  ∀ μ f, 0 < μ → IsDecayField f → dilX μ (embedX f) = embedX (dilateField μ f)

def EmbedNegSsp : Prop := ∀ φ, IsTestField φ → IsSspOf (embedX φ) (embedX (negSsp φ))

def TestDenseGraph : Prop :=
  ∀ χ ψ : X, IsSspOf χ ψ → ∀ ε > 0, ∃ φ, IsTestField φ ∧
    ‖embedX φ - χ‖ < ε ∧ ‖embedX (negSsp φ) - ψ‖ < ε

def TestDense : Prop := Dense (testSpan : Set X)

def TestSpanSpec : Prop := ∀ x ∈ testSpan, ∃ φ, IsTestField φ ∧ embedX φ = x

def GradSixDecay : Prop :=
  ∃ S : ℝ, ∀ f, IsDecayField f → MemLp f 6 volume ∧
    (eLpNorm f 6 volume).toReal ≤ S * Real.sqrt (∫ y, ∑ i : Fin 3, ‖fderiv ℝ f y (unitVector i)‖ ^ 2)

def VelocityExists : Prop := ∃ V, VelocitySpec V

def VelocityDecay : Prop :=
  ∀ f, IsDecayField f → (velocity (embedX f) : Space → Space) =ᵐ[volume] f

def PartialDecay : Prop :=
  ∀ f, IsDecayField f → ∀ j, (partialX j (embedX f) : Space → Space) =ᵐ[volume] partialField f j

def PartialNormLe : Prop := ∀ h : X, ∑ j : Fin 3, ‖partialX j h‖ ^ 2 ≤ ‖h‖ ^ 2

def VelocityInvertsHalfSsp : Prop :=
  ∀ g h : X, IsHalfSspOf g h → (velocity h : Space → Space) =ᵐ[volume] (toPhys g : Space → Space)

def TrilinearBound : Prop :=
  ∃ C : ℝ, ∀ u v : X, ∀ w : Space → Space, MemLp w 2 volume → MemLp w 6 volume →
    Integrable (fun x => ∑ j : Fin 3,
      (velocity u : Space → Space) x j * inner ℝ ((partialX j v : Space → Space) x) (w x)) volume ∧
    |trilinear u v w| ≤
      C * ‖u‖ * ‖v‖ * Real.sqrt ((eLpNorm w 2 volume).toReal * (eLpNorm w 6 volume).toReal)

def PhiBounds : Prop :=
  ∃ C : ℝ, ∀ τ, 0 < τ → ∀ ψ : X, MemLp (phiX τ ψ : Space → Space) 6 volume ∧
    (eLpNorm (phiX τ ψ : Space → Space) 2 volume).toReal ≤ C * τ ^ (-(1 / 2 : ℝ)) * ‖ψ‖ ∧
    (eLpNorm (phiX τ ψ : Space → Space) 6 volume).toReal ≤ C * τ ^ (-(1 : ℝ)) * ‖ψ‖

def PhiVelocity : Prop :=
  ∀ τ, 0 < τ → ∀ ψ h : X, IsSspOf (heatX τ ψ) h →
    (phiX τ ψ : Space → Space) =ᵐ[volume] (velocity h : Space → Space)

def BilinExists : Prop := ∀ τ, 0 < τ → ∃ B, BilinSpec τ B

def BilinBound : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ τ, 0 < τ → ∀ u v : X, ‖bilinX τ u v‖ ≤ C * τ ^ (-(3 / 4 : ℝ)) * ‖u‖ * ‖v‖

def BilinShift : Prop :=
  ∀ s τ, 0 ≤ s → 0 < τ → ∀ u v : X, heatX s (bilinX τ u v) = bilinX (s + τ) u v

def BilinContinuous : Prop := ∀ u v : X, ContinuousOn (fun τ => bilinX τ u v) (Ioi 0)

def BilinDilate : Prop :=
  ∀ μ τ, 0 < μ → 0 < τ → ∀ u v : X,
    μ • dilX μ (bilinX (μ * τ) u v) = bilinX τ (dilX μ u) (dilX μ v)

def BilinRotate : Prop :=
  ∀ (R : Space ≃ₗᵢ[ℝ] Space) τ (u v : X), rotX R (bilinX τ u v) = bilinX τ (rotX R u) (rotX R v)

def BilinCompact : Prop :=
  ∀ x ∈ testSpan, ∀ τ, 0 < τ → IsCompactOperator (bilinX τ x)

def PairingEmbed : Prop :=
  ∀ f g, IsDecayField f → IsDecayField g → inner ℝ (embedX f) (embedX g) = gradientPairing f g

def PairingByParts : Prop :=
  ∀ f φ, IsDecayField f → IsTestField φ → gradientPairing f φ = fieldPairing f (negSsp φ)

def AdvectionTrilinear : Prop :=
  ∀ f w, IsDecayField f → IsTestField w → advectionPairing f w = trilinear (embedX f) (embedX f) w

def IsWeakSolution (v : ℝ → Space → Space) (a b : ℝ) : Prop :=
  (∀ t ∈ Icc a b, IsDecayField (v t)) ∧
  ContinuousOn (fun t => embedX (v t)) (Icc a b) ∧
  (∀ t ∈ Icc a b, ∀ t' ∈ Icc a b, Integrable (fun x => ‖v t x - v t' x‖ ^ 2)) ∧
  (∀ t₀ ∈ Icc a b, Filter.Tendsto (fun t => ∫ x, ‖v t x - v t₀ x‖ ^ 2)
    (nhdsWithin t₀ (Icc a b)) (nhds 0)) ∧
  (∀ φ, IsTestField φ → ∀ t ∈ Ioo a b,
    HasDerivAt (fun τ => fieldPairing (v τ) φ)
      (-gradientPairing (v t) φ - advectionPairing (v t) φ) t) ∧
  (∀ φ, IsTestField φ → ContinuousOn (fun τ => fieldPairing (v τ) φ) (Icc a b))

def WeakInX : Prop :=
  ∀ v a b, a < b → IsWeakSolution v a b → ∀ φ, IsTestField φ → ∀ t ∈ Icc a b,
    IntervalIntegrable (fun s => inner ℝ (embedX (v s)) (embedX (negSsp φ)) +
      trilinear (embedX (v s)) (embedX (v s)) (negSsp φ)) volume a t ∧
    inner ℝ (embedX (v t)) (embedX φ) = inner ℝ (embedX (v a)) (embedX φ) -
      ∫ s in a..t, (inner ℝ (embedX (v s)) (embedX (negSsp φ)) +
        trilinear (embedX (v s)) (embedX (v s)) (negSsp φ))

def IsMildX (u : ℝ → X) (a b : ℝ) : Prop :=
  ContinuousOn u (Icc a b) ∧
    ∀ t ∈ Icc a b, IntervalIntegrable (fun s => bilinX (t - s) (u s) (u s)) volume a t ∧
      u t = heatX (t - a) (u a) + ∫ s in a..t, bilinX (t - s) (u s) (u s)

def MildOfWeak : Prop :=
  ∀ v a b, a < b → IsWeakSolution v a b → IsMildX (fun t => embedX (v t)) a b

def gradHat (f : Space → Space) (k : Fin 3) : L2C := freqTrR (complexify (toLpOrZero 2 (partialField f k)))

def GradCompatible : Prop :=
  ∀ f, IsDecayField f → ∀ j k : Fin 3,
    ∀ᵐ ξ ∂volume, (ξ k : ℝ) • (gradHat f j : L2C) ξ = (ξ j : ℝ) • (gradHat f k : L2C) ξ

def FreqTrConjSym : Prop := ∀ g : L2R, reflConj (freqTrR (complexify g)) = freqTrR (complexify g)

/-- A smooth symbol with compact support that vanishes near the origin, is conjugate symmetric and
is orthogonal to `ξ`. -/
def IsNiceSymbol (m : Space → Coef) : Prop :=
  ContDiff ℝ ∞ m ∧ HasCompactSupport m ∧ (∃ r > 0, ∀ ξ : Space, ‖ξ‖ < r → m ξ = 0) ∧
    (∀ ξ, m (-ξ) = conjVec (m ξ)) ∧ (∀ ξ, ∑ i : Fin 3, ((ξ i : ℝ) : ℂ) * m ξ i = 0)

def NiceDense : Prop :=
  ∀ χ ψ : X, IsSspOf χ ψ → ∀ ε > 0, ∃ m, IsNiceSymbol m ∧
    (eLpNorm (fun ξ => m ξ - (χ : L2C) ξ) 2 volume).toReal < ε ∧
    (eLpNorm (fun ξ => sspFactor ξ • m ξ - (ψ : L2C) ξ) 2 volume).toReal < ε

def NiceApprox : Prop :=
  ∀ m, IsNiceSymbol m → ∀ ε > 0, ∃ φ, IsTestField φ ∧
    (eLpNorm (fun ξ => (embedX φ : L2C) ξ - m ξ) 2 volume).toReal < ε ∧
    (eLpNorm (fun ξ => (embedX (negSsp φ) : L2C) ξ - sspFactor ξ • m ξ) 2 volume).toReal < ε

def FreqTrL1L2 : Prop :=
  ∀ g : Space → Coef, MemLp g 1 volume → MemLp g 2 volume →
    (freqTrL2 (toLpOrZero 2 g) : Space → Coef) =ᵐ[volume] FourierTransform.fourier g

def FreqTrInvL1L2 : Prop :=
  ∀ g : Space → Coef, MemLp g 1 volume → MemLp g 2 volume →
    (freqTrL2.symm (toLpOrZero 2 g) : Space → Coef) =ᵐ[volume] FourierTransform.fourierInv g

def projX : L2C →L[ℝ] X := Sig.orthogonalProjectionOnto

def heatDivFree (τ : ℝ) : L2R →L[ℝ] X :=
  projX ∘L fieldOp id (fun ξ => phiFactor τ ξ • ContinuousLinearMap.id ℝ Coef) ∘L freqTrR ∘L complexify

def advectTest (φ : Space → Space) (v : X) : L2R :=
  toLpOrZero 2 (fun x => ∑ j : Fin 3, (φ x j • (partialX j v : Space → Space) x +
    (velocity v : Space → Space) x j • partialField φ j x))

def BilinTestFormula : Prop :=
  ∀ φ, IsTestField φ → ∀ τ, 0 < τ → ∀ v : X,
    bilinX τ (embedX φ) v = -(1 / 2 : ℝ) • heatDivFree τ (advectTest φ v)

def VelocityInjective : Prop := ∀ x : X, (velocity x : Space → Space) =ᵐ[volume] 0 → x = 0

def VelocityRotate : Prop :=
  ∀ (R : Space ≃ₗᵢ[ℝ] Space) (x : X),
    (velocity (rotX R x) : Space → Space) =ᵐ[volume] pushForward R (velocity x : Space → Space)

def VelocityDilate : Prop :=
  ∀ μ, 0 < μ → ∀ x : X,
    (velocity (dilX μ x) : Space → Space) =ᵐ[volume] dilateField μ (velocity x : Space → Space)

end Breakdown.Freq

/-! ### Lemmas shared by several modules -/

namespace Breakdown.Freq

section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

/-- Assume `FieldOpRealized`, the almost everywhere formula for the operators `fieldOp E F`. For
every linear isometry `R` of `ℝ³`, `rotL2 R` is realized by `ξ ↦ R.symm ξ` and the constant
family `rotC R`: for every `f` in `L²(ℝ³; ℂ³)`, `rotL2 R f` is almost everywhere
`ξ ↦ rotC R (f (R.symm ξ))`. -/
theorem rotL2_realized (h1 : FieldOpRealized) (R : Space ≃ₗᵢ[ℝ] Space) :
    IsRealizedBy (rotL2 R) (fun ξ => R.symm ξ) (fun _ => rotC R) :=
  h1 R.symm.toContinuousLinearEquiv (fun _ => rotC R) ‖rotC R‖ aestronglyMeasurable_const (fun _ => le_rfl)

/-- Assume `FieldOpRealized`, the almost everywhere formula for the operators `fieldOp E F`. If
`s : ℝ³ → ℂ` is measurable with `‖s ξ‖ ≤ 1` for every `ξ`, then for every `f` in `L²(ℝ³; ℂ³)`,
`fieldOp id (fun ξ => cmul (s ξ)) f` is almost everywhere `ξ ↦ s ξ • f ξ`. -/
theorem symbol_ae (h1 : FieldOpRealized) (s : Space → ℂ) (hs : Measurable s)
    (hb : ∀ ξ, ‖s ξ‖ ≤ 1) (f : L2C) :
    (fieldOp id (fun ξ => cmul (s ξ)) f : Space → Coef) =ᵐ[volume] fun ξ => s ξ • f ξ := by
  have hm : AEStronglyMeasurable (fun ξ => cmul (s ξ)) volume :=
    (continuous_cmul.measurable.comp hs).aestronglyMeasurable
  exact h1 (ContinuousLinearEquiv.refl ℝ Space) _ 1 hm (fun ξ => (norm_cmul_le _).trans (hb ξ)) f

/-- Assume `FieldOpRealized`, the almost everywhere formula for the operators `fieldOp E F`. If
`m : ℝ³ → ℝ` is continuous with `|m ξ| ≤ C` for every `ξ`, then for every `f` in `L²(ℝ³; ℂ³)`,
`fieldOp id (fun ξ => m ξ • ContinuousLinearMap.id ℝ Coef) f` is almost everywhere
`ξ ↦ m ξ • f ξ`. -/
theorem scalar_ae (h1 : FieldOpRealized) {m : Space → ℝ} (hm : Continuous m) {C : ℝ}
    (hC : ∀ ξ, |m ξ| ≤ C) (f : L2C) :
    (fieldOp id (fun ξ => m ξ • ContinuousLinearMap.id ℝ Coef) f : Space → Coef) =ᵐ[volume]
      fun ξ => m ξ • f ξ := by
  have hF : AEStronglyMeasurable (fun ξ => m ξ • ContinuousLinearMap.id ℝ Coef) volume :=
    (hm.smul continuous_const).aestronglyMeasurable
  have hB : ∀ ξ, ‖m ξ • ContinuousLinearMap.id ℝ Coef‖ ≤ C := by
    intro ξ
    calc ‖m ξ • ContinuousLinearMap.id ℝ Coef‖ ≤ ‖m ξ‖ * ‖ContinuousLinearMap.id ℝ Coef‖ :=
          norm_smul_le _ _
      _ ≤ |m ξ| * 1 := by
          rw [Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)
      _ ≤ C := by rw [mul_one]; exact hC ξ
  have := h1 (ContinuousLinearEquiv.refl ℝ Space) _ C hF hB f
  simpa [ContinuousLinearEquiv.coe_refl'] using this

/-- Assume `VelocityExists`, that is, some continuous linear map `V` from `X` to `L⁶(ℝ³; ℝ³)`
satisfies `VelocitySpec V`. Then `velocity` satisfies it: for every test field `φ`,
`velocity (embedX φ) = toLpOrZero 6 φ`. -/
theorem velocity_spec (h1 : VelocityExists) : VelocitySpec Freq.velocity := by
  have hv : Freq.velocity = h1.choose := by unfold Freq.velocity; exact dite_eq_left h1
  rw [hv]
  exact h1.choose_spec

end

section

open MeasureTheory Set Real
open scoped ENNReal ContDiff FourierTransform

/-- Assume `FieldOpRealized`, the almost everywhere formula for the operators `fieldOp E F`. For
every `g` in `L²(ℝ³; ℂ³)`, `reflConj g` is almost everywhere `ξ ↦ conjVec (g (-ξ))`, the
coordinatewise conjugate of the value of `g` at `-ξ`. -/
theorem reflConj_ae (h1 : FieldOpRealized) (g : L2C) :
    (reflConj g : Space → Coef) =ᵐ[volume] fun ξ => conjVec (g (-ξ)) :=
  h1 (ContinuousLinearEquiv.neg ℝ) (fun _ => conjVec) ‖conjVec‖ aestronglyMeasurable_const
    (fun _ => le_rfl) g

/-- Assume `FieldOpRealized`, the almost everywhere formula for the operators `fieldOp E F`. For
every `g` in `L²(ℝ³; ℂ³)`, `fieldOp id longitudinal g` is almost everywhere
`ξ ↦ longitudinal ξ (g ξ)`. The family `longitudinal` is almost everywhere strongly measurable
and `‖longitudinal ξ‖ ≤ 1` for every `ξ`. -/
theorem longitudinal_ae (h1 : FieldOpRealized) (g : L2C) :
    (fieldOp id longitudinal g : Space → Coef) =ᵐ[volume] fun ξ => longitudinal ξ (g ξ) :=
  h1 (ContinuousLinearEquiv.refl ℝ Space) longitudinal 1 aesm_longitudinal norm_longitudinal_le g

/-- Assume `FieldOpRealized`, the almost everywhere formula for the operators `fieldOp E F`. For
every index `k` and every `g` in `L²(ℝ³; ℂ³)`, `fieldOp id (fun ξ => cmul (gradSymbol k ξ)) g`
is almost everywhere `ξ ↦ gradSymbol k ξ • g ξ`. The symbol is measurable and has modulus at
most one. -/
theorem gradOp_ae (h1 : FieldOpRealized) (k : Fin 3) (g : L2C) :
    (fieldOp id (fun ξ => cmul (gradSymbol k ξ)) g : Space → Coef) =ᵐ[volume]
      fun ξ => gradSymbol k ξ • g ξ :=
  h1 (ContinuousLinearEquiv.refl ℝ Space) (fun ξ => cmul (gradSymbol k ξ)) 1
    (continuous_cmul.comp_aestronglyMeasurable (measurable_gradSymbol k).aestronglyMeasurable)
    (fun ξ => (norm_cmul_le _).trans (gradSymbol_norm_le k ξ)) g

/-- Assume `FieldOpRealized`, the almost everywhere formula for the operators `fieldOp E F`. If
`T : ℝ³ → (ℂ³ →L[ℝ] ℂ³)` is almost everywhere strongly measurable with `‖T ξ‖ ≤ C` for every
`ξ`, then for every `f` in `L²(ℝ³; ℂ³)`, `fieldOp id T f` is almost everywhere
`ξ ↦ T ξ (f ξ)`. This is the hypothesis for the identity map of `ℝ³`. -/
theorem fieldOp_id_ae (h3 : FieldOpRealized) {T : Space → Coef →L[ℝ] Coef} {C : ℝ}
    (hT : AEStronglyMeasurable T volume) (hC : ∀ ξ, ‖T ξ‖ ≤ C) (f : L2C) :
    (fieldOp id T f : Space → Coef) =ᵐ[volume] fun ξ => T ξ (f ξ) :=
  h3 (ContinuousLinearEquiv.refl ℝ Space) T C hT hC f

end

section

open MeasureTheory Set Real SchwartzMap FourierTransform
open scoped ENNReal ContDiff

/-- Assume `FieldOpRealized`, the almost everywhere formula for the operators `fieldOp E F`. For
every index `k` and every `f` in `L²(ℝ³; ℂ³)`, `fieldOp id (fun ξ => cmul (gradSymbol k ξ)) f`
is almost everywhere `ξ ↦ cmul (gradSymbol k ξ) (f ξ)`. -/
theorem ofgrad_fieldOp_ae (h6 : FieldOpRealized) (k : Fin 3) (f : L2C) :
    (fieldOp id (fun ξ => cmul (gradSymbol k ξ)) f : Space → Coef) =ᵐ[volume]
      fun ξ => cmul (gradSymbol k ξ) (f ξ) :=
  h6 (ContinuousLinearEquiv.refl ℝ Space) (fun ξ => cmul (gradSymbol k ξ)) 1
    (ofgrad_symbol_meas k) (ofgrad_symbol_bound k) f

/-- Assume `VelocityExists`, that is, some continuous linear map `V` satisfies `VelocitySpec V`.
If `φ` is a test field (smooth, compactly supported, divergence free), then
`velocity (embedX φ)` agrees with `φ` almost everywhere. Indeed
`velocity (embedX φ) = toLpOrZero 6 φ`, and `φ` is in `L⁶`. -/
theorem velocity_test (h1 : VelocityExists) {φ : Space → Space} (hφ : IsTestField φ) :
    (Freq.velocity (embedX φ) : Space → Space) =ᵐ[volume] φ := by
  have hspec : Freq.VelocitySpec Freq.velocity := by
    have h1' : ∃ V, Freq.VelocitySpec V := h1
    unfold Freq.velocity
    rw [dite_eq_left h1']
    exact h1'.choose_spec
  rw [hspec φ hφ]
  have hm : MemLp φ 6 volume := hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  unfold toLpOrZero
  rw [dite_eq_left hm]
  exact hm.coeFn_toLp

end

end Breakdown.Freq

namespace Breakdown.Freq.Internal

open MeasureTheory Set Real in
open scoped ENNReal ContDiff in
/-- Assume `BilinExists`, that is, for every `τ > 0` some `B` satisfies `BilinSpec τ B`. Then for
every `τ > 0`, `bilinX τ` satisfies `BilinSpec τ`:
`inner ℝ (bilinX τ u v) ψ = bilinForm τ u v ψ` for all `u`, `v`, `ψ` in `X`. -/
theorem bilinX_spec (h1 : BilinExists) {τ : ℝ} (hτ : 0 < τ) : Freq.BilinSpec τ (bilinX τ) := by
  have h : 0 < τ ∧ ∃ B, Freq.BilinSpec τ B := ⟨hτ, h1 τ hτ⟩
  rw [bilinX, dite_eq_left h]
  exact h.2.choose_spec

open MeasureTheory Set Real in
open scoped ENNReal ContDiff FourierTransform in
/-- Assume `FieldOpRealized`, the almost everywhere formula for the operators `fieldOp E F`. For
every `f : ℝ³ → ℝ³`, the symbol `ofGrad f` is almost everywhere
`ξ ↦ ∑ k, gradSymbol k ξ • gradHat f k ξ`, where `gradHat f k` is the Fourier transform of the
complexification of `toLpOrZero 2 (partialField f k)`. -/
theorem ofGrad_ae (h1 : FieldOpRealized) (f : Space → Space) :
    (Freq.ofGrad f : Space → Coef) =ᵐ[volume]
      fun ξ => ∑ k : Fin 3, gradSymbol k ξ • (gradHat f k : Space → Coef) ξ := by
  have he : Freq.ofGrad f = ∑ k : Fin 3, Freq.fieldOp id (fun ξ => cmul (gradSymbol k ξ)) (gradHat f k) := rfl
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
      (fun k : Fin 3 => Freq.fieldOp id (fun ξ => cmul (gradSymbol k ξ)) (gradHat f k)),
    ae_all_iff.2 fun k : Fin 3 => gradOp_ae h1 k (gradHat f k)] with ξ hs hk
  rw [he, hs, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => hk k

end Breakdown.Freq.Internal
