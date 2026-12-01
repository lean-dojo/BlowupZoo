/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.Defs
public import NavierStokes.Unforced.Uniqueness.RegCurve
public import PDE.Analysis.Complex.Definitions

/-!
# Statements for the regularity of an orbit, and the reduction of the first statement

The regularity of an orbit is stated here on the Fourier side: the symbol `symX x`, the Sobolev
norms `homSob k x`, the derivatives in `X` (`IsDerivX`), and one proposition for each lemma.
`Breakdown.FarField.smoothFieldOfOrbit_of_symbolCalculus` shows that if 29 of these propositions
hold, then every orbit is the velocity of a smooth field with a pressure (`SmoothFieldOfOrbit`). The
propositions are proved in the other modules of the folder, and
`Breakdown.FarField.smoothFieldOfOrbit_holds` of `NavierStokes.Unforced.CertTorus.SmoothFieldClosed`
supplies the 29 proofs.

## Motivation

The first statement of the folder says that every orbit of the flow in self-similar
variables, a curve in the space `X`, is the velocity of a smooth field with a pressure. Its
proof is a regularity theory for mild solutions on the Fourier side. This module defines the
objects of that theory, states its propositions, one per lemma, and proves that they give the
statement. It serves the regularity of an orbit in the proof that a weak profile gives a
profile, on the way from a cell system to the statement on the torus (question `unforced`).

## The idea

An element `x` of `X` is a function `symX x` of the frequency `ξ`, and its velocity has the
symbol `velSymbol x ξ = (2π|ξ|)⁻¹ symX x ξ`, after a symmetrization and a projection. The
regularity of `x` is measured by `homSob k x = ∫ |ξ|^{2k} |symX x|²`, or by the existence in `X`
of the derivatives `∂^α x`, whose symbol is the monomial `Π (2πi ξ_{αₗ})` times the symbol of
`x`. The plan has four parts. First, a calculus of derivatives in `X`: they commute with the
heat flow and with integrals in time, pass to limits, and satisfy the Leibniz rule for the
bilinear term, which comes from translations. Second, a local gain: the Picard iterates of a
mild solution, hence the solution, gain one derivative on a short interval with the rate
`(t - a)^{-1/2}`; iterating gives all Sobolev norms after any positive time. Third, the
Duhamel formula on symbols makes the velocity symbol a differentiable curve in weighted `L¹`
spaces, and such a curve gives a smooth classical solution with a pressure. Fourth, an orbit
is carried to mild solutions on windows of time by dilations, and the result is carried back.

## Main results

* **definition** `Breakdown.FarField.symX`, `Breakdown.FarField.homSob`,
  `Breakdown.FarField.IsSmoothX`, `Breakdown.FarField.IsHomSobolevCurve`: the symbol, the
  homogeneous Sobolev norm, finiteness of all these norms, and a curve that has a finite norm
  of order `k` at each time of a set and is continuous in that norm.
* **definition** `Breakdown.FarField.velSymbol`, `Breakdown.FarField.orbitField`,
  `Breakdown.FarField.orbitPressure`: the velocity symbol, and the field and the pressure of
  an orbit as inverse Fourier transforms.
* **definition** `Breakdown.FarField.IsDerivX`, `Breakdown.FarField.shiftX`,
  `Breakdown.FarField.fixedPointIter`: `y` is the derivative `∂^α x`; the translation by `h`
  on `X`; the Picard iterates of the Duhamel formula from a datum at the time `a`.
* **definition** `Breakdown.FarField.LocalGain`, `Breakdown.FarField.MildSmoothing`: the
  local gain of one derivative for mild solutions, and the statement that a mild solution on
  `[a, b]` is a curve in every Sobolev class on `[a', b]` for `a < a'`.
* **definition** `Breakdown.FarField.OrbitSmooth`, `Breakdown.FarField.OrbitDerivBound`,
  `Breakdown.FarField.OrbitTail`: for an orbit, the field and the pressure are smooth and
  solve the profile equations; the derivatives of the field up to the order three are bounded;
  the field tends to zero at infinity uniformly in time.
* **all** `Breakdown.FarField.smoothFieldOfOrbit_of_regularity`: `OrbitSmooth`,
  `OrbitDerivBound`, `OrbitTail`, `VelocityOfSymbol`, `RotateSymbol` and `PressureGradL2`
  imply `SmoothFieldOfOrbit`.
* **all** `Breakdown.FarField.smoothFieldOfOrbit_of_symbolCalculus`: `SmoothFieldOfOrbit`
  from 29 propositions of this module.

There are 39 further declarations: the monomial `monoSymbol`, the propositions of the four
parts of the plan (among them `HomWiener`, `DerivSobolev`, `DerivAlgebra`, `DerivHeat`,
`DerivIntegral`, `DerivClosed`, `ShiftCovariance`, `DiffQuotient`, `BilinLeibniz`,
`PicardConverges`, `PicardDerivBound`, `MildRestrict`, `DuhamelSymbolAe`, `SymbolCurve`,
`WienerSolution`, `DilateSymbol`, `RotateSymbol`, `WindowResidual`, `OrbitWindows`), the
implications between them stated as propositions, and one identity for the rotation.

* **general lemma** `Breakdown.FarField.continuous_monoSymbol`,
  `Breakdown.FarField.conj_monoSymbol_neg`, `Breakdown.FarField.picardIter_self`,
  `Breakdown.FarField.symX_sub`, `Breakdown.FarField.sig_ae` and 1 more, in the last section of the
  file: basic facts that several modules use. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.CertTorus.Defs` and
`NavierStokes.Unforced.Uniqueness.RegCurve`, which provides the weighted `L¹` spaces and the
symbols of the regularity theory of the folder `Uniqueness`. Twenty-five modules import it.
Each proposition is proved in the module of the same name, and
`NavierStokes.Unforced.CertTorus.SmoothFieldClosed` supplies the 29 hypotheses of
`smoothFieldOfOrbit_of_symbolCalculus`.

## What stays open

Apart from the two reductions and the basic lemmas of its last section, the module only states
propositions. All of them are proved in the folder. -/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real Filter
open scoped ContDiff ENNReal Topology

noncomputable section

namespace Breakdown.FarField

open Freq SmoothFlow

def symX (x : X) : Space → Coef := ((x : L2C) : Space → Coef)

def homSob (k : ℕ) (x : X) : ℝ≥0∞ := homNormSq k (symX x)

def IsSmoothX (x : X) : Prop := ∀ k, homSob k x < ⊤

def IsHomSobolevCurve (k : ℕ) (u : ℝ → X) (S : Set ℝ) : Prop :=
  (∀ t ∈ S, homSob k (u t) < ⊤) ∧
    ∀ t₀ ∈ S, Tendsto (fun t => homSob k (u t - u t₀)) (𝓝[S] t₀) (𝓝 0)

def velSymbol (x : X) (ξ : Space) : Coef :=
  ((2 * π * ‖ξ‖)⁻¹ : ℝ) • divFreeC ξ ((1 / 2 : ℝ) • (symX x ξ + conjVec (symX x (-ξ))))

def monoSymbol {n : ℕ} (α : Fin n → Fin 3) (ξ : Space) : ℂ :=
  ∏ i, (((2 * π * ξ (α i) : ℝ) : ℂ) * Complex.I)

def IsDerivX {n : ℕ} (α : Fin n → Fin 3) (x y : X) : Prop :=
  ∀ᵐ ξ ∂volume, symX y ξ = monoSymbol α ξ • symX x ξ

def shiftX (h : Space) : X →L[ℝ] X :=
  restrictX (fieldOp id (fun ξ => cmul (Complex.exp (-(((2 * π * inner ℝ h ξ : ℝ)) : ℂ) * Complex.I))))

def fixedPointIter (x : X) (a : ℝ) : ℕ → ℝ → X
  | 0, t => heatX (t - a) x
  | n + 1, t => heatX (t - a) x + ∫ s in a..t, bilinX (t - s) (fixedPointIter x a n s) (fixedPointIter x a n s)

def orbitField (w : ℝ → X) (s : ℝ) (y : Space) : Space := physField (velSymbol (w s)) y

def orbitPressure (w : ℝ → X) (s : ℝ) (y : Space) : ℝ :=
  physScalar (pressureSymbol (velSymbol (w s))) y

def HomWiener : Prop :=
  ∀ k : ℕ, ∃ C : ℝ, ∀ x : X,
    ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖) ^ k) * ‖velSymbol x ξ‖ₑ ≤
      ENNReal.ofReal C * (homSob 0 x + homSob (k + 1) x) ^ (1 / 2 : ℝ)

def VelocityOfSymbol : Prop :=
  ∀ x : X, IsSmoothX x → (velocity x : Space → Space) =ᵐ[volume] physField (velSymbol x)

def VelocityOfSymbolOfWiener : Prop := HomWiener → VelocityOfSymbol

def BilinSymbol : Prop :=
  ∀ τ : ℝ, 0 < τ → ∀ u : X, IsSmoothX u →
    ∀ᵐ ξ ∂volume, symX (bilinX τ u u) ξ =
      ((2 * π * ‖ξ‖ * heatSymbol τ ξ : ℝ) : ℂ) • nonlinSymbol (velSymbol u) ξ

def BilinSymbolOfVelocity : Prop := HomWiener → VelocityOfSymbol → BilinSymbol

def DerivSobolev : Prop :=
  ∀ n : ℕ, ∃ C : ℝ, ∀ x : X,
    (homSob n x < ⊤ → ∀ α : Fin n → Fin 3, ∃ y, IsDerivX α x y) ∧
    ∀ B : ℝ, (∀ α : Fin n → Fin 3, ∃ y, IsDerivX α x y ∧ ‖y‖ ≤ B) →
      homSob n x ≤ ENNReal.ofReal (C * B ^ 2)

def DerivAlgebra : Prop :=
  (∀ (n : ℕ) (α : Fin n → Fin 3) (x y y' : X), IsDerivX α x y → IsDerivX α x y' → y = y') ∧
  (∀ (α : Fin 0 → Fin 3) (x : X), IsDerivX α x x) ∧
  (∀ (n : ℕ) (α : Fin n → Fin 3) (x y x' y' : X) (c : ℝ), IsDerivX α x y → IsDerivX α x' y' →
      IsDerivX α (x + c • x') (y + c • y')) ∧
  (∀ (n : ℕ) (α : Fin n → Fin 3) (σ : Equiv.Perm (Fin n)) (x y : X),
      IsDerivX α x y → IsDerivX (α ∘ σ) x y) ∧
  ∀ (m n : ℕ) (α : Fin m → Fin 3) (β : Fin n → Fin 3) (x y z : X),
    IsDerivX α x y → IsDerivX β y z → IsDerivX (Fin.append α β) x z

def DerivHeat : Prop :=
  (∀ (n : ℕ) (α : Fin n → Fin 3) (t : ℝ) (x y : X), IsDerivX α x y →
      IsDerivX α (heatX t x) (heatX t y)) ∧
  ∀ n : ℕ, ∃ C : ℝ, ∀ (α : Fin n → Fin 3) (t : ℝ), 0 < t → ∀ x : X,
    ∃ y, IsDerivX α (heatX t x) y ∧ ‖y‖ ≤ C * t ^ (-((n : ℝ) / 2)) * ‖x‖

def DerivIntegral : Prop :=
  ∀ (n : ℕ) (α : Fin n → Fin 3) (F G : ℝ → X) (a b : ℝ), a ≤ b →
    IntervalIntegrable F volume a b → IntervalIntegrable G volume a b →
    (∀ s ∈ Ioo a b, IsDerivX α (F s) (G s)) →
    IsDerivX α (∫ s in a..b, F s) (∫ s in a..b, G s)

def DerivClosed : Prop :=
  ∀ (n : ℕ) (α : Fin n → Fin 3) (x : X) (xs ys : ℕ → X) (B : ℝ),
    Tendsto xs atTop (𝓝 x) → (∀ m, IsDerivX α (xs m) (ys m)) → (∀ m, ‖ys m‖ ≤ B) →
    ∃ y, IsDerivX α x y ∧ ‖y‖ ≤ B

def ShiftCovariance : Prop :=
  ∀ τ : ℝ, 0 < τ → ∀ (h : Space) (u v : X),
    bilinX τ (shiftX h u) (shiftX h v) = shiftX h (bilinX τ u v)

def DiffQuotient : Prop :=
  ∀ (j : Fin 3) (x y : X), IsDerivX ![j] x y ↔
    Tendsto (fun t : ℝ => t⁻¹ • (shiftX (-(t • unitVector j)) x - x)) (𝓝[≠] 0) (𝓝 y)

def BilinLeibniz : Prop :=
  ∀ τ : ℝ, 0 < τ → ∀ (j : Fin 3) (u u' v v' : X), IsDerivX ![j] u u' → IsDerivX ![j] v v' →
    IsDerivX ![j] (bilinX τ u v) (bilinX τ u' v + bilinX τ u v')

def BilinLeibnizOfShift : Prop := ShiftCovariance → DiffQuotient → BilinLeibniz

def PicardConverges : Prop :=
  ∀ M : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ (u : ℝ → X) (a b : ℝ), a < b → IsMildX u a b →
    (∀ t ∈ Icc a b, ‖u t‖ ≤ M) →
    ∀ t ∈ Icc a (min b (a + δ)), Tendsto (fun n => fixedPointIter (u a) a n t) atTop (𝓝 (u t))

def PicardDerivBound : Prop :=
  ∀ (k : ℕ) (M : ℝ), ∃ δ B : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (x : X) (a : ℝ),
    (∀ m ≤ k, ∀ α : Fin m → Fin 3, ∃ y, IsDerivX α x y ∧ ‖y‖ ≤ M) →
    ∀ n : ℕ, ∀ t ∈ Ioc a (a + δ),
      (∀ m ≤ k, ∀ α : Fin m → Fin 3, ∃ y, IsDerivX α (fixedPointIter x a n t) y ∧ ‖y‖ ≤ B) ∧
      ∀ α : Fin (k + 1) → Fin 3,
        ∃ y, IsDerivX α (fixedPointIter x a n t) y ∧ ‖y‖ ≤ B * (t - a) ^ (-(1 / 2 : ℝ))

def PicardDerivBoundOfCalculus : Prop :=
  DerivAlgebra → DerivHeat → DerivIntegral → DiffQuotient → BilinLeibniz → PicardDerivBound

def LocalGain : Prop :=
  ∀ (k : ℕ) (M : ℝ), ∃ δ B : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (u : ℝ → X) (a b : ℝ), a < b → IsMildX u a b →
    (∀ t ∈ Icc a b, ‖u t‖ ≤ M) →
    (∀ m ≤ k, ∀ α : Fin m → Fin 3, ∃ y, IsDerivX α (u a) y ∧ ‖y‖ ≤ M) →
    ∀ t ∈ Ioc a (min b (a + δ)),
      (∀ m ≤ k, ∀ α : Fin m → Fin 3, ∃ y, IsDerivX α (u t) y ∧ ‖y‖ ≤ B) ∧
      ∀ α : Fin (k + 1) → Fin 3, ∃ y, IsDerivX α (u t) y ∧ ‖y‖ ≤ B * (t - a) ^ (-(1 / 2 : ℝ))

def LocalGainOfPicard : Prop := PicardConverges → PicardDerivBound → DerivClosed → LocalGain

def MildRestrict : Prop :=
  ∀ (u : ℝ → X) (a a' b : ℝ), IsMildX u a b → a ≤ a' → a' ≤ b → IsMildX u a' b

def MildSmoothing : Prop :=
  ∀ (u : ℝ → X) (a b : ℝ), a < b → IsMildX u a b →
    ∀ a' ∈ Ioo a b, ∀ k : ℕ, IsHomSobolevCurve k u (Icc a' b)

def MildSmoothingOfLocalGain : Prop := LocalGain → MildRestrict → DerivSobolev → MildSmoothing

def DuhamelSymbolAe : Prop :=
  ∀ (u : ℝ → X) (a b : ℝ), a < b → IsMildX u a b → (∀ k, IsHomSobolevCurve k u (Icc a b)) →
    ∀ t ∈ Icc a b, ∀ᵐ ξ ∂volume, velSymbol (u t) ξ =
      ((heatSymbol (t - a) ξ : ℝ) : ℂ) • velSymbol (u a) ξ +
        ∫ s in a..t, ((heatSymbol (t - s) ξ : ℝ) : ℂ) • nonlinSymbol (velSymbol (u s)) ξ

def DuhamelSymbolOfBilinSymbol : Prop := BilinSymbol → HomWiener → DuhamelSymbolAe

def SymbolCurve : Prop :=
  ∀ (u : ℝ → X) (a b : ℝ), a < b → IsMildX u a b → (∀ k, IsHomSobolevCurve k u (Icc a b)) →
    ∀ k : ℕ, ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun τ => toWeightL1 k (velSymbol (u τ)))
        (toWeightL1 k (timeDerivSymbol (velSymbol (u t)))) (Icc a b) t

def SymbolCurveOfDuhamel : Prop := DuhamelSymbolAe → HomWiener → SymbolCurve

def WienerSolution : Prop :=
  ∀ (F : ℝ → Space → Coef) (a b : ℝ), a < b →
    (∀ t ∈ Icc a b, IsSolenoidalSymbol (F t) ∧ ∀ k, MemLp (F t) 1 (weightL1Measure k)) →
    (∀ k, ∀ t ∈ Icc a b, HasDerivWithinAt (fun τ => toWeightL1 k (F τ))
      (toWeightL1 k (timeDerivSymbol (F t))) (Icc a b) t) →
    ContDiffOn ℝ ∞ (fun z : ℝ × Space => physField (F z.1) z.2) (Icc a b ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × Space => physScalar (pressureSymbol (F z.1)) z.2) (Icc a b ×ˢ univ) ∧
    (∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun τ => physField (F τ) x)
      (sumSecondPartialsAt (physField (F t)) x - advectionAt (physField (F t)) x -
        gradientAt (physScalar (pressureSymbol (F t))) x) t) ∧
    ∀ t ∈ Icc a b, ∀ x, divergenceAt (physField (F t)) x = 0

def DilateSymbol : Prop :=
  ∀ μ : ℝ, 0 < μ → ∀ x : X,
    (∀ k, homSob k (dilX μ x) = ENNReal.ofReal (μ ^ ((k : ℝ) + 1 / 2)) * homSob k x) ∧
    (∀ k, Tendsto (fun ν => homSob k (dilX ν x - dilX μ x)) (𝓝 μ) (𝓝 0) ∨ homSob k x = ⊤) ∧
    (IsSmoothX x → ∀ y, physField (velSymbol (dilX μ x)) y =
      Real.sqrt μ • physField (velSymbol x) (Real.sqrt μ • y)) ∧
    (IsSmoothX x → ∀ y, physScalar (pressureSymbol (velSymbol (dilX μ x))) y =
      μ * physScalar (pressureSymbol (velSymbol x)) (Real.sqrt μ • y))

def RotateSymbol : Prop :=
  ∀ (R : Space ≃ₗᵢ[ℝ] Space) (x : X),
    (∀ k, homSob k (rotX R x) = homSob k x) ∧
    (∀ k, ‖toWeightL1 k (velSymbol (rotX R x))‖ = ‖toWeightL1 k (velSymbol x)‖) ∧
    ∀ y, physField (velSymbol (rotX R x)) y = R (physField (velSymbol x) (R.symm y))

def WindowResidual : Prop :=
  ∀ (W : ℝ → Space → Space) (q : ℝ → Space → ℝ) (s₀ a b : ℝ), 0 ≤ a → a < b → b < 1 →
    ContDiffOn ℝ ∞ (fun z : ℝ × Space => physicalField W s₀ z.1 z.2) (Icc a b ×ˢ univ) →
    ContDiffOn ℝ ∞ (fun z : ℝ × Space =>
      (1 - z.1)⁻¹ * q (s₀ - Real.log (1 - z.1)) ((Real.sqrt (1 - z.1))⁻¹ • z.2)) (Icc a b ×ˢ univ) →
    (∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun τ => physicalField W s₀ τ x)
      (sumSecondPartialsAt (physicalField W s₀ t) x - advectionAt (physicalField W s₀ t) x -
        gradientAt (fun x' => (1 - t)⁻¹ * q (s₀ - Real.log (1 - t)) ((Real.sqrt (1 - t))⁻¹ • x')) x) t) →
    (∀ t ∈ Icc a b, ∀ x, divergenceAt (physicalField W s₀ t) x = 0) →
    ∀ s ∈ Ioo (s₀ - Real.log (1 - a)) (s₀ - Real.log (1 - b)), ∀ y,
      ContDiffAt ℝ ∞ (fun z : ℝ × Space => W z.1 z.2) (s, y) ∧
      ContDiffAt ℝ ∞ (fun z : ℝ × Space => q z.1 z.2) (s, y) ∧
      SimilarityResidual W q s y = 0 ∧ divergenceAt (W s) y = 0

def OrbitWindows : Prop :=
  ∀ (w : ℝ → X) (P : ℝ) (R : Space ≃ₗᵢ[ℝ] Space), realization.F.IsOrbit (realization.rot R) w P →
    ∀ s₀ T : ℝ, 0 < T → T < 1 → IsMildX (fun t => dilX (1 - t)⁻¹ (w (s₀ - Real.log (1 - t)))) 0 T

def PhysFieldDerivBound : Prop :=
  ∀ j : ℕ, ∃ C : ℝ, ∀ f : Space → Coef, MemLp f 1 (weightL1Measure j) → ∀ y,
    ‖iteratedFDeriv ℝ j (physField f) y‖ ≤ C * ‖toWeightL1 j f‖

def PressureGradL2 : Prop :=
  ∀ x : X, IsSmoothX x →
    MemLp (fun y => fderiv ℝ (physScalar (pressureSymbol (velSymbol x))) y) 2 volume

def PressureGradL2OfWiener : Prop := HomWiener → PressureGradL2

def OrbitSmooth : Prop :=
  ∀ (w : ℝ → X) (P : ℝ) (R : Space ≃ₗᵢ[ℝ] Space), realization.F.IsOrbit (realization.rot R) w P →
    (∀ s, IsSmoothX (w s)) ∧
    ContDiff ℝ ∞ (fun z : ℝ × Space => orbitField w z.1 z.2) ∧
    ContDiff ℝ ∞ (fun z : ℝ × Space => orbitPressure w z.1 z.2) ∧
    (∀ s y, SimilarityResidual (orbitField w) (orbitPressure w) s y = 0) ∧
    ∀ s y, divergenceAt (orbitField w s) y = 0

def OrbitSmoothOfWindows : Prop :=
  OrbitWindows → MildRestrict → MildSmoothing → SymbolCurve → WienerSolution → DilateSymbol →
    WindowResidual → HomWiener → OrbitSmooth

def OrbitHomSobolev : Prop :=
  ∀ (w : ℝ → X) (P : ℝ) (R : Space ≃ₗᵢ[ℝ] Space), realization.F.IsOrbit (realization.rot R) w P →
    ∀ k, IsHomSobolevCurve k w univ

def OrbitHomSobolevOfWindows : Prop := OrbitWindows → MildSmoothing → DilateSymbol → OrbitHomSobolev

def OrbitDerivBound : Prop :=
  ∀ (w : ℝ → X) (P : ℝ) (R : Space ≃ₗᵢ[ℝ] Space), realization.F.IsOrbit (realization.rot R) w P →
    ∃ C, UniformDerivBound (orbitField w) 3 C

def OrbitDerivBoundOfSymbolCurve : Prop :=
  OrbitHomSobolev → HomWiener → RotateSymbol → PhysFieldDerivBound → OrbitDerivBound

def OrbitTail : Prop :=
  ∀ (w : ℝ → X) (P : ℝ) (R : Space ≃ₗᵢ[ℝ] Space), realization.F.IsOrbit (realization.rot R) w P →
    TailVanishes (orbitField w)

def OrbitTailOfSymbolCurve : Prop := OrbitHomSobolev → HomWiener → RotateSymbol → OrbitTail

theorem realization_rot_eq (R : Space ≃ₗᵢ[ℝ] Space) : realization.rot R = rotX R := rfl

/-- `OrbitSmooth`, `OrbitDerivBound`, `OrbitTail`, `VelocityOfSymbol`, `RotateSymbol` and
`PressureGradL2` imply `SmoothFieldOfOrbit`. That is, for every orbit `w` of the realization, with
period `P` and isometry `R`, there are `W` and `q` with `IsSmoothOrbitField W q P R` and
`IsVelocityOf w W`. -/
theorem smoothFieldOfOrbit_of_regularity (hO : OrbitSmooth) (hD : OrbitDerivBound)
    (hT : OrbitTail) (hV : VelocityOfSymbol) (hR : RotateSymbol) (hQ : PressureGradL2) :
    SmoothFieldOfOrbit := by
  intro w P R hw
  obtain ⟨hs, hW, hq, hres, hdiv⟩ := hO w P R hw
  have hvel : IsVelocityOf w (orbitField w) := fun s => hV (w s) (hs s)
  refine ⟨orbitField w, orbitPressure w, ⟨hw.pos, hW, hq, hres, hdiv, ?_, ?_, hD w P R hw, hT w P R hw,
    fun s => hQ (w s) (hs s)⟩, hvel⟩
  · intro s y
    have hp := hw.periodic s
    rw [realization_rot_eq] at hp
    show physField (velSymbol (w (s + P))) y = R (physField (velSymbol (w s)) (R.symm y))
    rw [hp]
    exact (hR R (w s)).2.2 y
  · obtain ⟨s, hs0⟩ := hw.nonzero
    by_contra hcon
    simp only [not_exists, ne_eq, not_not] at hcon
    apply hs0
    apply velocityInjective_holds
    filter_upwards [hvel s] with y hy
    rw [hy]
    exact hcon s y

/-- If 29 propositions on the regularity of an orbit hold, then `SmoothFieldOfOrbit` holds. That is,
for every orbit `w` of the realization there are `W` and `q` with `IsSmoothOrbitField W q P R` and
`IsVelocityOf w W`. The 29 are propositions of `NavierStokes.Unforced.CertTorus.RegularStatements`,
some of them implications between propositions of that module, among them `HomWiener`,
`DerivAlgebra`, `PicardConverges`, `LocalGainOfPicard` and `OrbitWindows`. -/
theorem smoothFieldOfOrbit_of_symbolCalculus
    (hWi : HomWiener) (hVsW : VelocityOfSymbolOfWiener) (hBsV : BilinSymbolOfVelocity)
    (hDs : DerivSobolev) (hDa : DerivAlgebra) (hDh : DerivHeat) (hDi : DerivIntegral)
    (hDc : DerivClosed) (hSc : ShiftCovariance) (hDq : DiffQuotient) (hLs : BilinLeibnizOfShift)
    (hPc : PicardConverges) (hPs : PicardDerivBoundOfCalculus) (hLg : LocalGainOfPicard)
    (hMr : MildRestrict) (hMs : MildSmoothingOfLocalGain) (hDsS : DuhamelSymbolOfBilinSymbol)
    (hScS : SymbolCurveOfDuhamel) (hWs : WienerSolution) (hDl : DilateSymbol) (hRo : RotateSymbol)
    (hWr : WindowResidual) (hOw : OrbitWindows) (hPd : PhysFieldDerivBound)
    (hPgW : PressureGradL2OfWiener) (hOs : OrbitSmoothOfWindows) (hOh : OrbitHomSobolevOfWindows)
    (hOd : OrbitDerivBoundOfSymbolCurve) (hOt : OrbitTailOfSymbolCurve) : SmoothFieldOfOrbit := by
  have hVs : VelocityOfSymbol := hVsW hWi
  have hBs : BilinSymbol := hBsV hWi hVs
  have hL : BilinLeibniz := hLs hSc hDq
  have hPdb : PicardDerivBound := hPs hDa hDh hDi hDq hL
  have hLG : LocalGain := hLg hPc hPdb hDc
  have hMS : MildSmoothing := hMs hLG hMr hDs
  have hDA : DuhamelSymbolAe := hDsS hBs hWi
  have hSC : SymbolCurve := hScS hDA hWi
  have hOS : OrbitSmooth := hOs hOw hMr hMS hSC hWs hDl hWr hWi
  have hOH : OrbitHomSobolev := hOh hOw hMS hDl
  exact smoothFieldOfOrbit_of_regularity hOS (hOd hOH hWi hRo hPd) (hOt hOH hWi hRo) hVs hRo (hPgW hWi)

end Breakdown.FarField

/-! ### Lemmas shared by several modules -/

namespace Breakdown.FarField

open MeasureTheory Set Real Filter in
open scoped ContDiff ENNReal Topology in
/-- For `x` and `y` in `Freq.X`, `symX (x - y)` equals `symX x - symX y` almost everywhere on `ℝ³`.
-/
theorem symX_sub (x y : Freq.X) : symX (x - y) =ᵐ[volume] symX x - symX y := by
  unfold symX
  rw [Submodule.coe_sub]
  exact Lp.coeFn_sub _ _

open MeasureTheory Set Real Filter in
open scoped ENNReal in
/-- For every `α : Fin n → Fin 3` and every `ξ` in `ℝ³`, the complex conjugate of
`monoSymbol α (-ξ)` is `monoSymbol α ξ`. Each factor `(2 * π * ξ (α i)) * Complex.I` changes
sign under `ξ ↦ -ξ` and again under conjugation. -/
theorem conj_monoSymbol_neg {n : ℕ} (α : Fin n → Fin 3) (ξ : Space) :
    starRingEnd ℂ (monoSymbol α (-ξ)) = monoSymbol α ξ := by
  rw [monoSymbol, monoSymbol, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I, PiLp.neg_apply]
  push_cast
  ring

open MeasureTheory Set Real Filter in
open scoped ENNReal FourierTransform ComplexConjugate in
/-- For every `x` in `Freq.X` and almost every `ξ` in `ℝ³`, the function `symX x` of `x` satisfies
`symX x (-ξ) = Freq.conjVec (symX x ξ)` and `Freq.longitudinal ξ (symX x ξ) = 0`: the value at
`-ξ` is the complex conjugate of the value at `ξ`, whose component along `ξ` is zero. The two
conditions that define `Freq.X` in `L²` are read at almost every `ξ`. -/
theorem sig_ae (x : Freq.X) : ∀ᵐ ξ ∂(volume : Measure Space),
    symX x (-ξ) = Freq.conjVec (symX x ξ) ∧ Freq.longitudinal ξ (symX x ξ) = 0 := by
  have hx := x.2
  simp only [Freq.Sig, Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    _root_.sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero] at hx
  obtain ⟨h1, h2⟩ := hx
  have hr := Freq.fieldOpRealized (ContinuousLinearEquiv.neg ℝ) (fun _ => Freq.conjVec) ‖Freq.conjVec‖
    aestronglyMeasurable_const (fun _ => le_rfl) (x : Freq.L2C)
  have hl := Freq.fieldOpRealized (ContinuousLinearEquiv.refl ℝ Space) Freq.longitudinal 1
    Freq.aesm_longitudinal Freq.norm_longitudinal_le (x : Freq.L2C)
  filter_upwards [hr, hl, Lp.coeFn_zero Coef 2 volume] with ξ a b c
  change (Freq.reflConj (x : Freq.L2C) : Space → Coef) ξ = Freq.conjVec ((x : Freq.L2C) (-ξ)) at a
  change (Freq.fieldOp id Freq.longitudinal (x : Freq.L2C) : Space → Coef) ξ = Freq.longitudinal ξ ((x : Freq.L2C) ξ) at b
  rw [h1] at a
  rw [h2] at b
  refine ⟨?_, ?_⟩
  · unfold symX
    rw [a, Freq.conjVec_conjVec]
  · unfold symX
    rw [← b, c]
    rfl

open MeasureTheory Set Real Filter in
open scoped ENNReal Nat in
/-- For every `α : Fin n → Fin 3`, the symbol `monoSymbol α`, which sends `ξ` to the product
over `i` of `(2 * π * ξ (α i)) * Complex.I`, is continuous on `ℝ³`. Each factor is continuous. -/
theorem continuous_monoSymbol {n : ℕ} (α : Fin n → Fin 3) : Continuous (monoSymbol α) := by
  unfold monoSymbol
  exact continuous_finsetProd _ fun i _ => by fun_prop

open MeasureTheory Set Real Filter in
open scoped ENNReal Topology FourierTransform in
/-- For every `x` in `Freq.X` and almost every `ξ` in `ℝ³`, `Freq.conjVec (symX x (-ξ)) = symX x ξ`
and `Freq.longitudinal ξ (symX x ξ) = 0`. These are the two conditions that define the subspace
`Freq.X` of `L²`, read pointwise on the representative `symX x`. -/
theorem symX_ae_sig (x : Freq.X) :
    ∀ᵐ ξ ∂volume, Freq.conjVec (symX x (-ξ)) = symX x ξ ∧ Freq.longitudinal ξ (symX x ξ) = 0 := by
  have hx := (Freq.Internal.H1Consistency.mem_sig_iff (x : Freq.L2C)).1 x.2
  have h1 := Freq.reflConj_ae Freq.fieldOpRealized (x : Freq.L2C)
  have h2 := Freq.longitudinal_ae Freq.fieldOpRealized (x : Freq.L2C)
  rw [hx.1] at h1
  rw [hx.2] at h2
  filter_upwards [h1, h2, Lp.coeFn_zero Coef 2 (volume : Measure Space)] with ξ e1 e2 e3
  refine ⟨e1.symm, ?_⟩
  simp only [symX]
  rw [← e2, e3]
  rfl

open MeasureTheory Set Real Filter in
open scoped Topology in
/-- For every `x` in `Freq.X`, every real `a` and every `n : ℕ`, the iterate `fixedPointIter x a n`
takes the value `x` at time `a`. The heat operator at time zero is the identity, and the
integral over `a..a` is zero. -/
theorem picardIter_self (x : Freq.X) (a : ℝ) (n : ℕ) : fixedPointIter x a n a = x := by
  cases n <;> simp [fixedPointIter, Freq.heat_holds.1]

end Breakdown.FarField
