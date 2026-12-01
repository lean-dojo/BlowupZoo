/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.KernelStatements
public import NavierStokes.Unforced.Uniqueness.FundSolDefs

/-!
# Statements for the decay of the far field: the weighted operator, bootstraps, the pressure

The argument that a regular orbit field decays like `1/|y|`, with faster decay for its derivatives
and its pressure gradient, is stated here as propositions, one per lemma. The main definition is
`Breakdown.FarField.profileOp`, the operator `profileOp β F (s, y) = -∫₀^∞ (1 + τ)^{-β} kernelConv τ
(F_τ) (y) dτ` with `F_τ(z) = F(s - log(1 + τ), z/√(1 + τ))`. Each proposition is proved in the
module of the same name, and `NavierStokes.Unforced.CertTorus.DecayCompose` composes them into
`Breakdown.FarField.FarFieldDecay`.

## Motivation

A regular orbit field satisfies `W = profileBilin W W`. Why does it decay like `1/|y|`, with
its derivatives and its pressure gradient decaying faster? This module states the
propositions of the argument, one per lemma. It serves the decay of the far field, a step of
the proof that a weak profile gives a profile, which the chain from a cell system to the
statement on the torus uses (question `unforced`).

## The idea

The operator is `profileOp β F (s, y) = -∫₀^∞ (1 + τ)^{-β} kernelConv τ (F_τ) (y) dτ`, where
`F_τ(z) = F(s - log(1 + τ), z/√(1 + τ))`; `profileBilin a b` is `profileOp 1 (a ⊗ b)`. The
kernel is bounded by `C (|x| + √τ)⁻⁴`. So a tensor with `|F| ≤ A (1 + |z|)^{-γ}` is mapped to
a field bounded by `A` times `∫₀^∞ (1 + τ)^{-β} ∫ (|y - z| + √τ)⁻⁴ (1 + |z|/√(1 + τ))^{-γ}`.
The inner integral is split at `|z| = |y|/2`: inside this ball the kernel is small
(`nearMajorant`), outside it the weight is small (`farMajorant`). The outer integral then
gives the decay `|y|^{-min(γ, n + 1)}` for `β = 1 + n/2`. A derivative in `y` moves to `F` and
raises `β` by `1/2`, which is the source of the faster decay of the derivatives. The pressure
solves `-Δq = Σ ∂ᵢWⱼ ∂ⱼWᵢ`. A harmonic function whose gradient is square integrable has
gradient zero, so `∇q` is minus the Newtonian gradient of the source, and its decay is read
from a near part and a far part of that integral.

## Main results

* **definition** `Breakdown.FarField.profileOp`, `Breakdown.FarField.pairTensor`,
  `Breakdown.FarField.directionalTensor`: the operator above, the tensor `a(s) ⊗ b(s)`, and
  the derivative of a tensor in a direction `v`.
* **definition** `Breakdown.FarField.OpWeightedBound`: given the kernel bound, for `n ≤ 2` and
  `γ ≥ 0` with `γ ≠ 3`, `γ ≠ n + 1`, there is `K ≥ 0` such that a weighted bound `(γ, A)` of
  `F` gives the weighted bound `(min(γ, n + 1), K A)` of `profileOp (1 + n/2) F`.
* **definition** `Breakdown.FarField.NeumannDecay`: a measurable bounded `W` whose tail
  vanishes and which satisfies `W = profileOp 1 (W ⊗ W)` has a weighted bound with the
  exponent `3/4`.
* **definition** `Breakdown.FarField.DerivRepresentation`: for a regular orbit field,
  `∂_v W = profileOp (3/2) (∂_v (W ⊗ W))` and `∂_w ∂_v W = profileOp 2 (∂_w ∂_v (W ⊗ W))`.
* **definition** `Breakdown.FarField.FirstDerivBootstrap`,
  `Breakdown.FarField.SecondDerivBootstrap`: from these formulas and the bounds already known,
  weighted bounds of `∇W` with the exponent `2` and of `∇²W` with the exponent `3`.
* **definition** `Breakdown.FarField.PressureIdentification`: a smooth `q` with `-Δq = g`,
  `∇q` square integrable and `|g| ≤ A/(1 + |z|)⁴` has `∂ᵢq = -newtonGradientComp g i`.
* **definition** `Breakdown.FarField.NewtonNear`, `Breakdown.FarField.NewtonFar`: the part of
  the Newtonian gradient near `y`, for a source bounded by `A/(1 + |z|)⁴`, and the part far
  from `y`, for a source `Σ ∂ᵢ∂ⱼ f_{ij}` with `|∇ᵐf| ≤ A/(1 + |z|)^{2+m}`, `m ≤ 2`, are at most
  `C A/(1 + |y|)³`.
* **all** `Breakdown.FarField.profileBilin_eq_profileOp`:
  `profileBilin a b s y = profileOp 1 (pairTensor a b) s y`.

There are 32 further definitions: the shifted tensor, the weight integral and its two
majorants, the pressure source, the cutoffs, and the propositions `KernelMassBound`,
`RadialWeightBound`, `InnerSplitBound`, `OuterFarBound`, `OuterNearBound`,
`SmallTimeIntegrable`, `OpLinear`, `OpMeasurable`, `TensorWeight`, `KernelConvDeriv`,
`ProfileOpDeriv`, `PressureSumSecondPartials`, `PressureSourceDivDiv`, `PressureSourceBound`,
`TensorDerivDecay`, `HarmonicMeanValue`, `HarmonicGradientBound`, `TruncatedNewton`,
`NewtonFarIdentity`, `NewtonFarEstimate` and `ClassFormOfWeights`.

* **general lemma** `Breakdown.FarField.cutoff_one`, `Breakdown.FarField.cutoff_smooth`,
  `Breakdown.FarField.cutoff_zero`, in the last section of the file: basic facts that several
  modules use. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.CertTorus.KernelStatements` and the Newtonian
kernel of `NavierStokes.Unforced.Uniqueness.FundSolDefs`. Thirty modules import it. Each
proposition is proved in the module of the same name, for example
`NavierStokes.Unforced.CertTorus.OpWeightedBound` and
`NavierStokes.Unforced.CertTorus.NeumannDecay`. `NavierStokes.Unforced.CertTorus.DecayCompose`
composes them into `Breakdown.FarField.FarFieldDecay`.

## What stays open

Apart from the basic lemmas of its last section, the module only states propositions, apart from one
identity. Several of them are stated as implications from `LerayKernelBound`; the bound is proved in
`NavierStokes.Unforced.CertTorus.LerayKernelBound`. -/

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped ContDiff

noncomputable section

namespace Breakdown.FarField

def tensorShift (F : ℝ → Space → Fin 3 → Fin 3 → ℝ) (s τ : ℝ) : Space → Fin 3 → Fin 3 → ℝ :=
  fun z => F (s - Real.log (1 + τ)) ((Real.sqrt (1 + τ))⁻¹ • z)

def profileOp (β : ℝ) (F : ℝ → Space → Fin 3 → Fin 3 → ℝ) (s : ℝ) (y : Space) : Space :=
  -∫ τ in Ioi (0 : ℝ), (1 + τ) ^ (-β) • kernelConv τ (tensorShift F s τ) y

def pairTensor (a b : ℝ → Space → Space) : ℝ → Space → Fin 3 → Fin 3 → ℝ :=
  fun s => tensorField (a s) (b s)

def directionalTensor (F : ℝ → Space → Fin 3 → Fin 3 → ℝ) (v : Space) :
    ℝ → Space → Fin 3 → Fin 3 → ℝ :=
  fun s z => fderiv ℝ (F s) z v

def IsBoundedMeasurableTensor (F : ℝ → Space → Fin 3 → Fin 3 → ℝ) : Prop :=
  Measurable (fun p : ℝ × Space => F p.1 p.2) ∧ ∃ C : ℝ, ∀ s z, ‖F s z‖ ≤ C

def kernelWeightIntegral (γ τ : ℝ) (y : Space) : ℝ :=
  ∫ z, ((‖y - z‖ + Real.sqrt τ) ^ 4)⁻¹ * (1 + ‖z‖ / Real.sqrt (1 + τ)) ^ (-γ)

def farMajorant (γ τ R : ℝ) : ℝ :=
  (Real.sqrt τ)⁻¹ * min 1 ((Real.sqrt (1 + τ) / R) ^ γ)

def nearMajorant (γ τ R : ℝ) : ℝ :=
  R ^ 3 / (R + Real.sqrt τ) ^ 4 * min 1 ((Real.sqrt (1 + τ) / R) ^ min γ 3)

def pressureSource (W : ℝ → Space → Space) (s : ℝ) (y : Space) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    fderiv ℝ (W s) y (unitVector i) j * fderiv ℝ (W s) y (unitVector j) i

def divDivSource (f : Space → Fin 3 → Fin 3 → ℝ) (z : Space) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, iteratedFDeriv ℝ 2 (fun x => f x i j) z ![unitVector i, unitVector j]

def newtonGradientComp (g : Space → ℝ) (i : Fin 3) (y : Space) : ℝ :=
  ∫ z, FundSol.kernelGrad (y - z) i * g z

def ballCutoff (ρ : ℝ) (z : Space) : ℝ :=
  Real.smoothTransition (2 - ‖z‖ ^ 2 / ρ ^ 2)

def nearCutoff (y z : Space) : ℝ :=
  Real.smoothTransition (2 - 8 * ‖z - y‖ ^ 2 / (max 1 ‖y‖) ^ 2)

def KernelMassBound : Prop :=
  ∀ τ : ℝ, 0 < τ → ∀ y : Space,
    Integrable (fun z : Space => ((‖y - z‖ + Real.sqrt τ) ^ 4)⁻¹) ∧
      ∫ z, ((‖y - z‖ + Real.sqrt τ) ^ 4)⁻¹ ≤ 5 * (Real.sqrt τ)⁻¹

def RadialWeightBound : Prop :=
  ∀ γ : ℝ, 0 ≤ γ → γ ≠ 3 → ∃ C : ℝ, ∀ a r : ℝ, 0 < a → 0 < r →
    ∫ z in Metric.ball (0 : Space) r, (1 + ‖z‖ / a) ^ (-γ) ≤ C * r ^ 3 * min 1 ((a / r) ^ min γ 3)

def InnerSplitBound : Prop :=
  ∀ γ : ℝ, 0 ≤ γ → γ ≠ 3 → ∃ C : ℝ, ∀ τ : ℝ, 0 < τ → ∀ y : Space,
    Integrable (fun z : Space =>
      ((‖y - z‖ + Real.sqrt τ) ^ 4)⁻¹ * (1 + ‖z‖ / Real.sqrt (1 + τ)) ^ (-γ)) ∧
    kernelWeightIntegral γ τ y ≤ C * (Real.sqrt τ)⁻¹ ∧
    (1 ≤ ‖y‖ → kernelWeightIntegral γ τ y ≤ C * (farMajorant γ τ ‖y‖ + nearMajorant γ τ ‖y‖))

def OuterFarBound : Prop :=
  ∀ n : ℕ, n ≤ 2 → ∀ γ : ℝ, 0 ≤ γ → γ ≠ (n : ℝ) + 1 → ∃ K : ℝ, ∀ R : ℝ, 1 ≤ R →
    IntegrableOn (fun τ => (1 + τ) ^ (-(1 + (n : ℝ) / 2)) * farMajorant γ τ R) (Ioi 0) ∧
    ∫ τ in Ioi (0 : ℝ), (1 + τ) ^ (-(1 + (n : ℝ) / 2)) * farMajorant γ τ R
      ≤ K * R ^ (-min γ ((n : ℝ) + 1))

def OuterNearBound : Prop :=
  ∀ n : ℕ, n ≤ 2 → ∀ γ : ℝ, 0 ≤ γ → ∃ K : ℝ, ∀ R : ℝ, 1 ≤ R →
    IntegrableOn (fun τ => (1 + τ) ^ (-(1 + (n : ℝ) / 2)) * nearMajorant γ τ R) (Ioi 0) ∧
    ∫ τ in Ioi (0 : ℝ), (1 + τ) ^ (-(1 + (n : ℝ) / 2)) * nearMajorant γ τ R
      ≤ K * R ^ (-min γ ((n : ℝ) + 1))

def SmallTimeIntegrable : Prop :=
  ∀ n : ℕ, IntegrableOn (fun τ : ℝ => (1 + τ) ^ (-(1 + (n : ℝ) / 2)) * (Real.sqrt τ)⁻¹) (Ioi 0)

/-- The proposition that, if `LerayKernelBound`, the operator `profileOp` maps weighted bounds to
weighted bounds. For `n ≤ 2` and `γ ≥ 0` with `γ ≠ 3` and `γ ≠ n + 1` there is `K ≥ 0` such that
`WeightedBound F γ A` implies `WeightedBound (profileOp (1 + n / 2) F) (min γ (n + 1)) (K * A)`.
Here `WeightedBound a γ C` says that `(1 + ‖y‖) ^ γ * ‖a s y‖ ≤ C` for all `s`, `y`. -/
def OpWeightedBound : Prop :=
  LerayKernelBound → ∀ n : ℕ, n ≤ 2 → ∀ γ : ℝ, 0 ≤ γ → γ ≠ 3 → γ ≠ (n : ℝ) + 1 →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (F : ℝ → Space → Fin 3 → Fin 3 → ℝ) (A : ℝ), WeightedBound F γ A →
      WeightedBound (profileOp (1 + (n : ℝ) / 2) F) (min γ ((n : ℝ) + 1)) (K * A)

def OpLinear : Prop :=
  LerayKernelBound →
    (∀ β : ℝ, 1 ≤ β → ∀ F G : ℝ → Space → Fin 3 → Fin 3 → ℝ,
      IsBoundedMeasurableTensor F → IsBoundedMeasurableTensor G →
        ∀ s y, profileOp β (F + G) s y = profileOp β F s y + profileOp β G s y) ∧
    ∀ (β c : ℝ) (F : ℝ → Space → Fin 3 → Fin 3 → ℝ) (s : ℝ) (y : Space),
      profileOp β (c • F) s y = c • profileOp β F s y

def OpMeasurable : Prop :=
  ∀ (β : ℝ) (F : ℝ → Space → Fin 3 → Fin 3 → ℝ), Measurable (fun p : ℝ × Space => F p.1 p.2) →
    Measurable (fun p : ℝ × Space => profileOp β F p.1 p.2)

def TensorWeight : Prop :=
  ∀ (a b : ℝ → Space → Space) (γ γ' A B : ℝ), 0 ≤ γ → 0 ≤ γ' →
    WeightedBound a γ A → WeightedBound b γ' B → WeightedBound (pairTensor a b) (γ + γ') (A * B)

/-- The proposition that, if `LerayKernelBound`, a solution of `W = profileOp 1 (pairTensor W W)`
decays with the exponent `3 / 4`. For every measurable bounded `W` with `TailVanishes W` and
`W s y = profileOp 1 (pairTensor W W) s y` for all `s`, `y`, there is `A` with
`WeightedBound W (3 / 4) A`. That is, `(1 + ‖y‖) ^ (3 / 4) * ‖W s y‖ ≤ A` for all `s`, `y`. -/
def NeumannDecay : Prop :=
  LerayKernelBound → ∀ W : ℝ → Space → Space, Measurable (fun p : ℝ × Space => W p.1 p.2) →
    (∃ C : ℝ, ∀ s y, ‖W s y‖ ≤ C) → TailVanishes W →
      (∀ s y, W s y = profileOp 1 (pairTensor W W) s y) → ∃ A : ℝ, WeightedBound W (3 / 4) A

def KernelConvDeriv : Prop :=
  LerayKernelBound → ∀ τ : ℝ, 0 < τ → ∀ (G : Space → Fin 3 → Fin 3 → ℝ) (A : ℝ), ContDiff ℝ 1 G →
    (∀ z, ‖G z‖ ≤ A) → (∀ z, ‖fderiv ℝ G z‖ ≤ A) → ∀ y,
      DifferentiableAt ℝ (kernelConv τ G) y ∧
        ∀ v, fderiv ℝ (kernelConv τ G) y v = kernelConv τ (fun z => fderiv ℝ G z v) y

def ProfileOpDeriv : Prop :=
  LerayKernelBound → ∀ β : ℝ, 1 ≤ β → ∀ (F : ℝ → Space → Fin 3 → Fin 3 → ℝ) (A : ℝ),
    ContDiff ℝ 1 (fun p : ℝ × Space => F p.1 p.2) → (∀ s z, ‖F s z‖ ≤ A) →
      (∀ s z, ‖fderiv ℝ (F s) z‖ ≤ A) → ∀ s y,
        DifferentiableAt ℝ (profileOp β F s) y ∧
          ∀ v, fderiv ℝ (profileOp β F s) y v = profileOp (β + 1 / 2) (directionalTensor F v) s y

/-- The proposition that, if `LerayKernelBound`, the first two derivatives of a regular orbit field
are values of `profileOp`. For `IsRegularOrbitField W q P R`, `fderiv ℝ (W s) y v = profileOp (3 /
2) (directionalTensor (pairTensor W W) v) s y`. The second identity is `iteratedFDeriv ℝ 2 (W s) y
![w, v] = profileOp 2 (directionalTensor (directionalTensor (pairTensor W W) v) w) s y`. -/
def DerivRepresentation : Prop :=
  LerayKernelBound → ∀ (W : ℝ → Space → Space) (q : ℝ → Space → ℝ) (P : ℝ) (R : Space ≃ₗᵢ[ℝ] Space),
    IsRegularOrbitField W q P R → ∀ s y v,
      fderiv ℝ (W s) y v = profileOp (3 / 2) (directionalTensor (pairTensor W W) v) s y ∧
        ∀ w, iteratedFDeriv ℝ 2 (W s) y ![w, v] =
          profileOp 2 (directionalTensor (directionalTensor (pairTensor W W) v) w) s y

def FirstDerivBootstrap : Prop :=
  LerayKernelBound → ∀ W : ℝ → Space → Space, ContDiff ℝ ∞ (fun p : ℝ × Space => W p.1 p.2) →
    (∃ C : ℝ, UniformDerivBound W 2 C) → (∃ A : ℝ, WeightedBound W 1 A) →
      (∀ s y v, fderiv ℝ (W s) y v = profileOp (3 / 2) (directionalTensor (pairTensor W W) v) s y) →
        ∃ B : ℝ, WeightedBound (fun s y => fderiv ℝ (W s) y) 2 B

def SecondDerivBootstrap : Prop :=
  LerayKernelBound → ∀ W : ℝ → Space → Space, ContDiff ℝ ∞ (fun p : ℝ × Space => W p.1 p.2) →
    (∃ C : ℝ, UniformDerivBound W 2 C) → (∃ A : ℝ, WeightedBound W 1 A) →
      (∃ B : ℝ, WeightedBound (fun s y => fderiv ℝ (W s) y) 2 B) →
        (∀ s y v w, iteratedFDeriv ℝ 2 (W s) y ![w, v] =
          profileOp 2 (directionalTensor (directionalTensor (pairTensor W W) v) w) s y) →
          ∃ B : ℝ, WeightedBound (fun s y => iteratedFDeriv ℝ 2 (W s) y) 3 B

def PressureSumSecondPartials : Prop :=
  ∀ (W : ℝ → Space → Space) (q : ℝ → Space → ℝ) (P : ℝ) (R : Space ≃ₗᵢ[ℝ] Space),
    IsSmoothOrbitField W q P R → ∀ s y, FundSol.scalarSumSecondPartials (q s) y = -pressureSource W s y

def PressureSourceDivDiv : Prop :=
  ∀ (W : ℝ → Space → Space) (q : ℝ → Space → ℝ) (P : ℝ) (R : Space ≃ₗᵢ[ℝ] Space),
    IsSmoothOrbitField W q P R → ∀ s z, pressureSource W s z = divDivSource (pairTensor W W s) z

def PressureSourceBound : Prop :=
  ∀ W : ℝ → Space → Space, ContDiff ℝ ∞ (fun p : ℝ × Space => W p.1 p.2) →
    ∀ A : ℝ, WeightedBound (fun s y => fderiv ℝ (W s) y) 2 A →
      ∃ C : ℝ, ∀ s, ContDiff ℝ ∞ (pressureSource W s) ∧
        ∀ z, |pressureSource W s z| ≤ C / (1 + ‖z‖) ^ 4

def TensorDerivDecay : Prop :=
  ∀ W : ℝ → Space → Space, ContDiff ℝ ∞ (fun p : ℝ × Space => W p.1 p.2) →
    ∀ A₀ A₁ A₂ : ℝ, WeightedBound W 1 A₀ → WeightedBound (fun s y => fderiv ℝ (W s) y) 2 A₁ →
      WeightedBound (fun s y => iteratedFDeriv ℝ 2 (W s) y) 3 A₂ →
        ∃ A : ℝ, ∀ s, ContDiff ℝ 2 (pairTensor W W s) ∧
          ∀ m ≤ 2, ∀ z, ‖iteratedFDeriv ℝ m (pairTensor W W s) z‖ ≤ A / (1 + ‖z‖) ^ (2 + m)

def HarmonicMeanValue : Prop :=
  ∀ (g : Space → ℝ) (y : Space) (r : ℝ), 0 < r → ContDiff ℝ ∞ g →
    (∀ x ∈ Metric.ball y r, FundSol.scalarSumSecondPartials g x = 0) →
      ∀ ρ : ℝ, 0 < ρ → ρ < r → g y = ∫ z, FundSol.mollifier ρ (y - z) * g z

def HarmonicGradientBound : Prop :=
  ∃ C : ℝ, ∀ (g : Space → ℝ) (y : Space) (r : ℝ), 0 < r → ContDiff ℝ ∞ g →
    (∀ x ∈ Metric.ball y r, FundSol.scalarSumSecondPartials g x = 0) →
      ‖fderiv ℝ g y‖ ≤ C * r ^ (-(3 / 2 : ℝ)) *
        (∫ x in Metric.ball y r, ‖fderiv ℝ g x‖ ^ 2) ^ (1 / 2 : ℝ)

def TruncatedNewton : Prop :=
  ∀ (g : Space → ℝ) (A : ℝ), ContDiff ℝ ∞ g → (∀ z, |g z| ≤ A / (1 + ‖z‖) ^ 4) →
    (∃ C : ℝ, ∀ ρ : ℝ, 1 ≤ ρ → ∀ y,
      ‖fderiv ℝ (FundSol.potential (fun z => ballCutoff ρ z * g z)) y‖ ≤ C / (1 + ‖y‖) ^ 2) ∧
    ∀ (i : Fin 3) (y : Space),
      Tendsto (fun ρ : ℝ => fderiv ℝ (FundSol.potential (fun z => ballCutoff ρ z * g z)) y (unitVector i))
        atTop (𝓝 (newtonGradientComp g i y))

/-- The proposition that the gradient of a solution of the Poisson equation is given by the Newton
kernel. For smooth `q` and `g` with `FundSol.scalarSumSecondPartials q y = -g y`, `fderiv ℝ q`
square integrable and `|g z| ≤ A / (1 + ‖z‖) ^ 4`,
`fderiv ℝ q y (unitVector i) = -newtonGradientComp g i y` for all `i`, `y`. -/
def PressureIdentification : Prop :=
  ∀ (q g : Space → ℝ) (A : ℝ), ContDiff ℝ ∞ q → ContDiff ℝ ∞ g →
    (∀ y, FundSol.scalarSumSecondPartials q y = -g y) → MemLp (fun y => fderiv ℝ q y) 2 volume →
      (∀ z, |g z| ≤ A / (1 + ‖z‖) ^ 4) →
        ∀ (i : Fin 3) (y : Space), fderiv ℝ q y (unitVector i) = -newtonGradientComp g i y

def NewtonNear : Prop :=
  ∃ C : ℝ, ∀ (g : Space → ℝ) (A : ℝ), Continuous g → (∀ z, |g z| ≤ A / (1 + ‖z‖) ^ 4) →
    ∀ (i : Fin 3) (y : Space),
      Integrable (fun z => FundSol.kernelGrad (y - z) i * (nearCutoff y z * g z)) ∧
        |∫ z, FundSol.kernelGrad (y - z) i * (nearCutoff y z * g z)| ≤ C * A / (1 + ‖y‖) ^ 3

def NewtonFar : Prop :=
  ∃ C : ℝ, ∀ (f : Space → Fin 3 → Fin 3 → ℝ) (A : ℝ), ContDiff ℝ 2 f →
    (∀ m ≤ 2, ∀ z, ‖iteratedFDeriv ℝ m f z‖ ≤ A / (1 + ‖z‖) ^ (2 + m)) →
      ∀ (i : Fin 3) (y : Space),
        Integrable (fun z => FundSol.kernelGrad (y - z) i * ((1 - nearCutoff y z) * divDivSource f z)) ∧
          |∫ z, FundSol.kernelGrad (y - z) i * ((1 - nearCutoff y z) * divDivSource f z)|
            ≤ C * A / (1 + ‖y‖) ^ 3

def farWeight (i : Fin 3) (y z : Space) : ℝ :=
  FundSol.kernelGrad (y - z) i * (1 - nearCutoff y z)

def NewtonFarIdentity : Prop :=
  ∀ (f : Space → Fin 3 → Fin 3 → ℝ) (A : ℝ), ContDiff ℝ 2 f →
    (∀ m ≤ 2, ∀ z, ‖iteratedFDeriv ℝ m f z‖ ≤ A / (1 + ‖z‖) ^ (2 + m)) →
      ∀ (i : Fin 3) (y : Space),
        Integrable (fun z => farWeight i y z * divDivSource f z) ∧
          ∫ z, farWeight i y z * divDivSource f z =
            ∫ z, ∑ a : Fin 3, ∑ b : Fin 3,
              iteratedFDeriv ℝ 2 (farWeight i y) z ![unitVector a, unitVector b] * f z a b

def NewtonFarEstimate : Prop :=
  ∃ C : ℝ, ∀ (f : Space → Fin 3 → Fin 3 → ℝ) (A : ℝ), Continuous f →
    (∀ z, ‖f z‖ ≤ A / (1 + ‖z‖) ^ 2) → ∀ (i : Fin 3) (y : Space),
      |∫ z, ∑ a : Fin 3, ∑ b : Fin 3,
          iteratedFDeriv ℝ 2 (farWeight i y) z ![unitVector a, unitVector b] * f z a b|
        ≤ C * A / (1 + ‖y‖) ^ 3

def ClassFormOfWeights : Prop :=
  ∀ (W : ℝ → Space → Space) (q : ℝ → Space → ℝ),
    (∃ A : ℝ, WeightedBound W 1 A) → (∃ A : ℝ, WeightedBound (fun s y => fderiv ℝ (W s) y) 2 A) →
      (∃ A : ℝ, WeightedBound (fun s y => iteratedFDeriv ℝ 2 (W s) y) 3 A) →
        (∃ A : ℝ, ∀ s y (i : Fin 3), |fderiv ℝ (q s) y (unitVector i)| ≤ A / (1 + ‖y‖) ^ 3) →
          ∃ C : ℝ, DecayBounds W q C

/-- The bilinear operator of the profile equation is `profileOp` with the exponent one, applied to
the tensor of the two fields. That is, `profileBilin a b s y = profileOp 1 (pairTensor a b) s y`. -/
theorem profileBilin_eq_profileOp (a b : ℝ → Space → Space) (s : ℝ) (y : Space) :
    profileBilin a b s y = profileOp 1 (pairTensor a b) s y := by
  unfold profileBilin profileOp
  congr 2
  funext τ
  rw [Real.rpow_neg_one]
  rfl

end Breakdown.FarField

/-! ### Lemmas shared by several modules -/

namespace Breakdown.FarField

section

open MeasureTheory Set Real Filter Topology Metric
open scoped ContDiff

/-- For every real `ρ`, the cutoff `ballCutoff ρ z = Real.smoothTransition (2 - ‖z‖ ^ 2 / ρ ^ 2)`
is a `C^∞` function of `z` in `ℝ³`. -/
theorem cutoff_smooth (ρ : ℝ) : ContDiff ℝ ∞ (ballCutoff ρ) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_norm_sq ℝ).div_const _))

/-- If `0 < ρ` and `2 * ρ < ‖z‖`, then `ballCutoff ρ z = 0`. The argument `2 - ‖z‖ ^ 2 / ρ ^ 2` of
the smooth transition is then at most zero. -/
theorem cutoff_zero {ρ : ℝ} (hρ : 0 < ρ) {z : Space} (hz : 2 * ρ < ‖z‖) : ballCutoff ρ z = 0 := by
  unfold ballCutoff
  apply Real.smoothTransition.zero_of_nonpos
  have hsq : (2 * ρ) ^ 2 < ‖z‖ ^ 2 := pow_lt_pow_left₀ hz (by positivity) (by norm_num)
  have hq : 2 ≤ ‖z‖ ^ 2 / ρ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  linarith

/-- If `0 < ρ` and `‖z‖ ≤ ρ`, then `ballCutoff ρ z = 1`. The argument `2 - ‖z‖ ^ 2 / ρ ^ 2` of the
smooth transition is then at least one. -/
theorem cutoff_one {ρ : ℝ} (hρ : 0 < ρ) {z : Space} (hz : ‖z‖ ≤ ρ) : ballCutoff ρ z = 1 := by
  unfold ballCutoff
  apply Real.smoothTransition.one_of_one_le
  have hsq : ‖z‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
  have hq : ‖z‖ ^ 2 / ρ ^ 2 ≤ 1 := (div_le_one (by positivity)).2 hsq
  linarith

end

end Breakdown.FarField
