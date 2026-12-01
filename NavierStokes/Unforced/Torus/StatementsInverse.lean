/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.InverseDefs
public import PDE.Analysis.Complex.Definitions

/-!
# Statements about the linearized operators on sequences of pieces, on `ℝ³` and on the torus

The construction on the torus needs a bounded right inverse of the problem linearized at the
approximate pieces, and the transfer argument gives one on `ℝ³` only. Eight propositions state how
it is carried over, among them `Breakdown.Periodic.BaseInverse`, the right inverse on `ℝ³` at the
pieces of an orbit, and `Breakdown.Periodic.ComparisonSmall`. By the latter, for small `T` the
operators `restrict ∘ (1 - shift)⁻¹ ∘ Lambda` and `restrict ∘ (1 - shift)⁻¹ ∘ seed` on the torus are
within `δ` of those on `ℝ³`. All eight are hypotheses of `Breakdown.Periodic.torusBlowup_of_parts`.

## Motivation

The construction on the torus needs a bounded right inverse of the problem linearized at the
approximate pieces. The transfer argument gives one on `ℝ³`. This module states, as
propositions, the steps that carry it to the torus (question `unforced`), for the chain
`torus`.

## The idea

The unknown is a bounded sequence of pieces `z n`, one for each step of self-similar time,
with a parameter `e` in a finite-dimensional space. The linearized operator sends `(e, z)` to
`z n - 2 B(f n, z n) - θ⁻¹ Γ (rescaled end of z (n-1))`, with the seed `Γ (J e)` in place of
the last term for `n = 0`; here `f n` are the pieces one linearizes at, `B` is the bilinear
term on a piece and `Γ` the free evolution. `BaseInverse` is the right inverse on `ℝ³` at
the pieces of the orbit. When `f` is an approximant, a finite sum of test fields with weights,
the bilinear part factors through shell data: this is the chain identity, on `ℝ³`
(`R3ChainEq`) and on the torus (`TorusChainEq`). The other propositions bound the operators
and say that the factored operators on the torus and on `ℝ³` are close for a small final
time (`ComparisonSmall`).

## Main results

The module has only definitions.

* **definition** `Breakdown.Periodic.BaseInverse`: for every framework on `Freq.X`, every
  orbit of period `P`, every dense subspace `C'` and every `t₀ > 0` there are a number of
  steps `k > 0` with step length at most `t₀`, a weight `e^(-P/(4k)) < θ < 1`, a
  finite-dimensional subspace, a map `J` into `C'` and a bounded right inverse of the
  linearized operator at the pieces of the orbit.
* **definition** `Breakdown.Periodic.R3ChainEq`, `Breakdown.Periodic.TorusChainEq`: the
  linearized operator at an approximant equals `chainOp` of the shift, the seed, the map
  `Lambda` out of shell data and the restriction to shell data.
* **definition** `Breakdown.Periodic.OpDiffBounds`: if `‖f n - g n‖ ≤ M` for all `n`, the
  linearized operators at `f` and at `g` differ by at most `8 CK L^(1/4) M`.
* **definition** `Breakdown.Periodic.OperatorNormBounds`: one constant bounds the maps
  `Lambda` by a multiple of the size of the approximant and the restrictions by a constant,
  and the shifts have norm at most `e^(-P/(4k))/θ` on `ℝ³` and `λ^(1/4)/θ` on the torus.
* **definition** `Breakdown.Periodic.TestLift`: a linear map from a space `E` to test fields
  with support in the ball of radius `b` whose embedding is a given map `J : E → Freq.X`.
* **definition** `Breakdown.Periodic.TestLiftExists`, `Breakdown.Periodic.TorusLiftExists`:
  a lift exists when `E` is finite dimensional and `J` has values in the span of test fields;
  and for a lift and `0 < T ≤ 1` with `√T b ≤ 1/8` the map
  `e ↦ T^(1/4) toV (transplantField T (field e))` is a bounded linear map into `V`.
* **definition** `Breakdown.Periodic.ComparisonSmall`: for the realization on `Freq.X` and
  every `δ > 0` there is `T₀ > 0` such that for `T < T₀` the operators
  `restrict ∘ (1 - shift)⁻¹ ∘ Lambda` and `restrict ∘ (1 - shift)⁻¹ ∘ seed` on the torus
  differ from those on `ℝ³` by at most `δ` in norm.

## Relations

The operators are defined in `NavierStokes.Unforced.Torus.InverseDefs`. The propositions are
proved by `Breakdown.Periodic.baseInverse`, `Breakdown.Periodic.r3ChainEq`,
`Breakdown.Periodic.torusChainEq`, `Breakdown.Periodic.opDiffBounds`,
`Breakdown.Periodic.operatorNormBounds`, `Breakdown.Periodic.testLiftExists`,
`Breakdown.Periodic.torusLiftExists` and `Breakdown.Periodic.comparisonSmall`. All are
hypotheses of `Breakdown.Periodic.torusBlowup_of_parts`.

## What stays open

The module proves nothing. `BaseInverse` is stated for an orbit of a framework; that an orbit
exists is the hypothesis of the chain, which a profile supplies.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Periodic

/-- The proposition that the linearized operator on `ℝ³` at the pieces of an orbit has a bounded
right inverse, for a suitable number of steps `k` and weight `θ`. For every framework `F` on
`Freq.X`, every orbit `w` of period `P` (for an isometry that commutes with `F`), every dense
subspace `C'` and every `t₀ > 0` there are `k > 0` with `MildFramework.stepLength P k ≤ t₀`,
`e^(-P/(4k)) < θ < 1`, a finite-dimensional subspace `Vs` and a bounded `J` with values in `C'`.
With them, `r3Op F P k θ (J.comp Vs.subtypeL) (F.profilePiece w P k)` has a bounded right inverse.
-/
def BaseInverse : Prop :=
  ∀ (F : MildFramework Freq.X) (ρ : Freq.X ≃ₗᵢ[ℝ] Freq.X), F.Commutes ρ →
    ∀ (w : ℝ → Freq.X) (P : ℝ), F.IsOrbit ρ w P →
    ∀ C' : Submodule ℝ Freq.X, Dense (C' : Set Freq.X) → ∀ t₀ : ℝ, 0 < t₀ →
    ∃ (k : ℕ) (θ : ℝ) (Vs : Submodule ℝ Freq.X) (J : Freq.X →L[ℝ] Freq.X)
      (R : R3Seq (MildFramework.stepLength P k) →L[ℝ] Vs × R3Seq (MildFramework.stepLength P k)),
      0 < k ∧ MildFramework.stepLength P k ≤ t₀ ∧ Real.exp (-(P / k)) ^ (1 / 4 : ℝ) < θ ∧ θ < 1 ∧
      FiniteDimensional ℝ Vs ∧ (∀ x, J x ∈ C') ∧
      (r3Op F P k θ (J.comp Vs.subtypeL) (F.profilePiece w P k)).comp R = ContinuousLinearMap.id ℝ _

def R3ChainEq : Prop :=
  ∀ (F : MildFramework Freq.X), F.K = Freq.bilinX → ∀ (P : ℝ) (k : ℕ) (θ b : ℝ) (E : Type)
    [NormedAddCommGroup E] [NormedSpace ℝ E] (J : E →L[ℝ] Freq.X)
    (A : Approximant (MildFramework.stepLength P k) b),
    0 < MildFramework.stepLength P k → MildFramework.stepLength P k ≤ 1 →
      chainOp (r3Shift F P k θ) (r3Seed F P k J) (r3Lambda A) (r3Restrict _ b) = r3Op F P k θ J A.r3Piece

def TorusChainEq : Prop :=
  ∀ (hK : KernelSharpBound) (T lam θ b : ℝ) (hT : 0 < T) (hT1 : T ≤ 1) (hl : 0 < lam) (hl1 : lam ≤ 1)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (Jt : E →L[ℝ] V) (A : Approximant (1 - lam) b),
    lam < 1 → 0 < b → Real.sqrt T * b ≤ 1 / 8 →
      chainOp (torusShift hK T lam θ hT hT1 hl hl1) (torusSeed hK T lam hT hT1 hl hl1 Jt)
        (torusLambda A T lam) (torusRestrict _ b T lam) =
      torusOp hK T lam θ hT hT1 hl hl1 Jt (fun n => A.torusPiece (stepScale T lam n) n)

/-- The proposition that the linearized operators at two sequences of pieces `f`, `g` with
`‖f n - g n‖ ≤ M` for all `n` differ in norm by a multiple of `M`. On `ℝ³`, `‖r3Op F P k θ J f -
r3Op F P k θ J g‖ ≤ 8 * F.CK * L^(1/4) * M` when the step length `L = MildFramework.stepLength P k`
satisfies `0 < L ≤ 1`. On the torus the same bound is asked for `torusOp` with `L = 1 - lam` and the
constant chosen from `KernelSharpBound` in place of `F.CK`, for `0 < T ≤ 1` and `0 < lam < 1`. -/
def OpDiffBounds : Prop :=
  (∀ (F : MildFramework Freq.X) (P : ℝ) (k : ℕ) (θ M : ℝ) (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (J : E →L[ℝ] Freq.X) (f g : ℕ → Piece Freq.X (MildFramework.stepLength P k)),
    0 < MildFramework.stepLength P k → MildFramework.stepLength P k ≤ 1 → (∀ n, ‖f n - g n‖ ≤ M) →
      ‖r3Op F P k θ J f - r3Op F P k θ J g‖ ≤
        8 * F.CK * (MildFramework.stepLength P k) ^ (1 / 4 : ℝ) * M) ∧
  (∀ (hK : KernelSharpBound) (T lam θ M : ℝ) (hT : 0 < T) (hT1 : T ≤ 1) (hl : 0 < lam) (hl1 : lam ≤ 1)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (Jt : E →L[ℝ] V) (f g : ℕ → Piece V (1 - lam)),
    lam < 1 → (∀ n, ‖f n - g n‖ ≤ M) →
      ‖torusOp hK T lam θ hT hT1 hl hl1 Jt f - torusOp hK T lam θ hT hT1 hl hl1 Jt g‖ ≤
        8 * hK.choose * (1 - lam) ^ (1 / 4 : ℝ) * M)

/-- The proposition that one constant `C ≥ 0` bounds the source operators and the restrictions of
the linearized problem, with explicit bounds for the shifts. The norms of `r3Restrict L b` and
`torusRestrict (1 - lam) b T lam` are at most `C`, and those of `r3Lambda A` and
`torusLambda A T lam` are at most `C * M` when `‖A.r3Piece n‖ ≤ M` for all `n`. For `θ > 0`,
`‖r3Shift F P k θ‖ ≤ e^(-P/(4k)) / θ` and the norm of `torusShift` is at most `lam^(1/4) / θ`, each
bound for the parameter ranges of the definition, such as `√T b ≤ 1/8` for `torusLambda`. -/
def OperatorNormBounds : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    (∀ (L b M : ℝ) (A : Approximant L b), 0 < L → L ≤ 1 → (∀ n, ‖A.r3Piece n‖ ≤ M) →
      ‖r3Lambda A‖ ≤ C * M) ∧
    (∀ (b T lam M : ℝ) (A : Approximant (1 - lam) b), 0 < T → T ≤ 1 → 0 < lam → lam < 1 → 0 < b →
      Real.sqrt T * b ≤ 1 / 8 → (∀ n, ‖A.r3Piece n‖ ≤ M) → ‖torusLambda A T lam‖ ≤ C * M) ∧
    (∀ L b : ℝ, 0 < L → ‖r3Restrict L b‖ ≤ C) ∧
    (∀ b T lam : ℝ, 0 < T → T ≤ 1 → 0 < lam → lam < 1 → 0 < b → Real.sqrt T * b ≤ 1 / 8 →
      ‖torusRestrict (1 - lam) b T lam‖ ≤ C) ∧
    (∀ (F : MildFramework Freq.X) (P : ℝ) (k : ℕ) (θ : ℝ), 0 < P → 0 < k → 0 < θ →
      ‖r3Shift F P k θ‖ ≤ Real.exp (-(P / k)) ^ (1 / 4 : ℝ) / θ) ∧
    (∀ (hK : KernelSharpBound) (T lam θ : ℝ) (hT : 0 < T) (hT1 : T ≤ 1) (hl : 0 < lam) (hl1 : lam ≤ 1),
      0 < θ → ‖torusShift hK T lam θ hT hT1 hl hl1‖ ≤ lam ^ (1 / 4 : ℝ) / θ)

/-- A linear map from a space `E` to test fields with support in the ball of radius `b` whose
embedding is a given map `J : E → Freq.X`. -/
structure TestLift (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (J : E →L[ℝ] Freq.X) (b : ℝ) where
  field : E →ₗ[ℝ] (Space → Space)
  isTest : ∀ e, IsTestField (field e)
  support : ∀ e, tsupport (field e) ⊆ Metric.closedBall 0 b
  embed : ∀ e, Freq.embedX (field e) = J e

def TestLiftExists : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E →L[ℝ] Freq.X),
    (∀ e, J e ∈ Freq.testSpan) → ∃ b : ℝ, 0 < b ∧ Nonempty (TestLift E J b)

def TorusLiftExists : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (J : E →L[ℝ] Freq.X)
    (b : ℝ) (ψ : TestLift E J b) (T : ℝ), 0 < b → 0 < T → T ≤ 1 → Real.sqrt T * b ≤ 1 / 8 →
    ∃ Jt : E →L[ℝ] V, ∀ e, Jt e = (T ^ (1 / 4 : ℝ)) • toV (transplantField T (ψ.field e))

/-- The proposition that for small `T` two operators of the linearized problem on the torus are
within any `δ > 0` in norm of those on `ℝ³`. They are `restrict ∘ (1 - shift)⁻¹ ∘ Lambda` and
`restrict ∘ (1 - shift)⁻¹ ∘ seed`, formed with `torusRestrict`, `torusShift`, `torusLambda`,
`torusSeed` at `lam = e^(-P/k)` and with `r3Restrict`, `r3Shift`, `r3Lambda`, `r3Seed`. It is asked
under `KernelSharpBound` for a framework `F` with `F.K = Freq.bilinX`, `F.G = Freq.heatX`,
`F.D = Freq.dilX`, step length at most `1/2`, `e^(-P/(4k)) < θ < 1`, an approximant `A` and a lift
`ψ : TestLift E J b` whose transplant is the seed on the torus. -/
def ComparisonSmall : Prop :=
  ∀ (hK : KernelSharpBound) (F : MildFramework Freq.X), F.K = Freq.bilinX → F.G = Freq.heatX →
    F.D = Freq.dilX → ∀ (P : ℝ) (k : ℕ) (θ b : ℝ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (J : E →L[ℝ] Freq.X) (ψ : TestLift E J b)
    (A : Approximant (MildFramework.stepLength P k) b) (hl : 0 < Real.exp (-(P / k)))
    (hl1 : Real.exp (-(P / k)) ≤ 1),
    0 < P → 0 < k → MildFramework.stepLength P k ≤ 1 / 2 → Real.exp (-(P / k)) ^ (1 / 4 : ℝ) < θ →
    θ < 1 → 0 < b → ∀ δ : ℝ, 0 < δ → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ (T : ℝ) (hT : 0 < T) (hT1 : T ≤ 1), T < T₀ →
      ∀ Jt : E →L[ℝ] V, (∀ e, Jt e = (T ^ (1 / 4 : ℝ)) • toV (transplantField T (ψ.field e))) →
      ‖(torusRestrict _ b T (Real.exp (-(P / k)))).comp
          ((Ring.inverse (1 - torusShift hK T (Real.exp (-(P / k))) θ hT hT1 hl hl1)).comp
            (torusLambda A T (Real.exp (-(P / k))))) -
        (r3Restrict _ b).comp ((Ring.inverse (1 - r3Shift F P k θ)).comp (r3Lambda A))‖ ≤ δ ∧
      ‖(torusRestrict _ b T (Real.exp (-(P / k)))).comp
          ((Ring.inverse (1 - torusShift hK T (Real.exp (-(P / k))) θ hT hT1 hl hl1)).comp
            (torusSeed hK T (Real.exp (-(P / k))) hT hT1 hl hl1 Jt)) -
        (r3Restrict _ b).comp ((Ring.inverse (1 - r3Shift F P k θ)).comp (r3Seed F P k J))‖ ≤ δ

end Breakdown.Periodic
