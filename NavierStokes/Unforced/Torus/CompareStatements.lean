/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.StatementsInverse
public import PDE.Analysis.Complex.Definitions

/-!
# Definitions and statements for the comparison of the torus with the whole space

The inverse of `1 - shift` on sequences of pieces is a Neumann series, whose terms are products of
consecutive shift steps. The central definition is `Breakdown.Periodic.shiftChain`:
`shiftChain B m n` is the product `Bₙ₋₁ ∘ ⋯ ∘ B_m` for `m < n`, the identity for `m = n` and zero
for `m > n`. With it we define the entries `Breakdown.Periodic.r3Entry` and
`Breakdown.Periodic.torusEntry` and state 21 propositions, which the `Compare` modules prove and
`NavierStokes.Unforced.Torus.CompareFinal` composes.

## Motivation

The comparison step of the torus chain (question `unforced`) shows that the linearized problem
on the torus, seen through shell data, is close to the one on `ℝ³` for small `T`. This module
holds the definitions of that step and the propositions that the `Compare` modules prove. The
proof modules import these statements and not each other.

## The idea

The inverse of `1 - shift` on sequences of pieces is a Neumann series whose terms are products
of consecutive shift steps (`shiftChain`). Composed with the source operator and the
restriction to shell data it gives a lower triangular matrix with the entries `r3Entry` and
`torusEntry`. The propositions state, in order: the series and the norms of its terms
(`InvSeriesEntry`, `ShiftChainNorm`); closed formulas for the products, the source operators
and the entries (`R3ChainFormula`, `TorusChainFormula`, `R3LambdaFormula`,
`TorusLambdaFormula`, `R3EntryFormula`, `TorusEntryFormula`); the tools of the comparison of
one entry (`FrameChange`, `SplitIntegralBound`, `AdvectShellBounds`, `HeatDivFreeShift`,
`HeatDivFreeContinuous`); the comparison of finitely many entries and the bound of the rest
(`WindowBound`, `TailBound`); the formulas for the seed (`R3SeedEntry`, `TorusSeedEntry`,
`TransplantDilate`, `DilateTest`); and the two conclusions `LambdaComparison` and
`SeedComparison`.

## Main results

Apart from the basic lemmas of its last section, the module has only definitions: five objects and
21 propositions.

* **definition** `Breakdown.Periodic.shiftChain`: `shiftChain B m n` is the product
  `Bₙ₋₁ ∘ ⋯ ∘ B_m` for `m ≤ n`, the identity for `m = n`, and zero for `m > n`.
* **definition** `Breakdown.Periodic.r3Step`, `Breakdown.Periodic.torusStep`: one shift step
  on `ℝ³` and on the torus.
* **definition** `Breakdown.Periodic.r3Entry`, `Breakdown.Periodic.torusEntry`: the shell data
  at step `n` and time `s` of the source of step `m` carried through the shift steps from `m`
  to `n`.
* **definition** `Breakdown.Periodic.WindowBound`: for every `j₀` and `η > 0` there is
  `T₀ > 0` such that for `0 < T < T₀` the torus entry and the whole-space entry from `m` to
  `m + j` differ by at most `η ‖ζ‖` for all `j ≤ j₀`.
* **definition** `Breakdown.Periodic.TailBound`: there is `K` such that both entries from `m`
  to `m + j` are at most `K (λ^(1/4)/θ)ʲ ‖ζ‖` whenever `√T b ≤ 1/8`.
* **definition** `Breakdown.Periodic.LambdaComparison`,
  `Breakdown.Periodic.SeedComparison`: for every `δ > 0` the source parts, respectively the
  seed parts, of the two linearized problems differ by at most `δ` in operator norm for small
  `T`.
* **definition** `Breakdown.Periodic.FrameChange`: the inequality between the differences of
  shell data at the scales `μ c` and `μ`.
* **definition** `Breakdown.Periodic.SplitIntegralBound`: the bound `a u + 4 c ε^(1/4)` for an
  integral with a singular part near the endpoint.
* and 15 further propositions: the formulas for the chains, the source operators, the entries
  and the seeds, and the auxiliary statements named above.
* **general lemma** `Breakdown.Periodic.shiftChain_self`, `Breakdown.Periodic.compareChain_apply`,
  `Breakdown.Periodic.shiftChain_succ`, in the last section of the file: basic facts that several
  modules use. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.Torus.StatementsInverse`, which defines the
operators and `Breakdown.Periodic.ComparisonSmall`. Each proposition is proved in one of the
`Compare` modules, and `NavierStokes.Unforced.Torus.CompareFinal` composes them. The
fractional analogue (`NavierStokes.Unforced.Frac.StTorusStepCompare` and others) reuses the
definitions.

## What stays open

Apart from the basic lemmas of the last section, nothing is proved here: the rest states
propositions. Their proofs are in the `Compare` modules of the folder. -/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Periodic

/-- The product `Bₙ₋₁ ∘ ⋯ ∘ B_m` of consecutive operators for `m < n`, the identity for `m = n`, and
zero for `m > n`. -/
def shiftChain {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (B : ℕ → X →L[ℝ] X) (m : ℕ) :
    ℕ → X →L[ℝ] X
  | 0 => if m = 0 then ContinuousLinearMap.id ℝ X else 0
  | n + 1 => if m = n + 1 then ContinuousLinearMap.id ℝ X else (B n).comp (shiftChain B m n)

def r3Step (F : MildFramework Freq.X) (P : ℝ) (k : ℕ) (θ : ℝ) :
    ℕ → Piece Freq.X (MildFramework.stepLength P k) →L[ℝ] Piece Freq.X (MildFramework.stepLength P k) :=
  fun _ => θ⁻¹ • (F.stepFree P k).comp (F.stepEnd P k)

def torusStep (hK : KernelSharpBound) (T lam θ : ℝ) (hT : 0 < T) (hT1 : T ≤ 1) (hl : 0 < lam)
    (hl1 : lam ≤ 1) : ℕ → Piece V (1 - lam) →L[ℝ] Piece V (1 - lam) :=
  fun n => (lam ^ (1 / 4 : ℝ) / θ) •
    ((stepFrame hK (stepScale T lam (n + 1)) (stepScale_pos hT hl (n + 1))
      (stepScale_le_one hT1 hl hl1 (n + 1))).pieceFree (1 - lam)).comp (pieceEnd (1 - lam))

def r3Entry (F : MildFramework Freq.X) (P : ℝ) (k : ℕ) (θ b : ℝ)
    (A : Approximant (MildFramework.stepLength P k) b) (ζ : ShellSeq (MildFramework.stepLength P k))
    (m n : ℕ) (s : Icc (0 : ℝ) (MildFramework.stepLength P k)) : ShellData :=
  restrictR3 b (shiftChain (r3Step F P k θ) m n (r3Lambda A ζ m) s)

def torusEntry (hK : KernelSharpBound) (T lam θ : ℝ) (hT : 0 < T) (hT1 : T ≤ 1) (hl : 0 < lam)
    (hl1 : lam ≤ 1) (b : ℝ) (A : Approximant (1 - lam) b) (ζ : ShellSeq (1 - lam)) (m n : ℕ)
    (s : Icc (0 : ℝ) (1 - lam)) : ShellData :=
  restrictTorus (stepScale T lam n) b
    (shiftChain (torusStep hK T lam θ hT hT1 hl hl1) m n (torusLambda A T lam ζ m) s)

def InvSeriesEntry : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] (B : ℕ → X →L[ℝ] X),
    ‖seqShift B‖ < 1 → (∀ g n, seqShift B g n = if n = 0 then 0 else B (n - 1) (g (n - 1))) →
    ∀ g n, (Ring.inverse (1 - seqShift B) g) n = ∑ m ∈ Finset.range (n + 1), shiftChain B m n (g m)

def ShiftChainNorm : Prop :=
  ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (B : ℕ → X →L[ℝ] X) (C : ℝ), 0 ≤ C →
    (∀ n, ‖B n‖ ≤ C) → ∀ m n, m ≤ n → ‖shiftChain B m n‖ ≤ C ^ (n - m)

def R3ChainFormula : Prop :=
  ∀ (F : MildFramework Freq.X), F.G = Freq.heatX → F.D = Freq.dilX → ∀ (P : ℝ) (k : ℕ) (θ : ℝ),
    0 < P → 0 < k → ∀ (y : Piece Freq.X (MildFramework.stepLength P k)) (m j : ℕ)
    (s : Icc (0 : ℝ) (MildFramework.stepLength P k)),
      shiftChain (r3Step F P k θ) m (m + j + 1) y s =
        (θ⁻¹) ^ (j + 1) • Freq.dilX (Real.exp (-(P / k)) ^ (j + 1))
          (Freq.heatX (Real.exp (-(P / k)) ^ (j + 1) * s + Real.exp (-(P / k)) - Real.exp (-(P / k)) ^ (j + 1))
            (pieceEnd (MildFramework.stepLength P k) y))

def TorusChainFormula : Prop :=
  ∀ (hK : KernelSharpBound) (T lam θ : ℝ) (hT : 0 < T) (hT1 : T ≤ 1) (hl : 0 < lam) (hl1 : lam ≤ 1),
    lam < 1 → ∀ (y : Piece V (1 - lam)) (m j : ℕ) (s : Icc (0 : ℝ) (1 - lam)),
      shiftChain (torusStep hK T lam θ hT hT1 hl hl1) m (m + j + 1) y s =
        (lam ^ (1 / 4 : ℝ) / θ) ^ (j + 1) •
          heat (stepScale T lam m * (lam ^ (j + 1) * s + lam - lam ^ (j + 1))) (pieceEnd (1 - lam) y)

def HeatDivFreeShift : Prop :=
  ∀ t τ : ℝ, 0 ≤ t → 0 < τ → ∀ A : Freq.L2R,
    Freq.heatX t (Freq.heatDivFree τ A) = Freq.heatDivFree (t + τ) A

def HeatDivFreeContinuous : Prop :=
  ∀ A : Freq.L2R, ContinuousOn (fun τ => Freq.heatDivFree τ A) (Ioi 0)

def R3LambdaFormula : Prop :=
  ∀ (L b : ℝ) (A : Approximant L b), 0 < L → L ≤ 1 → ∀ (ζ : ShellSeq L) (m : ℕ) (s : Icc (0 : ℝ) L),
    r3Lambda A ζ m s = ∑ l, ∫ σ in (0 : ℝ)..s, extendPiece (A.weight m l) σ •
      lambdaR3 (A.field m l) (A.isTest m l) b (s - σ) (extendPiece (ζ m) σ)

def TorusLambdaFormula : Prop :=
  ∀ (L b T lam : ℝ) (A : Approximant L b), 0 < L → L ≤ 1 → 0 < T → T ≤ 1 → 0 < lam → lam ≤ 1 →
    0 < b → Real.sqrt T * b ≤ 1 / 8 → ∀ (ζ : ShellSeq L) (m : ℕ) (s : Icc (0 : ℝ) L),
      torusLambda A T lam ζ m s = ∑ l, ∫ σ in (0 : ℝ)..s, extendPiece (A.weight m l) σ •
        lambdaTorus (A.field m l) (A.isTest m l) b (stepScale T lam m) (s - σ) (extendPiece (ζ m) σ)

def R3EntryFormula : Prop :=
  ∀ (F : MildFramework Freq.X), F.K = Freq.bilinX → F.G = Freq.heatX → F.D = Freq.dilX →
    ∀ (P : ℝ) (k : ℕ) (θ b : ℝ) (A : Approximant (MildFramework.stepLength P k) b),
    0 < P → 0 < k → MildFramework.stepLength P k ≤ 1 / 2 → 0 < θ → 0 < b →
    ∀ (ζ : ShellSeq (MildFramework.stepLength P k)) (m j : ℕ) (s : Icc (0 : ℝ) (MildFramework.stepLength P k)),
      r3Entry F P k θ b A ζ m (m + j) s = (θ⁻¹) ^ j • ∑ l,
        ∫ σ in (0 : ℝ)..(if j = 0 then (s : ℝ) else MildFramework.stepLength P k),
          extendPiece (A.weight m l) σ • restrictR3 b (Freq.dilX (Real.exp (-(P / k)) ^ j)
            (-(Freq.heatDivFree (1 - σ - Real.exp (-(P / k)) ^ j * (1 - s))
              (advectShell (A.field m l) (A.isTest m l) b (extendPiece (ζ m) σ)))))

def TorusEntryFormula : Prop :=
  ∀ (hK : KernelSharpBound) (T lam θ : ℝ) (hT : 0 < T) (hT1 : T ≤ 1) (hl : 0 < lam) (hl1 : lam ≤ 1)
    (b : ℝ) (A : Approximant (1 - lam) b), lam < 1 → 1 / 2 ≤ lam → 0 < θ → 0 < b →
    Real.sqrt T * b ≤ 1 / 8 → ∀ (ζ : ShellSeq (1 - lam)) (m j : ℕ) (s : Icc (0 : ℝ) (1 - lam)),
      torusEntry hK T lam θ hT hT1 hl hl1 b A ζ m (m + j) s = (θ⁻¹) ^ j • ∑ l,
        ∫ σ in (0 : ℝ)..(if j = 0 then (s : ℝ) else 1 - lam),
          extendPiece (A.weight m l) σ • restrictTorus (stepScale T lam (m + j)) b
            ((lam ^ j) ^ (1 / 4 : ℝ) • (-((stepScale T lam m) ^ (-(1 / 4 : ℝ)) •
              sourceOp (stepScale T lam m) (1 - σ - lam ^ j * (1 - s))
                (advectShell (A.field m l) (A.isTest m l) b (extendPiece (ζ m) σ)))))

/-- The proposition that `‖restrictTorus (μ c) b (c^(1/4) • Z) - restrictR3 b (dilX c Y)‖ ≤ c^(1/4)
‖restrictTorus μ (√c b) Z - restrictR3 (√c b) Y‖`. It compares the differences of shell data at the
scales `μ c` and `μ`, for `0 < c ≤ 1` and `IsShellScale μ (√c b)`. -/
def FrameChange : Prop :=
  ∀ (μ c b : ℝ), 0 < c → c ≤ 1 → IsShellScale μ (Real.sqrt c * b) → ∀ (Z : V) (Y : Freq.X),
    ‖restrictTorus (μ * c) b (c ^ (1 / 4 : ℝ) • Z) - restrictR3 b (Freq.dilX c Y)‖ ≤
      c ^ (1 / 4 : ℝ) * ‖restrictTorus μ (Real.sqrt c * b) Z - restrictR3 (Real.sqrt c * b) Y‖

/-- The proposition that `‖∫ f‖ ≤ a u + 4 c ε^(1/4)` over `[0, u]` for an integrand with a singular
part near the endpoint. The hypothesis is that at each `σ` in `(0, u)` either `‖f σ‖ ≤ a`, or
`u - σ < ε` and `‖f σ‖ ≤ c (u - σ)^(-3/4)`. Here `u ≥ 0`, `ε > 0`, `a ≥ 0`, `c ≥ 0`, and `f` has
values in a Banach space. -/
def SplitIntegralBound : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : ℝ → E) (u ε a c : ℝ),
    0 ≤ u → 0 < ε → 0 ≤ a → 0 ≤ c →
    (∀ σ ∈ Ioo 0 u, ‖f σ‖ ≤ a ∨ (u - σ < ε ∧ ‖f σ‖ ≤ c * (u - σ) ^ (-(3 / 4 : ℝ)))) →
    ‖∫ σ in (0 : ℝ)..u, f σ‖ ≤ a * u + 4 * c * ε ^ (1 / 4 : ℝ)

/-- The proposition that the entries `torusEntry` and `r3Entry` from `m` to `m + j` differ by at
most `η ‖ζ‖` for small `T`. Precisely, for every `j₀` and `η > 0` there is `T₀ > 0` such that this
holds for `0 < T < T₀`, `T ≤ 1` and all `j ≤ j₀`. Here `F` is a framework on `Freq.X` with the
operators `bilinX`, `heatX`, `dilX`, the ratio is `exp(-(P / k))` with `P > 0`, `k > 0`,
`stepLength P k ≤ 1/2`, `exp(-(P / k))^(1/4) < θ < 1`, `b > 0`, and `KernelSharpBound` is a
hypothesis. -/
def WindowBound : Prop :=
  ∀ (hK : KernelSharpBound) (F : MildFramework Freq.X), F.K = Freq.bilinX → F.G = Freq.heatX →
    F.D = Freq.dilX → ∀ (P : ℝ) (k : ℕ) (θ b : ℝ) (A : Approximant (MildFramework.stepLength P k) b)
    (hl : 0 < Real.exp (-(P / k))) (hl1 : Real.exp (-(P / k)) ≤ 1),
    0 < P → 0 < k → MildFramework.stepLength P k ≤ 1 / 2 → Real.exp (-(P / k)) ^ (1 / 4 : ℝ) < θ →
    θ < 1 → 0 < b → ∀ (j₀ : ℕ) (η : ℝ), 0 < η → ∃ T₀ : ℝ, 0 < T₀ ∧
      ∀ (T : ℝ) (hT : 0 < T) (hT1 : T ≤ 1), T < T₀ →
      ∀ (ζ : ShellSeq (MildFramework.stepLength P k)) (m j : ℕ), j ≤ j₀ →
      ∀ s : Icc (0 : ℝ) (MildFramework.stepLength P k),
        ‖torusEntry hK T (Real.exp (-(P / k))) θ hT hT1 hl hl1 b A ζ m (m + j) s -
          r3Entry F P k θ b A ζ m (m + j) s‖ ≤ η * ‖ζ‖

/-- The proposition that there is `K ≥ 0` with `torusEntry` and `r3Entry` from `m` to `m + j` of
norm at most `K (λ^(1/4)/θ)ʲ ‖ζ‖` whenever `√T b ≤ 1/8`. Here `0 < T ≤ 1`, `λ = exp(-(P / k))`, `F`
is a framework on `Freq.X` with the operators `bilinX`, `heatX`, `dilX`, `P > 0`, `k > 0`,
`stepLength P k ≤ 1/2`, `λ^(1/4) < θ < 1`, `b > 0`, and `KernelSharpBound` is a hypothesis. -/
def TailBound : Prop :=
  ∀ (hK : KernelSharpBound) (F : MildFramework Freq.X), F.K = Freq.bilinX → F.G = Freq.heatX →
    F.D = Freq.dilX → ∀ (P : ℝ) (k : ℕ) (θ b : ℝ) (A : Approximant (MildFramework.stepLength P k) b)
    (hl : 0 < Real.exp (-(P / k))) (hl1 : Real.exp (-(P / k)) ≤ 1),
    0 < P → 0 < k → MildFramework.stepLength P k ≤ 1 / 2 → Real.exp (-(P / k)) ^ (1 / 4 : ℝ) < θ →
    θ < 1 → 0 < b → ∃ K : ℝ, 0 ≤ K ∧
      ∀ (T : ℝ) (hT : 0 < T) (hT1 : T ≤ 1), Real.sqrt T * b ≤ 1 / 8 →
      ∀ (ζ : ShellSeq (MildFramework.stepLength P k)) (m j : ℕ) (s : Icc (0 : ℝ) (MildFramework.stepLength P k)),
        ‖torusEntry hK T (Real.exp (-(P / k))) θ hT hT1 hl hl1 b A ζ m (m + j) s‖ ≤
          K * (Real.exp (-(P / k)) ^ (1 / 4 : ℝ) / θ) ^ j * ‖ζ‖ ∧
        ‖r3Entry F P k θ b A ζ m (m + j) s‖ ≤ K * (Real.exp (-(P / k)) ^ (1 / 4 : ℝ) / θ) ^ j * ‖ζ‖

def R3SeedEntry : Prop :=
  ∀ (F : MildFramework Freq.X), F.G = Freq.heatX → F.D = Freq.dilX → ∀ (P : ℝ) (k : ℕ) (θ : ℝ)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (J : E →L[ℝ] Freq.X),
    0 < P → 0 < k → Real.exp (-(P / k)) ^ (1 / 4 : ℝ) < θ → θ < 1 →
    ∀ (e : E) (n : ℕ) (s : Icc (0 : ℝ) (MildFramework.stepLength P k)),
      (Ring.inverse (1 - r3Shift F P k θ) (r3Seed F P k J e)) n s =
        (θ⁻¹) ^ n • Freq.heatX (s + (Real.exp (-(P / k)) ^ n)⁻¹ - 1)
          (Freq.dilX (Real.exp (-(P / k)) ^ n) (J e))

def TorusSeedEntry : Prop :=
  ∀ (hK : KernelSharpBound) (T lam θ : ℝ) (hT : 0 < T) (hT1 : T ≤ 1) (hl : 0 < lam) (hl1 : lam ≤ 1)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (Jt : E →L[ℝ] V),
    lam < 1 → lam ^ (1 / 4 : ℝ) < θ → θ < 1 → ∀ (e : E) (n : ℕ) (s : Icc (0 : ℝ) (1 - lam)),
      (Ring.inverse (1 - torusShift hK T lam θ hT hT1 hl hl1) (torusSeed hK T lam hT hT1 hl hl1 Jt e)) n s =
        (lam ^ (1 / 4 : ℝ) / θ) ^ n • heat (T * (lam ^ n * s + 1 - lam ^ n)) (Jt e)

def TransplantDilate : Prop :=
  ∀ (μ c : ℝ) (f : Space → Space), 0 < μ → 0 < c → transplantField μ f = transplantField (μ * c) (dilateField c f)

def DilateTest : Prop :=
  ∀ (c : ℝ) (f : Space → Space), 0 < c → IsTestField f → IsTestField (dilateField c f)

def LambdaComparison : Prop :=
  ∀ (hK : KernelSharpBound) (F : MildFramework Freq.X), F.K = Freq.bilinX → F.G = Freq.heatX →
    F.D = Freq.dilX → ∀ (P : ℝ) (k : ℕ) (θ b : ℝ)
    (A : Approximant (MildFramework.stepLength P k) b) (hl : 0 < Real.exp (-(P / k)))
    (hl1 : Real.exp (-(P / k)) ≤ 1),
    0 < P → 0 < k → MildFramework.stepLength P k ≤ 1 / 2 → Real.exp (-(P / k)) ^ (1 / 4 : ℝ) < θ →
    θ < 1 → 0 < b → ∀ δ : ℝ, 0 < δ → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ (T : ℝ) (hT : 0 < T) (hT1 : T ≤ 1), T < T₀ →
      ‖(torusRestrict _ b T (Real.exp (-(P / k)))).comp
          ((Ring.inverse (1 - torusShift hK T (Real.exp (-(P / k))) θ hT hT1 hl hl1)).comp
            (torusLambda A T (Real.exp (-(P / k))))) -
        (r3Restrict _ b).comp ((Ring.inverse (1 - r3Shift F P k θ)).comp (r3Lambda A))‖ ≤ δ

def SeedComparison : Prop :=
  ∀ (hK : KernelSharpBound) (F : MildFramework Freq.X), F.K = Freq.bilinX → F.G = Freq.heatX →
    F.D = Freq.dilX → ∀ (P : ℝ) (k : ℕ) (θ b : ℝ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (J : E →L[ℝ] Freq.X) (ψ : TestLift E J b) (hl : 0 < Real.exp (-(P / k)))
    (hl1 : Real.exp (-(P / k)) ≤ 1),
    0 < P → 0 < k → MildFramework.stepLength P k ≤ 1 / 2 → Real.exp (-(P / k)) ^ (1 / 4 : ℝ) < θ →
    θ < 1 → 0 < b → ∀ δ : ℝ, 0 < δ → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ (T : ℝ) (hT : 0 < T) (hT1 : T ≤ 1), T < T₀ →
      ∀ Jt : E →L[ℝ] V, (∀ e, Jt e = (T ^ (1 / 4 : ℝ)) • toV (transplantField T (ψ.field e))) →
      ‖(torusRestrict _ b T (Real.exp (-(P / k)))).comp
          ((Ring.inverse (1 - torusShift hK T (Real.exp (-(P / k))) θ hT hT1 hl hl1)).comp
            (torusSeed hK T (Real.exp (-(P / k))) hT hT1 hl hl1 Jt)) -
        (r3Restrict _ b).comp ((Ring.inverse (1 - r3Shift F P k θ)).comp (r3Seed F P k J))‖ ≤ δ

def AdvectShellBounds : Prop :=
  (∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : Space → Space) (hφ : IsTestField φ) (b : ℝ) (ζ : ShellData),
    (eLpNorm (advectShell φ hφ b ζ : Space → Space) (3 / 2) volume).toReal ≤ C * ‖Freq.embedX φ‖ * ‖ζ‖) ∧
  ∀ (φ : Space → Space) (hφ : IsTestField φ) (b : ℝ) (ζ : ShellData),
    ∀ᵐ y ∂volume, y ∉ Metric.closedBall (0 : Space) b → (advectShell φ hφ b ζ : Space → Space) y = 0

end Breakdown.Periodic

/-! ### Lemmas shared by several modules -/

namespace Breakdown.Periodic

section

open MeasureTheory Set Real

/-- For every sequence `B` of bounded operators on a real normed space `X` and every `m`,
`shiftChain B m m` is the identity map of `X`. -/
theorem shiftChain_self {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (B : ℕ → X →L[ℝ] X)
    (m : ℕ) : shiftChain B m m = ContinuousLinearMap.id ℝ X := by
  cases m <;> simp [shiftChain]

/-- For a sequence `B` of bounded operators on a real normed space and `m ≤ n`,
`shiftChain B m (n + 1) = (B n).comp (shiftChain B m n)`: the chain to `n + 1` is the chain
to `n` followed by `B n`. -/
theorem shiftChain_succ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : ℕ → X →L[ℝ] X) {m n : ℕ} (h : m ≤ n) :
    shiftChain B m (n + 1) = (B n).comp (shiftChain B m n) := by
  simp only [shiftChain]
  rw [ite_eq_right (by omega)]

end

end Breakdown.Periodic

namespace Breakdown.Periodic

open MeasureTheory Set Real in
/-- The value of a chain of piece operators. Let `B n z s = c • A n s (pieceEnd L z)` for all `n`,
`z`, `s`, let `A m s = Ψ 0 s` and `(A (m + j + 1) s).comp (Ψ j L) = Ψ (j + 1) s` for all `j`, `s`.
Then `shiftChain B m (m + j + 1) y s = c ^ (j + 1) • Ψ j s (pieceEnd L y)` for every `j` and `s`
in `[0, L]`. -/
theorem compareChain_apply {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {L : ℝ} (hL : 0 ≤ L)
    (B : ℕ → Piece Y L →L[ℝ] Piece Y L) (c : ℝ) (A : ℕ → ℝ → Y →L[ℝ] Y)
    (hB : ∀ n (z : Piece Y L) (s : Icc (0 : ℝ) L), B n z s = c • A n s (pieceEnd L z))
    (m : ℕ) (Ψ : ℕ → ℝ → Y →L[ℝ] Y) (h0 : ∀ s : Icc (0 : ℝ) L, A m s = Ψ 0 s)
    (hs : ∀ (j : ℕ) (s : Icc (0 : ℝ) L), (A (m + j + 1) s).comp (Ψ j L) = Ψ (j + 1) s)
    (y : Piece Y L) : ∀ (j : ℕ) (s : Icc (0 : ℝ) L),
      shiftChain B m (m + j + 1) y s = c ^ (j + 1) • Ψ j s (pieceEnd L y) := by
  intro j
  induction j with
  | zero =>
    intro s
    rw [Nat.add_zero, shiftChain_succ _ le_rfl, shiftChain_self, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, hB, h0, zero_add, pow_one]
  | succ j ih =>
    intro s
    rw [show m + (j + 1) + 1 = (m + j + 1) + 1 by omega, shiftChain_succ _ (by omega),
      ContinuousLinearMap.comp_apply, hB, pieceEnd_eq hL, ih, map_smul, smul_smul, ← pow_succ',
      ← hs j s]
    rfl

end Breakdown.Periodic
