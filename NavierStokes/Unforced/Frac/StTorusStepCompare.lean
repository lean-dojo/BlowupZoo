/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Frac.StTorusInverse
public import NavierStokes.Unforced.Torus.CompareStatements
public import PDE.Analysis.Complex.Definitions

/-!
# Statements for the comparison of the torus with the whole space, fractional case

## Motivation

The comparison step shows that the linearized problem on the torus, seen through shell data,
is close to the one on `ℝ³` when the final time `T` is small. How is this split into lemmas
when the scaling is that of the fractional equation? This module holds the definitions of
that step and the propositions that the modules `Frac.TorusCompare*` prove. It serves the
analogue with fractional dissipation of the comparison step of the torus chain
(question `unforced`).

## The idea

The inverse of `1 - shift` on sequences of pieces is a Neumann series whose terms are
products of consecutive shift steps (`shiftChain` of the folder `Torus`). Composed with the
source operator and the restriction to shell data it gives a lower triangular matrix with the
entries `fracR3Entry` and `fracTorusEntry`. The propositions state, in order: closed formulas
for the products, for the source operators and for the entries; the tools for one entry (a
change of frame between two scales, and the semigroup law of the projected heat flow); the
comparison of finitely many entries for small `T` and a geometric bound `(λ^κ/θ)ʲ` for all
entries, with `κ = 1 - 3/(4α)`; formulas for the seed; and the two conclusions, for the
source part and for the seed part.

## Main results

The module has only definitions: four objects and fourteen propositions.

* **definition** `Breakdown.Periodic.fracR3Step`, `Breakdown.Periodic.fracTorusStep`: one
  shift step on `ℝ³` and on the torus.
* **definition** `Breakdown.Periodic.fracR3Entry`, `Breakdown.Periodic.fracTorusEntry`: the
  shell data at step `n` and time `s` of the source of step `m` carried through the shift
  steps from `m` to `n`.
* **definition** `Breakdown.Periodic.FracR3EntryFormula`,
  `Breakdown.Periodic.FracTorusEntryFormula`: the entry from `m` to `m + j` is `θ^(-j)` times
  a sum of time integrals of the weights against the restricted source flow of the advected
  shell data, at the time `1 - σ - λʲ (1 - s)`.
* **definition** `Breakdown.Periodic.FracFrameChange`: for `0 < c ≤ 1`, the difference of
  shell data at the scales `μ simScale α c` and radius `b`, after the dilation by `c`, is at
  most `c^κ` times the difference at the scale `μ` and radius `√(simScale α c) b`.
* **definition** `Breakdown.Periodic.FracWindowBound`: for every `j₀` and `η > 0` there is
  `T₀ > 0` such that for `T < T₀` the torus entry and the entry on `ℝ³` from `m` to `m + j`
  differ by at most `η ‖ζ‖` for all `j ≤ j₀`.
* **definition** `Breakdown.Periodic.FracTailBound`: there is `K ≥ 0` such that both entries
  from `m` to `m + j` are at most `K (λ^κ/θ)ʲ ‖ζ‖` whenever `√(simScale α T) b ≤ 1/8`.
* **definition** `Breakdown.Periodic.FracLambdaComparison`,
  `Breakdown.Periodic.FracSeedComparison`: for every `δ > 0` the source parts, respectively
  the seed parts, of the two linearized problems differ by at most `δ` in operator norm for
  small `T`.
* and 7 further propositions: the formulas for the products of shift steps, for the source
  operators and for the seeds, and the semigroup law
  `fracHeatX α t ∘ fracHeatSolenoidal α τ = fracHeatSolenoidal α (t + τ)`.

## Relations

The module imports `NavierStokes.Unforced.Frac.StTorusInverse`, which defines the operators
and `Breakdown.Periodic.FracComparisonSmall`, and `NavierStokes.Unforced.Torus.CompareStatements`.
The propositions are proved in the modules `Frac.TorusCompare*`, for example
`NavierStokes.Unforced.Frac.TorusCompareChain`, `NavierStokes.Unforced.Frac.TorusCompareEntryR3`,
`NavierStokes.Unforced.Frac.TorusCompareWindow` and `NavierStokes.Unforced.Frac.TorusCompareTail`;
`NavierStokes.Unforced.Frac.TorusCompareFinal` combines the two conclusions.

## What stays open

Nothing is proved here: the module states propositions. Their proofs are in the modules
`Frac.TorusCompare*`.
-/

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Periodic

def fracR3Step {κ : ℝ} (F : ScaledMildFramework Freq.X κ) (P : ℝ) (k : ℕ) (θ : ℝ) :
    ℕ → Piece Freq.X (MildFramework.stepLength P k) →L[ℝ] Piece Freq.X (MildFramework.stepLength P k) :=
  fun _ => θ⁻¹ • (F.stepFree P k).comp (F.stepEnd P k)

def fracTorusStep (α : ℝ) (hα : 1 < α) (T lam θ : ℝ) (hT : 0 < T) (hT1 : T ≤ 1) (hl : 0 < lam)
    (hl1 : lam ≤ 1) : ℕ → Piece V (1 - lam) →L[ℝ] Piece V (1 - lam) :=
  fun n => (lam ^ dilExponent α / θ) •
    ((fracStepFrame α hα (stepScale T lam (n + 1)) (stepScale_pos hT hl (n + 1))
      (stepScale_le_one hT1 hl hl1 (n + 1))).pieceFree (1 - lam)).comp (pieceEnd (1 - lam))

def fracR3Entry (α : ℝ) {κ : ℝ} (F : ScaledMildFramework Freq.X κ) (P : ℝ) (k : ℕ) (θ b : ℝ)
    (A : Approximant (MildFramework.stepLength P k) b) (ζ : ShellSeq (MildFramework.stepLength P k))
    (m n : ℕ) (s : Icc (0 : ℝ) (MildFramework.stepLength P k)) : ShellData :=
  restrictR3 b (shiftChain (fracR3Step F P k θ) m n (fracR3Lambda α A ζ m) s)

def fracTorusEntry (α : ℝ) (hα : 1 < α) (T lam θ : ℝ) (hT : 0 < T) (hT1 : T ≤ 1) (hl : 0 < lam)
    (hl1 : lam ≤ 1) (b : ℝ) (A : Approximant (1 - lam) b) (ζ : ShellSeq (1 - lam)) (m n : ℕ)
    (s : Icc (0 : ℝ) (1 - lam)) : ShellData :=
  restrictTorus (simScale α (stepScale T lam n)) b
    (shiftChain (fracTorusStep α hα T lam θ hT hT1 hl hl1) m n (fracTorusLambda α A T lam ζ m) s)

def FracR3ChainFormula (α : ℝ) : Prop :=
  ∀ (F : ScaledMildFramework Freq.X (dilExponent α)), F.G = Freq.fracHeatX α → F.D = Freq.fracDilX α →
    ∀ (P : ℝ) (k : ℕ) (θ : ℝ), 0 < P → 0 < k → ∀ (y : Piece Freq.X (MildFramework.stepLength P k)) (m j : ℕ)
    (s : Icc (0 : ℝ) (MildFramework.stepLength P k)),
      shiftChain (fracR3Step F P k θ) m (m + j + 1) y s =
        (θ⁻¹) ^ (j + 1) • Freq.fracDilX α (Real.exp (-(P / k)) ^ (j + 1))
          (Freq.fracHeatX α (Real.exp (-(P / k)) ^ (j + 1) * s + Real.exp (-(P / k)) - Real.exp (-(P / k)) ^ (j + 1))
            (pieceEnd (MildFramework.stepLength P k) y))

def FracTorusChainFormula (α : ℝ) (hα : 1 < α) : Prop :=
  ∀ (T lam θ : ℝ) (hT : 0 < T) (hT1 : T ≤ 1) (hl : 0 < lam) (hl1 : lam ≤ 1),
    lam < 1 → ∀ (y : Piece V (1 - lam)) (m j : ℕ) (s : Icc (0 : ℝ) (1 - lam)),
      shiftChain (fracTorusStep α hα T lam θ hT hT1 hl hl1) m (m + j + 1) y s =
        (lam ^ dilExponent α / θ) ^ (j + 1) •
          fracTorusHeat α (stepScale T lam m * (lam ^ (j + 1) * s + lam - lam ^ (j + 1))) (pieceEnd (1 - lam) y)

def FracHeatSolenoidalShift (α : ℝ) : Prop :=
  ∀ t τ : ℝ, 0 ≤ t → 0 < τ → ∀ A : Freq.L2R,
    Freq.fracHeatX α t (Freq.fracHeatSolenoidal α τ A) = Freq.fracHeatSolenoidal α (t + τ) A

def FracR3LambdaFormula (α : ℝ) : Prop :=
  ∀ (L b : ℝ) (A : Approximant L b), 0 < L → L ≤ 1 → ∀ (ζ : ShellSeq L) (m : ℕ) (s : Icc (0 : ℝ) L),
    fracR3Lambda α A ζ m s = ∑ l, ∫ σ in (0 : ℝ)..s, extendPiece (A.weight m l) σ •
      fracLambdaR3 α (A.field m l) (A.isTest m l) b (s - σ) (extendPiece (ζ m) σ)

def FracTorusLambdaFormula (α : ℝ) : Prop :=
  ∀ (L b T lam : ℝ) (A : Approximant L b), 0 < L → L ≤ 1 → 0 < T → T ≤ 1 → 0 < lam → lam ≤ 1 →
    0 < b → Real.sqrt (simScale α T) * b ≤ 1 / 8 → ∀ (ζ : ShellSeq L) (m : ℕ) (s : Icc (0 : ℝ) L),
      fracTorusLambda α A T lam ζ m s = ∑ l, ∫ σ in (0 : ℝ)..s, extendPiece (A.weight m l) σ •
        fracLambdaTorus α (A.field m l) (A.isTest m l) b (stepScale T lam m) (s - σ) (extendPiece (ζ m) σ)

def FracR3EntryFormula (α : ℝ) : Prop :=
  ∀ (F : ScaledMildFramework Freq.X (dilExponent α)), F.K = Freq.fracBilinX α → F.G = Freq.fracHeatX α →
    F.D = Freq.fracDilX α →
    ∀ (P : ℝ) (k : ℕ) (θ b : ℝ) (A : Approximant (MildFramework.stepLength P k) b),
    0 < P → 0 < k → MildFramework.stepLength P k ≤ 1 / 2 → 0 < θ → 0 < b →
    ∀ (ζ : ShellSeq (MildFramework.stepLength P k)) (m j : ℕ) (s : Icc (0 : ℝ) (MildFramework.stepLength P k)),
      fracR3Entry α F P k θ b A ζ m (m + j) s = (θ⁻¹) ^ j • ∑ l,
        ∫ σ in (0 : ℝ)..(if j = 0 then (s : ℝ) else MildFramework.stepLength P k),
          extendPiece (A.weight m l) σ • restrictR3 b (Freq.fracDilX α (Real.exp (-(P / k)) ^ j)
            (-(Freq.fracHeatSolenoidal α (1 - σ - Real.exp (-(P / k)) ^ j * (1 - s))
              (advectShell (A.field m l) (A.isTest m l) b (extendPiece (ζ m) σ)))))

def FracTorusEntryFormula (α : ℝ) (hα : 1 < α) : Prop :=
  ∀ (T lam θ : ℝ) (hT : 0 < T) (hT1 : T ≤ 1) (hl : 0 < lam) (hl1 : lam ≤ 1)
    (b : ℝ) (A : Approximant (1 - lam) b), lam < 1 → 1 / 2 ≤ lam → 0 < θ → 0 < b →
    Real.sqrt (simScale α T) * b ≤ 1 / 8 → ∀ (ζ : ShellSeq (1 - lam)) (m j : ℕ) (s : Icc (0 : ℝ) (1 - lam)),
      fracTorusEntry α hα T lam θ hT hT1 hl hl1 b A ζ m (m + j) s = (θ⁻¹) ^ j • ∑ l,
        ∫ σ in (0 : ℝ)..(if j = 0 then (s : ℝ) else 1 - lam),
          extendPiece (A.weight m l) σ • restrictTorus (simScale α (stepScale T lam (m + j))) b
            ((lam ^ j) ^ dilExponent α • (-((stepScale T lam m) ^ (-(1 / (4 * α))) •
              fracSourceOp α (stepScale T lam m) (1 - σ - lam ^ j * (1 - s))
                (advectShell (A.field m l) (A.isTest m l) b (extendPiece (ζ m) σ)))))

def FracFrameChange (α : ℝ) : Prop :=
  ∀ (μ c b : ℝ), 0 < c → c ≤ 1 → IsShellScale μ (Real.sqrt (simScale α c) * b) → ∀ (Z : V) (Y : Freq.X),
    ‖restrictTorus (μ * simScale α c) b (c ^ dilExponent α • Z) - restrictR3 b (Freq.fracDilX α c Y)‖ ≤
      c ^ dilExponent α *
        ‖restrictTorus μ (Real.sqrt (simScale α c) * b) Z - restrictR3 (Real.sqrt (simScale α c) * b) Y‖

def FracWindowBound (α : ℝ) (hα : 1 < α) : Prop :=
  ∀ (F : ScaledMildFramework Freq.X (dilExponent α)), F.K = Freq.fracBilinX α → F.G = Freq.fracHeatX α →
    F.D = Freq.fracDilX α → ∀ (P : ℝ) (k : ℕ) (θ b : ℝ) (A : Approximant (MildFramework.stepLength P k) b)
    (hl : 0 < Real.exp (-(P / k))) (hl1 : Real.exp (-(P / k)) ≤ 1),
    0 < P → 0 < k → MildFramework.stepLength P k ≤ 1 / 2 → Real.exp (-(P / k)) ^ dilExponent α < θ →
    θ < 1 → 0 < b → ∀ (j₀ : ℕ) (η : ℝ), 0 < η → ∃ T₀ : ℝ, 0 < T₀ ∧
      ∀ (T : ℝ) (hT : 0 < T) (hT1 : T ≤ 1), T < T₀ →
      ∀ (ζ : ShellSeq (MildFramework.stepLength P k)) (m j : ℕ), j ≤ j₀ →
      ∀ s : Icc (0 : ℝ) (MildFramework.stepLength P k),
        ‖fracTorusEntry α hα T (Real.exp (-(P / k))) θ hT hT1 hl hl1 b A ζ m (m + j) s -
          fracR3Entry α F P k θ b A ζ m (m + j) s‖ ≤ η * ‖ζ‖

def FracTailBound (α : ℝ) (hα : 1 < α) : Prop :=
  ∀ (F : ScaledMildFramework Freq.X (dilExponent α)), F.K = Freq.fracBilinX α → F.G = Freq.fracHeatX α →
    F.D = Freq.fracDilX α → ∀ (P : ℝ) (k : ℕ) (θ b : ℝ) (A : Approximant (MildFramework.stepLength P k) b)
    (hl : 0 < Real.exp (-(P / k))) (hl1 : Real.exp (-(P / k)) ≤ 1),
    0 < P → 0 < k → MildFramework.stepLength P k ≤ 1 / 2 → Real.exp (-(P / k)) ^ dilExponent α < θ →
    θ < 1 → 0 < b → ∃ K : ℝ, 0 ≤ K ∧
      ∀ (T : ℝ) (hT : 0 < T) (hT1 : T ≤ 1), Real.sqrt (simScale α T) * b ≤ 1 / 8 →
      ∀ (ζ : ShellSeq (MildFramework.stepLength P k)) (m j : ℕ) (s : Icc (0 : ℝ) (MildFramework.stepLength P k)),
        ‖fracTorusEntry α hα T (Real.exp (-(P / k))) θ hT hT1 hl hl1 b A ζ m (m + j) s‖ ≤
          K * (Real.exp (-(P / k)) ^ dilExponent α / θ) ^ j * ‖ζ‖ ∧
        ‖fracR3Entry α F P k θ b A ζ m (m + j) s‖ ≤ K * (Real.exp (-(P / k)) ^ dilExponent α / θ) ^ j * ‖ζ‖

def FracR3SeedEntry (α : ℝ) : Prop :=
  ∀ (F : ScaledMildFramework Freq.X (dilExponent α)), F.G = Freq.fracHeatX α → F.D = Freq.fracDilX α →
    ∀ (P : ℝ) (k : ℕ) (θ : ℝ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (J : E →L[ℝ] Freq.X),
    0 < P → 0 < k → Real.exp (-(P / k)) ^ dilExponent α < θ → θ < 1 →
    ∀ (e : E) (n : ℕ) (s : Icc (0 : ℝ) (MildFramework.stepLength P k)),
      (Ring.inverse (1 - fracR3Shift F P k θ) (fracR3Seed F P k J e)) n s =
        (θ⁻¹) ^ n • Freq.fracHeatX α (s + (Real.exp (-(P / k)) ^ n)⁻¹ - 1)
          (Freq.fracDilX α (Real.exp (-(P / k)) ^ n) (J e))

def FracTorusSeedEntry (α : ℝ) (hα : 1 < α) : Prop :=
  ∀ (T lam θ : ℝ) (hT : 0 < T) (hT1 : T ≤ 1) (hl : 0 < lam) (hl1 : lam ≤ 1)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (Jt : E →L[ℝ] V),
    lam < 1 → lam ^ dilExponent α < θ → θ < 1 → ∀ (e : E) (n : ℕ) (s : Icc (0 : ℝ) (1 - lam)),
      (Ring.inverse (1 - fracTorusShift α hα T lam θ hT hT1 hl hl1)
          (fracTorusSeed α hα T lam hT hT1 hl hl1 Jt e)) n s =
        (lam ^ dilExponent α / θ) ^ n • fracTorusHeat α (T * (lam ^ n * s + 1 - lam ^ n)) (Jt e)

def FracLambdaComparison (α : ℝ) (hα : 1 < α) : Prop :=
  ∀ (F : ScaledMildFramework Freq.X (dilExponent α)), F.K = Freq.fracBilinX α → F.G = Freq.fracHeatX α →
    F.D = Freq.fracDilX α → ∀ (P : ℝ) (k : ℕ) (θ b : ℝ)
    (A : Approximant (MildFramework.stepLength P k) b) (hl : 0 < Real.exp (-(P / k)))
    (hl1 : Real.exp (-(P / k)) ≤ 1),
    0 < P → 0 < k → MildFramework.stepLength P k ≤ 1 / 2 → Real.exp (-(P / k)) ^ dilExponent α < θ →
    θ < 1 → 0 < b → ∀ δ : ℝ, 0 < δ → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ (T : ℝ) (hT : 0 < T) (hT1 : T ≤ 1), T < T₀ →
      ‖(fracTorusRestrict α _ b T (Real.exp (-(P / k)))).comp
          ((Ring.inverse (1 - fracTorusShift α hα T (Real.exp (-(P / k))) θ hT hT1 hl hl1)).comp
            (fracTorusLambda α A T (Real.exp (-(P / k))))) -
        (r3Restrict _ b).comp ((Ring.inverse (1 - fracR3Shift F P k θ)).comp (fracR3Lambda α A))‖ ≤ δ

def FracSeedComparison (α : ℝ) (hα : 1 < α) : Prop :=
  ∀ (F : ScaledMildFramework Freq.X (dilExponent α)), F.K = Freq.fracBilinX α → F.G = Freq.fracHeatX α →
    F.D = Freq.fracDilX α → ∀ (P : ℝ) (k : ℕ) (θ b : ℝ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (J : E →L[ℝ] Freq.X) (ψ : TestLift E J b) (hl : 0 < Real.exp (-(P / k)))
    (hl1 : Real.exp (-(P / k)) ≤ 1),
    0 < P → 0 < k → MildFramework.stepLength P k ≤ 1 / 2 → Real.exp (-(P / k)) ^ dilExponent α < θ →
    θ < 1 → 0 < b → ∀ δ : ℝ, 0 < δ → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ (T : ℝ) (hT : 0 < T) (hT1 : T ≤ 1), T < T₀ →
      ∀ Jt : E →L[ℝ] V,
        (∀ e, Jt e = (simScale α T ^ (1 / 4 : ℝ)) • toV (transplantField (simScale α T) (ψ.field e))) →
      ‖(fracTorusRestrict α _ b T (Real.exp (-(P / k)))).comp
          ((Ring.inverse (1 - fracTorusShift α hα T (Real.exp (-(P / k))) θ hT hT1 hl hl1)).comp
            (fracTorusSeed α hα T (Real.exp (-(P / k))) hT hT1 hl hl1 Jt)) -
        (r3Restrict _ b).comp ((Ring.inverse (1 - fracR3Shift F P k θ)).comp (fracR3Seed F P k J))‖ ≤ δ

end Breakdown.Periodic
