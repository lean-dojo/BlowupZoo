/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.MeshDefs

/-!
# Statements for the proof of the tail majorant

## Motivation

The tail majorant is proved in seven steps in separate modules. This module states the
propositions that these steps prove and defines the functions they share. It serves the
analogue with fractional dissipation (question `unforced`), in the cell calculus.

## The idea

`T.angleField m B w o p θ` is the product of the multipliers with the input before the
angular mode is taken. `T.radialInput` is the part of the input with a fixed radial degree,
as a function of `(z, θ)`; `T.heightInput` is the part with a fixed height degree, as a
function of `(r, θ)`. The chain of statements is: at a fixed angle, the branch for a high
radial index and the branch for a high height index; their sum, the slice statement; the
energy of the inputs averaged over the angle; the tail bound averaged over the angle; the
exchange of the coefficient and the angular mode; and the tail bound for finite sets of
index pairs.

## Main results

The module has only definitions and statements.

* **definition** `Breakdown.CellCert.CellAnalysis.TailFamily.angleField`,
  `Breakdown.CellCert.CellAnalysis.TailFamily.radialInput`,
  `Breakdown.CellCert.CellAnalysis.TailFamily.heightInput`: the three functions above.
* **definition** `Breakdown.CellCert.CellAnalysis.RadialBranchStatement`,
  `Breakdown.CellCert.CellAnalysis.HeightBranchStatement`,
  `Breakdown.CellCert.CellAnalysis.AngleSliceStatement`: the bounds at a fixed angle of the
  squared coefficients of the angle field with `D < j'`, with `D < l'`, and with
  `D < max j l`, by weighted integrals of the squared inputs.
* **definition** `Breakdown.CellCert.CellAnalysis.InputEnergyStatement`: the averages over the
  angle of the input integrals are sums of squared coefficients.
* **definition** `Breakdown.CellCert.CellAnalysis.AngleTailStatement`: the average over the
  angle of the squared far coefficients of the angle field is at most the majorant.
* **definition** `Breakdown.CellCert.CellAnalysis.CoefModeStatement`: the coefficient of an
  output mode is the angular Fourier coefficient of the coefficient of the angle field, which
  is square integrable in the angle.
* **definition** `Breakdown.CellCert.CellAnalysis.TailFiniteStatement`: the tail majorant for
  finite sets of index pairs.

## Relations

`Breakdown.CellCert.CellAnalysis.TailFamily`, `Breakdown.CellCert.CellAnalysis.IsTailRegular` and
`Breakdown.CellCert.CellAnalysis.IsTailBounds` are defined in
`NavierStokes.Unforced.FracCell.StatementDefs` and `NavierStokes.Unforced.FracCell.MeshDefs`. The
statements are proved in `NavierStokes.Unforced.FracCell.MeshTailRadial`,
`NavierStokes.Unforced.FracCell.MeshTailHeight`, `NavierStokes.Unforced.FracCell.MeshTailSlice`,
`NavierStokes.Unforced.FracCell.MeshTailEnergy`, `NavierStokes.Unforced.FracCell.MeshTailAngle`,
`NavierStokes.Unforced.FracCell.MeshTailCoef` and
`NavierStokes.Unforced.FracCell.MeshTailFinite`.

## What stays open

The module proves nothing. Each statement is a proposition; the proofs are in other modules.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellAnalysis

open SteadyCert Assembly

def TailFamily.angleField {I O : Type} [Fintype I] [Fintype O] (T : TailFamily I O) (m : ℕ) (B : CellBases)
    (w : (i : I) → ℤ → ℕ → ℕ → Fin (T.dim i) → ℂ) (o : O) (p : ℝ × ℝ) (θ : ℝ) : ℂ :=
  ∑ i, ∑ c : Fin (T.dim i), T.mult i o c p θ * T.inputFn m B w i c p θ

def TailFiniteStatement : Prop :=
  ∀ (K : CellBox) (B : CellBases), IsCellBox K → IsCellBases K B → ∀ (m : ℕ), 1 ≤ m → ∀ (D : ℕ)
    {I O : Type} [Fintype I] [Fintype O] (T : TailFamily I O), IsTailRegular K T → IsTailBounds K B D T →
      ∀ w : (i : I) → ℤ → ℕ → ℕ → Fin (T.dim i) → ℂ, ∀ F : Finset (ℕ × ℕ),
        (∑ o, T.outWeight o * ∑ n ∈ T.outModes o, ∑ jl ∈ F,
            (if D < max jl.1 jl.2 then ‖B.coef K (T.outputMode m B w o n) jl.1 jl.2‖ ^ 2 else 0))
          ≤ T.majorant w

def CoefModeStatement : Prop :=
  ∀ (K : CellBox) (B : CellBases), IsCellBox K → ∀ (m : ℕ) {I O : Type} [Fintype I] [Fintype O]
    (T : TailFamily I O), IsTailRegular K T → ∀ (w : (i : I) → ℤ → ℕ → ℕ → Fin (T.dim i) → ℂ) (o : O) (n : ℤ) (j l : ℕ),
      B.coef K (T.outputMode m B w o n) j l
          = (1 / (2 * Real.pi) : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              Complex.exp (-(azimuth m n * θ : ℝ) * Complex.I) * B.coef K (fun p => T.angleField m B w o p θ) j l
        ∧ MemLp (fun θ => B.coef K (fun p => T.angleField m B w o p θ) j l) 2
            (volume.restrict (Set.Ioc 0 (2 * Real.pi)))

def AngleTailStatement : Prop :=
  ∀ (K : CellBox) (B : CellBases), IsCellBox K → IsCellBases K B → ∀ (m : ℕ), 1 ≤ m → ∀ (D : ℕ)
    {I O : Type} [Fintype I] [Fintype O] (T : TailFamily I O), IsTailRegular K T → IsTailBounds K B D T →
      ∀ w : (i : I) → ℤ → ℕ → ℕ → Fin (T.dim i) → ℂ, ∀ F : Finset (ℕ × ℕ),
        (∑ o, T.outWeight o * ((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ jl ∈ F,
            (if D < max jl.1 jl.2 then ‖B.coef K (fun p => T.angleField m B w o p θ) jl.1 jl.2‖ ^ 2 else 0)))
          ≤ T.majorant w

def TailFamily.radialInput {I O : Type} [Fintype I] [Fintype O] (T : TailFamily I O) (m : ℕ) (B : CellBases)
    (w : (i : I) → ℤ → ℕ → ℕ → Fin (T.dim i) → ℂ) (i : I) (j : ℕ) (c : Fin (T.dim i)) (z θ : ℝ) : ℂ :=
  ∑ n' ∈ T.inModes, ∑ l ∈ Finset.range (T.inputDeg i + 1),
    w i n' j l c * (B.heightPoly l z : ℂ) * Complex.exp ((azimuth m n' * θ : ℝ) * Complex.I)

def TailFamily.heightInput {I O : Type} [Fintype I] [Fintype O] (T : TailFamily I O) (m : ℕ) (B : CellBases)
    (w : (i : I) → ℤ → ℕ → ℕ → Fin (T.dim i) → ℂ) (i : I) (l : ℕ) (c : Fin (T.dim i)) (r θ : ℝ) : ℂ :=
  ∑ n' ∈ T.inModes, ∑ j ∈ Finset.range (T.inputDeg i + 1),
    w i n' j l c * (B.radialPoly j r : ℂ) * Complex.exp ((azimuth m n' * θ : ℝ) * Complex.I)

def AngleSliceStatement : Prop :=
  ∀ (K : CellBox) (B : CellBases), IsCellBox K → IsCellBases K B → ∀ (m : ℕ) (D : ℕ)
    {I O : Type} [Fintype I] [Fintype O] (T : TailFamily I O), IsTailRegular K T → IsTailBounds K B D T →
      ∀ (w : (i : I) → ℤ → ℕ → ℕ → Fin (T.dim i) → ℂ) (F : Finset (ℕ × ℕ)) (θ : ℝ),
        (∀ i o c, AEStronglyMeasurable (fun p => T.mult i o c p θ) (volume.restrict K.rect)) →
        (∑ o, T.outWeight o * ∑ jl ∈ F,
            (if D < max jl.1 jl.2 then ‖B.coef K (fun p => T.angleField m B w o p θ) jl.1 jl.2‖ ^ 2 else 0))
          ≤ (∑ i, ∑ j ∈ Finset.range (T.inputDeg i + 1), T.radialTotal * T.radialBound i j *
                ∫ z in Set.Icc K.z₁ K.z₂, ∑ c, ‖T.radialInput m B w i j c z θ‖ ^ 2)
            + ∑ i, ∑ l ∈ Finset.range (T.inputDeg i + 1), T.heightTotal * T.heightBound i l *
                ∫ r in Set.Icc K.r₁ K.r₂, K.lineWeight r * ∑ c, ‖T.heightInput m B w i l c r θ‖ ^ 2

def InputEnergyStatement : Prop :=
  ∀ (K : CellBox) (B : CellBases), IsCellBox K → IsCellBases K B → ∀ (m : ℕ), 1 ≤ m →
    ∀ {I O : Type} [Fintype I] [Fintype O] (T : TailFamily I O)
      (w : (i : I) → ℤ → ℕ → ℕ → Fin (T.dim i) → ℂ) (i : I) (k : ℕ),
      (IntervalIntegrable (fun θ => ∫ z in Set.Icc K.z₁ K.z₂, ∑ c, ‖T.radialInput m B w i k c z θ‖ ^ 2)
          volume 0 (2 * Real.pi) ∧
        (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (∫ z in Set.Icc K.z₁ K.z₂, ∑ c, ‖T.radialInput m B w i k c z θ‖ ^ 2)
          = ∑ n' ∈ T.inModes, ∑ l ∈ Finset.range (T.inputDeg i + 1), ∑ c, ‖w i n' k l c‖ ^ 2) ∧
      (IntervalIntegrable (fun θ => ∫ r in Set.Icc K.r₁ K.r₂, K.lineWeight r * ∑ c, ‖T.heightInput m B w i k c r θ‖ ^ 2)
          volume 0 (2 * Real.pi) ∧
        (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (∫ r in Set.Icc K.r₁ K.r₂, K.lineWeight r * ∑ c, ‖T.heightInput m B w i k c r θ‖ ^ 2)
          = ∑ n' ∈ T.inModes, ∑ j ∈ Finset.range (T.inputDeg i + 1), ∑ c, ‖w i n' j k c‖ ^ 2)

def RadialBranchStatement : Prop :=
  ∀ (K : CellBox) (B : CellBases), IsCellBox K → IsCellBases K B → ∀ (m : ℕ) (D : ℕ)
    {I O : Type} [Fintype I] [Fintype O] (T : TailFamily I O), IsTailRegular K T → IsTailBounds K B D T →
      ∀ (w : (i : I) → ℤ → ℕ → ℕ → Fin (T.dim i) → ℂ) (F1 F2 : Finset ℕ) (θ : ℝ),
        (∀ i o c, AEStronglyMeasurable (fun p => T.mult i o c p θ) (volume.restrict K.rect)) →
        (∑ o, T.outWeight o * ∑ j' ∈ F1, ∑ l' ∈ F2,
            (if D < j' then ‖B.coef K (fun p => T.angleField m B w o p θ) j' l'‖ ^ 2 else 0))
          ≤ ∑ i, ∑ j ∈ Finset.range (T.inputDeg i + 1), T.radialTotal * T.radialBound i j *
                ∫ z in Set.Icc K.z₁ K.z₂, ∑ c, ‖T.radialInput m B w i j c z θ‖ ^ 2

def HeightBranchStatement : Prop :=
  ∀ (K : CellBox) (B : CellBases), IsCellBox K → IsCellBases K B → ∀ (m : ℕ) (D : ℕ)
    {I O : Type} [Fintype I] [Fintype O] (T : TailFamily I O), IsTailRegular K T → IsTailBounds K B D T →
      ∀ (w : (i : I) → ℤ → ℕ → ℕ → Fin (T.dim i) → ℂ) (F1 F2 : Finset ℕ) (θ : ℝ),
        (∀ i o c, AEStronglyMeasurable (fun p => T.mult i o c p θ) (volume.restrict K.rect)) →
        (∑ o, T.outWeight o * ∑ j' ∈ F1, ∑ l' ∈ F2,
            (if D < l' then ‖B.coef K (fun p => T.angleField m B w o p θ) j' l'‖ ^ 2 else 0))
          ≤ ∑ i, ∑ l ∈ Finset.range (T.inputDeg i + 1), T.heightTotal * T.heightBound i l *
                ∫ r in Set.Icc K.r₁ K.r₂, K.lineWeight r * ∑ c, ‖T.heightInput m B w i l c r θ‖ ^ 2

end CellAnalysis

end CellCert

end Breakdown
