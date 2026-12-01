/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Statement.Ladders
public import AffineCore.Design.Statement.Rates
public import AffineCore.Gauge.Statement.TimeRegularity.Letters
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Sheaves.Init

/-!
# Transfer to the gauge

Lemma 4.19(ii) passes derivative bounds through `sin` and `cos` by the chain rule, and the items
`Pi1` to `Pi8` of Proposition 4.20 restate the ladder bounds of Proposition 4.11 in the gauge `Π_m`
of Theorem A, for the stirring angle, the tilts, the directions, the vorticities, the gradient
amplitudes, the covectors, `Θ_m` and `OmegaHat`.
-/

public section

noncomputable section
open Set
open scoped ContDiff

namespace AffineCore

namespace TimeRegularity

open BoussinesqBlowup Ladders

/-- The Leibniz convolution `∑_j (k choose j) C_j C'_{k-j}` of two constant sequences. -/
@[expose] def convSeq (C C' : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * C j * C' (k - j)

/-- Lemma 4.19(ii): for constants `C` there are constants `C'` such that whenever the derivatives of
order `1 ≤ k ≤ n` of a smooth `φ` are at most `C_k P^k`, the functions `sin φ` and `cos φ` are
`P`-controlled with size `1` and constants `C'`. -/
@[expose] def SinCosControlStatement : Prop :=
  ∀ C : ℕ → ℝ, IsConstSeq C → ∃ C' : ℕ → ℝ, IsConstSeq C' ∧
    ∀ (n : ℕ) (t₁ T P : ℝ) (phi : ℝ → ℝ),
      ContDiffOn ℝ ∞ phi (Ico t₁ T) →
      (∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ t ∈ Ico t₁ T,
          ‖iteratedDerivWithin k phi (Ico t₁ T) t‖ ≤ C k * P ^ k) →
        IsPiControlled C' n t₁ T (fun t ↦ Real.sin (phi t)) 1 P ∧
          IsPiControlled C' n t₁ T (fun t ↦ Real.cos (phi t)) 1 P

/-- Item 1: the derivatives of the stirring angle of order `1 ≤ k ≤ Q_m` are at most `C'_k c_Q^k
Π_m^k` after `t_in m`. -/
@[expose] def Pi1 (A : Letters) (C' : ℕ → ℝ) (Q : ℕ → ℕ) (Pi tIn : ℕ → ℝ) (Tstar : ℝ) (psi : ℝ → ℝ)
    (m : ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ Q m → ∀ t ∈ Ico (tIn m) Tstar,
    ‖iteratedDerivWithin k psi (Ico (tIn m) Tstar) t‖ ≤ C' k * A.cQ ^ k * Pi m ^ k

/-- Item 2: the derivatives of every tilt `i ≤ m` of order `1 ≤ k ≤ Q_m` are at most `C'_k` times
`unitTwo`. -/
@[expose]
def Pi2 (A : Letters) (C' : ℕ → ℝ) (Q : ℕ → ℕ) (Pi tIn : ℕ → ℝ) (Tstar : ℝ) (phi : ℕ → ℝ → ℝ)
    (m : ℕ) : Prop :=
  ∀ i : ℕ, i ≤ m → ∀ k : ℕ, 1 ≤ k → k ≤ Q m → ∀ t ∈ Ico (tIn m) Tstar,
    ‖iteratedDerivWithin k (phi i) (Ico (tIn m) Tstar) t‖ ≤ C' k * unitTwo A.cUnit A.cQ Pi m k

/-- Item 3: the directions of the layers `i ≤ m`, their perpendiculars and `sin` and `cos` of their
tilts are `Π_m`-controlled with size `1`. -/
@[expose] def Pi3 (C' : ℕ → ℝ) (Q : ℕ → ℕ) (Pi tIn : ℕ → ℝ) (Tstar : ℝ) (ehat ehatPerp : ℕ → ℝ → R2)
    (phi : ℕ → ℝ → ℝ) (m : ℕ) : Prop :=
  ∀ i : ℕ, i ≤ m →
    IsPiControlled C' (Q m) (tIn m) Tstar (ehat i) 1 (Pi m) ∧
      IsPiControlled C' (Q m) (tIn m) Tstar (ehatPerp i) 1 (Pi m) ∧
        IsPiControlled C' (Q m) (tIn m) Tstar (fun t ↦ Real.sin (phi i t)) 1 (Pi m) ∧
          IsPiControlled C' (Q m) (tIn m) Tstar (fun t ↦ Real.cos (phi i t)) 1 (Pi m)

/-- Item 4: the vorticity of a landed layer `i < m` is at most `C_W σ_i`, and its derivatives are at
most `C'_k σ_i` times the clock sum and times `unitTwo`. -/
@[expose] def Pi4 (W : StageWindows) (A : Letters) (C' : ℕ → ℝ) (Q : ℕ → ℕ) (Pi tIn sig X : ℕ → ℝ)
    (Tstar : ℝ) (Omega : ℕ → ℝ → ℝ) (m : ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i + 1 ≤ m →
    (∀ t ∈ Ico (tIn m) Tstar, ‖Omega i t‖ ≤ W.CW * sig i) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ Q m →
        ClockSummable sig X i k ∧
          ∀ t ∈ Ico (tIn m) Tstar,
            ‖iteratedDerivWithin k (Omega i) (Ico (tIn m) Tstar) t‖ ≤
              C' k * sig i * clockSum sig X i k ∧
              ‖iteratedDerivWithin k (Omega i) (Ico (tIn m) Tstar) t‖ ≤
                C' k * sig i * unitTwo A.cUnit A.cQ Pi m k

/-- Item 5: the gradient amplitude of a landed layer `i < m` is at most `(1 + ε) σ_i^2`, and its
derivatives are bounded through clock sums and by `C'_k σ_i^2` times `unitTwo`. -/
@[expose] def Pi5 (W : StageWindows) (A : Letters) (eps : ℝ) (C' : ℕ → ℝ) (Q : ℕ → ℕ)
    (Pi tIn sig Gam X : ℕ → ℝ)
    (Tstar : ℝ) (Aamp : ℕ → ℝ → ℝ) (m : ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i + 1 ≤ m →
    (∀ t ∈ Ico (tIn m) Tstar, Aamp i t ≤ (1 + eps) * sig i ^ 2) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ Q m →
        ClockSummable sig X (i - 1) (k - 1) ∧ ClockSummable sig X i k ∧
          ∀ t ∈ Ico (tIn m) Tstar,
            ‖iteratedDerivWithin k (Aamp i) (Ico (tIn m) Tstar) t‖ ≤
                cSharpA W * C' k * sig i ^ 2 *
                  (Gam i * clockSum sig X (i - 1) (k - 1) +
                    sig (i - 1) / sig i * (X i ^ k + clockSum sig X i k)) ∧
              ‖iteratedDerivWithin k (Aamp i) (Ico (tIn m) Tstar) t‖ ≤
                C' k * sig i ^ 2 * unitTwo A.cUnit A.cQ Pi m k

/-- Item 6: `‖ζ_m‖` lies in `[ζ_lo, ζ_hi]`, the derivatives of `‖ζ_m‖` and its inverse are bounded
through clock sums and `unitTwo`, and `ζ_m`, its perpendicular, `‖ζ_m‖^2` and its inverse are
`Π_m`-controlled. -/
@[expose]
def Pi6 (W : StageWindows) (A : Letters) (C' : ℕ → ℝ) (Q : ℕ → ℕ) (Pi tIn sig Gam X : ℕ → ℝ)
    (Tstar : ℝ) (zeta zetaPerp : ℕ → ℝ → R2) (m : ℕ) : Prop :=
  (∀ t ∈ Ico (tIn m) Tstar, W.zetaLo ≤ ‖zeta m t‖ ∧ ‖zeta m t‖ ≤ W.zetaHi) ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ Q m →
      ClockSummable sig X (m - 1) (k - 1) ∧
        ∀ t ∈ Ico (tIn m) Tstar,
          ‖iteratedDerivWithin k (fun t ↦ ‖zeta m t‖) (Ico (tIn m) Tstar) t‖ ≤
              A.cZetaDer * C' k * Gam m * clockSum sig X (m - 1) (k - 1) ∧
            ‖iteratedDerivWithin k (fun t ↦ ‖zeta m t‖⁻¹) (Ico (tIn m) Tstar) t‖ ≤
              A.cZetaDer * C' k * Gam m * clockSum sig X (m - 1) (k - 1) ∧
            ‖iteratedDerivWithin k (fun t ↦ ‖zeta m t‖) (Ico (tIn m) Tstar) t‖ ≤
              C' k * unitTwo A.cUnit A.cQ Pi m k ∧
            ‖iteratedDerivWithin k (fun t ↦ ‖zeta m t‖⁻¹) (Ico (tIn m) Tstar) t‖ ≤
              C' k * unitTwo A.cUnit A.cQ Pi m k) ∧
      IsPiControlled C' (Q m) (tIn m) Tstar (zeta m) W.zetaHi (Pi m) ∧
        IsPiControlled C' (Q m) (tIn m) Tstar (zetaPerp m) W.zetaHi (Pi m) ∧
          IsPiControlled C' (Q m) (tIn m) Tstar (fun t ↦ ‖zeta m t‖ ^ 2) (cZetaSq W) (Pi m) ∧
            IsPiControlled C' (Q m) (tIn m) Tstar (fun t ↦ (‖zeta m t‖ ^ 2)⁻¹) (cKappaInv W) (Pi m)

/-- Item 7: `|Θ_m| ≤ θ*_m`, and its derivatives are at most `C'_k θ*_m` times `unitTwo`. -/
@[expose] def Pi7 (A : Letters) (C' : ℕ → ℝ) (Q : ℕ → ℕ) (Pi tIn thetaStar : ℕ → ℝ) (Tstar : ℝ)
    (Theta : ℕ → ℝ → ℝ) (m : ℕ) : Prop :=
  (∀ t ∈ Ico (tIn m) Tstar, ‖Theta m t‖ ≤ thetaStar m) ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ Q m → ∀ t ∈ Ico (tIn m) Tstar,
      ‖iteratedDerivWithin k (Theta m) (Ico (tIn m) Tstar) t‖ ≤
        C' k * thetaStar m * unitTwo A.cUnit A.cQ Pi m k

/-- Item 8: `|OmegaHat_m| ≤ θ*_m`, and its derivatives are at most `C'_k θ*_m` times `unitTwo`. -/
@[expose] def Pi8 (A : Letters) (C' : ℕ → ℝ) (Q : ℕ → ℕ) (Pi tIn thetaStar : ℕ → ℝ) (Tstar : ℝ)
    (OmegaHat : ℕ → ℝ → ℝ) (m : ℕ) : Prop :=
  (∀ t ∈ Ico (tIn m) Tstar, ‖OmegaHat m t‖ ≤ thetaStar m) ∧
    ∀ k : ℕ, 1 ≤ k → k ≤ Q m → ∀ t ∈ Ico (tIn m) Tstar,
      ‖iteratedDerivWithin k (OmegaHat m) (Ico (tIn m) Tstar) t‖ ≤
        C' k * thetaStar m * unitTwo A.cUnit A.cQ Pi m k

end TimeRegularity

end AffineCore
