/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Main
public import AffineCore.Design.Statement.TwoScale
public import AffineCore.Design.Statement.StageAnalysis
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
# The identities of Lemma 4.1

We state the exact identities of Lemma 4.1 for a skeleton readout: the transport of the covectors
(i), the rates of `log |ζ|`, of the polar angles and of the pairwise tilts (ii), the coefficients
and amplitude laws in polar form (iii), the feedback formulas and the steer prescription (iv), the
conserved wedge of two consecutive covectors (v), and the rates of the relative tilt, of `log |ζ|`
and of the angle of the layer below in the blend (vi). The sums `rhoDotExpr`, `E1`, `E2`, `E3` and
`Fblend` name the terms of these rates. Each part (`CovectorTransport` to `RelTiltLaws`) has a
closed form (`CovectorTransportStatement` to `RelTiltLawsStatement`) that asks it of every readout
satisfying the facts of Lemma S.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology

namespace AffineCore

open BoussinesqBlowup

namespace SkeletonReadout

/-- The rate of `log |ζ_kk|`: the sum over the layers `i` below of
`η_i Ω_i sin θ_{i,kk} cos θ_{i,kk}`, with `η_i` the ramp of layer `i` and `θ_{i,kk}` the tilt
between layers `i` and `kk`. -/
@[expose]
def rhoDotExpr (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (kk : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.Ico 1 kk,
    S.ramp P N1 k i t * S.Omega i t * Real.sin (S.thetaPair i kk t) * Real.cos (S.thetaPair i kk t)

/-- The tilt error term of stage `m`: the sum over the layers `i ≤ m - 2` of
`Ω_i (sin² θ_{i,m} - sin² θ_{i,m-1})`. -/
@[expose] def E1 (S : SkeletonReadout) (m : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (m - 2),
    S.Omega i t * (Real.sin (S.thetaPair i m t) ^ 2 - Real.sin (S.thetaPair i (m - 1) t) ^ 2)

/-- The stretching term of stage `m`: the sum over the layers `i ≤ m - 2` of
`Ω_i sin θ_{i,m} cos θ_{i,m}`. -/
@[expose] def E2 (S : SkeletonReadout) (m : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (m - 2), S.Omega i t * Real.sin (S.thetaPair i m t) *
    Real.cos (S.thetaPair i m t)

/-- The rate of `log |ζ_{m-1}|` from the layers below it, `rhoDotExpr` at `m - 1`. -/
@[expose]
def E3 (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) (t : ℝ) : ℝ :=
  S.rhoDotExpr P N1 k (m - 1) t

/-- The remainder in the rate of the polar angle of layer `m - 1` during the blend, made of `E1`,
`E2`, `E3`, the blend weight and the tangents of the polar angles of the two newest layers. -/
@[expose]
def Fblend (S : SkeletonReadout) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (m : ℕ) (t : ℝ) : ℝ :=
  S.etaBlend P N1 k m t * S.E1 m t - S.etaBlend P N1 k m t * S.E2 m t * Real.tan (S.phi m t) -
    (1 - S.etaBlend P N1 k m t) * S.E3 P N1 k m t * Real.tan (S.phi (m - 1) t)

end SkeletonReadout

namespace StageAnalysis

/-- Lemma 4.1 (i). Along its window every covector is transported by the strain below,
`ζ_j' = -D^T ζ_j`. -/
@[expose]
def CovectorTransport (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∀ t ∈ S.Iwin j,
    HasDerivWithinAt (S.zeta j) (-(ContinuousLinearMap.adjoint (S.Dbelow P N1 k j t) (S.zeta j t)))
      (S.Iwin j) t

/-- Lemma 4.1 (ii). The rate of `log |ζ_j|` is `rhoDotExpr`, the polar angle moves at `-ψ̇ - Σ_j`,
the tilt between two layers moves at the difference of their `Σ`, every tilt is the sum of the
relative tilts in between, and the tilt from the base moves at `-Σ_j`. -/
@[expose] def TiltRates (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) : Prop :=
  (∀ j : ℕ, 1 ≤ j → ∀ t ∈ S.Iwin j,
    HasDerivWithinAt (S.rho j) (S.rhoDotExpr P N1 k j t) (S.Iwin j) t ∧
    HasDerivWithinAt (S.phi j) (-S.psidot t - S.SigmaK P N1 k j t) (S.Iwin j) t) ∧
  (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → ∀ t : ℝ, t ∈ S.Iwin i → t ∈ S.Iwin j →
    HasDerivWithinAt (S.thetaPair i j) (S.SigmaK P N1 k i t - S.SigmaK P N1 k j t)
      (S.Iwin i ∩ S.Iwin j) t) ∧
  (∀ j : ℕ, 1 ≤ j → ∀ t : ℝ,
    S.thetaPair 0 j t = S.thetaPair 0 1 t + ∑ q ∈ Finset.Icc 2 j, S.vartheta q t) ∧
  (∀ i j : ℕ, 1 ≤ i → i ≤ j → ∀ t : ℝ, S.thetaPair i j t = ∑ q ∈ Finset.Ioc i j, S.vartheta q t) ∧
  (∀ j : ℕ, 1 ≤ j → ∀ t ∈ S.Iwin j, t ∈ Ico 0 S.Tstar →
    HasDerivWithinAt (S.thetaPair 0 j) (-S.SigmaK P N1 k j t) (S.Iwin j) t)

/-- Lemma 4.1 (iii). In polar form `a_j = 𝒢_j/(N_j |ζ_j|)` and `b_j = N_j |ζ_j| sin φ_j`, the
vorticity moves at `-A_j sin φ_j`, `log(-Θ_j)` at `-𝒢_j Ω_j / A_j`, the slope `Ω/Θ` obeys the
Riccati law `b - a (Ω/Θ)²`, and the normalized pair moves by `Θ' = â Ω̂` and `Ω̂' = b̂ Θ`. -/
@[expose] def PolarLaws (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∀ t ∈ S.Iwin j,
    S.acoef P N1 k j t = S.calG P N1 k j t / (N P N1 j * ‖S.zeta j t‖) ∧
    S.bcoef P N1 j t = N P N1 j * ‖S.zeta j t‖ * Real.sin (S.phi j t) ∧
    HasDerivWithinAt (S.Omega j) (-(S.Aamp P N1 j t * Real.sin (S.phi j t))) (S.Iwin j) t ∧
    HasDerivWithinAt (fun s ↦ Real.log (S.Pamp j s))
      (-(S.calG P N1 k j t * S.Omega j t / S.Aamp P N1 j t)) (S.Iwin j) t ∧
    HasDerivWithinAt (S.slope j) (S.bcoef P N1 j t -
      S.acoef P N1 k j t * S.slope j t ^ 2) (S.Iwin j) t ∧
    HasDerivWithinAt (S.Theta j) (S.ahat P N1 k j t * S.OmegaHat P N1 j t) (S.Iwin j) t ∧
    HasDerivWithinAt (S.OmegaHat P N1 j) (S.bhat j t * S.Theta j t) (S.Iwin j) t

/-- Lemma 4.1 (iv). The feedback of layer `j` has two closed forms, the angle rate `ψ̇` equals it
exactly when the horizontal component `ζ_{j,0}` is stationary, and during the steer `ζ_{m,0}`
follows the prescription `Zsteer`. -/
@[expose] def FeedbackForms (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) : Prop :=
  (∀ j : ℕ, 1 ≤ j → ∀ t ∈ S.Iwin j,
    S.feedback P N1 k j t =
      (∑ i ∈ Finset.Ico 1 j, S.ramp P N1 k i t * S.Omega i t * Real.sin (S.phi i t) *
          Real.sin (S.thetaPair i j t)) / Real.cos (S.phi j t) ∧
    S.feedback P N1 k j t = -S.SigmaK P N1 k j t + S.rhoDotExpr P N1 k j t * Real.tan (S.phi j t) ∧
    (S.psidot t = S.feedback P N1 k j t ↔
      HasDerivWithinAt (fun s ↦ (S.zeta j s) 0) 0 (S.Iwin j) t)) ∧
  (∀ m : ℕ, 1 ≤ m → ∀ t ∈ S.Swin m, (S.zeta m t) 0 = S.Zsteer P N1 k m t)

/-- Lemma 4.1 (v). The wedge `ζ_{m-1} ∧ ζ_m` of two consecutive covectors is conserved, and if layer
`m - 1` is flat at planting then `e^{ρ_{m-1} + ρ_m} sin ϑ_m = sin s_m e^{ρ_{m-1}(t_in)}`, with
`ρ = log |ζ|`. -/
@[expose]
def WedgeConservation (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    (∀ t ∈ S.Iwin m,
      TwoScale.wedge (S.zeta (m - 1) t) (S.zeta m t) =
        TwoScale.wedge (S.zeta (m - 1) (S.tIn m)) (S.zeta m (S.tIn m))) ∧
    (S.phi (m - 1) (S.tIn m) = 0 → ∀ t ∈ S.Iwin m,
      Real.exp (S.rho (m - 1) t + S.rho m t) * Real.sin (S.vartheta m t) =
        Real.sin (S.sTilt P N1 k m) * Real.exp (S.rho (m - 1) (S.tIn m)))

/-- Lemma 4.1 (vi). The relative tilt `ϑ_m` moves at `-E1 - Ω_{m-1} sin² ϑ_m`, `log |ζ_m|` at
`E2 + Ω_{m-1} sin ϑ_m cos ϑ_m`, `E1` factors through `sin ϑ_m`, and during the blend the polar angle
of layer `m - 1` moves at the rate given by the blend weight plus `Fblend`. -/
@[expose] def RelTiltLaws (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    (∀ t ∈ S.Iwin m,
      HasDerivWithinAt (S.vartheta m)
        (-S.E1 m t - S.Omega (m - 1) t * Real.sin (S.vartheta m t) ^ 2)
        (S.Iwin m) t ∧
      HasDerivWithinAt (S.rho m) (S.E2 m t + S.Omega (m - 1) t * Real.sin (S.vartheta m t) *
        Real.cos (S.vartheta m t)) (S.Iwin m) t ∧
      S.E1 m t = Real.sin (S.vartheta m t) *
        ∑ i ∈ Finset.Icc 1 (m - 2),
          S.Omega i t * Real.sin (S.thetaPair i m t + S.thetaPair i (m - 1) t)) ∧
    (∀ t ∈ S.Blwin m,
      HasDerivWithinAt (S.phi (m - 1))
        (-(S.etaBlend P N1 k m t * S.Omega (m - 1) t *
          (Real.sin (S.vartheta m t) / Real.cos (S.phi m t)) *
            Real.sin (S.phi (m - 1) t)) + S.Fblend P N1 k m t)
        (S.Iwin m) t)

/-- Part (i) of Lemma 4.1 holds for every readout with the facts of Lemma S. -/
@[expose] def CovectorTransportStatement : Prop :=
  ∀ (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout),
    W.Valid → P.Admissible → ReadoutFacts W P ε N1 k S → CovectorTransport P N1 k S

/-- Part (ii) of Lemma 4.1 holds for every readout with the facts of Lemma S. -/
@[expose] def TiltRatesStatement : Prop :=
  ∀ (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout),
    W.Valid → P.Admissible → ReadoutFacts W P ε N1 k S → TiltRates P N1 k S

/-- Part (iii) of Lemma 4.1 holds for every readout with the facts of Lemma S. -/
@[expose] def PolarLawsStatement : Prop :=
  ∀ (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout),
    W.Valid → P.Admissible → ReadoutFacts W P ε N1 k S → PolarLaws P N1 k S

/-- Part (iv) of Lemma 4.1 holds for every readout with the facts of Lemma S. -/
@[expose] def FeedbackFormsStatement : Prop :=
  ∀ (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout),
    W.Valid → P.Admissible → ReadoutFacts W P ε N1 k S → FeedbackForms P N1 k S

/-- Part (v) of Lemma 4.1 holds for every readout with the facts of Lemma S. -/
@[expose] def WedgeConservationStatement : Prop :=
  ∀ (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout),
    W.Valid → P.Admissible → ReadoutFacts W P ε N1 k S → WedgeConservation P N1 k S

/-- Part (vi) of Lemma 4.1 holds for every readout with the facts of Lemma S and parts (i) to (v).
-/
@[expose] def RelTiltLawsStatement : Prop :=
  ∀ (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout),
    W.Valid → P.Admissible → ReadoutFacts W P ε N1 k S →
      CovectorTransport P N1 k S → TiltRates P N1 k S → PolarLaws P N1 k S →
      FeedbackForms P N1 k S →
      WedgeConservation P N1 k S → RelTiltLaws P N1 k S

/-- Lemma 4.1 holds for every readout with the facts of Lemma S. -/
@[expose] def LayerIdentitiesStatement : Prop :=
  ∀ (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout),
    W.Valid → P.Admissible → ReadoutFacts W P ε N1 k S →
      CovectorTransport P N1 k S ∧ TiltRates P N1 k S ∧ PolarLaws P N1 k S ∧
      FeedbackForms P N1 k S ∧ WedgeConservation P N1 k S ∧ RelTiltLaws P N1 k S

end StageAnalysis

end AffineCore
