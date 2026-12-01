/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Main
public import AffineCore.Skeleton.Statement.StageAnalysis.Identities
public import AffineCore.Skeleton.Statement.StdHypS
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
# The angle form of the stage equations

Lemma 4.17 rewrites the stage equations along the readout in terms of angles and amplitudes: the
angles between layers are sums of gaps (i), the gaps, log lengths, amplitudes and vorticities obey
explicit differential equations (ii) to (v), the tilts follow their prescriptions in each phase
(vi), the stirring angle is an angle between layers minus a tilt (vii), and the top pair solves a
two by two linear system with coefficients `ahat` and `bhat` (viii). Each part has a closed form
`AngleForm*Statement` that states it at every stage `l ≥ 1` for every readout satisfying the
standing hypotheses `StdHypS`.
-/

public section

noncomputable section
open Set Real
open scoped ContDiff BigOperators

namespace AffineCore

namespace TimeRegularity

open BoussinesqBlowup

/-- Lemma 4.17(i): the angle from the base to layer `k` is `s_*` plus the gaps `ϑ_q` for `2 ≤ q ≤
k`, and the angle between layers `i < k` is the sum of the gaps from `i + 1` to `k`. -/
@[expose] def AngleFormSums (P : DesignParams) (S : SkeletonReadout) (l : ℕ) : Prop :=
  ∀ t ∈ S.Wwin l,
    (∀ k : ℕ, 1 ≤ k → k ≤ l →
        S.thetaPair 0 k t = P.sStar + ∑ q ∈ Finset.Icc 2 k, S.vartheta q t) ∧
      ∀ i k : ℕ, 1 ≤ i → i < k → k ≤ l →
        S.thetaPair i k t = ∑ q ∈ Finset.Ioc i k, S.vartheta q t

/-- Lemma 4.17(ii): the derivative of the gap `ϑ_q` is `-Ω_{q-1} sin^2 ϑ_q - sin ϑ_q ∑_p Ω_p
sin(θ_{p,q} + θ_{p,q-1})`. -/
@[expose] def AngleFormGapRate (S : SkeletonReadout) (l : ℕ) : Prop :=
  ∀ q : ℕ, 2 ≤ q → q ≤ l → ∀ t ∈ S.Wwin l,
    HasDerivWithinAt (S.vartheta q)
      (-(S.Omega (q - 1) t) * Real.sin (S.vartheta q t) ^ 2 -
        Real.sin (S.vartheta q t) *
          ∑ p ∈ Finset.Ico 1 (q - 1),
            S.Omega p t * Real.sin (S.thetaPair p q t + S.thetaPair p (q - 1) t))
      (S.Wwin l) t

/-- Lemma 4.17(iii): the derivative of `ρ_q = log ‖ζ_q‖` is `(1/2) ∑_{p<q} Ω_p sin(2 θ_{p,q})`, and
`ρ_1 = 0` on the window. -/
@[expose] def AngleFormLogLengthRate (S : SkeletonReadout) (l : ℕ) : Prop :=
  (∀ q : ℕ, 1 ≤ q → q ≤ l → ∀ t ∈ S.Wwin l,
      HasDerivWithinAt (S.rho q)
        ((1 / 2) * ∑ p ∈ Finset.Ico 1 q, S.Omega p t * Real.sin (2 * S.thetaPair p q t))
        (S.Wwin l) t) ∧
    ∀ t ∈ S.Wwin l, S.rho 1 t = 0

/-- Lemma 4.17(iv): the amplitude `-Θ_q` has derivative `-a_q Ω_q`, and `a_q = calG_q / (N_q
‖ζ_q‖)`. -/
@[expose] def AngleFormAmplitudeRate (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (l : ℕ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → q ≤ l → ∀ t ∈ S.Wwin l,
    HasDerivWithinAt (S.Pamp q) (-(S.acoef P N1 k q t) * S.Omega q t) (S.Wwin l) t ∧
      S.acoef P N1 k q t = S.calG P N1 k q t / (N P N1 q * ‖S.zeta q t‖)

/-- Lemma 4.17(v): `Ω_p' = -Aamp_p sin(tilt_p)`, and the tilts of the older layers are the tilt of
layer `l - 1` (in growth and blend) or of layer `l` (in the steer) minus the angle between them. -/
@[expose]
def AngleFormVorticityRate (P : DesignParams) (N1 : ℝ) (S : SkeletonReadout) (l : ℕ) : Prop :=
  (∀ p : ℕ, 1 ≤ p → p ≤ l → ∀ t ∈ S.Wwin l,
      HasDerivWithinAt (S.Omega p) (-(S.Aamp P N1 p t) * Real.sin (S.tilt p t)) (S.Wwin l) t) ∧
    (∀ t ∈ S.Gwin l ∪ S.Blwin l,
        (∀ p : ℕ, p + 1 < l → S.tilt p t = S.tilt (l - 1) t - S.thetaPair p (l - 1) t) ∧
          S.tilt l t = S.tilt (l - 1) t + S.vartheta l t) ∧
      ∀ t ∈ S.Swin l, ∀ p : ℕ, p < l → S.tilt p t = S.tilt l t - S.thetaPair p l t

/-- Lemma 4.17(vi): from stage 2 on, the tilt of layer `l - 1` is zero in growth and at `t_a`, obeys
the blend equation with forcing `Fblend` in the blend, and the steer tilt of layer `l` is the
`arcsin` of `Zsteer e^{-ρ_l}`. At the first stage `ψ = 0` before the steer and the steer tilt is
`arcsin Zsteer`. At the second stage, before the steer, the stirring angle is `s_*` and the tilt and
the vorticity of layer 1 are `0`. -/
@[expose]
def AngleFormTilts (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (l : ℕ) : Prop :=
  (2 ≤ l →
      (∀ t ∈ S.Gwin l, S.phi (l - 1) t = 0) ∧
        S.phi (l - 1) (S.tA l) = 0 ∧
          (∀ t ∈ S.Blwin l,
              HasDerivWithinAt (S.phi (l - 1))
                (-(S.etaBlend P N1 k l t) * S.Omega (l - 1) t *
                      (Real.sin (S.vartheta l t) / Real.cos (S.phi l t)) *
                      Real.sin (S.phi (l - 1) t) +
                  S.Fblend P N1 k l t)
                (S.Blwin l) t) ∧
            ∀ t ∈ S.Swin l, S.phi l t =
              Real.arcsin (S.Zsteer P N1 k l t * Real.exp (-(S.rho l t)))) ∧
    (l = 1 →
        (∀ t ∈ S.Gwin 1 ∪ S.Blwin 1, S.psi t = 0) ∧
          ∀ t ∈ S.Swin 1, S.phi 1 t = Real.arcsin (S.Zsteer P N1 k 1 t)) ∧
      (l = 2 → ∀ t ∈ S.Gwin 2 ∪ S.Blwin 2, S.psi t = P.sStar ∧ S.phi 1 t = 0 ∧ S.Omega 1 t = 0)

/-- Lemma 4.17(vii): the stirring angle equals the angle from the base to the current layer minus
the tilt of that layer. -/
@[expose] def AngleFormStirring (S : SkeletonReadout) (l : ℕ) : Prop :=
  (2 ≤ l → ∀ t ∈ S.Gwin l ∪ S.Blwin l, S.psi t = S.thetaPair 0 (l - 1) t - S.tilt (l - 1) t) ∧
    ∀ t ∈ S.Swin l, S.psi t = S.thetaPair 0 l t - S.tilt l t

/-- Lemma 4.17(viii): the top pair `Y = (Θ, OmegaHat)` solves `Y' = [[0, ahat], [bhat, 0]] Y`, with
`ahat = calG / (σ_{l-1} ‖ζ_l‖)` and `bhat = σ_{l-1} ‖ζ_l‖ sin φ_l`. -/
@[expose]
def AngleFormTopPair (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (l : ℕ) : Prop :=
  ∀ t ∈ S.Wwin l,
    HasDerivWithinAt (S.Ytop P N1 l)
        (Mat2.ofEntries 0 (S.ahat P N1 k l t) (S.bhat l t) 0 (S.Ytop P N1 l t)) (S.Wwin l) t ∧
      S.ahat P N1 k l t = S.calG P N1 k l t / (S.sigma (l - 1) * ‖S.zeta l t‖) ∧
        S.bhat l t = S.sigma (l - 1) * ‖S.zeta l t‖ * Real.sin (S.phi l t)

/-- Lemma 4.17, all eight parts at every stage `l ≥ 1`. -/
@[expose] def AngleForm (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) : Prop :=
  ∀ l : ℕ, 1 ≤ l →
    AngleFormSums P S l ∧ AngleFormGapRate S l ∧ AngleFormLogLengthRate S l ∧
    AngleFormAmplitudeRate P N1 k S l ∧
      AngleFormVorticityRate P N1 S l ∧ AngleFormTilts P N1 k S l ∧ AngleFormStirring S l ∧
        AngleFormTopPair P N1 k S l

/-- Part (i) of Lemma 4.17 holds at every stage `l ≥ 1` for every readout satisfying `StdHypS`. -/
@[expose] def AngleFormSumsStatement : Prop :=
  ∀ (W : StageWindows) (P : DesignParams) (B : ProfileBounds) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout), StdHypS W P B ε N1 k S → ∀ l : ℕ, 1 ≤ l → AngleFormSums P S l

/-- Part (ii) of Lemma 4.17 holds at every stage `l ≥ 1` for every readout satisfying `StdHypS`. -/
@[expose] def AngleFormGapRateStatement : Prop :=
  ∀ (W : StageWindows) (P : DesignParams) (B : ProfileBounds) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout), StdHypS W P B ε N1 k S → ∀ l : ℕ, 1 ≤ l → AngleFormGapRate S l

/-- Part (iii) of Lemma 4.17 holds at every stage `l ≥ 1` for every readout satisfying `StdHypS`. -/
@[expose] def AngleFormLogLengthRateStatement : Prop :=
  ∀ (W : StageWindows) (P : DesignParams) (B : ProfileBounds) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout), StdHypS W P B ε N1 k S → ∀ l : ℕ, 1 ≤ l → AngleFormLogLengthRate S l

/-- Part (iv) of Lemma 4.17 holds at every stage `l ≥ 1` for every readout satisfying `StdHypS`. -/
@[expose] def AngleFormAmplitudeRateStatement : Prop :=
  ∀ (W : StageWindows) (P : DesignParams) (B : ProfileBounds) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout), StdHypS W P B ε N1 k S → ∀ l : ℕ, 1 ≤ l →
    AngleFormAmplitudeRate P N1 k S l

/-- Part (v) of Lemma 4.17 holds at every stage `l ≥ 1` for every readout satisfying `StdHypS`. -/
@[expose] def AngleFormVorticityRateStatement : Prop :=
  ∀ (W : StageWindows) (P : DesignParams) (B : ProfileBounds) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout), StdHypS W P B ε N1 k S → ∀ l : ℕ, 1 ≤ l → AngleFormVorticityRate P N1 S l

/-- Part (vi) of Lemma 4.17 holds at every stage `l ≥ 1` for every readout satisfying `StdHypS`. -/
@[expose] def AngleFormTiltsStatement : Prop :=
  ∀ (W : StageWindows) (P : DesignParams) (B : ProfileBounds) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout), StdHypS W P B ε N1 k S → ∀ l : ℕ, 1 ≤ l → AngleFormTilts P N1 k S l

/-- Part (vii) of Lemma 4.17 holds at every stage `l ≥ 1` for every readout satisfying `StdHypS`. -/
@[expose] def AngleFormStirringStatement : Prop :=
  ∀ (W : StageWindows) (P : DesignParams) (B : ProfileBounds) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout), StdHypS W P B ε N1 k S → ∀ l : ℕ, 1 ≤ l → AngleFormStirring S l

/-- Part (viii) of Lemma 4.17 holds at every stage `l ≥ 1` for every readout satisfying
`StdHypS`. -/
@[expose] def AngleFormTopPairStatement : Prop :=
  ∀ (W : StageWindows) (P : DesignParams) (B : ProfileBounds) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout), StdHypS W P B ε N1 k S → ∀ l : ℕ, 1 ≤ l → AngleFormTopPair P N1 k S l

/-- Lemma 4.17 holds for every readout satisfying `StdHypS`. -/
@[expose] def AngleFormStatement : Prop :=
  ∀ (W : StageWindows) (P : DesignParams) (B : ProfileBounds) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout), StdHypS W P B ε N1 k S → AngleForm P N1 k S

end TimeRegularity

end AffineCore
