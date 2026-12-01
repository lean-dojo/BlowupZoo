/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Gauge.Statement.TimeRegularity.Transfer
public import AffineCore.Gauge.Statement.TimeRegularity.CrossStage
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
# Theorem A

Theorem A controls the time regularity of the whole skeleton (`Statement`). There are constants
`C_n` such that at every stage `m` and every order up to `Q_m - 1` or `Q_m`, the time derivatives of
the strain below, the flow maps and their inverses, the stirring rate, the directions, the ramps,
the covectors, the amplitudes and the coefficients of the layer laws are at most `C_n Π_m^n` times a
bound on the quantity, with the gauge `Π_m = N_{m-1}^4 (log N_m)^10`. The four parts are A1 (strain
and flow maps), A2 (the remaining quantities), A3 (the stirring angle through the steering sums, a
bound on `ψ'`, and bounds of every order on each quantity) and A4 (the steering sums of Lemma
4.18(a)).

Proposition 4.20 (`GaugeBoundsStatement`) gives the items `Pi1` to `Pi8` in the same gauge, and
`LettersForInhabited` asks for Theorem A letters in range for every design and valid windows.
-/

public section

noncomputable section
open Set
open scoped ContDiff

namespace AffineCore

namespace TimeRegularity

open BoussinesqBlowup Ladders

/-- The flow map of layer `m` and its inverse are bounded by `K` in operator norm on `[t_in m,
T_*)`. -/
@[expose] def IsFrameBound (S : SkeletonReadout) (m : ℕ) (K : ℝ) : Prop :=
  ∀ t ∈ Ico (S.tIn m) S.Tstar, ‖S.M m t‖ ≤ K ∧ ‖S.Minv m t‖ ≤ K

/-- `f` is smooth on `[t₁, T)` and each of its time derivatives is bounded there. -/
@[expose] def IsBoundedAllOrders (t₁ T : ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : Prop :=
  ContDiffOn ℝ ∞ f (Ico t₁ T) ∧
    ∀ n : ℕ, ∃ B : ℝ, ∀ t ∈ Ico t₁ T, ‖iteratedDerivWithin n f (Ico t₁ T) t‖ ≤ B

/-- Part A1 at stage `m`: the strain below is `Π_m`-controlled up to order `Q_m - 1` with size
`Π_m`, the flow maps of layer `m` are bounded, and for any bound `K` the flow map and its inverse
are `Π_m`-controlled with size `K`. -/
@[expose] def StrainFrameControl (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (C : ℕ → ℝ)
    (m : ℕ) : Prop :=
  IsPiControlled C (Q P m - 1) (S.tIn m) S.Tstar (S.Dbelow P N1 k m) (gaugePi P N1 m)
      (gaugePi P N1 m) ∧
    (∃ K : ℝ, IsFrameBound S m K) ∧
    (∀ K : ℝ, IsFrameBound S m K →
      IsPiControlled C (Q P m - 1) (S.tIn m) S.Tstar (S.M m) K (gaugePi P N1 m) ∧
        IsPiControlled C (Q P m - 1) (S.tIn m) S.Tstar (S.Minv m) K (gaugePi P N1 m))

/-- Part A2 at stage `m`: the stirring rate, the directions of the layers `i ≤ m` and their
perpendiculars, `‖ζ_m‖^2`, `ζ_m 0`, `Θ_m`, `OmegaHat`, `Bamp`, the gradient below,
`⟨ζ_m^⊥, Gbelow⟩`, the coefficients `ahat` and `bhat`, `M_mᵀ Gbelow`, `M_m⁻¹ M_m⁻ᵀ`, its value at
`p_m` and `M_m⁻¹ e₀` are `Π_m`-controlled with the stated sizes, and the ramp is smooth with `b`-th
derivative at most `Π_m^b η_b` for `b ≤ Q_m`. -/
@[expose] def CoefficientControl (W : StageWindows) (P : DesignParams) (B : ProfileBounds) (N1 : ℝ)
    (k : ℕ → ℕ)
    (S : SkeletonReadout) (C : ℕ → ℝ) (m : ℕ) : Prop :=
  IsPiControlled C (Q P m - 1) (S.tIn m) S.Tstar S.psidot (gaugePi P N1 m) (gaugePi P N1 m) ∧
    (∀ i : ℕ, i ≤ m →
      IsPiControlled C (Q P m) (S.tIn m) S.Tstar (S.ehat i) 1 (gaugePi P N1 m) ∧
        IsPiControlled C (Q P m) (S.tIn m) S.Tstar (fun t ↦ Mat2.perp (S.ehat i t)) 1
          (gaugePi P N1 m)) ∧
    (ContDiffOn ℝ ∞ (S.ramp P N1 k m) (Ico (S.tIn m) S.Tstar) ∧
      ∀ b : ℕ, b ≤ Q P m → ∀ t ∈ Ico (S.tIn m) S.Tstar,
        ‖iteratedDerivWithin b (S.ramp P N1 k m) (Ico (S.tIn m) S.Tstar) t‖ ≤
          gaugePi P N1 m ^ b * B.etaN b) ∧
    IsPiControlled C (Q P m) (S.tIn m) S.Tstar (fun t ↦ ‖S.zeta m t‖ ^ 2) (cZetaSq W)
      (gaugePi P N1 m) ∧
    IsPiControlled C (Q P m) (S.tIn m) S.Tstar (fun t ↦ (S.zeta m t) 0) (cZeta1 W)
      (gaugePi P N1 m) ∧
    IsPiControlled C (Q P m) (S.tIn m) S.Tstar (S.Theta m) (thetaStar P N1 W.CTheta m)
      (gaugePi P N1 m) ∧
    IsPiControlled C (Q P m) (S.tIn m) S.Tstar (S.OmegaHat P N1 m) (thetaStar P N1 W.CTheta m)
      (gaugePi P N1 m) ∧
    IsPiControlled C (Q P m) (S.tIn m) S.Tstar (S.Bamp P N1 m)
      (thetaStar P N1 W.CTheta m / (cBden W * N P N1 m * S.sigma (m - 1))) (gaugePi P N1 m) ∧
    IsPiControlled C (Q P m) (S.tIn m) S.Tstar (S.Gbelow P N1 k m)
      (cGbelow * S.sigma (m - 1) ^ 2) (gaugePi P N1 m) ∧
    IsPiControlled C (Q P m) (S.tIn m) S.Tstar
      (fun t ↦ inner ℝ (Mat2.perp (S.zeta m t)) (S.Gbelow P N1 k m t))
      (cC1 W * S.sigma (m - 1) * gaugePi P N1 m) (gaugePi P N1 m) ∧
    IsPiControlled C (Q P m) (S.tIn m) S.Tstar (S.ahat P N1 k m) (gaugePi P N1 m)
      (gaugePi P N1 m) ∧
    IsPiControlled C (Q P m) (S.tIn m) S.Tstar (S.bhat m) (gaugePi P N1 m) (gaugePi P N1 m) ∧
    IsPiControlled C (Q P m - 1) (S.tIn m) S.Tstar
      (fun t ↦ Mat2.transpose (S.M m t) (S.Gbelow P N1 k m t)) (gaugePi P N1 m ^ 2)
      (gaugePi P N1 m) ∧
    IsPiControlled C (Q P m - 1) (S.tIn m) S.Tstar
      (fun t ↦ (S.Minv m t).comp (Mat2.transpose (S.Minv m t))) (gaugePi P N1 m)
      (gaugePi P N1 m) ∧
    IsPiControlled C (Q P m - 1) (S.tIn m) S.Tstar
      (fun t ↦ ((S.Minv m t).comp (Mat2.transpose (S.Minv m t))) (S.p m)) (gaugePi P N1 m)
      (gaugePi P N1 m) ∧
    IsPiControlled C (Q P m - 1) (S.tIn m) S.Tstar (fun t ↦ S.Minv m t (e 0)) (gaugePi P N1 m)
      (gaugePi P N1 m)

/-- Part A3 at stage `m`: the stirring angle is smooth with each derivative bounded by `C n` times
the steering sum, `|ψ'| ≤ C_ψ`, and the strain, flow maps, covector, gradient, coefficients,
amplitudes and ramp of stage `m` are bounded at every order. -/
@[expose]
def AllOrdersControl (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (C : ℕ → ℝ)
    (m : ℕ) :
    Prop :=
  (ContDiffOn ℝ ∞ S.psi (Ico 0 S.Tstar) ∧
    ∀ n : ℕ, 1 ≤ n →
      CrossSummable (steerWeight P.cLam P.sStar (S.varpi P N1 k))
          (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) n ∧
        ∀ t ∈ Ico 0 S.Tstar,
          ‖iteratedDerivWithin n S.psi (Ico 0 S.Tstar) t‖ ≤
            C n * crossSum (steerWeight P.cLam P.sStar (S.varpi P N1 k))
              (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) n) ∧
    (∀ t ∈ Ico 0 S.Tstar, ‖S.psidot t‖ ≤ P.Cpsi) ∧
    (IsBoundedAllOrders (S.tIn m) S.Tstar (S.Dbelow P N1 k m) ∧
      IsBoundedAllOrders (S.tIn m) S.Tstar (S.M m) ∧
      IsBoundedAllOrders (S.tIn m) S.Tstar (S.Minv m) ∧
      IsBoundedAllOrders (S.tIn m) S.Tstar (S.zeta m) ∧
      IsBoundedAllOrders (S.tIn m) S.Tstar (S.Gbelow P N1 k m) ∧
      IsBoundedAllOrders (S.tIn m) S.Tstar (S.ahat P N1 k m) ∧
      IsBoundedAllOrders (S.tIn m) S.Tstar (S.bhat m) ∧
      IsBoundedAllOrders (S.tIn m) S.Tstar (S.Theta m) ∧
      IsBoundedAllOrders (S.tIn m) S.Tstar (S.Omega m) ∧
      IsBoundedAllOrders (S.tIn m) S.Tstar (S.Bamp P N1 m) ∧
      IsBoundedAllOrders (S.tIn m) S.Tstar (S.ramp P N1 k m))

/-- Part A4 at stage `m`: the steering sums of Lemma 4.18(a) converge and are at most `c_Q^b
Π_m^b`. -/
@[expose] def SteeringSumControl (A : Letters) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout)
    (m : ℕ) : Prop :=
  SteeringSumBound A P N1 k S m

/-- Theorem A for a given readout and constants: parts A1 to A4 at every stage `m ≥ 1`. -/
@[expose]
def SkeletonControl (W : StageWindows) (A : Letters) (P : DesignParams) (B : ProfileBounds) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (C : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    StrainFrameControl P N1 k S C m ∧ CoefficientControl W P B N1 k S C m ∧ AllOrdersControl P N1 k
      S C m ∧ SteeringSumControl A P N1 k S m

/-- The items `Pi1` to `Pi8` of Proposition 4.20 at stage `m`, for the stirring angle, the tilts,
the directions, the vorticities, the gradient amplitudes, the covectors, `Θ_m` and `OmegaHat`. -/
@[expose]
def PiItems (W : StageWindows) (A : Letters) (P : DesignParams) (eps : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (C' : ℕ → ℝ) (m : ℕ) : Prop :=
  Pi1 A C' (Q P) (gaugePi P N1) S.tIn S.Tstar S.psi m ∧
    Pi2 A C' (Q P) (gaugePi P N1) S.tIn S.Tstar S.tilt m ∧
      Pi3 C' (Q P) (gaugePi P N1) S.tIn S.Tstar S.ehat (fun i t ↦ Mat2.perp (S.ehat i t))
          S.tilt m ∧
        Pi4 W A C' (Q P) (gaugePi P N1) S.tIn S.sigma
            (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.Tstar S.Omega m ∧
          Pi5 W A eps C' (Q P) (gaugePi P N1) S.tIn S.sigma (S.Gam P N1 k)
              (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.Tstar (S.Aamp P N1) m ∧
            Pi6 W A C' (Q P) (gaugePi P N1) S.tIn S.sigma (S.Gam P N1 k)
                (rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k)) S.Tstar S.zeta
                (fun j t ↦ Mat2.perp (S.zeta j t)) m ∧
              Pi7 A C' (Q P) (gaugePi P N1) S.tIn (thetaStar P N1 W.CTheta) S.Tstar S.Theta m ∧
                Pi8 A C' (Q P) (gaugePi P N1) S.tIn (thetaStar P N1 W.CTheta) S.Tstar
                  (S.OmegaHat P N1) m

/-- Proposition 4.20 for a given readout and constants: the items hold at every stage `m ≥ 1`. -/
@[expose] def GaugeBounds (W : StageWindows) (A : Letters) (P : DesignParams) (eps : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ) (S : SkeletonReadout) (C' : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → PiItems W A P eps N1 k S C' m

/-- Theorem A. For valid windows and letters, an admissible design compatible with the windows and
profile bounds that hold, there are constants `C_n ≥ 1`, increasing with `C 0 = 1`, such that for
every `ε` with `A.Order` and `EpsSmall` there is a threshold beyond which every readout satisfying
the standing hypotheses `StdHypS` satisfies `SkeletonControl`, parts A1 to A4 at every stage
`m ≥ 1`. The constants do not depend on `ε`, `N₁` or the readout. -/
@[expose] def Statement : Prop :=
  ∀ (W : StageWindows) (A : Letters) (P : DesignParams) (B : ProfileBounds),
    W.Valid → A.Valid → P.Admissible → P.Compatible W → B.Holds P →
      ∃ C : ℕ → ℝ,
        IsConstSeq C ∧ C 0 = 1 ∧ Monotone C ∧
          ∀ ε : ℝ, A.Order W P ε → EpsSmall W A P ε →
            ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ (k : ℕ → ℕ) (S : SkeletonReadout),
              StdHypS W P B ε N1 k S →
                  SkeletonControl W A P B N1 k S C

/-- Proposition 4.20. Under the hypotheses of Theorem A there are constants `C' ≥ 1` such that, for
every `ε` with `A.Order` and `EpsSmall` and all large `N₁`, every readout satisfying `StdHypS`
satisfies the items `Pi1` to `Pi8` at every stage `m ≥ 1`. -/
@[expose] def GaugeBoundsStatement : Prop :=
  ∀ (W : StageWindows) (A : Letters) (P : DesignParams) (B : ProfileBounds),
    W.Valid → A.Valid → P.Admissible → P.Compatible W → B.Holds P →
      ∃ C' : ℕ → ℝ,
        IsConstSeq C' ∧
          ∀ ε : ℝ, A.Order W P ε → EpsSmall W A P ε →
            ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ (k : ℕ → ℕ) (S : SkeletonReadout),
              StdHypS W P B ε N1 k S →
                  GaugeBounds W A P ε N1 k S C'

/-- For valid windows and every design there are Theorem A letters that are positive and in order
for every `ε ∈ [0, 1/4]`. -/
@[expose] def LettersForInhabited : Prop :=
  ∀ (W : StageWindows), W.Valid → ∀ (P : DesignParams),
    ∃ A : Letters, A.Valid ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 / 4 → A.Order W P ε

end TimeRegularity

end AffineCore
