/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StdHypS
public import AffineCore.Design.Statement.Rates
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
# Order zero sizes of the skeleton

The sizes Z1 to Z10 are the bounds of order zero that Proposition 4.11 carries along with its ladder
rows: angle gaps in their windows, covector lengths between `ζ_lo` and `ζ_hi`, landed amplitudes
frozen after landing, vorticities zero or small in the right phases, tilts bounded by phase, the top
pair and the steer prescription bounded, angles between layers near their targets, gradient
amplitudes near `σ_q^2`, effective gradients near their unit, and vertical covector components
bounded below.

Each `SizesZ*Closed` states that the size `Zi` holds at every stage `l ≥ 1` for every readout
satisfying the standing hypotheses `StdHypS`, once `N₁` is large, and `SizesClosed` states all ten
together.
-/

public section

noncomputable section
open Set
open scoped ContDiff

namespace AffineCore

namespace TheoremA

open BoussinesqBlowup

/-- Z1: for `2 ≤ q ≤ l`, on the window of stage `l`, the angle gap `ϑ_q` lies between `c_ϑ s_q` and
`C_ϑ s_q`. -/
@[expose]
def SizesZ1 (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (l : ℕ) : Prop :=
  ∀ q : ℕ, 2 ≤ q → q ≤ l → ∀ t ∈ S.Wwin l,
    W.cvth * S.sTilt P N1 k q ≤ S.vartheta q t ∧ S.vartheta q t ≤ W.Cvth * S.sTilt P N1 k q

/-- Z2: for `2 ≤ q ≤ l` the log length `ρ_q` is bounded by `max ρ_- ρ_+` and `‖ζ_q‖` lies in `[ζ_lo,
ζ_hi]` on the window, and in the steer of stage `l ≥ 2`, `exp(-ρ_l) ≤ (1 - ε)⁻¹`. -/
@[expose] def SizesZ2 (W : LemmaSWindows) (ε : ℝ) (S : SkeletonReadout) (l : ℕ) : Prop :=
  (∀ q : ℕ, 2 ≤ q → q ≤ l → ∀ t ∈ S.Wwin l,
      ‖S.rho q t‖ ≤ max W.rhoMinus W.rhoPlus ∧ W.zetaLo ≤ ‖S.zeta q t‖ ∧ ‖S.zeta q t‖ ≤ W.zetaHi ∧
        ‖S.zeta q t‖⁻¹ ≤ W.zetaLo⁻¹) ∧
    (2 ≤ l → ∀ t ∈ S.Swin l, Real.exp (-(S.rho l t)) ≤ (1 - ε)⁻¹)

/-- Z3: every landed layer `q < l` keeps a positive amplitude `-Θ_q` at most `(1 + 2ε)` times its
landing value, frozen between its landing and the next target time, with `(1 - ε) σ_q^2` bounded by
`ζ_hi (1 + 2ε) (-Θ_q(t_b)) N_q` and the log drift after landing at most `ε`. -/
@[expose]
def SizesZ3 (W : LemmaSWindows) (P : DesignParams) (ε N1 : ℝ) (S : SkeletonReadout) (l : ℕ) :
    Prop :=
  ∀ q : ℕ, 1 ≤ q → q + 1 ≤ l →
    0 < S.Pamp q (S.tB q) ∧
      (∀ t ∈ S.Wwin l, 0 < S.Pamp q t ∧ S.Pamp q t ≤ (1 + 2 * ε) * S.Pamp q (S.tB q)) ∧
        (∀ t ∈ S.Wwin l, t ∈ Icc (S.tB q) (S.tA (q + 1)) → S.Pamp q t = S.Pamp q (S.tB q)) ∧
          (1 - ε) * S.sigma q ^ 2 ≤ W.zetaHi * ((1 + 2 * ε) * S.Pamp q (S.tB q)) * N P N1 q ∧
            ∀ t ∈ S.Wwin l, S.tB q ≤ t → ‖Real.log (S.Pamp q t / S.Pamp q (S.tB q))‖ ≤ ε

/-- Z4: the vorticity `Ω_p` of a landed layer `p < l` is zero between its landing and the next
target time (and during the blend of stage 2 for `p = 1`), at most `C_W σ_p` afterwards, at most `ε
σ_p` in the next blend from stage 3 on, at least `-ε σ_p` in the next steer, and in `[c_W σ_p, C_W
σ_p]` after the next landing. -/
@[expose] def SizesZ4 (W : LemmaSWindows) (ε : ℝ) (S : SkeletonReadout) (l : ℕ) : Prop :=
  ∀ p : ℕ, 1 ≤ p → p + 1 ≤ l → ∀ t ∈ S.Wwin l,
    (t ∈ Icc (S.tB p) (S.tA (p + 1)) → S.Omega p t = 0) ∧
      (p = 1 → t ∈ S.Blwin 2 → S.Omega p t = 0) ∧
        (S.tA (p + 1) ≤ t → ‖S.Omega p t‖ ≤ W.CW * S.sigma p) ∧
          (t ∈ S.Blwin (p + 1) → 3 ≤ p + 1 → ‖S.Omega p t‖ ≤ ε * S.sigma p) ∧
            (t ∈ S.Swin (p + 1) → -(ε * S.sigma p) ≤ S.Omega p t ∧ S.Omega p t ≤ W.CW * S.sigma p) ∧
              (S.tB (p + 1) ≤ t → W.cW * S.sigma p ≤ S.Omega p t ∧ S.Omega p t ≤ W.CW * S.sigma p)

/-- Z5: the tilts by phase. The tilt of the previous layer is zero in growth (and in the blend for
`l ≤ 2`) and at most `ε s_l` in the blend from stage 3 on. From stage 2 on, in the steer the new
tilt is at most `C_φ ϖ_l` and the previous one at most `(C_φ + C_ϑ) ϖ_l`, and in growth and blend
the new tilt lies in `[-ε s_l, (C_ϑ + ε) s_l]`. At the first stage the steer tilt is `arcsin` of the
prescription `Zsteer`, which is at most `z_+`, and the tilt is at most `6/5 z_+`. -/
@[expose] def SizesZ5 (W : LemmaSWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (l : ℕ) : Prop :=
  (∀ t ∈ S.Gwin l, S.tilt (l - 1) t = 0) ∧
    (l ≤ 2 → ∀ t ∈ S.Blwin l, S.tilt (l - 1) t = 0) ∧
      (3 ≤ l → ∀ t ∈ S.Blwin l, ‖S.tilt (l - 1) t‖ ≤ ε * S.sTilt P N1 k l) ∧
        (2 ≤ l →
          (∀ t ∈ S.Swin l,
            ‖S.tilt l t‖ ≤ W.Cphi * S.varpi P N1 k l ∧
              ‖S.tilt (l - 1) t‖ ≤ (W.Cphi + W.Cvth) * S.varpi P N1 k l) ∧
            ∀ t ∈ S.Gwin l ∪ S.Blwin l,
              -(ε * S.sTilt P N1 k l) ≤ S.tilt l t ∧ S.tilt l t ≤ (W.Cvth + ε) * S.sTilt P N1 k l) ∧
          (l = 1 → ∀ t ∈ S.Swin l,
            S.tilt l t = Real.arcsin (S.Zsteer P N1 k l t) ∧ ‖S.Zsteer P N1 k l t‖ ≤ P.zPlus ∧
              ‖S.tilt l t‖ ≤ 6 / 5 * P.zPlus)

/-- The steer prescription `Zsteer` of every stage is smooth on the steer window, bounded by a
multiple of `ϖ_l`, and its derivative of every order `kk` is bounded through the profile bounds
`η_kk` and `η₂_kk` times `X_l^kk`. -/
@[expose]
def SizesZ6Steer (W : LemmaSWindows) (P : DesignParams) (B : ProfileBounds) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) : Prop :=
  ∀ l : ℕ, 1 ≤ l →
    ContDiffOn ℝ ∞ (S.Zsteer P N1 k l) (S.Swin l) ∧
      ∀ t ∈ S.Swin l,
        ‖S.Zsteer P N1 k l t‖ ≤
            W.zetaHi * (W.Cphi + (P.cLam + 11 / 5) * P.H2) * S.varpi P N1 k l ∧
          ∀ kk : ℕ,
            ‖iteratedDerivWithin kk (S.Zsteer P N1 k l) (S.Swin l) t‖ ≤
              W.zetaHi * ((W.Cphi + 6 / 5 * P.H2) * B.etaN kk + (P.cLam + 1) * B.eta2N kk) *
                S.varpi P N1 k l *
                  rateX (S.Gam P N1 k) (SkeletonReadout.Lam P N1 k) l ^ kk

/-- Z6: the top pair `(Θ, OmegaHat)` of stage `l` is bounded by `(1 + Ĉ_Ω)` times the amplitude,
with `|OmegaHat| ≤ Ĉ_Ω (-Θ)` on the window and `≤ (1 + ε)(-Θ)` in growth and blend, and the steer
prescriptions satisfy `SizesZ6Steer`. -/
@[expose]
def SizesZ6 (W : LemmaSWindows) (P : DesignParams) (B : ProfileBounds) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (l : ℕ) : Prop :=
  (∀ t ∈ S.Wwin l,
      ‖S.Ytop P N1 l t‖ ≤ ‖S.Theta l t‖ + ‖S.OmegaHat P N1 l t‖ ∧
        ‖S.Theta l t‖ + ‖S.OmegaHat P N1 l t‖ ≤ (1 + W.COmHat) * S.Pamp l t ∧
          ‖S.OmegaHat P N1 l t‖ ≤ W.COmHat * S.Pamp l t) ∧
    (∀ t ∈ S.Gwin l ∪ S.Blwin l, ‖S.OmegaHat P N1 l t‖ ≤ (1 + ε) * S.Pamp l t) ∧
      SizesZ6Steer W P B N1 k S

/-- Z7: on the window of stage `l`, the angle from layer `p ≥ 1` to a later layer lies between `c_ϑ
s_{p+1}` and `(1 + ε) C_ϑ s_{p+1}`, and the angle from the base to any layer lies in `[s_*, (1 + ε)
s_*]`. -/
@[expose] def SizesZ7 (W : LemmaSWindows) (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (l : ℕ) : Prop :=
  ∀ t ∈ S.Wwin l,
    (∀ p kk : ℕ, 1 ≤ p → p < kk → kk ≤ l →
        W.cvth * S.sTilt P N1 k (p + 1) ≤ S.thetaPair p kk t ∧
          S.thetaPair p kk t ≤ (1 + ε) * W.Cvth * S.sTilt P N1 k (p + 1)) ∧
      ∀ kk : ℕ, 1 ≤ kk → kk ≤ l →
        P.sStar ≤ S.thetaPair 0 kk t ∧ S.thetaPair 0 kk t ≤ (1 + ε) * P.sStar

/-- Z8: the gradient amplitude of each landed layer `q < l` stays within relative error `ε` of
`σ_q^2`, and at landing it lies in `[(1 - ε) σ_q^2, σ_q^2]`. -/
@[expose] def SizesZ8 (P : DesignParams) (ε N1 : ℝ) (S : SkeletonReadout) (l : ℕ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → q + 1 ≤ l →
    (∀ t ∈ S.Wwin l, (Window.relTol ε).MemScaled (S.sigma q ^ 2) (S.Aamp P N1 q t)) ∧
      (1 - ε) * S.sigma q ^ 2 ≤ S.Aamp P N1 q (S.tB q) ∧ S.Aamp P N1 q (S.tB q) ≤ S.sigma q ^ 2

/-- Z9: the effective gradient `calG q` of every stage `q ≤ l` is positive and at most `(1 + ε)`
times its unit `σ_{q-1} Γ_q`, with equality at the first stage. -/
@[expose]
def SizesZ9 (P : DesignParams) (ε N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (l : ℕ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → q ≤ l → ∀ t ∈ S.Wwin l,
    0 < S.calG P N1 k q t ∧
      S.calG P N1 k q t ≤ (1 + ε) * unitU S.sigma (S.Gam P N1 k) q ∧
        (q = 1 → S.calG P N1 k q t = unitU S.sigma (S.Gam P N1 k) q)

/-- Z10: every layer `j ≤ l` has vertical covector component and `cos` of its tilt at least `ζ2_lo`
and `‖ζ_j‖ ≥ ζ_lo`, and the stirring angle stays within `ψ_+`. -/
@[expose]
def sizes_Z10 (W : LemmaSWindows) (P : DesignParams) (S : SkeletonReadout) (l : ℕ) : Prop :=
  ∀ t ∈ S.Wwin l,
    (∀ j : ℕ, 1 ≤ j → j ≤ l →
        W.zeta2Lo ≤ (S.zeta j t) 1 ∧ W.zeta2Lo ≤ Real.cos (S.tilt j t) ∧
          W.zetaLo ≤ ‖S.zeta j t‖) ∧
      ‖S.psi t‖ ≤ P.psiPlus

/-- The ten order zero sizes Z1 to Z10 at stage `l`. -/
@[expose]
def Sizes (W : LemmaSWindows) (P : DesignParams) (B : ProfileBounds) (ε N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (l : ℕ) : Prop :=
  SizesZ1 W P N1 k S l ∧ SizesZ2 W ε S l ∧ SizesZ3 W P ε N1 S l ∧ SizesZ4 W ε S l ∧
    SizesZ5 W P ε N1 k S l ∧ SizesZ6 W P B ε N1 k S l ∧ SizesZ7 W P ε N1 k S l ∧
      SizesZ8 P ε N1 S l ∧ SizesZ9 P ε N1 k S l ∧ sizes_Z10 W P S l

/-- Z1 holds at every stage `l ≥ 1` for every readout satisfying `StdHypS`, once `N₁` exceeds a
threshold that depends on the letters and `ε`. -/
@[expose] def SizesZ1Closed : Prop :=
  ∀ (W : LemmaSWindows) (P : DesignParams) (B : ProfileBounds) (ε : ℝ),
    W.Valid → P.Admissible → P.Compatible W → B.Holds P →
      ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ (k : ℕ → ℕ) (S : SkeletonReadout),
        StdHypS W P B ε N1 k S → ∀ l : ℕ, 1 ≤ l → SizesZ1 W P N1 k S l

/-- Z2 holds at every stage `l ≥ 1` for every readout satisfying `StdHypS`, for all large `N₁`. -/
@[expose] def SizesZ2Closed : Prop :=
  ∀ (W : LemmaSWindows) (P : DesignParams) (B : ProfileBounds) (ε : ℝ),
    W.Valid → P.Admissible → P.Compatible W → B.Holds P →
      ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ (k : ℕ → ℕ) (S : SkeletonReadout),
        StdHypS W P B ε N1 k S → ∀ l : ℕ, 1 ≤ l → SizesZ2 W ε S l

/-- Z3 holds at every stage `l ≥ 1` for every readout satisfying `StdHypS`, for all large `N₁`. -/
@[expose] def SizesZ3Closed : Prop :=
  ∀ (W : LemmaSWindows) (P : DesignParams) (B : ProfileBounds) (ε : ℝ),
    W.Valid → P.Admissible → P.Compatible W → B.Holds P →
      ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ (k : ℕ → ℕ) (S : SkeletonReadout),
        StdHypS W P B ε N1 k S → ∀ l : ℕ, 1 ≤ l → SizesZ3 W P ε N1 S l

/-- Z4 holds at every stage `l ≥ 1` for every readout satisfying `StdHypS`, for all large `N₁`. -/
@[expose] def SizesZ4Closed : Prop :=
  ∀ (W : LemmaSWindows) (P : DesignParams) (B : ProfileBounds) (ε : ℝ),
    W.Valid → P.Admissible → P.Compatible W → B.Holds P →
      ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ (k : ℕ → ℕ) (S : SkeletonReadout),
        StdHypS W P B ε N1 k S → ∀ l : ℕ, 1 ≤ l → SizesZ4 W ε S l

/-- Z5 holds at every stage `l ≥ 1` for every readout satisfying `StdHypS`, for all large `N₁`. -/
@[expose] def SizesZ5Closed : Prop :=
  ∀ (W : LemmaSWindows) (P : DesignParams) (B : ProfileBounds) (ε : ℝ),
    W.Valid → P.Admissible → P.Compatible W → B.Holds P →
      ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ (k : ℕ → ℕ) (S : SkeletonReadout),
        StdHypS W P B ε N1 k S → ∀ l : ℕ, 1 ≤ l → SizesZ5 W P ε N1 k S l

/-- Z6 holds at every stage `l ≥ 1` for every readout satisfying `StdHypS`, for all large `N₁`. -/
@[expose] def SizesZ6Closed : Prop :=
  ∀ (W : LemmaSWindows) (P : DesignParams) (B : ProfileBounds) (ε : ℝ),
    W.Valid → P.Admissible → P.Compatible W → B.Holds P →
      ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ (k : ℕ → ℕ) (S : SkeletonReadout),
        StdHypS W P B ε N1 k S → ∀ l : ℕ, 1 ≤ l → SizesZ6 W P B ε N1 k S l

/-- Z7 holds at every stage `l ≥ 1` for every readout satisfying `StdHypS`, for all large `N₁`. -/
@[expose] def SizesZ7Closed : Prop :=
  ∀ (W : LemmaSWindows) (P : DesignParams) (B : ProfileBounds) (ε : ℝ),
    W.Valid → P.Admissible → P.Compatible W → B.Holds P →
      ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ (k : ℕ → ℕ) (S : SkeletonReadout),
        StdHypS W P B ε N1 k S → ∀ l : ℕ, 1 ≤ l → SizesZ7 W P ε N1 k S l

/-- Z8 holds at every stage `l ≥ 1` for every readout satisfying `StdHypS`, for all large `N₁`. -/
@[expose] def SizesZ8Closed : Prop :=
  ∀ (W : LemmaSWindows) (P : DesignParams) (B : ProfileBounds) (ε : ℝ),
    W.Valid → P.Admissible → P.Compatible W → B.Holds P →
      ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ (k : ℕ → ℕ) (S : SkeletonReadout),
        StdHypS W P B ε N1 k S → ∀ l : ℕ, 1 ≤ l → SizesZ8 P ε N1 S l

/-- Z9 holds at every stage `l ≥ 1` for every readout satisfying `StdHypS`, for all large `N₁`. -/
@[expose] def SizesZ9Closed : Prop :=
  ∀ (W : LemmaSWindows) (P : DesignParams) (B : ProfileBounds) (ε : ℝ),
    W.Valid → P.Admissible → P.Compatible W → B.Holds P →
      ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ (k : ℕ → ℕ) (S : SkeletonReadout),
        StdHypS W P B ε N1 k S → ∀ l : ℕ, 1 ≤ l → SizesZ9 P ε N1 k S l

/-- Z10 holds at every stage `l ≥ 1` for every readout satisfying `StdHypS`, for all large `N₁`. -/
@[expose] def SizesZ10Closed : Prop :=
  ∀ (W : LemmaSWindows) (P : DesignParams) (B : ProfileBounds) (ε : ℝ),
    W.Valid → P.Admissible → P.Compatible W → B.Holds P →
      ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ (k : ℕ → ℕ) (S : SkeletonReadout),
        StdHypS W P B ε N1 k S → ∀ l : ℕ, 1 ≤ l → sizes_Z10 W P S l

/-- All ten sizes hold at every stage `l ≥ 1` for every readout satisfying `StdHypS`, once `N₁` is
large. -/
@[expose] def SizesClosed : Prop :=
  ∀ (W : LemmaSWindows) (P : DesignParams) (B : ProfileBounds) (ε : ℝ),
    W.Valid → P.Admissible → P.Compatible W → B.Holds P →
      ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ (k : ℕ → ℕ) (S : SkeletonReadout),
        StdHypS W P B ε N1 k S → ∀ l : ℕ, 1 ≤ l → Sizes W P B ε N1 k S l

end TheoremA

end AffineCore
