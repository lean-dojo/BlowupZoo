/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Main
public import AffineCore.Design.Statement.Profiles
public import AffineCore.Design.Statement.Readout
public import AffineCore.Gauge.Statement.Ladders
public import AffineCore.Design.Statement.Planar
public import AffineCore.Cascade.Statement.CascadeLetters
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
# The hypotheses of the cascade lemma

The cascade lemma at stage `m` assumes groups of facts about the skeleton readout, `CascadeHypH0p`
to `CascadeHypH8`. (H0') fixes the sizes: the gauge `Π_m` against `ℓ_m⁻¹`, `N_m^(5/Q_m)`, the rate
scale, the rate `Γ` and the length of the time interval, and `k_m ≤ Q_m/120`. (H1) is the admissible
design with its profile bounds. (H2) bounds `r* = 9 k_m + 41` time derivatives of the flow maps, the
strain, the coefficients, the ramp and the amplitude coefficients by powers of `Π_m`, and keeps
`|ζ_m|` in its window. (H3) is the amplitude law `Y' = calA Y` for `Y = (Θ_m, Ω̂_m)`, with `Θ_m < 0`
and the seed bounds while the ramp climbs. (H4) bounds every propagator of that law by the weight
and the derivatives of `Y` by `‖Y‖`. (H5) bounds the amplitudes by `θ*_m`. (H6) is the nesting of
the cores and the exactly affine background on the core. (H7) controls the operator `Planar.Rc` that
turns a vorticity force into a velocity force, and (H8) asks smoothness with bounded derivatives for
everything read off the skeleton, and the shape of the ramp.

`CascadeHypBase` collects all but (H6) together with the frame relations `FrameRelations`, and
`CascadeHyp` adds (H6). We also name the coefficients of the layer read off the skeleton (`kap`,
`metric`, `gTil`, `cOne`, `cTwo`, `aHat`, `calA`) and the frame and scales of a layer
(`IsLayerFrame`, `IsLayerScales`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology InnerProductSpace Laplacian
open scoped ContDiff

namespace AffineCore

open BoussinesqBlowup

namespace Cascade

/-- The number `r* = 9 k_m + 41` of time derivatives that the cascade hypotheses control at stage
`m`. -/
@[expose] def rStar (k : ℕ → ℕ) (m : ℕ) : ℕ := 9 * k m + 41

/-- The squared covector length `|ζ_m(t)|²`. -/
@[expose] def kap (S : SkeletonReadout) (m : ℕ) (t : ℝ) : ℝ := ‖S.zeta m t‖ ^ 2

/-- The metric `C = M_m⁻¹ M_m⁻ᵀ` of layer `m`. -/
@[expose] def metric (S : SkeletonReadout) (m : ℕ) (t : ℝ) : Mat2 := TwoScale.metricC (S.Minv m t)

/-- The metric of layer `m` applied to its unit vector `p_m`. -/
@[expose] def metricP (S : SkeletonReadout) (m : ℕ) (t : ℝ) : R2 := metric S m t (S.p m)

/-- `M_m⁻¹ e₀`, the horizontal unit vector in the slow coordinates of layer `m`. -/
@[expose] def eOneTilde (S : SkeletonReadout) (m : ℕ) (t : ℝ) : R2 := TwoScale.eTilde (S.Minv m t) 0

/-- The gradient below layer `m` in its slow coordinates, `M_mᵀ G_below`. -/
@[expose]
def gTil (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (t : ℝ) : R2 :=
  TwoScale.gTilde (S.M m t) (S.Gbelow P N1 k m t)

/-- `c₁ = ⟨ζ_m^⊥, G_below⟩`, the coupling of layer `m` to the gradient below it. -/
@[expose]
def cOne (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (t : ℝ) : ℝ :=
  inner ℝ (Mat2.perp (S.zeta m t)) (S.Gbelow P N1 k m t)

/-- `c₂ = (ζ_m)₀`, the horizontal component of the covector. -/
@[expose] def cTwo (S : SkeletonReadout) (m : ℕ) (t : ℝ) : ℝ := (S.zeta m t) 0

/-- The first amplitude coefficient `â = -c₁ / (|ζ_m|² σ_{m-1})`. -/
@[expose]
def aHat (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (t : ℝ) : ℝ :=
  -(cOne P N1 k S m t) / (kap S m t * S.sigma (m - 1))

/-- The matrix `[[0, â], [b̂, 0]]` of the amplitude law of layer `m`. -/
@[expose]
def calA (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (t : ℝ) : Mat2 :=
  Mat2.ofEntries 0 (aHat P N1 k S m t) (S.bhat m t) 0

/-- On the window of stage `m` the amplitude coefficients agree with the readout: `aHat` equals
`S.ahat` and `S.bhat = σ_{m-1} (ζ_m)₀`. -/
@[expose]
def LayerCoeffsAgree (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) :
    Prop :=
  ∀ t ∈ S.Iwin m,
    aHat P N1 k S m t = S.ahat P N1 k m t ∧
    S.bhat m t = S.sigma (m - 1) * cTwo S m t

/-- The ramp window `[t_in, t_in + 1/Γ]` of stage `m`, while the ramp `η(Γ (t - t_in))` climbs. -/
@[expose]
def rampWin (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) : Set ℝ :=
  Icc (S.tIn m) (S.tIn m + (S.Gam P N1 k m)⁻¹)

/-- The propagator constant of (H4),
`C_R = (1-ε)⁻² √(1+ε²) e^((1+ε)² ε/4) e^(2 C_st) (1 + C_h) e^(2 C_tl)`, from the window letters. -/
@[expose] def CRdef (W : LemmaSWindows) (ε : ℝ) : ℝ :=
  ((1 - ε)⁻¹) ^ 2 * Real.sqrt (1 + ε ^ 2) * Real.exp ((1 + ε) ^ 2 * ε / 4) * Real.exp (2 * W.Cst) *
    (1 + W.Ch) * Real.exp (2 * W.Ctl)

/-- The frame relations of Section 2 on the window of stage `m`: `M_m` and `M_m⁻¹` are inverse,
`det M_m = 1`, `ζ_m = M_m⁻ᵀ p_m` with `|p_m| = 1`, `M_m' = D_below M_m` and `tr D_below = 0`. -/
@[expose]
def FrameRelations (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) : Prop :=
  ∀ t ∈ S.Iwin m,
    TwoScale.IsTwoSidedInv (S.M m t) (S.Minv m t) ∧
    Mat2.det (S.M m t) = 1 ∧
    S.zeta m t = TwoScale.covec (S.Minv m t) (S.p m) ∧ ‖S.p m‖ = 1 ∧
    HasDerivWithinAt (S.M m) ((S.Dbelow P N1 k m t).comp (S.M m t)) (S.Iwin m) t ∧
    Mat2.tr (S.Dbelow P N1 k m t) = 0

/-- `X` is smooth on the window of stage `m`, and each of its derivatives is bounded there. -/
@[expose]
def SmoothBoundedOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : SkeletonReadout)
    (m : ℕ) (X : ℝ → E) : Prop :=
  ContDiffOn ℝ ∞ X (S.Iwin m) ∧
    ∀ n : ℕ, ∃ bnd : ℝ, ∀ t ∈ S.Iwin m, ‖iteratedDerivWithin n X (S.Iwin m) t‖ ≤ bnd

/-- The frame of layer `m`: time domain from `0`, planting time `t_in`, end `T*`, tube radius `ℓ_m`,
gauge `Π_m`, and weight `‖Y_m(t)‖ / Y*`. -/
@[expose] def IsLayerFrame (P : DesignParams) (N1 : ℝ) (S : SkeletonReadout) (m : ℕ) (Ystar : ℝ)
    (D : CascadeClasses.Frame) : Prop :=
  D.t0 = 0 ∧ D.tin = S.tIn m ∧ D.Tstar = S.Tstar ∧ D.ell = ell P N1 m ∧ D.piL = gaugePi P N1 m ∧
    ∀ t : ℝ, D.wt t = ‖S.Ytop P N1 m t‖ / Ystar

/-- The scales of layer `m`: its frame, the frequency `N_m`, the rate scale `σ_{m-1}`, the exponent
`Q_m` and the unit vector `p_m`. -/
@[expose] def IsLayerScales (P : DesignParams) (N1 : ℝ) (S : SkeletonReadout) (m : ℕ)
    (Sc : CascadeClasses.Scales) : Prop :=
  IsLayerFrame P N1 S m Sc.Ystar Sc.toFrame ∧
    Sc.N = N P N1 m ∧ Sc.sigma = S.sigma (m - 1) ∧ Sc.Q = (Q P m : ℝ) ∧ Sc.p = S.p m

/-- (H0') The sizes of stage `m`: `ℓ_m⁻¹ ≤ Π_m ≤ N_m^(5/Q_m)`, `201 ≤ Q_m`, `1 ≤ σ_{m-1} ≤ Π_m`,
`Π_m⁻¹ ≤ Γ ≤ Π_m`, `0 < t_in < T*` with `T* - t_in ≤ Π_m`, `k_m ≤ Q_m/120`,
`3 (1 + CRc k) Kmaster k ≤ N_m^(7/10)` for every `k ≤ k_m`, `1 < N_m`, `0 < ℓ_m` and
`ℓ_m N_m + 1 ≤ N_m`. -/
@[expose] def CascadeHypH0p (_W : LemmaSWindows) (_Lc : CascadeLetters) (P : DesignParams)
    (_B : ProfileBounds) (_ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (CRc : ℕ → ℝ)
    (Kmaster : ℕ → ℝ) :
    Prop :=
  (ell P N1 m)⁻¹ ≤ gaugePi P N1 m ∧
  gaugePi P N1 m ≤ (N P N1 m) ^ ((5 : ℝ) / (Q P m : ℝ)) ∧
  201 ≤ Q P m ∧
  (1 ≤ S.sigma (m - 1) ∧ S.sigma (m - 1) ≤ gaugePi P N1 m) ∧
  ((gaugePi P N1 m)⁻¹ ≤ S.Gam P N1 k m ∧ S.Gam P N1 k m ≤ gaugePi P N1 m) ∧
  (0 < S.tIn m ∧ S.tIn m < S.Tstar ∧ S.Tstar - S.tIn m ≤ gaugePi P N1 m) ∧
  k m ≤ Q P m / 120 ∧
  (∀ k' : ℕ, k' ≤ k m → 3 * (1 + CRc k') * Kmaster k' ≤ (N P N1 m) ^ ((7 : ℝ) / 10)) ∧
  (1 < N P N1 m ∧ 0 < ell P N1 m ∧ ell P N1 m * N P N1 m + 1 ≤ N P N1 m)

/-- (H1) The design is admissible and the profile bounds hold. -/
@[expose]
def CascadeHypH1 (_W : LemmaSWindows) (_Lc : CascadeLetters) (P : DesignParams) (B : ProfileBounds)
    (_ε : ℝ) (_N1 : ℝ) (_k : ℕ → ℕ) (_S : SkeletonReadout) (_m : ℕ) : Prop :=
  P.Admissible ∧ ProfileBounds.Holds P B

/-- The flow map of layer `m` and its inverse have `r*` time derivatives bounded by `C_k Π_m^k K`
and norm at most `K` on the window, with `K ≤ Π_m`, `K² ≤ Π_m` and `K ℓ_m ≤ 1/4`. -/
@[expose]
def CascadeHypH2Frame (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (Cb : ℕ → ℝ) (K : ℝ) : Prop :=
  Ladders.IsPiControlled Cb (rStar k m) (S.tIn m) S.Tstar (S.M m) K (gaugePi P N1 m) ∧
  Ladders.IsPiControlled Cb (rStar k m) (S.tIn m) S.Tstar (S.Minv m) K (gaugePi P N1 m) ∧
  (∀ t ∈ S.Iwin m, ‖S.M m t‖ ≤ K ∧ ‖S.Minv m t‖ ≤ K) ∧
  K ≤ gaugePi P N1 m ∧ K ^ 2 ≤ gaugePi P N1 m ∧ K * ell P N1 m ≤ 1 / 4

/-- The strain below layer `m` has `r*` time derivatives bounded by `C_k Π_m^(k+1)`. -/
@[expose]
def CascadeHypH2Strain (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (Cb : ℕ → ℝ) : Prop :=
  Ladders.IsPiControlled Cb (rStar k m) (S.tIn m) S.Tstar (S.Dbelow P N1 k m)
    (gaugePi P N1 m) (gaugePi P N1 m)

/-- The coefficients of layer `m` have `r*` time derivatives bounded by `C_k Π_m^k` times their
sizes: `Π_m²` for `G̃`, `Π_m` for the metric, for `C p` and for `M⁻¹ e₀`, `ζ_hi²` for `|ζ|²`,
`2 ζ_hi σ_{m-1} Π_m` for `c₁` and `ζ_hi` for `c₂`. -/
@[expose] def CascadeHypH2Coeff (W : LemmaSWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) (Cb : ℕ → ℝ) : Prop :=
  Ladders.IsPiControlled Cb (rStar k m) (S.tIn m) S.Tstar (gTil P N1 k S m)
    (gaugePi P N1 m ^ 2) (gaugePi P N1 m) ∧
  Ladders.IsPiControlled Cb (rStar k m) (S.tIn m) S.Tstar (metric S m)
    (gaugePi P N1 m) (gaugePi P N1 m) ∧
  Ladders.IsPiControlled Cb (rStar k m) (S.tIn m) S.Tstar (metricP S m)
    (gaugePi P N1 m) (gaugePi P N1 m) ∧
  Ladders.IsPiControlled Cb (rStar k m) (S.tIn m) S.Tstar (eOneTilde S m)
    (gaugePi P N1 m) (gaugePi P N1 m) ∧
  Ladders.IsPiControlled Cb (rStar k m) (S.tIn m) S.Tstar (kap S m) (W.zetaHi ^ 2)
    (gaugePi P N1 m) ∧
  Ladders.IsPiControlled Cb (rStar k m) (S.tIn m) S.Tstar (cOne P N1 k S m)
    (2 * W.zetaHi * S.sigma (m - 1) * gaugePi P N1 m) (gaugePi P N1 m) ∧
  Ladders.IsPiControlled Cb (rStar k m) (S.tIn m) S.Tstar (cTwo S m) W.zetaHi (gaugePi P N1 m)

/-- The ramp of stage `m` has `r*` time derivatives bounded by `η_k Π_m^k`, with the constants
`etaN` of the profile bounds. -/
@[expose] def CascadeHypH2Ramp (P : DesignParams) (B : ProfileBounds) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) : Prop :=
  Ladders.IsPiControlled B.etaN (rStar k m) (S.tIn m) S.Tstar (S.ramp P N1 k m) 1 (gaugePi P N1 m)

/-- The covector length stays in its window, `ζ_lo ≤ |ζ_m| ≤ ζ_hi`, on the window of stage `m`. -/
@[expose] def CascadeHypH2Zeta (W : LemmaSWindows) (S : SkeletonReadout) (m : ℕ) : Prop :=
  ∀ t ∈ S.Iwin m, W.zetaLo ≤ ‖S.zeta m t‖ ∧ ‖S.zeta m t‖ ≤ W.zetaHi

/-- The amplitude coefficients satisfy `|â| ≤ Π_m` and `|b̂| ≤ Π_m` on the window and have `r*` time
derivatives bounded by `c_k Π_m^(k+1)`, with `c₀ = 1`. -/
@[expose] def CascadeHypH2A (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (cj : ℕ → ℝ) : Prop :=
  (∀ t ∈ S.Iwin m, |aHat P N1 k S m t| ≤ gaugePi P N1 m ∧ |S.bhat m t| ≤ gaugePi P N1 m) ∧
  Ladders.IsPiControlled cj (rStar k m) (S.tIn m) S.Tstar (aHat P N1 k S m)
    (gaugePi P N1 m) (gaugePi P N1 m) ∧
  Ladders.IsPiControlled cj (rStar k m) (S.tIn m) S.Tstar (S.bhat m)
    (gaugePi P N1 m) (gaugePi P N1 m) ∧
  cj 0 = 1

/-- (H2) The derivative bounds of the frame, the strain, the coefficients, the ramp and the
amplitude coefficients, the covector window, and `C₀ = 1`. -/
@[expose]
def CascadeHypH2 (W : LemmaSWindows) (_Lc : CascadeLetters) (P : DesignParams) (B : ProfileBounds)
    (_ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (Cb cj : ℕ → ℝ) (K : ℝ) : Prop :=
  CascadeHypH2Frame P N1 k S m Cb K ∧ CascadeHypH2Strain P N1 k S m Cb ∧
  CascadeHypH2Coeff W P N1 k S m Cb ∧ CascadeHypH2Ramp P B N1 k S m ∧ Cb 0 = 1 ∧
  CascadeHypH2Zeta W S m ∧ CascadeHypH2A P N1 k S m cj

/-- The amplitude vector `Y_m = (Θ_m, Ω̂_m)` solves `Y' = calA Y` on the window of stage `m`. -/
@[expose]
def CascadeHypH3Law (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) :
    Prop :=
  ∀ t ∈ S.Iwin m,
    HasDerivWithinAt (S.Ytop P N1 m) (calA P N1 k S m t (S.Ytop P N1 m t)) (S.Iwin m) t

/-- `Θ_m < 0` on the window of stage `m`. -/
@[expose] def CascadeHypH3Sign (S : SkeletonReadout) (m : ℕ) : Prop :=
  ∀ t ∈ S.Iwin m, S.Theta m t < 0

/-- While the ramp climbs, `|Θ_m| ≤ e^(1+ε) |θ_seed|` and
`|Ω_m| ≤ (1 + ε) (N_m / σ_{m-1}) |Θ_m|`. -/
@[expose] def CascadeHypH3Ramp (P : DesignParams) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m : ℕ) : Prop :=
  ∀ t ∈ rampWin P N1 k S m,
    |S.Theta m t| ≤ Real.exp (1 + ε) * |thetaSeed P N1 k m| ∧
    |S.Omega m t| ≤ (1 + ε) * (N P N1 m / S.sigma (m - 1)) * |S.Theta m t|

/-- (H3) The amplitude law, the sign of `Θ_m` and the bounds while the ramp climbs. -/
@[expose] def CascadeHypH3 (_W : LemmaSWindows) (_Lc : CascadeLetters) (P : DesignParams)
    (_B : ProfileBounds) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) : Prop :=
  CascadeHypH3Law P N1 k S m ∧ CascadeHypH3Sign S m ∧ CascadeHypH3Ramp P ε N1 k S m

/-- Every propagator `R` of a smooth extension of the amplitude law `calA` satisfies
`‖R(t, t')‖ ≤ C_R w(t) / w(t')` for `t' ≤ t` in the window, with the weight `w = ‖Y_m‖ / Y*` of any
scales of layer `m`. -/
@[expose] def CascadeHypH4Prop (W : LemmaSWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) (m : ℕ) : Prop :=
  ∀ Sc : CascadeClasses.Scales, IsLayerScales P N1 S m Sc →
    ∀ A : ℝ → Mat2, ContDiffOn ℝ ∞ A Sc.toFrame.cdom → (∀ t ∈ Sc.I, A t = calA P N1 k S m t) →
    ∀ R : ℝ → ℝ → Mat2, CascadeClasses.PrePropagator Sc.toFrame A R →
      ∀ t' ∈ Sc.I, ∀ t ∈ Sc.I, t' ≤ t → ‖R t t'‖ ≤ CRdef W ε * Sc.wt t / Sc.wt t'

/-- `Y_m` is smooth on the window and its `b`-th derivative is at most `C'_b Π_m^b ‖Y_m‖` for every
`b ≤ r*`. -/
@[expose]
def CascadeHypH4Deriv (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (Cprime : ℕ → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (S.Ytop P N1 m) (S.Iwin m) ∧
  ∀ b : ℕ, b ≤ rStar k m → ∀ t ∈ S.Iwin m,
    ‖iteratedDerivWithin b (S.Ytop P N1 m) (S.Iwin m) t‖
      ≤ Cprime b * gaugePi P N1 m ^ b * ‖S.Ytop P N1 m t‖

/-- (H4) The propagator bound and the derivative bounds for `Y_m`. -/
@[expose]
def CascadeHypH4 (W : LemmaSWindows) (_Lc : CascadeLetters) (P : DesignParams) (_B : ProfileBounds)
    (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (Cprime : ℕ → ℝ) : Prop :=
  CascadeHypH4Prop W P ε N1 k S m ∧ CascadeHypH4Deriv P N1 k S m Cprime

/-- (H5) On the window, `‖Y_m‖ ≤ θ*_m` and `|Θ_m| ≤ e^(G_hi + ε) N_m^(-7/8)`. -/
@[expose]
def CascadeHypH5 (W : LemmaSWindows) (_Lc : CascadeLetters) (P : DesignParams) (_B : ProfileBounds)
    (ε : ℝ) (N1 : ℝ) (_k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) : Prop :=
  ∀ t ∈ S.Iwin m,
    ‖S.Ytop P N1 m t‖ ≤ thetaStar P N1 W.CTheta m ∧
    |S.Theta m t| ≤ Real.exp (W.Ghi + ε) * (N P N1 m) ^ (-(7 / 8 : ℝ))

/-- The nesting of the cores at stage `m`. On the window the tube of layer `m` lies in the ball of
radius `K ℓ_m` (and is the ball of radius `ℓ_1` when `m = 1`), `K ℓ_m ≤ ℓ_1/2` for `m ≥ 2`,
`K ℓ_m ≤ 1/4` and `N₀ K ℓ_m < s₀`. The ball of radius `K ℓ_m` lies in the flat core and the cell of
every earlier layer, the tube lies in the ball of radius `1/4` and in the cell of the base, and that
ball lies in the balls of radius `2` and `R₀ + 1`. -/
@[expose]
def CascadeHypH6Nesting (P : DesignParams) (N1 : ℝ) (S : SkeletonReadout) (m : ℕ) (K : ℝ) :
    Prop :=
  ∀ t ∈ S.Iwin m,
    TwoScale.tube (S.Minv m t) (ell P N1 m) ⊆ Metric.closedBall (0 : R2) (K * ell P N1 m) ∧
    (m = 1 → TwoScale.tube (S.Minv m t) (ell P N1 m) = Metric.closedBall (0 : R2) (ell P N1 m)) ∧
    (2 ≤ m → K * ell P N1 m ≤ ell P N1 1 / 2) ∧
    K * ell P N1 m ≤ 1 / 4 ∧ P.N0 * (K * ell P N1 m) < P.s0 ∧
    (∀ j : ℕ, 1 ≤ j → j < m →
      Metric.closedBall (0 : R2) (K * ell P N1 m)
        ⊆ TwoScale.flatCore (S.Minv j t) (ell P N1 j) ∩
          TwoScale.cell (N P N1 j) (S.zeta j t) P.s0) ∧
    TwoScale.tube (S.Minv m t) (ell P N1 m) ⊆ Metric.closedBall (0 : R2) (1 / 4) ∧
    Metric.closedBall (0 : R2) (1 / 4) ⊆ Metric.ball (0 : R2) 2 ∩ Metric.ball (0 : R2) (P.R0 + 1) ∧
    TwoScale.tube (S.Minv m t) (ell P N1 m) ⊆ TwoScale.cell P.N0 (S.ehat 0 t) P.s0

/-- The background is exactly affine on the core of stage `m`. On the window, on the ball of radius
`K ℓ_m`, inside an open set where `Ψ_b` is `C³` and `Θ_b` is differentiable,
`Θ_b(x) = ⟨G_below, x⟩`, `∇^⊥ Ψ_b(x) = D_below x` and `ΔΨ_b = 2 ψ̇ + ∑_{1 ≤ j < m} ρ_j Ω_j`. -/
@[expose]
def CascadeHypH6Affine (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ)
    (K : ℝ) (Θb Ψb : ℝ → R2 → ℝ) : Prop :=
  ∀ t ∈ S.Iwin m, ∃ O : Set R2, IsOpen O ∧ Metric.closedBall (0 : R2) (K * ell P N1 m) ⊆ O ∧
    ContDiffOn ℝ 3 (Ψb t) O ∧ DifferentiableOn ℝ (Θb t) O ∧
    ∀ x ∈ Metric.closedBall (0 : R2) (K * ell P N1 m),
      Θb t x = inner ℝ (S.Gbelow P N1 k m t) x ∧
      perpGrad (Ψb t) x = S.Dbelow P N1 k m t x ∧
      Δ (Ψb t) x = 2 * S.psidot t + ∑ j ∈ Finset.Ico 1 m, S.ramp P N1 k j t * S.Omega j t

/-- (H6) The nesting of the cores and the affine background. -/
@[expose] def CascadeHypH6 (_W : LemmaSWindows) (_Lc : CascadeLetters) (P : DesignParams)
    (_B : ProfileBounds) (_ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (K : ℝ)
    (Θb Ψb : ℝ → R2 → ℝ) :
    Prop :=
  CascadeHypH6Nesting P N1 S m K ∧ CascadeHypH6Affine P N1 k S m K Θb Ψb

/-- (H7) For every order `k`, `CRc k ≥ 0` bounds the constant `Planar.CkR φ₀ k (1/4)`, and for every
`C^k` force `E` on `[0, T*) × ℝ²` supported in the ball of radius `1/4` the velocity force
`Planar.Rc φ₀ E` is `C^k`, commutes with `∂_t` when `k ≥ 1`, and has space-time `C^k` norm at most
`CRc k` times that of `E`. -/
@[expose] def CascadeHypH7 (_W : LemmaSWindows) (_Lc : CascadeLetters) (P : DesignParams)
    (_B : ProfileBounds) (_ε : ℝ) (_N1 : ℝ) (_k : ℕ → ℕ) (S : SkeletonReadout) (_m : ℕ)
    (CRc : ℕ → ℝ) : Prop :=
  ∀ kk : ℕ,
    (0 ≤ CRc kk ∧ Planar.CkR P.phi0 kk (1 / 4) ≤ ENNReal.ofReal (CRc kk)) ∧
    ∀ E : ℝ → R2 → ℝ,
      ContDiffOn ℝ kk (fun z : ℝ × R2 ↦ E z.1 z.2) (Ico 0 S.Tstar ×ˢ univ) →
      (∀ t ∈ Ico 0 S.Tstar, ∀ x : R2, 1 / 4 < ‖x‖ → E t x = 0) →
      (∀ j : Fin 2,
        ContDiffOn ℝ kk (fun z : ℝ × R2 ↦ (Planar.Rc P.phi0 (E z.1) z.2) j)
          (Ico 0 S.Tstar ×ˢ univ)) ∧
      (1 ≤ kk → ∀ t ∈ Ico 0 S.Tstar, ∀ x : R2, ∀ j : Fin 2,
        pdt (fun τ y ↦ (Planar.Rc P.phi0 (E τ) y) j) t x = (Planar.Rc P.phi0 (pdt E t) x) j) ∧
      (∀ j : Fin 2,
        Planar.cnormST (Ico 0 S.Tstar) kk (fun t x ↦ (Planar.Rc P.phi0 (E t) x) j)
          ≤ ENNReal.ofReal (CRc kk) * Planar.cnormST (Ico 0 S.Tstar) kk E)

/-- (H8) The strain and gradient below, the flow maps, the covector, the amplitude coefficients, the
amplitudes, the ramp, the metric coefficients and `Y_m` are smooth with bounded derivatives on the
window, and the strain and gradient below are smooth on `(0, T*)`. The ramp is smooth, zero up to
`t_in` with all derivatives zero there, and one from `t_in + 1/Γ` on, and `ρ Θ_m` and `ρ Ω̂_m` are
smooth on `(0, T*)` and zero on `(0, t_in]`. -/
@[expose] def CascadeHypH8 (_W : LemmaSWindows) (_Lc : CascadeLetters) (P : DesignParams)
    (_B : ProfileBounds) (_ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) : Prop :=
  SmoothBoundedOn S m (S.Dbelow P N1 k m) ∧
  SmoothBoundedOn S m (S.M m) ∧
  SmoothBoundedOn S m (S.Minv m) ∧
  SmoothBoundedOn S m (S.zeta m) ∧
  SmoothBoundedOn S m (S.Gbelow P N1 k m) ∧
  SmoothBoundedOn S m (aHat P N1 k S m) ∧
  SmoothBoundedOn S m (S.bhat m) ∧
  SmoothBoundedOn S m (S.Theta m) ∧
  SmoothBoundedOn S m (S.Omega m) ∧
  SmoothBoundedOn S m (S.Bamp P N1 m) ∧
  SmoothBoundedOn S m (S.ramp P N1 k m) ∧
  (SmoothBoundedOn S m (kap S m) ∧ SmoothBoundedOn S m (fun t ↦ (kap S m t)⁻¹) ∧
    SmoothBoundedOn S m (metric S m) ∧
    SmoothBoundedOn S m (metricP S m) ∧ SmoothBoundedOn S m (gTil P N1 k S m) ∧
    SmoothBoundedOn S m (eOneTilde S m) ∧ SmoothBoundedOn S m (S.Ytop P N1 m)) ∧
  (ContDiffOn ℝ ∞ (S.Dbelow P N1 k m) (Ioo 0 S.Tstar) ∧
    ContDiffOn ℝ ∞ (S.Gbelow P N1 k m) (Ioo 0 S.Tstar)) ∧
  (ContDiff ℝ ∞ (S.ramp P N1 k m) ∧
    (∀ t : ℝ, t ≤ S.tIn m → S.ramp P N1 k m t = 0) ∧
    (∀ t : ℝ, S.tIn m + (S.Gam P N1 k m)⁻¹ ≤ t → S.ramp P N1 k m t = 1) ∧
    (∀ n : ℕ, 1 ≤ n → iteratedDeriv n (S.ramp P N1 k m) (S.tIn m) = 0) ∧
    ContDiffOn ℝ ∞ (fun t ↦ S.ramp P N1 k m t * S.Theta m t) (Ioo 0 S.Tstar) ∧
    ContDiffOn ℝ ∞ (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) (Ioo 0 S.Tstar) ∧
    (∀ t ∈ Ioc 0 (S.tIn m),
      S.ramp P N1 k m t * S.Theta m t = 0 ∧ S.ramp P N1 k m t * S.OmegaHat P N1 m t = 0))

/-- The hypotheses (H0') to (H5). -/
@[expose]
def cascadeHyp_H0H5 (W : LemmaSWindows) (Lc : CascadeLetters) (P : DesignParams) (B : ProfileBounds)
    (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (Cb Cprime cj CRc : ℕ → ℝ)
    (K : ℝ) (Kmaster : ℕ → ℝ) : Prop :=
  CascadeHypH0p W Lc P B ε N1 k S m CRc Kmaster ∧ CascadeHypH1 W Lc P B ε N1 k S m ∧
  CascadeHypH2 W Lc P B ε N1 k S m Cb cj K ∧ CascadeHypH3 W Lc P B ε N1 k S m ∧
  CascadeHypH4 W Lc P B ε N1 k S m Cprime ∧ CascadeHypH5 W Lc P B ε N1 k S m

/-- The cascade hypotheses without (H6): (H0') to (H5), (H7), (H8) and the frame relations
`FrameRelations`. -/
@[expose]
def CascadeHypBase (W : LemmaSWindows) (Lc : CascadeLetters) (P : DesignParams) (B : ProfileBounds)
    (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (Cb Cprime cj CRc : ℕ → ℝ)
    (K : ℝ) (Kmaster : ℕ → ℝ) : Prop :=
  cascadeHyp_H0H5 W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster ∧
    CascadeHypH7 W Lc P B ε N1 k S m CRc ∧
  CascadeHypH8 W Lc P B ε N1 k S m ∧ FrameRelations P N1 k S m

/-- All the cascade hypotheses of stage `m`, with the background `Θ_b`, `Ψ_b` of (H6). -/
@[expose]
def CascadeHyp (W : LemmaSWindows) (Lc : CascadeLetters) (P : DesignParams) (B : ProfileBounds)
    (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) (m : ℕ) (Cb Cprime cj CRc : ℕ → ℝ) (K : ℝ)
    (Kmaster : ℕ → ℝ) (Θb Ψb : ℝ → R2 → ℝ) : Prop :=
  CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster ∧
    CascadeHypH6 W Lc P B ε N1 k S m K Θb Ψb

end Cascade

end AffineCore
