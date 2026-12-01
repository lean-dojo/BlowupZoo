/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Hypotheses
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
# Single facts read out of the cascade hypotheses

The cascade lemma at stage `m` assumes the bundle `CascadeHyp` of
`AffineCore/Cascade/Statement/Hypotheses.lean`: the base hypotheses `CascadeHypBase` (the scale
conditions `H0p`, admissibility `H1`, the gauge control `H2`, the amplitude law `H3`, the propagator
and derivative bounds `H4`, the size bounds `H5`, the operator bounds `H7`, the smoothness `H8` and
the frame facts `FrameRelations` of Section 2) and the nesting and affine background `H6`. Each
lemma projects one fact out of the bundle, such as `CascadeHypBase.h3` or `CascadeHyp.h6`, so that
the proofs of the cascade lemma can quote it by name.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff

namespace AffineCore

open BoussinesqBlowup

namespace Cascade

/-- The base hypotheses give `H7`: `C^k` bounds, with constants `CRc k`, of the planar operator `Rc`
built on the bump `phi0`, for fields supported in the ball of radius `1/4`. -/
theorem CascadeHypBase.h7 {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) :
      CascadeHypH7 W Lc P B ε N1 k S m CRc :=
  h.2.1

/-- The base hypotheses give `H8`: smoothness and bounded derivatives of the skeleton quantities on
the stage window, and the ramp facts. -/
theorem CascadeHypBase.h8 {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) :
      CascadeHypH8 W Lc P B ε N1 k S m :=
  h.2.2.1

/-- The base hypotheses give the frame facts `FrameRelations` of Section 2: inverse flow maps of
determinant 1, `ζ = Minvᵀ p` with `|p| = 1`, `M' = Dbelow M` and `tr Dbelow = 0` on the window. -/
private theorem CascadeHypBase.frameRelations {W : StageWindows} {Lc : CascadeLetters}
    {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) :
      FrameRelations P N1 k S m :=
  h.2.2.2

/-- The base hypotheses give the scale conditions `H0p`. -/
theorem CascadeHypBase.h0p {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) :
      CascadeHypH0p W Lc P B ε N1 k S m CRc Kmaster :=
  h.1.1

/-- The base hypotheses give `H1`: the design is admissible and the profile bounds hold. -/
theorem CascadeHypBase.h1 {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) :
      CascadeHypH1 W Lc P B ε N1 k S m :=
  h.1.2.1

/-- The base hypotheses give `H2`: gauge control of the frame, strain, coefficients and ramp, the
window for `|ζ|`, and the bounds on the amplitude coefficients. -/
theorem CascadeHypBase.h2 {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) :
      CascadeHypH2 W Lc P B ε N1 k S m Cb cj K :=
  h.1.2.2.1

/-- The base hypotheses give `H3`: the amplitude vector solves its linear law, `Θ < 0`, and the
bounds during the ramp. -/
theorem CascadeHypBase.h3 {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) :
      CascadeHypH3 W Lc P B ε N1 k S m :=
  h.1.2.2.2.1

/-- The base hypotheses give `H4`: the propagator bound of the amplitude system and the derivative
bounds of the amplitude vector. -/
theorem CascadeHypBase.h4 {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) :
      CascadeHypH4 W Lc P B ε N1 k S m Cprime :=
  h.1.2.2.2.2.1

/-- The base hypotheses give `H5`: the amplitude vector is at most `thetaStar` and
`|Θ| ≤ exp(Ghi + ε) N^(-7/8)` on the window. -/
theorem CascadeHypBase.h5 {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) :
      CascadeHypH5 W Lc P B ε N1 k S m :=
  h.1.2.2.2.2.2

/-- The planting time of stage `m` is positive. -/
theorem CascadeHypBase.tIn_pos {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) : 0 < S.tIn m :=
  h.h0p.2.2.2.2.2.1.1

/-- The planting time of stage `m` comes before the final time `T*`. -/
theorem CascadeHypBase.tIn_lt_Tstar {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) : S.tIn m < S.Tstar :=
  h.h0p.2.2.2.2.2.1.2.1

/-- The time from planting to `T*` is at most the gauge `Π_m`. -/
theorem CascadeHypBase.length_le {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) : S.Tstar - S.tIn m ≤
      gaugePi P N1 m :=
  h.h0p.2.2.2.2.2.1.2.2

/-- The inverse tube radius `1 / ℓ_m` is at most the gauge `Π_m`. -/
theorem CascadeHypBase.ellInv_le {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) :
      (ell P N1 m)⁻¹ ≤ gaugePi P N1 m :=
  h.h0p.1

/-- The scale `σ_(m-1)` of the gradient below is at least 1. -/
theorem CascadeHypBase.one_le_sigma {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) : 1 ≤ S.sigma (m - 1) :=
  h.h0p.2.2.2.1.1

/-- The scale `σ_(m-1)` is at most the gauge `Π_m`. -/
theorem CascadeHypBase.sigma_le {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) :
      S.sigma (m - 1) ≤ gaugePi P N1 m :=
  h.h0p.2.2.2.1.2

/-- The frequency `N_m` exceeds 1. -/
theorem CascadeHypBase.one_lt_N {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) : 1 < N P N1 m :=
  h.h0p.2.2.2.2.2.2.2.2.1

/-- The tube radius `ℓ_m` is positive. -/
theorem CascadeHypBase.ell_pos {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) : 0 < ell P N1 m :=
  h.h0p.2.2.2.2.2.2.2.2.2.1

/-- `ℓ_m N_m + 1 ≤ N_m`. -/
theorem CascadeHypBase.ellN_le {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) :
      ell P N1 m * N P N1 m + 1 ≤ N P N1 m :=
  h.h0p.2.2.2.2.2.2.2.2.2.2

/-- The strain below is smooth with bounded derivatives on the stage window. -/
theorem CascadeHypBase.smooth_dbelow {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) :
      SmoothBoundedOn S m (S.Dbelow P N1 k m) :=
  h.h8.1

/-- The flow map `M m` is smooth with bounded derivatives on the stage window. -/
theorem CascadeHypBase.smooth_frameM {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) :
      SmoothBoundedOn S m (S.M m) :=
  h.h8.2.1

/-- The inverse flow map is smooth with bounded derivatives on the stage window. -/
theorem CascadeHypBase.smooth_frameMinv {W : StageWindows} {Lc : CascadeLetters}
    {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) :
      SmoothBoundedOn S m (S.Minv m) :=
  h.h8.2.2.1

/-- The covector `ζ_m` is smooth with bounded derivatives on the stage window. -/
theorem CascadeHypBase.smooth_zeta {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) :
      SmoothBoundedOn S m (S.zeta m) :=
  h.h8.2.2.2.1

/-- The gradient below is smooth with bounded derivatives on the stage window. -/
theorem CascadeHypBase.smooth_gbelow {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) :
      SmoothBoundedOn S m (S.Gbelow P N1 k m) :=
  h.h8.2.2.2.2.1

/-- The amplitude coefficient `aHat` is smooth with bounded derivatives on the stage window. -/
theorem CascadeHypBase.smooth_aHat {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) :
      SmoothBoundedOn S m (aHat P N1 k S m) :=
  h.h8.2.2.2.2.2.1

/-- The amplitude coefficient `bhat` is smooth with bounded derivatives on the stage window. -/
theorem CascadeHypBase.smooth_bhat {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) :
      SmoothBoundedOn S m (S.bhat m) :=
  h.h8.2.2.2.2.2.2.1

/-- The ramp of stage `m` is smooth with bounded derivatives on the stage window. -/
theorem CascadeHypBase.smooth_ramp {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) :
      SmoothBoundedOn S m (S.ramp P N1 k m) :=
  h.h8.2.2.2.2.2.2.2.2.2.2.1

/-- `kap = |ζ_m|²` is smooth with bounded derivatives on the stage window. -/
theorem CascadeHypBase.smooth_kap {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) :
      SmoothBoundedOn S m (kap S m) :=
  h.h8.2.2.2.2.2.2.2.2.2.2.2.1.1

/-- The metric of the flow map is smooth with bounded derivatives on the stage window. -/
theorem CascadeHypBase.smooth_metric {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) :
      SmoothBoundedOn S m (metric S m) :=
  h.h8.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1

/-- The metric applied to `p_m` is smooth with bounded derivatives on the stage window. -/
theorem CascadeHypBase.smooth_metricP {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) :
      SmoothBoundedOn S m (metricP S m) :=
  h.h8.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1

/-- The transported gradient below `gTil` is smooth with bounded derivatives on the stage window. -/
theorem CascadeHypBase.smooth_gTil {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) :
      SmoothBoundedOn S m (gTil P N1 k S m) :=
  h.h8.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1

/-- The transported unit vector `eOneTilde` is smooth with bounded derivatives on the stage window.
-/
theorem CascadeHypBase.smooth_eOneTilde {W : StageWindows} {Lc : CascadeLetters}
    {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) :
      SmoothBoundedOn S m (eOneTilde S m) :=
  h.h8.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1

/-- The amplitude vector `Ytop` is smooth with bounded derivatives on the stage window. -/
theorem CascadeHypBase.smooth_ytop {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) :
      SmoothBoundedOn S m (S.Ytop P N1 m) :=
  h.h8.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2

/-- The strain below is smooth on the whole time domain `(0, T*)`. -/
theorem CascadeHypBase.dbelow_smooth_open {W : StageWindows} {Lc : CascadeLetters}
    {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) :
      ContDiffOn ℝ ∞ (S.Dbelow P N1 k m) (Ioo 0 S.Tstar) :=
  h.h8.2.2.2.2.2.2.2.2.2.2.2.2.1.1

/-- The gradient below is smooth on the whole time domain `(0, T*)`. -/
theorem CascadeHypBase.gbelow_smooth_open {W : StageWindows} {Lc : CascadeLetters}
    {P : DesignParams} {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) :
      ContDiffOn ℝ ∞ (S.Gbelow P N1 k m) (Ioo 0 S.Tstar) :=
  h.h8.2.2.2.2.2.2.2.2.2.2.2.2.1.2

/-- The ramp of stage `m` is smooth, vanishes up to planting, equals 1 from `tIn + 1/Γ` on, has all
derivatives zero at planting, and its products with `Θ` and `OmegaHat` are smooth on `(0, T*)` and
vanish up to planting. -/
theorem CascadeHypBase.ramp_facts {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) :
      ContDiff ℝ ∞ (S.ramp P N1 k m) ∧
    (∀ t : ℝ, t ≤ S.tIn m → S.ramp P N1 k m t = 0) ∧
    (∀ t : ℝ, S.tIn m + (S.Gam P N1 k m)⁻¹ ≤ t → S.ramp P N1 k m t = 1) ∧
    (∀ n : ℕ, 1 ≤ n → iteratedDeriv n (S.ramp P N1 k m) (S.tIn m) = 0) ∧
    ContDiffOn ℝ ∞ (fun t ↦ S.ramp P N1 k m t * S.Theta m t) (Ioo 0 S.Tstar) ∧
    ContDiffOn ℝ ∞ (fun t ↦ S.ramp P N1 k m t * S.OmegaHat P N1 m t) (Ioo 0 S.Tstar) ∧
    (∀ t ∈ Ioc 0 (S.tIn m),
      S.ramp P N1 k m t * S.Theta m t = 0 ∧ S.ramp P N1 k m t * S.OmegaHat P N1 m t = 0) :=
  h.h8.2.2.2.2.2.2.2.2.2.2.2.2.2

/-- On the stage window the flow map and its inverse are two-sided inverses. -/
theorem CascadeHypBase.inv {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) {t : ℝ}
    (ht : t ∈ S.Iwin m) : TwoScale.IsTwoSidedInv (S.M m t) (S.Minv m t) :=
  (h.frameRelations t ht).1

/-- On the stage window the flow map has determinant 1. -/
theorem CascadeHypBase.det {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) {t : ℝ}
    (ht : t ∈ S.Iwin m) : Mat2.det (S.M m t) = 1 :=
  (h.frameRelations t ht).2.1

/-- On the stage window the covector is `ζ_m = covec (Minv) p_m`. -/
theorem CascadeHypBase.zeta_eq {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) {t : ℝ}
    (ht : t ∈ S.Iwin m) : S.zeta m t = TwoScale.covec (S.Minv m t) (S.p m) :=
  (h.frameRelations t ht).2.2.1

/-- The planting direction `p_m` is a unit vector. -/
theorem CascadeHypBase.norm_p {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) {t : ℝ}
    (ht : t ∈ S.Iwin m) : ‖S.p m‖ = 1 :=
  (h.frameRelations t ht).2.2.2.1

/-- On the stage window the flow map solves `M' = Dbelow M`. -/
theorem CascadeHypBase.frame_ode {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) {t : ℝ}
    (ht : t ∈ S.Iwin m) :
    HasDerivWithinAt (S.M m) ((S.Dbelow P N1 k m t).comp (S.M m t)) (S.Iwin m) t :=
  (h.frameRelations t ht).2.2.2.2.1

/-- On the stage window the strain below is trace free. -/
theorem CascadeHypBase.tr_dbelow {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (h : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster) {t : ℝ}
    (ht : t ∈ S.Iwin m) : Mat2.tr (S.Dbelow P N1 k m t) = 0 :=
  (h.frameRelations t ht).2.2.2.2.2

/-- The full cascade hypotheses contain the base hypotheses. -/
theorem CascadeHyp.base {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ} {Θb Ψb : ℝ → R2 → ℝ}
    (h : CascadeHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster Θb Ψb) :
      CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster :=
  h.1

/-- The full cascade hypotheses give `H6`, the nesting of the cores and the affine background. -/
theorem CascadeHyp.h6 {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ} {Θb Ψb : ℝ → R2 → ℝ}
    (h : CascadeHyp W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster Θb Ψb) :
    CascadeHypH6 W Lc P B ε N1 k S m K Θb Ψb :=
  h.2

/-- `H0p` gives `1 / ℓ_m ≤ Π_m`. -/
theorem CascadeHypH0p.ellInv_le {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {CRc Kmaster : ℕ → ℝ}
    (h : CascadeHypH0p W Lc P B ε N1 k S m CRc Kmaster) :
    (ell P N1 m)⁻¹ ≤ gaugePi P N1 m :=
  h.1

/-- `H0p` gives `Π_m ≤ N_m^(5/Q_m)`. -/
theorem CascadeHypH0p.gauge_le {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {CRc Kmaster : ℕ → ℝ}
    (h : CascadeHypH0p W Lc P B ε N1 k S m CRc Kmaster) :
    gaugePi P N1 m ≤ (N P N1 m) ^ ((5 : ℝ) / (Q P m : ℝ)) :=
  h.2.1

/-- `H0p` gives `201 ≤ Q_m`. -/
theorem CascadeHypH0p.q_ge {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {CRc Kmaster : ℕ → ℝ}
    (h : CascadeHypH0p W Lc P B ε N1 k S m CRc Kmaster) :
    201 ≤ Q P m :=
  h.2.2.1

/-- `H0p` gives `1 ≤ σ_(m-1) ≤ Π_m`. -/
theorem CascadeHypH0p.sigma_window {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {CRc Kmaster : ℕ → ℝ}
    (h : CascadeHypH0p W Lc P B ε N1 k S m CRc Kmaster) :
    1 ≤ S.sigma (m - 1) ∧ S.sigma (m - 1) ≤ gaugePi P N1 m :=
  h.2.2.2.1

/-- `H0p` gives `1 / Π_m ≤ Γ_m ≤ Π_m` for the rate of the stage. -/
theorem CascadeHypH0p.gam_window {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {CRc Kmaster : ℕ → ℝ}
    (h : CascadeHypH0p W Lc P B ε N1 k S m CRc Kmaster) :
    (gaugePi P N1 m)⁻¹ ≤ S.Gam P N1 k m ∧ S.Gam P N1 k m ≤ gaugePi P N1 m :=
  h.2.2.2.2.1

/-- `H0p` gives `0 < tIn_m < T*` and `T* - tIn_m ≤ Π_m`. -/
theorem CascadeHypH0p.times {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {CRc Kmaster : ℕ → ℝ}
    (h : CascadeHypH0p W Lc P B ε N1 k S m CRc Kmaster) :
    0 < S.tIn m ∧ S.tIn m < S.Tstar ∧ S.Tstar - S.tIn m ≤ gaugePi P N1 m :=
  h.2.2.2.2.2.1

/-- `H0p` gives `k_m ≤ Q_m / 120` for the number of controlled derivatives. -/
theorem CascadeHypH0p.k_le {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {CRc Kmaster : ℕ → ℝ}
    (h : CascadeHypH0p W Lc P B ε N1 k S m CRc Kmaster) :
    k m ≤ Q P m / 120 :=
  h.2.2.2.2.2.2.1

/-- `H0p` gives `3 (1 + CRc k') Kmaster k' ≤ N_m^(7/10)` for every order `k' ≤ k_m`. -/
theorem CascadeHypH0p.master {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {CRc Kmaster : ℕ → ℝ}
    (h : CascadeHypH0p W Lc P B ε N1 k S m CRc Kmaster) :
    ∀ k' : ℕ, k' ≤ k m → 3 * (1 + CRc k') * Kmaster k' ≤ (N P N1 m) ^ ((7 : ℝ) / 10) :=
  h.2.2.2.2.2.2.2.1

/-- `H0p` gives `1 < N_m`, `0 < ℓ_m` and `ℓ_m N_m + 1 ≤ N_m`. -/
theorem CascadeHypH0p.reading1 {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {CRc Kmaster : ℕ → ℝ}
    (h : CascadeHypH0p W Lc P B ε N1 k S m CRc Kmaster) :
    1 < N P N1 m ∧ 0 < ell P N1 m ∧ ell P N1 m * N P N1 m + 1 ≤ N P N1 m :=
  h.2.2.2.2.2.2.2.2

/-- `H2` gives the gauge control and the bound `K` of the flow maps. -/
theorem CascadeHypH2.frame {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {Cb cj : ℕ → ℝ} {K : ℝ}
    (h : CascadeHypH2 W Lc P B ε N1 k S m Cb cj K) :
    CascadeHypH2Frame P N1 k S m Cb K :=
  h.1

/-- `H2` gives the gauge control of the coefficients of the layer. -/
theorem CascadeHypH2.coeff {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {Cb cj : ℕ → ℝ} {K : ℝ}
    (h : CascadeHypH2 W Lc P B ε N1 k S m Cb cj K) :
    CascadeHypH2Coeff W P N1 k S m Cb :=
  h.2.2.1

/-- `H2` gives the gauge control of the ramp. -/
theorem CascadeHypH2.ramp {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {Cb cj : ℕ → ℝ} {K : ℝ}
    (h : CascadeHypH2 W Lc P B ε N1 k S m Cb cj K) :
    CascadeHypH2Ramp P B N1 k S m :=
  h.2.2.2.1

/-- `H2` gives `zetaLo ≤ |ζ_m| ≤ zetaHi` on the stage window. -/
theorem CascadeHypH2.zeta {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {Cb cj : ℕ → ℝ} {K : ℝ}
    (h : CascadeHypH2 W Lc P B ε N1 k S m Cb cj K) :
    CascadeHypH2Zeta W S m :=
  h.2.2.2.2.2.1

/-- The frame part of `H2` bounds the flow map and its inverse by `K` on the stage window. -/
theorem CascadeHypH2Frame.frame_bound {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} {Cb : ℕ → ℝ} {K : ℝ}
    (h : CascadeHypH2Frame P N1 k S m Cb K) :
    ∀ t ∈ S.Iwin m, ‖S.M m t‖ ≤ K ∧ ‖S.Minv m t‖ ≤ K :=
  h.2.2.1

/-- The coefficient part of `H2` gives the gauge control of `kap = |ζ_m|²` with size `zetaHi²`. -/
theorem CascadeHypH2Coeff.kap {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} {Cb : ℕ → ℝ}
    (h : CascadeHypH2Coeff W P N1 k S m Cb) :
    Ladders.IsPiControlled Cb (rStar k m) (S.tIn m) S.Tstar (kap S m) (W.zetaHi ^ 2)
      (gaugePi P N1 m) :=
  h.2.2.2.2.1

/-- The coefficient part of `H2` gives the gauge control of `cOne` with size `2 zetaHi σ_(m-1) Π_m`.
-/
theorem CascadeHypH2Coeff.cOne {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} {Cb : ℕ → ℝ}
    (h : CascadeHypH2Coeff W P N1 k S m Cb) :
    Ladders.IsPiControlled Cb (rStar k m) (S.tIn m) S.Tstar (cOne P N1 k S m)
      (2 * W.zetaHi * S.sigma (m - 1) * gaugePi P N1 m) (gaugePi P N1 m) :=
  h.2.2.2.2.2.1

/-- The coefficient part of `H2` gives the gauge control of `cTwo = ζ_0` with size `zetaHi`. -/
theorem CascadeHypH2Coeff.cTwo {W : StageWindows} {P : DesignParams} {N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {m : ℕ} {Cb : ℕ → ℝ}
    (h : CascadeHypH2Coeff W P N1 k S m Cb) :
    Ladders.IsPiControlled Cb (rStar k m) (S.tIn m) S.Tstar (cTwo S m) W.zetaHi (gaugePi P N1 m) :=
  h.2.2.2.2.2.2

/-- `H3` gives the bounds on `Θ` and `Ω` during the ramp. -/
theorem CascadeHypH3.ramp {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    (h : CascadeHypH3 W Lc P B ε N1 k S m) :
    CascadeHypH3Ramp P ε N1 k S m :=
  h.2.2

/-- `H4` gives the smoothness of the amplitude vector and the bounds `Cprime b Π_m^b` on its
derivatives relative to its size. -/
theorem CascadeHypH4.deriv {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {Cprime : ℕ → ℝ}
    (h : CascadeHypH4 W Lc P B ε N1 k S m Cprime) :
    CascadeHypH4Deriv P N1 k S m Cprime :=
  h.2

/-- `H6` gives the nesting of the tube of layer `m` in the cores and cells of the older layers. -/
theorem CascadeHypH6.nesting {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {K : ℝ} {Θb Ψb : ℝ → R2 → ℝ}
    (h : CascadeHypH6 W Lc P B ε N1 k S m K Θb Ψb) :
    CascadeHypH6Nesting P N1 S m K :=
  h.1

/-- `H6` gives the affine background: on the core the background temperature is `⟨Gbelow, x⟩` and
its velocity is `Dbelow x`. -/
theorem CascadeHypH6.affine {W : StageWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ}
    {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ} {K : ℝ} {Θb Ψb : ℝ → R2 → ℝ}
    (h : CascadeHypH6 W Lc P B ε N1 k S m K Θb Ψb) :
    CascadeHypH6Affine P N1 k S m K Θb Ψb :=
  h.2

end Cascade

end AffineCore
