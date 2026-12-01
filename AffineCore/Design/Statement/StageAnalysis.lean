/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Windows
public import AffineCore.Design.Statement.Readout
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
# The statement of Lemma S

Lemma S is the analysis of one stage of the protocol on the affine core, stated for an abstract
readout. `DesignParams.Compatible` ties the windows `StageWindows` to the design, the clauses
`LoopEquations` to `RampUpBounds` list what Lemma S says about a `SkeletonReadout` (the loop
equations, the timeline, the covectors, amplitudes, vorticities, angles and flow maps, the landing
ranges of `LandingBounds` and the coefficient bounds of `CoefficientBounds`), and `ReadoutFacts`
collects them. `HoldsFor` is the full quantified statement: for valid windows and an admissible,
compatible design and every small `ε`, every large `N1` and admissible `k` give a protocol with no
failed step whose readout has all these facts. Its instance for the protocol of record, `Statement`,
is stated in `AffineCore.Skeleton.Statement.StageAnalysis`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace AffineCore

open BoussinesqBlowup

namespace DesignParams

/-- Compatibility of a design with a set of windows, ten inequalities that tie the letters of the
two together. No clause mentions `A0`, the cutoff `χ₀`, `R0`, `H` or `RH`, so the same windows
serve every datum. -/
structure Compatible (P : DesignParams) (W : StageWindows) : Prop where

  /-- The kick bound `v̄` of the windows lies below the kick range multiplier `cLam`. -/
  vbar_lt_cLam : W.vbar < P.cLam

  /-- The first-stage steering rate is at least `2 cLam H2`. -/
  Lambda1_ge : 2 * P.cLam * P.H2 ≤ P.Lambda1

  /-- The first-stage tilt is at most `1/8`. -/
  sStar_le : P.sStar ≤ 1 / 8

  /-- The largest first-stage kick times the bound of its bump, `z₊`, is at most `1/4`. -/
  zPlus_le : P.zPlus ≤ 1 / 4

  /-- The steer angle letter `Cphi` exceeds `cLam H2`. -/
  Cphi_gt : P.cLam * P.H2 < W.Cphi

  /-- The vorticity wall `CWall` exceeds `1 + cLam`. -/
  CWall_gt : 1 + P.cLam < W.CWall

  /-- The vorticity letter `cv` exceeds both `v̄` and `cLam - 1/2`. -/
  cv_gt : max W.vbar (P.cLam - 1 / 2) < W.cv

  /-- The vorticity cap `COmHat` exceeds `cv` and the first-stage letter `cv1`. -/
  COmHat_gt : max W.cv P.cv1 < W.COmHat

  /-- The steer integral bound `Cst` exceeds `4 + cLam + 1/Λ₁`. -/
  Cst_gt : 4 + P.cLam + P.Lambda1⁻¹ < W.Cst

  /-- The post-landing integral bound `Ch` exceeds the first-stage tilt. -/
  Ch_gt : P.sStar < W.Ch

/-- Some design and some windows are admissible, valid and compatible together. -/
@[expose] def CompatibleInhabited : Prop :=
  ∃ (P : DesignParams) (W : StageWindows), P.Admissible ∧ W.Valid ∧ P.Compatible W

/-- For every amplitude `A₀ ≥ 1` and every radial cutoff `χ₀` there is an admissible design with
that amplitude and cutoff and valid windows compatible with it. -/
@[expose] def DesignForInhabited : Prop :=
  ∀ A₀ : ℝ, 1 ≤ A₀ → ∀ χ₀ : R2 → ℝ, IsRadialCutoff χ₀ →
    ∃ (P : DesignParams) (W : StageWindows),
      P.Admissible ∧ P.A0 = A₀ ∧ P.chi0 = χ₀ ∧ W.Valid ∧ P.Compatible W

end DesignParams

namespace StageAnalysis

/-- The loop equations of the stages. Every layer `j ≥ 1` starts with the identity flow map and the
seed amplitude, its fixed covector `p_j` is the unit vector at its tilt, and on its window obeys
`M' = D M`, `ζ = M^{-T} p`, `Θ' = a Ω` and `Ω' = b Θ` with the strain and coefficients of the layers
below. The angle `ψ` vanishes on `[0, 1]`, and in each stage its rate is the feedback of the
previous layer in growth, a blend of two feedbacks in the blend, the feedback minus the prescribed
steer term in the steer and the feedback of the new layer until the next hit. At the landing `σ_m²`
is the length of the gradient below. -/
@[expose] def LoopEquations (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) : Prop :=
  (∀ j : ℕ, 1 ≤ j →
    S.M j (S.tIn j) = ContinuousLinearMap.id ℝ R2 ∧
    (∀ t ∈ S.Iwin j,
      HasDerivWithinAt (S.M j) ((S.Dbelow P N1 k j t).comp (S.M j t)) (S.Iwin j) t ∧
      S.zeta j t = Mat2.transpose (S.Minv j t) (S.p j) ∧
      HasDerivWithinAt (S.Theta j) (S.acoef P N1 k j t * S.Omega j t) (S.Iwin j) t ∧
      HasDerivWithinAt (S.Omega j) (S.bcoef P N1 j t * S.Theta j t) (S.Iwin j) t) ∧
    S.Theta j (S.tIn j) = thetaSeed P N1 k j ∧
    S.p j = Mat2.unitAt (S.sTilt P N1 k j)) ∧
  (∀ t ∈ Icc (0 : ℝ) 1, S.psi t = 0) ∧
  (∀ m : ℕ, 1 ≤ m →
    (∀ t ∈ S.Gwin m, S.psidot t = S.feedback P N1 k (m - 1) t) ∧
    (∀ t ∈ S.Blwin m, S.psidot t =
      (1 - S.etaBlend P N1 k m t) * S.feedback P N1 k (m - 1) t +
        S.etaBlend P N1 k m t * S.feedback P N1 k m t) ∧
    (∀ t ∈ S.Swin m, S.psidot t = S.feedback P N1 k m t - S.Zdot P N1 k m t / (S.zeta m t) 1) ∧
    (∀ t ∈ Icc (S.tB m) (S.tA (m + 1)), S.psidot t = S.feedback P N1 k m t) ∧
    S.sigma m ^ 2 = ‖S.Gbelow P N1 k (m + 1) (S.tB m)‖)

/-- No growth step fails: the first stage hits its target before `t_in + CS L₁ / Γ₁`, and every
later stage before `t_in + CS / σ_{m-2}`. -/
@[expose] def HitsBeforeHorizon (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) : Prop :=
  S.tA 1 < S.tIn 1 + W.CS * logGain P N1 k 1 / S.Gam P N1 k 1 ∧
  ∀ m : ℕ, 2 ≤ m → S.tA m < S.tIn m + W.CS / S.sigma (m - 2)

/-- Lemma S (a). The angle `ψ` is smooth on `[0, T*)` with derivative `ψ̇`, the blend of the first
stage ends at a time `t₁ ≥ 1`, and `ψ` vanishes up to it. -/
@[expose] def StirringAngleSmooth (S : SkeletonReadout) : Prop :=
  ContDiffOn ℝ ∞ S.psi (Ico 0 S.Tstar) ∧
  (∀ t ∈ Ico 0 S.Tstar, HasDerivWithinAt S.psi (S.psidot t) (Ico 0 S.Tstar) t) ∧
  1 ≤ S.tOne 1 ∧ (∀ t ∈ Icc 0 (S.tOne 1), S.psi t = 0)

/-- Lemma S (b), the timeline. The first stage starts at `t = 1`, in every stage
`t_in < t_a < t₁ < t_b < T*` with `t_b` the next planting time, `t₁ = t_a + 1/Γ` and
`t_b = t₁ + (1 + 1/Λ)/Γ`, the first growth lasts exactly `L₁/Γ₁`, the planting times converge to
`T*`, later growth times are `L_m/Γ_m` up to a relative `ε`, a later stage lasts at most
`CS / σ_{m-2}`, and the time left after stage `j + 1` starts is at most `CT / σ_{j-1}`. -/
@[expose] def Timeline (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) : Prop :=
  0 < S.Tstar ∧ S.tIn 1 = 1 ∧
  (∀ m : ℕ, 1 ≤ m →
    S.tIn m < S.tA m ∧ S.tA m < S.tOne m ∧ S.tOne m < S.tB m ∧ S.tB m = S.tIn (m + 1) ∧
    S.tB m < S.Tstar ∧ 0 < S.Gam P N1 k m ∧ 0 < SkeletonReadout.Lam P N1 k m ∧
    S.tOne m = S.tA m + (S.Gam P N1 k m)⁻¹ ∧
    S.tB m = S.tOne m + (S.Gam P N1 k m)⁻¹ * (1 + (SkeletonReadout.Lam P N1 k m)⁻¹)) ∧
  S.tA 1 = 1 + logGain P N1 k 1 / S.Gam P N1 k 1 ∧
  Tendsto S.tIn atTop (𝓝 S.Tstar) ∧
  (∀ m : ℕ, 2 ≤ m →
    (Window.relTol ε).MemScaled (logGain P N1 k m / S.Gam P N1 k m) (S.tA m - S.tIn m) ∧
    S.tIn (m + 1) - S.tIn m ≤ W.CS / S.sigma (m - 2)) ∧
  (∀ j : ℕ, 1 ≤ j → S.Tstar - S.tIn (j + 1) ≤ W.CT / S.sigma (j - 1))

/-- The clauses of Lemma S (c) for layer `j` at time `t`: the polar form and the windows of
`zeta j`, the sign and size of `Theta j`, the ramp, the amplitude floor and the parked amplitude. -/
@[expose] def CovectorAmplitudeBoundsAt (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ)
    (S : SkeletonReadout) (j : ℕ) (t : ℝ) : Prop :=
  S.zeta j t = ‖S.zeta j t‖ • Mat2.unitAt (S.phi j t) ∧ |S.phi j t| < π / 2 ∧
  W.zetaLo ≤ ‖S.zeta j t‖ ∧ ‖S.zeta j t‖ ≤ W.zetaHi ∧
  1 - ε ≤ ‖S.zeta j t‖ ∧ ‖S.zeta j t‖ ≤ 3 / 2 + ε ∧ (j = 1 → ‖S.zeta j t‖ = 1) ∧
  W.zeta2Lo ≤ (S.zeta j t) 1 ∧ W.zeta2Lo ≤ Real.cos (S.phi j t) ∧
  S.Theta j t < 0 ∧ |S.Theta j t| ≤ Real.exp (W.Ghi + ε) * N P N1 j ^ (-(7 / 8 : ℝ)) ∧
  |S.Theta j t| ≤ thetaStar P N1 W.CTheta j ∧
  (S.tIn j + (S.Gam P N1 k j)⁻¹ ≤ t → S.ramp P N1 k j t = 1) ∧
  (S.tA j ≤ t → W.cA * N P N1 j ^ beta ≤ S.Aamp P N1 j t ∧
      (1 - ε) * N P N1 j ^ beta ≤ S.Aamp P N1 j t) ∧
  (t ∈ Icc (S.tB j) (S.tA (j + 1)) → S.Pamp j t = S.Pamp j (S.tB j)) ∧
  (S.tB j ≤ t → |Real.log (S.Pamp j t / S.Pamp j (S.tB j))| ≤ ε)

/-- Lemma S (c). Every growth phase lasts at least the ramp time `1/Γ`, and the clauses of
`CovectorAmplitudeBoundsAt` hold on the whole window of every layer. -/
@[expose] def CovectorAmplitudeBounds (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ)
    (S : SkeletonReadout) : Prop :=
  ∀ j : ℕ, 1 ≤ j →
    S.tIn j + (S.Gam P N1 k j)⁻¹ ≤ S.tA j ∧ ∀ t ∈ S.Iwin j, CovectorAmplitudeBoundsAt W P ε N1 k S j
        t

/-- Lemma S (d), the vorticities and the gradient scales. Each layer lands with `Ω = 0` and
`ζ₀ = 0` and stays so until the next hit. After the next landing its vorticity lies in
`[(1/3 - ε) σ_j, (1 + v̄ + ε) σ_j]`, grows monotonically by at most `ε σ_j` and stays in
`[cW σ_j, CW σ_j]`. The older vorticities sum to at most `(1 + 2ε) CW σ_{n-2}`, `σ_j²` is of order
`N_j^β`, the layer gradient stays within `1 ± ε` of `σ_j²` after landing, and the scales grow by
`σ_j ≥ σ_{j-1}/ε` and `σ_j ≥ σ_{j-1}³`. -/
@[expose]
def VorticityScaleBounds (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ)
    (S : SkeletonReadout) : Prop :=
  (∀ n : ℕ, 1 ≤ n → S.Omega n (S.tB n) = 0 ∧
    ∀ t ∈ Icc (S.tB n) (S.tA (n + 1)), S.Omega n t = 0 ∧ (S.zeta n t) 0 = 0) ∧
  (∀ j : ℕ, 1 ≤ j →
    (1 / 3 - ε) * S.sigma j ≤ S.Omega j (S.tB (j + 1)) ∧
    S.Omega j (S.tB (j + 1)) ≤ (1 + W.vbar + ε) * S.sigma j ∧
    MonotoneOn (S.Omega j) (Ico (S.tB (j + 1)) S.Tstar) ∧
    (∀ t ∈ Ico (S.tB (j + 1)) S.Tstar,
      S.Omega j t - S.Omega j (S.tB (j + 1)) ≤ ε * S.sigma j ∧
      (1 / 3 - ε) * S.sigma j ≤ S.Omega j t ∧ S.Omega j t ≤ (1 + W.vbar + 2 * ε) * S.sigma j ∧
      W.cW * S.sigma j ≤ S.Omega j t ∧ S.Omega j t ≤ W.CW * S.sigma j) ∧
    (∀ t ∈ Ico (S.tB j) S.Tstar, -(ε * S.sigma j) ≤ S.Omega j t ∧ S.Omega j t ≤ W.CW * S.sigma j)) ∧
  (∀ n : ℕ, 2 ≤ n →
    ∑ j ∈ Finset.Icc 1 (n - 2), |S.Omega j (S.tB n)| ≤ (1 + 2 * ε) * W.CW * S.sigma (n - 2)) ∧
  (∀ j : ℕ, 1 ≤ j →
    W.cSig * N P N1 j ^ beta ≤ S.sigma j ^ 2 ∧ S.sigma j ^ 2 ≤ W.CSig * N P N1 j ^ beta ∧
    (1 - ε) * S.sigma j ^ 2 ≤ S.Aamp P N1 j (S.tB j) ∧ S.Aamp P N1 j (S.tB j) ≤ S.sigma j ^ 2 ∧
    (∀ t ∈ Ico (S.tB j) S.Tstar,
      (1 - ε) * S.sigma j ^ 2 ≤ S.Aamp P N1 j t ∧ S.Aamp P N1 j t ≤ (1 + ε) * S.sigma j ^ 2) ∧
    ε⁻¹ * S.sigma (j - 1) ≤ S.sigma j ∧ S.sigma (j - 1) ^ 3 ≤ S.sigma j) ∧
  S.sigma 0 = P.sigma0 ∧ (∀ j : ℕ, 0 < S.sigma j)

/-- Lemma S (e), the angles. The first layer is tilted by `s*` from the base, consecutive layers by
an angle within the windows of the stage tilt `s_l`, any two layers by at most `ε` in polar angle.
The base angle `ψ` stays below `ψ₊ < 1/2`, equals `s*` from the first landing to the end of the
second blend and stays within `1 ± ε` of `s*` after, `|ψ̇| ≤ Cψ`, and the growth coefficient `𝒢_q`
is positive and at most `(1 + ε) σ_{q-1} Γ_q`, with equality `σ₀ Γ₁` in the first stage. -/
@[expose] def AngleBounds (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) : Prop :=
  (∀ t ∈ S.Iwin 1, S.thetaPair 0 1 t = P.sStar) ∧
  (∀ l : ℕ, 2 ≤ l → ∀ t ∈ S.Iwin l,
    W.cvth * S.sTilt P N1 k l ≤ S.vartheta l t ∧ S.vartheta l t ≤ W.Cvth * S.sTilt P N1 k l ∧
    (2 / 3 - ε) * S.sTilt P N1 k l ≤ S.vartheta l t ∧ S.vartheta l t ≤ (1 + ε) * S.sTilt P N1 k l ∧
    0 < S.vartheta l t ∧ S.vartheta l t < π) ∧
  (∀ i l : ℕ, 1 ≤ i → 1 ≤ l → ∀ t : ℝ, t ∈ S.Iwin i → t ∈ S.Iwin l → |S.phi i t - S.phi l t| ≤ ε) ∧
  (∀ l : ℕ, 1 ≤ l → ∀ t ∈ S.Iwin l,
    P.sStar ≤ S.thetaPair 0 l t ∧ S.thetaPair 0 l t ≤ (1 + ε) * P.sStar) ∧
  (∀ t ∈ Ico 0 S.Tstar, |S.psi t| ≤ P.psiPlus) ∧ P.psiPlus < 1 / 2 ∧
  (∀ t ∈ S.Iwin 1, 0 ≤ S.psi t ∧ S.psi t ≤ P.psiPlus) ∧
  (∀ t ∈ Ico (S.tB 1) S.Tstar, (1 - ε) * P.sStar ≤ S.psi t ∧ S.psi t ≤ (1 + ε) * P.sStar) ∧
  (∀ t ∈ Icc (S.tB 1) (S.tOne 2), S.psi t = P.sStar) ∧
  (∀ t ∈ Ico 0 S.Tstar, |S.psidot t| ≤ P.Cpsi) ∧
  (∀ q : ℕ, 1 ≤ q → ∀ t ∈ S.Iwin q,
    0 < S.calG P N1 k q t ∧ S.calG P N1 k q t ≤ (1 + ε) * (S.sigma (q - 1) * S.Gam P N1 k q) ∧
    (q = 1 → S.calG P N1 k q t = S.sigma 0 * S.Gam P N1 k 1) ∧
    |S.rho q t| ≤ max W.rhoMinus W.rhoPlus)

/-- Lemma S (f), the flow maps. Each `M_j` has determinant `1` and inverse `Minv_j`, the first flow
map and its inverse have norm `1`, and for `m ≥ 2` both have norm at most `CK / s_m ≤ σ_{m-1}`,
squared norm at most the gauge `Π_m`, and norm times the core radius `ℓ_m` at most `1/4`. -/
@[expose]
def FlowMapBounds (W : StageWindows) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) :
    Prop :=
  (∀ j : ℕ, 1 ≤ j → ∀ t ∈ S.Iwin j,
    (S.M j t).comp (S.Minv j t) = ContinuousLinearMap.id ℝ R2 ∧
    (S.Minv j t).comp (S.M j t) = ContinuousLinearMap.id ℝ R2 ∧ (S.M j t).det = 1) ∧
  (∀ t ∈ S.Iwin 1, ‖S.M 1 t‖ = 1 ∧ ‖S.Minv 1 t‖ = 1) ∧
  ∀ m : ℕ, 2 ≤ m →
    W.CK / S.sTilt P N1 k m ≤ S.sigma (m - 1) ∧ S.sigma (m - 1) ≤ gaugePi P N1 m ∧
    ∀ t ∈ S.Iwin m,
      ‖S.M m t‖ ≤ W.CK / S.sTilt P N1 k m ∧ ‖S.Minv m t‖ ≤ W.CK / S.sTilt P N1 k m ∧
      ‖S.M m t‖ ^ 2 ≤ gaugePi P N1 m ∧ ‖S.Minv m t‖ ^ 2 ≤ gaugePi P N1 m ∧
      ‖S.M m t‖ * ell P N1 m ≤ 1 / 4 ∧ ‖S.Minv m t‖ * ell P N1 m ≤ 1 / 4

/-- The clauses of Lemma S that stage `m` satisfies once it is planted. -/
@[expose] def PlusItem (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout)
    (m : ℕ) : Prop :=
  (∀ t ∈ S.Swin m,
    (2 ≤ m → |S.phi m t| ≤ W.Cphi * S.varpi P N1 k m ∧
      |S.phi (m - 1) t| ≤ (W.Cphi + W.Cvth) * S.varpi P N1 k m) ∧
    (m = 1 → |S.phi m t| ≤ 6 / 5 * P.zPlus ∧ 0 ≤ S.psi t ∧ S.psi t ≤ P.psiPlus) ∧
    S.Theta m t < 0 ∧
    W.GallLo ≤ Real.log (S.Pamp m t / S.Pamp m (S.tA m)) ∧
    Real.log (S.Pamp m t / S.Pamp m (S.tA m)) ≤ W.GallHi ∧
    (2 ≤ m → S.Omega (m - 1) t ≤ W.CWall * S.sigma (m - 1)) ∧
    |S.Omega m t| ≤ W.COmHat * N P N1 m * S.Pamp m t / S.sigma (m - 1) ∧
    (2 ≤ m → |S.Omega m t| ≤ (1 + ε) * W.cv * N P N1 m * S.Pamp m t / S.sigma (m - 1)) ∧
    (m = 1 → |S.Omega m t| ≤ P.cv1 * N P N1 m * S.Pamp m t / S.sigma (m - 1))) ∧
  (∀ t ∈ S.Gwin m ∪ S.Blwin m, |S.Omega m t| ≤ (1 + ε) * N P N1 m * S.Pamp m t / S.sigma (m - 1)) ∧
  (∀ t ∈ S.Wwin m, |S.Omega m t| ≤ W.COmHat * N P N1 m * S.Pamp m t / S.sigma (m - 1)) ∧
  (2 ≤ m → ∀ t ∈ S.Blwin m,
    |S.phi (m - 1) t| ≤ ε * S.sTilt P N1 k m ∧ |S.Omega (m - 1) t| ≤ ε * S.sigma (m - 1)) ∧
  S.lam m ∈ Icc 0 (S.lamMax P N1 k m) ∧
  (2 ≤ m → (1 / 2 - ε) * (logGain P N1 k m * Real.sin (S.sTilt P N1 k m)) ≤ S.lam m ∧
    S.lam m ≤ W.vbar * (logGain P N1 k m * Real.sin (S.sTilt P N1 k m))) ∧
  (m = 1 → (P.Lambda1 / 2 - 1 / 4) * Real.sin P.sStar ≤ S.lam m ∧
    S.lam m ≤ P.Lambda1 * Real.sin P.sStar) ∧
  W.Glo ≤ Real.log (S.Pamp m (S.tB m) / S.Pamp m (S.tA m)) ∧
  Real.log (S.Pamp m (S.tB m) / S.Pamp m (S.tA m)) ≤ W.Ghi ∧
  (2 ≤ m → 1 + I0 - ε ≤ Real.log (S.Pamp m (S.tB m) / S.Pamp m (S.tA m)) ∧
    Real.log (S.Pamp m (S.tB m) / S.Pamp m (S.tA m)) ≤ 1 + W.vbar + ε) ∧
  (m = 1 → 1 + Real.log 2 ≤ Real.log (S.Pamp m (S.tB m) / S.Pamp m (S.tA m)) ∧
    Real.log (S.Pamp m (S.tB m) / S.Pamp m (S.tA m)) ≤ 2 + P.Lambda1⁻¹) ∧
  S.phi m (S.tB m) = 0 ∧ (S.zeta m (S.tB m)) 0 = 0 ∧ S.Omega m (S.tB m) = 0 ∧
  -ε ≤ S.rho m (S.tB m) ∧ S.rho m (S.tB m) ≤ Real.log (3 / 2) + ε

/-- The per-stage clauses `PlusItem` of Lemma S for every stage `m ≥ 1`: the steer bounds, the
kick strength and log gain ranges and the landing of the new layer. -/
@[expose] def LandingBounds (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) : Prop :=
  ∀ m : ℕ, 1 ≤ m → PlusItem W P ε N1 k S m

/-- Regularity at the junctions. The flow maps, covectors, angles and amplitudes of every layer
are smooth on its window, `ψ̇` is smooth on `[0, T*)`, the strain and gradient below are smooth
on `(0, T*)`, and the amplitude `-Θ_m` stays below its target `N_m^{β-1}` before `t_a`, reaches it
at `t_a` and crosses it with positive speed. -/
@[expose] def JunctionRegularity (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) : Prop :=
  (∀ j : ℕ, 1 ≤ j →
    ContDiffOn ℝ ∞ (S.M j) (S.Iwin j) ∧ ContDiffOn ℝ ∞ (S.Minv j) (S.Iwin j) ∧
    ContDiffOn ℝ ∞ (S.zeta j) (S.Iwin j) ∧ ContDiffOn ℝ ∞ (S.phi j) (S.Iwin j) ∧
    ContDiffOn ℝ ∞ (S.Theta j) (S.Iwin j) ∧ ContDiffOn ℝ ∞ (S.Omega j) (S.Iwin j)) ∧
  ContDiffOn ℝ ∞ S.psidot (Ico 0 S.Tstar) ∧
  (∀ m : ℕ, 1 ≤ m →
    ContDiffOn ℝ ∞ (fun t ↦ S.Dbelow P N1 k m t) (Ioo 0 S.Tstar) ∧
    ContDiffOn ℝ ∞ (fun t ↦ S.Gbelow P N1 k m t) (Ioo 0 S.Tstar)) ∧
  ∀ m : ℕ, 1 ≤ m →
    (∀ t ∈ Ico (S.tIn m) (S.tA m), S.Pamp m t < N P N1 m ^ (-1 + beta)) ∧
    S.Pamp m (S.tA m) = N P N1 m ^ (-1 + beta) ∧
    ∃ d : ℝ, 0 < d ∧ HasDerivWithinAt (S.Pamp m) d (S.Iwin m) (S.tA m)

/-- The coefficient bounds of each stage. During growth `a, b > 0`, the rate `√(ab)` is within a
relative `ε` of `Γ_m`, the slope `Ω/Θ` and `N_m/σ_{m-1}` are within `1 ± ε` of `√(b/a)`, and the
logarithmic derivatives of `a` and `b` sum to at most `ε Γ_m / L_m` (zero for `m ≤ 2`). The layer
is planted in its growing mode and the growth lasts at most `(1 + ε) L_m/Γ_m`. For the normalized
coefficients, `∫ |â| + |b̂|` over the blend and steer is at most `Cst`, `∫ |â|` from the landing
to the next hit is at most `Ch` and `(1 + ε) sin s_m`, and `∫ |â| + |b̂|` after the next hit is at
most `ε` and `Ctl`. -/
@[expose] def CoefficientBounds (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    (∀ t ∈ S.Gwin m,
      0 < S.acoef P N1 k m t ∧ 0 < S.bcoef P N1 m t ∧
      (Window.relTol ε).MemScaled (S.Gam P N1 k m)
        (Real.sqrt (S.acoef P N1 k m t * S.bcoef P N1 m t)) ∧
      (Window.relTol ε).Mem
        (S.slope m t / Real.sqrt (S.bcoef P N1 m t / S.acoef P N1 k m t)) ∧
      (Window.relTol ε).Mem
        ((N P N1 m / S.sigma (m - 1)) / Real.sqrt (S.bcoef P N1 m t / S.acoef P N1 k m t)) ∧
      ∃ da db : ℝ, HasDerivWithinAt (S.acoef P N1 k m) da (S.Gwin m) t ∧
        HasDerivWithinAt (S.bcoef P N1 m) db (S.Gwin m) t ∧
        |da / S.acoef P N1 k m t| + |db / S.bcoef P N1 m t| ≤
            ε * S.Gam P N1 k m / logGain P N1 k m ∧
        (m ≤ 2 → da = 0 ∧ db = 0)) ∧
    S.tA m - S.tIn m ≤ (1 + ε) * logGain P N1 k m / S.Gam P N1 k m ∧
    S.Omega m (S.tIn m) =
      Real.sqrt (S.bcoef P N1 m (S.tIn m) / S.acoef P N1 k m (S.tIn m)) * S.Theta m (S.tIn m) ∧
    (Window.relTol ε).Mem
      ((N P N1 m / S.sigma (m - 1)) /
        Real.sqrt (S.bcoef P N1 m (S.tIn m) / S.acoef P N1 k m (S.tIn m))) ∧
    (m = 1 → N P N1 m / S.sigma (m - 1) =
      Real.sqrt (S.bcoef P N1 m (S.tIn m) / S.acoef P N1 k m (S.tIn m))) ∧
    IntegrableOn (fun t ↦ |S.ahat P N1 k m t| + |S.bhat m t|) (Icc (S.tA m) (S.tB m)) ∧
    ∫ t in Icc (S.tA m) (S.tB m), (|S.ahat P N1 k m t| + |S.bhat m t|) ≤ W.Cst ∧
    (∀ t ∈ Icc (S.tB m) (S.tA (m + 1)), (S.zeta m t) 0 = 0 ∧ S.Omega m t = 0 ∧ S.bhat m t = 0) ∧
    IntegrableOn (fun t ↦ |S.ahat P N1 k m t|) (Icc (S.tB m) (S.tA (m + 1))) ∧
    ∫ t in Icc (S.tB m) (S.tA (m + 1)), |S.ahat P N1 k m t| ≤ W.Ch ∧
    ∫ t in Icc (S.tB m) (S.tA (m + 1)), |S.ahat P N1 k m t| ≤
      (1 + ε) * Real.sin (S.sTilt P N1 k m) ∧
    IntegrableOn (fun t ↦ |S.ahat P N1 k m t| + |S.bhat m t|) (Ico (S.tA (m + 1)) S.Tstar) ∧
    ∫ t in Ico (S.tA (m + 1)) S.Tstar, (|S.ahat P N1 k m t| + |S.bhat m t|) ≤ ε ∧
    ∫ t in Ico (S.tA (m + 1)) S.Tstar, (|S.ahat P N1 k m t| + |S.bhat m t|) ≤ W.Ctl

/-- The core vorticity at each landing. For `n ≥ 2`, `2 ψ̇ + Σ_{j ≤ n} η_j Ω_j` at `t_b(n)`, with
`η_j` the ramp, is at least `cW σ_{n-1}` and at least `(1/3 - ε) σ_{n-1}`. -/
@[expose] def CoreVorticityLowerBound (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ)
    (k : ℕ → ℕ)
    (S : SkeletonReadout) : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    W.cW * S.sigma (n - 1) ≤
      2 * S.psidot (S.tB n) + ∑ j ∈ Finset.Icc 1 n, S.ramp P N1 k j (S.tB n) * S.Omega j (S.tB n) ∧
    (1 / 3 - ε) * S.sigma (n - 1) ≤
      2 * S.psidot (S.tB n) + ∑ j ∈ Finset.Icc 1 n, S.ramp P N1 k j (S.tB n) * S.Omega j (S.tB n)

/-- The ramp-up of each layer. On `[t_in, t_in + 1/Γ]` the amplitude `Θ` stays negative, `|Θ|` is
at most `e^{1+ε}` times the seed and `|Ω| ≤ (1 + ε)(N_m/σ_{m-1}) |Θ|`. -/
@[expose]
def RampUpBounds (P : DesignParams) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ t ∈ Icc (S.tIn m) (S.tIn m + (S.Gam P N1 k m)⁻¹),
    S.Theta m t < 0 ∧ |S.Theta m t| ≤ Real.exp (1 + ε) * |thetaSeed P N1 k m| ∧
    |S.Omega m t| ≤ (1 + ε) * (N P N1 m / S.sigma (m - 1)) * |S.Theta m t|

/-- The facts of Lemma S about a readout `S`, the thirteen clauses from the loop equations to the
ramp-up. -/
structure ReadoutFacts (W : StageWindows) (P : DesignParams) (ε : ℝ) (N1 : ℝ) (k : ℕ → ℕ)
    (S : SkeletonReadout) : Prop where

  /-- The loop equations. -/
  loop : LoopEquations P N1 k S

  /-- No growth step fails. -/
  nodefault : HitsBeforeHorizon W P N1 k S

  /-- Part (a), the angle `ψ`. -/
  a : StirringAngleSmooth S

  /-- Part (b), the timeline. -/
  b : Timeline W P ε N1 k S

  /-- Part (c), covectors and amplitudes on the windows. -/
  c : CovectorAmplitudeBounds W P ε N1 k S

  /-- Part (d), vorticities and gradient scales. -/
  d : VorticityScaleBounds W P ε N1 S

  /-- Part (e), angles. -/
  e : AngleBounds W P ε N1 k S

  /-- Part (f), flow maps. -/
  f : FlowMapBounds W P N1 k S

  /-- The per-stage landing clauses. -/
  plus : LandingBounds W P ε N1 k S

  /-- Regularity at the junctions and the transversal hit. -/
  junctions : JunctionRegularity P N1 k S

  /-- The coefficient bounds. -/
  H4 : CoefficientBounds W P ε N1 k S

  /-- The core vorticity at each landing. -/
  witness : CoreVorticityLowerBound W P ε N1 k S

  /-- The ramp-up bounds. -/
  ramp : RampUpBounds P ε N1 k S

/-- Lemma S for a given readout map and no-failed-step proposition. For valid windows and an
admissible design compatible with them there is `ε₀ ≤ min(1/4, s*, Ctl)` such that for every
`0 < ε ≤ ε₀` there is a threshold `Nstar` beyond which every `N1` and every admissible `k` satisfy
`nodef` and the readout satisfies `ReadoutFacts`. -/
@[expose] def HoldsFor (readout : StageWindows → DesignParams → ℝ → (ℕ → ℕ) → SkeletonReadout)
    (nodef : StageWindows → DesignParams → ℝ → (ℕ → ℕ) → Prop) : Prop :=
  ∀ W : StageWindows, W.Valid → ∀ P : DesignParams, P.Admissible → P.Compatible W →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ min (min (1 / 4) P.sStar) W.Ctl ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ Nstar : ℝ, ∀ N1 : ℝ, Nstar ≤ N1 → ∀ k : ℕ → ℕ, KAdmissible P k →
          nodef W P N1 k ∧ ReadoutFacts W P ε N1 k (readout W P N1 k)

end StageAnalysis

end AffineCore
