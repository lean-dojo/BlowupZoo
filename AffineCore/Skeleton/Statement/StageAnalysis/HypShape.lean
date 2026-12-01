/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Readout
public import AffineCore.Design.Statement.Windows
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
# The shape of the induction hypothesis (H)

We define the hypothesis (H) of the stage induction of Lemma S with its constants left abstract.
`HypConsts` lists the edges and rates that (H) uses, and `HypH C P N1 k S m` says what is known
about the readout `S` at the planting time of stage `m ≥ 2`: the timeline and frames of the earlier
stages, the landing values of stage `m - 1`, the anchors of every earlier landing and how far the
older layers have drifted since. The constants are filled from the letters by `hypH` in
`AffineCore.Skeleton.Statement.StageAnalysis.Hypothesis`.
-/

public section

noncomputable section

open Set MeasureTheory

namespace AffineCore
namespace StageAnalysis

/-- The constants of hypothesis (H): bands for the covector length, the angle `ψ`, the landing
values and the gradient scales, together with rate functions that bound the drift of older layers
in terms of the scales `σ` and the stage tilts. -/
structure HypConsts where

  /-- Bound `CK / s_j` on the norms of the later flow maps. -/
  CK : ℝ

  /-- Floor for the vertical component of every earlier covector. -/
  zeta2Floor : ℝ

  /-- Lower edge for the covector lengths at planting. -/
  lenLo : ℝ

  /-- Upper edge for the covector lengths at planting. -/
  lenHi : ℝ

  /-- Bound on `|ψ|` at planting. -/
  psiMax : ℝ

  /-- Relative tolerance of `ψ` around `s*` at planting. -/
  psiTol : ℝ

  /-- Separation factor of consecutive gradient scales, `σ_{j-1} ≤ sigmaSep σ_j`. -/
  sigmaSep : ℝ

  /-- Stage length letter, each later stage lasts at most `lenStage / σ_{n-2}`. -/
  lenStage : ℝ

  /-- Lower edge of `log |ζ|` at a landing. -/
  rhoLandLo : ℝ

  /-- Upper edge of `log |ζ|` at a landing. -/
  rhoLandHi : ℝ

  /-- Lower factor of the landed amplitude against `N^{-7/8}`. -/
  gainLo : ℝ

  /-- Upper factor of the landed amplitude against `N^{-7/8}`. -/
  gainHi : ℝ

  /-- Lower factor of `σ_j²` against `N_j^β`. -/
  clockLo : ℝ

  /-- Upper factor of `σ_j²` against `N_j^β`. -/
  clockHi : ℝ

  /-- Relative tolerance of the landed gradient below `σ_j²`. -/
  aTolLand : ℝ

  /-- Lower factor of the landed relative tilt against the stage tilt. -/
  varthetaLandLo : ℝ

  /-- Relative tolerance of the relative tilt above the stage tilt. -/
  varthetaUpTol : ℝ

  /-- Log-rate constant of the relative tilt from the scale of the layer below. -/
  c1 : ℝ

  /-- Log-rate constant of the relative tilt from the scale two layers below. -/
  c2 : ℝ

  /-- Lower factor of the vorticity of a layer at the next landing, against `σ_j`. -/
  OmegaLandLo : ℝ

  /-- Upper factor of the vorticity of a layer at the next landing, against `σ_j`. -/
  OmegaLandHi : ℝ

  /-- Rate bound for the growth of the vorticity of an older layer. -/
  omegaRate : (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ

  /-- Rate bound for the growth of `log |ζ|` of an older layer. -/
  rhoRate : (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ

  /-- Rate bound for the change of `log` of the amplitude of an older layer. -/
  logPRate : (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ

  /-- Rate bound for the change of the layer gradient of an older layer against `σ_j²`. -/
  aRate : (ℕ → ℝ) → (ℕ → ℝ) → ℕ → ℝ

  /-- Bound on the polar angle of a layer after the next landing, against the next tilt. -/
  phiPast : ℝ

  /-- Bound on the vorticity of a layer between its landing and the next, against `σ_j`. -/
  OmegaPast : ℝ

  /-- Tolerance of the shear mass of the layer below during the steer. -/
  shearMassTol : ℝ

/-- Hypothesis (H) at the planting time `t_in(m)` of stage `m ≥ 2`, with constants `C`. The earlier
stages have their timeline, positive scales and frames, stage `m - 1` has landed with `ζ₀ = 0`,
`φ = 0`, `Ω = 0` and its `log |ζ|`, amplitude and gradient in the landing bands, every earlier
landing is anchored in those bands, and since its landing each older layer has drifted at most at
the rates of `C`. -/
structure HypH (C : HypConsts) (P : DesignParams) (N1 : ℝ) (k : ℕ → ℕ) (S : SkeletonReadout)
    (m : ℕ) : Prop where

  /-- The stage index is at least two. -/
  two_le : 2 ≤ m

  /-- The earlier stages have ordered times, each ending where the next starts. -/
  times : ∀ n, 1 ≤ n → n < m → S.tIn n < S.tA n ∧ S.tA n < S.tOne n ∧ S.tOne n < S.tB n ∧
    S.tB n = S.tIn (n + 1)

  /-- The first stage starts at `t = 1`. -/
  tIn_one : S.tIn 1 = 1

  /-- The earlier gradient scales are positive. -/
  sigma_pos : ∀ n, n < m → 0 < S.sigma n

  /-- The base scale is `σ₀ = √A₀`. -/
  sigma_zero : S.sigma 0 = P.sigma0

  /-- The earlier flow maps have determinant one at planting. -/
  det_one : ∀ j, 1 ≤ j → j < m → Mat2.det (S.M j (S.tIn m)) = 1

  /-- `Minv j` inverts `M j` at planting. -/
  inv_frame : ∀ j, 1 ≤ j → j < m →
    (S.M j (S.tIn m)).comp (S.Minv j (S.tIn m)) = ContinuousLinearMap.id ℝ _ ∧
    (S.Minv j (S.tIn m)).comp (S.M j (S.tIn m)) = ContinuousLinearMap.id ℝ _

  /-- The earlier flow maps and inverses are bounded by `1` for the first layer and `CK / s_j`. -/
  norm_frame : ∀ j, 1 ≤ j → j < m →
    ‖S.M j (S.tIn m)‖ ≤ (if j ≤ 1 then 1 else C.CK / S.sTilt P N1 k j) ∧
    ‖S.Minv j (S.tIn m)‖ ≤ (if j ≤ 1 then 1 else C.CK / S.sTilt P N1 k j)

  /-- The earlier covectors keep a vertical component above the floor. -/
  zeta2_floor : ∀ j, 1 ≤ j → j < m → C.zeta2Floor ≤ (S.zeta j (S.tIn m)) 1

  /-- The earlier covector lengths lie in `[lenLo, lenHi]`. -/
  zeta_len : ∀ j, 1 ≤ j → j < m → C.lenLo ≤ ‖S.zeta j (S.tIn m)‖ ∧ ‖S.zeta j (S.tIn m)‖ ≤ C.lenHi

  /-- The earlier amplitudes `-Θ_j` are positive at planting. -/
  P_pos : ∀ j, 1 ≤ j → j < m → 0 < S.Pamp j (S.tIn m)

  /-- `|ψ| ≤ psiMax` at planting. -/
  psi_abs : |S.psi (S.tIn m)| ≤ C.psiMax

  /-- `ψ` lies within the relative tolerance `psiTol` of `s*` at planting. -/
  psi_window : (1 - C.psiTol) * P.sStar ≤ S.psi (S.tIn m) ∧
    S.psi (S.tIn m) ≤ (1 + C.psiTol) * P.sStar

  /-- Every earlier growth lasted at least its ramp time `1/Γ_n`. -/
  ramp_done : ∀ n, 1 ≤ n → n < m → 0 < S.Gam P N1 k n ∧ S.tIn n + (S.Gam P N1 k n)⁻¹ ≤ S.tA n

  /-- Every earlier stage `n ≥ 2` lasted at most `lenStage / σ_{n-2}`. -/
  stage_len : ∀ n, 2 ≤ n → n < m → S.tB n - S.tIn n ≤ C.lenStage / S.sigma (n - 2)

  /-- The layer below has landed with a vertical covector. -/
  land_zeta1 : (S.zeta (m - 1) (S.tIn m)) 0 = 0

  /-- The layer below has landed with polar angle zero. -/
  land_phi : S.phi (m - 1) (S.tIn m) = 0

  /-- The layer below has landed with no vorticity. -/
  land_Omega : S.Omega (m - 1) (S.tIn m) = 0

  /-- `log |ζ|` of the layer below lies in the landing band. -/
  land_rho : C.rhoLandLo ≤ S.rho (m - 1) (S.tIn m) ∧ S.rho (m - 1) (S.tIn m) ≤ C.rhoLandHi

  /-- The amplitude of the layer below lies in the landing band against `N^{-7/8}`. -/
  land_gain : C.gainLo * (N P N1 (m - 1)) ^ (-(7 : ℝ) / 8) ≤ S.Pamp (m - 1) (S.tIn m) ∧
    S.Pamp (m - 1) (S.tIn m) ≤ C.gainHi * (N P N1 (m - 1)) ^ (-(7 : ℝ) / 8)

  /-- Every earlier `σ_j²` is of order `N_j^β` within `[clockLo, clockHi]`. -/
  clock_all : ∀ j, 1 ≤ j → j ≤ m - 1 → C.clockLo * (N P N1 j) ^ beta ≤ S.sigma j ^ 2 ∧
    S.sigma j ^ 2 ≤ C.clockHi * (N P N1 j) ^ beta

  /-- Consecutive scales separate, `σ_{j-1} ≤ sigmaSep σ_j` and `σ_{j-1}³ ≤ σ_j`. -/
  clock_sep : ∀ j, 1 ≤ j → j ≤ m - 1 → S.sigma (j - 1) ≤ C.sigmaSep * S.sigma j ∧
    S.sigma (j - 1) ^ 3 ≤ S.sigma j

  /-- The gradient of the layer below lies between `(1 - aTolLand) σ²` and `σ²`. -/
  land_Aratio : 1 - C.aTolLand ≤ S.Aamp P N1 (m - 1) (S.tIn m) / S.sigma (m - 1) ^ 2 ∧
    S.Aamp P N1 (m - 1) (S.tIn m) / S.sigma (m - 1) ^ 2 ≤ 1

  /-- Every earlier landing has `log |ζ|` in the landing band. -/
  rho_anchor : ∀ j, 1 ≤ j → j ≤ m - 1 → C.rhoLandLo ≤ S.rho j (S.tB j) ∧
    S.rho j (S.tB j) ≤ C.rhoLandHi

  /-- Every earlier landing has its amplitude in the landing band. -/
  gain_anchor : ∀ j, 1 ≤ j → j ≤ m - 1 →
    C.gainLo * (N P N1 j) ^ (-(7 : ℝ) / 8) ≤ S.Pamp j (S.tB j) ∧ S.Pamp j (S.tB j) ≤
      C.gainHi * (N P N1 j) ^ (-(7 : ℝ) / 8)

  /-- Every earlier landing has its gradient between `(1 - aTolLand) σ_j²` and `σ_j²`. -/
  A_anchor : ∀ j, 1 ≤ j → j ≤ m - 1 → 1 - C.aTolLand ≤ S.Aamp P N1 j (S.tB j) / S.sigma j ^ 2 ∧
    S.Aamp P N1 j (S.tB j) / S.sigma j ^ 2 ≤ 1

  /-- Every earlier landing has its relative tilt above `varthetaLandLo s_j`. -/
  vartheta_anchor : ∀ j, 2 ≤ j → j ≤ m - 1 → C.varthetaLandLo * S.sTilt P N1 k j ≤
    S.vartheta j (S.tB j)

  /-- The earlier relative tilts stay below `(1 + varthetaUpTol) s_j`. -/
  vartheta_upper : ∀ j, 2 ≤ j → j ≤ m - 1 → ∀ t ∈ Icc (S.tIn j) (S.tIn m),
    S.vartheta j t ≤ (1 + C.varthetaUpTol) * S.sTilt P N1 k j

  /-- The earlier relative tilts decrease after their landing. -/
  vartheta_antitone : ∀ j, 2 ≤ j → j ≤ m - 1 → AntitoneOn (S.vartheta j) (Icc (S.tB j) (S.tIn m))

  /-- The earlier relative tilts decrease at most at an exponential rate set by `c1` and `c2`. -/
  vartheta_lograte : ∀ j, 2 ≤ j → j ≤ m - 1 → ∀ t t', S.tB j ≤ t → t ≤ t' → t' ≤ S.tIn m →
    S.vartheta j t ≤ S.vartheta j t' * Real.exp
      ((C.c1 * S.sigma (j - 1) * S.sTilt P N1 k j +
        (if 3 ≤ j then C.c2 * S.sTilt P N1 k (j - 1) * S.sigma (j - 2) else 0))
        * (t' - t))

  /-- The first layer stays tilted by exactly `s*` from the base. -/
  vartheta_one : ∀ t ∈ Icc (S.tIn 1) (S.tIn m), S.vartheta 1 t = P.sStar

  /-- At the next landing the vorticity of each older layer lies in the landing band. -/
  Omega_anchor : ∀ j, 1 ≤ j → j ≤ m - 2 → C.OmegaLandLo * S.sigma j ≤ S.Omega j (S.tB (j + 1)) ∧
    S.Omega j (S.tB (j + 1)) ≤ C.OmegaLandHi * S.sigma j

  /-- The vorticity of each older layer increases after the next landing. -/
  Omega_monotone : ∀ j, 1 ≤ j → j ≤ m - 2 → MonotoneOn (S.Omega j) (Icc (S.tB (j + 1)) (S.tIn m))

  /-- The vorticity of each older layer grows at most at `omegaRate`. -/
  Omega_incr : ∀ j, 1 ≤ j → j ≤ m - 2 → ∀ t ∈ Icc (S.tB (j + 1)) (S.tIn m),
    S.Omega j t - S.Omega j (S.tB (j + 1)) ≤ C.omegaRate S.sigma (S.sTilt P N1 k) j *
      (t - S.tB (j + 1))

  /-- `log |ζ|` of each older layer increases after its landing. -/
  rho_monotone : ∀ j, 1 ≤ j → j ≤ m - 2 → MonotoneOn (S.rho j) (Icc (S.tB j) (S.tIn m))

  /-- `log |ζ|` of each older layer grows at most at `rhoRate`. -/
  rho_incr : ∀ j, 1 ≤ j → j ≤ m - 2 → ∀ t ∈ Icc (S.tB j) (S.tIn m),
    S.rho j t - S.rho j (S.tB j) ≤ C.rhoRate S.sigma (S.sTilt P N1 k) j * (t - S.tB j)

  /-- The amplitude of each older layer stays positive. -/
  P_pos_after : ∀ j, 1 ≤ j → j ≤ m - 2 → ∀ t ∈ Icc (S.tB j) (S.tIn m), 0 < S.Pamp j t

  /-- The log of the amplitude of each older layer changes at most at `logPRate`. -/
  logP : ∀ j, 1 ≤ j → j ≤ m - 2 → ∀ t ∈ Icc (S.tB j) (S.tIn m),
    |Real.log (S.Pamp j t / S.Pamp j (S.tB j))| ≤
        C.logPRate S.sigma (S.sTilt P N1 k) j * (t - S.tB j)

  /-- The gradient ratio of each older layer changes at most at `aRate`. -/
  Aratio_old : ∀ j, 1 ≤ j → j ≤ m - 2 → ∀ t ∈ Icc (S.tB j) (S.tIn m),
    |S.Aamp P N1 j t / S.sigma j ^ 2 - S.Aamp P N1 j (S.tB j) / S.sigma j ^ 2| ≤
      C.aRate S.sigma (S.sTilt P N1 k) j * (t - S.tB j)

  /-- After the next landing each older layer has polar angle at most `phiPast s_{j+1}`. -/
  past_phi : ∀ j, 1 ≤ j → j ≤ m - 2 → ∀ t ∈ Icc (S.tB (j + 1)) (S.tIn m),
    |S.phi j t| ≤ C.phiPast * S.sTilt P N1 k (j + 1)

  /-- Between its landing and the next, each older layer has vorticity at most `OmegaPast σ_j`. -/
  past_Omega : ∀ j, 1 ≤ j → j ≤ m - 2 → ∀ t ∈ Icc (S.tB j) (S.tB (j + 1)),
    |S.Omega j t| ≤ C.OmegaPast * S.sigma j

  /-- The first covector keeps length one. -/
  rigid_base : ∀ t ∈ Icc (S.tIn 1) (S.tIn m), ‖S.zeta 1 t‖ = 1

  /-- The vorticity of the layer below, times `sin s_j`, integrates to at most `1/2 + shearMassTol`
  over the steer and to at most `shearMassTol` over growth and blend. -/
  shear_mass : ∀ j, 2 ≤ j → j ≤ m - 1 →
    IntervalIntegrable (fun u ↦ |S.Omega (j - 1) u|) volume (S.tIn j) (S.tB j) ∧
      (∫ u in (S.tOne j)..(S.tB j), |S.Omega (j - 1) u|) * Real.sin (S.sTilt P N1 k j) ≤
        1 / 2 + C.shearMassTol ∧
      (∫ u in (S.tIn j)..(S.tOne j), |S.Omega (j - 1) u|) * Real.sin (S.sTilt P N1 k j) ≤
        C.shearMassTol

end StageAnalysis
end AffineCore
