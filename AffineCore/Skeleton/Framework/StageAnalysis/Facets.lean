/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.StageAnalysis
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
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
# Named facts of Lemma S

`ReadoutFacts W P ε N1 k S` bundles everything Lemma S (`AffineCore.StageAnalysis.Statement`) proves
about the skeleton readout `S` of the protocol: the chain of stage times, the windows for covectors,
amplitudes, tilts and gradient scales, the landing and hold conditions, the loop equations and the
smoothness of the readings. Its fields are nested conjunctions, and each fact has a name, so that
Theorem A, the cascade and the assembly can quote `h.zeta_window` or `h.clock_window` instead of a
chain of projections.

Every lemma takes `h : ReadoutFacts W P ε N1 k S` and, where it concerns a stage, an index `j ≥ 1`
(or `m ≥ 2` for the tilt and frame bounds). The stage windows are `Iwin j = [t_in j, T_*)`, `Gwin`
the growth phase `[t_in, t_a]` and `Wwin` the whole stage `[t_in, t_b]`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace AffineCore

open BoussinesqBlowup

namespace StageAnalysis
namespace ReadoutFacts

/-- The blowup time `T_*` of the readout is positive. -/
theorem Tstar_pos {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) : 0 < S.Tstar := h.b.1

/-- The first stage is planted at `t = 1`, when the swap of the base profile is over. -/
theorem tIn_one {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) : S.tIn 1 = 1 := h.b.2.1

/-- Time chain of stage `m`: `t_in < t_a < t_1 < t_b = t_in (m + 1) < T_*`, the rates `Γ_m` and
`Λ_m` are positive, `t_1 = t_a + 1 / Γ_m` and `t_b = t_1 + (1 + 1 / Λ_m) / Γ_m`. -/
theorem times_chain {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) :
    S.tIn m < S.tA m ∧ S.tA m < S.tOne m ∧ S.tOne m < S.tB m ∧ S.tB m = S.tIn (m + 1) ∧
    S.tB m < S.Tstar ∧ 0 < S.Gam P N1 k m ∧ 0 < SkeletonReadout.Lam P N1 k m ∧
    S.tOne m = S.tA m + (S.Gam P N1 k m)⁻¹ ∧
    S.tB m = S.tOne m + (S.Gam P N1 k m)⁻¹ * (1 + (SkeletonReadout.Lam P N1 k m)⁻¹) :=
  h.b.2.2.1 m hm

/-- Growth takes positive time: `t_in m < t_a m`. -/
theorem tIn_lt_tA {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) : S.tIn m < S.tA m :=
  (h.times_chain hm).1
/-- The blend takes positive time: `t_a m < t_1 m`. -/
theorem tA_lt_tOne {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) : S.tA m < S.tOne m :=
  (h.times_chain hm).2.1
/-- The steer takes positive time: `t_1 m < t_b m`. -/
theorem tOne_lt_tB {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) : S.tOne m < S.tB m :=
  (h.times_chain hm).2.2.1
/-- Stages follow each other without gaps: `t_b m = t_in (m + 1)`. -/
theorem tB_eq_tIn_succ {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) : S.tB m = S.tIn (m + 1) :=
  (h.times_chain hm).2.2.2.1
/-- Every stage lands before the blowup time: `t_b m < T_*`. -/
theorem tB_lt_Tstar {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) : S.tB m < S.Tstar :=
  (h.times_chain hm).2.2.2.2.1
/-- The growth rate `Γ_m` of every stage is positive. -/
theorem Gam_pos {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) : 0 < S.Gam P N1 k m :=
  (h.times_chain hm).2.2.2.2.2.1
/-- The steering rate `Λ_m` of every stage is positive. -/
theorem Lam_pos {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) : 0 < SkeletonReadout.Lam P N1 k m :=
  (h.times_chain hm).2.2.2.2.2.2.1
/-- The blend lasts one clock unit: `t_1 m = t_a m + 1 / Γ_m`. -/
theorem tOne_eq {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) :
    S.tOne m = S.tA m + (S.Gam P N1 k m)⁻¹ := (h.times_chain hm).2.2.2.2.2.2.2.1
/-- The steer lasts `(1 + 1 / Λ_m) / Γ_m`: `t_b m = t_1 m + (1 + 1 / Λ_m) / Γ_m`. -/
theorem tB_eq {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) :
    S.tB m = S.tOne m + (S.Gam P N1 k m)⁻¹ * (1 + (SkeletonReadout.Lam P N1 k m)⁻¹) :=
  (h.times_chain hm).2.2.2.2.2.2.2.2

/-- The first growth phase ends at `t_a 1 = 1 + L_1 / Γ_1`, the log gain divided by the rate. -/
theorem tA_one {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) : S.tA 1 = 1 + logGain P N1 k 1 / S.Gam P N1 k 1 := h.b.2.2.2.1
/-- The planting times `t_in m` converge to the blowup time `T_*`. -/
theorem tIn_tendsto {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) : Tendsto S.tIn atTop (𝓝 S.Tstar) := h.b.2.2.2.2.1
/-- Tail of the time chain: `T_* - t_in (j + 1) ≤ C_T / σ_{j-1}`. -/
theorem tail_time {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {j : ℕ} (hj : 1 ≤ j) :
    S.Tstar - S.tIn (j + 1) ≤ W.CT / S.sigma (j - 1) := h.b.2.2.2.2.2.2 j hj

/-- The ramp of stage `j` is complete before growth ends: `t_in j + 1 / Γ_j ≤ t_a j`. -/
theorem ramp_inside_growth {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {j : ℕ} (hj : 1 ≤ j) :
    S.tIn j + (S.Gam P N1 k j)⁻¹ ≤ S.tA j := (h.c j hj).1
/-- Polar form of the covector on the window of stage `j`: `ζ_j = ‖ζ_j‖ unitAt (φ_j)` with tilt
`|φ_j| < π / 2`. -/
theorem zeta_polar {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : t ∈ S.Iwin j) :
    S.zeta j t = ‖S.zeta j t‖ • Mat2.unitAt (S.phi j t) ∧ |S.phi j t| < π / 2 :=
  ⟨((h.c j hj).2 t ht).1, ((h.c j hj).2 t ht).2.1⟩
/-- On the window of stage `j`, the covector length lies in `[zetaLo, zetaHi]`. -/
theorem zeta_window {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : t ∈ S.Iwin j) :
    W.zetaLo ≤ ‖S.zeta j t‖ ∧ ‖S.zeta j t‖ ≤ W.zetaHi :=
  ⟨((h.c j hj).2 t ht).2.2.1, ((h.c j hj).2 t ht).2.2.2.1⟩
/-- On the window of stage `j`, the covector length lies in `[1 - ε, 3 / 2 + ε]`. -/
theorem zeta_window_eps {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : t ∈ S.Iwin j) :
    1 - ε ≤ ‖S.zeta j t‖ ∧ ‖S.zeta j t‖ ≤ 3 / 2 + ε :=
  ⟨((h.c j hj).2 t ht).2.2.2.2.1, ((h.c j hj).2 t ht).2.2.2.2.2.1⟩
/-- On the window of stage `j`, the tilt `φ_j` vanishes when the horizontal component `(ζ_j)₀` of
the covector does. -/
theorem phi_eq_zero_of_zeta_zero {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} (h : ReadoutFacts W P ε N1 k S) (hW : W.Valid) {j : ℕ} (hj : 1 ≤ j)
    {t : ℝ} (ht : t ∈ S.Iwin j) (h0 : (S.zeta j t) 0 = 0) : S.phi j t = 0 := by
  have e := congrArg (fun v : BoussinesqBlowup.R2 ↦ v 0) (h.zeta_polar hj ht).1
  simp only [PiLp.smul_apply, smul_eq_mul, (Mat2.unitAt_coord _).1] at e
  rw [h0] at e
  have hz : 0 < ‖S.zeta j t‖ := hW.zetaLo_pos.trans_le (h.zeta_window hj ht).1
  have hsin : Real.sin (S.phi j t) = 0 := by nlinarith
  have hlt := (h.zeta_polar hj ht).2
  rw [abs_lt] at hlt
  exact (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos])
    (by linarith [Real.pi_pos])).1 hsin
/-- The first layer's covector keeps unit length on its window. -/
theorem zeta_one_unit {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {t : ℝ} (ht : t ∈ S.Iwin 1) : ‖S.zeta 1 t‖ = 1 :=
  ((h.c 1 le_rfl).2 t ht).2.2.2.2.2.2.1 rfl
/-- On the window of stage `j`, the temperature amplitude `Θ_j` is negative. -/
theorem theta_neg {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : t ∈ S.Iwin j) :
    S.Theta j t < 0 := ((h.c j hj).2 t ht).2.2.2.2.2.2.2.2.2.1
/-- Size of the temperature amplitude on the window of stage `j`:
`|Θ_j| ≤ exp (G_hi + ε) N_j^(-7/8)` and `|Θ_j| ≤ thetaStar`, the target scale with constant
`C_Θ`. -/
theorem theta_bound {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : t ∈ S.Iwin j) :
    |S.Theta j t| ≤ Real.exp (W.Ghi + ε) * N P N1 j ^ (-(7 / 8 : ℝ)) ∧
    |S.Theta j t| ≤ thetaStar P N1 W.CTheta j :=
  ⟨((h.c j hj).2 t ht).2.2.2.2.2.2.2.2.2.2.1, ((h.c j hj).2 t ht).2.2.2.2.2.2.2.2.2.2.2.1⟩
/-- Once its ramp is complete, a layer is fully switched on: `ramp_j t = 1` for
`t ≥ t_in j + 1 / Γ_j` in its window. -/
theorem ramp_eq_one {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : t ∈ S.Iwin j)
    (hr : S.tIn j + (S.Gam P N1 k j)⁻¹ ≤ t) : S.ramp P N1 k j t = 1 :=
  ((h.c j hj).2 t ht).2.2.2.2.2.2.2.2.2.2.2.2.1 hr

/-- Landing: the vorticity amplitude of layer `n` vanishes at `t_b n`. -/
theorem landing_zero {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {n : ℕ} (hn : 1 ≤ n) : S.Omega n (S.tB n) = 0 :=
  (h.d.1 n hn).1
/-- Between landing and the next growth end, a layer is still: `Ω_n = 0` and the horizontal
component of `ζ_n` is zero on `[t_b n, t_a (n + 1)]`. -/
theorem hold_zero {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht : t ∈ Icc (S.tB n) (S.tA (n + 1))) : S.Omega n t = 0 ∧ (S.zeta n t) 0 = 0 :=
  (h.d.1 n hn).2 t ht
/-- After landing the vorticity amplitude of layer `j` stays in `[-ε σ_j, C_W σ_j]`. -/
theorem shear_after_birth {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {j : ℕ} (hj : 1 ≤ j) {t : ℝ}
    (ht : t ∈ Ico (S.tB j) S.Tstar) : -(ε * S.sigma j) ≤ S.Omega j t ∧
    S.Omega j t ≤ W.CW * S.sigma j :=
  (h.d.2.1 j hj).2.2.2.2 t ht
/-- Clock window: `c_Σ N_j^β ≤ σ_j² ≤ C_Σ N_j^β`, so the gradient scale grows like `N_j^(1/16)`. -/
theorem clock_window {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {j : ℕ} (hj : 1 ≤ j) :
    W.cSig * N P N1 j ^ beta ≤ S.sigma j ^ 2 ∧ S.sigma j ^ 2 ≤ W.CSig * N P N1 j ^ beta :=
  ⟨(h.d.2.2.2.1 j hj).1, (h.d.2.2.2.1 j hj).2.1⟩
/-- After landing the gradient amplitude of layer `j` is within a factor `1 ± ε` of `σ_j²`. -/
theorem A_over_sigma_sq {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {j : ℕ} (hj : 1 ≤ j) {t : ℝ}
    (ht : t ∈ Ico (S.tB j) S.Tstar) :
    (1 - ε) * S.sigma j ^ 2 ≤ S.Aamp P N1 j t ∧ S.Aamp P N1 j t ≤ (1 + ε) * S.sigma j ^ 2 :=
  (h.d.2.2.2.1 j hj).2.2.2.2.1 t ht
/-- Gradient scales separate: `σ_j ≥ ε⁻¹ σ_{j-1}` and `σ_j ≥ σ_{j-1}³`. -/
theorem sigma_separation {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {j : ℕ} (hj : 1 ≤ j) :
    ε⁻¹ * S.sigma (j - 1) ≤ S.sigma j ∧ S.sigma (j - 1) ^ 3 ≤ S.sigma j :=
  (h.d.2.2.2.1 j hj).2.2.2.2.2
/-- The gradient scale of stage zero is the base value `σ_0` of the design. -/
theorem sigma_zero {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) : S.sigma 0 = P.sigma0 := h.d.2.2.2.2.1
/-- Every gradient scale `σ_j` is positive. -/
theorem sigma_pos {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) (j : ℕ) : 0 < S.sigma j := h.d.2.2.2.2.2 j

/-- On the window of the first layer, its tilt relative to the base is exactly `s_*`. -/
theorem theta01 {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {t : ℝ} (ht : t ∈ S.Iwin 1) : S.thetaPair 0 1 t = P.sStar :=
  h.e.1 t ht
/-- For `l ≥ 2`, the tilt of layer `l` against layer `l - 1` lies between `c_ϑ s_l` and `C_ϑ s_l`,
with `s_l` the planting tilt of the stage. -/
theorem vartheta_window {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {l : ℕ} (hl : 2 ≤ l) {t : ℝ} (ht : t ∈ S.Iwin l) :
    W.cvth * S.sTilt P N1 k l ≤ S.vartheta l t ∧ S.vartheta l t ≤ W.Cvth * S.sTilt P N1 k l :=
  ⟨(h.e.2.1 l hl t ht).1, (h.e.2.1 l hl t ht).2.1⟩
/-- The stirring rate is bounded: `|ψ'| ≤ C_ψ` on `[0, T_*)`. -/
theorem psidot_bound {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {t : ℝ} (ht : t ∈ Ico 0 S.Tstar) : |S.psidot t| ≤ P.Cpsi :=
  h.e.2.2.2.2.2.2.2.2.2.1 t ht

/-- `Minv j` is the two-sided inverse of the flow map `M j` on the window of stage `j`. -/
theorem minv_inverse {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : t ∈ S.Iwin j) :
    (S.M j t).comp (S.Minv j t) = ContinuousLinearMap.id ℝ R2 ∧
    (S.Minv j t).comp (S.M j t) = ContinuousLinearMap.id ℝ R2 :=
  ⟨(h.f.1 j hj t ht).1, (h.f.1 j hj t ht).2.1⟩
/-- For `m ≥ 2`, the flow map and its inverse are bounded by `C_K / s_m` on the window of stage
`m`. -/
theorem frame_bound {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : t ∈ S.Iwin m) :
    ‖S.M m t‖ ≤ W.CK / S.sTilt P N1 k m ∧ ‖S.Minv m t‖ ≤ W.CK / S.sTilt P N1 k m :=
  ⟨((h.f.2.2 m hm).2.2 t ht).1, ((h.f.2.2 m hm).2.2 t ht).2.1⟩
/-- For `m ≥ 2`, the frame bound sits between the scales: `C_K / s_m ≤ σ_{m-1} ≤ Π_m`. -/
theorem CK_le_sigma {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 2 ≤ m) :
    W.CK / S.sTilt P N1 k m ≤ S.sigma (m - 1) ∧ S.sigma (m - 1) ≤ gaugePi P N1 m :=
  ⟨(h.f.2.2 m hm).1, (h.f.2.2 m hm).2.1⟩

/-- During stage `m`, the vorticity amplitude is bounded by `Ĉ_Ω N_m (-Θ_m) / σ_{m-1}`. -/
theorem omega_top {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t ∈ S.Wwin m) :
    |S.Omega m t| ≤ W.COmHat * N P N1 m * S.Pamp m t / S.sigma (m - 1) := (h.plus m hm).2.2.1 t ht
/-- The kick strength of stage `m` lies in `[0, λ_max]`. -/
theorem lam_range {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) : S.lam m ∈ Icc 0 (S.lamMax P N1 k m) :=
  (h.plus m hm).2.2.2.2.1

/-- During growth both coefficients `a_m` and `b_m` of the newest layer are positive. -/
theorem growth_ab_pos {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t ∈ S.Gwin m) :
    0 < S.acoef P N1 k m t ∧ 0 < S.bcoef P N1 m t :=
  ⟨((h.H4 m hm).1 t ht).1, ((h.H4 m hm).1 t ht).2.1⟩
/-- During growth the rate `Γ_m` is within relative tolerance `ε` of `sqrt (a_m b_m)`. -/
theorem gamma_window {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t ∈ S.Gwin m) :
    (Window.relTol ε).MemScaled (S.Gam P N1 k m)
      (Real.sqrt (S.acoef P N1 k m t * S.bcoef P N1 m t)) :=
  ((h.H4 m hm).1 t ht).2.2.1
/-- During growth the ratio of `N_m / σ_{m-1}` to the eigen-slope `sqrt (b_m / a_m)` is within
relative tolerance `ε` of one. -/
theorem eigen_ratio_window_t {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : t ∈ S.Gwin m) :
    (Window.relTol ε).Mem ((N P N1 m / S.sigma (m - 1)) /
      Real.sqrt (S.bcoef P N1 m t / S.acoef P N1 k m t)) :=
  ((h.H4 m hm).1 t ht).2.2.2.2.1
/-- Growth lasts at most `(1 + ε) L_m / Γ_m`. -/
theorem Ig_le {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) :
    S.tA m - S.tIn m ≤ (1 + ε) * logGain P N1 k m / S.Gam P N1 k m := (h.H4 m hm).2.1
/-- The layer is planted on the growing eigen-direction: `Ω_m = sqrt (b_m / a_m) Θ_m` at
`t_in m`. -/
theorem eigen_datum {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) :
    S.Omega m (S.tIn m) =
      Real.sqrt (S.bcoef P N1 m (S.tIn m) / S.acoef P N1 k m (S.tIn m)) * S.Theta m (S.tIn m) :=
  (h.H4 m hm).2.2.1
/-- The normalised coefficients are integrable over blend and steer with
`∫_{t_a}^{t_b} (|â_m| + |b̂_m|) ≤ C_st`. -/
theorem steer_le_Cst {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) :
    ∫ t in Icc (S.tA m) (S.tB m), (|S.ahat P N1 k m t| + |S.bhat m t|) ≤ W.Cst :=
      (h.H4 m hm).2.2.2.2.2.2.1
/-- During the hold `[t_b m, t_a (m + 1)]` the layer is horizontal and still: `ζ_m 0 = 0`, `Ω_m = 0`
and `b̂_m = 0`. -/
theorem hold_facts {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : t ∈ Icc (S.tB m) (S.tA (m + 1))) : (S.zeta m t) 0 = 0 ∧ S.Omega m t = 0 ∧
    S.bhat m t = 0 :=
  (h.H4 m hm).2.2.2.2.2.2.2.1 t ht
/-- Over the hold, `∫ |â_m| ≤ C_h`. -/
theorem hold_le_Ch {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) :
    ∫ t in Icc (S.tB m) (S.tA (m + 1)), |S.ahat P N1 k m t| ≤ W.Ch :=
      (h.H4 m hm).2.2.2.2.2.2.2.2.2.1
/-- `|â_m| + |b̂_m|` is integrable on the tail `[t_a (m + 1), T_*)`. -/
theorem tail_integrable {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) :
    IntegrableOn (fun t ↦ |S.ahat P N1 k m t| + |S.bhat m t|) (Ico (S.tA (m + 1)) S.Tstar) :=
      (h.H4 m hm).2.2.2.2.2.2.2.2.2.2.2.1
/-- Over the tail `[t_a (m + 1), T_*)`, `∫ (|â_m| + |b̂_m|) ≤ C_tl`. -/
theorem tail_le_Ctl {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) :
    ∫ t in Ico (S.tA (m + 1)) S.Tstar, (|S.ahat P N1 k m t| + |S.bhat m t|) ≤ W.Ctl :=
      (h.H4 m hm).2.2.2.2.2.2.2.2.2.2.2.2.2

/-- The strain and gradient below stage `m` are smooth on `(0, T_*)`. -/
theorem background_smooth {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) :
    ContDiffOn ℝ ∞ (fun t ↦ S.Dbelow P N1 k m t) (Ioo 0 S.Tstar) ∧
    ContDiffOn ℝ ∞ (fun t ↦ S.Gbelow P N1 k m t) (Ioo 0 S.Tstar) := h.junctions.2.2.1 m hm

/-- During the ramp of stage `m`, `Θ_m < 0`, `|Θ_m| ≤ e^(1 + ε) |Θ_seed|` and
`|Ω_m| ≤ (1 + ε) (N_m / σ_{m-1}) |Θ_m|`. -/
theorem ramp_bounds {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : t ∈ Icc (S.tIn m) (S.tIn m + (S.Gam P N1 k m)⁻¹)) :
    S.Theta m t < 0 ∧ |S.Theta m t| ≤ Real.exp (1 + ε) * |thetaSeed P N1 k m| ∧
    |S.Omega m t| ≤ (1 + ε) * (N P N1 m / S.sigma (m - 1)) * |S.Theta m t| := h.ramp m hm t ht

/-- No stirring before the first blend ends: `ψ = 0` on `[0, t_1 1]`. -/
theorem psi_zero_early {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {t : ℝ} (ht : t ∈ Icc 0 (S.tOne 1)) :
      S.psi t = 0 := h.a.2.2.2 t ht
/-- Between the first landing and the second blend end the stirring angle is exactly `s_*`. -/
theorem psi_eq_sStar {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {t : ℝ} (ht : t ∈ Icc (S.tB 1) (S.tOne 2)) :
        S.psi t = P.sStar :=
  h.e.2.2.2.2.2.2.2.2.1 t ht
/-- Frame law on the window of stage `j`: `M_j' = Dbelow M_j`. -/
theorem frame_law {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : t ∈ S.Iwin j) :
    HasDerivWithinAt (S.M j) ((S.Dbelow P N1 k j t).comp (S.M j t)) (S.Iwin j) t :=
  ((h.loop.1 j hj).2.1 t ht).1
/-- The covector is the inverse transpose image of its planting direction: `ζ_j = Minv_jᵀ p_j`. -/
theorem zeta_eq {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : t ∈ S.Iwin j) :
    S.zeta j t = Mat2.transpose (S.Minv j t) (S.p j) := ((h.loop.1 j hj).2.1 t ht).2.1
/-- Amplitude laws on the window of stage `j`: `Θ_j' = a_j Ω_j` and `Ω_j' = b_j Θ_j`. -/
theorem amplitude_law {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {j : ℕ} (hj : 1 ≤ j) {t : ℝ} (ht : t ∈ S.Iwin j) :
    HasDerivWithinAt (S.Theta j) (S.acoef P N1 k j t * S.Omega j t) (S.Iwin j) t ∧
    HasDerivWithinAt (S.Omega j) (S.bcoef P N1 j t * S.Theta j t) (S.Iwin j) t :=
  ⟨((h.loop.1 j hj).2.1 t ht).2.2.1, ((h.loop.1 j hj).2.1 t ht).2.2.2⟩


/-- The covector `ζ_j` is smooth on the window of stage `j`. -/
theorem zeta_smooth {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {j : ℕ} (hj : 1 ≤ j) : ContDiffOn ℝ ∞ (S.zeta j) (S.Iwin j) :=
  (h.junctions.1 j hj).2.2.1
/-- The tilt `φ_j` is smooth on the window of stage `j`. -/
theorem phi_smooth {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {j : ℕ} (hj : 1 ≤ j) : ContDiffOn ℝ ∞ (S.phi j) (S.Iwin j) :=
  (h.junctions.1 j hj).2.2.2.1
/-- `Θ_j` is smooth on the window of stage `j`. -/
theorem Theta_smooth {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {j : ℕ} (hj : 1 ≤ j) : ContDiffOn ℝ ∞ (S.Theta j) (S.Iwin j) :=
  (h.junctions.1 j hj).2.2.2.2.1
/-- `Ω_j` is smooth on the window of stage `j`. -/
theorem Omega_smooth {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {j : ℕ} (hj : 1 ≤ j) : ContDiffOn ℝ ∞ (S.Omega j) (S.Iwin j) :=
  (h.junctions.1 j hj).2.2.2.2.2
/-- The first layer's flow map and its inverse have norm one on its window. -/
theorem frame_one_norm {W : StageWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout}
    (h : ReadoutFacts W P ε N1 k S) {t : ℝ} (ht : t ∈ S.Iwin 1) : ‖S.M 1 t‖ = 1 ∧
        ‖S.Minv 1 t‖ = 1 :=
  h.f.2.1 t ht

end ReadoutFacts
end StageAnalysis
end AffineCore
