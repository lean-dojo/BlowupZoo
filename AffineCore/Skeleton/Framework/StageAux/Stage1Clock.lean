/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.Protocol.Readings
public import AffineCore.Framework.ODE.Stage1Basics
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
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
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Monotonicity.Lemmas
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The clock of the first stage

After the first stage lands, its layer is flat with covector `e 1`, so the gradient below the next
layer is `-A0 unitAt (-s) - N Pamp e 1` (`Gbelow_two_eq_of_landing`). Its length is sandwiched
between `Aamp = N Pamp` and `Aamp + A0` (`norm_Gbelow_two_sandwich`), which gives the clock clause
of the first stage: the scale `sigma 1^2` lies in `[cSig, CSig] N1^β` and the base amplitude is a
small part of it (`clockClause_of_sandwich`). The rest is the arithmetic of the sandwich and of the
log gain windows.
-/

public section

noncomputable section

open Set
open BoussinesqBlowup

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace Stage1Clock

/-- `‖e 1‖ = 1`. -/
private theorem norm_e_one : ‖(e 1 : R2)‖ = 1 := by
  have h2 : ‖(e 1 : R2)‖ ^ 2 = 1 := by
    rw [normSq_coord, Mat2.e_apply, Mat2.e_apply]
    simp
  have h0 : 0 ≤ ‖(e 1 : R2)‖ := norm_nonneg _
  nlinarith [h2, h0]

/-- With a full ramp, the gradient below layer `2` is `-A0 unitAt (-psi) + (Theta N) zeta`. -/
private theorem Gbelow_two_eq (eta : ℝ → ℝ) (P : Planting 1) (t : ℝ) (x : StageState 1)
    (hramp : Readings.ramp eta P t 0 = 1) :
    Readings.Gbelow eta P t x 2 =
      -(P.A0 • Mat2.unitAt (-x.psi)) + (x.Theta 0 * P.Nlay 0) • Readings.zeta P x 0 := by
  unfold Readings.Gbelow
  rw [Readings.baseDir_eq, Fin.sum_univ_one]
  have h01 : ((0 : Fin 1).val + 1 < 2) := by decide
  rw [ite_eq_left h01, hramp, one_mul]

/-- At a landed state with covector `e 1` and angle `s`, the gradient below layer `2` is
`-A0 unitAt (-s) - (N Pamp) e 1`. -/
private theorem Gbelow_two_eq_of_landing (eta : ℝ → ℝ) (P : Planting 1) (t : ℝ) (x : StageState 1)
    (s : ℝ)
    (hramp : Readings.ramp eta P t 0 = 1) (hzeta : Readings.zeta P x 0 = e 1) (hpsi : x.psi = s) :
    Readings.Gbelow eta P t x 2 =
      -(P.A0 • Mat2.unitAt (-s)) - (P.Nlay 0 * Readings.Pamp x 0) • (e 1 : R2) := by
  rw [Gbelow_two_eq eta P t x hramp, hzeta, hpsi, Readings.Pamp]
  have h : P.Nlay 0 * -(x.Theta 0) = -(x.Theta 0 * P.Nlay 0) := by ring
  rw [h, neg_smul, sub_neg_eq_add]

/-- At a landed state, `‖Gbelow 2‖ = ‖A0 unitAt (-s) + (N Pamp) e 1‖`. -/
theorem norm_Gbelow_two_eq_of_landing (eta : ℝ → ℝ) (P : Planting 1) (t : ℝ) (x : StageState 1)
    (s : ℝ) (hramp : Readings.ramp eta P t 0 = 1) (hzeta : Readings.zeta P x 0 = e 1)
    (hpsi : x.psi = s) :
    ‖Readings.Gbelow eta P t x 2‖ =
      ‖P.A0 • Mat2.unitAt (-s) + (P.Nlay 0 * Readings.Pamp x 0) • (e 1 : R2)‖ := by
  rw [Gbelow_two_eq_of_landing eta P t x s hramp hzeta hpsi, ← norm_neg]
  congr 1
  abel

/-- With covector `e 1`, `Aamp = N Pamp`. -/
theorem Aamp_eq_of_landing (P : Planting 1) (x : StageState 1)
    (hzeta : Readings.zeta P x 0 = e 1) :
    Readings.Aamp P x 0 = P.Nlay 0 * Readings.Pamp x 0 := by
  rw [Readings.Aamp, hzeta, norm_e_one, mul_one]

/-- `‖A0 unitAt (-s) + A1 e 1‖^2 = A0^2 + A1^2 + 2 A0 A1 cos s`. -/
private theorem normSq_clockVec (A0 A1 s : ℝ) :
    ‖A0 • Mat2.unitAt (-s) + A1 • (e 1 : R2)‖ ^ 2 =
      A0 ^ 2 + A1 ^ 2 + 2 * A0 * A1 * Real.cos s := by
  rw [normSq_coord]
  have h0 : (A0 • Mat2.unitAt (-s) + A1 • (e 1 : R2)) 0 = -(A0 * Real.sin s) := by
    simp [Mat2.unitAt, Mat2.e_apply, Real.sin_neg]
  have h1 : (A0 • Mat2.unitAt (-s) + A1 • (e 1 : R2)) 1 = A0 * Real.cos s + A1 := by
    simp [Mat2.unitAt, Mat2.e_apply, Real.cos_neg]
  rw [h0, h1]
  have := Real.sin_sq_add_cos_sq s
  nlinarith [this]

/-- For `A0, A1 ≥ 0` and `cos s ≥ 0`, `A1 ≤ ‖A0 unitAt (-s) + A1 e 1‖`. -/
private theorem le_norm_clockVec {A0 A1 s : ℝ} (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1)
    (hcos : 0 ≤ Real.cos s) :
    A1 ≤ ‖A0 • Mat2.unitAt (-s) + A1 • (e 1 : R2)‖ := by
  have hsq := normSq_clockVec A0 A1 s
  have hn : 0 ≤ ‖A0 • Mat2.unitAt (-s) + A1 • (e 1 : R2)‖ := norm_nonneg _
  have hx : A1 ^ 2 ≤ ‖A0 • Mat2.unitAt (-s) + A1 • (e 1 : R2)‖ ^ 2 := by
    rw [hsq]
    have : 0 ≤ 2 * A0 * A1 * Real.cos s := by positivity
    nlinarith [sq_nonneg A0]
  exact (pow_le_pow_iff_left₀ hA1 hn two_ne_zero).1 hx

/-- For `A0, A1 ≥ 0`, `‖A0 unitAt (-s) + A1 e 1‖ ≤ A1 + A0`. -/
private theorem norm_clockVec_le {A0 A1 : ℝ} (s : ℝ) (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) :
    ‖A0 • Mat2.unitAt (-s) + A1 • (e 1 : R2)‖ ≤ A1 + A0 := by
  calc ‖A0 • Mat2.unitAt (-s) + A1 • (e 1 : R2)‖
      ≤ ‖A0 • Mat2.unitAt (-s)‖ + ‖A1 • (e 1 : R2)‖ := norm_add_le _ _
    _ = A1 + A0 := by
        rw [norm_smul, norm_smul, Stage1Basics.norm_unitAt, norm_e_one, Real.norm_eq_abs,
            Real.norm_eq_abs,
          abs_of_nonneg hA0, abs_of_nonneg hA1]
        ring

/-- From `A1 ≤ g ≤ A1 + A0` with `A0 ≤ ε A1` and `A1 ∈ [alo, ahi] Nb`, `g` lies in `[clo, chi] Nb`
and `A1 / g ∈ [1 - ε, 1]`. -/
theorem windows_of_sandwich {A0 A1 g ε Nb alo ahi clo chi : ℝ}
    (hlo : A1 ≤ g) (hhi : g ≤ A1 + A0) (hA0ε : A0 ≤ ε * A1) (hε : 0 ≤ ε)
    (hNb : 0 < Nb) (halo : 0 < alo) (hAlo : alo * Nb ≤ A1) (hAhi : A1 ≤ ahi * Nb)
    (hclo : clo ≤ alo) (hchi : ahi * (1 + ε) ≤ chi) :
    (clo * Nb ≤ g ∧ g ≤ chi * Nb) ∧ (1 - ε ≤ A1 / g ∧ A1 / g ≤ 1) := by
  have hA1 : 0 < A1 := lt_of_lt_of_le (mul_pos halo hNb) hAlo
  have hg : 0 < g := lt_of_lt_of_le hA1 hlo
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · calc clo * Nb ≤ alo * Nb := mul_le_mul_of_nonneg_right hclo hNb.le
      _ ≤ g := hAlo.trans hlo
  · calc g ≤ A1 * (1 + ε) := by nlinarith
      _ ≤ ahi * Nb * (1 + ε) := mul_le_mul_of_nonneg_right hAhi (by linarith)
      _ = ahi * (1 + ε) * Nb := by ring
      _ ≤ chi * Nb := mul_le_mul_of_nonneg_right hchi hNb.le
  · rw [le_div_iff₀ hg]
    nlinarith [mul_nonneg hε (sub_nonneg.2 hlo)]
  · exact (div_le_one hg).2 hlo

/-- `(sqrt ‖v‖)^2 = ‖v‖`. -/
theorem sqrt_norm_sq (v : R2) : Real.sqrt ‖v‖ ^ 2 = ‖v‖ :=
  Real.sq_sqrt (norm_nonneg v)

/-- `σ^6 ≤ g` gives `σ^3 ≤ sqrt g`. -/
theorem cube_le_sqrt_of_pow_six_le {σ g : ℝ} (h : σ ^ 6 ≤ g) :
    σ ^ 3 ≤ Real.sqrt g :=
  Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact h)

/-- If `log (Pb / Pa) ∈ [glo, ghi]` with `Pa, Pb > 0`, then `Pb ∈ [Pa e^{glo}, Pa e^{ghi}]`. -/
theorem amp_mem_of_logGain {Pa Pb glo ghi : ℝ} (hPa : 0 < Pa) (hPb : 0 < Pb)
    (hg : Real.log (Pb / Pa) ∈ Icc glo ghi) :
    Pa * Real.exp glo ≤ Pb ∧ Pb ≤ Pa * Real.exp ghi := by
  have hq : 0 < Pb / Pa := div_pos hPb hPa
  have hPb' : Pb = Pa * Real.exp (Real.log (Pb / Pa)) := by cas
  constructor
  · rw [hPb']
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hg.1) hPa.le
  · rw [hPb']
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hg.2) hPa.le

/-- `N N^{-1 + β} = N^β`. -/
private theorem mul_rpow_neg_one_add {N : ℝ} (β : ℝ) (hN : 0 < N) :
    N * N ^ (-1 + β) = N ^ β := by cas

/-- `N N^{β - 1} = N^β`. -/
theorem mul_rpow_sub_one {N : ℝ} (β : ℝ) (hN : 0 < N) : N * N ^ (β - 1) = N ^ β := by cas

/-- For `Pa = N^{-1 + β}` and a log gain in `[glo, ghi]`, `N Pb ∈ [e^{glo} N^β, e^{ghi} N^β]`. -/
theorem flatAmp_mem_of_logGain {N β Pa Pb glo ghi : ℝ} (hN : 0 < N) (hPa : Pa = N ^ (-1 + β))
    (hPb : 0 < Pb) (hg : Real.log (Pb / Pa) ∈ Icc glo ghi) :
    Real.exp glo * N ^ β ≤ N * Pb ∧ N * Pb ≤ Real.exp ghi * N ^ β := by
  have hPa0 : 0 < Pa := by rw [hPa]; exact Real.rpow_pos_of_pos hN _
  obtain ⟨h1, h2⟩ := amp_mem_of_logGain hPa0 hPb hg
  rw [← mul_rpow_neg_one_add β hN, ← hPa]
  constructor
  · calc Real.exp glo * (N * Pa) = N * (Pa * Real.exp glo) := by ring
      _ ≤ N * Pb := mul_le_mul_of_nonneg_left h1 hN.le
  · calc N * Pb ≤ N * (Pa * Real.exp ghi) := mul_le_mul_of_nonneg_left h2 hN.le
      _ = Real.exp ghi * (N * Pa) := by ring

/-- At a landed state, `Aamp ≤ ‖Gbelow 2‖ ≤ Aamp + A0`. -/
theorem norm_Gbelow_two_sandwich (eta : ℝ → ℝ) (P : Planting 1) (t : ℝ) (x : StageState 1) (s : ℝ)
    (hramp : Readings.ramp eta P t 0 = 1) (hzeta : Readings.zeta P x 0 = e 1) (hpsi : x.psi = s)
    (hcos : 0 ≤ Real.cos s) (hA0 : 0 ≤ P.A0) (hN : 0 ≤ P.Nlay 0) (hP : 0 ≤ Readings.Pamp x 0) :
    Readings.Aamp P x 0 ≤ ‖Readings.Gbelow eta P t x 2‖ ∧
      ‖Readings.Gbelow eta P t x 2‖ ≤ Readings.Aamp P x 0 + P.A0 := by
  rw [norm_Gbelow_two_eq_of_landing eta P t x s hramp hzeta hpsi, Aamp_eq_of_landing P x hzeta]
  have hA1 : 0 ≤ P.Nlay 0 * Readings.Pamp x 0 := mul_nonneg hN hP
  exact ⟨le_norm_clockVec hA0 hA1 hcos, norm_clockVec_le s hA0 hA1⟩

/-- The clock clause from the sandwich: `g ∈ [cS, CS] Nb` and `(1 - ε) g ≤ A1 ≤ g`. -/
theorem clockClause_of_sandwich {A0 A1 g ε Nb cS aHi CS : ℝ}
    (hlo : A1 ≤ g) (hhi : g ≤ A1 + A0) (hε : 0 ≤ ε) (hNb : 0 ≤ Nb)
    (hAlo : cS * Nb ≤ A1) (hAhi : A1 ≤ aHi * Nb)
    (hanchor : A0 ≤ ε * (cS * Nb)) (htop : aHi + ε * cS ≤ CS) :
    cS * Nb ≤ g ∧ g ≤ CS * Nb ∧ (1 - ε) * g ≤ A1 ∧ A1 ≤ g := by
  refine ⟨hAlo.trans hlo, ?_, ?_, hlo⟩
  · calc g ≤ A1 + A0 := hhi
      _ ≤ aHi * Nb + ε * (cS * Nb) := add_le_add hAhi hanchor
      _ = (aHi + ε * cS) * Nb := by ring
      _ ≤ CS * Nb := mul_le_mul_of_nonneg_right htop hNb
  · have hA0' : A0 ≤ ε * A1 := hanchor.trans (mul_le_mul_of_nonneg_left hAlo hε)
    have hεg : ε * A1 ≤ ε * g := mul_le_mul_of_nonneg_left hlo hε
    nlinarith

/-- `e^{Ghi} + ε e^{Glo} ≤ zHi e^{Ghi}` for `ε ≤ 1/2`, `Glo ≤ Ghi` and `zHi > 3/2`. -/
theorem exp_add_eps_mul_exp_le {ε Glo Ghi zHi : ℝ} (hε : ε ≤ 1 / 2) (hG : Glo ≤ Ghi)
    (hz : 3 / 2 < zHi) :
    Real.exp Ghi + ε * Real.exp Glo ≤ zHi * Real.exp Ghi := by
  have h1 : ε * Real.exp Glo ≤ 1 / 2 * Real.exp Glo :=
    mul_le_mul_of_nonneg_right hε (Real.exp_pos Glo).le
  have h2 : Real.exp Glo ≤ Real.exp Ghi := Real.exp_le_exp.2 hG
  have h3 : 0 < Real.exp Ghi := Real.exp_pos Ghi
  nlinarith

end Stage1Clock
end StageAux
end Skeleton
end AffineCore
