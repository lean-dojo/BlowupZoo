/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.TowerData.Threshold
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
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

/-!
# Frequency thresholds of the ring tower

The largeness conditions on a frequency `N` that the ring step theorem uses. `AbsExplicitRing` lists
explicit inequalities between powers of `N`, the logarithmic gauges `gaugeP C N` and
`gammaStarGauge C N`, and fixed constants `ThrConsts` of the construction.
`absExplicitRing_eventually` shows they all hold for `N` large, `NStarRingExpl` picks such a
threshold and `NStarRing` combines it with the planar threshold (`nstarRing_spec`). `AbsDrift` is
the largeness condition `c P^k ≤ N^(β/4)` of the separation lemma.
-/

public section

noncomputable section
open Real Set

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

open BoussinesqBlowup.Tower (gaugeP gammaStarGauge m0β Jβ mmax)

/-- Constants the ring thresholds depend on: the ring radius `r₀`, the core radius `R₀`, two jet
constants `J0`, `J0p`, a tolerance `ε1`, the additive dressing level `ηbar = 2·10⁻⁴`, and a list of
fixed constants that the gauge must exceed. -/
structure ThrConsts where
  /-- The ring radius `r₀`. -/
  r₀ : ℝ
  /-- The core radius `R₀`. -/
  R₀ : ℝ
  /-- A jet constant that the conditions `AbsExplicitRing.absDq` absorb. -/
  J0 : ℝ
  /-- A second jet constant that the conditions `AbsExplicitRing.absDq` absorb. -/
  J0p : ℝ
  /-- A positive tolerance, the bound in the condition `AbsExplicitRing.abs8R`. -/
  ε1 : ℝ
  /-- The additive dressing level, `2·10⁻⁴`. -/
  ηbar : ℝ
  /-- Fixed constants of the construction that the gauge `gaugeP C N` must exceed. -/
  fixed : List ℝ
  /-- The ring radius is positive. -/
  r₀_pos : 0 < r₀
  /-- The core radius is positive. -/
  R₀_pos : 0 < R₀
  /-- The jet constant `J0` is nonnegative. -/
  J0_nn : 0 ≤ J0
  /-- The jet constant `J0p` is nonnegative. -/
  J0p_nn : 0 ≤ J0p
  /-- The tolerance `ε1` is positive. -/
  ε1_pos : 0 < ε1
  /-- The dressing level `ηbar` is positive. -/
  ηbar_pos : 0 < ηbar
  /-- The dressing level is `ηbar = 2·10⁻⁴`. -/
  ηbar_eq : ηbar = 2e-4

/-- Support scale `min(R₀/2, (2^(-1/2) - 1/3)/C_X)` of a ring layer, small enough for the phase
regime with phase constant `C_X`. -/
@[expose] def ell0Ring (R₀ CX : ℝ) : ℝ := min (R₀ / 2) (((2 : ℝ) ^ (-(1 / 2 : ℝ)) - 1 / 3) / CX)

/-- Explicit largeness conditions on the frequency `N` for exponent `β` and gauge constant `C`:
powers `N^(-cβ)` times powers of the gauges `P = gaugeP C N` and `γ* = gammaStarGauge C N` stay
below the targets used by the ring stage, for the support scale, the rows, the node drift, the
second derivatives, the fixed constants of `K`, the recipe, the distance travelled and the gradient
errors, and `32 log(1/β) + 80 ≤ β log N`. -/
structure AbsExplicitRing (β C N : ℝ) (K : ThrConsts) : Prop where
  /-- `γ* N^{-2β}` is at most the support scale `ell0Ring R₀ P`. -/
  abs0R : gammaStarGauge C N * N ^ (-(2 * β)) ≤ ell0Ring K.R₀ (gaugeP C N)
  /-- `2 Nn / N ≤ N^{-1/2}` for every `0 ≤ Nn ≤ P`. -/
  abs1 : ∀ Nn : ℝ, 0 ≤ Nn → Nn ≤ gaugeP C N → 2 * Nn * N⁻¹ ≤ N ^ (-(1 / 2 : ℝ))
  /-- `(J_β + 2) N^{-1/2} ≤ 3 N^{-1/4}`. -/
  abs2 : ((Jβ β : ℝ) + 2) * N ^ (-(1 / 2 : ℝ)) ≤ 3 * N ^ (-(1 / 4 : ℝ))
  /-- `P^3 γ*^m N^{-3β/2} ≤ N^{-β}` for every `m ≤ mmax β`. -/
  abs3R : ∀ m : ℕ, m ≤ mmax β →
    gaugeP C N * gammaStarGauge C N ^ m * gaugeP C N * N ^ (-(3 * β / 2)) * gaugeP C N ≤ N ^ (-β)
  /-- `P^{m0} γ*^{m0} ≤ N^β`, where `m0 = m0β β`. -/
  abs3second : gaugeP C N ^ (m0β β) * gammaStarGauge C N ^ (m0β β) ≤ N ^ β
  /-- The rows: `N^{-2β} P`, `N^{-1+β} P` and `N^{-1} P` are at most `N^{-3β/2}`. -/
  abs5R_rows : N ^ (-(2 * β)) * gaugeP C N ≤ N ^ (-(3 * β / 2)) ∧
    N ^ (-1 + β) * gaugeP C N ≤ N ^ (-(3 * β / 2)) ∧ N ^ (-(1 : ℝ)) * gaugeP C N ≤
      N ^ (-(3 * β / 2))
  /-- The node drift: `N^{-2+2β} P ≤ N^{-2+9β/4}`, `N^{-1+5β/4} P ≤ N^{-1+3β/2}`,
  `N^{-2+5β} P ≤ N^{-1+3β/2}` and `N^{-β} P ≤ 10⁻⁶`. -/
  abs5R_drift : N ^ (-2 + 2 * β) * gaugeP C N ≤ N ^ (-2 + 9 * β / 4) ∧
    N ^ (-1 + 5 * β / 4) * gaugeP C N ≤ N ^ (-1 + 3 * β / 2) ∧
    N ^ (-2 + 5 * β) * gaugeP C N ≤ N ^ (-1 + 3 * β / 2) ∧ N ^ (-β) * gaugeP C N ≤ 1e-6
  /-- With `q = N^{-2} P`: `q ≤ 10⁻⁵`, `J0p q ≤ 10⁻³`, `65 J0 q ≤ 10⁻³`, `J0 q ≤ 0.052 · 0.1`
  and `J0 q ≤ 0.030`. -/
  absDq : N ^ (-(2 : ℝ)) * gaugeP C N ≤ 1e-5 ∧
    K.J0p * (N ^ (-(2 : ℝ)) * gaugeP C N) ≤ 1e-3 ∧
    65 * K.J0 * (N ^ (-(2 : ℝ)) * gaugeP C N) ≤ 1e-3 ∧
    K.J0 * (N ^ (-(2 : ℝ)) * gaugeP C N) ≤ 0.052 * 0.1 ∧
    K.J0 * (N ^ (-(2 : ℝ)) * gaugeP C N) ≤ 0.030
  /-- `2 N^{-2β} P^3 ≤ ε1`. -/
  abs8R : 2 * (N ^ (-(2 * β)) * gaugeP C N) * gaugeP C N * gaugeP C N ≤ K.ε1
  /-- Every fixed constant of `K` is at most `P`. -/
  abs9 : ∀ c ∈ K.fixed, c ≤ gaugeP C N
  /-- `4 mmax β ≤ N^{2β} r₀`. -/
  mmax_le_rpow_mul_r0 : 4 * (mmax β : ℝ) ≤ N ^ (2 * β) * K.r₀
  /-- `P^{J+1} r₀ ≤ N^{J-1-2β(J+1)}`, where `J = Jβ β`. -/
  gaugeP_pow_mul_r0_le : gaugeP C N ^ ((Jβ β : ℝ) + 1) * K.r₀ ≤
    N ^ ((Jβ β : ℝ) - 1 - 2 * β * ((Jβ β : ℝ) + 1))
  /-- `N^{-1+2β} P ≤ r₀`. -/
  abs9_dtot : N ^ (-1 + 2 * β) * gaugeP C N ≤ K.r₀
  /-- `P N^{-β} ≤ 10⁻²`. -/
  abs10R_grad : gaugeP C N * N ^ (-β) ≤ 1e-2

  /-- `J (√2 π)^k γ*^{k²} P^{2k+1} ≤ N^{k-3}` for every `4 ≤ k ≤ J`, where `J = Jβ β`. -/
  abs5pp : ∀ k : ℕ, 4 ≤ k → k ≤ Jβ β →
    gaugeP C N * (Jβ β : ℝ) * (Real.sqrt 2 * Real.pi) ^ k * gammaStarGauge C N ^ (k ^ 2) *
      gaugeP C N ^ k *
      gaugeP C N ^ k ≤ N ^ ((k : ℝ) - 3)
  /-- `2 N^{-β} ≤ 0.026`. -/
  abs8 : 2 * N ^ (-β) ≤ 0.026
  /-- `3 √7 P N^{-β/2} ≤ 0.05`. -/
  abs12 : 3 * Real.sqrt 7 * gaugeP C N * N ^ (-(β / 2)) ≤ 0.05
  /-- `P² N^{-β/2} ≤ 2·10⁻³`. -/
  abs13 : gaugeP C N ^ 2 * N ^ (-(β / 2)) ≤ 2e-3
  /-- `32 log(1/β) + 80 ≤ β log N`. -/
  abs14 : 32 * Real.log (1 / β) + 80 ≤ β * Real.log N

/-- For `0 < β ≤ 1/80` and `C > 0`, every large enough `N` satisfies `AbsExplicitRing β C N K`. -/
private theorem absExplicitRing_eventually (β C : ℝ) (K : ThrConsts) (hβ : 0 < β)
    (hβ' : β ≤ 1 / 80) (hC : 0 < C) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → AbsExplicitRing β C N K := by
  have hc0 : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) - 1 / 3 := by cega
  have h7 : (0 : ℝ) < 3 * Real.sqrt 7 / 0.05 := by positivity
  have hR₀ := K.R₀_pos
  have hr₀ := K.r₀_pos
  have hε1 := K.ε1_pos
  have hJ0 := K.J0_nn
  have hJ0p := K.J0p_nn
  have hJ2 : (2 : ℝ) ≤ (Jβ β : ℝ) := by
    have hb2 : 2 * β ^ 2 ≤ 1 := by nlinarith
    have : (2 : ℝ) ≤ 1 / β ^ 2 := by rw [le_div_iff₀ (by positivity)]; exact hb2
    exact this.trans (Nat.le_ceil _)
  have hJpos : (0 : ℝ) < (Jβ β : ℝ) := by linarith
  have h12 : (0 : ℝ) ≤ 1 - 2 * β := by linarith
  have hbJ : 0 < (Jβ β : ℝ) - 1 - 2 * β * ((Jβ β : ℝ) + 1) := by nlinarith
  have E0a := BoussinesqBlowup.Tower.absExplicit_eventually_evt_aux C (2 * β) (20 / K.R₀)
      (by positivity) (by positivity)
  have E0b := BoussinesqBlowup.Tower.absExplicit_eventually_evt_aux (C * (2 : ℕ)) (2 * β)
      (10 / ((2 : ℝ) ^ (-(1 / 2 : ℝ)) - 1 / 3))
    (by positivity) (by positivity)
  have E1 := BoussinesqBlowup.Tower.absExplicit_eventually_evt_aux C (1 / 2) 2
      (by norm_num) (by norm_num)
  have E2 := BoussinesqBlowup.Tower.absExplicit_eventually_evt_aux 0 (1 / 4) (((Jβ β : ℝ) + 2) / 3)
      (by norm_num) (by positivity)
  have E3 : ∀ᶠ N : ℝ in Filter.atTop, ∀ m ∈ Finset.range (mmax β + 1),
      (10 : ℝ) ^ m * Real.log N ^ (C * ((m + 3 : ℕ) : ℝ)) ≤ N ^ (β / 2) :=
    (Finset.eventually_all _).2 fun m _ ↦
      BoussinesqBlowup.Tower.absExplicit_eventually_evt_aux _ (β / 2) _ (by positivity)
        (by positivity)
  have E3' := BoussinesqBlowup.Tower.absExplicit_eventually_evt_aux (C * ((2 * m0β β : ℕ) : ℝ)) β
      ((10 : ℝ) ^ m0β β) hβ (by positivity)
  have E5a := BoussinesqBlowup.Tower.absExplicit_eventually_evt_aux C (β / 2) 1
      (by positivity) one_pos
  have E5b := BoussinesqBlowup.Tower.absExplicit_eventually_evt_aux C (1 - 5 * β / 2) 1
      (by linarith) one_pos
  have E5c := BoussinesqBlowup.Tower.absExplicit_eventually_evt_aux C (1 - 3 * β / 2) 1
      (by linarith) one_pos
  have E5d := BoussinesqBlowup.Tower.absExplicit_eventually_evt_aux C (β / 4) 1
      (by positivity) one_pos
  have E5e := BoussinesqBlowup.Tower.absExplicit_eventually_evt_aux C (1 - 7 * β / 2) 1
      (by linarith) one_pos
  have E5f := BoussinesqBlowup.Tower.absExplicit_eventually_evt_aux C β 1e6 hβ (by norm_num)
  have EDq1 := BoussinesqBlowup.Tower.absExplicit_eventually_evt_aux C 2 1e5
      (by norm_num) (by norm_num)
  have EDq2 := BoussinesqBlowup.Tower.absExplicit_eventually_evt_aux C 2 ((K.J0p + 1) * 1e3)
      (by norm_num) (by positivity)
  have EDq3 := BoussinesqBlowup.Tower.absExplicit_eventually_evt_aux C 2 ((K.J0 + 1) * 65e3)
      (by norm_num) (by positivity)
  have E8R := BoussinesqBlowup.Tower.absExplicit_eventually_evt_aux (C * (3 : ℕ)) (2 * β) (2 / K.ε1)
      (by positivity) (by positivity)
  have E9 : ∀ᶠ N : ℝ in Filter.atTop, ∀ c ∈ K.fixed.toFinset, c ≤ Real.log N ^ C :=
    (Finset.eventually_all _).2 fun c _ ↦
      ((tendsto_rpow_atTop hC).comp Real.tendsto_log_atTop).eventually_ge_atTop c
  have E9a := BoussinesqBlowup.Tower.absExplicit_eventually_evt_aux 0 (2 * β)
      ((4 * (mmax β : ℝ) + 1) / K.r₀) (by positivity) (by positivity)
  have E9b := BoussinesqBlowup.Tower.absExplicit_eventually_evt_aux (C * ((Jβ β : ℝ) + 1))
      ((Jβ β : ℝ) - 1 - 2 * β * ((Jβ β : ℝ) + 1)) K.r₀ hbJ hr₀
  have E9c := BoussinesqBlowup.Tower.absExplicit_eventually_evt_aux C (1 - 2 * β) (1 / K.r₀)
      (by linarith) (by positivity)
  have E10 := BoussinesqBlowup.Tower.absExplicit_eventually_evt_aux C β 100 hβ (by norm_num)
  have E5pp : ∀ᶠ N : ℝ in Filter.atTop, ∀ k ∈ Finset.Icc 4 (Jβ β),
      ((Jβ β : ℝ) * (Real.sqrt 2 * Real.pi) ^ k * (10 : ℝ) ^ (k ^ 2)) *
        Real.log N ^ (C * ((k ^ 2 + 2 * k + 1 : ℕ) : ℝ)) ≤ N ^ ((k : ℝ) - 3) :=
    (Finset.eventually_all _).2 fun k hk ↦
      BoussinesqBlowup.Tower.absExplicit_eventually_evt_aux _ _ _
      (by
        have h4 : (4 : ℕ) ≤ k := (Finset.mem_Icc.1 hk).1
        have h4' : (4 : ℝ) ≤ k := by exact_mod_cast h4
        linarith)
      (mul_pos (mul_pos hJpos (pow_pos (by positivity) _)) (pow_pos (by norm_num) _))
  have E8 := BoussinesqBlowup.Tower.absExplicit_eventually_evt_aux 0 β (2 / 0.026) hβ (by norm_num)
  have E12 := BoussinesqBlowup.Tower.absExplicit_eventually_evt_aux C (β / 2)
      (3 * Real.sqrt 7 / 0.05)
      (by positivity) h7
  have E13 := BoussinesqBlowup.Tower.absExplicit_eventually_evt_aux (C * (2 : ℕ)) (β / 2) 500
      (by positivity) (by norm_num)
  have E14 : ∀ᶠ N : ℝ in Filter.atTop, 32 * Real.log (1 / β) + 80 ≤ β * Real.log N :=
    (Real.tendsto_log_atTop.const_mul_atTop hβ).eventually_ge_atTop _
  have Ege := Filter.eventually_ge_atTop (3 : ℝ)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
    (E0a.and
      (E0b.and
        (E1.and (E2.and (E3.and (E3'.and (E5a.and (E5b.and (E5c.and (E5d.and (E5e.and (E5f.and
      (EDq1.and
        (EDq2.and
          (EDq3.and
            (E8R.and (E9.and (E9a.and (E9b.and (E9c.and (E10.and (E5pp.and (E8.and (E12.and (E13.and
      (E14.and Ege))))))))))))))))))))))))))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨e0a, e0b, e1, e2, e3, e3', e5a, e5b, e5c, e5d, e5e, e5f, eDq1, eDq2, eDq3, e8R, e9, e9a,
      e9b, e9c, e10, e5pp,
    e8, e12, e13, e14, hN3⟩ := hN₀ N hN
  have hNpos : 0 < N := by linarith
  have hlog1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hNpos]
    have := Real.exp_one_lt_d9
    linarith
  have hlog0 : 0 ≤ Real.log N := by linarith
  have hP1 : 1 ≤ gaugeP C N := Real.one_le_rpow hlog1 hC.le
  have hP0 : 0 < gaugeP C N := by linarith
  have hPk : ∀ k : ℕ, gaugeP C N ^ k = Real.log N ^ (C * (k : ℝ)) := by
    intro k; unfold gaugeP; rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]
  have hrpos : ∀ b : ℝ, 0 < N ^ b := fun b ↦ Real.rpow_pos_of_pos hNpos b
  have key : ∀ X k b : ℝ, X ≤ k * N ^ b → X * N ^ (-b) ≤ k := by
    intro X k b hX
    rw [Real.rpow_neg hNpos.le, ← div_eq_mul_inv, div_le_iff₀ (hrpos b)]
    exact hX
  have row : ∀ a b : ℝ, 1 * Real.log N ^ C ≤ N ^ (b - a) → N ^ a * gaugeP C N ≤ N ^ b := by
    intro a b h
    rw [one_mul] at h
    calc N ^ a * gaugeP C N ≤ N ^ a * N ^ (b - a) := mul_le_mul_of_nonneg_left h (hrpos a).le
      _ = N ^ b := by rw [← Real.rpow_add hNpos, show a + (b - a) = b by ring]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, e14⟩
  · unfold gammaStarGauge ell0Ring
    refine le_min ?_ ?_
    · have h1 : 10 * gaugeP C N ≤ K.R₀ / 2 * N ^ (2 * β) := by
        have := e0a
        unfold gaugeP
        rw [div_mul_eq_mul_div, div_le_iff₀ hR₀] at this
        linarith
      exact key _ _ _ h1
    · rw [le_div_iff₀ hP0]
      have h2 : 10 * gaugeP C N ^ 2 ≤ ((2 : ℝ) ^ (-(1 / 2 : ℝ)) - 1 / 3) * N ^ (2 * β) := by
        rw [hPk 2]
        have := e0b
        rw [div_mul_eq_mul_div, div_le_iff₀ hc0] at this
        linarith
      have e : 10 * gaugeP C N * N ^ (-(2 * β)) * gaugeP C N =
          10 * gaugeP C N ^ 2 * N ^ (-(2 * β)) := by ring
      rw [e]
      exact key _ _ _ h2
  · intro Nn _ hle
    have h1 : 2 * Nn ≤ N ^ (1 / 2 : ℝ) := by
      have : 2 * gaugeP C N ≤ N ^ (1 / 2 : ℝ) := e1
      linarith
    rw [show -(1 / 2 : ℝ) = 1 / 2 + -1 by norm_num, Real.rpow_add hNpos, Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 hNpos.le)
  · have h1 : ((Jβ β : ℝ) + 2) ≤ 3 * N ^ (1 / 4 : ℝ) := by
      have t : ((Jβ β : ℝ) + 2) / 3 * Real.log N ^ (0 : ℝ) ≤ N ^ (1 / 4 : ℝ) := e2
      rw [Real.rpow_zero, mul_one] at t
      calc ((Jβ β : ℝ) + 2) = 3 * (((Jβ β : ℝ) + 2) / 3) := by ring
        _ ≤ 3 * N ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left t (by norm_num)
    have e : (3 : ℝ) * N ^ (-(1 / 4 : ℝ)) = 3 * N ^ (1 / 4 : ℝ) * N ^ (-(1 / 2 : ℝ)) := by
      rw [show -(1 / 4 : ℝ) = 1 / 4 + -(1 / 2) by norm_num, Real.rpow_add hNpos]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h1 (hrpos _).le
  · intro m hm
    have hm' : m ∈ Finset.range (mmax β + 1) := Finset.mem_range.2 (by omega)
    have h1 := e3 m hm'
    rw [← hPk (m + 3)] at h1
    unfold gammaStarGauge
    have e : gaugeP C N * (10 * gaugeP C N) ^ m * gaugeP C N * N ^ (-(3 * β / 2)) * gaugeP C N =
        (10 ^ m * gaugeP C N ^ (m + 3)) * N ^ (-(3 * β / 2)) := by ring
    rw [e, show -β = β / 2 + -(3 * β / 2) by ring, Real.rpow_add hNpos]
    exact mul_le_mul_of_nonneg_right h1 (hrpos _).le
  · unfold gammaStarGauge
    have h1 := e3'
    rw [← hPk (2 * m0β β)] at h1
    calc gaugeP C N ^ m0β β * (10 * gaugeP C N) ^ m0β β =
          10 ^ m0β β * gaugeP C N ^ (2 * m0β β) := by
          ring
      _ ≤ N ^ β := h1
  · refine ⟨row _ _ ?_, row _ _ ?_, row _ _ ?_⟩
    · rw [show -(3 * β / 2) - -(2 * β) = β / 2 by ring]; exact e5a
    · rw [show -(3 * β / 2) - (-1 + β) = 1 - 5 * β / 2 by ring]; exact e5b
    · rw [show -(3 * β / 2) - -(1 : ℝ) = 1 - 3 * β / 2 by ring]; exact e5c
  · refine ⟨row _ _ ?_, row _ _ ?_, row _ _ ?_, ?_⟩
    · rw [show -2 + 9 * β / 4 - (-2 + 2 * β) = β / 4 by ring]; exact e5d
    · rw [show -1 + 3 * β / 2 - (-1 + 5 * β / 4) = β / 4 by ring]; exact e5d
    · rw [show -1 + 3 * β / 2 - (-2 + 5 * β) = 1 - 7 * β / 2 by ring]; exact e5e
    · have h1 : gaugeP C N ≤ 1e-6 * N ^ β := by
        have := e5f; unfold gaugeP; linarith
      rw [mul_comm]; exact key _ _ _ h1
  · have hP0' : 0 ≤ Real.log N ^ C := hP0.le
    have d1 : gaugeP C N ≤ 1e-5 * N ^ (2 : ℝ) := by have := eDq1; unfold gaugeP; linarith
    have d2 : K.J0p * gaugeP C N ≤ 1e-3 * N ^ (2 : ℝ) := by
      have := eDq2
      rw [show (K.J0p + 1) * 1e3 * Real.log N ^ C
          = 1e3 * (K.J0p * Real.log N ^ C) + 1e3 * Real.log N ^ C by ring] at this
      unfold gaugeP; linarith
    have d3 : K.J0 * gaugeP C N ≤ (1 / 65e3) * N ^ (2 : ℝ) := by
      have := eDq3
      rw [show (K.J0 + 1) * 65e3 * Real.log N ^ C
          = 65e3 * (K.J0 * Real.log N ^ C) + 65e3 * Real.log N ^ C by ring] at this
      unfold gaugeP; linarith
    have q : ∀ c k : ℝ, c * gaugeP C N ≤ k * N ^ (2 : ℝ) →
        c * (N ^ (-(2 : ℝ)) * gaugeP C N) ≤ k := by
      intro c k h
      have := key _ _ _ h
      calc c * (N ^ (-(2 : ℝ)) * gaugeP C N) = c * gaugeP C N * N ^ (-(2 : ℝ)) := by ring
        _ ≤ k := this
    have h2 := (hrpos 2).le
    refine ⟨?_, q _ _ d2, ?_, ?_, ?_⟩
    · have := q 1 1e-5 (by rw [one_mul]; exact d1); rwa [one_mul] at this
    · exact q _ _ (by linarith [d3])
    · exact q _ _ (by linarith [d3])
    · exact q _ _ (by linarith [d3])
  · have h1 : 2 * gaugeP C N ^ 3 ≤ K.ε1 * N ^ (2 * β) := by
      rw [hPk 3]; have := e8R
      rw [div_mul_eq_mul_div, div_le_iff₀ hε1] at this; linarith
    calc 2 * (N ^ (-(2 * β)) * gaugeP C N) * gaugeP C N * gaugeP C N
        = 2 * gaugeP C N ^ 3 * N ^ (-(2 * β)) := by ring
      _ ≤ K.ε1 := key _ _ _ h1
  · intro c hc
    exact e9 c (List.mem_toFinset.2 hc)
  · have t := e9a
    rw [Real.rpow_zero, mul_one, div_le_iff₀ hr₀] at t
    linarith
  · unfold gaugeP
    rw [← Real.rpow_mul hlog0, mul_comm]
    exact e9b
  · have h1 : gaugeP C N ≤ K.r₀ * N ^ (1 - 2 * β) := by
      have := e9c
      rw [div_mul_eq_mul_div, div_le_iff₀ hr₀, one_mul] at this
      unfold gaugeP
      linarith
    have := key _ _ _ h1
    rwa [show -(1 - 2 * β) = -1 + 2 * β by ring, mul_comm] at this
  · have h2 : (1 / 100 : ℝ) * (100 * Real.log N ^ C) ≤ (1 / 100) * N ^ β :=
      mul_le_mul_of_nonneg_left e10 (by norm_num)
    have h3 : gaugeP C N = (1 / 100 : ℝ) * (100 * Real.log N ^ C) := by unfold gaugeP; ring
    have h1 : gaugeP C N ≤ 1e-2 * N ^ β := by linarith
    exact key _ _ _ h1
  · intro k hk4 hkJ
    have hk : k ∈ Finset.Icc 4 (Jβ β) := Finset.mem_Icc.2 ⟨hk4, hkJ⟩
    have h1 := e5pp k hk
    rw [← hPk] at h1
    unfold gammaStarGauge
    calc gaugeP C N * (Jβ β : ℝ) * (Real.sqrt 2 * Real.pi) ^ k * (10 * gaugeP C N) ^ (k ^ 2) *
          gaugeP C N ^ k * gaugeP C N ^ k
        = ((Jβ β : ℝ) * (Real.sqrt 2 * Real.pi) ^ k * (10 : ℝ) ^ (k ^ 2)) * gaugeP C N ^
          (k ^ 2 + 2 * k + 1) := by
          ring
      _ ≤ N ^ ((k : ℝ) - 3) := h1
  · have h1 : (2 : ℝ) ≤ 0.026 * N ^ β := by
      have t : (2 : ℝ) / 0.026 * Real.log N ^ (0 : ℝ) ≤ N ^ β := e8
      rw [Real.rpow_zero, mul_one] at t
      calc (2 : ℝ) = 0.026 * (2 / 0.026) := by norm_num
        _ ≤ 0.026 * N ^ β := mul_le_mul_of_nonneg_left t (by norm_num)
    exact key _ _ _ h1
  · have h1 : 3 * Real.sqrt 7 * gaugeP C N ≤ 0.05 * N ^ (β / 2) := by
      have := e12
      rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 0.05)] at this
      unfold gaugeP; linarith
    exact key _ _ _ h1
  · have h1 : gaugeP C N ^ 2 ≤ 2e-3 * N ^ (β / 2) := by
      have := e13; rw [← hPk 2] at this; linarith
    exact key _ _ _ h1

/-- A threshold beyond which `AbsExplicitRing β C N K` holds, chosen from
`absExplicitRing_eventually` (0 outside `0 < β ≤ 1/80`, `C > 0`). -/
def NStarRingExpl (β C : ℝ) (K : ThrConsts) : ℝ :=
  if h : 0 < β ∧ β ≤ 1 / 80 ∧ 0 < C then
    Classical.choose (absExplicitRing_eventually β C K h.1 h.2.1 h.2.2) else 0

/-- Every `N ≥ NStarRingExpl β C K` satisfies `AbsExplicitRing β C N K`, for `0 < β ≤ 1/80` and
`C > 0`. -/
private theorem nstarRingExpl_spec (β C N : ℝ) (K : ThrConsts) (hβ : 0 < β) (hβ' : β ≤ 1 / 80)
    (hC : 0 < C) (hN : NStarRingExpl β C K ≤ N) : AbsExplicitRing β C N K := by
  unfold NStarRingExpl at hN
  rw [dite_eq_left ⟨hβ, hβ', hC⟩] at hN
  exact Classical.choose_spec (absExplicitRing_eventually β C K hβ hβ' hC) N hN

/-- Ring frequency threshold: the larger of the planar threshold `thr4 β` and `NStarRingExpl` at the
gauge constant `Cgauge β`. -/
def NStarRing (thr4 : ℝ → ℝ) (Cgauge : ℝ → ℝ) (K : ThrConsts) (β : ℝ) : ℝ :=
  max (thr4 β) (NStarRingExpl β (Cgauge β) K)

/-- A frequency `N ≥ NStarRing thr4 Cgauge K β` is at least the planar threshold `thr4 β` and
satisfies the explicit ring conditions `AbsExplicitRing`. -/
theorem nstarRing_spec (thr4 Cgauge : ℝ → ℝ) (K : ThrConsts) (β N : ℝ) (hβ : 0 < β)
    (hβ' : β ≤ 1 / 80)
    (hC : 0 < Cgauge β) (hN : NStarRing thr4 Cgauge K β ≤ N) :
    thr4 β ≤ N ∧ AbsExplicitRing β (Cgauge β) N K := by
  obtain ⟨h1, h2⟩ := max_le_iff.1 hN
  exact ⟨h1, nstarRingExpl_spec β (Cgauge β) N K hβ hβ' hC h2⟩

/-- Largeness condition `c P^k ≤ N^(β/4)` of the separation lemma, with `P = gaugeP C N`. -/
@[expose] def AbsDrift (c k β C N : ℝ) : Prop := c * gaugeP C N ^ k ≤ N ^ (β / 4)

/-- For `c > 0` and `β > 0` the drift condition `AbsDrift c k β C N` holds for all large `N`. -/
theorem absDrift_eventually (c k β C : ℝ) (hc : 0 < c) (hβ : 0 < β) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → AbsDrift c k β C N := by
  have E := BoussinesqBlowup.Tower.absExplicit_eventually_evt_aux (C * k) (β / 4) c
      (by positivity) hc
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (E.and (Filter.eventually_ge_atTop (1 : ℝ)))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨e, hN1⟩ := hN₀ N hN
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg hN1
  unfold AbsDrift BoussinesqBlowup.Tower.gaugeP
  rw [← Real.rpow_mul hlog0]
  exact e

end Tower
end EulerBlowup.Ring
