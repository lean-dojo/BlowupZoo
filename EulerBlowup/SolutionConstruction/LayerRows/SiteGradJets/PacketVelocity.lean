/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.Layer.TimeRates.ModelVelocity.PhaseRows
import EulerBlowup.Layer.TimeRates.NodeColumnA.VelocityParts

import PDE.FDeriv.PartialDeriv
import EulerBlowup.Layer.TimeRates.CoMovingBall
public import EulerBlowup.Layer.TimeRates.NodeColumn
public import EulerBlowup.TowerData.Base
public import BoussinesqBlowup.Layer.Objects
import CAS.CEGA
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Int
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
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Node rows of the packet velocity jets

Helpers for `time_rates_site_grad_disp_ring` on the ring packets. The ring stream packet
`PsiK_ring` is written through the real and imaginary parts of `ARing`
(`time_rates_site_grad_disp_ring_s_asm_3_aux_PsiK_eq`), and the packet velocity has node time rows
from the rows of `1 / r` and of the amplitude
(`time_rates_site_grad_disp_ring_s_asm_3_aux_vK_shp`). With the combined rate `Λ` at most
`CΛ lg^(c+4Cg) N l`, the jets at the node of the packet velocities have explicit rows
(`time_rates_site_grad_disp_ring_s_asm_3_aux_U1simp`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace SolutionConstruction

open BoussinesqBlowup.Layer EulerBlowup.Ring.Tower
open PDE

variable {g : RingGeom} {Pr : Profiles} {b : Tower.RingBaseParams g}

/-- Algebra of the logarithmic powers: `(lg^c lg^(3Cg))^n = lg^((c+3Cg) n)`, all at least 1. -/
private theorem time_rates_site_grad_disp_ring_s_unq_4_aux_U1unit {lg c Cg : ℝ}
    (hlg : 1 ≤ lg) (hc : 0 ≤ c)
    (hCg : 0 ≤ Cg) (n : ℕ) :
    (lg ^ c * (lg ^ Cg) ^ 3) ^ n = lg ^ ((c + 3 * Cg) * n) ∧ 1 ≤ lg ^ c * (lg ^ Cg) ^ 3 ∧
    1 ≤ lg ^ Cg ∧ 1 ≤ lg ^ c := by
  have hlg0 : 0 < lg := by linarith
  have hG : 1 ≤ lg ^ Cg := Real.one_le_rpow hlg hCg
  have hL : 1 ≤ lg ^ c := Real.one_le_rpow hlg hc
  have hU : lg ^ c * (lg ^ Cg) ^ 3 = lg ^ (c + 3 * Cg) := by cas
  refine ⟨?_, one_le_mul_of_one_le_of_one_le hL (one_le_pow₀ hG), hG, hL⟩
  rw [hU, ← Real.rpow_natCast, ← Real.rpow_mul hlg0.le]

/-- Bound of the amplitude factor of the packet velocity jets by
`CA (lg^c P³)^(2Kd+1) ν l env / (N l)²`. -/
private theorem time_rates_site_grad_disp_ring_s_unq_4_aux_aA_le (c r₀ Cg : ℝ)
    (hc : 2 ≤ c) (hr₀ : 0 < r₀)
    (hCg : 0 ≤ Cg) (Kd Kx : ℕ) :
    ∃ CA : ℝ, 0 ≤ CA ∧ ∀ (N lg l ν env ξn P MX lam1 γ : ℝ),
      1 ≤ lg → 1 ≤ N → 0 ≤ lam1 → lam1 ≤ N → 1 ≤ P → P ≤ lg ^ Cg → MX = (lg ^ Cg) ^ 2 → 1 ≤ l →
      0 ≤ ν → 0 ≤ env →
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ξn → ξn ≤ γ → 1 ≤ γ → γ ≤ lg ^ Cg →
        (r₀ / 2)⁻¹ *
            (∑ k ∈ Finset.range (Kd + 1),
              (3 * c ^ 6 * (3 * c ^ 6 * ((9 * r₀ / 8 + 1) * (|ν * l| * (c * lg ^ c * max 0 env))) *
                (N ^ 2 * l ^ 2 * ξn ^ 2)⁻¹)) *
              ((N ^ 2 * l ^ 2 * ξn ^ 2)⁻¹ *
                (4 * 8 ^ Kd * ((c * lg ^ c * lam1) *
                  (432 * c ^ 18 * 4 ^ (Kx + 2 + 2 * Kd) * (2 * MX * P)) *
                    (36 * c ^ 12 * (2 * r₀⁻¹ * (9 * r₀ / 8 + 1)) * 4 ^ (Kx + 2 + 2 * Kd) * 1)) +
                      9 * c ^ 6 * N * (l * ξn)) *
                (6 * c ^ 6 * (4 * 8 ^ Kd *
                  ((c * lg ^ c * lam1) * (432 * c ^ 18 * 4 ^ (Kx + 2 + 2 * Kd) * (2 * MX * P)) *
                    (36 * c ^ 12 * (2 * r₀⁻¹ * (9 * r₀ / 8 + 1)) * 4 ^ (Kx + 2 + 2 * Kd) * 1))) +
                      9 * c ^ 12 * (r₀ / 2)⁻¹)) ^ k) ≤
          CA * (lg ^ c * (lg ^ Cg) ^ 3) ^ (2 * Kd + 1) * (ν * l * env) / (N ^ 2 * l ^ 2) := by
  have hc0 : 0 ≤ c := by linarith
  set kw : ℝ := 2 * r₀⁻¹ * (9 * r₀ / 8 + 1) with hkw
  set C₁ : ℝ := c * (432 * c ^ 18 * 4 ^ (Kx + 2 + 2 * Kd) * 2) *
      (36 * c ^ 12 * kw * 4 ^ (Kx + 2 + 2 * Kd)) with hC₁
  set a₁ : ℝ := 4 * 8 ^ Kd * C₁ + 9 * c ^ 6 with ha₁
  set b₁ : ℝ := 24 * c ^ 6 * 8 ^ Kd * C₁ + 18 * c ^ 12 * r₀⁻¹ with hb₁
  set C₃ : ℝ := 2 * a₁ * b₁ + 1 with hC₃
  have hC₃1 : 1 ≤ C₃ := by have : 0 ≤ 2 * a₁ * b₁ := by positivity
                           linarith
  set CA : ℝ := (r₀ / 2)⁻¹ * ((Kd + 1) * (9 * c ^ 12 * (9 * r₀ / 8 + 1) * 2)) * C₃ ^ Kd * c with hCA
  refine ⟨CA, by positivity, ?_⟩
  intro N lg l ν env ξn P MX lam1 γ hlg hN hlam0 hlamN hP hPG hMX hl hν henv hξlo hξhi _ hγG
  obtain ⟨-, hU1, hG1, hL1⟩ := time_rates_site_grad_disp_ring_s_unq_4_aux_U1unit hlg hc0 hCg 0
  set G : ℝ := lg ^ Cg with hG
  set Lc : ℝ := lg ^ c with hLc
  set U : ℝ := Lc * G ^ 3 with hU
  have hG0 : 0 ≤ G := zero_le_one.trans hG1
  have hGU : G ≤ U := by
    rw [hU]
    calc G = 1 * (G * 1 * 1) := by ring
      _ ≤ Lc * (G * G * G) :=
        mul_le_mul hL1 (mul_le_mul (mul_le_mul_of_nonneg_left hG1 hG0) hG1
            zero_le_one (by positivity))
          (by positivity) (zero_le_one.trans hL1)
      _ = Lc * G ^ 3 := by ring
  have hLU : Lc ≤ U := by
    rw [hU]; exact le_mul_of_one_le_right (zero_le_one.trans hL1) (one_le_pow₀ hG1)
  have hl0 : 0 ≤ l := zero_le_one.trans hl
  have h2 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) > 0 := Real.rpow_pos_of_pos (by norm_num) _
  have hξ0 : 0 < ξn := lt_of_lt_of_le h2 hξlo
  have hξsq : (1 / 2 : ℝ) ≤ ξn ^ 2 := by
    have e : ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = 1 / 2 := by cas
    rw [← e]; exact pow_le_pow_left₀ h2.le hξlo 2
  have hNl : 0 < N ^ 2 * l ^ 2 := by positivity
  set ρr : ℝ := (N ^ 2 * l ^ 2 * ξn ^ 2)⁻¹ with hρr
  have hρr : ρr ≤ 2 / (N ^ 2 * l ^ 2) := by
    rw [hρr, div_eq_mul_inv, mul_comm (2 : ℝ), mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    linarith
  set Λc : ℝ := (c * lg ^ c * lam1) * (432 * c ^ 18 * 4 ^ (Kx + 2 + 2 * Kd) * (2 * MX * P)) *
      (36 * c ^ 12 * (2 * r₀⁻¹ * (9 * r₀ / 8 + 1)) * 4 ^ (Kx + 2 + 2 * Kd) * 1) with hΛc
  have hMXP : MX * P ≤ G ^ 3 := by
    rw [hMX]
    calc (lg ^ Cg) ^ 2 * P ≤ (lg ^ Cg) ^ 2 * G := mul_le_mul_of_nonneg_left hPG (by positivity)
      _ = G ^ 3 := by rw [hG]; ring
  have hMX0 : 0 ≤ MX := by rw [hMX]; positivity
  have hΛcle : Λc ≤ C₁ * U * N := by
    rw [hΛc, hC₁, hU]
    have e1 : c * lg ^ c * lam1 ≤ c * Lc * N := by
      rw [hLc]; exact mul_le_mul_of_nonneg_left hlamN (by positivity)
    have e2 : 432 * c ^ 18 * 4 ^ (Kx + 2 + 2 * Kd) * (2 * MX * P) ≤
        432 * c ^ 18 * 4 ^ (Kx + 2 + 2 * Kd) * 2 * G ^ 3 := by
      have :=
        mul_le_mul_of_nonneg_left hMXP
            (by positivity : (0 : ℝ) ≤ 432 * c ^ 18 * 4 ^ (Kx + 2 + 2 * Kd) * 2)
      linarith [this]
    calc c * lg ^ c * lam1 * (432 * c ^ 18 * 4 ^ (Kx + 2 + 2 * Kd) * (2 * MX * P)) *
          (36 * c ^ 12 * (2 * r₀⁻¹ * (9 * r₀ / 8 + 1)) * 4 ^ (Kx + 2 + 2 * Kd) * 1)
        ≤ (c * Lc * N) * (432 * c ^ 18 * 4 ^ (Kx + 2 + 2 * Kd) * 2 * G ^ 3) *
          (36 * c ^ 12 * (2 * r₀⁻¹ * (9 * r₀ / 8 + 1)) * 4 ^ (Kx + 2 + 2 * Kd) * 1) := by
          refine mul_le_mul (mul_le_mul e1 e2 (by positivity) (by positivity)) le_rfl
              (by positivity) (by positivity)
      _ = c * (432 * c ^ 18 * 4 ^ (Kx + 2 + 2 * Kd) * 2) *
          (36 * c ^ 12 * kw * 4 ^ (Kx + 2 + 2 * Kd)) * (Lc * G ^ 3) * N := by
          ring
  set Θ : ℝ := ρr * (4 * 8 ^ Kd * Λc + 9 * c ^ 6 * N * (l * ξn)) *
      (6 * c ^ 6 * (4 * 8 ^ Kd * Λc) + 9 * c ^ 12 * (r₀ / 2)⁻¹) with hΘ
  have hX : 4 * 8 ^ Kd * Λc + 9 * c ^ 6 * N * (l * ξn) ≤ N * l * U * a₁ := by
    have e1 : 4 * 8 ^ Kd * Λc ≤ 4 * 8 ^ Kd * (C₁ * U * N) :=
      mul_le_mul_of_nonneg_left hΛcle (by positivity)
    have e2 : l * ξn ≤ l * U := mul_le_mul_of_nonneg_left (hξhi.trans (hγG.trans hGU)) hl0
    have e3 : 4 * 8 ^ Kd * (C₁ * U * N) ≤ 4 * 8 ^ Kd * (C₁ * U * N) * l :=
      le_mul_of_one_le_right (by positivity) hl
    have e4 := mul_le_mul_of_nonneg_left e2 (by positivity : (0 : ℝ) ≤ 9 * c ^ 6 * N)
    calc 4 * 8 ^ Kd * Λc + 9 * c ^ 6 * N * (l * ξn) ≤ 4 * 8 ^ Kd * (C₁ * U * N) * l +
          9 * c ^ 6 * N * (l * U) :=
          add_le_add (e1.trans e3) e4
      _ = N * l * U * a₁ := by rw [ha₁]; ring
  have hY : 6 * c ^ 6 * (4 * 8 ^ Kd * Λc) + 9 * c ^ 12 * (r₀ / 2)⁻¹ ≤ N * U * b₁ := by
    have e1 : 6 * c ^ 6 * (4 * 8 ^ Kd * Λc) ≤ 6 * c ^ 6 * (4 * 8 ^ Kd * (C₁ * U * N)) := by gcongr
    have e2 : 9 * c ^ 12 * (r₀ / 2)⁻¹ = 18 * c ^ 12 * r₀⁻¹ := by rw [inv_div]; ring
    have e3 : 18 * c ^ 12 * r₀⁻¹ ≤ 18 * c ^ 12 * r₀⁻¹ * (N * U) :=
      le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hN hU1)
    rw [e2]
    calc 6 * c ^ 6 * (4 * 8 ^ Kd * Λc) + 18 * c ^ 12 * r₀⁻¹ ≤
          6 * c ^ 6 * (4 * 8 ^ Kd * (C₁ * U * N)) + 18 * c ^ 12 * r₀⁻¹ * (N * U) :=
          add_le_add e1 e3
      _ = N * U * b₁ := by rw [hb₁]; ring
  have hX0 : 0 ≤ 4 * 8 ^ Kd * Λc + 9 * c ^ 6 * N * (l * ξn) := by positivity
  have hΘle : Θ ≤ C₃ * U ^ 2 := by
    rw [hΘ]
    calc ρr * (4 * 8 ^ Kd * Λc + 9 * c ^ 6 * N * (l * ξn)) * (6 * c ^ 6 * (4 * 8 ^ Kd * Λc) +
        9 * c ^ 12 * (r₀ / 2)⁻¹)
        ≤ (2 / (N ^ 2 * l ^ 2)) * (N * l * U * a₁) * (N * U * b₁) :=
          mul_le_mul (mul_le_mul hρr hX hX0 (by positivity)) hY (by positivity) (by positivity)
      _ = 2 * a₁ * b₁ * U ^ 2 / l := by field_simp
      _ ≤ 2 * a₁ * b₁ * U ^ 2 := div_le_self (by positivity) hl
      _ ≤ C₃ * U ^ 2 := mul_le_mul_of_nonneg_right (by rw [hC₃]; linarith) (sq_nonneg U)
  have hΘ0 : 0 ≤ Θ := by rw [hΘ]; positivity
  have hCU1 : 1 ≤ C₃ * U ^ 2 := one_le_mul_of_one_le_of_one_le hC₃1 (one_le_pow₀ hU1)
  have hΘk : ∀ k ∈ Finset.range (Kd + 1), Θ ^ k ≤ (C₃ * U ^ 2) ^ Kd := by
    intro k hk
    have hk' : k ≤ Kd := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (pow_le_pow_left₀ hΘ0 hΘle k).trans (pow_le_pow_right₀ hCU1 hk')
  set A₀ : ℝ :=
    3 * c ^ 6 *
        (3 * c ^ 6 * ((9 * r₀ / 8 + 1) * (|ν * l| * (c * lg ^ c * max 0 env))) * ρr) with hA₀
  have hνl : |ν * l| = ν * l := abs_of_nonneg (mul_nonneg hν hl0)
  have henv' : max 0 env = env := max_eq_right henv
  have hA₀le : A₀ ≤ 9 * c ^ 12 * (9 * r₀ / 8 + 1) * 2 * (c * Lc) * (ν * l * env) /
      (N ^ 2 * l ^ 2) := by
    rw [hA₀, hνl, henv', hLc]
    have h0 : 0 ≤ 3 * c ^ 6 * (3 * c ^ 6 * ((9 * r₀ / 8 + 1) * (ν * l * (c * lg ^ c * env)))) := by
      positivity
    calc 3 * c ^ 6 * (3 * c ^ 6 * ((9 * r₀ / 8 + 1) * (ν * l * (c * lg ^ c * env))) * ρr)
        = 3 * c ^ 6 * (3 * c ^ 6 * ((9 * r₀ / 8 + 1) * (ν * l * (c * lg ^ c * env)))) *
          ρr := by ring
      _ ≤ 3 * c ^ 6 * (3 * c ^ 6 * ((9 * r₀ / 8 + 1) * (ν * l * (c * lg ^ c * env)))) *
          (2 / (N ^ 2 * l ^ 2)) :=
          mul_le_mul_of_nonneg_left hρr h0
      _ = 9 * c ^ 12 * (9 * r₀ / 8 + 1) * 2 * (c * lg ^ c) * (ν * l * env) /
          (N ^ 2 * l ^ 2) := by ring
  have hA₀0 : 0 ≤ A₀ := by rw [hA₀]; positivity
  have hcLc : c * Lc ≤ c * U := mul_le_mul_of_nonneg_left hLU hc0
  have hsum : ∑ k ∈ Finset.range (Kd + 1), A₀ * Θ ^ k ≤ (Kd + 1) * (A₀ * (C₃ * U ^ 2) ^ Kd) := by
    have h := Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hΘk k hk) hA₀0
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    exact_mod_cast h
  obtain ⟨_, -, -, -⟩ := time_rates_site_grad_disp_ring_s_unq_4_aux_U1unit hlg hc0 hCg (2 * Kd + 1)
  have hUKd : (C₃ * U ^ 2) ^ Kd * U = C₃ ^ Kd * (Lc * G ^ 3) ^ (2 * Kd + 1) := by
    rw [hU, mul_pow, ← pow_mul, pow_succ, mul_comm 2 Kd]; ring
  calc (r₀ / 2)⁻¹ * ∑ k ∈ Finset.range (Kd + 1), A₀ * Θ ^ k
      ≤ (r₀ / 2)⁻¹ * ((Kd + 1) * (A₀ * (C₃ * U ^ 2) ^ Kd)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (r₀ / 2)⁻¹ * ((Kd + 1) *
        ((9 * c ^ 12 * (9 * r₀ / 8 + 1) * 2 * (c * U) * (ν * l * env) / (N ^ 2 * l ^ 2)) *
          (C₃ * U ^ 2) ^ Kd)) := by
        have h1 : A₀ ≤ 9 * c ^ 12 * (9 * r₀ / 8 + 1) * 2 * (c * U) * (ν * l * env) /
            (N ^ 2 * l ^ 2) := by
          refine hA₀le.trans ?_
          refine div_le_div_of_nonneg_right ?_ hNl.le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcLc (by positivity))
              (by positivity)
        gcongr
    _ = ((r₀ / 2)⁻¹ * ((Kd + 1) * (9 * c ^ 12 * (9 * r₀ / 8 + 1) * 2)) * c) *
        ((C₃ * U ^ 2) ^ Kd * U) *
          (ν * l * env) / (N ^ 2 * l ^ 2) := by ring
    _ = CA * (Lc * G ^ 3) ^ (2 * Kd + 1) * (ν * l * env) / (N ^ 2 * l ^ 2) := by grind

/-- Folding the packet velocity jet bound into `CU lg^CU R^j (CU N)^m ν θ_park`. -/
private theorem time_rates_site_grad_disp_ring_s_unq_4_aux_U1fold (c Cu c' : ℝ) (hc : 2 ≤ c)
    (hCu : 1 ≤ Cu) (hc' : 0 ≤ c')
    (Kx Mb m0b : ℕ) :
    ∃ CU : ℝ, 1 ≤ CU ∧ ∀ (lg N l ν env θP R : ℝ) (m' j : ℕ), 1 ≤ lg → 1 ≤ N → 1 ≤ l → l ≤ 2 ^ Mb →
    0 ≤ ν → 0 ≤ env →
      env ≤ 64 * θP → 0 ≤ R → m' ≤ Kx → j ≤ m0b + 1 →
        ν * l * (Cu * lg ^ Cu * env) * (N * l)⁻¹ * (Cu * lg ^ Cu * N * l) ^ (m' + 1) *
          (Layer.rowG c j * (c' * R) ^ j) ≤
          CU * lg ^ CU * R ^ j * (CU * N) ^ m' * (ν * θP) := by
  have hc1 : 1 ≤ c := by linarith
  set A : ℝ := 64 * Cu ^ (Kx + 2) * (2 ^ Mb) ^ (Kx + 1) * c ^ ((m0b + 3) ^ 2) *
      max 1 (c' ^ (m0b + 1)) with hA
  have hA1 : 1 ≤ A := by
    rw [hA]
    have h1 : (1 : ℝ) ≤ Cu ^ (Kx + 2) := one_le_pow₀ hCu
    have h2 : (1 : ℝ) ≤ (2 ^ Mb) ^ (Kx + 1) := one_le_pow₀ (one_le_pow₀ (by norm_num))
    have h3 : (1 : ℝ) ≤ c ^ ((m0b + 3) ^ 2) := one_le_pow₀ hc1
    have h4 : (1 : ℝ) ≤ max 1 (c' ^ (m0b + 1)) := le_max_left _ _
    calc (1 : ℝ) ≤ 64 * 1 * 1 * 1 * 1 := by norm_num
      _ ≤ 64 * Cu ^ (Kx + 2) * (2 ^ Mb) ^ (Kx + 1) * c ^ ((m0b + 3) ^ 2) *
          max 1 (c' ^ (m0b + 1)) := by
        gcongr
  set CU : ℝ := max A (Cu * (Kx + 2))
  have hCU1 : 1 ≤ CU := hA1.trans (le_max_left _ _)
  refine ⟨CU, hCU1, ?_⟩
  intro lg N l ν env θP R m' j hlg hN hl hlM hν henv hθ hR hm' hj
  have hlg0 : 0 < lg := by linarith
  have hl0 : 0 < l := by linarith
  have hN0 : 0 < N := by linarith
  have hCu0 : 0 ≤ Cu := zero_le_one.trans hCu
  have hθP : 0 ≤ θP := by linarith
  have hsplit : (N * l)⁻¹ * (Cu * lg ^ Cu * N * l) ^ (m' + 1) =
      (Cu * lg ^ Cu) ^ (m' + 1) * l ^ m' * N ^ m' := by
    cas
  have hlgpow : (lg ^ Cu) ^ (m' + 2) ≤ lg ^ CU := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlg0.le]
    apply Real.rpow_le_rpow_of_exponent_le hlg
    calc Cu * ((m' + 2 : ℕ) : ℝ) ≤ Cu * (Kx + 2) := by
          apply mul_le_mul_of_nonneg_left _ hCu0; exact_mod_cast (by omega : m' + 2 ≤ Kx + 2)
      _ ≤ CU := le_max_right _ _
  have hCupow : Cu ^ (m' + 2) ≤ Cu ^ (Kx + 2) := pow_le_pow_right₀ hCu (by omega)
  have hlpow : l ^ (m' + 1) ≤ (2 ^ Mb) ^ (Kx + 1) :=
    (pow_le_pow_left₀ hl0.le hlM _).trans (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by omega))
  have hrow : Layer.rowG c j ≤ c ^ ((m0b + 3) ^ 2) := by
    unfold Layer.rowG; exact pow_le_pow_right₀ hc1 (by nlinarith [hj])
  have hc'pow : c' ^ j ≤ max 1 (c' ^ (m0b + 1)) := by
    rcases le_or_gt c' 1 with h | h
    · exact (pow_le_one₀ hc' h).trans (le_max_left _ _)
    · exact (pow_le_pow_right₀ h.le hj).trans (le_max_right _ _)
  have henv2 : env ≤ 64 * θP := hθ
  have hLHS : ν * l * (Cu * lg ^ Cu * env) * (N * l)⁻¹ * (Cu * lg ^ Cu * N * l) ^ (m' + 1) *
      (Layer.rowG c j * (c' * R) ^ j) =
      (Cu ^ (m' + 2) * (lg ^ Cu) ^ (m' + 2) * l ^ (m' + 1) * (Layer.rowG c j * c' ^ j)) *
        R ^ j * N ^
        m' * (ν * env) := by
    rw [mul_assoc (ν * l * (Cu * lg ^ Cu * env)), hsplit, mul_pow c' R]; ring
  rw [hLHS]
  have hB : Cu ^ (m' + 2) * (lg ^ Cu) ^ (m' + 2) * l ^ (m' + 1) * (Layer.rowG c j * c' ^ j) ≤
      Cu ^ (Kx + 2) * lg ^ CU * (2 ^ Mb) ^ (Kx + 1) *
        (c ^ ((m0b + 3) ^ 2) * max 1 (c' ^ (m0b + 1))) := by
    have h0 : 0 ≤ Layer.rowG c j := by unfold Layer.rowG; positivity
    gcongr
  have hνenv : ν * env ≤ ν * (64 * θP) := mul_le_mul_of_nonneg_left henv2 hν
  calc Cu ^ (m' + 2) * (lg ^ Cu) ^ (m' + 2) * l ^ (m' + 1) * (Layer.rowG c j * c' ^ j) * R ^ j *
        N ^ m' * (ν * env)
      ≤ (Cu ^ (Kx + 2) * lg ^ CU * (2 ^ Mb) ^ (Kx + 1) *
        (c ^ ((m0b + 3) ^ 2) * max 1 (c' ^ (m0b + 1)))) * R ^ j * N ^ m' *
          (ν * (64 * θP)) := by gcongr
    _ = A * lg ^ CU * R ^ j * N ^ m' * (ν * θP) := by rw [hA]; ring
    _ ≤ CU * lg ^ CU * R ^ j * (CU * N) ^ m' * (ν * θP) := by
        have h1 : A ≤ CU := le_max_left _ _
        have h2 : N ^ m' ≤ (CU * N) ^ m' :=
          pow_le_pow_left₀ hN0.le (le_mul_of_one_le_left hN0.le hCU1) _
        gcongr

/-- The ring stream packet `PsiK_ring` in terms of the real and imaginary parts of `ARing`. -/
private theorem time_rates_site_grad_disp_ring_s_asm_3_aux_PsiK_eq (rg : RingGeom) (xc : R2) (N : ℝ)
    (φl : R2 → ℝ) (ϑ : ℝ) (g : R2 → ℝ) (K : ℕ) (x : R2) :
    Layer.PsiK_ring rg xc N φl ϑ g K x =
      (Layer.ARing rg xc N φl g K x).re * Real.cos (N * φl x + ϑ) -
        (Layer.ARing rg xc N φl g K x).im *
        Real.sin (N * φl x + ϑ) := by
  unfold Layer.PsiK_ring
  have hre : (Complex.exp (Complex.I * ((N * φl x + ϑ : ℝ) : ℂ))).re = Real.cos (N * φl x + ϑ) := by
    rw [mul_comm]; exact Complex.exp_ofReal_mul_I_re _
  have him : (Complex.exp (Complex.I * ((N * φl x + ϑ : ℝ) : ℂ))).im = Real.sin (N * φl x + ϑ) := by
    rw [mul_comm]; exact Complex.exp_ofReal_mul_I_im _
  rw [Complex.mul_re, hre, him]

/-- Node time rows of the ring packet velocity from rows of `1 / r` and of the amplitude. -/
private theorem time_rates_site_grad_disp_ring_s_asm_3_aux_vK_shp {a b : ℝ} (hab : a < b) {c : ℝ}
    (hc : 2 ≤ c) (rg : RingGeom) (xc : ℝ → R2) (N : ℝ)
    (φ : ℝ → R2 → ℝ) (ϑ : ℝ) (g : ℝ → R2 → ℝ) (K : ℕ) {jm mt : ℕ} {aA aw : ℝ → ℝ}
    (haA : ∀ t, 0 ≤ aA t) (haw : ∀ t, 0 ≤ aw t)
    {ΛA ΛT Λw Λ R : ℝ} (hΛA : 0 ≤ ΛA) (hΛA' : ΛA ≤ Λ) (hΛT : 0 ≤ ΛT) (hΛT' : ΛT ≤ Λ) (hΛw : 0 ≤ Λw)
    (hΛw' : Λw ≤ Λ)
    (hΛ1 : 1 ≤ Λ) (hR : 0 ≤ R)
    (hRA : Layer.NodeTimeRows (Icc a b) (fun s x ↦
      (Layer.ARing rg (xc s) N (φ s) (g s) K x).re) jm (mt + 1)
      (fun j m t ↦ aA t * ΛA ^ m * (Layer.rowG c j * R ^ j)))
    (hIA : Layer.NodeTimeRows (Icc a b) (fun s x ↦
      (Layer.ARing rg (xc s) N (φ s) (g s) K x).im) jm (mt + 1)
      (fun j m t ↦ aA t * ΛA ^ m * (Layer.rowG c j * R ^ j)))
    (hC : Layer.NodeTimeRows (Icc a b) (fun s x ↦ Real.cos (N * φ s x + ϑ)) jm (mt + 1)
      (fun j m _ ↦ 1 * ΛT ^ m * (Layer.rowG c j * R ^ j)))
    (hS : Layer.NodeTimeRows (Icc a b) (fun s x ↦ Real.sin (N * φ s x + ϑ)) jm (mt + 1)
      (fun j m _ ↦ 1 * ΛT ^ m * (Layer.rowG c j * R ^ j)))
    (hW : Layer.NodeTimeRows (Icc a b) (fun s x ↦ (rg.radN (xc s) x)⁻¹) jm mt (fun j m t ↦
      aw t * Λw ^ m * (Layer.rowG c j * R ^ j))) :
    ∀ k : Fin 2, Layer.NodeTimeRows (Icc a b) (fun s x ↦
      Layer.vKRing rg (xc s) N (φ s) ϑ (g s) K x k) jm mt
      (fun j m t ↦ (36 * c ^ 12 * (aw t * aA t) * Λ) * (4 * Λ) ^ m * (Layer.rowG c j * R ^ j)) := by
  intro k
  have hP1 := Layer.nodeRows_shp_mul hab hc haA (fun _ ↦ zero_le_one) hΛA hΛA' hΛT hΛT' hR le_rfl
      hR le_rfl hRA hC
  have hP2 := Layer.nodeRows_shp_mul hab hc haA (fun _ ↦ zero_le_one) hΛA hΛA' hΛT hΛT' hR le_rfl
      hR le_rfl hIA hS
  have hPsi : Layer.NodeTimeRows (Icc a b) (fun s x ↦
      Layer.PsiK_ring rg (xc s) N (φ s) ϑ (g s) K x) jm (mt + 1)
      (fun j m t ↦ (2 * (3 * c ^ 6 * aA t)) * (2 * Λ) ^ m * (Layer.rowG c j * R ^ j)) := by
    have h := Layer.nodeRows_sum_aux_sub hab hP1 hP2
    refine Layer.nodeRows_mono (Layer.nodeRows_sum_aux_congr h fun s x ↦
        (time_rates_site_grad_disp_ring_s_asm_3_aux_PsiK_eq _ _ _ _ _ _ _ _).symm)
      le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_
    simp only [mul_one]; ring
  set i : Fin 2 := if k = 0 then 1 else 0 with hi
  set cs : ℝ := if k = 0 then (1 : ℝ) else -1 with hcs
  have hpd0 := Layer.nodeRows_pd hab hPsi i
  have hpd : Layer.NodeTimeRows (Icc a b) (fun s x ↦
      pd i (Layer.PsiK_ring rg (xc s) N (φ s) ϑ (g s) K) x) jm mt
      (fun j m t ↦ (2 * (3 * c ^ 6 * aA t) * (2 * Λ)) * (2 * Λ) ^ m * (Layer.rowG c j * R ^ j)) :=
    Layer.nodeRows_mono hpd0 le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq (by rw [pow_succ]; ring)
  have h2Λ : Λw ≤ 2 * Λ := hΛw'.trans (by linarith)
  have hprod := Layer.nodeRows_shp_mul hab hc haw (fun t ↦ by
    have := haA t; positivity) hΛw h2Λ (by positivity) le_rfl
    hR le_rfl hR le_rfl hW hpd
  have hcm := Layer.nodeRows_const_mul hab hprod cs
  have habs : |cs| = 1 := by rw [hcs]; split_ifs <;> simp
  have hcomp : ∀ s x, Layer.vKRing rg (xc s) N (φ s) ϑ (g s) K x k =
      cs * ((rg.radN (xc s) x)⁻¹ * pd i (Layer.PsiK_ring rg (xc s) N (φ s) ϑ (g s) K) x) := by
    intro s x
    fin_cases k <;> simp [hcs, hi, Layer.vKRing, perpGrad, e, PiLp.smul_apply,
        PiLp.add_apply, PiLp.neg_apply]
  refine Layer.nodeRows_mono (Layer.nodeRows_sum_aux_congr hcm fun s x ↦ (hcomp s x).symm)
      le_rfl le_rfl ?_
  intro j _ m _ t _
  rw [habs, one_mul]
  have e1 : 3 * c ^ 6 * (aw t * (2 * (3 * c ^ 6 * aA t) * (2 * Λ))) * (2 * (2 * Λ)) ^ m =
      (36 * c ^ 12 * (aw t * aA t) * Λ) * (4 * Λ) ^ m := by ring
  exact le_of_eq (by rw [e1])

/-- Node time rows of the ring packet velocity with the combined rates. -/
private theorem time_rates_site_grad_disp_ring_s_asm_3_aux_U1core {a b : ℝ} (hab : a < b) {c : ℝ}
    (hc : 2 ≤ c) (rg : RingGeom) (xc : ℝ → R2) (N : ℝ)
    (φ : ℝ → R2 → ℝ) (ϑ : ℝ) (g : ℝ → R2 → ℝ) (K : ℕ) {jm mt : ℕ}
    {aA : ℝ → ℝ} (haA : ∀ t, 0 ≤ aA t) {ΛA RA : ℝ} (hΛA : 0 ≤ ΛA) (hRA : 0 ≤ RA)
    (hRe : Layer.NodeTimeRows (Icc a b) (fun s x ↦
      (Layer.ARing rg (xc s) N (φ s) (g s) K x).re) jm (mt + 1)
      (fun j m t ↦ aA t * ΛA ^ m * (Layer.rowG c j * RA ^ j)))
    (hIm : Layer.NodeTimeRows (Icc a b) (fun s x ↦
      (Layer.ARing rg (xc s) N (φ s) (g s) K x).im) jm (mt + 1)
      (fun j m t ↦ aA t * ΛA ^ m * (Layer.rowG c j * RA ^ j)))
    {ΛT RT : ℝ} (hΛT : 0 ≤ ΛT) (hRT : 0 ≤ RT)
    (hC : Layer.NodeTimeRows (Icc a b) (fun s x ↦ Real.cos (N * φ s x + ϑ)) jm (mt + 1)
      (fun j m _ ↦ ΛT ^ m * (Layer.rowG c j * RT ^ j)))
    (hS : Layer.NodeTimeRows (Icc a b) (fun s x ↦ Real.sin (N * φ s x + ϑ)) jm (mt + 1)
      (fun j m _ ↦ ΛT ^ m * (Layer.rowG c j * RT ^ j)))
    {aw Λw Rw : ℝ} (haw : 0 ≤ aw) (hΛw : 0 ≤ Λw) (hRw : 0 ≤ Rw)
    (hW : Layer.NodeTimeRows (Icc a b) (fun s x ↦ (rg.radN (xc s) x)⁻¹) jm mt (fun j m _ ↦
      aw * Λw ^ m * (Layer.rowG c j * Rw ^ j))) :
    ∀ k : Fin 2, Layer.NodeTimeRows (Icc a b) (fun s x ↦
      Layer.vKRing rg (xc s) N (φ s) ϑ (g s) K x k) jm mt
      (fun j m t ↦ (36 * c ^ 12 * (aw * aA t) * max (max ΛA ΛT) (max Λw 1)) *
        (4 * max (max ΛA ΛT) (max Λw 1)) ^ m * (Layer.rowG c j * max (max RA RT) Rw ^ j)) := by
  set Λ : ℝ := max (max ΛA ΛT) (max Λw 1)
  set R : ℝ := max (max RA RT) Rw
  have hΛ1 : 1 ≤ Λ := (le_max_right _ _).trans (le_max_right _ _)
  have hΛA' : ΛA ≤ Λ := (le_max_left _ _).trans (le_max_left _ _)
  have hΛT' : ΛT ≤ Λ := (le_max_right _ _).trans (le_max_left _ _)
  have hΛw' : Λw ≤ Λ := (le_max_left _ _).trans (le_max_right _ _)
  have hRA' : RA ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hRT' : RT ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  have hRw' : Rw ≤ R := le_max_right _ _
  have hR0 : 0 ≤ R := hRA.trans hRA'
  have hRe' := Layer.nodeRows_shp_regrade hc haA (fun t _ ↦ le_rfl) hΛA le_rfl hRA hRA' hRe
  have hIm' := Layer.nodeRows_shp_regrade hc haA (fun t _ ↦ le_rfl) hΛA le_rfl hRA hRA' hIm
  have hC1 : Layer.NodeTimeRows (Icc a b) (fun s x ↦ Real.cos (N * φ s x + ϑ)) jm (mt + 1)
      (fun j m _ ↦ (1 : ℝ) * ΛT ^ m * (Layer.rowG c j * RT ^ j)) :=
    Layer.nodeRows_mono hC le_rfl le_rfl fun _ _ _ _ _ _ ↦ by rw [one_mul]
  have hS1 : Layer.NodeTimeRows (Icc a b) (fun s x ↦ Real.sin (N * φ s x + ϑ)) jm (mt + 1)
      (fun j m _ ↦ (1 : ℝ) * ΛT ^ m * (Layer.rowG c j * RT ^ j)) :=
    Layer.nodeRows_mono hS le_rfl le_rfl fun _ _ _ _ _ _ ↦ by rw [one_mul]
  have hC' := Layer.nodeRows_shp_regrade hc (fun _ ↦ zero_le_one) (fun t _ ↦ le_rfl) hΛT
      le_rfl hRT hRT' hC1
  have hS' := Layer.nodeRows_shp_regrade hc (fun _ ↦ zero_le_one) (fun t _ ↦ le_rfl) hΛT
      le_rfl hRT hRT' hS1
  have hW' := Layer.nodeRows_shp_regrade hc (fun _ ↦ haw) (fun t _ ↦ le_rfl) hΛw le_rfl hRw hRw' hW
  exact time_rates_site_grad_disp_ring_s_asm_3_aux_vK_shp hab hc rg xc N φ ϑ g K haA (fun _ ↦ haw)
      hΛA hΛA' hΛT hΛT' hΛw hΛw' hΛ1 hR0
    hRe' hIm' hC' hS' hW'

/-- Node time rows of the packet velocities with explicit constants. -/
private theorem time_rates_site_grad_disp_ring_s_asm_3_aux_U1nat (g : RingGeom)
    (Pr : Layer.Profiles)
    (β Cg : ℝ) (hCg : 0 ≤ Cg)
    (Kd Kx : ℕ) :
    ∃ c : ℝ, 2 ≤ c ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B)
      (K' : Layer.S4Const) (Nprev : ℝ),
      Layer.RecipeHyp p R K' Nprev Cg → Layer.AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), Layer.BgTimeDataRing κ p B K' i L → K'.P ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      Kx + 2 + 2 * Kd ≤ 2 * p.M + 3 →
      ∀ (n : ℕ), 1 ≤ n → n ≤ p.M → ∀ (l : ℕ), 1 ≤ l → ∀ (q k : Fin 2),
      ∀ (Λc Rc : ℝ), Λc = ((c * Real.log p.N ^ c * Layer.lamPow p 1) *
        (432 * c ^ 18 * 4 ^ (Kx + 2 + 2 * Kd) * (2 * (p.gauge Cg ^ 2) * K'.P)) *
          (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (Kx + 2 + 2 * Kd) * 1)) →
        Rc = (36 * c ^ 13 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * (L + bbar * B.sigma κ)) →
      ∀ (ag aφ ρr ρw ρrad A₀ Θ : ℝ → ℝ),
        ag = (fun t ↦ |B.nu κ p.N * l| * (c * Real.log p.N ^ c * max 0 (Layer.envScale p R n t))) →
        aφ = (fun t ↦ (l : ℝ) * ‖R.xiN t‖) →
        ρr = (fun t ↦ (p.N ^ 2 * (l : ℝ) ^ 2 * ‖R.xiN t‖ ^ 2)⁻¹) →
        ρw = (fun _ ↦ (g.r₀ / 2)⁻¹) → ρrad = (fun _ ↦ 9 * g.r₀ / 8 + 1) →
        A₀ = (fun t ↦ 3 * c ^ 6 * (3 * c ^ 6 * (ρrad t * ag t) * ρr t)) →
        Θ = (fun t ↦ ρr t * (4 * 8 ^ Kd * Λc + 9 * c ^ 6 * p.N * aφ t) *
          (6 * c ^ 6 * (4 * 8 ^ Kd * Λc) + 9 * c ^ 12 * ρw t)) →
      ∀ (Λ : ℝ), Λ = max (max (4 * 8 ^ Kd * Λc)
            (3 * c ^ 6 * 2 ^ (Kx + 1 + 1) *
              (1 + |Analysis.slotPhase q| + |p.N * (l : ℝ)| * p.gammaStar) *
              max (max (2 * (p.gauge Cg ^ 2) * K'.P) 1) 1))
          (max (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (Kx + 1) * 1) 1) →
        Layer.NodeTimeRows (Icc t₁ B.τ)
          (fun s x ↦ Layer.vKRing g (B.xc s) p.N (Layer.phiL l (R.X s)) (Analysis.slotPhase q)
            ((Layer.piece Pr p R Nprev n).om.g l q s) Kd x k)
          (i + 1) (Kx + 1)
          (fun j m t ↦
            (36 * c ^ 12 * ((g.r₀ / 2)⁻¹ * ∑ k' ∈ Finset.range (Kd + 1), A₀ t * Θ t ^ k') * Λ) *
            (4 * Λ) ^ m *
            (Layer.rowG c j * Rc ^ j)) := by
  classical
  by_cases hβr : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨2, le_rfl, 0, ?_⟩
    intro p hpβ; intros
    exact absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβr
  obtain ⟨c₁, hc₁, N₁, hdX⟩ := Layer.nodeRows_dX_recipe_split_ring g β Cg
  obtain ⟨c₂, hc₂, N₂, hgs⟩ := Layer.nodeRows_gradSqInv_recipe_split_ring g β Cg
  obtain ⟨c₄, hc₄, N₄, -, hjet⟩ := Layer.timeRows_nodeJets_ring g Pr β Cg hCg
  set c : ℝ := max (max c₁ c₂) (max c₄ 2)
  have hc2 : 2 ≤ c := (le_max_right _ _).trans (le_max_right _ _)
  have hc1c : c₁ ≤ c := (le_max_left _ _).trans (le_max_left _ _)
  have hc2c : c₂ ≤ c := (le_max_right _ _).trans (le_max_left _ _)
  have hc4c : c₄ ≤ c := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨c, hc2, max (max N₁ N₂) N₄, ?_⟩
  intro p hpβ hN κ B R K' Nprev hH hA i L hbg hPL t₁ bbar ht₁ ht₁τ hamp hK n hn hnM l hl q
      k Λc Rc hΛc hRc
    ag aφ ρr ρw ρrad A₀ Θ hag haφ hρr hρw hρrad hA₀ hΘ Λ hΛ
  have hN1 : N₁ ≤ p.N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ p.N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN4 : N₄ ≤ p.N := le_trans (le_max_right _ _) hN
  have hG := hH.gauge
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1' : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hNp1 : 1 ≤ Nprev := hG.Nprev.1
  have htIn : B.tIn ≤ t₁ := le_trans (le_add_of_nonneg_right (inv_nonneg.2 (by linarith))) ht₁
  have hJsub : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc htIn le_rfl
  have hg1 : 1 ≤ p.gauge Cg := le_trans hG.Aflat.1 hG.Aflat.2
  have hMXb : ∀ s ∈ Icc B.tIn B.τ, ‖R.Xt s‖ ≤ p.gauge Cg ^ 2 :=
    Layer.Xt_le_gauge_ring g Cg p R K' Nprev hH
  have hMX1 : 1 ≤ p.gauge Cg ^ 2 := one_le_pow₀ hg1
  have hP1 : 1 ≤ K'.P := K'.P_one
  have hL0 : 0 ≤ L := le_trans (zero_le_one.trans hP1) hPL
  have hL1 : 1 ≤ L := hP1.trans hPL
  have hX := Layer.shearDecomp_node_rows_ring_s_pot_3_aux_bridgeX p R K'
      (by linarith : (1 : ℝ) ≤ c₁)
      hc1c hMX1 hP1 hL0
    (hdX p hpβ hN1 R K' Nprev hH hA i L hbg hPL t₁ bbar ht₁ ht₁τ hamp _ hMXb hMX1)
  have hGr := Layer.shearDecomp_node_rows_ring_s_pot_3_aux_bridgeGrad p R K'
      (by linarith : (1 : ℝ) ≤ c₂) hc2c hMX1 hP1 hL0
    (hgs p hpβ hN2 R K' Nprev hH hA i L hbg hPL t₁ bbar ht₁ ht₁τ hamp _ hMXb hMX1)
  have hXi := Layer.shearDecomp_node_rows_ring_s_pot_3_aux_bridgeXi Pr β Cg p hpβ R K' Nprev hH
  have hν : 0 ≤ B.nu κ p.N := (Layer.piece_size_om_aux_nu p B.toBackground K' Nprev Cg hG).1
  have hbbar : 0 ≤ bbar := by
    have h := hamp 0 (Nat.zero_le _) t₁ (left_mem_Icc.2 ht₁τ.le)
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hLb : 0 ≤ L + bbar * B.sigma κ := by positivity
  have henv : ∀ t ∈ Icc t₁ B.τ, 0 ≤ Layer.envScale p R n t := by
    intro t ht
    have h1 : 0 ≤ R.growth t := (hA t (hJsub ht)).1
    have h2 : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
    unfold Layer.envScale
    exact mul_nonneg (mul_nonneg h1 h2) (Real.rpow_nonneg hNpos.le _)
  have hJ := (Layer.piece_jointSmooth_ring Pr β Cg p hpβ R K' Nprev hH n hn l q).2.1
  have hPiece := Layer.shearDecomp_node_rows_ring_s_pot_3_aux_bridgePiece Pr p R Nprev htIn hc₄ hc4c
      hlog hN1' hLb henv hJ
    (fun w hw j' hj' t ht ↦
      ((hjet p hpβ hN4 R K' Nprev hH hA i L hbg hPL t₁ bbar ht₁ ht₁τ hamp n hn hnM
        l q w hw j' hj' t ht).1).2)
  have hK' : (Kx + 2) + 2 * Kd ≤ 2 * p.M + 3 := by omega
  obtain ⟨hΛc1, hRc0, _, _, _, hA₀0, hΘ0, -, hRe, hIm⟩ :=
    Layer.timeRows_nodeColumn_ring_s_unq_4_aux_AKpkgMT g Pr Cg c hc2 Kd p R K' Nprev hH i L hbg hPL
      t₁ bbar ht₁ ht₁τ
      hamp (Kx + 2) hK' _ hX hGr hXi n hn l hl q hPiece Λc Rc hΛc hRc ag aφ ρr ρw ρrad A₀ Θ hag haφ
        hρr hρw hρrad hA₀ hΘ
  have hW := Layer.shearDecomp_node_rows_ring_s_for_3_aux_weightRows hbg hH.wf hPL hc2
      htIn ht₁τ (Kx + 1)
  have hXs : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ R.X z.1 z.2) (Icc t₁ B.τ ×ˢ univ) :=
    (Layer.timeRows_layerSums_ring_s_unq_1_aux_X R hH.wf).mono (Set.prod_mono hJsub le_rfl)
  have hX0 : ∀ s ∈ Icc t₁ B.τ, R.X s 0 = 0 := fun s hs ↦ (hXi s (hJsub hs)).1
  have hγ1 : 1 ≤ p.gammaStar := (hXi t₁ (hJsub (left_mem_Icc.2 ht₁τ.le))).2.2.2.2.1.one_le_γ
  have hξM : ∀ t ∈ Icc t₁ B.τ, ‖R.xiN t‖ ≤ p.gammaStar := by
    intro t ht
    have h := (hH.stretch t (hJsub ht)).2
    have hψ : 0 < p.psi0 := by
      by_contra hn
      push Not at hn
      have : p.gammaStar ≤ 0 := by
        unfold Layer.LayerParams.gammaStar; exact div_nonpos_of_nonneg_of_nonpos (by norm_num) hn
      linarith
    have e : 6.5 / p.psi0 = 0.65 * p.gammaStar := by
      unfold Layer.LayerParams.gammaStar; field_simp; ring
    rw [e] at h
    nlinarith
  obtain ⟨hCos, hSin⟩ := Layer.coMovingBallRows_ring_s_asm_6_aux_trigNodeRows ht₁τ hc2 p.N (l : ℝ)
      (Analysis.slotPhase q)
    (ΛX := 2 * (p.gauge Cg ^ 2) * K'.P) (Rr := L + K'.P ^ 2)
      (Mξ := p.gammaStar) (by positivity) (by positivity) (by linarith)
    (fun t ↦ norm_nonneg _) hξM hXs hX0 (fun d ↦ hX.2.2.2.2 (Kx + 1) d)
  have hP2L : K'.P ^ 2 ≤ L := hbg.planar.P2_le
  obtain ⟨-, -, hRφ, -, -, hRw⟩ :=
    Layer.shearDecomp_node_rows_ring_s_for_3_aux_rates g hc2 hL1 hP2L hbbar hσ0 (σ := B.sigma κ)
  have haA0 : ∀ t, 0 ≤ ∑ k' ∈ Finset.range (Kd + 1), A₀ t * Θ t ^ k' := fun t ↦
    Finset.sum_nonneg fun k' _ ↦ mul_nonneg (hA₀0 t) (pow_nonneg (hΘ0 t) _)
  have hcore := time_rates_site_grad_disp_ring_s_asm_3_aux_U1core ht₁τ hc2 g (fun s ↦ B.xc s) p.N
      (fun s ↦ Layer.phiL l (R.X s))
    (Analysis.slotPhase q) (fun s ↦ (Layer.piece Pr p R Nprev n).om.g l q s) Kd haA0
      (by positivity) hRc0 hRe hIm
    (ΛT := 3 * c ^ 6 * 2 ^ (Kx + 1 + 1) *
      (1 + |Analysis.slotPhase q| + |p.N * (l : ℝ)| * p.gammaStar) *
      max (max (2 * (p.gauge Cg ^ 2) * K'.P) 1) 1)
    (RT := L + K'.P ^ 2) (by positivity) (by positivity) hCos hSin
    (aw := (g.r₀ / 2)⁻¹) (Λw := 36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (Kx + 1) * 1)
      (Rw := 3 * c ^ 6 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * L)
    (by have := g.r₀_pos; positivity) (by have := g.r₀_pos; positivity)
      (by have := g.r₀_pos; positivity) hW k
  have hmaxR : max (max Rc (L + K'.P ^ 2)) (3 * c ^ 6 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * L) =
      Rc := by
    cas
  rw [hmaxR, ← hΛ] at hcore
  refine Layer.nodeRows_mono hcore le_rfl le_rfl fun j _ m _ t _ ↦ le_of_eq ?_
  ring

set_option maxHeartbeats 400000 in
-- 223798 heartbeats: 20 `positivity`, 6 `nlinarith`; 97-line proof, 15-line statement
/-- The combined rate `Λ` is at most `CΛ lg^(c+4Cg) N l`. -/
private theorem time_rates_site_grad_disp_ring_s_asm_3_aux_Lam_le (c r₀ Cg : ℝ)
    (hc : 2 ≤ c) (hr : 0 < r₀)
    (hCg : 0 ≤ Cg) (Kd Kx : ℕ) :
    ∃ CΛ : ℝ, 1 ≤ CΛ ∧ ∀ (lg N l lam1 P γ sφ : ℝ), 1 ≤ lg → 1 ≤ N → 1 ≤ l → 0 ≤ lam1 → lam1 ≤ N →
    1 ≤ P → P ≤ lg ^ Cg →
      1 ≤ γ → γ ≤ lg ^ Cg → |sφ| ≤ 2 →
      max
        (max
          (4 * 8 ^ Kd * ((c * lg ^ c * lam1) *
            (432 * c ^ 18 * 4 ^ (Kx + 2 + 2 * Kd) * (2 * ((lg ^ Cg) ^ 2) * P)) *
            (36 * c ^ 12 * (2 * r₀⁻¹ * (9 * r₀ / 8 + 1)) * 4 ^ (Kx + 2 + 2 * Kd) * 1)))
          (3 * c ^ 6 * 2 ^ (Kx + 1 + 1) * (1 + |sφ| + |N * l| * γ) *
            max (max (2 * ((lg ^ Cg) ^ 2) * P) 1) 1))
        (max (36 * c ^ 12 * (2 * r₀⁻¹ * (9 * r₀ / 8 + 1)) * 4 ^ (Kx + 1) * 1) 1) ≤
          CΛ * lg ^ (c + 4 * Cg) * N * l := by
  set kw : ℝ := 2 * r₀⁻¹ * (9 * r₀ / 8 + 1)
  set C1 : ℝ :=
    4 * 8 ^ Kd * (c * (432 * c ^ 18 * 4 ^ (Kx + 2 + 2 * Kd) * 2) *
        (36 * c ^ 12 * kw * 4 ^ (Kx + 2 + 2 * Kd) * 1)) with hC1
  set C2 : ℝ := 3 * c ^ 6 * 2 ^ (Kx + 1 + 1) * 4 * 2 with hC2
  set C3 : ℝ := 36 * c ^ 12 * kw * 4 ^ (Kx + 1) * 1 + 1 with hC3
  have hc0 : 0 ≤ c := by linarith
  refine ⟨C1 + C2 + C3, ?_, ?_⟩
  · have : 0 ≤ C1 := by rw [hC1]; positivity
    have : 0 ≤ C2 := by rw [hC2]; positivity
    have h36 : 0 ≤ 36 * c ^ 12 * kw * 4 ^ (Kx + 1) * 1 := by positivity
    have : 1 ≤ C3 := by rw [hC3]; linarith
    linarith
  intro lg N l lam1 P γ sφ hlg hN hl _ hlam1 hP1 hP _ hγ hsφ
  have hlg0 : 0 ≤ lg := by linarith
  have hL1 : 1 ≤ lg ^ Cg := Real.one_le_rpow hlg hCg
  have hLc1 : 1 ≤ lg ^ c := Real.one_le_rpow hlg hc0
  have hE : lg ^ (c + 4 * Cg) = lg ^ c * (lg ^ Cg) ^ 4 := by
    rw [Real.rpow_add (by linarith), show (4 : ℝ) * Cg = Cg * ((4 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_mul_natCast hlg0]
  set G : ℝ := lg ^ Cg
  have hG1 : 1 ≤ G := hL1
  have hE1 : 1 ≤ lg ^ (c + 4 * Cg) := Real.one_le_rpow hlg (by positivity)
  have hNl : 1 ≤ N * l := one_le_mul_of_one_le_of_one_le hN hl
  have hbig : 1 ≤ lg ^ (c + 4 * Cg) * N * l := by
    have := one_le_mul_of_one_le_of_one_le hE1 hNl; linarith [this, show lg ^ (c + 4 * Cg) * N * l =
        lg ^ (c + 4 * Cg) * (N * l) by ring]
  have h1 :
      4 * 8 ^ Kd * ((c * lg ^ c * lam1) *
        (432 * c ^ 18 * 4 ^ (Kx + 2 + 2 * Kd) * (2 * (G ^ 2) * P)) *
        (36 * c ^ 12 * kw * 4 ^ (Kx + 2 + 2 * Kd) * 1)) ≤ C1 * lg ^ (c + 4 * Cg) * N * l := by
    rw [hE, hC1]
    have hG2P : G ^ 2 * P ≤ G ^ 4 := by
      have : P ≤ G := hP
      have hG0 : 0 ≤ G := by linarith
      nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ P) this 1, sq_nonneg G,
          mul_nonneg (sq_nonneg G) hG0]
    have hx : lg ^ c * lam1 * (G ^ 2 * P) ≤ lg ^ c * (G ^ 4) * N * l := by
      calc lg ^ c * lam1 * (G ^ 2 * P) ≤ lg ^ c * N * G ^ 4 := by
            have := mul_le_mul hlam1 hG2P (by positivity) (by linarith)
            calc lg ^ c * lam1 * (G ^ 2 * P) = lg ^ c * (lam1 * (G ^ 2 * P)) := by ring
              _ ≤ lg ^ c * (N * G ^ 4) := mul_le_mul_of_nonneg_left this (by positivity)
              _ = lg ^ c * N * G ^ 4 := by ring
        _ = lg ^ c * G ^ 4 * N * 1 := by ring
        _ ≤ lg ^ c * G ^ 4 * N * l := mul_le_mul_of_nonneg_left hl (by positivity)
    calc 4 * 8 ^ Kd * ((c * lg ^ c * lam1) *
        (432 * c ^ 18 * 4 ^ (Kx + 2 + 2 * Kd) * (2 * (G ^ 2) * P)) *
          (36 * c ^ 12 * kw * 4 ^ (Kx + 2 + 2 * Kd) * 1))
        = (4 * 8 ^ Kd * (c * (432 * c ^ 18 * 4 ^ (Kx + 2 + 2 * Kd) * 2) *
          (36 * c ^ 12 * kw * 4 ^ (Kx + 2 + 2 * Kd) * 1))) *
            (lg ^ c * lam1 * (G ^ 2 * P)) := by ring
      _ ≤ (4 * 8 ^ Kd * (c * (432 * c ^ 18 * 4 ^ (Kx + 2 + 2 * Kd) * 2) *
          (36 * c ^ 12 * kw * 4 ^ (Kx + 2 + 2 * Kd) * 1))) *
            (lg ^ c * (G ^ 4) * N * l) := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = _ := by ring
  have h2 : 3 * c ^ 6 * 2 ^ (Kx + 1 + 1) * (1 + |sφ| + |N * l| * γ) *
      max (max (2 * (G ^ 2) * P) 1) 1 ≤
      C2 * lg ^ (c + 4 * Cg) * N * l := by
    rw [hE, hC2]
    have habs : |N * l| = N * l := abs_of_pos (by positivity)
    have hA : 1 + |sφ| + |N * l| * γ ≤ 4 * (N * l) * G := by
      rw [habs]
      have : (3 : ℝ) ≤ 3 * (N * l) * G := by nlinarith [one_le_mul_of_one_le_of_one_le hNl hG1]
      nlinarith [mul_le_mul_of_nonneg_left hγ (by positivity : (0 : ℝ) ≤ N * l)]
    have hB : max (max (2 * (G ^ 2) * P) 1) 1 ≤ 2 * G ^ 3 := by
      have hGP : 2 * G ^ 2 * P ≤ 2 * G ^ 3 := by
        nlinarith [hP, sq_nonneg G, mul_nonneg (sq_nonneg G) (by linarith : (0 : ℝ) ≤ G)]
      have h13 : (1 : ℝ) ≤ 2 * G ^ 3 := by nlinarith [one_le_pow₀ (M₀ := ℝ) hG1 (n := 3)]
      exact max_le (max_le hGP h13) h13
    calc 3 * c ^ 6 * 2 ^ (Kx + 1 + 1) * (1 + |sφ| + |N * l| * γ) * max (max (2 * (G ^ 2) * P) 1) 1
        ≤ 3 * c ^ 6 * 2 ^ (Kx + 1 + 1) * (4 * (N * l) * G) * (2 * G ^ 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hA (by positivity)) hB (by positivity)
            (by positivity)
      _ = (3 * c ^ 6 * 2 ^ (Kx + 1 + 1) * 4 * 2) * (1 * G ^ 4 * N * l) := by ring
      _ ≤ (3 * c ^ 6 * 2 ^ (Kx + 1 + 1) * 4 * 2) * (lg ^ c * G ^ 4 * N * l) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hLc1 (by positivity)) (by linarith)) (by linarith)
      _ = _ := by ring
  have h3 : max (36 * c ^ 12 * kw * 4 ^ (Kx + 1) * 1) 1 ≤ C3 * lg ^ (c + 4 * Cg) * N * l := by
    rw [hC3]
    have hm : max (36 * c ^ 12 * kw * 4 ^ (Kx + 1) * 1) 1 ≤
        36 * c ^ 12 * kw * 4 ^ (Kx + 1) * 1 + 1 :=
      max_le (by linarith)
        (by linarith [(by positivity : (0 : ℝ) ≤ 36 * c ^ 12 * kw * 4 ^ (Kx + 1) * 1)])
    have h0 : 0 ≤ 36 * c ^ 12 * kw * 4 ^ (Kx + 1) * 1 + 1 := by positivity
    calc max (36 * c ^ 12 * kw * 4 ^ (Kx + 1) * 1) 1 ≤ (36 * c ^ 12 * kw * 4 ^ (Kx + 1) * 1 + 1) *
          1 := by linarith
      _ ≤ (36 * c ^ 12 * kw * 4 ^ (Kx + 1) * 1 + 1) * (lg ^ (c + 4 * Cg) * N * l) :=
        mul_le_mul_of_nonneg_left hbig h0
      _ = _ := by ring
  have hC10 : 0 ≤ C1 * lg ^ (c + 4 * Cg) * N * l := by rw [hC1]; positivity
  have hC20 : 0 ≤ C2 * lg ^ (c + 4 * Cg) * N * l := by rw [hC2]; positivity
  have hC30 : 0 ≤ C3 * lg ^ (c + 4 * Cg) * N * l := by rw [hC3]; positivity
  refine max_le (max_le (h1.trans ?_) (h2.trans ?_)) (h3.trans ?_) <;> nlinarith

/-- Combining the amplitude and rate bounds of the packet velocity. -/
private theorem time_rates_site_grad_disp_ring_s_asm_3_aux_U1comb2 (c Cg CA CΛ : ℝ) (hc : 2 ≤ c)
    (hCg : 0 ≤ Cg) (hCA : 0 ≤ CA) (hCΛ : 1 ≤ CΛ)
    (Kd : ℕ) : ∃ Cu : ℝ, 1 ≤ Cu ∧ ∀ (lg N l ν env S Λ : ℝ) (m : ℕ), 1 ≤ lg → 1 ≤ N → 1 ≤ l → 0 ≤ ν →
    0 ≤ env → 0 ≤ Λ →
      S ≤ CA * (lg ^ c * (lg ^ Cg) ^ 3) ^ (2 * Kd + 1) * (ν * l * env) / (N ^ 2 * l ^ 2) →
      Λ ≤ CΛ * lg ^ (c + 4 * Cg) * N * l →
      36 * c ^ 12 * S * Λ * (4 * Λ) ^ m ≤ ν * l * (Cu * lg ^ Cu * env) * (N * l)⁻¹ *
        (Cu * lg ^ Cu * N * l) ^ m := by
  set e1 : ℝ := (c + 3 * Cg) * (2 * Kd + 1) + (c + 4 * Cg) with he1
  set Cu : ℝ := max (max (36 * c ^ 12 * CA * CΛ) (4 * CΛ)) (max e1 1)
  have hCu1 : 1 ≤ Cu := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨Cu, hCu1, ?_⟩
  intro lg N l ν env S Λ m hlg hN hl hν henv hΛ0 hS hΛ
  have hlg0 : 0 ≤ lg := by linarith
  have hNl0 : 0 < N * l := by positivity
  have hU : (lg ^ c * (lg ^ Cg) ^ 3) ^ (2 * Kd + 1) * lg ^ (c + 4 * Cg) = lg ^ e1 := by
    have h3 : (lg ^ Cg) ^ 3 = lg ^ (Cg * 3) := by
      rw [show (Cg * 3 : ℝ) = Cg * ((3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_mul_natCast hlg0]
    rw [h3, ← Real.rpow_add (by linarith), ← Real.rpow_mul_natCast hlg0,
        ← Real.rpow_add (by linarith), he1]
    congr 1; push_cast; ring
  have hlgCu : lg ^ e1 ≤ lg ^ Cu :=
    Real.rpow_le_rpow_of_exponent_le hlg ((le_max_left _ _).trans (le_max_right _ _))
  have hlge : lg ^ (c + 4 * Cg) ≤ lg ^ Cu :=
    Real.rpow_le_rpow_of_exponent_le hlg
      ((show c + 4 * Cg ≤
        e1 by rw [he1]; nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ c + 3 * Cg)
               (by positivity : (0 : ℝ) ≤ 2 * (Kd : ℝ) + 1)]).trans
      ((le_max_left _ _).trans (le_max_right _ _)))
  have hK1 : 36 * c ^ 12 * CA * CΛ ≤ Cu := (le_max_left _ _).trans (le_max_left _ _)
  have hK2 : 4 * CΛ ≤ Cu := (le_max_right _ _).trans (le_max_left _ _)
  have hgr : 4 * Λ ≤ Cu * lg ^ Cu * N * l := by
    calc 4 * Λ ≤ 4 * (CΛ * lg ^ (c + 4 * Cg) * N * l) := by linarith
      _ = (4 * CΛ) * lg ^ (c + 4 * Cg) * (N * l) := by ring
      _ ≤ Cu * lg ^ Cu * (N * l) := by
          refine mul_le_mul_of_nonneg_right
              (mul_le_mul hK2 hlge (Real.rpow_nonneg hlg0 _) (by linarith)) hNl0.le
      _ = Cu * lg ^ Cu * N * l := by ring
  have hgrm : (4 * Λ) ^ m ≤ (Cu * lg ^ Cu * N * l) ^ m := pow_le_pow_left₀ (by positivity) hgr m
  have hamp : 36 * c ^ 12 * S * Λ ≤ ν * l * (Cu * lg ^ Cu * env) * (N * l)⁻¹ := by
    have hSΛ :
        S * Λ ≤ (CA * (lg ^ c * (lg ^ Cg) ^ 3) ^ (2 * Kd + 1) * (ν * l * env) / (N ^ 2 * l ^ 2)) *
        (CΛ * lg ^ (c + 4 * Cg) * N * l) := by
      rcases le_or_gt 0 S with hS0 | hS0
      · exact mul_le_mul hS hΛ hΛ0 ((hS0.trans hS))
      · have : S * Λ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hS0.le hΛ0
        exact this.trans (by positivity)
    have hrhs : (CA * (lg ^ c * (lg ^ Cg) ^ 3) ^ (2 * Kd + 1) * (ν * l * env) / (N ^ 2 * l ^ 2)) *
        (CΛ * lg ^ (c + 4 * Cg) * N * l) = (CA * CΛ) * lg ^ e1 * (ν * l * env) * (N * l)⁻¹ := by
      grind
    calc 36 * c ^ 12 * S * Λ = 36 * c ^ 12 * (S * Λ) := by ring
      _ ≤ 36 * c ^ 12 * ((CA * CΛ) * lg ^ e1 * (ν * l * env) * (N * l)⁻¹) := by
          rw [← hrhs]; exact mul_le_mul_of_nonneg_left hSΛ (by positivity)
      _ ≤ 36 * c ^ 12 * ((CA * CΛ) * lg ^ Cu * (ν * l * env) * (N * l)⁻¹) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hlgCu (by positivity)) (by positivity)) (by positivity))
              (by positivity)
      _ = ν * l * ((36 * c ^ 12 * CA * CΛ) * lg ^ Cu * env) * (N * l)⁻¹ := by ring
      _ ≤ ν * l * (Cu * lg ^ Cu * env) * (N * l)⁻¹ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hK1 (Real.rpow_nonneg hlg0 _)) henv) (by positivity))
              (by positivity)
  calc 36 * c ^ 12 * S * Λ * (4 * Λ) ^ m ≤ (ν * l * (Cu * lg ^ Cu * env) * (N * l)⁻¹) *
        (Cu * lg ^ Cu * N * l) ^ m := by
        rcases le_or_gt 0 (36 * c ^ 12 * S * Λ) with h0 | h0
        · exact mul_le_mul hamp hgrm (by positivity) (h0.trans hamp)
        · exact (mul_nonpos_of_nonpos_of_nonneg h0.le (by positivity)).trans (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 400000 in
-- 240587 heartbeats: 4 `nlinarith`, 4 `linarith`, 3 `positivity`; 138-line proof, 28-line statement
/-- Rows of the jets at the node of the packet velocities, simplified form. -/
theorem time_rates_site_grad_disp_ring_s_asm_3_aux_U1simp (g : RingGeom)
    (Pr : Layer.Profiles)
    (β Cg : ℝ) (hCg : 0 ≤ Cg)
    (Kd Kx : ℕ) :
    ∃ CU : ℝ, 1 ≤ CU ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B)
      (K' : Layer.S4Const) (Nprev : ℝ),
      Layer.RecipeHyp p R K' Nprev Cg → Layer.AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), Layer.BgTimeDataRing κ p B K' i L → K'.P ≤ L → i ≤ p.m0 →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      Kx + 2 + 2 * Kd ≤ 2 * p.M + 3 →
      ∀ (n : ℕ), 1 ≤ n → n ≤ p.M → ∀ (l : ℕ), 1 ≤ l → (l : ℝ) ≤ 2 ^ p.M →
      ∀ (q k : Fin 2) (w : List (Fin 2)) (e : Fin 2),
      w.length ≤ Kx →
        ContDiffOn ℝ ∞ (fun s ↦ iteratedPartialDeriv (w ++ [e])
          (fun x ↦ Layer.vKRing g (B.xc s) p.N (Layer.phiL l (R.X s)) (Analysis.slotPhase q)
            ((Layer.piece Pr p R Nprev n).om.g l q s) Kd x k) 0)
          (Icc t₁ B.τ) ∧
        ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
          |iteratedDerivWithin j' (fun s ↦ iteratedPartialDeriv (w ++ [e])
              (fun x ↦ Layer.vKRing g (B.xc s) p.N (Layer.phiL l (R.X s)) (Analysis.slotPhase q)
                ((Layer.piece Pr p R Nprev n).om.g l q s) Kd x k) 0)
              (Icc t₁ B.τ) t| ≤
            CU * Real.log p.N ^ CU * (L + bbar * B.sigma κ) ^ j' * (CU * p.N) ^ w.length *
              (B.nu κ p.N * p.thetaPark) := by
  classical
  by_cases hβr : 0 < β ∧ β ≤ 1 / 80
  swap
  · refine ⟨1, le_rfl, 0, ?_⟩
    intro p hpβ; intros
    exact absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβr
  obtain ⟨c, hc2, Nthr, hnat⟩ :=
    time_rates_site_grad_disp_ring_s_asm_3_aux_U1nat g Pr β Cg hCg Kd Kx
  obtain ⟨CΛ, hCΛ1, hLam⟩ :=
    time_rates_site_grad_disp_ring_s_asm_3_aux_Lam_le c g.r₀ Cg hc2 g.r₀_pos hCg Kd Kx
  obtain ⟨CA, hCA0, haA⟩ :=
    time_rates_site_grad_disp_ring_s_unq_4_aux_aA_le c g.r₀ Cg hc2 g.r₀_pos hCg Kd Kx
  obtain ⟨Cu, hCu1, hcomb⟩ :=
    time_rates_site_grad_disp_ring_s_asm_3_aux_U1comb2 c Cg CA CΛ hc2 hCg hCA0 hCΛ1 Kd
  set Mb : ℕ := Nat.ceil (1 / β ^ 2) with hMb
  set m0b : ℕ := Nat.floor (1 / (8 * β)) - 10 with hm0b
  have hkw0 : 0 ≤ 36 * c ^ 13 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) := by have := g.r₀_pos; positivity
  obtain ⟨CU, hCU1, hfold⟩ :=
    time_rates_site_grad_disp_ring_s_unq_4_aux_U1fold c Cu
        (36 * c ^ 13 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)))
    hc2 hCu1 hkw0 Kx Mb m0b
  refine ⟨CU, hCU1, Nthr, ?_⟩
  intro p hpβ hN κ B R K' Nprev hH hA i L hbg hPL him t₁ bbar ht₁ ht₁τ hamp hK n hn hnM l
      hl hlM q k w e hw
  have hNT := hnat p hpβ hN R K' Nprev hH hA i L hbg hPL t₁ bbar ht₁ ht₁τ hamp hK n hn hnM l hl
      q k _ _ rfl rfl
    _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl _ rfl
  obtain ⟨⟨ρ, hρ, hsm⟩, hrows⟩ := hNT
  refine ⟨Layer.nodeRows_smooth_aux_node ht₁τ hρ hsm (w ++ [e]), fun j' hj' t ht ↦ ?_⟩
  have hlen : (w ++ [e]).length = w.length + 1 := by simp
  have hb := hrows (w ++ [e]) (by rw [hlen]; omega) j' hj' t ht
  rw [hlen] at hb
  refine hb.trans ?_
  beta_reduce
  have hG := hH.gauge
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hP1 : 1 ≤ K'.P := K'.P_one
  have hPg : K'.P ≤ Real.log p.N ^ Cg := hG.P
  have htIn : B.tIn ≤ t₁ :=
    le_trans (le_add_of_nonneg_right (inv_nonneg.2 (by linarith [hG.Nprev.1]))) ht₁
  have ht' : t ∈ Icc B.tIn B.τ := Icc_subset_Icc htIn le_rfl ht
  have hγ1 : 1 ≤ p.gammaStar := (hH.phase t ht').one_le_γ
  have hγg : p.gammaStar ≤ Real.log p.N ^ Cg := hG.gammaStar
  have hlam0 : 0 ≤ Layer.lamPow p 1 := (Layer.lamPow_pos p 1).le
  have hlam1 : Layer.lamPow p 1 ≤ p.N := by
    unfold Layer.lamPow
    have : 2 * p.β * ((1 : ℕ) : ℝ) ≤ 1 := by push_cast; linarith [p.β_le]
    calc p.N ^ (2 * p.β * ((1 : ℕ) : ℝ)) ≤
          p.N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 this
      _ = p.N := Real.rpow_one _
  have hsφ : |Analysis.slotPhase q| ≤ 2 := by
    fin_cases q <;> simp [Analysis.slotPhase, abs_div, abs_of_pos Real.pi_pos];
      nlinarith [Real.pi_le_four, Real.pi_pos]
  have hν : 0 ≤ B.nu κ p.N := (Layer.piece_size_om_aux_nu p B.toBackground K' Nprev Cg hG).1
  have hgr0 : 0 ≤ R.growth t := (hA t ht').1
  have hθ0 : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
  have henv : 0 ≤ Layer.envScale p R n t := by
    unfold Layer.envScale; exact mul_nonneg (mul_nonneg hgr0 hθ0) (Real.rpow_nonneg hNpos.le _)
  have hθP0 : 0 ≤ p.thetaPark := p.thetaPark_pos.le
  have hA64 : R.growth t * p.thetaSeed ≤ 64 * p.thetaPark := by
    nlinarith [(hA t ht').2, hθP0]
  have henv2 : Layer.envScale p R n t ≤ 64 * p.thetaPark := by
    unfold Layer.envScale
    have hpow : p.N ^ (-(p.β * ((n : ℝ) - 1))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hN1 (by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [p.β_pos])
    calc R.growth t * p.thetaSeed * p.N ^ (-(p.β * ((n : ℝ) - 1))) ≤ R.growth t * p.thetaSeed * 1 :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg hgr0 hθ0)
      _ ≤ 64 * p.thetaPark := by rw [mul_one]; exact hA64
  have hξlo : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN t‖ := (hH.stretch t ht').1
  have hξhi : ‖R.xiN t‖ ≤ p.gammaStar := by
    have h2 := (hH.stretch t ht').2
    have hψ : 0 < p.psi0 := by
      by_contra hn'
      push Not at hn'
      have : p.gammaStar ≤ 0 := by
        unfold Layer.LayerParams.gammaStar; exact div_nonpos_of_nonneg_of_nonpos (by norm_num) hn'
      linarith
    have e' : 6.5 / p.psi0 = 0.65 * p.gammaStar := by
      unfold Layer.LayerParams.gammaStar; field_simp; ring
    rw [e'] at h2; nlinarith
  have hMX : p.gauge Cg ^ 2 = (Real.log p.N ^ Cg) ^ 2 := by unfold Layer.LayerParams.gauge; rfl
  have hA' := haA p.N (Real.log p.N)
      (l : ℝ) (B.nu κ p.N) (Layer.envScale p R n t) ‖R.xiN t‖ K'.P (p.gauge Cg ^ 2)
        (Layer.lamPow p 1)
    p.gammaStar hlog hN1 hlam0 hlam1 hP1 hPg hMX hl1 hν henv hξlo hξhi hγ1 hγg
  have hΛ := hLam (Real.log p.N) p.N (l : ℝ) (Layer.lamPow p 1) K'.P p.gammaStar
      (Analysis.slotPhase q)
      hlog hN1 hl1 hlam0 hlam1 hP1 hPg
    hγ1 hγg hsφ
  rw [← hMX] at hΛ
  have hΛ0 :
      0 ≤
      max
      (max (4 * 8 ^ Kd * ((c * Real.log p.N ^ c * Layer.lamPow p 1) *
        (432 * c ^ 18 * 4 ^ (Kx + 2 + 2 * Kd) * (2 * (p.gauge Cg ^ 2) * K'.P)) *
          (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (Kx + 2 + 2 * Kd) * 1)))
        (3 * c ^ 6 * 2 ^ (Kx + 1 + 1) *
          (1 + |Analysis.slotPhase q| + |p.N * (l : ℝ)| * p.gammaStar) *
          max (max (2 * (p.gauge Cg ^ 2) * K'.P) 1) 1))
      (max (36 * c ^ 12 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1)) * 4 ^ (Kx + 1) * 1) 1) :=
    le_trans zero_le_one ((le_max_right _ _).trans (le_max_right _ _))
  have hfin := hcomb (Real.log p.N) p.N (l : ℝ) (B.nu κ p.N) (Layer.envScale p R n t) _ _
      (w.length + 1) hlog hN1 hl1 hν henv hΛ0 hA' hΛ
  have hMp : p.M = Mb := by rw [hMb, Layer.LayerParams.M, hpβ]
  have hm0p : p.m0 = m0b := by rw [hm0b, Layer.LayerParams.m0, hpβ]
  have hlMb : (l : ℝ) ≤ 2 ^ Mb := by rw [← hMp]; exact hlM
  have hj' : j' ≤ m0b + 1 := by rw [← hm0p]; omega
  have hbbar : 0 ≤ bbar := by
    have h0 := hamp 0 (Nat.zero_le _) t₁ (left_mem_Icc.2 ht₁τ.le)
    rw [pow_zero, mul_one] at h0
    exact (norm_nonneg _).trans h0
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hL0 : 0 ≤ L := le_trans (zero_le_one.trans hP1) hPL
  have hR0 : 0 ≤ L + bbar * B.sigma κ := by positivity
  have hF := hfold (Real.log p.N) p.N (l : ℝ) (B.nu κ p.N) (Layer.envScale p R n t) p.thetaPark
      (L + bbar * B.sigma κ) w.length j'
    hlog hN1 hl1 hlMb hν henv henv2 hR0 hw hj'
  have hrow : 0 ≤ Layer.rowG c j' *
      ((36 * c ^ 13 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1))) * (L + bbar * B.sigma κ)) ^ j' := by
    unfold Layer.rowG; positivity
  calc 36 * c ^ 12 * ((g.r₀ / 2)⁻¹ * ∑ k' ∈ Finset.range (Kd + 1), _) * _ * (4 * _) ^
        (w.length + 1) * (Layer.rowG c j' * _ ^ j')
      = (36 * c ^ 12 * ((g.r₀ / 2)⁻¹ * ∑ k' ∈ Finset.range (Kd + 1), _) * _ *
        (4 * _) ^ (w.length + 1)) * (Layer.rowG c j' * _ ^ j') := by ring
    _ ≤ (B.nu κ p.N * l * (Cu * Real.log p.N ^ Cu * Layer.envScale p R n t) * (p.N * l)⁻¹ *
        (Cu * Real.log p.N ^ Cu * p.N * l) ^ (w.length + 1)) *
          (Layer.rowG c j' * ((36 * c ^ 13 * (2 * g.r₀⁻¹ * (9 * g.r₀ / 8 + 1))) *
            (L + bbar * B.sigma κ)) ^ j') :=
        mul_le_mul_of_nonneg_right hfin hrow
    _ ≤ CU * Real.log p.N ^ CU * (L + bbar * B.sigma κ) ^ j' * (CU * p.N) ^ w.length *
        (B.nu κ p.N * p.thetaPark) := hF

end SolutionConstruction
end Ring
end EulerBlowup
