/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Layer.Iteration.ExactEquation
public import BoussinesqBlowup.Original.Layer.Stage.StageProposition
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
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
# Frequency thresholds

The thresholds on the frequency `N` of a layer above which every estimate of the layer holds. The
explicit inequalities in `N`, `β` and the gauge `log N ^ C` are collected in `AbsExplicit`, which
holds for all large `N` (`absExplicit_eventually`). `NStar` is the maximum of that threshold and
`thr4Of`, the largest of the thresholds that the layer estimates of chapter 07 return (`thr4_spec`).
Chapter 09 uses `NStar` in the escalation condition.
-/

public section

noncomputable section
open Real Set

namespace BoussinesqBlowup
namespace Tower

/-- The gauge `log N ^ C`. -/
@[expose] def gaugeP (C N : ℝ) : ℝ := Real.log N ^ C

/-- The deformation bound `10 log N ^ C` allowed for a layer of frequency `N`. -/
@[expose] def gammaStarGauge (C N : ℝ) : ℝ := 10 * gaugeP C N

/-- The order `m0 = ⌊1 / (8 β)⌋ - 10` of a layer with parameter `β`. -/
@[expose] def m0β (β : ℝ) : ℕ := Nat.floor (1 / (8 * β)) - 10

/-- The phase degree `⌈1 / β^2⌉` of a layer with parameter `β`. -/
@[expose] def Jβ (β : ℝ) : ℕ := Nat.ceil (1 / β ^ 2)

/-- The highest derivative order `m0 + 2 + (J + 1)(2 J + 2)` that the jet bounds of a layer use. -/
@[expose] def mmax (β : ℝ) : ℕ := m0β β + 2 + (Jβ β + 1) * (2 * Jβ β + 2)

/-- The explicit smallness conditions on a frequency `N` for given `β` and gauge exponent `C`: each
field compares powers of `N` with powers of the gauge `log N ^ C` and is true once `N` is large. -/
structure AbsExplicit (β C N : ℝ) : Prop where
  /-- The gauge Jacobian bound times `N^{-2β}` is below the largest admissible radius `ell0'`. -/
  abs0 : gammaStarGauge C N * N ^ (-(2 * β)) ≤ Layer.ell0' (gammaStarGauge C N) (gaugeP C N)
  /-- `2 Nn / N ≤ N^{-1/2}` for every `0 ≤ Nn ≤ P`. -/
  abs1 : ∀ Nn : ℝ, 0 ≤ Nn → Nn ≤ gaugeP C N → 2 * Nn * N⁻¹ ≤ N ^ (-(1 / 2 : ℝ))
  /-- `(J_β + 2) N^{-1/2} ≤ 3 N^{-1/4}`. -/
  abs2 : ((Jβ β : ℝ) + 2) * N ^ (-(1 / 2 : ℝ)) ≤ 3 * N ^ (-(1 / 4 : ℝ))
  /-- `P^3 γ*^m N^{-3β} ≤ N^{-2β}` for every `m ≤ mmax β`. -/
  abs3 : ∀ m : ℕ, m ≤ mmax β →
    gaugeP C N * gammaStarGauge C N ^ m * gaugeP C N * N ^ (-(3 * β)) * gaugeP C N ≤ N ^ (-(2 * β))
  /-- `P^{m0} γ*^{m0} ≤ N^β`. -/
  abs3' : gaugeP C N ^ (m0β β) * gammaStarGauge C N ^ (m0β β) ≤ N ^ β
  /-- `2 N^{-β} ≤ 0.026`. -/
  abs8 : 2 * N ^ (-β) ≤ 0.026
  /-- `3 sqrt 7 P N^{-β/2} ≤ 0.05`. -/
  abs12 : 3 * Real.sqrt 7 * gaugeP C N * N ^ (-(β / 2)) ≤ 0.05
  /-- `P^2 N^{-β/2} ≤ 2e-3`. -/
  abs13 : gaugeP C N ^ 2 * N ^ (-(β / 2)) ≤ 2e-3
  /-- `32 log(1/β) + 80 ≤ β log N`. -/
  abs14 : 32 * Real.log (1 / β) + 80 ≤ β * Real.log N

/-- Any power of `log N` is eventually below any positive power of `N`. -/
theorem absExplicit_eventually_evt_aux (a b c : ℝ) (hb : 0 < b) (hc : 0 < c) :
    ∀ᶠ N : ℝ in Filter.atTop, c * Real.log N ^ a ≤ N ^ b := by
  have h := (isLittleO_log_rpow_rpow_atTop a hb).def (show (0 : ℝ) < c⁻¹ by positivity)
  filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with N hN hN1
  have hlog : 0 ≤ Real.log N := Real.log_nonneg hN1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hN
  calc c * Real.log N ^ a ≤ c * (c⁻¹ * N ^ b) := mul_le_mul_of_nonneg_left hN hc.le
    _ = N ^ b := by field_simp

/-- For `β > 0` and `C ≥ 0` every large enough `N` satisfies `AbsExplicit β C N`. -/
theorem absExplicit_eventually (β C : ℝ) (hβ : 0 < β) (hC : 0 ≤ C) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N → AbsExplicit β C N := by
  have hc0 : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) - 1 / 3 := by
    have hs : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 1.4143 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (1 / 2 : ℝ) := by positivity
    rw [Real.rpow_neg (by norm_num)]
    have : (1.4143 : ℝ)⁻¹ ≤ ((2 : ℝ) ^ (1 / 2 : ℝ))⁻¹ := inv_anti₀ hpos hs
    norm_num at this ⊢
    linarith
  have h7 : (0 : ℝ) < 3 * Real.sqrt 7 / 0.05 := by positivity
  have E0a := absExplicit_eventually_evt_aux C (2 * β) 10 (by positivity) (by norm_num)
  have E0b := absExplicit_eventually_evt_aux (C * (3 : ℕ)) (4 * β)
      (100 / ((2 : ℝ) ^ (-(1 / 2 : ℝ)) - 1 / 3))
    (by positivity) (by positivity)
  have E1 := absExplicit_eventually_evt_aux C (1 / 2) 2 (by norm_num) (by norm_num)
  have E2 := absExplicit_eventually_evt_aux 0 (1 / 4) (((Jβ β : ℝ) + 2) / 3) (by norm_num)
      (by positivity)
  have E3 : ∀ᶠ N : ℝ in Filter.atTop, ∀ m ∈ Finset.range (mmax β + 1),
      (10 : ℝ) ^ m * Real.log N ^ (C * ((m + 3 : ℕ) : ℝ)) ≤ N ^ β :=
    (Finset.eventually_all _).2 fun m _ ↦ absExplicit_eventually_evt_aux _ β _ hβ (by positivity)
  have E3' := absExplicit_eventually_evt_aux (C * ((2 * m0β β : ℕ) : ℝ)) β ((10 : ℝ) ^ m0β β) hβ
      (by positivity)
  have E8 := absExplicit_eventually_evt_aux 0 β (2 / 0.026) hβ (by norm_num)
  have E12 := absExplicit_eventually_evt_aux C (β / 2) (3 * Real.sqrt 7 / 0.05) (by positivity) h7
  have E13 := absExplicit_eventually_evt_aux (C * (2 : ℕ)) (β / 2) 500 (by positivity) (by norm_num)
  have E14 : ∀ᶠ N : ℝ in Filter.atTop, 32 * Real.log (1 / β) + 80 ≤ β * Real.log N :=
    (Real.tendsto_log_atTop.const_mul_atTop hβ).eventually_ge_atTop _
  have Ege := Filter.eventually_ge_atTop (3 : ℝ)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
    (E0a.and
      (E0b.and (E1.and (E2.and (E3.and (E3'.and (E8.and (E12.and (E13.and (E14.and Ege))))))))))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨e0a, e0b, e1, e2, e3, e3', e8, e12, e13, e14, hN3⟩ := hN₀ N hN
  have hNpos : 0 < N := by linarith
  have hlog1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hNpos]
    have := Real.exp_one_lt_d9
    linarith
  have hlog0 : 0 ≤ Real.log N := by linarith
  have hP1 : 1 ≤ gaugeP C N := Real.one_le_rpow hlog1 hC
  have hP0 : 0 < gaugeP C N := by linarith
  have hPk : ∀ k : ℕ, gaugeP C N ^ k = Real.log N ^ (C * (k : ℝ)) := by
    intro k; unfold gaugeP; rw [← Real.rpow_natCast, ← Real.rpow_mul hlog0]
  have hrpos : ∀ b : ℝ, 0 < N ^ b := fun b ↦ Real.rpow_pos_of_pos hNpos b
  have key : ∀ X k b : ℝ, X ≤ k * N ^ b → X * N ^ (-b) ≤ k := by
    intro X k b hX
    rw [Real.rpow_neg hNpos.le, ← div_eq_mul_inv, div_le_iff₀ (hrpos b)]
    exact hX
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, e14⟩
  · unfold gammaStarGauge Layer.ell0'
    have hL : 10 * gaugeP C N * N ^ (-(2 * β)) ≤ 1 := key _ _ _ (by rw [one_mul]; exact e0a)
    refine le_min hL (Real.le_sqrt_of_sq_le ?_)
    have h3 : 100 * gaugeP C N ^ 3 ≤ ((2 : ℝ) ^ (-(1 / 2 : ℝ)) - 1 / 3) * N ^ (4 * β) := by
      rw [hPk 3]
      have := e0b
      rw [div_mul_eq_mul_div, div_le_iff₀ hc0] at this
      linarith
    rw [le_div_iff₀ hP0]
    have e : (10 * gaugeP C N * N ^ (-(2 * β))) ^ 2 * gaugeP C N =
        100 * gaugeP C N ^ 3 * N ^ (-(4 * β)) := by
      rw [show -(4 * β) = -(2 * β) + -(2 * β) by ring, Real.rpow_add hNpos]; ring
    rw [e]
    exact key _ _ _ h3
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
    have e : gaugeP C N * (10 * gaugeP C N) ^ m * gaugeP C N * N ^ (-(3 * β)) * gaugeP C N =
        (10 ^ m * gaugeP C N ^ (m + 3)) * N ^ (-(3 * β)) := by
      rw [mul_pow]; ring
    rw [e, show -(2 * β) = β + -(3 * β) by ring, Real.rpow_add hNpos]
    exact mul_le_mul_of_nonneg_right h1 (hrpos _).le
  · unfold gammaStarGauge
    have h1 := e3'
    rw [← hPk (2 * m0β β)] at h1
    calc gaugeP C N ^ m0β β * (10 * gaugeP C N) ^ m0β β =
          10 ^ m0β β * gaugeP C N ^ (2 * m0β β) := by
          rw [mul_pow, two_mul, pow_add]; ring
      _ ≤ N ^ β := h1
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

/-- A threshold beyond which `AbsExplicit β C N` holds, chosen by `absExplicit_eventually`. -/
def NStarExpl (β C : ℝ) : ℝ :=
  if h : 0 < β ∧ 0 ≤ C then Classical.choose (absExplicit_eventually β C h.1 h.2) else 0

/-- Every `N ≥ NStarExpl β C` satisfies `AbsExplicit β C N`. -/
private theorem nstarExpl_spec (β C N : ℝ) (hβ : 0 < β) (hC : 0 ≤ C) (hN : NStarExpl β C ≤ N) :
    AbsExplicit β C N := by
  unfold NStarExpl at hN
  rw [dite_eq_left ⟨hβ, hC⟩] at hN
  exact Classical.choose_spec (absExplicit_eventually β C hβ hC) N hN

/-- The frequency threshold `N⋆(β)`, the larger of `thr4 β` and `NStarExpl β (Cgauge β)`. -/
@[expose]
def NStar (thr4 : ℝ → ℝ) (Cgauge : ℝ → ℝ) (β : ℝ) : ℝ := max (thr4 β) (NStarExpl β (Cgauge β))

/-- A frequency at least `NStar thr4 Cgauge β` is at least `thr4 β` and satisfies `AbsExplicit`. -/
theorem nstar_spec (thr4 Cgauge : ℝ → ℝ) (β N : ℝ) (hβ : 0 < β) (hC : 0 ≤ Cgauge β)
    (hN : NStar thr4 Cgauge β ≤ N) : thr4 β ≤ N ∧ AbsExplicit β (Cgauge β) N := by
  unfold NStar at hN
  rw [max_le_iff] at hN
  exact ⟨hN.1, nstarExpl_spec β (Cgauge β) N hβ hC hN.2⟩

/-- The largest of the frequency thresholds returned by the layer estimates of chapter 07
(`exists_stageOutput` of Proposition 4.9, `cnorm_good_forces_le` of Lemma 4.8, `exists_envBoundAt`
of Lemma 4.7, the piece size bounds, `corrector_meanZero` and the others). -/
def thr4Of (Pr : Layer.Profiles) (Cg : ℝ → ℝ) (Kexp : ℕ) (β : ℝ) : ℝ :=
  (([
    Classical.choose (Layer.exists_stageOutput Pr β (Cg β)),
    Classical.choose (Layer.cnorm_good_forces_le Pr β (Cg β)),
    Classical.choose (Layer.exists_envBoundAt Pr β (Cg β)),
    Classical.choose (Layer.exists_srcBoundAt Pr β (Cg β)),
    Classical.choose (Layer.add_thetaUpTo_solves Pr β (Cg β)),
    Classical.choose (Layer.piece_size_th Pr β (Cg β)),
    Classical.choose (Layer.piece_size_om Pr β (Cg β)),
    Classical.choose (Layer.corrector_meanZero Pr β (Cg β)),
    Classical.choose (Layer.uLayer_decay Pr β (Cg β)),
    Classical.choose (Layer.siteGrad_thetaLayer_approx Pr β (Cg β)),
    Classical.choose (Layer.siteGrad_omegaLayer_eq_zero Pr β (Cg β)),
    Classical.choose (Layer.fderiv_uLayer_approx Pr β (Cg β)),
    Classical.choose (Layer.layer_at_xHalf Pr β (Cg β)),
    Classical.choose (Layer.piece_smooth Pr β (Cg β)),
    Classical.choose (Layer.piece_jointSmooth Pr β (Cg β)),
    Classical.choose (Layer.Fgood_jointSmooth Pr β (Cg β)),
    Classical.choose (Layer.add_layer_solves Pr β (Cg β)),
    Classical.choose (Layer.cnorm_layer_force_le Pr β (Cg β)),
    Classical.choose (Layer.cnorm_thetaLayer_le Pr β (Cg β)),
    Classical.choose (Layer.cnorm_omegaLayer_le Pr β (Cg β)),
    Classical.choose (Layer.corrector_small Pr β (Cg β) Kexp),
    Classical.choose (Layer.corrector_residual_small Pr β (Cg β) Kexp) ] : List ℝ)).foldr max 0

/-- Every element of a list is at most the `foldr max 0` of the list. -/
private theorem thr4_spec_foldr_aux : ∀ (l : List ℝ) (x : ℝ), x ∈ l → x ≤ l.foldr max 0
  | [], x, hx => (List.not_mem_nil hx).elim
  | a :: l, x, hx => by
      rw [List.foldr_cons]
      rcases List.mem_cons.1 hx with h | h
      · rw [h]; exact le_max_left _ _
      · exact (thr4_spec_foldr_aux l x h).trans (le_max_right _ _)

/-- Each of the thresholds collected in `thr4Of` is at most `thr4Of`. -/
theorem thr4_spec (Pr : Layer.Profiles) (Cg : ℝ → ℝ) (Kexp : ℕ) (β : ℝ) :
    Classical.choose (Layer.exists_stageOutput Pr β (Cg β)) ≤ thr4Of Pr Cg Kexp β ∧
    Classical.choose (Layer.cnorm_good_forces_le Pr β (Cg β)) ≤ thr4Of Pr Cg Kexp β ∧
    Classical.choose (Layer.exists_envBoundAt Pr β (Cg β)) ≤ thr4Of Pr Cg Kexp β ∧
    Classical.choose (Layer.exists_srcBoundAt Pr β (Cg β)) ≤ thr4Of Pr Cg Kexp β ∧
    Classical.choose (Layer.add_thetaUpTo_solves Pr β (Cg β)) ≤ thr4Of Pr Cg Kexp β ∧
    Classical.choose (Layer.piece_size_th Pr β (Cg β)) ≤ thr4Of Pr Cg Kexp β ∧
    Classical.choose (Layer.piece_size_om Pr β (Cg β)) ≤ thr4Of Pr Cg Kexp β ∧
    Classical.choose (Layer.corrector_meanZero Pr β (Cg β)) ≤ thr4Of Pr Cg Kexp β ∧
    Classical.choose (Layer.uLayer_decay Pr β (Cg β)) ≤ thr4Of Pr Cg Kexp β ∧
    Classical.choose (Layer.siteGrad_thetaLayer_approx Pr β (Cg β)) ≤ thr4Of Pr Cg Kexp β ∧
    Classical.choose (Layer.siteGrad_omegaLayer_eq_zero Pr β (Cg β)) ≤ thr4Of Pr Cg Kexp β ∧
    Classical.choose (Layer.fderiv_uLayer_approx Pr β (Cg β)) ≤ thr4Of Pr Cg Kexp β ∧
    Classical.choose (Layer.layer_at_xHalf Pr β (Cg β)) ≤ thr4Of Pr Cg Kexp β ∧
    Classical.choose (Layer.piece_smooth Pr β (Cg β)) ≤ thr4Of Pr Cg Kexp β ∧
    Classical.choose (Layer.piece_jointSmooth Pr β (Cg β)) ≤ thr4Of Pr Cg Kexp β ∧
    Classical.choose (Layer.Fgood_jointSmooth Pr β (Cg β)) ≤ thr4Of Pr Cg Kexp β ∧
    Classical.choose (Layer.add_layer_solves Pr β (Cg β)) ≤ thr4Of Pr Cg Kexp β ∧
    Classical.choose (Layer.cnorm_layer_force_le Pr β (Cg β)) ≤ thr4Of Pr Cg Kexp β ∧
    Classical.choose (Layer.cnorm_thetaLayer_le Pr β (Cg β)) ≤ thr4Of Pr Cg Kexp β ∧
    Classical.choose (Layer.cnorm_omegaLayer_le Pr β (Cg β)) ≤ thr4Of Pr Cg Kexp β ∧
    Classical.choose (Layer.corrector_small Pr β (Cg β) Kexp) ≤ thr4Of Pr Cg Kexp β ∧
    Classical.choose (Layer.corrector_residual_small Pr β (Cg β) Kexp) ≤ thr4Of Pr Cg Kexp β := by
  unfold thr4Of
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact thr4_spec_foldr_aux _ _ (List.Mem.head _)
  · exact thr4_spec_foldr_aux _ _ (List.Mem.tail _ (List.Mem.head _))
  · exact thr4_spec_foldr_aux _ _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
  · exact thr4_spec_foldr_aux _ _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
  · exact thr4_spec_foldr_aux _ _
        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
  · exact thr4_spec_foldr_aux _ _
        (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
  · exact thr4_spec_foldr_aux _ _
        (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))
  · exact thr4_spec_foldr_aux _ _
        (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))
  · exact thr4_spec_foldr_aux _ _
        (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))
  · exact thr4_spec_foldr_aux _ _
        (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))
  · exact thr4_spec_foldr_aux _ _
        (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ (List.Mem.tail _
                (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))
  · exact thr4_spec_foldr_aux _ _
        (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ (List.Mem.tail _
                (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))
  · exact thr4_spec_foldr_aux _ _
        (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ (List.Mem.tail _
                (List.Mem.tail _ (List.Mem.tail _
                  (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))
  · exact thr4_spec_foldr_aux _ _
        (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ (List.Mem.tail _
                (List.Mem.tail _ (List.Mem.tail _
                  (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))))
  · exact thr4_spec_foldr_aux _ _
        (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ (List.Mem.tail _
                (List.Mem.tail _ (List.Mem.tail _
                  (List.Mem.tail _ (List.Mem.tail _
                    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))
  · exact thr4_spec_foldr_aux _ _
        (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ (List.Mem.tail _
                (List.Mem.tail _ (List.Mem.tail _
                  (List.Mem.tail _ (List.Mem.tail _
                    (List.Mem.tail _ (List.Mem.tail _
                      (List.Mem.tail _ (List.Mem.head _))))))))))))))))
  · exact thr4_spec_foldr_aux _ _
        (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ (List.Mem.tail _
                (List.Mem.tail _ (List.Mem.tail _
                  (List.Mem.tail _ (List.Mem.tail _
                    (List.Mem.tail _ (List.Mem.tail _
                      (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))
  · exact thr4_spec_foldr_aux _ _
        (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ (List.Mem.tail _
                (List.Mem.tail _ (List.Mem.tail _
                  (List.Mem.tail _ (List.Mem.tail _
                    (List.Mem.tail _ (List.Mem.tail _
                      (List.Mem.tail _ (List.Mem.tail _
                        (List.Mem.tail _ (List.Mem.head _))))))))))))))))))
  · exact thr4_spec_foldr_aux _ _
        (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ (List.Mem.tail _
                (List.Mem.tail _ (List.Mem.tail _
                  (List.Mem.tail _ (List.Mem.tail _
                    (List.Mem.tail _ (List.Mem.tail _
                      (List.Mem.tail _ (List.Mem.tail _
                        (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))
  · exact thr4_spec_foldr_aux _ _
        (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ (List.Mem.tail _
                (List.Mem.tail _ (List.Mem.tail _
                  (List.Mem.tail _ (List.Mem.tail _
                    (List.Mem.tail _ (List.Mem.tail _
                      (List.Mem.tail _ (List.Mem.tail _
                        (List.Mem.tail _ (List.Mem.tail _
                          (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))
  · exact thr4_spec_foldr_aux _ _
        (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ (List.Mem.tail _
                (List.Mem.tail _ (List.Mem.tail _
                  (List.Mem.tail _ (List.Mem.tail _
                    (List.Mem.tail _ (List.Mem.tail _
                      (List.Mem.tail _ (List.Mem.tail _
                        (List.Mem.tail _ (List.Mem.tail _
                          (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))))))))))
  · exact thr4_spec_foldr_aux _ _
        (List.Mem.tail _ (List.Mem.tail _
          (List.Mem.tail _ (List.Mem.tail _
            (List.Mem.tail _ (List.Mem.tail _
              (List.Mem.tail _ (List.Mem.tail _
                (List.Mem.tail _ (List.Mem.tail _
                  (List.Mem.tail _ (List.Mem.tail _
                    (List.Mem.tail _ (List.Mem.tail _
                      (List.Mem.tail _ (List.Mem.tail _
                        (List.Mem.tail _ (List.Mem.tail _
                          (List.Mem.tail _ (List.Mem.tail _
                            (List.Mem.tail _ (List.Mem.head _))))))))))))))))))))))

/-- The constant of the phase estimate `hX_phase` at degree `⌈1 / β^2⌉`. -/
def C43 (β : ℝ) : ℝ := Classical.choose (Layer.hX_phase (Nat.ceil (1 / β ^ 2)))

/-- The exponent of the phase estimate `hX_phase` at degree `⌈1 / β^2⌉`. -/
def e43 (β : ℝ) : ℕ :=
  Classical.choose (Classical.choose_spec (Layer.hX_phase (Nat.ceil (1 / β ^ 2)))).2

/-- `C43 β ≥ 1`, and for any recipe meeting `Layer.KinBoundsHyp` with wave vector length in
`[1/sqrt 2, γ']` the phase satisfies `HX` with constant `C43 β (γ (1 + T) P)^(e43 β)` on every scale
`ℓ' ≤ 1`. -/
theorem c43_spec (β : ℝ) : 1 ≤ C43 β ∧
    ∀ (κ : ℝ) (B : Layer.Background) (R : Layer.RecipeKin κ (Nat.ceil (1 / β ^ 2)) B) (γ P T : ℝ),
      Layer.KinBoundsHyp R γ P T →
    ∀ γ' : ℝ, (∀ t ∈ Icc B.tIn B.τ, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN t‖ ∧ ‖R.xiN t‖ ≤ γ') →
    ∀ t ∈ Icc B.tIn B.τ, ∀ ℓ' : ℝ, 0 < ℓ' → ℓ' ≤ 1 →
      Layer.HX (R.X t) (Nat.ceil (1 / β ^ 2)) γ' (C43 β * (γ * (1 + T) * P) ^ e43 β) ℓ' := by
  obtain ⟨h1, h⟩ := Classical.choose_spec (Layer.hX_phase (Nat.ceil (1 / β ^ 2)))
  exact ⟨h1, Classical.choose_spec h⟩

/-- The lower bound on the gauge exponent `Cg β` that makes the phase constant `C43` fit under the
gauge. -/
@[expose] def CgLower (Ct : ℝ → ℝ) (β : ℝ) : ℝ :=
  Real.logb 3 (C43 β) +
    (e43 β : ℝ) * (Real.logb 3 ((Nat.ceil (1 / β ^ 2) : ℝ) + 1) +
      Ct β * ((Nat.ceil (1 / β ^ 2) : ℝ) + 1) + 8 / β + 6) + 2

/-- Eventually `N ≥ e` and `N^(-β/2) log N ^ a (log N / β)^2 ≤ 1e-6`. -/
private theorem abs10_threshold_aux (β a : ℝ) (hβ : 0 < β) :
    ∀ᶠ N : ℝ in Filter.atTop, Real.exp 1 ≤ N ∧
    N ^ (-(β / 2)) * Real.log N ^ a * (Real.log N / β) ^ 2 ≤ 1e-6 := by
  set K : ℝ := 1 / β ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hlo := isLittleO_log_rpow_rpow_atTop (a + 2) (half_pos hβ)
  have hev : ∀ᶠ N : ℝ in Filter.atTop, ‖Real.log N ^ (a + 2)‖ ≤ (1e-6 / (K + 1)) * ‖N ^ (β / 2)‖ :=
    hlo.def (by positivity)
  filter_upwards [hev, Filter.eventually_ge_atTop (Real.exp 1)] with N hb hNe
  refine ⟨hNe, ?_⟩
  have hNpos : 0 < N := (Real.exp_pos 1).trans_le hNe
  have hL : 1 ≤ Real.log N := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hNe
  have hLpos : 0 < Real.log N := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hLpos.le _),
      Real.norm_of_nonneg (Real.rpow_nonneg hNpos.le _)] at hb
  have hsplit : Real.log N ^ a * (Real.log N / β) ^ 2 = K * Real.log N ^ (a + 2) := by
    rw [Real.rpow_add hLpos, show Real.log N ^ (2 : ℝ) = Real.log N ^ (2 : ℕ) from by
      norm_num, hK, div_pow]
    field_simp
  have hmain : K * Real.log N ^ (a + 2) ≤ 1e-6 * N ^ (β / 2) := by
    have h1 : K * Real.log N ^ (a + 2) ≤ K * (1e-6 / (K + 1) * N ^ (β / 2)) :=
      mul_le_mul_of_nonneg_left hb hK0
    have hN2 : 0 ≤ N ^ (β / 2) := Real.rpow_nonneg hNpos.le _
    have hc : K * (1e-6 / (K + 1)) ≤ 1e-6 := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    calc K * Real.log N ^ (a + 2) ≤ K * (1e-6 / (K + 1) * N ^ (β / 2)) := h1
      _ = (K * (1e-6 / (K + 1))) * N ^ (β / 2) := by ring
      _ ≤ 1e-6 * N ^ (β / 2) := mul_le_mul_of_nonneg_right hc hN2
  calc N ^ (-(β / 2)) * Real.log N ^ a * (Real.log N / β) ^ 2
      = N ^ (-(β / 2)) * (K * Real.log N ^ (a + 2)) := by rw [← hsplit]; ring
    _ ≤ N ^ (-(β / 2)) * (1e-6 * N ^ (β / 2)) :=
        mul_le_mul_of_nonneg_left hmain (Real.rpow_nonneg hNpos.le _)
    _ = 1e-6 := by rw [mul_left_comm, ← Real.rpow_add hNpos]; norm_num

/-- There is a threshold beyond which, for `0 < β ≤ 1/80`, both `N^(-β/2) gauge^3 (log N / β)^2` and
`N^(-β/2) log N ^ C (log N / β)^2` are at most `1e-6`. -/
theorem abs10_threshold (β C : ℝ) :
    ∃ Nthr : ℝ, ∀ N : ℝ, Nthr ≤ N → 0 < β → β ≤ 1 / 80 →
      Real.exp 1 ≤ N ∧ N ^ (-(β / 2)) * gaugeP C N ^ 3 * (Real.log N / β) ^ 2 ≤ 1e-6 ∧
        N ^ (-(β / 2)) * Real.log N ^ C * (Real.log N / β) ^ 2 ≤ 1e-6 := by
  classical
  by_cases hβ : 0 < β
  · obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1
      ((abs10_threshold_aux β (3 * C) hβ).and (abs10_threshold_aux β C hβ))
    refine ⟨N₁, fun N hN _ _ ↦ ?_⟩
    obtain ⟨⟨hNe, h1⟩, -, h2⟩ := hN₁ N hN
    have hLpos : 0 < Real.log N := by
      have : 1 ≤ Real.log N := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hNe
      linarith
    refine ⟨hNe, ?_, h2⟩
    have hg : gaugeP C N ^ 3 = Real.log N ^ (3 * C) := by
      unfold gaugeP
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]; norm_num; ring_nf
    rw [hg]; exact h1
  · exact ⟨0, fun N _ hβ' _ ↦ absurd hβ' hβ⟩

/-- The threshold chosen by `abs10_threshold`. -/
def NthrAbs (β C : ℝ) : ℝ := Classical.choose (abs10_threshold β C)

/-- Every `N ≥ NthrAbs β C` satisfies the bounds of `abs10_threshold`. -/
theorem nthrAbs_spec (β C : ℝ) :
    ∀ N : ℝ, NthrAbs β C ≤ N → 0 < β → β ≤ 1 / 80 →
      Real.exp 1 ≤ N ∧ N ^ (-(β / 2)) * gaugeP C N ^ 3 * (Real.log N / β) ^ 2 ≤ 1e-6 ∧
        N ^ (-(β / 2)) * Real.log N ^ C * (Real.log N / β) ^ 2 ≤ 1e-6 := by
  exact Classical.choose_spec (abs10_threshold β C)

end Tower
end BoussinesqBlowup
