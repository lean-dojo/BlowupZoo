/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.Solution
import AffineCore.Skeleton.Framework.StageAux.TopPairDip

public import AffineCore.Skeleton.Framework.StageAux.RecoverSPamp
import AffineCore.Skeleton.Framework.StageAux.SteerAcoefState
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
import Mathlib.Topology.Sheaves.Presheaf

/-!
# The slope of the newest layer during the steer

During the steer the slope of the newest layer stays in a window: it stays above `-c₀ tan (k ℓ)` and
below its value at `t1` plus the drift during the first clock unit and the kick term
(`slope_window`). `slope_top_window_steer` evaluates the drift with `bcoef = N Zsteer`.
-/

public section

noncomputable section

open Set


namespace AffineCore
namespace Skeleton
namespace StageAux
namespace SlopeTop

open TopPairSign TopPairDip

/-- Along a solution with `Theta` and `Omega` starting negative and the bounds on the coefficients,
`Theta` stays negative and the slope stays in `[-c₀ tan (k ℓ), u₁ + B₁ (td - a) + c₀ k ℓ]`. -/
private theorem slope_window {m : ℕ} {eta : ℝ → ℝ} {P : Planting m}
    {u : ℝ → StageState m → ℝ} {U : Set (StageState m)} {a c td ℓ : ℝ} {x : ℝ → StageState m}
    (hx : ODE.SolvesOn (StageField.fieldWith eta P u) U a c x) (i : Fin m) (htd : a ≤ td)
    (hℓ0 : 0 ≤ ℓ) (hℓ : c - td ≤ ℓ)
    (hac : ∀ t ∈ Ioo a c, 0 < Readings.acoef eta P t (x t) i)
    {B₁ : ℝ} (hB₁ : 0 ≤ B₁)
    (hbc : ∀ t ∈ Ioo a c, t ≤ td → 0 ≤ Readings.bcoef P (x t) i ∧ Readings.bcoef P (x t) i ≤ B₁)
    {k c₀ : ℝ} (hk : 0 < k) (hc₀ : 0 < c₀) (hlen : k * ℓ < Real.pi / 2)
    (hak : ∀ t ∈ Ioo a c, td ≤ t → c₀ * Readings.acoef eta P t (x t) i ≤ k)
    (hbk : ∀ t ∈ Ioo a c, td ≤ t → |Readings.bcoef P (x t) i| ≤ c₀ * k)
    (hΘ0 : (x a).Theta i < 0) (hΩ0 : (x a).Omega i < 0) {u₁ : ℝ}
    (hu₁ : Readings.slope (x a) i ≤ u₁) :
    ∀ t ∈ Icc a c, (x t).Theta i < 0 ∧
      -(c₀ * Real.tan (k * ℓ)) ≤ Readings.slope (x t) i ∧
      Readings.slope (x t) i ≤ u₁ + B₁ * (td - a) + c₀ * k * ℓ := by
  have hx1 : ODE.SolvesOn (StageField.fieldWith eta P u) U a (min c td) x :=
    hx.mono le_rfl (min_le_left c td)
  have h1 := pair_neg_of_solvesOn hx1 i
    (fun t ht ↦ hac t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left c td)⟩)
    (fun t ht ↦ (hbc t ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left c td)⟩
      (le_of_lt (lt_of_lt_of_le ht.2 (min_le_right c td)))).1) hΘ0 hΩ0
  have hkℓ0 : 0 ≤ k * ℓ := mul_nonneg hk.le hℓ0
  have htan0 : 0 ≤ Real.tan (k * ℓ) := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hkℓ0 hlen.le
  have hlow0 : -(c₀ * Real.tan (k * ℓ)) ≤ 0 := by nlinarith
  have hneg : ∀ t ∈ Icc a c, (x t).Theta i < 0 ∧ -(c₀ * Real.tan (k * ℓ)) ≤
      Readings.slope (x t) i := by
    intro t ht
    rcases le_or_gt t td with htle | htgt
    · obtain ⟨hΘ, -, -, hsl⟩ := h1 t ⟨ht.1, le_min ht.2 htle⟩
      exact ⟨hΘ, hlow0.trans hsl.le⟩
    · have htdc : td ≤ c := htgt.le.trans ht.2
      have hx2 : ODE.SolvesOn (StageField.fieldWith eta P u) U td c x := hx.mono htd le_rfl
      obtain ⟨hΘd, hΩd, -, -⟩ := h1 td ⟨htd, le_min htdc le_rfl⟩
      have hlen' : k * (c - td) < Real.pi / 2 :=
        (mul_le_mul_of_nonneg_left hℓ hk.le).trans_lt hlen
      have h2 := pair_dip_of_solvesOn hx2 i hk hc₀ hlen'
        (fun t ht' ↦ hac t ⟨lt_of_le_of_lt htd ht'.1, ht'.2⟩)
        (fun t ht' ↦ hak t ⟨lt_of_le_of_lt htd ht'.1, ht'.2⟩ ht'.1.le)
        (fun t ht' ↦ hbk t ⟨lt_of_le_of_lt htd ht'.1, ht'.2⟩ ht'.1.le) hΘd hΩd.le t ⟨htgt.le, ht.2⟩
      refine ⟨h2.1, le_trans ?_ h2.2⟩
      have hθ0 : 0 ≤ k * (t - td) := mul_nonneg hk.le (by linarith)
      have hθ1 : k * (t - td) ≤ k * ℓ := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hk.le
      have hmono : Real.tan (k * (t - td)) ≤ Real.tan (k * ℓ) := by
        apply Real.strictMonoOn_tan.monotoneOn
        · exact ⟨by linarith [Real.pi_pos], by linarith⟩
        · exact ⟨by linarith [Real.pi_pos], hlen⟩
        · exact hθ1
      have := mul_le_mul_of_nonneg_left hmono hc₀.le
      linarith
  have hup := SteerAcoefState.slope_le_two_phase hx i (fun t ht ↦ (hneg t ht).1.ne)
    (fun t ht ↦ (hac t ht).le) htd hB₁ (mul_nonneg hc₀.le hk.le : 0 ≤ c₀ * k)
    (fun t ht htle ↦ (hbc t ht htle).2)
    (fun t ht htle ↦ (abs_le.1 (hbk t ht htle)).2)
  intro t ht
  obtain ⟨hΘ, hlo⟩ := hneg t ht
  refine ⟨hΘ, hlo, (hup t ht).trans ?_⟩
  have hmax : max 0 (c - td) ≤ ℓ := max_le hℓ0 hℓ
  have := mul_le_mul_of_nonneg_left hmax (mul_nonneg hc₀.le hk.le : 0 ≤ c₀ * k)
  linarith

/-- During the steer, the newest layer keeps `Theta < 0` and its slope in
`[-c₀ tan (k ℓ), u₁ + N z1 / Gam + c₀ k ℓ]`. -/
theorem slope_top_window_steer {pr : SteerProfiles} {th : StageField.Thresholds} {m : ℕ}
    {S : Protocol.StageSetup m} (hpr : Regularity.ProfileFacts pr)
    (hpf : Stage1SteerMass.ProfileFacts pr) {H2 : ℝ} (hH2 : ∀ y : ℝ, |pr.eta2 y| ≤ H2)
    (hΓ : 0 < S.inp.Gam) (hΛ : 0 < S.inp.Lam) (hbl : 1 ≤ S.inp.blendLen) (hz2 : 0 ≤ th.z2Lo)
    (hN : 0 ≤ S.P.Nlay (Fin.last m)) (hz1 : 0 ≤ S.z1 pr th) {l c : ℝ}
    {x : ℝ → StageState (m + 1)}
    (hx : ODE.SolvesOn (S.fieldAt pr th l) (S.U th) (S.t1 pr th) c x)
    (h0 : x (S.t1 pr th) = S.preSteer pr th (S.t1 pr th))
    {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ : c - (S.t1 pr th + 1 / S.inp.Gam) ≤ ℓ)
    (hac : ∀ t ∈ Ioo (S.t1 pr th) c, 0 < Readings.acoef pr.eta S.P t (x t) (Fin.last m))
    {k c₀ : ℝ} (hk : 0 < k) (hc₀ : 0 < c₀) (hlen : k * ℓ < Real.pi / 2)
    (hak : ∀ t ∈ Ioo (S.t1 pr th) c, S.t1 pr th + 1 / S.inp.Gam ≤ t →
      c₀ * Readings.acoef pr.eta S.P t (x t) (Fin.last m) ≤ k)
    (hBd : S.P.Nlay (Fin.last m) * (|l| * |S.chi1 pr th| * H2) ≤ c₀ * k)
    (hΘ1 : (x (S.t1 pr th)).Theta (Fin.last m) < 0) (hΩ1 : (x (S.t1 pr th)).Omega (Fin.last m) < 0)
    {u₁ : ℝ} (hu₁ : Readings.slope (x (S.t1 pr th)) (Fin.last m) ≤ u₁) :
    ∀ t ∈ Icc (S.t1 pr th) c, (x t).Theta (Fin.last m) < 0 ∧
      -(c₀ * Real.tan (k * ℓ)) ≤ Readings.slope (x t) (Fin.last m) ∧
      Readings.slope (x t) (Fin.last m) ≤
        u₁ + S.P.Nlay (Fin.last m) * S.z1 pr th * (1 / S.inp.Gam) + c₀ * k * ℓ := by
  have hb := RecoverSPamp.bcoef_top_eq hpr hpf hΓ hΛ.le hbl hz2 hx h0
  obtain ⟨hb1, hb2⟩ := RecoverSPamp.bcoef_top_signs hpr hpf hH2 hΓ hΛ hbl hz2 hN hz1 hx h0
  have htd : S.t1 pr th ≤ S.t1 pr th + 1 / S.inp.Gam := by cas
  have h := slope_window hx (Fin.last m) htd hℓ0 hℓ hac
    (mul_nonneg hN hz1 : 0 ≤ S.P.Nlay (Fin.last m) * S.z1 pr th) ?_ hk hc₀ hlen hak ?_ hΘ1 hΩ1 hu₁
  · intro t ht
    obtain ⟨h1, h2, h3⟩ := h t ht
    refine ⟨h1, h2, h3.trans ?_⟩
    have : S.P.Nlay (Fin.last m) * S.z1 pr th * (S.t1 pr th + 1 / S.inp.Gam - S.t1 pr th) =
        S.P.Nlay (Fin.last m) * S.z1 pr th * (1 / S.inp.Gam) := by ring
    rw [this]
  · intro t ht htd'
    refine ⟨hb1 t (Ioo_subset_Icc_self ht) htd', ?_⟩
    rw [hb t (Ioo_subset_Icc_self ht),
      Stage1SteerMass.Zsteer_eq_first hpf (c := S.clock) hΓ hΛ (S.frozenAt pr th l) htd']
    change S.P.Nlay (Fin.last m) * (S.z1 pr th * (1 - pr.eta (S.inp.Gam * (t - S.t1 pr th)))) ≤ _
    have hη := (hpf.eta_range (S.inp.Gam * (t - S.t1 pr th))).1
    have : S.z1 pr th * (1 - pr.eta (S.inp.Gam * (t - S.t1 pr th))) ≤ S.z1 pr th := by nlinarith
    exact mul_le_mul_of_nonneg_left this hN
  · intro t ht htd'
    exact (hb2 t (Ioo_subset_Icc_self ht) htd').trans hBd

end SlopeTop
end StageAux
end Skeleton
end AffineCore

end
