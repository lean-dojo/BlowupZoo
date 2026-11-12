/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Assembly.Statement.Readout
import AffineCore.Assembly.Statement.Base
public import AffineCore.Assembly.Statement.LayerFacts
import AffineCore.Assembly.Proofs.BaseProfileSwap
import AffineCore.Skeleton.Construction.OrderChoice

/-!
# Theorem 7.6 (a): the temperature stays bounded

The amplitudes `θ*_m = C_Θ N_m^(-7/8)` are summable, and the temperature of an assembled solution is
at most the base bound `A₀/N₀ C_χ (2 F₀ + 1)` plus `2 F₀ ∑ θ*_m`, hence bounded on `[0, T*)`
(`TemperatureBoundedStatement.proof`). Each layer is bounded by `2 F₀ θ*_m` by the sup clause of the
cascade lemma.
-/

public section

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace AffineCore

namespace Assembly

open BoussinesqBlowup Planar

namespace TemperatureBoundedStatement

/-- For `N₁ > 1`, the tower grows at least doubly exponentially: `N₁^(2^j) ≤ N_{j+1}`. -/
private theorem N_lower (P : DesignParams) (N1 : ℝ) (hN1 : 1 < N1) :
    ∀ j : ℕ, N1 ^ (2 ^ j) ≤ N P N1 (j + 1)
  | 0 => by simp [N]
  | j + 1 => by
    rw [N, pow_succ, pow_mul]
    have h1 : 1 ≤ N P N1 (j + 1) :=
      (Construction.Cascade.OrderChoice.one_lt_N_succ P hN1 j).le
    calc (N1 ^ 2 ^ j) ^ 2 ≤ N P N1 (j + 1) ^ 2 :=
          pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans hN1.le) _)
            (N_lower P N1 hN1 j) 2
      _ ≤ N P N1 (j + 1) ^ Q P (j + 1 + 1) := pow_le_pow_right₀ h1 (by unfold Q; omega)

/-- For valid windows and a compatible design, `C_Θ > 0`. -/
private theorem CTheta_pos (W : LemmaSWindows) (P : DesignParams) (hW : W.Valid)
    (hPW : P.Compatible W) : 0 < W.CTheta := by
  have h1 : 0 < W.COmHat :=
    lt_trans (lt_trans (lt_trans (by norm_num) hW.vbar_gt) ((le_max_left _ _).trans_lt hPW.cv_gt))
      ((le_max_left _ _).trans_lt hPW.COmHat_gt)
  exact lt_trans (mul_pos (by linarith) (Real.exp_pos _)) hW.CTheta_gt

/-- For valid windows, a compatible design and `N₁ > 1`, the amplitudes `θ*_{m+1}` are summable,
since the tower grows faster than geometrically. -/
private theorem summable (W : LemmaSWindows) (P : DesignParams)
    (N1 : ℝ) (hW : W.Valid)
    (hPW : P.Compatible W) (hN1 : 1 < N1) :
    Summable (fun m : ℕ ↦ thetaStar P N1 W.CTheta (m + 1)) := by
  have hC := CTheta_pos W P hW hPW
  have hN1' : 0 ≤ N1 := zero_le_one.trans hN1.le
  set r : ℝ := N1 ^ (-(7 / 8 : ℝ)) with hr
  have hr0 : 0 ≤ r := Real.rpow_nonneg hN1' _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg hN1 (by norm_num)
  refine Summable.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_)
    ((summable_geometric_of_lt_one hr0 hr1).mul_left W.CTheta)
  · exact mul_nonneg hC.le (Real.rpow_nonneg (zero_le_one.trans
      (Construction.Cascade.OrderChoice.one_lt_N_succ P hN1 m).le) _)
  · unfold thetaStar
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    calc N P N1 (m + 1) ^ (-(7 / 8 : ℝ)) ≤ (N1 ^ (2 ^ m)) ^ (-(7 / 8 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (pow_pos (zero_lt_one.trans hN1) _)
            (N_lower P N1 hN1 m) (by norm_num)
      _ = r ^ (2 ^ m) := by
          rw [hr, ← Real.rpow_natCast_mul hN1', mul_comm, Real.rpow_mul_natCast hN1']
      _ ≤ r ^ m := pow_le_pow_of_le_one hr0 hr1.le (Nat.lt_two_pow_self).le

/-- `NestingLarge` forces `N₁ > 1`. -/
private theorem one_lt_N1 (W : LemmaSWindows) (P : DesignParams)
    (N1 : ℝ) (hW : W.Valid)
    (hN : TwoScale.NestingLarge W P N1) : 1 < N1 := by
  obtain ⟨h1, -, -, h4⟩ := hN
  rcases h1.lt_or_eq with h | h
  · exact h
  · exfalso
    rw [← h, Real.one_rpow, Real.one_rpow] at h4
    have hC : 1 ≤ W.CSig := by
      unfold LemmaSWindows.CSig
      have hz : 1 ≤ W.zetaHi := by linarith [hW.zetaHi_gt]
      have hG : 1 ≤ Real.exp W.Ghi := Real.one_le_exp (by linarith [hW.Ghi_gt, hW.vbar_gt])
      nlinarith
    linarith

/-- Part (a) for any temperature that is the base plus the sum of the layers, given the base bound
and the layer bounds `|θL m| ≤ 2 F₀ θ*_m`. -/
private theorem core (W : LemmaSWindows) (P : DesignParams)
    (B : ProfileBounds) (N1 : ℝ)
    (S : SkeletonReadout) (hP : P.Admissible)
    (hsum : Summable (fun m : ℕ ↦ thetaStar P N1 W.CTheta (m + 1)))
    (θb : ℝ → R2 → ℝ) (θL : ℕ → ℝ → R2 → ℝ) (θ : ℝ → R2 → ℝ)
    (hθ : ∀ t : ℝ, ∀ x : R2, θ t x = θb t x + ∑' j : ℕ, (if 1 ≤ j then θL j t x else 0))
    (hbase : ∀ Cχ : ℝ, (∀ y : R2, |P.chi0 y| ≤ Cχ) →
      ∀ t ∈ Ico 0 S.Tstar, ∀ x : R2, |θb t x| ≤ P.A0 / P.N0 * Cχ * (2 * B.FN 0 + 1))
    (hlayer : ∀ m : ℕ, 1 ≤ m →
      ∀ t ∈ Ico 0 S.Tstar, ∀ x : R2, |θL m t x| ≤ 2 * B.FN 0 * thetaStar P N1 W.CTheta m) :
    TemperatureBounded W P B N1 S θ := by
  have hbound : ∀ Cχ : ℝ, (∀ y : R2, |P.chi0 y| ≤ Cχ) → ∀ t ∈ Ico 0 S.Tstar, ∀ x : R2,
      |θ t x| ≤ P.A0 / P.N0 * Cχ * (2 * B.FN 0 + 1) +
        2 * B.FN 0 * ∑' m : ℕ, thetaStar P N1 W.CTheta (m + 1) := by
    intro Cχ hχ t ht x
    rw [hθ t x]
    set b : ℕ → ℝ := fun j ↦ if 1 ≤ j then 2 * B.FN 0 * thetaStar P N1 W.CTheta j else 0 with hb
    have hb1 : ∀ j : ℕ, b (j + 1) = 2 * B.FN 0 * thetaStar P N1 W.CTheta (j + 1) := fun j ↦ by rfl
    have hbs : Summable b := by
      rw [← summable_nat_add_iff 1]
      simp only [hb1]
      exact hsum.mul_left (2 * B.FN 0)
    have htsum : ∑' j : ℕ, b j = 2 * B.FN 0 * ∑' m : ℕ, thetaStar P N1 W.CTheta (m + 1) := by
      rw [hbs.tsum_eq_zero_add]
      simp only [hb1, tsum_mul_left]
      simp [hb]
    have hlay : |∑' j : ℕ, (if 1 ≤ j then θL j t x else 0)| ≤ ∑' j : ℕ, b j := by
      rw [← Real.norm_eq_abs]
      refine tsum_of_norm_bounded (f := fun j : ℕ ↦ if 1 ≤ j then θL j t x else 0) hbs.hasSum
        (fun j ↦ ?_)
      by_cases hj : 1 ≤ j
      · simp only [hb, ite_eq_left hj, Real.norm_eq_abs]
        exact hlayer j hj t ht x
      · simp [hb, ite_eq_right hj]
    calc |θb t x + ∑' j : ℕ, (if 1 ≤ j then θL j t x else 0)|
        ≤ |θb t x| + |∑' j : ℕ, (if 1 ≤ j then θL j t x else 0)| := abs_add_le _ _
      _ ≤ P.A0 / P.N0 * Cχ * (2 * B.FN 0 + 1) +
          2 * B.FN 0 * ∑' m : ℕ, thetaStar P N1 W.CTheta (m + 1) := by
        rw [← htsum]
        exact add_le_add (hbase Cχ hχ t ht x) hlay
  refine ⟨hsum, hbound, ?_⟩
  obtain ⟨hχsmooth, hχsupp, -, -⟩ := hP.chi0_cutoff
  obtain ⟨Cχ, hCχ⟩ := hχsmooth.continuous.bounded_above_of_compact_support hχsupp
  exact ⟨P.A0 / P.N0 * Cχ * (2 * B.FN 0 + 1) + 2 * B.FN 0 * ∑' m : ℕ,
      thetaStar P N1 W.CTheta (m + 1),
    fun t ht x ↦ hbound Cχ (fun y ↦ by simpa [Real.norm_eq_abs] using hCχ y) t ht x⟩

/-- From `LayersOf` and the cascade facts: each layer temperature is smooth, odd, supported in the
ball of radius `1/4`, vanishes before planting and is at most `2 F₀ θ*_m`. -/
theorem layerFacts_of_layersOf {W : LemmaSWindows} {P : DesignParams} {ε N1 : ℝ} {k : ℕ → ℕ}
    {S : SkeletonReadout} {θL ψL : ℕ → ℝ → R2 → ℝ} (hL : Fields.LayersOf W P ε N1 k S θL ψL)
    (hcf : ∀ m : ℕ, 1 ≤ m → ∀ (L : Cascade.LayerCoeffs) (Minv : ℝ → Mat2) (ah bh : ℝ → ℝ)
        (Sc : CascadeClasses.Scales) (Y : ℕ → Cascade.LevelPair),
        Cascade.CascadeFacts W P N1 k S m (Fields.thetaBelow P S θL m) (Fields.PsiBelow P S ψL m)
          L Minv ah bh Sc Y) :
    (∀ m, 1 ≤ m → ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ θL m z.1 z.2) (Ico 0 S.Tstar ×ˢ univ)) ∧
    (∀ m, 1 ≤ m → ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ψL m z.1 z.2) (Ico 0 S.Tstar ×ˢ univ)) ∧
    (∀ m, 1 ≤ m → ∀ t : ℝ, t ≤ S.tIn m → ∀ x : R2, θL m t x = 0 ∧ ψL m t x = 0) ∧
    (∀ m, 1 ≤ m → ∀ t ∈ Ico 0 S.Tstar, tsupport (θL m t) ⊆ Metric.closedBall (0 : R2) (1 / 4)) ∧
    (∀ m, 1 ≤ m → ∀ t ∈ Ico 0 S.Tstar, tsupport (ψL m t) ⊆ Metric.closedBall (0 : R2) (1 / 4)) ∧
    (∀ m, 1 ≤ m → OddOn (Ico 0 S.Tstar) (θL m)) ∧
    (∀ m, 1 ≤ m → EvenOn (Ico 0 S.Tstar) (ψL m)) ∧
    (∀ m, 1 ≤ m → ∀ Bf : ℝ, (∀ s : ℝ, |P.F s| ≤ Bf) →
      ∀ t ∈ Ico 0 S.Tstar, ∀ x : R2, |θL m t x| ≤ 2 * Bf * thetaStar P N1 W.CTheta m) ∧
    (∀ m, 1 ≤ m → ∀ j : ℕ, cnormST (Ico 0 S.Tstar) j (θL m) < ⊤) ∧
    (∀ m, 1 ≤ m → ∀ j : ℕ, cnormST (Ico 0 S.Tstar) j (ψL m) < ⊤) := by
  have key : ∀ m, 1 ≤ m →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ θL m z.1 z.2) (Ico 0 S.Tstar ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ψL m z.1 z.2) (Ico 0 S.Tstar ×ˢ univ) ∧
      (∀ t : ℝ, t ≤ S.tIn m → ∀ x : R2, θL m t x = 0 ∧ ψL m t x = 0) ∧
      (∀ t ∈ Ico 0 S.Tstar, tsupport (θL m t) ⊆ Metric.closedBall (0 : R2) (1 / 4) ∧
        tsupport (ψL m t) ⊆ Metric.closedBall (0 : R2) (1 / 4)) ∧
      OddOn (Ico 0 S.Tstar) (θL m) ∧ EvenOn (Ico 0 S.Tstar) (ψL m) ∧
      (∀ Bf : ℝ, (∀ s : ℝ, |P.F s| ≤ Bf) →
        ∀ t ∈ Ico 0 S.Tstar, ∀ x : R2, |θL m t x| ≤ 2 * Bf * thetaStar P N1 W.CTheta m) ∧
      (∀ j : ℕ, cnormST (Ico 0 S.Tstar) j (θL m) < ⊤ ∧ cnormST (Ico 0 S.Tstar) j (ψL m) < ⊤) := by
    intro m hm
    obtain ⟨L, Minv, ah, bh, Sc, Y, hSc, hpins, hY, hLS, hθ, hψ⟩ := hL.2.2 m hm
    obtain ⟨hi, -, -⟩ := hcf m hm L Minv ah bh Sc Y hSc hpins hY hLS
    obtain ⟨hreg, hpar, -, hgeom, hsup, -, hbdd, -, -⟩ := hi
    obtain ⟨h1, h2, h6, -⟩ := hreg
    obtain ⟨h10, h13, -⟩ := hpar
    have hθ' : θL m = Cascade.layerTheta P N1 k S m Y := hθ
    have hψ' : ψL m = Cascade.layerPsi P N1 k S m L Y := hψ
    rw [hθ', hψ']
    exact ⟨h1, h2, h6, hgeom.2, h10, h13, hsup, hbdd⟩
  exact ⟨fun m hm ↦ (key m hm).1, fun m hm ↦ (key m hm).2.1, fun m hm ↦ (key m hm).2.2.1,
    fun m hm t ht ↦ ((key m hm).2.2.2.1 t ht).1, fun m hm t ht ↦ ((key m hm).2.2.2.1 t ht).2,
    fun m hm ↦ (key m hm).2.2.2.2.1, fun m hm ↦ (key m hm).2.2.2.2.2.1,
    fun m hm ↦ (key m hm).2.2.2.2.2.2.1, fun m hm j ↦ ((key m hm).2.2.2.2.2.2.2 j).1,
    fun m hm j ↦ ((key m hm).2.2.2.2.2.2.2 j).2⟩

end TemperatureBoundedStatement

open Assembly.TemperatureBoundedStatement in
/-- Theorem 7.6 (a), the bound on the temperature, for every assembled solution on a readout in
full standing, given the cascade facts. -/
theorem TemperatureBoundedStatement.proof (hcf : CascadeFactsClosed) :
    TemperatureBoundedStatement := by
  intro W A C P B ε N1 k S hH θ p fθ u fu hasm
  obtain ⟨θL, ψL, hL, hθ, -, -, -, -⟩ := hasm
  have hW : W.Valid := hH.budg.skel.valid
  have hP : P.Admissible := hH.budg.skel.admissible
  have hPW : P.Compatible W := hH.budg.skel.compatible
  have hN1 : 1 < N1 := one_lt_N1 W P N1 hW hH.nesting
  have hF : ∀ s : ℝ, |P.F s| ≤ B.FN 0 := fun s ↦ by
    have h := hH.budg.skel.holds.2.2.1 0 s
    rwa [iteratedDeriv_zero, Real.norm_eq_abs] at h
  obtain ⟨-, -, -, -, -, -, -, hsup, -, -⟩ :=
    layerFacts_of_layersOf hL (hcf W A C P B ε N1 k S hH θL ψL hL)
  exact core W P B N1 S hP (TemperatureBoundedStatement.summable W P N1 hW hPW hN1)
    (Fields.baseTheta P S) θL θ (fun t x ↦ by rw [hθ]; rfl)
    (BaseProfileSwapStatement.proof W A C P B ε N1 k S hH.budg).2.2.2.2.2.2.1
    (fun m hm t ht x ↦ hsup m hm (B.FN 0) hF t ht x)

end Assembly

end AffineCore
