/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Bounds

import AffineCore.Cascade.Construction.HypFacets
import AffineCore.Cascade.Construction.LevelSettingFacets
public import AffineCore.Cascade.Construction.LevelDataAllOrders

/-!
# All order bounds of the coefficients `kap`, `c1` and `c2`

The force regularity part of the cascade lemma needs the coefficients `kap = |ζ|²`, `c1 = ⟨J ζ, G⟩`
and `c2 = ζ_0` of a layer in the time class at every order. `kap_c1_c2_allOrders` gives one
nondecreasing sequence of amplitudes `A n ≥ 1` that works for all three, from the base cascade
hypotheses and the level data facts of the layer. The other lemmas are closure rules for all order
bounds.
-/

public section

noncomputable section
open Real Set
open scoped ContDiff

namespace AffineCore.Construction.Cascade.ForcesCoeffsAllOrdersAux

open BoussinesqBlowup AffineCore.Cascade

/-- All order bounds pass through a continuous linear map. -/
private theorem aob_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F]
    [NormedSpace ℝ F] {a b : ℝ} {f : ℝ → E} (hf : LevelDataAllOrders.AllOrderBounds (Ico a b) f)
    (L : E →L[ℝ] F) :
    LevelDataAllOrders.AllOrderBounds (Ico a b) (fun t ↦ L (f t)) := by
  refine ⟨L.contDiff.comp_contDiffOn hf.1, fun n ↦ ?_⟩
  obtain ⟨K, hK⟩ := hf.2 n
  refine ⟨‖L‖ * K, fun t ht ↦ ?_⟩
  have h1 := L.norm_iteratedFDerivWithin_comp_left (hf.1 t ht)
    (uniqueDiffOn_Ico a b) ht (n := n) (by exact_mod_cast le_top)
  rw [← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
  exact hK t ht

/-- All order bounds are closed under products. -/
private theorem aob_mul {a b : ℝ} {f g : ℝ → ℝ} (hf : LevelDataAllOrders.AllOrderBounds (Ico a b) f)
    (hg : LevelDataAllOrders.AllOrderBounds (Ico a b) g) :
      LevelDataAllOrders.AllOrderBounds (Ico a b) (fun t ↦ f t * g t) := by
  classical
  refine ⟨hf.1.mul hg.1, fun n ↦ ?_⟩
  choose Kf hKf using hf.2
  choose Kg hKg using hg.2
  refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * Kf i * Kg (n - i), fun t ht ↦ ?_⟩
  have h1 := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (A := ℝ) hf.1 hg.1 (uniqueDiffOn_Ico a b)
    ht (n := n) (N := ∞) (by exact_mod_cast le_top)
  rw [← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
  refine h1.trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
    norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  exact mul_le_mul (hKf i t ht) (hKg (n - i) t ht) (norm_nonneg _)
    ((norm_nonneg _).trans (hKf i t ht))

/-- All order bounds are closed under differences. -/
private theorem aob_sub {a b : ℝ} {f g : ℝ → ℝ} (hf : LevelDataAllOrders.AllOrderBounds (Ico a b) f)
    (hg : LevelDataAllOrders.AllOrderBounds (Ico a b) g) :
      LevelDataAllOrders.AllOrderBounds (Ico a b) (fun t ↦ f t - g t) := by
  refine ⟨hf.1.sub hg.1, fun n ↦ ?_⟩
  obtain ⟨Kf, hKf⟩ := hf.2 n
  obtain ⟨Kg, hKg⟩ := hg.2 n
  refine ⟨Kf + Kg, fun t ht ↦ ?_⟩
  have e : iteratedDerivWithin n (fun t ↦ f t - g t) (Ico a b) t
      = iteratedDerivWithin n f (Ico a b) t - iteratedDerivWithin n g (Ico a b) t :=
    iteratedDerivWithin_sub ht (uniqueDiffOn_Ico a b) ((hf.1 t ht).of_le (by exact_mod_cast le_top))
      ((hg.1 t ht).of_le (by exact_mod_cast le_top))
  rw [e]
  exact (norm_sub_le _ _).trans (add_le_add (hKf t ht) (hKg t ht))

/-- A smooth coefficient that agrees on the window with a function with all order bounds has bounded
derivatives of every order on the window. -/
private theorem deriv_bounds_of_eqOn {D : CascadeClasses.Frame} {c X : ℝ → ℝ}
    (hs : ContDiffOn ℝ ∞ c D.cdom) (hX : LevelDataAllOrders.AllOrderBounds D.I X)
    (hcX : EqOn c X D.I) :
    ∀ n : ℕ, ∃ K : ℝ, ∀ t ∈ D.I, |iteratedDeriv n c t| ≤ K := by
  intro n
  obtain ⟨K, hK⟩ := hX.2 n
  refine ⟨K, fun t ht ↦ ?_⟩
  have hct : ContDiffAt ℝ (n : ℕ) c t :=
    (hs.contDiffAt (D.isOpen_cdom.mem_nhds (D.I_subset_cdom ht))).of_le (by exact_mod_cast le_top)
  have e : iteratedDerivWithin n c D.I t = iteratedDerivWithin n X D.I t :=
    iteratedDerivWithin_congr hcX ht
  rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ico D.tin D.Tstar) hct ht]
  change |iteratedDerivWithin n c D.I t| ≤ K
  rw [e, ← Real.norm_eq_abs]
  exact hK t ht

/-- `⟨J ξ, g⟩ = ξ_0 g_1 - ξ_1 g_0` for the rotation `J`. -/
private theorem inner_Jrot (ξ g : R2) : inner ℝ (Jrot ξ) g = ξ 0 * g 1 - ξ 1 * g 0 := by
  simp [Jrot, EuclideanSpace.inner_eq_star_dotProduct, e]
  ring

/-- A nondecreasing sequence `A n ≥ 1` such that `kap`, `c1` and `c2` of the layer lie in the time
class with amplitude `A n` at every order `n`, from the base cascade hypotheses, the layer scales
and `LevelDataOK`. -/
theorem kap_c1_c2_allOrders {W : LemmaSWindows} {Lc : CascadeLetters} {P : DesignParams}
    {B : ProfileBounds} {ε N1 : ℝ} {k : ℕ → ℕ} {S : SkeletonReadout} {m : ℕ}
    {Cb Cprime cj CRc : ℕ → ℝ} {K : ℝ} {Kmaster : ℕ → ℝ}
    (hbase : CascadeHypBase W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster)
    {Sc : CascadeClasses.Scales} (hLS : IsLayerScales P N1 S m Sc)
    {L : LayerCoeffs} {Minv : ℝ → Mat2} {w Θ Ωh PΘ PΩ : ℝ → ℝ} {F : ℝ → ℝ} {f : R2 → ℝ}
    {ah bh : ℝ → ℝ}
    (hdata : LevelDataOK Sc.toFrame L (S.M m) Minv (S.zeta m) (S.Gbelow P N1 k m) w Θ Ωh PΘ PΩ F
      f ah bh) :
    ∃ A : ℕ → ℝ,
      Monotone A ∧ (∀ n, 1 ≤ A n) ∧ ∀ n,
      CascadeClasses.TMem Sc.toFrame (fun _ ↦ 1) (A n) n L.kap ∧
      CascadeClasses.TMem Sc.toFrame (fun _ ↦ 1) (A n) n L.c1 ∧
      CascadeClasses.TMem Sc.toFrame (fun _ ↦ 1) (A n) n L.c2 := by
  obtain ⟨⟨-, htin, hT, -, -, -⟩, -, -, -, -⟩ := hLS
  set D := Sc.toFrame
  have hI : D.I = S.Iwin m := by
    change Ico Sc.toFrame.tin Sc.toFrame.Tstar = Ico (S.tIn m) S.Tstar; rw [htin, hT]
  have hζ : LevelDataAllOrders.AllOrderBounds D.I (S.zeta m) := by
    rw [hI]; exact ⟨hbase.smooth_zeta.1, hbase.smooth_zeta.2⟩
  have hG : LevelDataAllOrders.AllOrderBounds D.I (S.Gbelow P N1 k m) := by
    rw [hI]; exact ⟨hbase.smooth_gbelow.1, hbase.smooth_gbelow.2⟩
  have hκ : LevelDataAllOrders.AllOrderBounds D.I (kap S m) := by
    rw [hI]; exact ⟨hbase.smooth_kap.1, hbase.smooth_kap.2⟩
  have hIco : D.I = Ico D.tin D.Tstar := rfl
  have hζi : ∀ i : Fin 2, LevelDataAllOrders.AllOrderBounds D.I (fun t ↦ (S.zeta m t) i) :=
    fun i ↦ by
    rw [hIco] at hζ ⊢; exact aob_clm hζ (EuclideanSpace.proj i)
  have hGi : ∀ i : Fin 2, LevelDataAllOrders.AllOrderBounds D.I (fun t ↦ (S.Gbelow P N1 k m t) i) :=
    fun i ↦ by
    rw [hIco] at hG ⊢; exact aob_clm hG (EuclideanSpace.proj i)
  have hX1 : LevelDataAllOrders.AllOrderBounds D.I (fun t ↦
      (S.zeta m t) 0 * (S.Gbelow P N1 k m t) 1 - (S.zeta m t) 1 * (S.Gbelow P N1 k m t) 0) := by
    rw [hIco] at hζi hGi ⊢
    exact aob_sub (aob_mul (hζi 0) (hGi 1)) (aob_mul (hζi 1) (hGi 0))
  obtain ⟨Aκ, hmκ, h1κ, hκT⟩ := CascadeClasses.TMem.ofAllOrders hdata.kap_smooth
    (deriv_bounds_of_eqOn hdata.kap_smooth hκ (fun t ht ↦ hdata.kap_eq ht))
  obtain ⟨A1, hm1, _, h1T⟩ := CascadeClasses.TMem.ofAllOrders hdata.c1_smooth
    (deriv_bounds_of_eqOn hdata.c1_smooth hX1
      (fun t ht ↦ by rw [hdata.c1_eq ht, inner_Jrot]))
  obtain ⟨A2, hm2, _, h2T⟩ := CascadeClasses.TMem.ofAllOrders hdata.c2_smooth
    (deriv_bounds_of_eqOn hdata.c2_smooth (hζi 0) (fun t ht ↦ hdata.c2_eq ht))
  refine ⟨fun n ↦ max (Aκ n) (max (A1 n) (A2 n)), fun a b hab ↦ max_le_max (hmκ hab)
    (max_le_max (hm1 hab) (hm2 hab)), fun n ↦ (h1κ n).trans (le_max_left _ _), fun n ↦ ?_⟩
  have hw : ∀ t ∈ D.I, (0 : ℝ) ≤ (fun _ : ℝ ↦ (1 : ℝ)) t := fun _ _ ↦ zero_le_one
  exact ⟨(hκT n).mono hw (le_max_left _ _) le_rfl,
    (h1T n).mono hw ((le_max_left _ _).trans (le_max_right _ _)) le_rfl,
    (h2T n).mono hw ((le_max_right _ _).trans (le_max_right _ _)) le_rfl⟩

end AffineCore.Construction.Cascade.ForcesCoeffsAllOrdersAux
