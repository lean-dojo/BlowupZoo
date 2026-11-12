/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd

public import EulerBlowup.Layer.Recipe.QuadPres

/-!
# Envelopes of the partial sums and rows G5 and O12

Envelope bounds on the pieces give the envelope hypotheses `EnvHypRing`
(`envHyp_of_envBound_ring`), and the partial sums of the pieces satisfy them with the sizes
summed (`sumTo_envHyp_ring`). We prove the rows G5 and O12 of the table of source bounds, for the
quadratic swirl and vorticity sources of a piece (`row_G5`, `row_O12`), and start row O13 with
the product bound `row_O13_aux_pair`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
open BoussinesqBlowup.Layer.Def46 (sumTo)

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE

variable {κ : ℝ} {M : ℕ} {g : RingGeom} {B : NodeBackground g}

/-- Envelope bounds on piece `i` give the envelope hypotheses `EnvHypRing` for its swirl and
vorticity envelopes, with radius `γ* ℓ`, frequency `N ^ (2β)` and the sizes of the bound, and
`1 / r₀ ≤ N ^ (2β)`. -/
theorem envHyp_of_envBound_ring (rg : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg →
      ∀ (C₀ : ℝ) (j mtop : ℕ), EnvBoundUpTo (pieces Pr p R Nprev) p κ B R C₀ j mtop →
      (∀ i, 1 ≤ i → i ≤ j → ∀ s ∈ Icc B.tIn B.τ, ∀ (l : ℕ), 1 ≤ l → ∀ q : Fin 2,
        EnvHypRing rg ((piece Pr p R Nprev i).th.g l q s) (p.gammaStar * p.ell)
          (max 0 (C₀ * Real.log p.N ^ C₀ * envScale p R i s)) (p.N ^ (2 * p.β)) (p.N * l) mtop ∧
        EnvHypRing rg ((piece Pr p R Nprev i).om.g l q s) (p.gammaStar * p.ell)
          (max 0 (B.nu κ p.N * l * (C₀ * Real.log p.N ^ C₀ * envScale p R i s))) (p.N ^ (2 * p.β))
            (p.N * l) mtop) ∧
      rg.r₀⁻¹ ≤ p.N ^ (2 * p.β) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, fun p hp _ ↦ absurd (hp ▸ p.β_pos) hβ⟩
  obtain ⟨N₀, hN₀⟩ := Layer.polylog_absorb 1 Cg (2 * β) (by linarith)
  obtain ⟨N₁, h⟩ := row_G3_aux_envHyp rg Pr β Cg
  refine ⟨max N₀ N₁, fun p hpβ hpN κ B R K Nprev hH C₀ j mtop hE ↦ ⟨fun i hi hij s hs l hl q ↦
    h p hpβ ((le_max_right _ _).trans hpN) R K Nprev hH C₀ i mtop hi s hs (fun m hm ↦
      hE i hi hij m hm s hs) l hl q, ?_⟩⟩
  have := hN₀ p.N ((le_max_left _ _).trans hpN)
  rw [one_mul, ← hpβ] at this
  exact hH.r0_gauge.2.trans this

/-- Envelope hypotheses pass to any larger size. -/
theorem envHypRing_mono_size {rg : RingGeom} {g : R2 → ℝ}
    {ℓ' G0 G0' lam Nl : ℝ} {imax : ℕ}
    (h : EnvHypRing rg g ℓ' G0 lam Nl imax) (hle : G0 ≤ G0') :
      EnvHypRing rg g ℓ' G0' lam Nl imax := by
  refine ⟨h.smooth, h.supp, h.G0_nonneg.trans hle, h.r0inv_le_lam, h.lam_le,
      h.lam_ell, fun i hi ↦ ?_⟩
  refine (h.bound i hi).trans (ENNReal.ofReal_le_ofReal ?_)
  exact mul_le_mul_of_nonneg_right hle
      (pow_nonneg (le_trans (inv_pos.2 rg.r₀_pos).le h.r0inv_le_lam) _)

/-- A sum of `n` envelopes satisfying the envelope hypotheses with size `G` satisfies them with size
`n G`. -/
private theorem lemma48_sumTo_env_ring_aux_envHyp_sum {rg : RingGeom} {ℓ' G lam Nl : ℝ} {imax : ℕ}
    (f : ℕ → R2 → ℝ) (n : ℕ)
    (hG : 0 ≤ G) (hlam1 : rg.r₀⁻¹ ≤ lam) (hlamN : lam ≤ Nl) (hlamℓ : 1 ≤ lam * ℓ')
    (h : ∀ i < n, EnvHypRing rg (f i) ℓ' G lam Nl imax) :
    EnvHypRing rg (fun x ↦ ∑ i ∈ Finset.range n, f i x) ℓ' (n * G) lam Nl imax := by
  have hs : ∀ i ∈ Finset.range n, ContDiff ℝ ∞ (fun x ↦ f i x) := fun i hi ↦
    (h i (Finset.mem_range.mp hi)).smooth
  refine ⟨ContDiff.sum hs, ?_, by positivity, hlam1, hlamN, hlamℓ, fun i hi ↦ ?_⟩
  · induction n with
    | zero =>
        simp only [Finset.range_zero, Finset.sum_empty]
        intro x hx
        exfalso
        have : tsupport (fun _ : R2 ↦ (0 : ℝ)) = ∅ := by norm_num
        rw [this] at hx; exact hx
    | succ n ih =>
        have hfun : (fun x ↦ ∑ i ∈ Finset.range (n + 1), f i x) =
            fun x ↦ (∑ i ∈ Finset.range n, f i x) + f n x := by
          funext x; rw [Finset.sum_range_succ]
        rw [hfun]
        refine (tsupport_add (fun x ↦ ∑ i ∈ Finset.range n, f i x) (f n)).trans
          (Set.union_subset (ih (fun i hi ↦ h i (by omega)) (fun i hi ↦ hs i
            (Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)))) (h n
              (by omega)).supp)
  · have hle := Analysis.cnorm_finset_sum_le i (fun k x ↦ f k x) n (fun k hk ↦
      (h k hk).smooth.of_le (by exact_mod_cast le_top))
    refine hle.trans ?_
    have heach : ∀ k ∈ Finset.range n, Analysis.cnorm i (fun x ↦ f k x) ≤
        ENNReal.ofReal (G * lam ^ i) :=
      fun k hk ↦ (h k (Finset.mem_range.mp hk)).bound i hi
    refine (Finset.sum_le_sum heach).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg n), mul_assoc]

/-- For `i ≥ 1` the size `envScale i` lies between 0 and `envScale 1`. -/
theorem envScale_le_envScale_one_ring (p : Layer.LayerParams) {κ : ℝ} {rg : RingGeom}
    {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B)
    (t : ℝ) (hgr : 0 ≤ R.growth t) (hN1 : 1 ≤ p.N) (i : ℕ) (hi : 1 ≤ i) :
    0 ≤ envScale p R i t ∧ envScale p R i t ≤ envScale p R 1 t := by
  have hts : 0 ≤ p.thetaSeed := p.thetaSeed_pos.le
  unfold envScale
  have h1 : p.N ^ (-(p.β * ((i : ℝ) - 1))) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos hN1
    have : (1 : ℝ) ≤ i := by exact_mod_cast hi
    nlinarith [p.β_pos]
  have h2 : p.N ^ (-(p.β * (((1 : ℕ) : ℝ) - 1))) = 1 := by norm_num
  rw [h2, mul_one]
  exact ⟨by positivity, mul_le_of_le_one_right (by positivity) h1⟩

/-- The zero envelope satisfies the envelope hypotheses. -/
private theorem lemma48_sumTo_env_ring_aux_envHyp_zero {rg : RingGeom} {ℓ' G lam Nl : ℝ} {imax : ℕ}
    (hG : 0 ≤ G) (hlam1 : rg.r₀⁻¹ ≤ lam)
    (hlamN : lam ≤ Nl) (hlamℓ : 1 ≤ lam * ℓ') :
      EnvHypRing rg (fun _ : R2 ↦ (0 : ℝ)) ℓ' G lam Nl imax := by
  refine ⟨contDiff_const, ?_, hG, hlam1, hlamN, hlamℓ, fun i _ ↦ ?_⟩
  · have : tsupport (fun _ : R2 ↦ (0 : ℝ)) = ∅ := by rw [tsupport_eq_empty_iff]; rfl
    rw [this]; exact Set.empty_subset _
  · rw [Analysis.cnorm_zero]; exact bot_le

/-- Envelope hypotheses for the partial sums of the pieces: the sum of the first `n` pieces
satisfies `EnvHypRing` with size `n max 0 (C₀ (log N) ^ C₀) envScale 1`, times `ν l` for the
vorticity. -/
theorem sumTo_envHyp_ring (rg : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground rg} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (C₀ : ℝ) (j mtop : ℕ), EnvBoundUpTo (pieces Pr p R Nprev) p κ B R C₀ j mtop →
      ∀ n ≤ j, ∀ t ∈ Icc B.tIn B.τ,
        (∀ q : Fin 2, (sumTo (pieceFam Pr p R Nprev j) n).th.g 0 q t = (fun _ ↦ 0) ∧
          (sumTo (pieceFam Pr p R Nprev j) n).om.g 0 q t = (fun _ ↦ 0)) ∧
        ((sumTo (pieceFam Pr p R Nprev j) n).th.L ≤ 2 ^ n ∧
          (sumTo (pieceFam Pr p R Nprev j) n).om.L ≤ 2 ^ n) ∧
        ∀ (l : ℕ), 1 ≤ l → ∀ q : Fin 2,
          EnvHypRing rg ((sumTo (pieceFam Pr p R Nprev j) n).th.g l q t)
            (p.gammaStar * p.ell)
            (n * (max 0 (C₀ * Real.log p.N ^ C₀) * envScale p R 1 t)) (p.N ^ (2 * p.β))
              (p.N * l) mtop ∧
          EnvHypRing rg ((sumTo (pieceFam Pr p R Nprev j) n).om.g l q t)
            (p.gammaStar * p.ell)
            ((B.nu κ p.N * (n * (max 0 (C₀ * Real.log p.N ^ C₀) * envScale p R 1 t))) * l)
            (p.N ^ (2 * p.β)) (p.N * l) mtop := by
  obtain ⟨N₁, hEH⟩ := envHyp_of_envBound_ring rg Pr β Cg
  refine ⟨N₁, ?_⟩
  intro p hp hN κ B R K Nprev hS hA C₀ j mtop hEnv n hn t ht
  have hG := hS.gauge
  set Z := pieceFam Pr p R Nprev j
  set F : ℕ → Layer.Pres2 := fun i ↦ Z (i + 1)
  have hsumTo : sumTo Z n = Layer.Pres2.sum F n := rfl
  have hstab := pjw_s_pot_6_auxdStable Pr p R Nprev j
  have hFi : ∀ i, i + 1 ≤ j → F i = piece Pr p R Nprev (i + 1) := fun i hi ↦ (hstab (i + 1)).1 hi
  have hFz : ∀ i, j < i + 1 → F i = Layer.Pres2.zero := fun i hi ↦ (hstab (i + 1)).2 hi
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hγ1 : 1 ≤ p.gammaStar := hG.one_le_gammaStar
  have hr0lam : rg.r₀⁻¹ ≤ p.N ^ (2 * p.β) := (hEH p hp hN R K Nprev hS C₀ j mtop hEnv).2
  have hlamℓ : 1 ≤ p.N ^ (2 * p.β) * (p.gammaStar * p.ell) := by
    unfold Layer.LayerParams.ell
    rw [show p.N ^ (2 * p.β) * (p.gammaStar * p.N ^ (-(2 * p.β))) =
      p.gammaStar * (p.N ^ (2 * p.β) * p.N ^ (-(2 * p.β))) by ring, ← Real.rpow_add hNpos]
    norm_num; exact hγ1
  have hlamN : ∀ l : ℕ, 1 ≤ l → p.N ^ (2 * p.β) ≤ p.N * l := by
    intro l hl
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
    calc p.N ^ (2 * p.β) ≤ p.N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1
          (by linarith [p.β_le])
      _ = p.N * 1 := by rw [Real.rpow_one, mul_one]
      _ ≤ p.N * l := by gcongr
  have hnu0 : 0 ≤ B.nu κ p.N := by
    change 0 ≤ p.N * Real.sqrt (κ / B.Aflat); positivity
  obtain ⟨hgr0, -⟩ := hA t ht
  set Cp : ℝ := max 0 (C₀ * Real.log p.N ^ C₀)
  have hCp0 : 0 ≤ Cp := le_max_left _ _
  have hE1 : 0 ≤ envScale p R 1 t :=
    (envScale_le_envScale_one_ring p R t hgr0 hN1 1 le_rfl).1
  have hGth : ∀ i, 1 ≤ i → max 0 (C₀ * Real.log p.N ^ C₀ * envScale p R i t) ≤
      Cp * envScale p R 1 t := by
    intro i hi
    obtain ⟨hEi0, hEi⟩ := envScale_le_envScale_one_ring p R t hgr0 hN1 i hi
    refine max_le (by positivity) ?_
    calc C₀ * Real.log p.N ^ C₀ * envScale p R i t ≤ Cp * envScale p R i t :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hEi0
      _ ≤ Cp * envScale p R 1 t := mul_le_mul_of_nonneg_left hEi hCp0
  have hGom : ∀ i, 1 ≤ i → ∀ l : ℕ,
      max 0 (B.nu κ p.N * l * (C₀ * Real.log p.N ^ C₀ * envScale p R i t)) ≤
        B.nu κ p.N * (Cp * envScale p R 1 t) * l := by
    intro i hi l
    have h1 := hGth i hi
    refine max_le (by positivity) ?_
    calc B.nu κ p.N * l * (C₀ * Real.log p.N ^ C₀ * envScale p R i t)
        ≤ B.nu κ p.N * l * (Cp * envScale p R 1 t) :=
          mul_le_mul_of_nonneg_left ((le_max_right _ _).trans h1) (by positivity)
      _ = _ := by ring
  obtain ⟨hLth, hLom⟩ := Layer.piece_bands_auxLsum (F := F) (fun i ↦ by
      rcases le_or_gt (i + 1) j with h | h
      · rw [hFi i h]
        obtain ⟨h1, h2, -⟩ := piece_bands_ring Pr p R Nprev (i + 1) (by omega)
        exact ⟨h1, h2⟩
      · rw [hFz i h]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩) n
  refine ⟨fun q ↦ ⟨?_, ?_⟩, ⟨hLth, hLom⟩, fun l hl q ↦ ⟨?_, ?_⟩⟩
  · funext x
    rw [hsumTo, (Layer.pres2_sum_coef F 0 q t x n).1]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hij : i + 1 ≤ j := by have := Finset.mem_range.mp hi; omega
    unfold Analysis.Pres.coef
    rw [ite_eq_left (Nat.zero_le _), hFi i hij]
    obtain ⟨-, -, -, -, hz, -⟩ := piece_bands_ring Pr p R Nprev (i + 1) (by omega)
    rw [hz q t]
  · funext x
    rw [hsumTo, (Layer.pres2_sum_coef F 0 q t x n).2]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hij : i + 1 ≤ j := by have := Finset.mem_range.mp hi; omega
    unfold Analysis.Pres.coef
    rw [ite_eq_left (Nat.zero_le _), hFi i hij]
    obtain ⟨-, -, -, -, -, hz, -⟩ := piece_bands_ring Pr p R Nprev (i + 1) (by omega)
    rw [hz q t]
  · have hfun : (sumTo Z n).th.g l q t = fun x ↦ ∑ i ∈ Finset.range n,
        (F i).th.coef l q t x := by
      funext x; rw [hsumTo, (Layer.pres2_sum_coef F l q t x n).1]
    rw [hfun]
    refine lemma48_sumTo_env_ring_aux_envHyp_sum (fun i x ↦ (F i).th.coef l q t x) n (by positivity)
        hr0lam (hlamN l hl)
      hlamℓ fun i hi ↦ ?_
    have hij : i + 1 ≤ j := by omega
    have hcoef : (fun x ↦ (F i).th.coef l q t x) =
        if l ≤ (F i).th.L then (F i).th.g l q t else fun _ ↦ 0 := by
      funext x; unfold Analysis.Pres.coef; split_ifs <;> rfl
    rw [hcoef]
    split_ifs with hL
    · rw [hFi i hij]
      exact envHypRing_mono_size
        ((hEH p hp hN R K Nprev hS C₀ j mtop hEnv).1 (i + 1) (by omega) hij t ht l hl q).1
          (hGth (i + 1) (by omega))
    · exact lemma48_sumTo_env_ring_aux_envHyp_zero (by positivity) hr0lam (hlamN l hl) hlamℓ
  · have hfun : (sumTo Z n).om.g l q t = fun x ↦ ∑ i ∈ Finset.range n,
        (F i).om.coef l q t x := by
      funext x; rw [hsumTo, (Layer.pres2_sum_coef F l q t x n).2]
    rw [hfun]
    have key : EnvHypRing rg (fun x ↦ ∑ i ∈ Finset.range n, (F i).om.coef l q t x)
        (p.gammaStar * p.ell)
        (n * (B.nu κ p.N * (Cp * envScale p R 1 t) * l)) (p.N ^ (2 * p.β)) (p.N * l) mtop := by
      refine lemma48_sumTo_env_ring_aux_envHyp_sum (fun i x ↦ (F i).om.coef l q t x) n
          (by positivity) hr0lam
        (hlamN l hl) hlamℓ fun i hi ↦ ?_
      have hij : i + 1 ≤ j := by omega
      have hcoef : (fun x ↦ (F i).om.coef l q t x) =
          if l ≤ (F i).om.L then (F i).om.g l q t else fun _ ↦ 0 := by
        funext x; unfold Analysis.Pres.coef; split_ifs <;> rfl
      rw [hcoef]
      split_ifs with hL
      · rw [hFi i hij]
        exact envHypRing_mono_size
          ((hEH p hp hN R K Nprev hS C₀ j mtop hEnv).1 (i + 1) (by omega) hij t ht l hl q).2
          (hGom (i + 1) (by omega) l)
      · exact lemma48_sumTo_env_ring_aux_envHyp_zero (by positivity) hr0lam (hlamN l hl) hlamℓ
    have heq : (n : ℝ) * (B.nu κ p.N * (Cp * envScale p R 1 t) * l) =
        B.nu κ p.N * (n * (Cp * envScale p R 1 t)) * l := by ring
    rw [heq] at key
    exact key

/-- Lowering the order `imax` keeps the envelope hypotheses. -/
theorem row_G5_aux_envMono {rg : RingGeom} {f : R2 → ℝ} {ℓ' G0 lam Nl : ℝ} {imax imax' : ℕ}
    (hle : imax' ≤ imax)
    (h : EnvHypRing rg f ℓ' G0 lam Nl imax) : EnvHypRing rg f ℓ' G0 lam Nl imax' :=
  ⟨h.smooth, h.supp, h.G0_nonneg, h.r0inv_le_lam, h.lam_le, h.lam_ell, fun i hi ↦
    h.bound i (hi.trans hle)⟩

/-- `max 0 (a x) = a max 0 x` for `a ≥ 0`. -/
private theorem row_G5_aux_maxmul (a x : ℝ) (ha : 0 ≤ a) : max 0 (a * x) = a * max 0 x := by
  rcases le_or_gt 0 x with h | h
  · rw [max_eq_right h, max_eq_right (mul_nonneg ha h)]
  · rw [max_eq_left h.le, mul_zero, max_eq_left (by nlinarith)]

/-- An equality of sizes transports the envelope hypotheses. -/
private theorem row_G5_aux_envG0 {rg : RingGeom} {f : R2 → ℝ} {ℓ' G0 G0' lam Nl : ℝ} {imax : ℕ}
    (hG : G0 = G0')
    (h : EnvHypRing rg f ℓ' G0 lam Nl imax) : EnvHypRing rg f ℓ' G0' lam Nl imax := by
      subst hG; exact h

/-- Smoothness and a `C^m` bound pass from an envelope to its coefficient. -/
private theorem row_G5_aux_coefBound {P : Analysis.Pres} {t : ℝ} {l : ℕ} {s : Fin 2} {m : ℕ} {b : ℝ}
    (hP : ContDiff ℝ ∞ (P.g l s t) ∧ Analysis.cnorm m (P.g l s t) ≤ ENNReal.ofReal b) :
    ContDiff ℝ ∞ (P.coef l s t) ∧ Analysis.cnorm m (P.coef l s t) ≤ ENNReal.ofReal b := by
  by_cases hl : l ≤ P.L
  · have : P.coef l s t = P.g l s t := by funext x; simp [Analysis.Pres.coef, hl]
    rw [this]; exact hP
  · have : P.coef l s t = fun _ ↦ 0 := by funext x; simp [Analysis.Pres.coef, hl]
    rw [this]; exact ⟨contDiff_const, Layer.cnorm_zero_fun_le m _⟩

/-- The bound of row G5: the quadratic swirl source of piece `j` satisfies the row bound with
exponent `-1 + 3β`. -/
private theorem row_G5_auxG5 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M →
      EnvBoundUpTo (pieces Pr p R Nprev) p κ B R C₀ j (m + 2 * p.M + 3) →
      ∀ s ∈ Icc B.tIn B.τ,
        RowHoldsGamma (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C j m s .G5
          (-1 + 3 * p.β) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, fun m j _ C₀ ↦ ⟨0, fun p hp ↦ absurd (hp ▸ p.β_pos) hβ⟩⟩
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  clear_value Mβ
  obtain ⟨N1, hN1⟩ := envHyp_of_envBound_ring g Pr β Cg
  obtain ⟨N2, hN2⟩ := sumTo_envHyp_ring g Pr β Cg
  refine ⟨max N1 N2, fun m j hj C₀ ↦ ?_⟩
  obtain ⟨Cq, hCq, eq, hquad0⟩ := exists_cnorm_quad_pres_le_ring g m Mβ (2 ^ Mβ)
  set A₀ : ℝ := 128 * Cq * 2 ^ eq * (Mβ : ℝ) * ((2 : ℝ) ^ Mβ + 1) ^ 3 * (|C₀| * |C₀|) with hA₀
  set a₀ : ℝ := 2 * |C₀| + |Cg| * (eq : ℝ) with ha₀
  clear_value A₀ a₀
  refine ⟨max A₀ a₀, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA hjM hE t ht l s
  have hpN1 : N1 ≤ p.N := le_trans (le_max_left _ _) hpN
  have hpN2 : N2 ≤ p.N := le_trans (le_max_right _ _) hpN
  have hpM : p.M = Mβ := by simp only [Layer.LayerParams.M, hpβ, hMβ]
  have hwf := hH.wf
  have hG := hH.gauge
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1' : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hg1 : 1 ≤ p.gauge Cg := K.P_one.trans hG.P
  have hgpow : ∀ k : ℕ, p.gauge Cg ^ k ≤ Real.log p.N ^ (|Cg| * k) := p.gauge_pow_le hlog1
  have hP : PhaseRegimeRing g (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) := hH.phase t ht
  have hxc : g.NodeOK (B.xc t) := hwf.node_ok t ht
  have hγ1 := hP.one_le_γ
  have hCX0 := hP.CX_pos
  have hquad := hquad0
  rw [← hpM] at hquad
  clear hquad0
  have h2j : (2 : ℕ) ^ j ≤ 2 ^ p.M := Nat.pow_le_pow_right (by norm_num) hjM
  have hMc : ((p.M : ℕ) : ℝ) = Mβ := by rw [hpM]
  have hLc : (((2 : ℕ) ^ p.M : ℕ) : ℝ) = (2 : ℝ) ^ Mβ := by rw [hpM]; push_cast; ring
  set Z := pieceFam Pr p R Nprev j
  obtain ⟨hLth, hLom, -, -, hz0th, hz0om, -, -⟩ := piece_bands_ring Pr p R Nprev j hj
  obtain ⟨hEnvP, -⟩ := hN1 p hpβ hpN1 R K Nprev hH C₀ j (m + 2 * p.M + 3) hE
  have hSum := fun n hn ↦ hN2 p hpβ hpN2 R K Nprev hH hA C₀ j (m + 2 * p.M + 3) hE n hn t ht
  set c0 : ℝ := max 0 (C₀ * Real.log p.N ^ C₀) with hc0
  have hc00 : 0 ≤ c0 := le_max_left _ _
  have henv0 : ∀ i, 0 ≤ envScale p R i t := fun i ↦ by
    unfold envScale
    have := (hA t ht).1
    have : 0 < p.thetaSeed := p.thetaSeed_pos
    positivity
  have hν0 : 0 ≤ B.nu κ p.N := by unfold Layer.Background.nu; positivity
  have hmax : ∀ i, max 0 (C₀ * Real.log p.N ^ C₀ * envScale p R i t) = c0 * envScale p R i t := by
    intro i
    rw [hc0]
    rcases le_or_gt 0 (C₀ * Real.log p.N ^ C₀) with hc | hc
    · rw [max_eq_right hc, max_eq_right (mul_nonneg hc (henv0 i))]
    · rw [max_eq_left hc.le, zero_mul, max_eq_left (mul_nonpos_of_nonpos_of_nonneg hc.le (henv0 i))]
  set lam : ℝ := p.N ^ (2 * p.β) with hlam
  set G1 : ℝ := B.nu κ p.N * (c0 * envScale p R j t) with hG1
  set G2 : ℝ := (j : ℝ) * (c0 * envScale p R 1 t) with hG2
  set G1' : ℝ := B.nu κ p.N * (((j - 1 : ℕ) : ℝ) * (c0 * envScale p R 1 t)) with hG1'
  set G2' : ℝ := c0 * envScale p R j t with hG2'
  have hG10 : 0 ≤ G1 := by rw [hG1]; exact mul_nonneg hν0 (mul_nonneg hc00 (henv0 j))
  have hG20 : 0 ≤ G2 := by
    rw [hG2]; exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hc00 (henv0 1))
  have hG1'0 : 0 ≤ G1' := by
    rw [hG1']; exact mul_nonneg hν0 (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hc00 (henv0 1)))
  have hG2'0 : 0 ≤ G2' := by rw [hG2']; exact mul_nonneg hc00 (henv0 j)
  have himax : m + 2 * p.M + 2 ≤ m + 2 * p.M + 3 := by omega
  have hD1 := hquad B.xc R.X t hxc p.gammaStar K.CX (p.gammaStar * p.ell) hP p.N hN1' (Z j).om
    (sumTo Z j).th G1 G2 lam hG10 hG20 (hLom.trans h2j) ((hSum j le_rfl).2.1.1.trans h2j)
    (fun s' ↦ hz0om s' t) (fun s' ↦ ((hSum j le_rfl).1 s').1)
    (fun l' hl1 _ s' ↦ by
      have h := (hEnvP j hj le_rfl t ht l' hl1 s').2
      refine row_G5_aux_envMono himax (row_G5_aux_envG0 ?_ h)
      rw [row_G5_aux_maxmul _ _ (by positivity), hmax j, hG1]; ring)
    (fun l' hl1 _ s' ↦ by
      have h := ((hSum j le_rfl).2.2 l' hl1 s').1
      exact row_G5_aux_envMono himax (row_G5_aux_envG0 (by rw [hG2, hc0]) h))
    l s
  have hD2 := hquad B.xc R.X t hxc p.gammaStar K.CX (p.gammaStar * p.ell) hP p.N hN1'
    (sumTo Z (j - 1)).om (Z j).th G1' G2' lam hG1'0 hG2'0
    (((hSum (j - 1) (Nat.sub_le _ _)).2.1.2.trans
      ((Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)).trans h2j)))
    (hLth.trans h2j)
    (fun s' ↦ ((hSum (j - 1) (Nat.sub_le _ _)).1 s').2) (fun s' ↦ hz0th s' t)
    (fun l' hl1 _ s' ↦ by
      have h := ((hSum (j - 1) (Nat.sub_le _ _)).2.2 l' hl1 s').2
      refine row_G5_aux_envMono himax (row_G5_aux_envG0 ?_ h)
      rw [hG1', hc0])
    (fun l' hl1 _ s' ↦ by
      have h := (hEnvP j hj le_rfl t ht l' hl1 s').1
      rw [hmax j] at h
      exact row_G5_aux_envMono himax (row_G5_aux_envG0 (by rw [hG2']) h))
    l s
  set B1 : ℝ := Cq * (p.gammaStar + K.CX) ^ eq *
      (G1 * G2 * (((2 : ℕ) ^ p.M : ℕ) + 1 : ℝ) ^ 3 / p.N * lam ^ (m + 1)) with hB1
  set B2 : ℝ := Cq * (p.gammaStar + K.CX) ^ eq *
      (G1' * G2' * (((2 : ℕ) ^ p.M : ℕ) + 1 : ℝ) ^ 3 / p.N * lam ^ (m + 1)) with hB2
  have hB10 : 0 ≤ B1 := by rw [hB1]; positivity
  have hB20 : 0 ≤ B2 := by rw [hB2]; positivity
  change Analysis.cnorm m _ ≤ _
  by_cases hl0 : l = 0
  · have e : (Def46r.srcGamma B R p.N Z j .G5).g l s t = fun _ ↦ 0 := by
      funext x; change (if l = 0 then (0 : ℝ) else _) = 0; rw [ite_eq_left hl0]
    rw [e]; exact Layer.cnorm_zero_fun_le m _
  have e : (Def46r.srcGamma B R p.N Z j .G5).g l s t = fun x ↦
      (Analysis.Pres.dot (fun q ↦ vMpres g B.xc p.M R.X p.N (Z j).om q)
          (fun q ↦ Layer.presGrad R.X p.N q (sumTo Z j).th)).coef l s t x +
      (Analysis.Pres.dot (fun q ↦ vMpres g B.xc p.M R.X p.N (sumTo Z (j - 1)).om q)
          (fun q ↦ Layer.presGrad R.X p.N q (Z j).th)).coef l s t x := by
    funext x; change (if l = 0 then (0 : ℝ) else _) = _; rw [ite_eq_right hl0]; rfl
  rw [e]
  rw [hB1] at hB10
  rw [hB2] at hB20
  have c1 := row_G5_aux_coefBound hD1
  have c2 := row_G5_aux_coefBound hD2
  refine (Layer.cnorm_add_le_ofReal c1.1 c2.1 hB10 hB20 c1.2 c2.2).trans
      (ENNReal.ofReal_le_ofReal ?_)
  have hσ0 : 0 ≤ B.sigma κ := by unfold Layer.Background.sigma; positivity
  have hνσ : B.nu κ p.N ≤ p.N * B.sigma κ := by
    unfold Layer.Background.nu Layer.Background.sigma
    obtain ⟨hk0, -, -⟩ := hG.kappa
    have hA1 := hG.Aflat.1
    apply mul_le_mul_of_nonneg_left _ hNpos.le
    apply Real.sqrt_le_sqrt
    have hA0 : 0 < B.Aflat := by linarith
    rw [div_le_iff₀ hA0, mul_assoc]
    exact le_mul_of_one_le_right hk0.le (one_le_mul_of_one_le_of_one_le hA1 hA1)
  have hc0le : c0 ≤ |C₀| * Real.log p.N ^ |C₀| := by
    rw [hc0]; refine max_le (by positivity) ?_
    rcases le_or_gt 0 C₀ with hc | hc
    · rw [abs_of_nonneg hc]
    · have h1 : C₀ * Real.log p.N ^ C₀ ≤
          0 := mul_nonpos_of_nonpos_of_nonneg hc.le (Real.rpow_nonneg hlog0 _)
      have h2 : 0 ≤ |C₀| * Real.log p.N ^ |C₀| := by positivity
      linarith
  have hg1le : envScale p R 1 t ≤ 64 * p.N ^ (-1 + p.β) := by
    have h := (hA t ht).2
    have h16 : R.growth t * p.thetaSeed ≤ 64 * p.thetaPark := by
      have hθ : 0 ≤ p.thetaPark := p.thetaPark_pos.le
      linarith
    unfold envScale
    unfold Layer.LayerParams.thetaPark at h16
    simp only [Nat.cast_one, sub_self, mul_zero, neg_zero, Real.rpow_zero, mul_one]
    exact h16
  have hjle : (j : ℝ) ≤ (p.M : ℝ) := by exact_mod_cast hjM
  have hj1le : (((j - 1 : ℕ)) : ℝ) ≤ (p.M : ℝ) := by exact_mod_cast (Nat.sub_le _ _).trans hjM
  have hF2 : (p.gammaStar + K.CX) ^ eq ≤ 2 ^ eq * p.gauge Cg ^ eq := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith [hG.gammaStar, hG.CX]) _
  have hlamPow : lam ^ m = Layer.lamPow p m := by
    rw [hlam, Layer.lamPow, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  have hlp : 0 ≤ Layer.lamPow p m := Real.rpow_nonneg hNpos.le _
  have hexp : lam * p.N ^ (-1 + p.β) = p.N ^ (-1 + 3 * p.β) := by
    rw [hlam, ← Real.rpow_add hNpos]; congr 1; ring
  have hprod : G1 * G2 ≤ B.nu κ p.N *
      ((p.M : ℝ) * (c0 * c0) * (envScale p R j t * envScale p R 1 t)) ∧
      G1' * G2' ≤ B.nu κ p.N * ((p.M : ℝ) * (c0 * c0) * (envScale p R j t * envScale p R 1 t)) := by
    have hX : 0 ≤ B.nu κ p.N * ((c0 * c0) * (envScale p R j t * envScale p R 1 t)) := by
      have := henv0 j; have := henv0 1; positivity
    constructor
    · calc G1 * G2 = (j : ℝ) *
            (B.nu κ p.N * ((c0 * c0) * (envScale p R j t * envScale p R 1 t))) := by
            linarith
        _ ≤ (p.M : ℝ) * (B.nu κ p.N * ((c0 * c0) * (envScale p R j t * envScale p R 1 t))) :=
            mul_le_mul_of_nonneg_right hjle hX
        _ = _ := by ring
    · calc G1' * G2' = (((j - 1 : ℕ)) : ℝ) *
            (B.nu κ p.N * ((c0 * c0) * (envScale p R j t * envScale p R 1 t))) := by
            linarith
        _ ≤ (p.M : ℝ) * (B.nu κ p.N * ((c0 * c0) * (envScale p R j t * envScale p R 1 t))) :=
            mul_le_mul_of_nonneg_right hj1le hX
        _ = _ := by ring
  have hcore : B.nu κ p.N * ((p.M : ℝ) * (c0 * c0) * (envScale p R j t * envScale p R 1 t)) / p.N *
      lam ^ (m + 1) ≤
      64 * (p.M : ℝ) * (|C₀| * |C₀|) * Real.log p.N ^ (2 * |C₀|) *
        (B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N ^ (-1 + 3 * p.β)) := by
    have h1 : B.nu κ p.N * ((p.M : ℝ) * (c0 * c0) * (envScale p R j t * envScale p R 1 t)) / p.N =
        (B.nu κ p.N / p.N) * ((p.M : ℝ) * (c0 * c0) * (envScale p R j t * envScale p R 1 t)) := by
      ring
    have h2 : B.nu κ p.N / p.N ≤ B.sigma κ := by rw [div_le_iff₀ hNpos]; linarith [hνσ]
    have h3 : c0 * c0 ≤ (|C₀| * |C₀|) * Real.log p.N ^ (2 * |C₀|) := by
      have e2 : Real.log p.N ^ (2 * |C₀|) = Real.log p.N ^ |C₀| * Real.log p.N ^ |C₀| := by
        rw [two_mul, Real.rpow_add (by linarith)]
      rw [e2]
      calc c0 * c0 ≤ (|C₀| * Real.log p.N ^ |C₀|) * (|C₀| * Real.log p.N ^ |C₀|) :=
            mul_le_mul hc0le hc0le hc00 (by positivity)
        _ = _ := by ring
    rw [h1, pow_succ, hlamPow]
    have h4 : envScale p R j t * envScale p R 1 t ≤ envScale p R j t * (64 * p.N ^ (-1 + p.β)) :=
      mul_le_mul_of_nonneg_left hg1le (henv0 j)
    calc B.nu κ p.N / p.N * ((p.M : ℝ) * (c0 * c0) * (envScale p R j t * envScale p R 1 t)) *
          (Layer.lamPow p m * lam)
        ≤ B.sigma κ * ((p.M : ℝ) * ((|C₀| * |C₀|) * Real.log p.N ^ (2 * |C₀|)) *
            (envScale p R j t * (64 * p.N ^ (-1 + p.β)))) * (Layer.lamPow p m * lam) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul h2 _ (by have := henv0 j; have := henv0 1; positivity) hσ0
          apply mul_le_mul (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)) h4
            (by have := henv0 j; have := henv0 1; positivity) (by positivity)
      _ = 64 * (p.M : ℝ) * (|C₀| * |C₀|) * Real.log p.N ^ (2 * |C₀|) *
            (B.sigma κ * envScale p R j t * Layer.lamPow p m * (lam * p.N ^ (-1 + p.β))) := by ring
      _ = _ := by rw [hexp]
  have hX0 : 0 ≤ B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N ^ (-1 + 3 * p.β) := by
    have := henv0 j; positivity
  have step1 : B1 + B2 ≤ A₀ * p.gauge Cg ^ eq * Real.log p.N ^ (2 * |C₀|) *
      (B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N ^ (-1 + 3 * p.β)) := by
    have hL : (((2 : ℕ) ^ p.M : ℕ) + 1 : ℝ) ^ 3 = ((2 : ℝ) ^ Mβ + 1) ^ 3 := by rw [hLc]
    have hq0 : 0 ≤ Cq * (p.gammaStar + K.CX) ^ eq * (((2 : ℕ) ^ p.M : ℕ) + 1 : ℝ) ^ 3 := by
      positivity
    have hB : ∀ {G H : ℝ}, G * H ≤
        B.nu κ p.N * ((p.M : ℝ) * (c0 * c0) * (envScale p R j t * envScale p R 1 t)) →
        Cq * (p.gammaStar + K.CX) ^ eq *
          (G * H * (((2 : ℕ) ^ p.M : ℕ) + 1 : ℝ) ^ 3 / p.N * lam ^ (m + 1)) ≤
        Cq * (p.gammaStar + K.CX) ^ eq * (((2 : ℕ) ^ p.M : ℕ) + 1 : ℝ) ^ 3 *
          (64 * (p.M : ℝ) * (|C₀| * |C₀|) * Real.log p.N ^ (2 * |C₀|) *
            (B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N ^ (-1 + 3 * p.β))) := by
      intro G H hGH
      have : G * H * (((2 : ℕ) ^ p.M : ℕ) + 1 : ℝ) ^ 3 / p.N * lam ^ (m + 1) =
          (((2 : ℕ) ^ p.M : ℕ) + 1 : ℝ) ^ 3 * (G * H / p.N * lam ^ (m + 1)) := by ring
      rw [this, ← mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hq0
      refine le_trans ?_ hcore
      have : G * H / p.N * lam ^ (m + 1) ≤
          B.nu κ p.N * ((p.M : ℝ) * (c0 * c0) * (envScale p R j t * envScale p R 1 t)) / p.N *
            lam ^ (m + 1) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hGH hNpos.le) (by positivity)
      exact this
    have h12 := add_le_add (hB hprod.1) (hB hprod.2)
    rw [hB1, hB2]
    refine h12.trans ?_
    rw [← two_mul, hL, hMc]
    calc 2 * (Cq * (p.gammaStar + K.CX) ^ eq * ((2 : ℝ) ^ Mβ + 1) ^ 3 *
          (64 * Mβ * (|C₀| * |C₀|) * Real.log p.N ^ (2 * |C₀|) *
            (B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N ^ (-1 + 3 * p.β))))
        ≤ 2 * (Cq * (2 ^ eq * p.gauge Cg ^ eq) * ((2 : ℝ) ^ Mβ + 1) ^ 3 *
          (64 * Mβ * (|C₀| * |C₀|) * Real.log p.N ^ (2 * |C₀|) *
            (B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N ^ (-1 + 3 * p.β)))) := by
          gcongr
      _ = A₀ * p.gauge Cg ^ eq * Real.log p.N ^ (2 * |C₀|) *
            (B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N ^ (-1 + 3 * p.β)) := by
              rw [hA₀]; ring
  refine step1.trans ?_
  have hgp := hgpow eq
  have hLa : p.gauge Cg ^ eq * Real.log p.N ^ (2 * |C₀|) ≤ Real.log p.N ^ a₀ := by
    calc p.gauge Cg ^ eq * Real.log p.N ^ (2 * |C₀|)
        ≤ Real.log p.N ^ (|Cg| * (eq : ℝ)) * Real.log p.N ^ (2 * |C₀|) :=
          mul_le_mul_of_nonneg_right hgp (Real.rpow_nonneg hlog0 _)
      _ = Real.log p.N ^ a₀ := by
          rw [← Real.rpow_add (by linarith), ha₀]; congr 1; ring
  have hA0C : A₀ ≤ max A₀ a₀ := le_max_left _ _
  have haC : Real.log p.N ^ a₀ ≤ Real.log p.N ^ (max A₀ a₀) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_right _ _)
  have hA00 : 0 ≤ A₀ := by rw [hA₀]; positivity
  calc A₀ * p.gauge Cg ^ eq * Real.log p.N ^ (2 * |C₀|) *
        (B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N ^ (-1 + 3 * p.β))
      = A₀ * (p.gauge Cg ^ eq * Real.log p.N ^ (2 * |C₀|)) *
          (B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N ^ (-1 + 3 * p.β)) := by
            rw [mul_assoc A₀]
    _ ≤ (max A₀ a₀) * Real.log p.N ^ (max A₀ a₀) *
          (B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N ^ (-1 + 3 * p.β)) := by
        apply mul_le_mul_of_nonneg_right _ hX0
        exact mul_le_mul hA0C (hLa.trans haC) (by positivity) (le_trans hA00 hA0C)
    _ = _ := by ring

/-- Row G5 of the swirl table: under the recipe hypotheses and envelope bounds on the pieces up to
`j` at order `m + 2 M + 3`, past a threshold in `N`, the quadratic swirl source of piece `j` is
smooth and row G5 holds with exponent `-1 + 3β`. -/
theorem row_G5 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M →
      EnvBoundUpTo (pieces Pr p R Nprev) p κ B R C₀ j (m + 2 * p.M + 3) →
      ∀ s ∈ Icc B.tIn B.τ,
        (∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞
          ((Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev j) j .G5).g l q s)) ∧
        RowHoldsGamma (Def46r.srcGamma B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C j m s .G5
          (-1 + 3 * p.β) := by
  obtain ⟨Nthr, h⟩ := row_G5_auxG5 g Pr β Cg
  refine ⟨Nthr, fun m j hj C₀ ↦ ?_⟩
  obtain ⟨C, hC⟩ := h m j hj C₀
  refine ⟨C, fun p hp hN κ B R K Nprev hH hA hjM hE s hs ↦
      ⟨fun l q ↦ ?_, hC p hp hN R K Nprev hH hA hjM hE s hs⟩⟩
  exact (src_rows_smooth_ring Pr β Cg p hp R K Nprev hH j hj s hs).1 .G5 l q

/-- Envelope hypotheses hold for the negated envelope. -/
private theorem row_O12_aux_envNeg {rg : RingGeom} {f : R2 → ℝ} {ℓ' G0 lam Nl : ℝ} {imax : ℕ}
    (h : EnvHypRing rg f ℓ' G0 lam Nl imax) : EnvHypRing rg (fun x ↦ -f x) ℓ' G0 lam Nl imax := by
  have hlam : 0 ≤ lam := le_trans (inv_nonneg.2 rg.r₀_pos.le) h.r0inv_le_lam
  refine ⟨h.smooth.neg, (tsupport_neg f).le.trans h.supp, h.G0_nonneg, h.r0inv_le_lam,
      h.lam_le, h.lam_ell,
    fun i hi ↦ ?_⟩
  exact Layer.cnorm_neg_le (by have := h.G0_nonneg; positivity) (h.bound i hi)

/-- Envelope hypotheses pass to the trigonometric form. -/
theorem row_O12_aux_envOT {rg : RingGeom} {P : Analysis.Pres} {t : ℝ} {l : ℕ}
    {ℓ' G0 lam Nl : ℝ} {imax : ℕ}
    (h : ∀ s : Fin 2, EnvHypRing rg (P.g l s t) ℓ' G0 lam Nl imax) :
    ∀ s : Fin 2, EnvHypRing rg ((Layer.omToTrig P).g l s t) ℓ' G0 lam Nl imax := by
  intro s
  fin_cases s
  · change EnvHypRing rg (fun x ↦ -P.g l 1 t x) ℓ' G0 lam Nl imax
    exact row_O12_aux_envNeg (h 1)
  · change EnvHypRing rg (fun x ↦ P.g l 0 t x) ℓ' G0 lam Nl imax
    exact h 0

/-- The bound of row O12: the quadratic vorticity source of piece `j` satisfies the row bound with
exponent `-1 + 3β`. -/
private theorem row_O12_auxO12 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M →
      EnvBoundUpTo (pieces Pr p R Nprev) p κ B R C₀ j (m + 2 * p.M + 3) →
      ∀ s ∈ Icc B.tIn B.τ,
        RowHoldsOmega (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C j m s .O12
          (-1 + 3 * p.β) := by
  by_cases hβ : 0 < β
  swap
  · exact ⟨0, fun m j _ C₀ ↦ ⟨0, fun p hp ↦ absurd (hp ▸ p.β_pos) hβ⟩⟩
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  clear_value Mβ
  obtain ⟨N1, hN1⟩ := envHyp_of_envBound_ring g Pr β Cg
  obtain ⟨N2, hN2⟩ := sumTo_envHyp_ring g Pr β Cg
  refine ⟨max N1 N2, fun m j hj C₀ ↦ ?_⟩
  obtain ⟨Cq, hCq, eq, hquad0⟩ := exists_cnorm_quad_pres_le_ring g m Mβ (2 ^ Mβ)
  set A₀ : ℝ := 128 * Cq * 2 ^ eq * (Mβ : ℝ) * (2 : ℝ) ^ Mβ * ((2 : ℝ) ^ Mβ + 1) ^ 3 *
      (|C₀| * |C₀|) with hA₀
  set a₀ : ℝ := 2 * |C₀| + |Cg| * (eq : ℝ) with ha₀
  clear_value A₀ a₀
  refine ⟨max A₀ a₀, ?_⟩
  intro p hpβ hpN κ B R K Nprev hH hA hjM hE t ht l s
  have hpN1 : N1 ≤ p.N := le_trans (le_max_left _ _) hpN
  have hpN2 : N2 ≤ p.N := le_trans (le_max_right _ _) hpN
  have hpM : p.M = Mβ := by simp only [Layer.LayerParams.M, hpβ, hMβ]
  have hwf := hH.wf
  have hG := hH.gauge
  have hNe : Real.exp 1 ≤ p.N := hG.N_ge
  have hNpos : 0 < p.N := p.N_pos
  have hN1' : 1 ≤ p.N := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hg1 : 1 ≤ p.gauge Cg := K.P_one.trans hG.P
  have hgpow : ∀ k : ℕ, p.gauge Cg ^ k ≤ Real.log p.N ^ (|Cg| * k) := p.gauge_pow_le hlog1
  have hP : PhaseRegimeRing g (R.X t) p.M p.gammaStar K.CX (p.gammaStar * p.ell) := hH.phase t ht
  have hxc : g.NodeOK (B.xc t) := hwf.node_ok t ht
  have hγ1 := hP.one_le_γ
  have hCX0 := hP.CX_pos
  have hquad := hquad0
  rw [← hpM] at hquad
  clear hquad0
  have h2j : (2 : ℕ) ^ j ≤ 2 ^ p.M := Nat.pow_le_pow_right (by norm_num) hjM
  have hMc : ((p.M : ℕ) : ℝ) = Mβ := by rw [hpM]
  have hLc : (((2 : ℕ) ^ p.M : ℕ) : ℝ) = (2 : ℝ) ^ Mβ := by rw [hpM]; push_cast; ring
  set Z := pieceFam Pr p R Nprev j
  obtain ⟨_, hLom, -, -, _, hz0om, -, -⟩ := piece_bands_ring Pr p R Nprev j hj
  obtain ⟨hEnvP, -⟩ := hN1 p hpβ hpN1 R K Nprev hH C₀ j (m + 2 * p.M + 3) hE
  have hSum := fun n hn ↦ hN2 p hpβ hpN2 R K Nprev hH hA C₀ j (m + 2 * p.M + 3) hE n hn t ht
  set c0 : ℝ := max 0 (C₀ * Real.log p.N ^ C₀) with hc0
  have hc00 : 0 ≤ c0 := le_max_left _ _
  have henv0 : ∀ i, 0 ≤ envScale p R i t := fun i ↦ by
    unfold envScale
    have := (hA t ht).1
    have : 0 < p.thetaSeed := p.thetaSeed_pos
    positivity
  have hν0 : 0 ≤ B.nu κ p.N := by unfold Layer.Background.nu; positivity
  have hmax : ∀ i, max 0 (C₀ * Real.log p.N ^ C₀ * envScale p R i t) = c0 * envScale p R i t := by
    intro i
    rw [hc0]
    rcases le_or_gt 0 (C₀ * Real.log p.N ^ C₀) with hc | hc
    · rw [max_eq_right hc, max_eq_right (mul_nonneg hc (henv0 i))]
    · rw [max_eq_left hc.le, zero_mul, max_eq_left (mul_nonpos_of_nonpos_of_nonneg hc.le (henv0 i))]
  set lam : ℝ := p.N ^ (2 * p.β) with hlam
  set G1 : ℝ := B.nu κ p.N * (c0 * envScale p R j t) with hG1
  set G2 : ℝ := B.nu κ p.N * (2 : ℝ) ^ p.M * ((j : ℝ) * (c0 * envScale p R 1 t)) with hG2
  set G1' : ℝ := B.nu κ p.N * (((j - 1 : ℕ) : ℝ) * (c0 * envScale p R 1 t)) with hG1'
  set G2' : ℝ := B.nu κ p.N * (2 : ℝ) ^ p.M * (c0 * envScale p R j t) with hG2'
  have hG10 : 0 ≤ G1 := by rw [hG1]; exact mul_nonneg hν0 (mul_nonneg hc00 (henv0 j))
  have hG20 : 0 ≤ G2 := by
    rw [hG2]; exact mul_nonneg (mul_nonneg hν0 (by positivity))
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hc00 (henv0 1)))
  have hG1'0 : 0 ≤ G1' := by
    rw [hG1']; exact mul_nonneg hν0 (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hc00 (henv0 1)))
  have hG2'0 : 0 ≤ G2' := by
    rw [hG2']; exact mul_nonneg (mul_nonneg hν0 (by positivity)) (mul_nonneg hc00 (henv0 j))
  have hlpow : ∀ {l' L' : ℕ}, l' ≤ L' → L' ≤ 2 ^ p.M → (l' : ℝ) ≤ (2 : ℝ) ^ p.M := fun h1 h2 ↦ by
    exact_mod_cast h1.trans h2
  have himax : m + 2 * p.M + 2 ≤ m + 2 * p.M + 3 := by omega
  have hOT0 : ∀ (P : Analysis.Pres), (∀ s' : Fin 2, P.g 0 s' t = fun _ ↦ 0) →
      ∀ s' : Fin 2, (Layer.omToTrig P).g 0 s' t = fun _ ↦ 0 := by
    intro P hP0 s'
    fin_cases s'
    · funext x; change -P.g 0 1 t x = 0; rw [hP0 1]; simp
    · funext x; change P.g 0 0 t x = 0; rw [hP0 0]
  have hD1 := hquad B.xc R.X t hxc p.gammaStar K.CX (p.gammaStar * p.ell) hP p.N hN1' (Z j).om
    (Layer.omToTrig (sumTo Z j).om) G1 G2 lam hG10 hG20 (hLom.trans h2j)
    (show (sumTo Z j).om.L ≤ 2 ^ p.M from (hSum j le_rfl).2.1.2.trans h2j)
    (fun s' ↦ hz0om s' t) (hOT0 _ (fun s' ↦ ((hSum j le_rfl).1 s').2))
    (fun l' hl1 _ s' ↦ by
      have h := (hEnvP j hj le_rfl t ht l' hl1 s').2
      refine row_G5_aux_envMono himax (row_G5_aux_envG0 ?_ h)
      rw [row_G5_aux_maxmul _ _ (by positivity), hmax j, hG1]; ring)
    (fun l' hl1 hlL' s' ↦ by
      have h := fun s'' ↦ ((hSum j le_rfl).2.2 l' hl1 s'').2
      refine row_G5_aux_envMono himax
          (row_O12_aux_envOT (fun s'' ↦ envHypRing_mono_size (h s'') ?_) s')
      rw [hG2, hc0]
      have hl' : (l' : ℝ) ≤ (2 : ℝ) ^ p.M := hlpow hlL' ((hSum j le_rfl).2.1.2.trans h2j)
      have hx : 0 ≤ B.nu κ p.N *
          ((j : ℝ) * (max 0 (C₀ * Real.log p.N ^ C₀) * envScale p R 1 t)) := by
        have := henv0 1; positivity
      calc B.nu κ p.N * ((j : ℝ) * (max 0 (C₀ * Real.log p.N ^ C₀) * envScale p R 1 t)) * (l' : ℝ)
          ≤ B.nu κ p.N * ((j : ℝ) * (max 0 (C₀ * Real.log p.N ^ C₀) * envScale p R 1 t)) *
            (2 : ℝ) ^ p.M :=
            mul_le_mul_of_nonneg_left hl' hx
        _ = _ := by ring)
    l s
  have hD2 := hquad B.xc R.X t hxc p.gammaStar K.CX (p.gammaStar * p.ell) hP p.N hN1'
    (sumTo Z (j - 1)).om (Layer.omToTrig (Z j).om) G1' G2' lam hG1'0 hG2'0
    (((hSum (j - 1) (Nat.sub_le _ _)).2.1.2.trans
      ((Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)).trans h2j)))
    (show (Z j).om.L ≤ 2 ^ p.M from hLom.trans h2j)
    (fun s' ↦ ((hSum (j - 1) (Nat.sub_le _ _)).1 s').2) (hOT0 _ (fun s' ↦ hz0om s' t))
    (fun l' hl1 _ s' ↦ by
      have h := ((hSum (j - 1) (Nat.sub_le _ _)).2.2 l' hl1 s').2
      refine row_G5_aux_envMono himax (row_G5_aux_envG0 ?_ h)
      rw [hG1', hc0])
    (fun l' hl1 hlL' s' ↦ by
      have h := fun s'' ↦ (hEnvP j hj le_rfl t ht l' hl1 s'').2
      refine row_G5_aux_envMono himax
          (row_O12_aux_envOT (fun s'' ↦ envHypRing_mono_size (h s'') ?_) s')
      rw [row_G5_aux_maxmul _ _ (by positivity), hmax j, hG2']
      have hl' : (l' : ℝ) ≤ (2 : ℝ) ^ p.M := hlpow hlL' (hLom.trans h2j)
      have hx : 0 ≤ B.nu κ p.N * (c0 * envScale p R j t) := by have := henv0 j; positivity
      calc B.nu κ p.N * (l' : ℝ) * (c0 * envScale p R j t) =
            B.nu κ p.N * (c0 * envScale p R j t) * (l' : ℝ) := by ring
        _ ≤ B.nu κ p.N * (c0 * envScale p R j t) * (2 : ℝ) ^ p.M := mul_le_mul_of_nonneg_left hl' hx
        _ = _ := by ring)
    l s
  set B1 : ℝ := Cq * (p.gammaStar + K.CX) ^ eq *
      (G1 * G2 * (((2 : ℕ) ^ p.M : ℕ) + 1 : ℝ) ^ 3 / p.N * lam ^ (m + 1)) with hB1
  set B2 : ℝ := Cq * (p.gammaStar + K.CX) ^ eq *
      (G1' * G2' * (((2 : ℕ) ^ p.M : ℕ) + 1 : ℝ) ^ 3 / p.N * lam ^ (m + 1)) with hB2
  have hB10 : 0 ≤ B1 := by rw [hB1]; positivity
  have hB20 : 0 ≤ B2 := by rw [hB2]; positivity
  change Analysis.cnorm m _ ≤ _
  by_cases hl0 : l = 0
  · have e : (Def46r.srcOmega B R p.N Z j .O12).g l s t = fun _ ↦ 0 := by
      funext x; change (if l = 0 then (0 : ℝ) else _) = 0; rw [ite_eq_left hl0]
    rw [e]; exact Layer.cnorm_zero_fun_le m _
  have e : (Def46r.srcOmega B R p.N Z j .O12).g l s t = fun x ↦
      (Analysis.Pres.dot (fun q ↦ vMpres g B.xc p.M R.X p.N (Z j).om q)
          (fun q ↦ Layer.presGrad R.X p.N q (Layer.omToTrig (sumTo Z j).om))).coef l s t x +
      (Analysis.Pres.dot (fun q ↦ vMpres g B.xc p.M R.X p.N (sumTo Z (j - 1)).om q)
          (fun q ↦ Layer.presGrad R.X p.N q (Layer.omToTrig (Z j).om))).coef l s t x := by
    funext x; change (if l = 0 then (0 : ℝ) else _) = _; rw [ite_eq_right hl0]; rfl
  rw [e]
  rw [hB1] at hB10
  rw [hB2] at hB20
  have c1 := row_G5_aux_coefBound hD1
  have c2 := row_G5_aux_coefBound hD2
  refine (Layer.cnorm_add_le_ofReal c1.1 c2.1 hB10 hB20 c1.2 c2.2).trans
      (ENNReal.ofReal_le_ofReal ?_)
  have hσ0 : 0 ≤ B.sigma κ := by unfold Layer.Background.sigma; positivity
  have hνσ : B.nu κ p.N ≤ p.N * B.sigma κ := by
    unfold Layer.Background.nu Layer.Background.sigma
    obtain ⟨hk0, -, -⟩ := hG.kappa
    have hA1 := hG.Aflat.1
    apply mul_le_mul_of_nonneg_left _ hNpos.le
    apply Real.sqrt_le_sqrt
    have hA0 : 0 < B.Aflat := by linarith
    rw [div_le_iff₀ hA0, mul_assoc]
    exact le_mul_of_one_le_right hk0.le (one_le_mul_of_one_le_of_one_le hA1 hA1)
  have hc0le : c0 ≤ |C₀| * Real.log p.N ^ |C₀| := by
    rw [hc0]; refine max_le (by positivity) ?_
    rcases le_or_gt 0 C₀ with hc | hc
    · rw [abs_of_nonneg hc]
    · have h1 : C₀ * Real.log p.N ^ C₀ ≤
          0 := mul_nonpos_of_nonpos_of_nonneg hc.le (Real.rpow_nonneg hlog0 _)
      have h2 : 0 ≤ |C₀| * Real.log p.N ^ |C₀| := by positivity
      linarith
  have hg1le : envScale p R 1 t ≤ 64 * p.N ^ (-1 + p.β) := by
    have h := (hA t ht).2
    have h16 : R.growth t * p.thetaSeed ≤ 64 * p.thetaPark := by
      have hθ : 0 ≤ p.thetaPark := p.thetaPark_pos.le
      linarith
    unfold envScale
    unfold Layer.LayerParams.thetaPark at h16
    simp only [Nat.cast_one, sub_self, mul_zero, neg_zero, Real.rpow_zero, mul_one]
    exact h16
  have hjle : (j : ℝ) ≤ (p.M : ℝ) := by exact_mod_cast hjM
  have hj1le : (((j - 1 : ℕ)) : ℝ) ≤ (p.M : ℝ) := by exact_mod_cast (Nat.sub_le _ _).trans hjM
  have hF2 : (p.gammaStar + K.CX) ^ eq ≤ 2 ^ eq * p.gauge Cg ^ eq := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith [hG.gammaStar, hG.CX]) _
  have hlamPow : lam ^ m = Layer.lamPow p m := by
    rw [hlam, Layer.lamPow, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  have hlp : 0 ≤ Layer.lamPow p m := Real.rpow_nonneg hNpos.le _
  have hexp : lam * p.N ^ (-1 + p.β) = p.N ^ (-1 + 3 * p.β) := by
    rw [hlam, ← Real.rpow_add hNpos]; congr 1; ring
  have hprod : G1 * G2 ≤ (B.nu κ p.N * (2 : ℝ) ^ p.M) *
      (B.nu κ p.N * ((p.M : ℝ) * (c0 * c0) * (envScale p R j t * envScale p R 1 t))) ∧
      G1' * G2' ≤ (B.nu κ p.N * (2 : ℝ) ^ p.M) *
        (B.nu κ p.N * ((p.M : ℝ) * (c0 * c0) * (envScale p R j t * envScale p R 1 t))) := by
    have hX : 0 ≤ (B.nu κ p.N * (2 : ℝ) ^ p.M) *
        (B.nu κ p.N * ((c0 * c0) * (envScale p R j t * envScale p R 1 t))) := by
      have := henv0 j; have := henv0 1; positivity
    constructor
    · calc G1 * G2 = (j : ℝ) *
            ((B.nu κ p.N * (2 : ℝ) ^ p.M) *
              (B.nu κ p.N * ((c0 * c0) * (envScale p R j t * envScale p R 1 t)))) := by
            linarith
        _ ≤ (p.M : ℝ) * ((B.nu κ p.N * (2 : ℝ) ^ p.M) *
            (B.nu κ p.N * ((c0 * c0) * (envScale p R j t * envScale p R 1 t)))) :=
            mul_le_mul_of_nonneg_right hjle hX
        _ = _ := by ring
    · calc G1' * G2' = (((j - 1 : ℕ)) : ℝ) *
            ((B.nu κ p.N * (2 : ℝ) ^ p.M) *
              (B.nu κ p.N * ((c0 * c0) * (envScale p R j t * envScale p R 1 t)))) := by
            linarith
        _ ≤ (p.M : ℝ) * ((B.nu κ p.N * (2 : ℝ) ^ p.M) *
            (B.nu κ p.N * ((c0 * c0) * (envScale p R j t * envScale p R 1 t)))) :=
            mul_le_mul_of_nonneg_right hj1le hX
        _ = _ := by ring
  have hcore : B.nu κ p.N * ((p.M : ℝ) * (c0 * c0) * (envScale p R j t * envScale p R 1 t)) / p.N *
      lam ^ (m + 1) ≤
      64 * (p.M : ℝ) * (|C₀| * |C₀|) * Real.log p.N ^ (2 * |C₀|) *
        (B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N ^ (-1 + 3 * p.β)) := by
    have h1 : B.nu κ p.N * ((p.M : ℝ) * (c0 * c0) * (envScale p R j t * envScale p R 1 t)) / p.N =
        (B.nu κ p.N / p.N) * ((p.M : ℝ) * (c0 * c0) * (envScale p R j t * envScale p R 1 t)) := by
      ring
    have h2 : B.nu κ p.N / p.N ≤ B.sigma κ := by rw [div_le_iff₀ hNpos]; linarith [hνσ]
    have h3 : c0 * c0 ≤ (|C₀| * |C₀|) * Real.log p.N ^ (2 * |C₀|) := by
      have e2 : Real.log p.N ^ (2 * |C₀|) = Real.log p.N ^ |C₀| * Real.log p.N ^ |C₀| := by
        rw [two_mul, Real.rpow_add (by linarith)]
      rw [e2]
      calc c0 * c0 ≤ (|C₀| * Real.log p.N ^ |C₀|) * (|C₀| * Real.log p.N ^ |C₀|) :=
            mul_le_mul hc0le hc0le hc00 (by positivity)
        _ = _ := by ring
    rw [h1, pow_succ, hlamPow]
    have h4 : envScale p R j t * envScale p R 1 t ≤ envScale p R j t * (64 * p.N ^ (-1 + p.β)) :=
      mul_le_mul_of_nonneg_left hg1le (henv0 j)
    calc B.nu κ p.N / p.N * ((p.M : ℝ) * (c0 * c0) * (envScale p R j t * envScale p R 1 t)) *
          (Layer.lamPow p m * lam)
        ≤ B.sigma κ * ((p.M : ℝ) * ((|C₀| * |C₀|) * Real.log p.N ^ (2 * |C₀|)) *
            (envScale p R j t * (64 * p.N ^ (-1 + p.β)))) * (Layer.lamPow p m * lam) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul h2 _ (by have := henv0 j; have := henv0 1; positivity) hσ0
          apply mul_le_mul (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)) h4
            (by have := henv0 j; have := henv0 1; positivity) (by positivity)
      _ = 64 * (p.M : ℝ) * (|C₀| * |C₀|) * Real.log p.N ^ (2 * |C₀|) *
            (B.sigma κ * envScale p R j t * Layer.lamPow p m * (lam * p.N ^ (-1 + p.β))) := by ring
      _ = _ := by rw [hexp]
  have hX0 : 0 ≤ B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N ^ (-1 + 3 * p.β) := by
    have := henv0 j; positivity
  have hνl : B.nu κ p.N ≤ B.nu κ p.N * (l : ℝ) := by
    have hl1r : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hl0
    exact le_mul_of_one_le_right hν0 hl1r
  have step1 : B1 + B2 ≤ B.nu κ p.N * (l : ℝ) * (A₀ * p.gauge Cg ^ eq * Real.log p.N ^ (2 * |C₀|) *
      (B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N ^ (-1 + 3 * p.β))) := by
    have hL : (((2 : ℕ) ^ p.M : ℕ) + 1 : ℝ) ^ 3 = ((2 : ℝ) ^ Mβ + 1) ^ 3 := by rw [hLc]
    have h2M : (2 : ℝ) ^ p.M = (2 : ℝ) ^ Mβ := by rw [hpM]
    have hq0 : 0 ≤ Cq * (p.gammaStar + K.CX) ^ eq * (((2 : ℕ) ^ p.M : ℕ) + 1 : ℝ) ^ 3 := by
      positivity
    have hB : ∀ {G H : ℝ}, G * H ≤ (B.nu κ p.N * (2 : ℝ) ^ p.M) *
        (B.nu κ p.N * ((p.M : ℝ) * (c0 * c0) * (envScale p R j t * envScale p R 1 t))) →
        Cq * (p.gammaStar + K.CX) ^ eq *
          (G * H * (((2 : ℕ) ^ p.M : ℕ) + 1 : ℝ) ^ 3 / p.N * lam ^ (m + 1)) ≤
        Cq * (p.gammaStar + K.CX) ^ eq * (((2 : ℕ) ^ p.M : ℕ) + 1 : ℝ) ^ 3 *
          ((B.nu κ p.N * (2 : ℝ) ^ p.M) *
          (64 * (p.M : ℝ) * (|C₀| * |C₀|) * Real.log p.N ^ (2 * |C₀|) *
            (B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N ^ (-1 + 3 * p.β)))) := by
      intro G H hGH
      have : G * H * (((2 : ℕ) ^ p.M : ℕ) + 1 : ℝ) ^ 3 / p.N * lam ^ (m + 1) =
          (((2 : ℕ) ^ p.M : ℕ) + 1 : ℝ) ^ 3 * (G * H / p.N * lam ^ (m + 1)) := by ring
      rw [this, ← mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hq0
      have h1 : G * H / p.N * lam ^ (m + 1) ≤ (B.nu κ p.N * (2 : ℝ) ^ p.M) *
          (B.nu κ p.N * ((p.M : ℝ) * (c0 * c0) * (envScale p R j t * envScale p R 1 t))) / p.N *
            lam ^ (m + 1) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hGH hNpos.le) (by positivity)
      refine h1.trans ?_
      have : (B.nu κ p.N * (2 : ℝ) ^ p.M) *
          (B.nu κ p.N * ((p.M : ℝ) * (c0 * c0) * (envScale p R j t * envScale p R 1 t))) / p.N *
            lam ^ (m + 1) =
          (B.nu κ p.N * (2 : ℝ) ^ p.M) *
            (B.nu κ p.N * ((p.M : ℝ) * (c0 * c0) * (envScale p R j t * envScale p R 1 t)) / p.N *
              lam ^ (m + 1)) := by
        ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hcore (by positivity)
    have h12 := add_le_add (hB hprod.1) (hB hprod.2)
    rw [hB1, hB2]
    refine h12.trans ?_
    rw [← two_mul, hL, hMc, h2M]
    have hY : 0 ≤ A₀ * p.gauge Cg ^ eq * Real.log p.N ^ (2 * |C₀|) *
        (B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N ^ (-1 + 3 * p.β)) := by
      have : 0 ≤ A₀ := by rw [hA₀]; positivity
      positivity
    calc 2 * (Cq * (p.gammaStar + K.CX) ^ eq * ((2 : ℝ) ^ Mβ + 1) ^ 3 *
        ((B.nu κ p.N * (2 : ℝ) ^ Mβ) *
          (64 * Mβ * (|C₀| * |C₀|) * Real.log p.N ^ (2 * |C₀|) *
            (B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N ^ (-1 + 3 * p.β)))))
        ≤ 2 * (Cq * (2 ^ eq * p.gauge Cg ^ eq) * ((2 : ℝ) ^ Mβ + 1) ^ 3 *
          ((B.nu κ p.N * (2 : ℝ) ^ Mβ) *
          (64 * Mβ * (|C₀| * |C₀|) * Real.log p.N ^ (2 * |C₀|) *
            (B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N ^ (-1 + 3 * p.β))))) := by
          gcongr
      _ = B.nu κ p.N * (A₀ * p.gauge Cg ^ eq * Real.log p.N ^ (2 * |C₀|) *
            (B.sigma κ * envScale p R j t * Layer.lamPow p m *
              p.N ^ (-1 + 3 * p.β))) := by rw [hA₀]; ring
      _ ≤ B.nu κ p.N * (l : ℝ) * (A₀ * p.gauge Cg ^ eq * Real.log p.N ^ (2 * |C₀|) *
            (B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N ^ (-1 + 3 * p.β))) :=
          mul_le_mul_of_nonneg_right hνl hY
  change B1 + B2 ≤ B.nu κ p.N * l *
      ((max A₀ a₀) * Real.log p.N ^ (max A₀ a₀) * B.sigma κ * envScale p R j t *
    Layer.lamPow p m * p.N ^ (-1 + 3 * p.β))
  refine step1.trans ?_
  have hνl0 : 0 ≤ B.nu κ p.N * (l : ℝ) := by positivity
  rw [show B.nu κ p.N * l *
      ((max A₀ a₀) * Real.log p.N ^ (max A₀ a₀) * B.sigma κ * envScale p R j t *
      Layer.lamPow p m * p.N ^ (-1 + 3 * p.β)) = B.nu κ p.N * (l :
        ℝ) * ((max A₀ a₀) * Real.log p.N ^ (max A₀ a₀) *
      (B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N ^ (-1 + 3 * p.β))) by ring]
  apply mul_le_mul_of_nonneg_left _ hνl0
  have hgp := hgpow eq
  have hLa : p.gauge Cg ^ eq * Real.log p.N ^ (2 * |C₀|) ≤ Real.log p.N ^ a₀ := by
    calc p.gauge Cg ^ eq * Real.log p.N ^ (2 * |C₀|)
        ≤ Real.log p.N ^ (|Cg| * (eq : ℝ)) * Real.log p.N ^ (2 * |C₀|) :=
          mul_le_mul_of_nonneg_right hgp (Real.rpow_nonneg hlog0 _)
      _ = Real.log p.N ^ a₀ := by
          rw [← Real.rpow_add (by linarith), ha₀]; congr 1; ring
  have hA0C : A₀ ≤ max A₀ a₀ := le_max_left _ _
  have haC : Real.log p.N ^ a₀ ≤ Real.log p.N ^ (max A₀ a₀) :=
    Real.rpow_le_rpow_of_exponent_le hlog1 (le_max_right _ _)
  have hA00 : 0 ≤ A₀ := by rw [hA₀]; positivity
  calc A₀ * p.gauge Cg ^ eq * Real.log p.N ^ (2 * |C₀|) *
        (B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N ^ (-1 + 3 * p.β))
      = A₀ * (p.gauge Cg ^ eq * Real.log p.N ^ (2 * |C₀|)) *
          (B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N ^ (-1 + 3 * p.β)) := by
            rw [mul_assoc A₀]
    _ ≤ (max A₀ a₀) * Real.log p.N ^ (max A₀ a₀) *
          (B.sigma κ * envScale p R j t * Layer.lamPow p m * p.N ^ (-1 + 3 * p.β)) := by
        apply mul_le_mul_of_nonneg_right _ hX0
        exact mul_le_mul hA0C (hLa.trans haC) (by positivity) (le_trans hA00 hA0C)

/-- Row O12 of the vorticity table: under the recipe hypotheses and envelope bounds on the pieces up
to `j` at order `m + 2 M + 3`, past a threshold in `N`, the quadratic vorticity source of piece `j`
is smooth and row O12 holds with exponent `-1 + 3β`. -/
theorem row_O12 (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (m j : ℕ), 1 ≤ j → ∀ C₀ : ℝ, ∃ C : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R → j ≤ p.M →
      EnvBoundUpTo (pieces Pr p R Nprev) p κ B R C₀ j (m + 2 * p.M + 3) →
      ∀ s ∈ Icc B.tIn B.τ,
        (∀ (l : ℕ) (q : Fin 2), ContDiff ℝ ∞
          ((Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j .O12).g l q s)) ∧
        RowHoldsOmega (Def46r.srcOmega B R p.N (pieceFam Pr p R Nprev j) j) p κ B R C j m s .O12
          (-1 + 3 * p.β) := by
  obtain ⟨Nthr, h⟩ := row_O12_auxO12 g Pr β Cg
  refine ⟨Nthr, fun m j hj C₀ ↦ ?_⟩
  obtain ⟨C, hC⟩ := h m j hj C₀
  refine ⟨C, fun p hp hN κ B R K Nprev hH hA hjM hE s hs ↦
      ⟨fun l q ↦ ?_, hC p hp hN R K Nprev hH hA hjM hE s hs⟩⟩
  exact (src_rows_smooth_ring Pr β Cg p hp R K Nprev hH j hj s hs).2 .O12 l q

/-- Product bound `‖T f‖_{C^m} ≤ 2 ^ m (m + 1) K G λ ^ m` from `C^i` bounds `G λ ^ i` and `K λ ^ i`.
-/
private theorem row_O13_aux_pair (m : ℕ) {f T : R2 → ℝ} {ℓ' G K lam : ℝ}
    (hf : ContDiff ℝ ∞ f) (hfs : tsupport f ⊆ Metric.ball (0 : R2) ℓ')
    (hT : ContDiff ℝ ∞ T) (hG : 0 ≤ G) (hK : 0 ≤ K) (hlam : 1 ≤ lam)
    (hfb : ∀ i ≤ m, Analysis.cnorm i f ≤ ENNReal.ofReal (G * lam ^ i))
    (hTb : ∀ i ≤ m, Analysis.cnorm i T ≤ ENNReal.ofReal (K * lam ^ i)) :
    ContDiff ℝ ∞ (fun x ↦ T x * f x) ∧
    Analysis.cnorm m (fun x ↦ T x * f x) ≤
      ENNReal.ofReal (2 ^ m * ((m : ℝ) + 1) * K * G * lam ^ m) := by
  refine ⟨hT.mul hf, ?_⟩
  have hcomm : (fun x ↦ T x * f x) = fun x ↦ f x * T x := funext fun x ↦ mul_comm _ _
  rw [hcomm]
  have hTp : ∀ v : List (Fin 2), v.length ≤ m → ∀ y ∈ Metric.ball (0 : R2) (2 * ℓ'),
      |iteratedPartialDeriv v T y| ≤ K * lam ^ v.length := by
    intro v hv y _
    have hb := hTb v.length hv
    have htop : Analysis.cnorm v.length T ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
    calc |iteratedPartialDeriv v T y| ≤
          Analysis.cn v.length T := Analysis.abs_iterPartial_le_cn htop v le_rfl y
      _ ≤ K * lam ^ v.length := Layer.cn_le_of_cnorm_le (by positivity) hb
  have h1 := Layer.cnorm_mul_le_of_deriv_bound m f T ℓ' K lam hf hfs hT hK hlam hTp
  refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
  have heach : ∀ i ∈ Finset.range (m + 1), Analysis.cn i f * lam ^ (m - i) ≤ G * lam ^ m := by
    intro i hi
    have hi' : i ≤ m := by have := Finset.mem_range.mp hi; omega
    calc Analysis.cn i f * lam ^ (m - i) ≤ G * lam ^ i * lam ^ (m - i) :=
          mul_le_mul_of_nonneg_right
            (Layer.cn_le_of_cnorm_le (by positivity) (hfb i hi'))
            (by positivity)
      _ = G * lam ^ m := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hi']
  have hsum := Finset.sum_le_sum heach
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  calc 2 ^ m * K * ∑ i ∈ Finset.range (m + 1), Analysis.cn i f * lam ^ (m - i)
      ≤ 2 ^ m * K * ((m + 1 : ℕ) * (G * lam ^ m)) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 ^ m * ((m : ℝ) + 1) * K * G * lam ^ m := by push_cast; ring

/-- The product of the radial model velocity of `P` with `Q` has smooth envelopes with `C^m` norm at
most `C (γ + CX) ^ e G1 G2 (L + 1)³ / N λ ^ m`. -/
theorem row_O13_aux_stretch (rg : RingGeom) : ∀ (m Mt L : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ,
    ∀ (xc : ℝ → R2) (Xt : ℝ → R2 → ℝ) (t : ℝ), rg.NodeOK (xc t) →
    ∀ (γ CX ℓ' : ℝ), PhaseRegimeRing rg (Xt t) Mt γ CX ℓ' →
    ∀ (N : ℝ), 1 ≤ N → ∀ (P Q : Analysis.Pres) (G1 G2 lam : ℝ), 0 ≤ G1 → 0 ≤ G2 →
      P.L ≤ L → Q.L ≤ L →
      (∀ s : Fin 2, P.g 0 s t = fun _ ↦ 0) → (∀ s : Fin 2, Q.g 0 s t = fun _ ↦ 0) →
      (∀ l : ℕ, 1 ≤ l → l ≤ P.L → ∀ s : Fin 2,
          EnvHypRing rg (P.g l s t) ℓ' (G1 * l) lam (N * l) (m + 2 * Mt + 2)) →
      (∀ l : ℕ, 1 ≤ l → l ≤ Q.L → ∀ s : Fin 2,
          EnvHypRing rg (Q.g l s t) ℓ' G2 lam (N * l) (m + 2 * Mt + 2)) →
      ∀ (l : ℕ) (s : Fin 2),
        ContDiff ℝ ∞ ((Analysis.Pres.mul (vMpres rg xc Mt Xt N P 1) Q).g l s t) ∧
        Analysis.cnorm m ((Analysis.Pres.mul (vMpres rg xc Mt Xt N P 1) Q).g l s t) ≤
          ENNReal.ofReal (C * (γ + CX) ^ e * (G1 * G2 * ((L : ℝ) + 1) ^ 3 / N * lam ^ m)) := by
  intro m Mt L
  obtain ⟨Cv, hCv, e', hv⟩ := row_G3_aux_vMpres rg (m + 2 * Mt + 2)
  set κ : ℝ := 2 ^ m * ((m : ℝ) + 1) * Cv with hκ
  refine ⟨2 * κ, by positivity, e', ?_⟩
  intro xc Xt t hxc γ CX ℓ' hX N hN P Q G1 G2 lam hG1 hG2 hPL hQL _ hQ0 hEP hEQ l s
  have hγ := hX.one_le_γ
  have hCX := hX.CX_pos
  have hℓ := hX.ℓ'_pos
  have hℓ1 : ℓ' ≤ 1 := hX.ℓ'_le.trans (min_le_left _ _)
  have hU0 : ∀ (a : Fin 2) (x : R2), (vMpres rg xc Mt Xt N P 1).g 0 a t x = 0 := fun a x ↦ by
    rw [piece_bands_ring_s_cyl_8_aux_vM0]
  have hQ0' : ∀ (b : Fin 2) (x : R2), Q.g 0 b t x = 0 := fun b x ↦ by rw [hQ0 b]
  set Pi : Fin 2 → Fin 2 → ℕ → ℕ → R2 → ℝ := fun a b l₁ l₂ x ↦
    (vMpres rg xc Mt Xt N P 1).g l₁ a t x * Q.g l₂ b t x with hPidef
  set cb : ℝ := κ * (γ + CX) ^ e' * (G1 * G2 / N * lam ^ m) with hcb
  have hPi : ∀ l₁ ≤ P.L, ∀ l₂ ≤ Q.L, ∀ a b : Fin 2,
      ContDiff ℝ ∞ (Pi a b l₁ l₂) ∧ Analysis.cnorm m (Pi a b l₁ l₂) ≤ ENNReal.ofReal cb := by
    intro l₁ hl₁ l₂ hl₂ a b
    rcases Nat.eq_zero_or_pos l₁ with h10 | h1p
    · subst h10
      have : Pi a b 0 l₂ = fun _ ↦ 0 := by funext x; rw [hPidef]; simp only [hU0]; ring
      rw [this]; exact ⟨contDiff_const, by rw [Analysis.cnorm_zero]; exact bot_le⟩
    rcases Nat.eq_zero_or_pos l₂ with h20 | h2p
    · subst h20
      have : Pi a b l₁ 0 = fun _ ↦ 0 := by funext x; rw [hPidef]; simp only [hQ0']; ring
      rw [this]; exact ⟨contDiff_const, by rw [Analysis.cnorm_zero]; exact bot_le⟩
    have hE1 := hEP l₁ h1p hl₁
    have hE2 := hEQ l₂ h2p hl₂ b
    have hlam1 : 1 ≤ lam := by
      have hlampos : 0 < lam := lt_of_lt_of_le (inv_pos.2 rg.r₀_pos) hE2.r0inv_le_lam
      nlinarith only [hE2.lam_ell, hℓ1, hlampos, hℓ]
    have hl1r : (l₁ : ℝ) ≠ 0 := by exact_mod_cast h1p.ne'
    have hGN : G1 * (l₁ : ℝ) / (N * l₁) = G1 / N := mul_div_mul_right G1 N hl1r
    have hK0 : 0 ≤ Cv * (γ + CX) ^ e' * (G1 / N) := by positivity
    have hU := fun i (hi : i ≤ m) ↦
        hv xc t hxc Xt Mt γ CX ℓ' hX N hN P l₁ h1p (G1 * l₁) lam hE1 i (by omega) 1 a
    have hUs : ContDiff ℝ ∞ ((vMpres rg xc Mt Xt N P 1).g l₁ a t) := (hU 0 (Nat.zero_le m)).1
    have hTb : ∀ i ≤ m, Analysis.cnorm i ((vMpres rg xc Mt Xt N P 1).g l₁ a t) ≤
        ENNReal.ofReal (Cv * (γ + CX) ^ e' * (G1 / N) * lam ^ i) := by grind
    have hp := row_O13_aux_pair m hE2.smooth hE2.supp hUs hG2 hK0 hlam1
      (fun i hi ↦ hE2.bound i (by omega)) hTb
    have hfun : Pi a b l₁ l₂ = fun x ↦ (vMpres rg xc Mt Xt N P 1).g l₁ a t x * Q.g l₂ b t x := by
      rfl
    rw [hfun]
    refine ⟨hp.1, hp.2.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))⟩
    rw [hcb, hκ]; ring
  set E : ℕ → ℕ → R2 → ℝ := fun l₁ l₂ x ↦
    (if s = 0 then
      ((if l₁ + l₂ = l then ((vMpres rg xc Mt Xt N P 1).g l₁ 0 t x * Q.g l₂ 1 t x +
          (vMpres rg xc Mt Xt N P 1).g l₁ 1 t x * Q.g l₂ 0 t x) / 2 else 0) +
       (if ((l₁ : ℤ) - l₂).natAbs = l then
          (((l₁ : ℤ) - l₂).sign : ℝ) * ((vMpres rg xc Mt Xt N P 1).g l₁ 0 t x * Q.g l₂ 1 t x -
            (vMpres rg xc Mt Xt N P 1).g l₁ 1 t x * Q.g l₂ 0 t x) / 2
        else 0))
    else
      ((if l₁ + l₂ = l then ((vMpres rg xc Mt Xt N P 1).g l₁ 1 t x * Q.g l₂ 1 t x -
          (vMpres rg xc Mt Xt N P 1).g l₁ 0 t x * Q.g l₂ 0 t x) / 2 else 0) +
       (if ((l₁ : ℤ) - l₂).natAbs = l then
          ((vMpres rg xc Mt Xt N P 1).g l₁ 1 t x * Q.g l₂ 1 t x +
            (vMpres rg xc Mt Xt N P 1).g l₁ 0 t x * Q.g l₂ 0 t x) / 2 else 0))) with hEdef
  have hE : ∀ l₁ ≤ P.L, ∀ l₂ ≤ Q.L, ContDiff ℝ ∞ (E l₁ l₂) ∧
      Analysis.cnorm m (E l₁ l₂) ≤ ENNReal.ofReal cb + ENNReal.ofReal cb := by
    intro l₁ hl₁ l₂ hl₂
    have hσ := Layer.abs_int_sign_le_one ((l₁ : ℤ) - l₂)
    have hs : s = 0 ∨ s = 1 := by fin_cases s <;> simp
    rcases hs with rfl | rfl
    · obtain ⟨w1, w2⟩ := Layer.abs_product_to_sum_weights_le (l₁ + l₂ = l)
          (((l₁ : ℤ) - l₂).natAbs = l) _ hσ
      obtain ⟨f1, f2⟩ := hPi l₁ hl₁ l₂ hl₂ 0 1
      obtain ⟨g1, g2⟩ := hPi l₁ hl₁ l₂ hl₂ 1 0
      have hfun : E l₁ l₂ = fun x ↦
          ((if l₁ + l₂ = l then (1 / 2 : ℝ) else 0) + (if ((l₁ : ℤ) - l₂).natAbs = l then
              (((l₁ : ℤ) - l₂).sign : ℝ) / 2 else 0)) * Pi 0 1 l₁ l₂ x +
          ((if l₁ + l₂ = l then (1 / 2 : ℝ) else 0) - (if ((l₁ : ℤ) - l₂).natAbs = l then
              (((l₁ : ℤ) - l₂).sign : ℝ) / 2 else 0)) * Pi 1 0 l₁ l₂ x := by grind
      rw [hfun]
      obtain ⟨c1, c2⟩ := Layer.cnorm_combination_le (m := m) f1 g1 w1 w2
      exact ⟨c1, c2.trans (add_le_add f2 g2)⟩
    · obtain ⟨w1, w2⟩ := Layer.abs_product_to_sum_weights_le (l₁ + l₂ = l)
          (((l₁ : ℤ) - l₂).natAbs = l) 1
        (by norm_num)
      obtain ⟨f1, f2⟩ := hPi l₁ hl₁ l₂ hl₂ 1 1
      obtain ⟨g1, g2⟩ := hPi l₁ hl₁ l₂ hl₂ 0 0
      have hfun : E l₁ l₂ = fun x ↦
          ((if l₁ + l₂ = l then (1 / 2 : ℝ) else 0) + (if ((l₁ : ℤ) - l₂).natAbs = l then
              (1 : ℝ) / 2 else 0)) * Pi 1 1 l₁ l₂ x +
          (-((if l₁ + l₂ = l then (1 / 2 : ℝ) else 0) - (if ((l₁ : ℤ) - l₂).natAbs = l then
              (1 : ℝ) / 2 else 0))) * Pi 0 0 l₁ l₂ x := by grind
      rw [hfun]
      obtain ⟨c1, c2⟩ := Layer.cnorm_combination_le (m := m) f1 g1 w1
          (by rw [abs_neg]; exact w2)
      exact ⟨c1, c2.trans (add_le_add f2 g2)⟩
  have hfunD : (Analysis.Pres.mul (vMpres rg xc Mt Xt N P 1) Q).g l s t =
      fun x ↦ ∑ l₁ ∈ Finset.range (P.L + 1), ∑ l₂ ∈ Finset.range (Q.L + 1), E l₁ l₂ x := by rfl
  rw [hfunD]
  have hEs : ∀ l₁ < P.L + 1, ∀ l₂ < Q.L + 1, ContDiff ℝ ∞ (E l₁ l₂) := fun l₁ h1 l₂ h2 ↦
    (hE l₁ (by omega) l₂ (by omega)).1
  have hinner : ∀ l₁ < P.L + 1, ContDiff ℝ ∞ (fun x ↦ ∑ l₂ ∈ Finset.range (Q.L + 1), E l₁ l₂ x) :=
    fun l₁ h1 ↦ ContDiff.sum fun l₂ h2 ↦ hEs l₁ h1 l₂ (Finset.mem_range.mp h2)
  refine ⟨ContDiff.sum fun l₁ h1 ↦ hinner l₁ (Finset.mem_range.mp h1), ?_⟩
  have hm : ∀ {F : R2 → ℝ}, ContDiff ℝ ∞ F → ContDiff ℝ m F :=
    fun hF ↦ hF.of_le (by exact_mod_cast le_top)
  have hsumE : Analysis.cnorm m (fun x ↦ ∑ l₁ ∈ Finset.range (P.L + 1),
      ∑ l₂ ∈ Finset.range (Q.L + 1), E l₁ l₂ x) ≤
      ∑ _ ∈ Finset.range (P.L + 1), ∑ _ ∈ Finset.range (Q.L + 1),
        (ENNReal.ofReal cb + ENNReal.ofReal cb) := by
    refine (Analysis.cnorm_finset_sum_le m (fun l₁ x ↦
        ∑ l₂ ∈ Finset.range (Q.L + 1), E l₁ l₂ x) (P.L + 1)
      (fun l₁ h1 ↦ hm (hinner l₁ h1))).trans (Finset.sum_le_sum fun l₁ h1 ↦ ?_)
    have h1' := Finset.mem_range.mp h1
    refine (Analysis.cnorm_finset_sum_le m (fun l₂ ↦ E l₁ l₂) (Q.L + 1)
      (fun l₂ h2 ↦ hm (hEs l₁ h1' l₂ h2))).trans (Finset.sum_le_sum fun l₂ h2 ↦ ?_)
    exact (hE l₁ (by omega) l₂ (by have := Finset.mem_range.mp h2; omega)).2
  refine hsumE.trans ?_
  rw [Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_range]
  rcases le_or_gt 0 cb with hcb0 | hcbneg
  · rw [← ENNReal.ofReal_add hcb0 hcb0, nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hPQ : (((P.L + 1) * (Q.L + 1) : ℕ) : ℝ) ≤ ((L : ℝ) + 1) ^ 2 := by
      have h1 : ((P.L + 1 : ℕ) : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hPL
      have h2 : ((Q.L + 1 : ℕ) : ℝ) ≤ (L : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hQL
      push_cast at h1 h2 ⊢
      nlinarith [h1, h2, (by positivity : (0 : ℝ) ≤ (P.L : ℝ) + 1),
          (by positivity : (0 : ℝ) ≤ (Q.L : ℝ) + 1)]
    have hL1 : (1 : ℝ) ≤ (L : ℝ) + 1 := by have := (Nat.cast_nonneg L : (0 : ℝ) ≤ L); linarith
    calc (((P.L + 1) * (Q.L + 1) : ℕ) : ℝ) * (cb + cb)
        ≤ ((L : ℝ) + 1) ^ 2 * (cb + cb) := mul_le_mul_of_nonneg_right hPQ (by linarith)
      _ ≤ ((L : ℝ) + 1) ^ 3 * (cb + cb) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (by norm_num)) (by linarith)
      _ = 2 * κ * (γ + CX) ^ e' * (G1 * G2 * ((L : ℝ) + 1) ^ 3 / N * lam ^ m) := by ring
  · rw [ENNReal.ofReal_of_nonpos hcbneg.le, add_zero, smul_zero, smul_zero]
    exact bot_le

end Layer
end Ring
end EulerBlowup
