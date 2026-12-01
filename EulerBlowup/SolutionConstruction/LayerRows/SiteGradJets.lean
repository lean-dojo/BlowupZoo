/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Kit.SmoothODE
import BoussinesqBlowup.Layer.TimeRates.Shear.StructuredShear
import EulerBlowup.Layer.Force.Targets.PieceSums
import EulerBlowup.Layer.TimeRates.MovingNode
import EulerBlowup.Layer.TimeRates.NonlocalShear.Corrector
import EulerBlowup.Layer.TimeRates.ShearDecomp.TimeRows

public import EulerBlowup.SolutionConstruction.LayerRows.SiteGradJets.KernelJets

/-!
# Time rows of the corrector jets and the layer velocity at the node

Time rows of the spatial jets, taken at the node, of the corrector velocity
(`timeRows_iterPartial_corrVelR_ring`) and of the mean correction velocity. The jets of the layer
velocity `U` at the node split into packets, remainder and correction
(`time_rates_site_grad_disp_ring_s_pot_1_aux_Udec`), which gives the cell estimate
`time_rates_site_grad_disp_ring_s_pot_1_aux_Ucell` used by the site gradient rates of
`time_rates_site_grad_disp_ring`. The packet velocity jets are in
`EulerBlowup.SolutionConstruction.LayerRows.SiteGradJets.PacketVelocity`, and the kernel jets
are in `EulerBlowup.SolutionConstruction.LayerRows.SiteGradJets.KernelJets`.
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

/-- Rows of the jets at the node of the remainder velocity. -/
private theorem time_rates_site_grad_disp_ring_s_pot_1_aux_remJets (g : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (Kd mx : ℕ) :
    ∃ Cu : ℕ → ℕ → ℝ, (∀ n m, 0 ≤ Cu n m) ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B)
      (K' : Layer.S4Const) (Nprev : ℝ),
      Layer.RecipeHyp p R K' Nprev Cg → Layer.AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), Layer.BgTimeDataRing κ p B K' i L → K'.P ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      Nprev ≤ L → 0 ≤ bbar → (∀ a ≤ i, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      (mx : ℝ) * (2 * β) ≤ 1 - 2 * β →
      ∀ (n : ℕ), 1 ≤ n → n ≤ p.M → ∀ (l : ℕ), 1 ≤ l → ∀ (q ic jc : Fin 2) (w : List (Fin 2)),
        w.length ≤ mx →
        ContDiffOn ℝ ∞ (fun s ↦ iteratedPartialDeriv w (fun x ↦
          pd ic (fun y ↦ (KN Kop (B.xc s) (fun y ↦
            Layer.rKRing g (B.xc s) p.N (Layer.phiL l (R.X s)) (Analysis.slotPhase q)
              ((Layer.piece Pr p R Nprev n).om.g l q s) Kd y /
              g.radN (B.xc s) y) y) jc) x) 0) (Icc t₁ B.τ) ∧
        ∀ (j' : ℕ), j' ≤ i + 1 → 2 * j' + w.length + 6 ≤ Kd → ∀ t ∈ Icc t₁ B.τ,
          |iteratedDerivWithin j' (fun s ↦
              iteratedPartialDeriv w (fun x ↦ pd ic (fun y ↦ (KN Kop (B.xc s) (fun y ↦
              Layer.rKRing g (B.xc s) p.N (Layer.phiL l (R.X s)) (Analysis.slotPhase q)
                ((Layer.piece Pr p R Nprev n).om.g l q s) Kd y /
                g.radN (B.xc s) y) y) jc) x) 0) (Icc t₁ B.τ) t| ≤
            Cu j' w.length * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(2 : ℝ)) *
              (B.nu κ p.N * Layer.envScale p R n t) := by
  obtain ⟨Cu, hCu0, Nthr, h⟩ := timeRows_iterPartial_KN_rK_ring g Kop hK Pr β Cg hCg Kd mx
  refine ⟨Cu, hCu0, Nthr,
      fun p hp hN κ B R K' Nprev hRH hAmp i L hBg hPL' t₁ bbar ht₁ ht₁τ hNL hb0 hrows
      hmx n hn1 hnM l hl
    q ic jc w hw ↦ ?_⟩
  have h' := h p hp hN R K' Nprev hRH hAmp i L hBg hPL' t₁ bbar ht₁ ht₁τ hNL hb0 hrows hmx n hn1 hnM
      l hl q jc (w ++ [ic])
    (by simp; omega)
  simp only [← Layer.iteratedPartialDeriv_pd, List.length_append,
      List.length_singleton, Nat.add_sub_cancel] at h'
  exact h'

/-- Rows of the jets at the node of a family with mixed bounds `A Θ^n Λ^|w|`. -/
private theorem time_rates_site_grad_disp_ring_s_pot_1_aux_jetsP (rg : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts rg.r₀ Kop) (nt kx : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : ℝ}, a < b → ∀ (xc : ℝ → R2), (∀ s ∈ Icc a b, rg.NodeOK (xc s)) →
    ContDiffOn ℝ ∞ xc (Icc a b) →
    ∀ (h : ℝ → R2 → ℝ) (ℓ' : ℝ), 0 < ℓ' → ℓ' ≤ rg.R₀ / 2 →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ h z.1 z.2) (Icc a b ×ˢ univ) →
      (∀ s ∈ Icc a b, tsupport (h s) ⊆ Metric.ball (0 : R2) ℓ') →
    ∀ (A Θ Λ Ξc : ℝ), 0 ≤ A → 0 ≤ Θ → 1 ≤ Λ → 0 ≤ Ξc →
      (∀ n ≤ nt, ∀ w : List (Fin 2), n + w.length ≤ nt + kx → ∀ s ∈ Icc a b, ∀ y : R2,
        |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun σ ↦ h σ x) (Icc a b) s) y| ≤
            A * Θ ^ n * Λ ^ w.length) →
      (∀ n, 1 ≤ n → n ≤ nt → ∀ s ∈ Icc a b, ‖iteratedDerivWithin n xc (Icc a b) s‖ ≤ Ξc * Θ ^ n) →
      ∀ m : Fin 2,
        ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (KN Kop (xc z.1) (h z.1) z.2) m)
          (Icc a b ×ˢ Metric.ball (0 : R2) (rg.R₀ / 2)) ∧
        (∀ (w : List (Fin 2)), ∀ x ∈ Metric.ball (0 : R2) (rg.R₀ / 2),
          ContDiffOn ℝ ∞ (fun s ↦ iteratedPartialDeriv w
              (fun x ↦ (KN Kop (xc s) (h s) x) m) x) (Icc a b)) ∧
        (∀ n ≤ nt, ∀ w : List (Fin 2), n + w.length ≤ nt + kx →
            ∀ s ∈ Icc a b, ∀ x ∈ Metric.ball (0 : R2) (rg.R₀ / 2),
          |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n
              (fun σ ↦ (KN Kop (xc σ) (h σ) x) m) (Icc a b) s) x| ≤
            C * A * ((1 + Ξc * Λ) ^ 2 * Θ) ^ n * Λ ^ w.length) ∧
        (∀ n ≤ nt, ∀ w : List (Fin 2), n + w.length ≤ nt + kx →
              ∀ s ∈ Icc a b, ∀ x ∈ Metric.ball (0 : R2) (rg.R₀ / 2),
          |iteratedDerivWithin n (fun σ ↦ iteratedPartialDeriv w
              (fun x ↦ (KN Kop (xc σ) (h σ) x) m) x) (Icc a b) s| ≤
            C * A * ((1 + Ξc * Λ) ^ 2 * Θ) ^ n * Λ ^ w.length) := by
  obtain ⟨Cc4, hCc40, hMS⟩ := Layer.timeRows_movingSource_ring nt kx
  obtain ⟨Cc5, hCc50, hMS2⟩ := Layer.timeRows_movingSource_ring nt kx
  have hR : rg.R₀ < rg.r₀ := by have := rg.R₀_le; have := rg.r₀_pos; linarith
  obtain ⟨χ, hχs, hχc, _, hχ1, _, hχH⟩ := Layer.KN_movingNode_siteGrad_rows_s_cyl_4_aux_bump rg
  have hχfin : ∀ k, Analysis.cnorm k χ ≠ ⊤ :=
    fun k ↦ (Analysis.cnorm_lt_top (hχs.of_le (by exact_mod_cast le_top)) hχc).ne
  set aχ : ℝ := ∑ k ∈ Finset.range (nt + kx + 1), (Analysis.cnorm k χ).toReal
  have haχ0 : 0 ≤ aχ := Finset.sum_nonneg fun k _ ↦ ENNReal.toReal_nonneg
  have hχb : ∀ k ≤ nt + kx, Analysis.cnorm k χ ≤ ENNReal.ofReal aχ := by
    intro k hk
    rw [← ENNReal.ofReal_toReal (hχfin k)]
    exact ENNReal.ofReal_le_ofReal (Finset.single_le_sum (f := fun k ↦ (Analysis.cnorm k χ).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_range.mpr (by omega)))
  have hrows0 := fun k ↦ Layer.KN_movingNode_siteGrad_rows'_s_cyl_4_aux_rows0 rg.r₀ Kop hK hR k
  choose Cr hCr0 hCr using hrows0
  set C₀ : ℝ := ∑ k ∈ Finset.range (nt + kx + 1), Cr k
  have hC₀0 : 0 ≤ C₀ := Finset.sum_nonneg fun k _ ↦ hCr0 k
  have hCrle : ∀ k ≤ nt + kx, Cr k ≤ C₀ := fun k hk ↦
    Finset.single_le_sum (f := Cr) (fun k _ ↦ hCr0 k) (Finset.mem_range.mpr (by omega))
  refine ⟨Cc5 * (C₀ * aχ * Cc4), by positivity, ?_⟩
  intro a b hab xc hxc hxcs h ℓ' _ hℓR hh hhs A Θ Λ Ξc hA hΘ hΛ hΞ hrows hpath m
  set F : ℝ → R2 → ℝ := fun s y ↦ h s (y - xc s)
  obtain ⟨hFs, hFrows⟩ := hMS hab h hh xc hxcs A Θ Λ Ξc hA hΘ hΛ hΞ hrows hpath
  have hFsupp : ∀ t ∈ Icc a b, tsupport (F t) ⊆ Metric.closedBall (0 : R2) rg.R₀ := by
    intro t ht
    have hcl : IsClosed ((fun y : R2 ↦ y - xc t) ⁻¹' tsupport (h t)) :=
      (isClosed_tsupport _).preimage (by fun_prop)
    have hsub : Function.support (F t) ⊆ (fun y : R2 ↦ y - xc t) ⁻¹' tsupport (h t) :=
      fun y (hy : F t y ≠ 0) ↦ (subset_tsupport (h t) hy : y - xc t ∈ tsupport (h t))
    refine (closure_minimal hsub hcl).trans ?_
    intro y (hy : y - xc t ∈ tsupport (h t))
    have h1 : y - xc t ∈ Metric.ball (0 : R2) ℓ' := hhs t ht hy
    rw [Metric.mem_ball, dist_zero_right] at h1
    rw [Metric.mem_closedBall, dist_zero_right]
    have h2 : ‖xc t‖ ≤ rg.R₀ / 2 := hxc t ht
    have := norm_add_le (y - xc t) (xc t)
    rw [sub_add_cancel] at this
    linarith
  have hFcn : ∀ n ≤ nt, ∀ k, n + k ≤ nt + kx → ∀ s ∈ Icc a b,
      Analysis.cnorm k (fun y ↦ iteratedDerivWithin n (fun σ ↦ F σ y) (Icc a b) s) ≤
        ENNReal.ofReal (Cc4 * A * ((1 + Ξc * Λ) * Θ) ^ n * Λ ^ k) := by
    intro n hn k hk s hs
    refine Analysis.cnorm_le_of_forall_le fun w hw y ↦ ?_
    refine (hFrows n w hn (by omega) s hs y).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΛ hw) (by positivity)
  have hKera := Layer.pjw_s_pot_6_aux2_K_closed_era rg.r₀ Kop hK a b rg.R₀ hab hR F hFs hFsupp
  set Ψ0 : ℝ → R2 → ℝ := fun s y ↦ χ y * Kop (F s) y m
  have hΨ0s : Layer.EnvSmooth (Icc a b) Ψ0 :=
    Layer.KN_movingNode_siteGrad_rows_s_cyl_4_aux_glob hKera hχs hχH m
  have hΨ0rows : ∀ n ≤ nt, ∀ w : List (Fin 2), n + w.length ≤ nt + kx → ∀ s ∈ Icc a b, ∀ y : R2,
      |iteratedPartialDeriv w (fun y ↦ iteratedDerivWithin n (fun σ ↦ Ψ0 σ y) (Icc a b) s) y| ≤
        (C₀ * aχ * Cc4 * A) * ((1 + Ξc * Λ) * Θ) ^ n * Λ ^ w.length := by
    intro n hn w hw s hs y
    have h1 := hCr w.length hab F hFs hFsupp χ hχs hχH aχ haχ0
        (fun k' hk' ↦ hχb k' (by omega)) n s hs m
      (Cc4 * A * ((1 + Ξc * Λ) * Θ) ^ n * Λ ^ w.length) (by positivity)
        (hFcn n hn w.length (by omega) s hs) w le_rfl y
    refine h1.trans ?_
    have hle : Cr w.length ≤ C₀ := hCrle _ (by omega)
    have hpos : 0 ≤ aχ * (Cc4 * A * ((1 + Ξc * Λ) * Θ) ^ n * Λ ^ w.length) := by positivity
    calc Cr w.length * aχ * (Cc4 * A * ((1 + Ξc * Λ) * Θ) ^ n * Λ ^ w.length)
        = Cr w.length * (aχ * (Cc4 * A * ((1 + Ξc * Λ) * Θ) ^ n * Λ ^ w.length)) := by ring
      _ ≤ C₀ * (aχ * (Cc4 * A * ((1 + Ξc * Λ) * Θ) ^ n * Λ ^ w.length)) :=
        mul_le_mul_of_nonneg_right hle hpos
      _ = _ := by ring
  have hnxcs : ContDiffOn ℝ ∞ (fun s ↦ -xc s) (Icc a b) := hxcs.neg
  have hΘ1 : 0 ≤ (1 + Ξc * Λ) * Θ := by positivity
  have hpath1 : ∀ n, 1 ≤ n → n ≤ nt → ∀ s ∈ Icc a b,
      ‖iteratedDerivWithin n (fun s ↦ -xc s) (Icc a b) s‖ ≤ Ξc * ((1 + Ξc * Λ) * Θ) ^ n := by
    intro n hn1 hn s hs
    rw [iteratedDerivWithin_fun_neg, norm_neg]
    refine (hpath n hn1 hn s hs).trans (mul_le_mul_of_nonneg_left ?_ hΞ)
    exact pow_le_pow_left₀ hΘ (le_mul_of_one_le_left hΘ (by nlinarith)) n
  obtain ⟨hGs, hGrows⟩ := hMS2 hab Ψ0 hΨ0s (fun s ↦ -xc s) hnxcs (C₀ * aχ * Cc4 * A)
      ((1 + Ξc * Λ) * Θ) Λ Ξc
    (by positivity) hΘ1 hΛ hΞ hΨ0rows hpath1
  set u : ℝ → R2 → ℝ := fun s x ↦ (KN Kop (xc s) (h s) x) m
  have hagree : ∀ s ∈ Icc a b, ∀ x ∈ Metric.ball (0 : R2) (rg.R₀ / 2), u s x =
      Ψ0 s (x - -xc s) := by
    intro s hs x hx
    have hx' : x + xc s ∈ Metric.closedBall (0 : R2) rg.R₀ := by
      rw [Metric.mem_closedBall, dist_zero_right]
      rw [Metric.mem_ball, dist_zero_right] at hx
      have h1 := norm_add_le x (xc s)
      have h2 : ‖xc s‖ ≤ rg.R₀ / 2 := hxc s hs
      linarith
    have hχx : χ (x + xc s) = 1 := hχ1 _ hx'
    change (KN Kop (xc s) (h s) x) m = χ (x - -xc s) * (Kop (F s) (x - -xc s)) m
    rw [sub_neg_eq_add, hχx, one_mul]
    have hKNeq : (fun x ↦ KN Kop (xc s) (h s) x) = fun x ↦ Kop (F s) (xc s + x) := by rfl
    rw [show KN Kop (xc s) (h s) x = (fun x ↦ KN Kop (xc s) (h s) x) x from rfl,
        hKNeq, add_comm x (xc s)]
  have hV : IsOpen (Metric.ball (0 : R2) (rg.R₀ / 2)) := Metric.isOpen_ball
  have hslice : ∀ (w : List (Fin 2)), ∀ x ∈ Metric.ball (0 : R2) (rg.R₀ / 2),
      ContDiffOn ℝ ∞ (fun s ↦ iteratedPartialDeriv w (fun x ↦ u s x) x) (Icc a b) := by
    intro w x hx
    have hGw := (Kit.iterPartial_slice_contDiffOn (fun s x ↦ Ψ0 s (x - -xc s)) a b hGs w).1
    have hsl : ContDiffOn ℝ ∞ (fun s ↦
        iteratedPartialDeriv w (fun x ↦ Ψ0 s (x - -xc s)) x) (Icc a b) :=
      hGw.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, Set.mem_univ _⟩)
    exact hsl.congr fun σ hσ ↦
        Layer.iteratedPartialDeriv_congr_of_eqOn hV (fun z hz ↦ hagree σ hσ z hz) w x hx
  refine ⟨hGs.mono (Set.prod_mono le_rfl (Set.subset_univ _)) |>.congr (fun z hz ↦
      hagree z.1 hz.1 z.2 hz.2), hslice, ?_, ?_⟩
  · intro n hn w hw s hs x hx
    rw [Layer.timeRows_parA_aux_onV hV u (fun s x ↦ Ψ0 s (x - -xc s)) hagree n s hs w x hx]
    calc _ ≤ Cc5 * (C₀ * aχ * Cc4 * A) * ((1 + Ξc * Λ) * ((1 + Ξc * Λ) * Θ)) ^ n * Λ ^ w.length :=
          hGrows n w hn hw s hs x
      _ = _ := by ring
  · intro n hn w hw s hs x hx
    have e1 : ∀ σ ∈ Icc a b, iteratedPartialDeriv w (fun x ↦ u σ x) x =
        iteratedPartialDeriv w (fun x ↦ Ψ0 σ (x - -xc σ)) x :=
      fun σ hσ ↦ Layer.iteratedPartialDeriv_congr_of_eqOn hV (fun z hz ↦ hagree σ hσ z hz) w x hx
    rw [iteratedDerivWithin_congr e1 hs,
        ← Layer.KN_movingNode_jets_rows_aux_commW hab (fun s x ↦ Ψ0 s (x - -xc s)) hGs w n s hs x]
    calc _ ≤ Cc5 * (C₀ * aχ * Cc4 * A) * ((1 + Ξc * Λ) * ((1 + Ξc * Λ) * Θ)) ^ n * Λ ^ w.length :=
          hGrows n w hn hw s hs x
      _ = _ := by ring

/-- Time rows of a spatial jet `∂^v`, taken at the node, of the corrector velocity. -/
theorem timeRows_iterPartial_corrVelR_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (mx : ℕ) :
    ∃ Cc : ℕ → ℝ, (∀ a, 0 ≤ Cc a) ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B)
      (K' : Layer.S4Const) (Nprev : ℝ),
      Layer.RecipeHyp p R K' Nprev Cg → Layer.AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), Layer.BgTimeDataRing κ p B K' i L → K'.P ≤ L → i ≤ p.m0 →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ → Nprev ≤ L → 0 ≤ bbar →
      (∀ a ≤ i, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (jc : Fin 2) (v : List (Fin 2)), v.length ≤ mx + 1 →
        ContDiffOn ℝ ∞ (fun s ↦ iteratedPartialDeriv v
            (fun x ↦ (Layer.corrCoeffN Pr p R Nprev s • Layer.corrVelR Kop B χ₀ s x) jc)
              0) (Icc t₁ B.τ) ∧
        ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
          |iteratedDerivWithin j' (fun s ↦ iteratedPartialDeriv v
              (fun x ↦ (Layer.corrCoeffN Pr p R Nprev s • Layer.corrVelR Kop B χ₀ s x) jc) 0)
                (Icc t₁ B.τ) t| ≤
            Cc j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(2 : ℝ)) *
              (B.nu κ p.N * (R.growth t * p.thetaSeed)) := by
  classical
  obtain ⟨Cc0, hCc00, Nc, hc⟩ := Layer.corrCoeff_timeRows_ring_s_asm_5_aux_main g Pr β Cg hCg 2
  choose CJ hCJ0 hJ using fun nt ↦
      time_rates_site_grad_disp_ring_s_pot_1_aux_jetsP g Kop hK nt (mx + 1)
  have hχc : HasCompactSupport χ₀ :=
    (isCompact_closedBall (0 : R2) (g.R₀ / 2)).of_isClosed_subset (isClosed_tsupport _)
      (hχ.supp.trans Metric.ball_subset_closedBall)
  have htop : ∀ k, Analysis.cnorm k χ₀ ≠ ⊤ := fun k ↦
    (Analysis.cnorm_lt_top (hχ.smooth.of_le (by exact_mod_cast le_top)) hχc).ne
  set Aχ : ℕ → ℝ := fun n ↦ Analysis.cn (n + (mx + 1)) χ₀
  have hA0 : ∀ n, 0 ≤ Aχ n := fun n ↦ Analysis.cn_nonneg _ _
  set Cc : ℕ → ℝ := fun j' ↦
    ∑ k ∈ Finset.range (j' + 1),
      (j'.choose k : ℝ) * Cc0 k * (CJ j' * Aχ j' * 4 ^ (j' - k)) with hCcdef
  refine ⟨Cc, fun j' ↦ Finset.sum_nonneg fun k _ ↦ by
      have := hCc00 k; have := hCJ0 j'; have := hA0 j'; positivity, Nc, ?_⟩
  intro p hp hN κ B R K' Nprev hRH hAmp i L hBg hPL him t₁ bbar ht₁ ht₁τ hNL hb0 hrows jc v hwmx
  have hwf := hRH.wf
  have ht₁' : B.tIn ≤ t₁ := by
    have : 0 < Nprev⁻¹ := inv_pos.mpr (lt_of_lt_of_le one_pos hRH.gauge.Nprev.1); linarith
  have hsub : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc ht₁' le_rfl
  have hL1 : 1 ≤ L := K'.P_one.trans hPL
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hLb : L ≤ L + bbar * B.sigma κ := by nlinarith
  obtain ⟨hcs, hcr⟩ := hc p hp hN R K' Nprev hRH hAmp i L hBg him t₁ bbar ht₁' ht₁τ hNL hb0 hrows
  have hxcN : ∀ s ∈ Icc t₁ B.τ, g.NodeOK (B.xc s) := fun s hs ↦ hwf.node_ok s (hsub hs)
  obtain ⟨hxcS, hxcEq, -⟩ := Layer.funTimeRows_restrict ht₁τ ht₁' le_rfl B.xc hBg.smoothXc
  have hxcR : ∀ nt, nt ≤ i + 1 → ∀ n, 1 ≤ n → n ≤ nt → ∀ s ∈ Icc t₁ B.τ,
      ‖iteratedDerivWithin n B.xc (Icc t₁ B.τ) s‖ ≤ 1 * L ^ n := by
    intro nt hnt n hn1 hn s hs
    rw [hxcEq n s hs, one_mul]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h := hBg.dtXc m (by omega) s (hsub hs)
    calc ‖iteratedDerivWithin (m + 1) B.xc (Icc B.tIn B.τ) s‖ ≤ K'.P * L ^ m := h
      _ ≤ L * L ^ m := mul_le_mul_of_nonneg_right hPL (pow_nonneg hL0 _)
      _ = L ^ (m + 1) := by ring
  have hhS : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ χ₀ z.2) (Icc t₁ B.τ ×ˢ univ) :=
    (hχ.smooth.comp contDiff_snd).contDiffOn
  have hrowsχ : ∀ nt, ∀ n ≤ nt, ∀ w : List (Fin 2), n + w.length ≤ nt + (mx + 1) →
      ∀ s ∈ Icc t₁ B.τ, ∀ y : R2,
      |iteratedPartialDeriv w (fun x ↦ iteratedDerivWithin n (fun _ : ℝ ↦ χ₀ x) (Icc t₁ B.τ) s) y| ≤
        Aχ nt * L ^ n * (1 : ℝ) ^ w.length := by
    intro nt n hn w hw s _ y
    rw [one_pow, mul_one]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp only [iteratedDerivWithin_zero, pow_zero, mul_one]
      exact Analysis.abs_iterPartial_le_cn (htop _) w (by omega) y
    · have hz : (fun x ↦ iteratedDerivWithin n (fun _ : ℝ ↦ χ₀ x) (Icc t₁ B.τ) s) =
          fun x ↦ 0 * χ₀ x := by
        funext x
        rw [iteratedDerivWithin_const]
        simp [Nat.pos_iff_ne_zero.mp hpos]
      rw [hz, Analysis.iterPartial_const_mul 0 χ₀ w]
      simp only [zero_mul, abs_zero]
      exact mul_nonneg (hA0 nt) (pow_nonneg hL0 _)
  have hR0 : 0 < g.R₀ / 2 := by linarith [g.R₀_pos]
  have hcore : ∀ nt, nt ≤ i + 1 →
      (∀ (w' : List (Fin 2)), ContDiffOn ℝ ∞ (fun s ↦
        iteratedPartialDeriv w' (fun x ↦ (KN Kop (B.xc s) (fun y ↦ χ₀ y) x) jc) 0) (Icc t₁ B.τ)) ∧
      ∀ n ≤ nt, ∀ w' : List (Fin 2), n + w'.length ≤ nt + (mx + 1) → ∀ s ∈ Icc t₁ B.τ,
        |iteratedDerivWithin n (fun σ ↦
            iteratedPartialDeriv w' (fun x ↦ (KN Kop (B.xc σ) (fun y ↦ χ₀ y) x) jc) 0)
            (Icc t₁ B.τ) s| ≤
          CJ nt * Aχ nt * ((1 + 1 * 1) ^ 2 * L) ^ n * (1 : ℝ) ^ w'.length := by
    intro nt hnt
    have h := hJ nt ht₁τ B.xc hxcN hxcS (fun _ y ↦ χ₀ y) (g.R₀ / 2) hR0 le_rfl hhS
        (fun s _ ↦ hχ.supp) (Aχ nt) L 1 1
      (hA0 nt) hL0 le_rfl zero_le_one (hrowsχ nt) (hxcR nt hnt) jc
    exact ⟨fun w' ↦ h.2.1 w' 0 (Metric.mem_ball_self hR0), fun n hn w' hw' s hs ↦
        h.2.2.2 n hn w' hw' s hs 0 (Metric.mem_ball_self hR0)⟩
  set J : ℝ → ℝ := fun s ↦ iteratedPartialDeriv v (fun x ↦
      (KN Kop (B.xc s) (fun y ↦ χ₀ y) x) jc) 0 with hJdef
  have hfun : ∀ s, iteratedPartialDeriv v (fun x ↦
      (Layer.corrCoeffN Pr p R Nprev s • Layer.corrVelR Kop B χ₀ s x) jc) 0 =
      Layer.corrCoeffN Pr p R Nprev s * J s := by
    intro s
    have e1 : (fun x ↦ (Layer.corrCoeffN Pr p R Nprev s • Layer.corrVelR Kop B χ₀ s x) jc) =
        fun x ↦ Layer.corrCoeffN Pr p R Nprev s * (KN Kop (B.xc s) (fun y ↦ χ₀ y) x) jc := by rfl
    rw [e1, Analysis.iterPartial_const_mul]
  have hJs : ContDiffOn ℝ ∞ J (Icc t₁ B.τ) := (hcore 0 (Nat.zero_le _)).1 v
  refine ⟨(hcs.mul hJs).congr fun s _ ↦ hfun s, fun j' hj' t ht ↦ ?_⟩
  rw [iteratedDerivWithin_congr (fun s (_ : s ∈ Icc t₁ B.τ) ↦ hfun s) ht]
  have hE0 : 0 ≤ p.N ^ (-(2 : ℝ)) * (B.nu κ p.N * (R.growth t * p.thetaSeed)) := by
    have hν : 0 ≤ B.nu κ p.N := by
      unfold Layer.Background.nu
      have h2 : 0 ≤ p.N := by unfold Layer.LayerParams.N; exact (Real.exp_pos _).le
      exact mul_nonneg h2 (Real.sqrt_nonneg _)
    have hg : 0 ≤ R.growth t := (hAmp t (hsub ht)).1
    have hθ : 0 ≤ p.thetaSeed := by
      unfold Layer.LayerParams.thetaSeed; exact Real.rpow_nonneg
          (by unfold Layer.LayerParams.N; exact (Real.exp_pos _).le) _
    have hN : 0 ≤ p.N ^ (-(2 : ℝ)) :=
      Real.rpow_nonneg (by unfold Layer.LayerParams.N; exact (Real.exp_pos _).le) _
    positivity
  have hB1 : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
  have hleib := Layer.timeRows_siteShear_aux_leib ht₁τ (ContinuousLinearMap.mul ℝ ℝ)
      hB1 hcs hJs j' ht
    (cf := Cc0) (cg := fun k ↦ CJ j' * Aχ j' * 4 ^ k) (Rf := L + bbar * B.sigma κ) (Rg := L)
      (R := L + bbar * B.sigma κ)
    (X := p.N ^ (-(2 : ℝ)) * (B.nu κ p.N * (R.growth t * p.thetaSeed))) (Y := 1)
    hCc00 (fun k ↦ by have := hCJ0 j'; have := hA0 j'; positivity) hE0 zero_le_one
      (hL0.trans hLb) hL0 le_rfl hLb
    (fun k hk ↦ by
      rw [Real.norm_eq_abs]
      calc _ ≤ Cc0 k * (L + bbar * B.sigma κ) ^ k * p.N ^ (-((2 : ℕ) : ℝ)) *
            (B.nu κ p.N * (R.growth t * p.thetaSeed)) :=
            hcr k (hk.trans hj') t ht
        _ = _ := by push_cast; ring)
    (fun k hk ↦ by
      rw [Real.norm_eq_abs, hJdef]
      calc _ ≤ CJ j' * Aχ j' * ((1 + 1 * 1) ^ 2 * L) ^ k * (1 : ℝ) ^ v.length :=
            (hcore j' hj').2 k hk v (by omega) t ht
        _ = _ := by rw [one_pow, mul_one, mul_pow]; norm_num; ring)
  refine (le_of_eq (by rfl)).trans (hleib.trans (le_of_eq ?_))
  rw [hCcdef]
  simp only [mul_one]
  ring

/-- Rows of the jets at the node of the mean correction velocity. -/
private theorem time_rates_site_grad_disp_ring_s_pot_1_aux_corrJets (g : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (mx : ℕ) :
    ∃ Cc : ℕ → ℕ → ℝ, (∀ a b, 0 ≤ Cc a b) ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β =
      β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B)
      (K' : Layer.S4Const) (Nprev : ℝ),
      Layer.RecipeHyp p R K' Nprev Cg → Layer.AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), Layer.BgTimeDataRing κ p B K' i L → K'.P ≤ L → i ≤ p.m0 →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ → Nprev ≤ L → 0 ≤ bbar →
      (∀ a ≤ i, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (ic jc : Fin 2) (w : List (Fin 2)), w.length ≤ mx →
        ContDiffOn ℝ ∞ (fun s ↦ iteratedPartialDeriv w
            (pd ic (fun x ↦ (Layer.corrCoeffN Pr p R Nprev s • Layer.corrVelR Kop B χ₀ s x) jc))
              0) (Icc t₁ B.τ) ∧
        ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
          |iteratedDerivWithin j' (fun s ↦ iteratedPartialDeriv w
              (pd ic (fun x ↦
                (Layer.corrCoeffN Pr p R Nprev s • Layer.corrVelR Kop B χ₀ s x) jc)) 0)
                (Icc t₁ B.τ) t| ≤
            Cc j' w.length * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(2 : ℝ)) *
              (B.nu κ p.N * (R.growth t * p.thetaSeed)) := by
  obtain ⟨Cc, hCc0, Nthr, h⟩ := timeRows_iterPartial_corrVelR_ring g Kop hK Pr β Cg hCg χ₀ hχ mx
  refine ⟨fun j' _ ↦ Cc j', fun j' _ ↦
      hCc0 j', Nthr, fun p hp hN κ B R K' Nprev hRH hAmp i L hBg hPL him t₁ bbar ht₁ ht₁τ
    hNL hb0 hrows ic jc w hw ↦ ?_⟩
  have h' := h p hp hN R K' Nprev hRH hAmp i L hBg hPL him t₁ bbar ht₁ ht₁τ hNL hb0 hrows jc
      (w ++ [ic]) (by simp; omega)
  simp only [← Layer.iteratedPartialDeriv_pd] at h'
  exact h'

/-- Decomposition of the jets of the layer velocity at the node into packets, remainder and
correction. -/
private theorem time_rates_site_grad_disp_ring_s_pot_1_aux_Udec (g : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (Pr : Layer.Profiles) (p : Layer.LayerParams) {κ : ℝ}
    {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ p.M B) (K' : Layer.S4Const) (Nprev Cg : ℝ) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀)
    (hH : Layer.RecipeHyp p R K' Nprev Cg) (Kd : ℕ) (c c' : Fin 2) (w : List (Fin 2)) (s : ℝ)
    (hs' : s ∈ Icc B.tIn B.τ) :
    iteratedPartialDeriv (w ++ [c]) (fun x ↦ Layer.vLayer Kop Pr p R Nprev χ₀ s x c') 0 =
      (∑ j ∈ Finset.range p.M,
        ∑ lq ∈ Finset.range ((Layer.piece Pr p R Nprev (j + 1)).om.L +
          1) ×ˢ (Finset.univ : Finset (Fin 2)),
        (if 1 ≤ lq.1 then
          iteratedPartialDeriv (w ++ [c]) (fun x ↦
              Layer.vKRing g (B.xc s) p.N (Layer.phiL lq.1 (R.X s)) (Analysis.slotPhase lq.2)
            ((Layer.piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 s) Kd x c') 0 +
          iteratedPartialDeriv w (pd c (fun x ↦ (KN Kop (B.xc s) (fun y ↦
            Layer.rKRing g (B.xc s) p.N (Layer.phiL lq.1 (R.X s)) (Analysis.slotPhase lq.2)
              ((Layer.piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 s) Kd y /
              g.radN (B.xc s) y) x) c')) 0
         else 0)) +
      iteratedPartialDeriv w (pd c (fun x ↦
              (Layer.corrCoeffN Pr p R Nprev s • Layer.corrVelR Kop B χ₀ s x) c')) 0 := by
  classical
  set N := p.N
  have hwf := hH.wf
  have hN1 : 1 ≤ N := by have := hH.gauge.N_ge; linarith [Real.add_one_le_exp (1 : ℝ)]
  set sj : ℕ → Finset (ℕ × Fin 2) := fun j ↦
    Finset.range ((Layer.piece Pr p R Nprev (j + 1)).om.L + 1) ×ˢ
      (Finset.univ : Finset (Fin 2)) with hsj
  set gq : ℕ → ℕ × Fin 2 → ℝ → R2 → ℝ :=
    fun j lq s ↦ (Layer.piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 s with hgq
  set VK : ℕ → ℕ × Fin 2 → ℝ → ℝ := fun j lq s ↦
    iteratedPartialDeriv (w ++ [c]) (fun x ↦
      Layer.vKRing g (B.xc s) N (Layer.phiL lq.1 (R.X s)) (Analysis.slotPhase lq.2)
        (gq j lq s) Kd x c') 0
    with hVK
  set RM : ℕ → ℕ × Fin 2 → ℝ → ℝ := fun j lq s ↦
    iteratedPartialDeriv w (pd c (fun x ↦ (KN Kop (B.xc s) (fun y ↦
      Layer.rKRing g (B.xc s) N (Layer.phiL lq.1 (R.X s)) (Analysis.slotPhase lq.2)
        (gq j lq s) Kd y /
        g.radN (B.xc s) y) x) c')) 0 with hRM
  set CR : ℝ → ℝ := fun s ↦
      iteratedPartialDeriv w (pd c (fun x ↦
        (Layer.corrCoeffN Pr p R Nprev s • Layer.corrVelR Kop B χ₀ s x) c')) 0 with hCR
  set PK : ℕ → ℕ × Fin 2 → ℝ → ℝ :=
    fun j lq s ↦ if 1 ≤ lq.1 then VK j lq s + RM j lq s else 0 with hPK
  change iteratedPartialDeriv (w ++ [c]) (fun x ↦ Layer.vLayer Kop Pr p R Nprev χ₀ s x c') 0 =
      (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, PK j lq s) + CR s
  have hxc : g.NodeOK (B.xc s) := hwf.node_ok s hs'
  have hph : Layer.PhaseRegimeRing g (R.X s) p.M p.gammaStar K'.CX (p.gammaStar * p.ell) :=
    hH.phase s hs'
  obtain ⟨hvel, -, -, -⟩ :=
    Layer.timeRows_shearDecomp_ring_s_asm_5_aux_C5b g Kop hK Pr p R K' Nprev Cg χ₀ hχ hH s hs'
  set U0 : Set R2 := Metric.ball (0 : R2) (g.R₀ / 2)
  have hU0o : IsOpen U0 := Metric.isOpen_ball
  have hR2 : 0 < g.R₀ / 2 := by linarith [g.R₀_pos]
  have h0U : (0 : R2) ∈ U0 := Metric.mem_ball_self hR2
  have hU0H : U0 ⊆ Layer.halfPlaneN g (B.xc s) := fun x hx ↦
    (Layer.radN_pos_mem_halfPlane g (B.xc s) hxc).1 x
      (Metric.ball_subset_ball (by linarith [g.R₀_pos]) hx)
  have hgd : ∀ j, ∀ lq : ℕ × Fin 2, ContDiff ℝ ∞ (gq j lq s) ∧ tsupport (gq j lq s) ⊆
      Metric.ball (0 : R2) (p.gammaStar * p.ell) := by
    intro j lq
    have hsm :=
      (Layer.piece_smooth_ring Pr (p.β) Cg p rfl R K' Nprev hH (j + 1)
          (Nat.succ_pos j) s hs' lq.1 lq.2).2.1
    refine ⟨hsm.1, ?_⟩
    have hsp :=
      ((Layer.layer_tsupport_subset_seedSupp_ring Pr p R K' Nprev Cg hH s hs').1 (j + 1)
          (Nat.succ_pos j) lq.1 lq.2).2.1
    exact hsp.trans (Layer.layer_tsupport_subset_seedSupp_ring Pr p R K' Nprev Cg hH s hs').2
  have hℓR : p.gammaStar * p.ell ≤ g.R₀ / 2 :=
    hph.ℓ'_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hKs : ∀ j lq, ContDiffOn ℝ ∞ (fun x ↦
      (KN Kop (B.xc s) (Layer.packet N lq.1 (R.X s) (Analysis.slotPhase lq.2) (gq j lq s)) x) c')
        U0 := by
    intro j lq
    obtain ⟨hgc, hgs⟩ := hgd j lq
    have hXs : ContDiff ℝ ∞ (R.X s) :=
      Layer.contDiff_of_phaseHypRing (R.X s) p.M p.gammaStar K'.CX _ hph.hx
    have hpk_s :
        ContDiff ℝ ∞ (Layer.packet N lq.1 (R.X s) (Analysis.slotPhase lq.2) (gq j lq s)) := by
      unfold Layer.packet Layer.phaseΦ Layer.phiL
      exact hgc.mul (Real.contDiff_cos.comp
          ((contDiff_const.mul (contDiff_const.mul hXs)).add contDiff_const))
    have hpk_T : tsupport (Layer.packet N lq.1 (R.X s) (Analysis.slotPhase lq.2) (gq j lq s)) ⊆
        tsupport (gq j lq s) :=
      tsupport_subset_tsupport_of_eq_zero fun y hy ↦ by
        unfold Layer.packet; rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
    have hadm : Ring3D.AdmSrc g.r₀ (fun y ↦
        Layer.packet N lq.1 (R.X s) (Analysis.slotPhase lq.2) (gq j lq s) (y - B.xc s)) :=
      Layer.vDiff_ring_s_cyl_4_aux_p9_adm g (B.xc s) hxc _ hpk_s (g.R₀ / 2) (by linarith [g.R₀_pos])
        ((hpk_T.trans hgs).trans ((Metric.ball_subset_ball hℓR).trans
          Metric.ball_subset_closedBall))
    have h := Layer.vDiff_ring_s_cyl_4_aux_p9_KN_smooth hK (B.xc s) _ hadm
    exact ((EuclideanSpace.proj c' : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn h).mono hU0H
  have hCs : ContDiffOn ℝ ∞ (fun x ↦
      (Layer.corrCoeffN Pr p R Nprev s • Layer.corrVelR Kop B χ₀ s x) c') U0 := by
    have hadm : Ring3D.AdmSrc g.r₀ (fun y ↦ χ₀ (y - B.xc s)) :=
      Layer.vDiff_ring_s_cyl_4_aux_p9_adm g (B.xc s) hxc χ₀ hχ.smooth (g.R₀ / 2)
        (by linarith [g.R₀_pos])
        (hχ.supp.trans Metric.ball_subset_closedBall)
    have h := Layer.vDiff_ring_s_cyl_4_aux_p9_KN_smooth hK (B.xc s) χ₀ hadm
    have h1 : ContDiffOn ℝ ∞ (fun x ↦ (Layer.corrVelR Kop B χ₀ s x) c') U0 :=
      ((EuclideanSpace.proj c' : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn h).mono hU0H
    exact (contDiffOn_const.mul h1).congr fun x _ ↦ by rw [PiLp.smul_apply, smul_eq_mul]
  have hfun : ∀ x, Layer.vLayer Kop Pr p R Nprev χ₀ s x c' =
      (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j,
        (KN Kop (B.xc s) (Layer.packet N lq.1 (R.X s) (Analysis.slotPhase lq.2) (gq j lq s)) x)
          c') +
      (Layer.corrCoeffN Pr p R Nprev s • Layer.corrVelR Kop B χ₀ s x) c' := by
    intro x
    rw [hvel, PiLp.add_apply, R2.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsj, Finset.sum_product, R2.sum_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [R2.sum_apply]
  set Sfun : R2 → ℝ := fun x ↦ ∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j,
      (KN Kop (B.xc s) (Layer.packet N lq.1 (R.X s) (Analysis.slotPhase lq.2) (gq j lq s)) x) c'
  set Cfun : R2 → ℝ := fun x ↦
      (Layer.corrCoeffN Pr p R Nprev s • Layer.corrVelR Kop B χ₀ s x) c' with hCfun
  have hsumS : ContDiffOn ℝ ∞ Sfun U0 := ContDiffOn.sum fun j _ ↦ ContDiffOn.sum fun lq _ ↦ hKs j lq
  have e1 : iteratedPartialDeriv (w ++ [c]) (fun x ↦ Sfun x + Cfun x) 0 =
      iteratedPartialDeriv (w ++ [c]) Sfun 0 + iteratedPartialDeriv (w ++ [c]) Cfun 0 :=
    BoussinesqBlowup.Evolution.cnormOn_add_le_aux_eq hU0o hsumS hCs (w ++ [c]) h0U
  have e2 : iteratedPartialDeriv (w ++ [c]) Sfun 0 = ∑ j ∈ Finset.range p.M,
      iteratedPartialDeriv (w ++ [c])
      (fun x ↦
        ∑ lq ∈ sj j,
        (KN Kop (B.xc s) (Layer.packet N lq.1 (R.X s) (Analysis.slotPhase lq.2) (gq j lq s)) x)
          c') 0 :=
    Evolution.iteratedPartialDeriv_sum_eqOn hU0o (Finset.range p.M)
      (f := fun j x ↦
        ∑ lq ∈ sj j,
        (KN Kop (B.xc s) (Layer.packet N lq.1 (R.X s) (Analysis.slotPhase lq.2) (gq j lq s)) x) c')
      (fun j _ ↦ ContDiffOn.sum fun lq _ ↦ hKs j lq) (w ++ [c]) h0U
  have e3 : ∀ j ∈ Finset.range p.M, iteratedPartialDeriv (w ++ [c])
      (fun x ↦
        ∑ lq ∈ sj j,
        (KN Kop (B.xc s) (Layer.packet N lq.1 (R.X s) (Analysis.slotPhase lq.2) (gq j lq s)) x)
          c') 0 =
      ∑ lq ∈ sj j, iteratedPartialDeriv (w ++ [c])
        (fun x ↦
          (KN Kop (B.xc s) (Layer.packet N lq.1 (R.X s) (Analysis.slotPhase lq.2) (gq j lq s)) x)
            c') 0 :=
    fun j _ ↦ Evolution.iteratedPartialDeriv_sum_eqOn hU0o (sj j) (fun lq _ ↦ hKs j lq) (w ++ [c])
      h0U
  have hpk : ∀ j ∈ Finset.range p.M, ∀ lq ∈ sj j, iteratedPartialDeriv (w ++ [c])
      (fun x ↦
        (KN Kop (B.xc s) (Layer.packet N lq.1 (R.X s) (Analysis.slotPhase lq.2) (gq j lq s)) x) c')
        0 = PK j lq s := by
    intro j _ lq _
    rw [hPK]
    by_cases hl : 1 ≤ lq.1
    · simp only [hl, ite_true]
      obtain ⟨hgc, hgs⟩ := hgd j lq
      have hid := Layer.KN_packet_sub_vK_ring g Kop hK (B.xc s) hxc (R.X s) p.M
          p.gammaStar K'.CX _ hph
          N hN1 lq.1 hl (gq j lq s)
        hgc hgs Kd (Analysis.slotPhase lq.2)
      obtain ⟨hrKs, hrKsupp⟩ :=
        Layer.contDiff_rK_ring_tsupport_subset g (B.xc s) hxc (R.X s) p.M p.gammaStar K'.CX _
            hph N hN1 lq.1 hl
        (gq j lq s) hgc hgs Kd (Analysis.slotPhase lq.2)
      set fq : R2 → ℝ := fun y ↦
          Layer.rKRing g (B.xc s) N (Layer.phiL lq.1 (R.X s)) (Analysis.slotPhase lq.2)
            (gq j lq s) Kd y /
        g.radN (B.xc s) y with hfq
      have hfq_T : tsupport fq ⊆ Metric.ball (0 : R2) (g.R₀ / 2) := by
        refine (tsupport_subset_tsupport_of_eq_zero fun y hy ↦ ?_).trans
            (hrKsupp.trans (hgs.trans (Metric.ball_subset_ball hℓR)))
        rw [hfq]; change Layer.rKRing g (B.xc s) N (Layer.phiL lq.1 (R.X s))
            (Analysis.slotPhase lq.2)
            (gq j lq s) Kd y / _ = 0
        rw [image_eq_zero_of_notMem_tsupport hy, zero_div]
      have hfq_s : ContDiff ℝ ∞ fq := by
        have hV : IsOpen (Metric.ball (0 : R2) g.R₀) := Metric.isOpen_ball
        have hrad : ContDiff ℝ ∞ (fun y ↦ g.radN (B.xc s) y) := by
          have : (fun y ↦ g.radN (B.xc s) y) = fun y : R2 ↦ (g.r₀ + (B.xc s) 1) + y 1 := by
            funext y; simp only [RingGeom.radN, RingGeom.rad, Ring3D.rr, PiLp.add_apply]; ring
          rw [this]; exact contDiff_const.add (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
        have hon : ContDiffOn ℝ ∞ fq (Metric.ball (0 : R2) g.R₀) := by
          rw [hfq]
          exact hrKs.contDiffOn.div hrad.contDiffOn fun y hy ↦
              ((Layer.radN_pos_mem_halfPlane g (B.xc s) hxc).1 y hy).ne'
        exact contDiff_of_contDiffOn_tsupport_subset hV hon
            (hfq_T.trans (Metric.ball_subset_ball (by linarith [g.R₀_pos])))
      have hadmR : Ring3D.AdmSrc g.r₀ (fun y ↦ fq (y - B.xc s)) :=
        Layer.vDiff_ring_s_cyl_4_aux_p9_adm g (B.xc s) hxc fq hfq_s (g.R₀ / 2)
          (by linarith [g.R₀_pos])
          (hfq_T.trans Metric.ball_subset_closedBall)
      have hRs : ContDiffOn ℝ ∞ (fun x ↦ (KN Kop (B.xc s) fq x) c') U0 :=
        ((EuclideanSpace.proj c' : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn
          (Layer.vDiff_ring_s_cyl_4_aux_p9_KN_smooth hK (B.xc s) fq hadmR)).mono hU0H
      have hVeq : EqOn (fun x ↦
          (Layer.vKRing g (B.xc s) N (Layer.phiL lq.1 (R.X s))
            (Analysis.slotPhase lq.2) (gq j lq s) Kd x) c')
          (fun x ↦
            (KN Kop (B.xc s) (Layer.packet N lq.1 (R.X s) (Analysis.slotPhase lq.2) (gq j lq s)) x)
              c' -
            (KN Kop (B.xc s) fq x) c') U0 := by
        intro x hx
        have := hid x (hU0H hx)
        simp only at this ⊢
        rw [← this, PiLp.sub_apply]; ring
      have hVs : ContDiffOn ℝ ∞ (fun x ↦
          (Layer.vKRing g (B.xc s) N (Layer.phiL lq.1 (R.X s))
            (Analysis.slotPhase lq.2) (gq j lq s) Kd x) c') U0 :=
        ((hKs j lq).sub hRs).congr hVeq
      have hsumEq : EqOn (fun x ↦
          (KN Kop (B.xc s) (Layer.packet N lq.1 (R.X s)
            (Analysis.slotPhase lq.2) (gq j lq s)) x) c')
          (fun x ↦
            (Layer.vKRing g (B.xc s) N (Layer.phiL lq.1 (R.X s))
              (Analysis.slotPhase lq.2) (gq j lq s) Kd x) c' +
            (KN Kop (B.xc s) fq x) c') U0 := fun x hx ↦ by simp only [hVeq hx]; ring
      rw [BoussinesqBlowup.Evolution.iterPartial_congr hU0o hsumEq (w ++ [c]) h0U,
          BoussinesqBlowup.Evolution.cnormOn_add_le_aux_eq hU0o hVs hRs (w ++ [c]) h0U]
      simp only [hVK, hRM, hfq, Layer.iteratedPartialDeriv_pd]
    · simp only [hl, ite_false]
      have hl0 : lq.1 = 0 := by omega
      have hg0 : gq j lq s = fun _ ↦ 0 := by
        simp only [hgq, hl0]
        exact (Layer.piece_bands_ring Pr p R Nprev (j + 1) (Nat.succ_pos j)).2.2.2.2.2.1 lq.2 s
      rw [hg0, Layer.timeRows_shearDecomp_ring_s_asm_4_aux_KN_zero g Kop hK]
      simp only [PiLp.zero_apply]
      rw [Analysis.iterPartial_zero]
  have e0 : (fun x ↦ Layer.vLayer Kop Pr p R Nprev χ₀ s x c') = fun x ↦
      Sfun x + Cfun x := funext hfun
  have e4 : iteratedPartialDeriv (w ++ [c]) Cfun 0 = CR s := by
    simp only [hCR, hCfun, Layer.iteratedPartialDeriv_pd]
  rw [e0, e1, e2, e4, Finset.sum_congr rfl fun j hj ↦
      (e3 j hj).trans (Finset.sum_congr rfl fun lq hlq ↦ hpk j hj lq hlq)]

/-- Arithmetic of the velocity jet size `Cu lg^Cu R^j (Cu N)^m Z`. -/
private theorem time_rates_site_grad_disp_ring_s_pot_1_aux_Usize (Kβ CU S2 S3 lg Nn Rt Z Cu : ℝ)
    (m j' : ℕ)
    (hKβ0 : 0 ≤ Kβ)
    (hCU1 : 1 ≤ CU) (hS20 : 0 ≤ S2) (hS30 : 0 ≤ S3) (hlog1 : 1 ≤ lg) (hN1 : 1 ≤ Nn)
    (hRt : 0 ≤ Rt) (hZ : 0 ≤ Z)
    (hCudef : Cu = Kβ * (CU * CU + 64 * S2) + 64 * S3 + CU + 1) :
    Kβ * ((CU * lg ^ CU * (CU * Nn) ^ m + 64 * S2) * (Rt ^ j' * Z)) + 64 * S3 * Rt ^ j' * Z ≤
      Cu * lg ^ Cu * Rt ^ j' * (Cu * Nn) ^ m * Z := by
  have hKβ1 : 0 ≤ Kβ * (CU * CU + 64 * S2) := by positivity
  have hCu1 : 1 ≤ Cu := by rw [hCudef]; linarith [hCU1, hS30, hKβ1]
  have hCuU : CU ≤ Cu := by rw [hCudef]; linarith [hS30, hKβ1]
  have hlgCU : (1 : ℝ) ≤ lg ^ CU := Real.one_le_rpow hlog1 (by linarith)
  have hlgle : lg ^ CU ≤ lg ^ Cu := Real.rpow_le_rpow_of_exponent_le hlog1 hCuU
  have hlgCu0 : (1 : ℝ) ≤ lg ^ Cu := hlgCU.trans hlgle
  have hNn0 : 0 ≤ Nn := zero_le_one.trans hN1
  have hpw : (CU * Nn) ^ m ≤ (Cu * Nn) ^ m :=
    pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hCuU hNn0) _
  have hpw1 : (1 : ℝ) ≤ (Cu * Nn) ^ m := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hCu1 hN1)
  have hZ1 : 1 ≤ lg ^ Cu * (Cu * Nn) ^ m := one_le_mul_of_one_le_of_one_le hlgCu0 hpw1
  have hW0 : 0 ≤ lg ^ Cu * (Cu * Nn) ^ m := zero_le_one.trans hZ1
  have hX1le : CU * lg ^ CU * (CU * Nn) ^ m + 64 * S2 ≤
      (CU + 64 * S2) * (lg ^ Cu * (Cu * Nn) ^ m) := by
    have h1 : CU * lg ^ CU * (CU * Nn) ^ m ≤ CU * (lg ^ Cu * (Cu * Nn) ^ m) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
          (mul_le_mul hlgle hpw (by positivity) (zero_le_one.trans hlgCu0)) (by linarith)
    have h2 : 64 * S2 ≤ 64 * S2 * (lg ^ Cu * (Cu * Nn) ^ m) :=
      le_mul_of_one_le_right (by positivity) hZ1
    linarith
  have hS3le' : 64 * S3 ≤ 64 * S3 * (lg ^ Cu * (Cu * Nn) ^ m) :=
    le_mul_of_one_le_right (by positivity) hZ1
  have hcoef : Kβ * (CU + 64 * S2) + 64 * S3 ≤ Cu := by
    have h0 : CU ≤ CU * CU := by nlinarith [hCU1]
    have h1 : Kβ * CU ≤ Kβ * (CU * CU) := mul_le_mul_of_nonneg_left h0 hKβ0
    have e1 : Kβ * (CU + 64 * S2) + 64 * S3 = Kβ * CU + 64 * (Kβ * S2) + 64 * S3 := by ring
    have e2 : Cu = Kβ * (CU * CU) + 64 * (Kβ * S2) + 64 * S3 + CU + 1 := by rw [hCudef]; ring
    rw [e1, e2]; linarith [h1, hCU1]
  have hY0 : 0 ≤ Rt ^ j' * Z := by positivity
  calc Kβ * ((CU * lg ^ CU * (CU * Nn) ^ m + 64 * S2) * (Rt ^ j' * Z)) + 64 * S3 * Rt ^ j' * Z
      = (Kβ * (CU * lg ^ CU * (CU * Nn) ^ m + 64 * S2) + 64 * S3) * (Rt ^ j' * Z) := by ring
    _ ≤ (Kβ * ((CU + 64 * S2) * (lg ^ Cu * (Cu * Nn) ^ m)) + 64 * S3 * (lg ^ Cu * (Cu * Nn) ^ m)) *
        (Rt ^ j' * Z) :=
        mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hX1le hKβ0) hS3le') hY0
    _ = (Kβ * (CU + 64 * S2) + 64 * S3) * (lg ^ Cu * (Cu * Nn) ^ m) * (Rt ^ j' * Z) := by ring
    _ ≤ Cu * (lg ^ Cu * (Cu * Nn) ^ m) * (Rt ^ j' * Z) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hW0) hY0
    _ = Cu * lg ^ Cu * Rt ^ j' * (Cu * Nn) ^ m * Z := by ring

/-- Rows of the jets at the node of the layer velocity. -/
theorem time_rates_site_grad_disp_ring_s_pot_1_aux_Ucell (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop) (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (Kx : ℕ) :
    ∃ Cu : ℝ, 1 ≤ Cu ∧ ∃ Nthr : ℝ, ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ p.M B)
      (K : Layer.S4Const) (Nprev : ℝ),
      Layer.RecipeHyp p R K Nprev Cg → Layer.AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), Layer.BgTimeDataRing κ p B K i L → K.P ≤ L → i ≤ p.m0 → Nprev ≤ L →
      4 * p.m0 + 3 * Kx + 21 ≤ 2 * p.M + 3 → ((Kx : ℝ) + 1) * (2 * p.β) ≤ 1 - 2 * p.β →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (bbarE : ℝ), 0 ≤ bbarE →
      (∀ a ≤ i, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
          bbarE * L ^ a) →
      ∀ (c c' : Fin 2) (w : List (Fin 2)), 1 ≤ w.length → w.length ≤ Kx →
        ContDiffOn ℝ ∞ (fun s ↦ iteratedPartialDeriv (w ++ [c]) (fun x ↦
          Layer.vLayer Kop Pr p R Nprev χ₀ s x c') 0) (Icc t₁ B.τ) ∧
        ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
          |iteratedDerivWithin j' (fun s ↦
              iteratedPartialDeriv (w ++ [c]) (fun x ↦ Layer.vLayer Kop Pr p R Nprev χ₀ s x c') 0)
              (Icc t₁ B.τ) t| ≤
            Cu * Real.log p.N ^ Cu * (L + (bbar + bbarE) * B.sigma κ) ^ j' * (Cu * p.N) ^ w.length *
              (B.nu κ p.N * p.thetaPark) := by
  classical
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨1, le_rfl, 0, fun p hpβ _ ↦ absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβ⟩
  obtain ⟨hβ0, hβ1⟩ := hβ
  set m0β : ℕ := Nat.floor (1 / (8 * β)) - 10 with hm0β
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set Kd : ℕ := 2 * (m0β + 1) + (Kx + 1) + 6 with hKd
  obtain ⟨CU, hCU1, N1, hU1⟩ :=
    time_rates_site_grad_disp_ring_s_asm_3_aux_U1simp g Pr β Cg hCg Kd Kx
  obtain ⟨Cu2, hCu20, N2, hU2⟩ :=
    time_rates_site_grad_disp_ring_s_pot_1_aux_remJets g Kop hK Pr β Cg hCg Kd Kx
  obtain ⟨Cc3, hCc30, N3, hU3⟩ :=
    time_rates_site_grad_disp_ring_s_pot_1_aux_corrJets g Kop hK Pr β Cg hCg χ₀ hχ Kx
  set S2 : ℝ := ∑ j' ∈ Finset.range (m0β + 2), ∑ m ∈ Finset.range (Kx + 1), Cu2 j' m
  set S3 : ℝ := ∑ j' ∈ Finset.range (m0β + 2), ∑ m ∈ Finset.range (Kx + 1), Cc3 j' m
  have hS20 : 0 ≤ S2 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hCu20 _ _
  have hS30 : 0 ≤ S3 := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hCc30 _ _
  have hS2le : ∀ j' ≤ m0β + 1, ∀ m ≤ Kx, Cu2 j' m ≤ S2 := by
    intro j' hj' m hm
    calc Cu2 j' m ≤ ∑ m' ∈ Finset.range (Kx + 1), Cu2 j' m' :=
          Finset.single_le_sum (f := fun m' ↦ Cu2 j' m') (fun _ _ ↦ hCu20 _ _)
            (Finset.mem_range.mpr (by omega))
      _ ≤ S2 := Finset.single_le_sum (f := fun j'' ↦ ∑ m' ∈ Finset.range (Kx + 1), Cu2 j'' m')
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hCu20 _ _) (Finset.mem_range.mpr (by omega))
  have hS3le : ∀ j' ≤ m0β + 1, ∀ m ≤ Kx, Cc3 j' m ≤ S3 := by
    intro j' hj' m hm
    calc Cc3 j' m ≤ ∑ m' ∈ Finset.range (Kx + 1), Cc3 j' m' :=
          Finset.single_le_sum (f := fun m' ↦ Cc3 j' m') (fun _ _ ↦ hCc30 _ _)
            (Finset.mem_range.mpr (by omega))
      _ ≤ S3 := Finset.single_le_sum (f := fun j'' ↦ ∑ m' ∈ Finset.range (Kx + 1), Cc3 j'' m')
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hCc30 _ _) (Finset.mem_range.mpr (by omega))
  set Kβ : ℝ := (Mβ : ℝ) * (((2 : ℝ) ^ Mβ + 1) * 2) with hKβ
  have hKβ0 : 0 ≤ Kβ := by positivity
  set Cu : ℝ := Kβ * (CU * CU + 64 * S2) + 64 * S3 + CU + 1 with hCudef
  have hKβ1 : 0 ≤ Kβ * (CU * CU + 64 * S2) := by positivity
  have hCu1 : 1 ≤ Cu := by rw [hCudef]; linarith [hCU1, hS30, hKβ1]
  refine ⟨Cu, hCu1, max (max N1 N2) N3, ?_⟩
  intro p hp hN κ B R K' Nprev hH hA i L hBg hPL him hNL hbud hKx t₁ bbar ht₁ ht₁τ hamp bbarE hbbarE
      hampE c c' w hw1 hwKx
  have hN1' : N1 ≤ p.N := le_trans ((le_max_left _ _).trans (le_max_left _ _)) hN
  have hN2' : N2 ≤ p.N := le_trans ((le_max_right _ _).trans (le_max_left _ _)) hN
  have hN3' : N3 ≤ p.N := le_trans (le_max_right _ _) hN
  set N := p.N with hNdef
  set J' := Icc t₁ B.τ with hJ'
  have hwf := hH.wf
  have hG := hH.gauge
  have hm0 : p.m0 = m0β := by rw [hm0β]; unfold Layer.LayerParams.m0; rw [hp]
  have hM : p.M = Mβ := by rw [hMβ]; unfold Layer.LayerParams.M; rw [hp]
  have him' : i ≤ m0β := hm0 ▸ him
  have hNpos : 0 < N := by rw [hNdef]; unfold Layer.LayerParams.N; exact Real.exp_pos _
  have hN1 : 1 ≤ N := by have := hG.N_ge; linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog1 : 1 ≤ Real.log N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log N := by linarith
  have ht₁0 : B.tIn ≤ t₁ := by
    have : 0 < Nprev⁻¹ := inv_pos.mpr (lt_of_lt_of_le one_pos hG.Nprev.1); linarith
  have hJ'J : J' ⊆ Icc B.tIn B.τ := Icc_subset_Icc ht₁0 le_rfl
  have hP1 : 1 ≤ K'.P := K'.P_one
  have hL0 : 0 ≤ L := zero_le_one.trans (hP1.trans hPL)
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hb0 : 0 ≤ bbar := by
    have h := hamp 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩
    rw [pow_zero, mul_one] at h; exact (norm_nonneg _).trans h
  have hν0 : 0 ≤ B.nu κ N := by
    unfold Layer.Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  have hθP0 : 0 ≤ p.thetaPark := p.thetaPark_pos.le
  have hbud1 : Kx + 2 + 2 * Kd ≤ 2 * p.M + 3 := by rw [hKd]; rw [hm0] at hbud; omega
  have hKx' : ((Kx : ℕ) : ℝ) * (2 * β) ≤ 1 - 2 * β := by
    have h := hKx; rw [hp] at h
    have e : ((Kx : ℝ) + 1) * (2 * β) = (Kx : ℝ) * (2 * β) + 2 * β := by ring
    rw [e] at h; linarith
  have hu1 := hU1 p hp hN1' R K' Nprev hH hA i L hBg hPL him t₁ bbar ht₁ ht₁τ hamp hbud1
  have hu2 := hU2 p hp hN2' R K' Nprev hH hA i L hBg hPL t₁ bbarE ht₁ ht₁τ hNL hbbarE hampE hKx'
  have hu3 := hU3 p hp hN3' R K' Nprev hH hA i L hBg hPL him t₁ bbarE ht₁ ht₁τ hNL hbbarE hampE
  set sj : ℕ → Finset (ℕ × Fin 2) := fun j ↦
    Finset.range ((Layer.piece Pr p R Nprev (j + 1)).om.L + 1) ×ˢ
      (Finset.univ : Finset (Fin 2)) with hsj
  set gq : ℕ → ℕ × Fin 2 → ℝ → R2 → ℝ :=
    fun j lq s ↦ (Layer.piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 s
  set VK : ℕ → ℕ × Fin 2 → ℝ → ℝ := fun j lq s ↦
    iteratedPartialDeriv (w ++ [c]) (fun x ↦
      Layer.vKRing g (B.xc s) N (Layer.phiL lq.1 (R.X s)) (Analysis.slotPhase lq.2)
        (gq j lq s) Kd x c') 0
  set RM : ℕ → ℕ × Fin 2 → ℝ → ℝ := fun j lq s ↦
    iteratedPartialDeriv w (pd c (fun x ↦ (KN Kop (B.xc s) (fun y ↦
      Layer.rKRing g (B.xc s) N (Layer.phiL lq.1 (R.X s)) (Analysis.slotPhase lq.2)
        (gq j lq s) Kd y /
        g.radN (B.xc s) y) x) c')) 0
  set CR : ℝ → ℝ := fun s ↦
      iteratedPartialDeriv w (pd c (fun x ↦
        (Layer.corrCoeffN Pr p R Nprev s • Layer.corrVelR Kop B χ₀ s x) c')) 0
  set PK : ℕ → ℕ × Fin 2 → ℝ → ℝ :=
    fun j lq s ↦ if 1 ≤ lq.1 then VK j lq s + RM j lq s else 0 with hPK
  have hdec : ∀ s ∈ J', iteratedPartialDeriv (w ++ [c]) (fun x ↦
      Layer.vLayer Kop Pr p R Nprev χ₀ s x c') 0 =
      (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, PK j lq s) + CR s := fun s hs ↦
    time_rates_site_grad_disp_ring_s_pot_1_aux_Udec g Kop hK Pr p R K' Nprev Cg χ₀ hχ hH Kd c
      c' w s (hJ'J hs)
  set Rt : ℝ := L + (bbar + bbarE) * B.sigma κ with hRt
  have hRt1 : L + bbar * B.sigma κ ≤ Rt := by rw [hRt]; have := mul_nonneg hbbarE hσ0; linarith
  have hRt2 : L + bbarE * B.sigma κ ≤ Rt := by rw [hRt]; have := mul_nonneg hb0 hσ0; linarith
  have hRt0 : 0 ≤ L + bbar * B.sigma κ := by positivity
  have hRt0' : 0 ≤ L + bbarE * B.sigma κ := by positivity
  have hband : ∀ j ∈ Finset.range p.M, ∀ lq ∈ sj j, 1 ≤ lq.1 → (lq.1 : ℝ) ≤ 2 ^ p.M := by
    intro j hj lq hlq _
    have hjM : j + 1 ≤ p.M := Nat.succ_le_of_lt (Finset.mem_range.1 hj)
    have h1 : lq.1 ≤ (Layer.piece Pr p R Nprev (j + 1)).om.L := by
      have := (Finset.mem_product.1 (by rw [hsj] at hlq; exact hlq)).1
      exact Nat.lt_succ_iff.mp (Finset.mem_range.1 this)
    have h2 := (Layer.piece_bands_ring Pr p R Nprev (j + 1) (Nat.succ_pos j)).2.1
    have h3 : lq.1 ≤ 2 ^ p.M := h1.trans (h2.trans (Nat.pow_le_pow_right (by norm_num) hjM))
    exact_mod_cast h3
  have hPKs : ∀ j ∈ Finset.range p.M, ∀ lq ∈ sj j, ContDiffOn ℝ ∞ (PK j lq) J' ∧
      ∀ j' ≤ i + 1, ∀ t ∈ J',
      |iteratedDerivWithin j' (PK j lq) J' t| ≤
        (CU * Real.log N ^ CU * (CU * N) ^ w.length + 64 * S2) * Rt ^ j' *
          (B.nu κ N * p.thetaPark) := by
    intro j hj lq hlq
    have hjM : j + 1 ≤ p.M := Nat.succ_le_of_lt (Finset.mem_range.1 hj)
    have hpos : ∀ j' : ℕ, 0 ≤ (CU * Real.log N ^ CU * (CU * N) ^ w.length + 64 * S2) * Rt ^ j' *
        (B.nu κ N * p.thetaPark) := by
      intro j'
      have : 0 ≤ Real.log N ^ CU := Real.rpow_nonneg hlog0 _
      have : 0 ≤ Rt := hRt0.trans hRt1
      positivity
    by_cases hl : 1 ≤ lq.1
    · obtain ⟨h1s, h1r⟩ := hu1 (j + 1) (Nat.succ_pos j) hjM lq.1 hl (hband j hj lq hlq hl)
          lq.2 c' w c hwKx
      obtain ⟨h2s, h2r⟩ := hu2 (j + 1) (Nat.succ_pos j) hjM lq.1 hl lq.2 c c' w hwKx
      have hPKeq : PK j lq = fun s ↦ VK j lq s + RM j lq s := by
        funext s; simp only [hPK, hl, ite_true]
      refine ⟨by rw [hPKeq]; exact h1s.add h2s, fun j' hj' t ht ↦ ?_⟩
      have hj'' : j' ≤ m0β + 1 := by omega
      rw [hPKeq]
      have hU' := uniqueDiffOn_Icc ht₁τ
      have c1 : ContDiffWithinAt ℝ j' (VK j lq) J' t := (h1s t ht).of_le (by exact_mod_cast le_top)
      have c2 : ContDiffWithinAt ℝ j' (RM j lq) J' t := (h2s t ht).of_le (by exact_mod_cast le_top)
      rw [iteratedDerivWithin_fun_add ht hU' c1 c2]
      have b1 := h1r j' hj' t ht
      have b2 := h2r j' hj' (by rw [hKd]; omega) t ht
      have hts : t ∈ Icc B.tIn B.τ := hJ'J ht
      have hE := Layer.corrCoeff_timeRows_ring_s_asm_5_aux_envScale p R (j + 1) t hN1
          (Nat.succ_pos j)
        (mul_nonneg (hA t hts).1
          (by positivity))
      have hA16 : R.growth t * p.thetaSeed ≤ 64 * p.thetaPark := by
        exact (hA t hts).2.trans (by linarith [hθP0])
      have hE2 : Layer.envScale p R (j + 1) t ≤ 64 * p.thetaPark := hE.2.trans hA16
      have hN2 : N ^ (-(2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
      refine (abs_add_le _ _).trans ?_
      have hb1' : |iteratedDerivWithin j' (VK j lq) J' t| ≤
          (CU * Real.log N ^ CU * (CU * N) ^ w.length) * Rt ^ j' * (B.nu κ N * p.thetaPark) := by
        refine b1.trans ?_
        have : (L + bbar * B.sigma κ) ^ j' ≤ Rt ^ j' := pow_le_pow_left₀ hRt0 hRt1 _
        have h0 : 0 ≤ CU * Real.log N ^ CU := by
          have : 0 ≤ Real.log N ^ CU := Real.rpow_nonneg hlog0 _; positivity
        calc CU * Real.log N ^ CU * (L + bbar * B.sigma κ) ^ j' * (CU * N) ^ w.length *
              (B.nu κ N * p.thetaPark)
            = (CU * Real.log N ^ CU * (CU * N) ^ w.length) * (L + bbar * B.sigma κ) ^ j' *
              (B.nu κ N * p.thetaPark) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this (by positivity))
              (mul_nonneg hν0 hθP0)
      have hb2' : |iteratedDerivWithin j' (RM j lq) J' t| ≤
          (64 * S2) * Rt ^ j' * (B.nu κ N * p.thetaPark) := by
        refine b2.trans ?_
        have e1 : (L + bbarE * B.sigma κ) ^ j' ≤ Rt ^ j' := pow_le_pow_left₀ hRt0' hRt2 _
        have e2 : Cu2 j' w.length ≤ S2 := hS2le j' hj'' w.length hwKx
        calc Cu2 j' w.length * (L + bbarE * B.sigma κ) ^ j' * N ^ (-(2 : ℝ)) * (B.nu κ N *
            Layer.envScale p R (j + 1) t)
            ≤ S2 * Rt ^ j' * 1 * (B.nu κ N * (64 * p.thetaPark)) :=
              mul_le_mul (mul_le_mul (mul_le_mul e2 e1 (pow_nonneg hRt0' _) hS20) hN2
                (Real.rpow_nonneg hNpos.le _)
                (mul_nonneg hS20 (pow_nonneg (hRt0'.trans hRt2) _)))
                  (mul_le_mul_of_nonneg_left hE2 hν0)
                (mul_nonneg hν0 hE.1) (by have := hRt0'.trans hRt2; positivity)
          _ = (64 * S2) * Rt ^ j' * (B.nu κ N * p.thetaPark) := by ring
      linarith [hb1', hb2']
    · have hPKeq : PK j lq = fun _ ↦ 0 := by funext s; simp only [hPK, hl, ite_false]
      refine ⟨by rw [hPKeq]; exact contDiffOn_const, fun j' hj' t _ ↦ ?_⟩
      rw [hPKeq]
      have hz : iteratedDerivWithin j' (fun _ : ℝ ↦ (0 : ℝ)) J' t = 0 := by norm_num
      rw [hz, abs_zero]; exact hpos j'
  have hCRs : ContDiffOn ℝ ∞ CR J' ∧ ∀ j' ≤ i + 1, ∀ t ∈ J',
      |iteratedDerivWithin j' CR J' t| ≤ (64 * S3) * Rt ^ j' * (B.nu κ N * p.thetaPark) := by
    obtain ⟨h3s, h3r⟩ := hu3 c c' w hwKx
    refine ⟨h3s, fun j' hj' t ht ↦ (h3r j' hj' t ht).trans ?_⟩
    have hts : t ∈ Icc B.tIn B.τ := hJ'J ht
    have hj'' : j' ≤ m0β + 1 := by omega
    have e1 : (L + bbarE * B.sigma κ) ^ j' ≤ Rt ^ j' := pow_le_pow_left₀ hRt0' hRt2 _
    have e2 : Cc3 j' w.length ≤ S3 := hS3le j' hj'' w.length hwKx
    have hN2 : N ^ (-(2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
    have hGT0 : 0 ≤ R.growth t * p.thetaSeed :=
      mul_nonneg (hA t hts).1
        (by positivity)
    have hA16' : R.growth t * p.thetaSeed ≤ 64 * p.thetaPark := by
      exact (hA t hts).2.trans (by linarith [hθP0])
    calc Cc3 j' w.length * (L + bbarE * B.sigma κ) ^ j' * N ^ (-(2 : ℝ)) * (B.nu κ N *
        (R.growth t * p.thetaSeed))
        ≤ S3 * Rt ^ j' * 1 * (B.nu κ N * (64 * p.thetaPark)) :=
          mul_le_mul (mul_le_mul (mul_le_mul e2 e1 (pow_nonneg hRt0' _) hS30) hN2
            (Real.rpow_nonneg hNpos.le _)
            (mul_nonneg hS30 (pow_nonneg (hRt0'.trans hRt2) _)))
              (mul_le_mul_of_nonneg_left hA16' hν0)
            (mul_nonneg hν0 hGT0) (by have := hRt0'.trans hRt2; positivity)
      _ = (64 * S3) * Rt ^ j' * (B.nu κ N * p.thetaPark) := by ring
  have hin := fun j (hj : j ∈ Finset.range p.M) (j' : ℕ) (t : ℝ) (ht : t ∈ J') ↦
    shearDecomp_node_rows_aux_sum ht₁τ (sj j) (fun lq ↦ PK j lq) (fun lq hlq ↦
      (hPKs j hj lq hlq).1) j' t ht
  have hsumS' : ∀ (j' : ℕ) (t : ℝ), t ∈ J' →
      ContDiffOn ℝ ∞ (fun s ↦ ∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, PK j lq s) J' ∧
      iteratedDerivWithin j' (fun s ↦ ∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, PK j lq s) J' t =
        ∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, iteratedDerivWithin j' (PK j lq) J' t := by
    intro j' t ht
    have hout := shearDecomp_node_rows_aux_sum ht₁τ (Finset.range p.M) (fun j s ↦
        ∑ lq ∈ sj j, PK j lq s)
      (fun j hj ↦ (hin j hj 0 t ht).1) j' t ht
    exact ⟨hout.1, hout.2.trans (Finset.sum_congr rfl fun j hj ↦ (hin j hj j' t ht).2)⟩
  have ht₁J : t₁ ∈ J' := ⟨le_rfl, ht₁τ.le⟩
  have hTs : ContDiffOn ℝ ∞ (fun s ↦ (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, PK j lq s) + CR s) J' :=
    (hsumS' 0 t₁ ht₁J).1.add hCRs.1
  refine ⟨hTs.congr hdec, fun j' hj' t ht ↦ ?_⟩
  rw [iteratedDerivWithin_congr (f := fun s ↦
      iteratedPartialDeriv (w ++ [c]) (fun x ↦ Layer.vLayer Kop Pr p R Nprev χ₀ s x c') 0) hdec ht]
  have hU' := uniqueDiffOn_Icc ht₁τ
  have c1 : ContDiffWithinAt ℝ j' (fun s ↦ ∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, PK j lq s) J' t :=
    ((hsumS' 0 t₁ ht₁J).1 t ht).of_le (by exact_mod_cast le_top)
  have c2 : ContDiffWithinAt ℝ j' CR J' t := (hCRs.1 t ht).of_le (by exact_mod_cast le_top)
  rw [iteratedDerivWithin_fun_add ht hU' c1 c2, (hsumS' j' t ht).2]
  have hcard : ∀ j ∈ Finset.range p.M, ((sj j).card : ℝ) ≤ ((2 : ℝ) ^ Mβ + 1) * 2 := by
    intro j hj
    have hjM : j + 1 ≤ p.M := Nat.succ_le_of_lt (Finset.mem_range.1 hj)
    rw [hsj, Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin]
    have h2 := (Layer.piece_bands_ring Pr p R Nprev (j + 1) (Nat.succ_pos j)).2.1
    have h3 : (Layer.piece Pr p R Nprev (j + 1)).om.L ≤ 2 ^ Mβ :=
      h2.trans (hM ▸ Nat.pow_le_pow_right (by norm_num) hjM)
    have : (((Layer.piece Pr p R Nprev (j + 1)).om.L + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Mβ + 1 := by
      exact_mod_cast Nat.add_le_add_right h3 1
    push_cast at this ⊢
    linarith
  set Y : ℝ := Rt ^ j' * (B.nu κ N * p.thetaPark) with hY
  have hY0 : 0 ≤ Y := by rw [hY]; have : 0 ≤ Rt := hRt0.trans hRt1; positivity
  set X1 : ℝ := CU * Real.log N ^ CU * (CU * N) ^ w.length + 64 * S2 with hX1
  have hX10 : 0 ≤ X1 := by
    rw [hX1]; have : 0 ≤ Real.log N ^ CU := Real.rpow_nonneg hlog0 _; positivity
  have hinner : ∀ j ∈ Finset.range p.M, |∑ lq ∈ sj j, iteratedDerivWithin j' (PK j lq) J' t| ≤
      (((2 : ℝ) ^ Mβ + 1) * 2) * (X1 * Y) := by
    intro j hj
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ lq ∈ sj j, |iteratedDerivWithin j' (PK j lq) J' t| ≤ ∑ _ ∈ sj j, X1 * Y :=
          Finset.sum_le_sum fun lq hlq ↦
            ((hPKs j hj lq hlq).2 j' hj' t ht).trans (le_of_eq (by rw [hX1, hY]; ring))
      _ = (sj j).card * (X1 * Y) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hcard j hj) (mul_nonneg hX10 hY0)
  have houter : |∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, iteratedDerivWithin j' (PK j lq) J' t| ≤
      Kβ * (X1 * Y) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j ∈ Finset.range p.M, |∑ lq ∈ sj j, iteratedDerivWithin j' (PK j lq) J' t|
        ≤ ∑ j ∈ Finset.range p.M, (((2 : ℝ) ^ Mβ + 1) * 2) * (X1 * Y) := Finset.sum_le_sum hinner
      _ = (p.M : ℝ) * ((((2 : ℝ) ^ Mβ + 1) * 2) * (X1 * Y)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = Kβ * (X1 * Y) := by rw [hKβ, hM]; ring
  have hcr := hCRs.2 j' hj' t ht
  refine (abs_add_le _ _).trans ((add_le_add houter hcr).trans ?_)
  simp only [hX1, hY]
  exact time_rates_site_grad_disp_ring_s_pot_1_aux_Usize Kβ CU S2 S3 (Real.log N) N Rt
      (B.nu κ N * p.thetaPark) Cu w.length j'
    hKβ0 hCU1 hS20 hS30 hlog1 hN1 (hRt0.trans hRt1) (mul_nonneg hν0 hθP0) hCudef

end SolutionConstruction
end Ring
end EulerBlowup
