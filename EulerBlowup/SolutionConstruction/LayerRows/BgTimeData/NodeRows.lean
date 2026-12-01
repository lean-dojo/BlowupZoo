/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Layer.TimeRates.NodesB.PieceRows.DuhamelRows
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanKit
import Mathlib.Analysis.Calculus.ContDiff.Bounds

public import EulerBlowup.SolutionConstruction.LayerRows.AmpRows
public import EulerBlowup.SolutionConstruction.LayerRows.BgPlanar
import CAS.CEGA

/-!
# Time data of the background from the older layers

When the older layers have their time rows, the background seen by a layer has the time data
`BgTimeDataRing` with a rate between the regularity rate and the junk ratio bound
(`timeReg_bgTimeData_ring`). The proof bounds the rows of the node quantities of the background:
the drift rate `ẋ_r / (r₀ + x_r)`, the buoyancy and the swirl at the node
(`timeReg_bgTimeData_ring_s_cyl_7_aux_nodeLin`), with the steering fields jointly smooth up to
the next stage (`timeReg_bgTimeData_ring_s_unq_2_aux_steerSmooth`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace SolutionConstruction

open BoussinesqBlowup.Layer BoussinesqBlowup.Tower BoussinesqBlowup.SolutionConstruction
    EulerBlowup.Ring.Tower

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {b : Tower.RingBaseParams g}

/-- The node background follows the node, and its one-sided derivative is the node velocity. -/
private theorem timeReg_bgTimeData_ring_s_pot_7_aux_nbgVel {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T : Tower.TowerData g κc Pr) (m : ℕ)
    (τ' : ℝ) (h0 : 0 ≤ T.pl.tIn m) (hlt : T.pl.tIn m < τ')
    (hxs : ContDiffOn ℝ ∞ (T.node m) (Icc (T.pl.tIn m) τ')) :
    ∀ t ∈ Icc (T.pl.tIn m) τ', (T.nbg m τ').xc t = T.node m t ∧
      derivWithin (T.nbg m τ').xc (Ici 0) t = derivWithin (T.node m) (Icc (T.pl.tIn m) τ') t := by
  intro t ht
  set a := T.pl.tIn m
  set v : ℝ → R2 := fun s ↦ derivWithin (T.node m) (Icc a τ') (max (min s τ') a) with hv
  have hX : ∀ s, (T.nbg m τ').xc s = T.node m (max (min s τ') a) + (s - max (min s τ') a) • v s :=
    fun s ↦ rfl
  have hcl : ∀ s ∈ Icc a τ', max (min s τ') a = s := fun s hs ↦ by
    rw [min_eq_left hs.2, max_eq_left hs.1]
  have hXera : ∀ s ∈ Icc a τ', (T.nbg m τ').xc s = T.node m s := fun s hs ↦ by cas
  refine ⟨hXera t ht, ?_⟩
  have hdiff : ∀ s ∈ Icc a τ', HasDerivWithinAt (T.node m) (derivWithin (T.node m) (Icc a τ') s)
      (Icc a τ') s := fun s hs ↦
    ((hxs.differentiableOn (by simp)) s hs).hasDerivWithinAt
  have hAt : HasDerivAt (T.nbg m τ').xc (derivWithin (T.node m) (Icc a τ') t) t := by
    have hL : HasDerivWithinAt (T.nbg m τ').xc (derivWithin (T.node m) (Icc a τ') t) (Iic t) t := by
      rcases eq_or_lt_of_le ht.1 with hta | hta
      · have haff : ∀ s ∈ Iic t, (T.nbg m τ').xc s =
            T.node m t + (s - t) • derivWithin (T.node m) (Icc a τ') t := by
          intro s hs
          have hc : max (min s τ') a = a := by grind
          rw [hX s, hv]; simp only [hc, ← hta]
        have hlin : HasDerivWithinAt (fun s ↦
            T.node m t + (s - t) • derivWithin (T.node m) (Icc a τ') t)
            (derivWithin (T.node m) (Icc a τ') t) (Iic t) t := by
          have := ((hasDerivAt_id t).sub_const t).smul_const (derivWithin (T.node m) (Icc a τ') t)
          simpa using (this.const_add (T.node m t)).hasDerivWithinAt
        exact hlin.congr (fun s hs ↦ haff s hs) (haff t self_mem_Iic)
      · have hsub : HasDerivWithinAt (T.node m) (derivWithin (T.node m) (Icc a τ') t) (Iic t) t :=
          (hdiff t ht).mono_of_mem_nhdsWithin (by
            rw [mem_nhdsWithin]
            exact ⟨Ioi a, isOpen_Ioi, hta, fun s hs ↦ ⟨le_of_lt hs.1, le_trans hs.2 ht.2⟩⟩)
        have hev : (T.nbg m τ').xc =ᶠ[𝓝[Iic t] t] T.node m := by
          filter_upwards [inter_mem_nhdsWithin (Iic t) (Ioi_mem_nhds hta)] with s hs
          exact hXera s ⟨le_of_lt hs.2, le_trans hs.1 ht.2⟩
        exact hsub.congr_of_eventuallyEq hev (hXera t ht)
    have hR : HasDerivWithinAt (T.nbg m τ').xc (derivWithin (T.node m) (Icc a τ') t) (Ici t) t := by
      rcases eq_or_lt_of_le ht.2 with htb | htb
      · have haff : ∀ s ∈ Ici t, (T.nbg m τ').xc s =
            T.node m t + (s - t) • derivWithin (T.node m) (Icc a τ') t := by
          intro s hs
          have hc : max (min s τ') a = t := by rw [min_eq_right (htb ▸ hs), htb, max_eq_left hlt.le]
          rw [hX s, hv]; simp only [hc]
        have hlin : HasDerivWithinAt (fun s ↦
            T.node m t + (s - t) • derivWithin (T.node m) (Icc a τ') t)
            (derivWithin (T.node m) (Icc a τ') t) (Ici t) t := by
          have := ((hasDerivAt_id t).sub_const t).smul_const (derivWithin (T.node m) (Icc a τ') t)
          simpa using (this.const_add (T.node m t)).hasDerivWithinAt
        exact hlin.congr (fun s hs ↦ haff s hs) (haff t self_mem_Ici)
      · have hsub : HasDerivWithinAt (T.node m) (derivWithin (T.node m) (Icc a τ') t) (Ici t) t :=
          (hdiff t ht).mono_of_mem_nhdsWithin (by
            rw [mem_nhdsWithin]
            exact ⟨Iio τ', isOpen_Iio, htb, fun s hs ↦ ⟨le_trans ht.1 hs.2, le_of_lt hs.1⟩⟩)
        have hev : (T.nbg m τ').xc =ᶠ[𝓝[Ici t] t] T.node m := by
          filter_upwards [inter_mem_nhdsWithin (Ici t) (Iio_mem_nhds htb)] with s hs
          exact hXera s ⟨le_trans ht.1 hs.1, le_of_lt hs.2⟩
        exact hsub.congr_of_eventuallyEq hev (hXera t ht)
    have := hL.union hR
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at this
    exact this
  exact hAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t (h0.trans ht.1))

/-- The steering vorticity and velocity are jointly smooth up to `t_(k+1)`. -/
theorem timeReg_bgTimeData_ring_s_unq_2_aux_steerSmooth (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T) (k : ℕ) (hk : 1 ≤ k) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.omSt z.1 z.2) (Icc 0 (T.pl.t (k + 1)) ×ˢ univ) ∧
    ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.vSt z.1 z.2 i)
      (Icc 0 (T.pl.t (k + 1)) ×ˢ univ) := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  set t₁ := T.pl.t (k + 1) with ht₁
  set T₂ := T.pl.t (k + 2)
  have ht₁0 : 0 < t₁ := by rw [ht₁, ← hSF.t_zero]; exact hSF.t_strictMono (by omega)
  have ht₁₂ : t₁ < T₂ := hSF.t_strictMono (by omega)
  have hT₂0 : 0 < T₂ := ht₁0.trans ht₁₂
  have hT₂T : T₂ < T.pl.Tstar := hSF.t_lt _
  have ht₁T : t₁ < T.pl.Tstar := hSF.t_lt _
  set S : Set (ℝ × R2) := Icc 0 t₁ ×ˢ (univ : Set R2)
  have hU : UniqueDiffOn ℝ (Icc (0 : ℝ) t₁) := uniqueDiffOn_Icc ht₁0
  obtain ⟨hη, hst⟩ := (hT.run k hk).2.steering
  obtain ⟨Hs, Hc, Hz0⟩ := ReducedSystem.steerH_contDiff_compact η hη g.R₀ g.R₀_pos
  obtain ⟨hpdH, hq⟩ := ReducedSystem.pd_perpGrad_contDiff_compact
      (ReducedSystem.steerH η g.R₀) Hs Hc g.R₀ Hz0
  have Hz : ∀ (j : Fin 2) (x : R2), g.R₀ < ‖x‖ → pd j (ReducedSystem.steerH η g.R₀) x = 0 :=
    fun j ↦ (hpdH j).2.2
  obtain ⟨Φ, hΦs, -, hΦ⟩ := ReducedSystem.exists_smooth_inv_rad g
  obtain ⟨hψ', hψeq⟩ := fanBridge_bg_coeff_smooth_s_cyl_8_aux_steer NStar Cr Cg K hK χ₀ hχ η T
      hT T₂ hT₂0 hT₂T
  have hxc : ContDiffOn ℝ ∞ T.xc (Icc 0 t₁) :=
    hΘ.xc.mono (fun u hu ↦ ⟨hu.1, lt_of_le_of_lt hu.2 ht₁T⟩)
  have hxcnear : ∀ u ∈ Icc 0 t₁, ‖T.xc u‖ ≤ g.r₀ / 2 := by
    intro u hu
    have hu' : u ∈ Ico 0 T.pl.Tstar := ⟨hu.1, lt_of_le_of_lt hu.2 ht₁T⟩
    have hex := fanBridge_base_jointSmooth_aux_horizon NStar Cr Cg T hT u hu'
    classical
    have hn : u < T.pl.t (Nat.find hex + 1) := Nat.find_spec hex
    have hlow : T.pl.t (Nat.find hex) ≤ u := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
      · rw [h0, (hT.state 1 le_rfl).1.t_zero]; exact hu.1
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        have hmin := Nat.find_min hex (show m < Nat.find hex by omega)
        rw [hm]; exact le_of_not_gt hmin
    have hd := hT.dtot (Nat.find hex) u ⟨hlow, hn.le⟩
    have hsm : ContDiffOn ℝ 1 T.xc (Icc 0 u) :=
      (hΘ.xc.mono
        (fun v hv ↦ ⟨And.left hv, lt_of_le_of_lt (And.right hv) hu'.2⟩)).of_le (by norm_num)
    have h1 := (Tower.site_within_dTot T u hu.1 (hT.state 1 le_rfl).1.xc_zero hsm).1
    linarith [hΘ.core0, b.ell0_le, g.R₀_le, g.r₀_pos]
  have hrep : ∀ i : Fin 2, ∀ z ∈ S, T.vSt z.1 z.2 i =
      (derivWithin T.pl.ψ (Icc 0 T₂) z.1 * (g.r₀ + (T.xc z.1) 1) * Φ z.2) *
        (perpGrad (ReducedSystem.steerH η g.R₀) (z.2 - T.xc z.1)) i := by
    intro i z hz
    obtain ⟨hz1, -⟩ := Set.mem_prod.mp hz
    rw [(hst z.1 hz1).1, ReducedSystem.vSt_eq_smul_perpGrad g η Hs Hz Φ hΦ T.xc T.pl.ψ z.1
        (hxcnear z.1 hz1)
        z.2, PiLp.smul_apply,
      smul_eq_mul, hψeq z.1 ⟨hz1.1, lt_of_le_of_lt hz1.2 ht₁₂⟩]
    rfl
  have hmaps : MapsTo (fun z : ℝ × R2 ↦ z.1) S (Icc 0 t₁) := fun z hz ↦ (Set.mem_prod.mp hz).1
  have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ derivWithin T.pl.ψ (Icc 0 T₂) z.1) S :=
    (hψ'.mono (Icc_subset_Icc le_rfl ht₁₂.le)).comp contDiffOn_fst hmaps
  have hxcz : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.xc z.1) S := hxc.comp contDiffOn_fst hmaps
  have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g.r₀ + (T.xc z.1) 1) S :=
    contDiffOn_const.add ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp_contDiffOn hxcz)
  have h3 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Φ z.2) S := hΦs.comp_contDiffOn contDiffOn_snd
  have h4 : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      (perpGrad (ReducedSystem.steerH η g.R₀) (z.2 - T.xc z.1)) i) S :=
    fun i ↦ (hq i).1.comp_contDiffOn (contDiffOn_snd.sub hxcz)
  have hv : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.vSt z.1 z.2 i) S :=
    fun i ↦ (((h1.mul h2).mul h3).mul (h4 i)).congr (hrep i)
  refine ⟨?_, hv⟩
  have hcurl : ∀ z ∈ S, T.omSt z.1 z.2 = pd 0 (fun y ↦ T.vSt z.1 y 1) z.2 -
      pd 1 (fun y ↦ T.vSt z.1 y 0) z.2 := by
    intro z hz
    obtain ⟨hz1, -⟩ := Set.mem_prod.mp hz
    rw [(hst z.1 hz1).2.1, ← (hst z.1 hz1).1]
    rfl
  have hp0 := ReducedSystem.steer_timeRows_s_pot_9_aux_pd
      (fun z : ℝ × R2 ↦ T.vSt z.1 z.2 1) (hv 1) 0
  have hp1 := ReducedSystem.steer_timeRows_s_pot_9_aux_pd
      (fun z : ℝ × R2 ↦ T.vSt z.1 z.2 0) (hv 0) 1
  exact (hp0.sub hp1).congr hcurl

/-- Rows of a product with one factor split into a leading and a growing part. -/
private theorem timeReg_bgTimeData_ring_s_cyl_7_aux_mulSplit {F G0 G1 L Λ₁ : ℝ}
    {n : ℕ} {f g : ℝ → ℝ}
    {a b : ℝ} (hab : a < b)
    (hF0 : 0 ≤ F) (hG1 : 0 ≤ G1) (hL : 1 ≤ L) (hΛ : 0 ≤ Λ₁)
    (hf : ContDiffOn ℝ n f (Icc a b)) (hg : ContDiffOn ℝ n g (Icc a b))
    (hF : ∀ i ≤ n, ∀ x ∈ Icc a b, |iteratedDerivWithin i f (Icc a b) x| ≤ F * L ^ i)
    (hG0 : ∀ x ∈ Icc a b, |g x| ≤ G0)
    (hG : ∀ c, 1 ≤ c → c ≤ n → ∀ x ∈ Icc a b, |iteratedDerivWithin c g (Icc a b) x| ≤
      G1 * Λ₁ * L ^ (c - 1)) :
    ∀ m, 1 ≤ m → m ≤ n → ∀ x ∈ Icc a b,
      |iteratedDerivWithin m (fun x ↦ f x * g x) (Icc a b) x| ≤
          F * G0 * L ^ m + 2 ^ m * F * G1 * Λ₁ * L ^ (m - 1) := by
  intro m hm1 hm x hx
  have hU := uniqueDiffOn_Icc hab
  have h := norm_iteratedFDerivWithin_mul_le (hf.of_le (by exact_mod_cast hm))
      (hg.of_le (by exact_mod_cast hm)) hU hx
    (n := m) le_rfl
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, Real.norm_eq_abs] at h
  refine h.trans ?_
  rw [Finset.sum_range_succ]
  have htop : (m.choose m : ℝ) * ‖iteratedFDerivWithin ℝ m f (Icc a b) x‖ * ‖iteratedFDerivWithin ℝ
      (m - m) g (Icc a b) x‖
      ≤ F * G0 * L ^ m := by
    rw [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
        norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
      norm_iteratedFDerivWithin_zero, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |iteratedDerivWithin m f (Icc a b) x| * |g x| ≤ (F * L ^ m) * G0 :=
          mul_le_mul (hF m hm x hx) (hG0 x hx) (abs_nonneg _) (by positivity)
      _ = F * G0 * L ^ m := by ring
  have hlow : ∑ i ∈ Finset.range m, (m.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f (Icc a b) x‖ *
      ‖iteratedFDerivWithin ℝ (m - i) g (Icc a b) x‖ ≤ 2 ^ m * F * G1 * Λ₁ * L ^ (m - 1) := by
    calc ∑ i ∈ Finset.range m, (m.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i f (Icc a b) x‖ *
          ‖iteratedFDerivWithin ℝ (m - i) g (Icc a b) x‖
        ≤ ∑ i ∈ Finset.range m, (m.choose i : ℝ) * (F * G1 * Λ₁ * L ^ (m - 1)) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi' : i < m := Finset.mem_range.1 hi
          rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
              norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
            Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have e1 := hF i (hi'.le.trans hm) x hx
          have e2 := hG (m - i) (by omega) (by omega) x hx
          have hpow : L ^ i * L ^ (m - i - 1) = L ^ (m - 1) := by rw [← pow_add]; congr 1; omega
          calc |iteratedDerivWithin i f (Icc a b) x| * |iteratedDerivWithin (m - i) g (Icc a b) x|
              ≤ (F * L ^ i) * (G1 * Λ₁ * L ^ (m - i - 1)) :=
                mul_le_mul e1 e2 (abs_nonneg _) (by positivity)
            _ = F * G1 * Λ₁ * (L ^ i * L ^ (m - i - 1)) := by ring
            _ = F * G1 * Λ₁ * L ^ (m - 1) := by rw [hpow]
      _ = (∑ i ∈ Finset.range m, (m.choose i : ℝ)) * (F * G1 * Λ₁ * L ^ (m - 1)) :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ 2 ^ m * (F * G1 * Λ₁ * L ^ (m - 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have h2 : ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) = 2 ^ m := by
            exact_mod_cast Nat.sum_range_choose m
          have hmono : ∑ i ∈ Finset.range m, (m.choose i : ℝ) ≤ ∑ i ∈ Finset.range (m + 1),
              (m.choose i : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ m))
              (fun i _ _ ↦ Nat.cast_nonneg _)
          linarith
      _ = 2 ^ m * F * G1 * Λ₁ * L ^ (m - 1) := by ring
  linarith

/-- Rows of the node drift rate `ẋ_r / (r₀ + x_r)`. -/
private theorem timeReg_bgTimeData_ring_s_cyl_7_aux_nodeLinCore (r₀ : ℝ) (hr₀ : 0 < r₀) (Cx : ℝ)
    (hCx : 0 ≤ Cx) (n : ℕ) :
    ∃ Cμ Cκ : ℝ, 0 ≤ Cμ ∧ 0 ≤ Cκ ∧ ∀ (Cθ : ℝ), 0 ≤ Cθ → ∀ (V1 : ℝ), 0 ≤ V1 →
    ∀ (L Λ₁ : ℝ), 1 ≤ Λ₁ → Λ₁ ≤ L →
      ∀ (a b : ℝ), a < b → ∀ (x1 θc : ℝ → ℝ),
      ContDiffOn ℝ ∞ x1 (Icc a b) → ContDiffOn ℝ ∞ θc (Icc a b) →
      (∀ t ∈ Icc a b, r₀ / 2 ≤ r₀ + x1 t) → (∀ t ∈ Icc a b, |x1 t| ≤ r₀) →
      (∀ t ∈ Icc a b, |iteratedDerivWithin 1 x1 (Icc a b) t| ≤ V1) →
      (∀ i ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin (i + 1) x1 (Icc a b) t| ≤ Cx * Λ₁ ^ i) →
      (∀ i ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin i θc (Icc a b) t| ≤ Cθ * L ^ i) →
      ContDiffOn ℝ ∞ (fun t ↦ derivWithin x1 (Icc a b) t / (r₀ + x1 t)) (Icc a b) ∧
      (∀ t ∈ Icc a b, |derivWithin x1 (Icc a b) t / (r₀ + x1 t)| ≤ 2 / r₀ * V1) ∧
      (∀ i ≤ n, ∀ t ∈ Icc a b,
        |iteratedDerivWithin i (fun t ↦ derivWithin x1 (Icc a b) t / (r₀ + x1 t)) (Icc a b) t| ≤
            Cμ * Λ₁ ^ i) ∧
      ContDiffOn ℝ ∞ (fun t ↦ 2 * θc t / (r₀ + x1 t) ^ 3) (Icc a b) ∧
      (∀ t ∈ Icc a b, |2 * θc t / (r₀ + x1 t) ^ 3| ≤ 16 / r₀ ^ 3 * Cθ) ∧
      (∀ i, 1 ≤ i → i ≤ n → ∀ t ∈ Icc a b,
            |iteratedDerivWithin i (fun t ↦ 2 * θc t / (r₀ + x1 t) ^ 3) (Icc a b) t| ≤
        16 / r₀ ^ 3 * Cθ * L ^ i + Cκ * Cθ * Λ₁ * L ^ (i - 1)) := by
  obtain ⟨R, hR0, hR⟩ := SolutionConstruction.fan_weight_inv 1 (max (2 * r₀) Cx) (r₀ / 2)
      (by positivity) n
  refine ⟨2 ^ n * 1 * Cx * R, 2 ^ n * 2 * (2 ^ n * 1 * R * (2 ^ n * 1 * R * R)),
      by positivity, by positivity, ?_⟩
  intro Cθ hCθ V1 hV1 L Λ₁ hΛ hΛL a b hab x1 θc hx1 hθc hfloor hsize hv1 hx hθ
  have hU := uniqueDiffOn_Icc hab
  have hL : 1 ≤ L := hΛ.trans hΛL
  set W : ℕ → ℝ := fun i ↦ Λ₁ ^ i with hWdef
  set WL : ℕ → ℝ := fun i ↦ L ^ i
  have hW : Kit.Weight.SubMult 1 W :=
    ⟨fun i ↦ by positivity, fun m k ↦ by rw [hWdef]; simp [pow_add]⟩
  have hW0 : 1 ≤ W 0 := by simp [hWdef]
  set q : ℝ → ℝ := fun t ↦ r₀ + x1 t with hq
  have hqs : ContDiffOn ℝ ∞ q (Icc a b) := contDiffOn_const.add hx1
  have hqδ : ∀ t ∈ Icc a b, r₀ / 2 ≤ |q t| := fun t ht ↦ (hfloor t ht).trans (le_abs_self _)
  have hq0 : ∀ t ∈ Icc a b, q t ≠ 0 := fun t ht ↦ by grind
  have hqB : Kit.Weight.Bdd (max (2 * r₀) Cx) W n q (Icc a b) := by
    intro m hm t ht
    rcases m with _ | m
    · rw [iteratedDerivWithin_zero]
      change |r₀ + x1 t| ≤ max (2 * r₀) Cx * Λ₁ ^ 0
      rw [pow_zero, mul_one]
      have := hsize t ht
      exact (abs_add_le _ _).trans (by rw [abs_of_pos hr₀]; linarith [le_max_left (2 * r₀) Cx])
    · rw [hq, iteratedDerivWithin_const_add (Nat.succ_pos m)]
      calc |iteratedDerivWithin (m + 1) x1 (Icc a b) t| ≤ Cx * Λ₁ ^ m := hx m (by omega) t ht
        _ ≤ max (2 * r₀) Cx * Λ₁ ^ (m + 1) := by
          have h1 : Λ₁ ^ m ≤ Λ₁ ^ (m + 1) := pow_le_pow_right₀ hΛ (Nat.le_succ m)
          exact mul_le_mul (le_max_right _ _) h1 (by positivity)
              (le_trans (by positivity) (le_max_left _ _))
  have hqinv : Kit.Weight.Bdd R W n (fun t ↦ (q t)⁻¹) (Icc a b) := hR W hW hW0 a b hab q hqs hqδ hqB
  have hqinvs : ContDiffOn ℝ ∞ (fun t ↦ (q t)⁻¹) (Icc a b) := hqs.inv hq0
  set p : ℝ → ℝ := fun t ↦ derivWithin x1 (Icc a b) t with hp
  have hps : ContDiffOn ℝ ∞ p (Icc a b) := hx1.derivWithin hU (by simp)
  have hpB : Kit.Weight.Bdd Cx W n p (Icc a b) := by
    intro m hm t ht
    rw [hp, ← iteratedDerivWithin_succ']
    exact hx m hm t ht
  have hμB := Kit.Weight.Bdd.mul hab hW (hps.of_le (by exact_mod_cast le_top))
      (hqinvs.of_le (by exact_mod_cast le_top)) hpB hqinv
  have hμs : ContDiffOn ℝ ∞ (fun t ↦ p t * (q t)⁻¹) (Icc a b) := hps.mul hqinvs
  have eμ : (fun t ↦ derivWithin x1 (Icc a b) t / (r₀ + x1 t)) = fun t ↦ p t * (q t)⁻¹ :=
    funext fun t ↦ div_eq_mul_inv _ _
  have hq_lo : ∀ t ∈ Icc a b, r₀ / 2 ≤ q t := hfloor
  have hinv_le : ∀ t ∈ Icc a b, |(q t)⁻¹| ≤ 2 / r₀ := fun t ht ↦ by
    have hqt : 0 < q t := lt_of_lt_of_le (by positivity) (hq_lo t ht)
    rw [abs_of_pos (inv_pos.mpr hqt), show 2 / r₀ = (r₀ / 2)⁻¹ by field_simp]
    exact inv_anti₀ (by positivity) (hq_lo t ht)
  have hμ0 : ∀ t ∈ Icc a b, |derivWithin x1 (Icc a b) t / (r₀ + x1 t)| ≤ 2 / r₀ * V1 := by
    intro t ht
    have hp0 : |p t| ≤ V1 := by rw [hp, ← iteratedDerivWithin_one]; exact hv1 t ht
    change |p t / q t| ≤ _
    rw [div_eq_mul_inv, abs_mul]
    calc |p t| * |(q t)⁻¹| ≤ V1 * (2 / r₀) := mul_le_mul hp0 (hinv_le t ht) (abs_nonneg _) hV1
      _ = 2 / r₀ * V1 := mul_comm _ _
  have hκ0 : ∀ t ∈ Icc a b, |2 * θc t / (r₀ + x1 t) ^ 3| ≤ 16 / r₀ ^ 3 * Cθ := by
    intro t ht
    have hθ0 : |θc t| ≤ Cθ := by
      have h := hθ 0 (Nat.zero_le _) t ht
      rw [iteratedDerivWithin_zero, pow_zero, mul_one] at h; exact h
    have hqt : 0 < q t := lt_of_lt_of_le (by positivity) (hq_lo t ht)
    change |2 * θc t / q t ^ 3| ≤ _
    rw [abs_div, abs_mul, abs_two, abs_of_pos (pow_pos hqt 3), div_le_iff₀ (pow_pos hqt 3)]
    have h3 : (r₀ / 2) ^ 3 ≤ q t ^ 3 := pow_le_pow_left₀ (by positivity) (hq_lo t ht) 3
    calc 2 * |θc t| ≤ 2 * Cθ := by linarith
      _ = 16 / r₀ ^ 3 * Cθ * (r₀ / 2) ^ 3 := by field_simp; ring
      _ ≤ 16 / r₀ ^ 3 * Cθ * q t ^ 3 := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hθs : ContDiffOn ℝ ∞ (fun t ↦ 2 * θc t) (Icc a b) := contDiffOn_const.mul hθc
  have hθrows : ∀ i ≤ n, ∀ t ∈ Icc a b, |iteratedDerivWithin i (fun t ↦ 2 * θc t) (Icc a b) t| ≤
      2 * Cθ * L ^ i := by
    intro i hi t ht
    rw [iteratedDerivWithin_const_mul ht hU (c := (2 : ℝ))
        ((hθc t ht).of_le (by exact_mod_cast le_top)), abs_mul,
      abs_two, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hθ i hi t ht) (by norm_num)
  have hq2 := Kit.Weight.Bdd.mul hab hW (hqinvs.of_le (by exact_mod_cast le_top))
      (hqinvs.of_le (by exact_mod_cast le_top))
    hqinv hqinv
  have hq2s : ContDiffOn ℝ ∞ (fun t ↦ (q t)⁻¹ * (q t)⁻¹) (Icc a b) := hqinvs.mul hqinvs
  have hq3 := Kit.Weight.Bdd.mul hab hW (hqinvs.of_le (by exact_mod_cast le_top))
      (hq2s.of_le (by exact_mod_cast le_top))
    hqinv hq2
  have hq3s : ContDiffOn ℝ ∞ (fun t ↦ (q t)⁻¹ * ((q t)⁻¹ * (q t)⁻¹)) (Icc a b) := hqinvs.mul hq2s
  have hh0 : ∀ t ∈ Icc a b, |(q t)⁻¹ * ((q t)⁻¹ * (q t)⁻¹)| ≤ 8 / r₀ ^ 3 := by
    intro t ht
    have h1 := hinv_le t ht
    have h0 : 0 ≤ |(q t)⁻¹| := abs_nonneg _
    rw [abs_mul, abs_mul]
    calc |(q t)⁻¹| * (|(q t)⁻¹| * |(q t)⁻¹|) ≤ (2 / r₀) * ((2 / r₀) * (2 / r₀)) :=
          mul_le_mul h1 (mul_le_mul h1 h1 h0 (by positivity)) (by positivity) (by positivity)
      _ = 8 / r₀ ^ 3 := by ring
  have hh1 : ∀ c, 1 ≤ c → c ≤ n → ∀ t ∈ Icc a b,
      |iteratedDerivWithin c (fun t ↦ (q t)⁻¹ * ((q t)⁻¹ * (q t)⁻¹)) (Icc a b) t| ≤
        (2 ^ n * 1 * R * (2 ^ n * 1 * R * R)) * Λ₁ * L ^ (c - 1) := by
    intro c hc1 hc t ht
    refine (hq3 c hc t ht).trans ?_
    change _ * Λ₁ ^ c ≤ _
    have e : Λ₁ ^ c = Λ₁ * Λ₁ ^ (c - 1) := by rw [← pow_succ']; congr 1; omega
    rw [e, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hΛL _) (by positivity)
  have hκrows := timeReg_bgTimeData_ring_s_cyl_7_aux_mulSplit (n := n) hab
      (by positivity : (0 : ℝ) ≤ 2 * Cθ) (by positivity) hL
    (by linarith) (hθs.of_le (by exact_mod_cast le_top))
      (hq3s.of_le (by exact_mod_cast le_top)) hθrows hh0 hh1
  have eκ : (fun t ↦ 2 * θc t / (r₀ + x1 t) ^ 3) = fun t ↦
      (2 * θc t) * ((q t)⁻¹ * ((q t)⁻¹ * (q t)⁻¹)) := by
    cas
  refine ⟨by rw [eμ]; exact hμs, hμ0, fun i hi t ht ↦ ?_, by rw [eκ]; exact hθs.mul hq3s, hκ0,
      fun i hi1 hi t ht ↦ ?_⟩
  · rw [eμ]; exact hμB i hi t ht
  · rw [eκ]
    refine (hκrows i hi1 hi t ht).trans ?_
    have h2 : (2 : ℝ) ^ i ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hi
    have hX : 0 ≤ 2 * Cθ * (2 ^ n * 1 * R * (2 ^ n * 1 * R * R)) * Λ₁ * L ^ (i - 1) := by positivity
    have e1 : 2 * Cθ * (8 / r₀ ^ 3) * L ^ i = 16 / r₀ ^ 3 * Cθ * L ^ i := by ring
    have e2 : 2 ^ n * (2 * Cθ) * (2 ^ n * 1 * R * (2 ^ n * 1 * R * R)) * Λ₁ * L ^ (i - 1) =
        2 ^ n * 2 * (2 ^ n * 1 * R * (2 ^ n * 1 * R * R)) * Cθ * Λ₁ * L ^ (i - 1) := by ring
    rw [← e1, ← e2]
    nlinarith [mul_le_mul_of_nonneg_right h2 hX]

/-- Rows of the node quantities of the background of layer `m`: drift rate, buoyancy and swirl at
the node. -/
theorem timeReg_bgTimeData_ring_s_cyl_7_aux_nodeLin (g : RingGeom) {κc : ℝ}
    {Pr : Profiles} (n : ℕ)
    (Cx : ℝ) (hCx : 0 ≤ Cx) :
    ∃ Cμ Cκ : ℝ, 0 ≤ Cμ ∧ 0 ≤ Cκ ∧ ∀ (T : Tower.TowerData g κc Pr) (m : ℕ) (t' : ℝ),
      0 ≤ T.pl.tIn m →
    T.pl.tIn m < t' →
      ∀ (V1 PΘ L Λ₁ : ℝ), 0 ≤ V1 → 0 ≤ PΘ → 1 ≤ Λ₁ → Λ₁ ≤ L →
      ContDiffOn ℝ ∞ (T.node m) (Icc (T.pl.tIn m) t') →
      (∀ t ∈ Icc (T.pl.tIn m) t', ‖iteratedDerivWithin 1 (T.node m) (Icc (T.pl.tIn m) t') t‖ ≤ V1) →
      (∀ i ≤ n, ∀ t ∈ Icc (T.pl.tIn m) t',
        ‖iteratedDerivWithin (i + 1) (T.node m) (Icc (T.pl.tIn m) t') t‖ ≤ Cx * Λ₁ ^ i) →
      (∀ t ∈ Icc (T.pl.tIn m) t', ‖T.node m t‖ ≤ g.r₀ / 2) →
      ContDiffOn ℝ ∞ (fun s ↦ (T.nbg m t').toBackground.Th s 0) (Icc (T.pl.tIn m) t') →
      (∀ i ≤ n, ∀ t ∈ Icc (T.pl.tIn m) t',
        |iteratedDerivWithin i (fun s ↦ (T.nbg m t').toBackground.Th s 0) (Icc (T.pl.tIn m) t') t| ≤
            PΘ * L ^ i) →
      ContDiffOn ℝ ∞ (T.nbg m t').mu (Icc (T.nbg m t').tIn (T.nbg m t').τ) ∧
      (∀ t ∈ Icc (T.nbg m t').tIn (T.nbg m t').τ, |(T.nbg m t').mu t| ≤ 2 / g.r₀ * V1) ∧
      (∀ i ≤ n, ∀ t ∈ Icc (T.nbg m t').tIn (T.nbg m t').τ,
        |iteratedDerivWithin i (T.nbg m t').mu (Icc (T.nbg m t').tIn (T.nbg m t').τ) t| ≤
            Cμ * Λ₁ ^ i) ∧
      ContDiffOn ℝ ∞ (T.nbg m t').kappaC (Icc (T.nbg m t').tIn (T.nbg m t').τ) ∧
      (∀ t ∈ Icc (T.nbg m t').tIn (T.nbg m t').τ, |(T.nbg m t').kappaC t| ≤ 16 / g.r₀ ^ 3 * PΘ) ∧
      (∀ i, 1 ≤ i → i ≤ n → ∀ t ∈ Icc (T.nbg m t').tIn (T.nbg m t').τ,
        |iteratedDerivWithin i (T.nbg m t').kappaC (Icc (T.nbg m t').tIn (T.nbg m t').τ) t| ≤
          16 / g.r₀ ^ 3 * PΘ * L ^ i + Cκ * PΘ * Λ₁ * L ^ (i - 1)) ∧
      ContDiffOn ℝ ∞ (T.nbg m t').xc (Icc (T.nbg m t').tIn (T.nbg m t').τ) ∧
      (∀ t ∈ Icc (T.nbg m t').tIn (T.nbg m t').τ,
        ‖iteratedDerivWithin 1 (T.nbg m t').xc (Icc (T.nbg m t').tIn (T.nbg m t').τ) t‖ ≤ V1) ∧
      (∀ i ≤ n, ∀ t ∈ Icc (T.nbg m t').tIn (T.nbg m t').τ,
        ‖iteratedDerivWithin (i + 1) (T.nbg m t').xc (Icc (T.nbg m t').tIn (T.nbg m t').τ) t‖ ≤
            Cx * Λ₁ ^ i) := by
  obtain ⟨Cμ, Cκ, hCμ0, hCκ0, hC⟩ :=
    timeReg_bgTimeData_ring_s_cyl_7_aux_nodeLinCore g.r₀ g.r₀_pos Cx hCx n
  refine ⟨Cμ, Cκ, hCμ0, hCκ0, ?_⟩
  intro T m t' h0 hlt V1 Cθ L Λ₁ hV1 hCθ hΛ hΛL hxs hv1 hx hsz hθs hθ
  set a := T.pl.tIn m
  change ContDiffOn ℝ ∞ (T.nbg m t').mu (Icc a t') ∧
    (∀ t ∈ Icc a t', |(T.nbg m t').mu t| ≤ 2 / g.r₀ * V1) ∧
    (∀ i ≤ n, ∀ t ∈ Icc a t', |iteratedDerivWithin i (T.nbg m t').mu (Icc a t') t| ≤ Cμ * Λ₁ ^ i) ∧
    ContDiffOn ℝ ∞ (T.nbg m t').kappaC (Icc a t') ∧
    (∀ t ∈ Icc a t', |(T.nbg m t').kappaC t| ≤ 16 / g.r₀ ^ 3 * Cθ) ∧
    (∀ i, 1 ≤ i → i ≤ n → ∀ t ∈ Icc a t', |iteratedDerivWithin i (T.nbg m t').kappaC (Icc a t') t| ≤
      16 / g.r₀ ^ 3 * Cθ * L ^ i + Cκ * Cθ * Λ₁ * L ^ (i - 1)) ∧
    ContDiffOn ℝ ∞ (T.nbg m t').xc (Icc a t') ∧
    (∀ t ∈ Icc a t', ‖iteratedDerivWithin 1 (T.nbg m t').xc (Icc a t') t‖ ≤ V1) ∧
    (∀ i ≤ n, ∀ t ∈ Icc a t',
      ‖iteratedDerivWithin (i + 1) (T.nbg m t').xc (Icc a t') t‖ ≤ Cx * Λ₁ ^ i)
  have hvel := timeReg_bgTimeData_ring_s_pot_7_aux_nbgVel T m t' h0 hlt hxs
  have hXera : EqOn (T.nbg m t').xc (T.node m) (Icc a t') := fun t ht ↦ (hvel t ht).1
  set x1 : ℝ → ℝ := fun t ↦ (T.node m t) 1 with hx1
  have hx1s : ContDiffOn ℝ ∞ x1 (Icc a t') := fun t ht ↦
    ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.contDiffAt).comp_contDiffWithinAt t
      (hxs t ht)
  have hcoord := fun (k : ℕ) (t : ℝ) (ht : t ∈ Icc a t') ↦
      Layer.duhamelNodeVec_rows_aux_coord hlt _ hxs (1 : Fin 2) k ht
  have hx1r : ∀ i ≤ n, ∀ t ∈ Icc a t', |iteratedDerivWithin (i + 1) x1 (Icc a t') t| ≤
      Cx * Λ₁ ^ i := by
    intro i hi t ht
    rw [hx1, hcoord (i + 1) t ht]
    have h1 := PiLp.norm_apply_le (iteratedDerivWithin (i + 1) (T.node m) (Icc a t') t) 1
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (hx i hi t ht)
  have hx1abs : ∀ t ∈ Icc a t', |x1 t| ≤ g.r₀ / 2 := fun t ht ↦
    le_trans (by have := PiLp.norm_apply_le (T.node m t) 1; rwa [Real.norm_eq_abs] at this)
      (hsz t ht)
  have hfloor : ∀ t ∈ Icc a t', g.r₀ / 2 ≤ g.r₀ + x1 t := fun t ht ↦ by
    have := (abs_le.mp (hx1abs t ht)).1; linarith
  have hsize : ∀ t ∈ Icc a t', |x1 t| ≤ g.r₀ :=
    fun t ht ↦ (hx1abs t ht).trans (by linarith [g.r₀_pos])
  have hx1v : ∀ t ∈ Icc a t', |iteratedDerivWithin 1 x1 (Icc a t') t| ≤ V1 := by
    intro t ht
    rw [hx1, hcoord 1 t ht]
    have h1 := PiLp.norm_apply_le (iteratedDerivWithin 1 (T.node m) (Icc a t') t) 1
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (hv1 t ht)
  obtain ⟨hμs, hμ0, hμ, hκs, hκ0, hκ⟩ :=
    hC Cθ hCθ V1 hV1 L Λ₁ hΛ hΛL a t' hlt x1 (fun s ↦ (T.nbg m t').toBackground.Th s 0) hx1s
        hθs hfloor hsize
    hx1v hx1r hθ
  have hμeq : EqOn (T.nbg m t').mu (fun t ↦ derivWithin x1 (Icc a t') t / (g.r₀ + x1 t))
      (Icc a t') := by
    intro t ht
    change (nodeVel (T.nbg m t').xc t) 1 / g.rad ((T.nbg m t').xc t) =
        derivWithin x1 (Icc a t') t / (g.r₀ + x1 t)
    unfold nodeVel
    have hd1 : derivWithin x1 (Icc a t') t = (derivWithin (T.node m) (Icc a t') t) 1 := by
      rw [← iteratedDerivWithin_one, hx1, hcoord 1 t ht, iteratedDerivWithin_one]
    rw [(hvel t ht).2, (hvel t ht).1, hd1]
    rfl
  have hκeq : EqOn (T.nbg m t').kappaC (fun t ↦
      2 * (T.nbg m t').toBackground.Th t 0 / (g.r₀ + x1 t) ^ 3) (Icc a t') := by
    intro t ht
    change 2 * (T.nbg m t').toBackground.Th t 0 / (g.rad ((T.nbg m t').xc t)) ^ 3 = _
    rw [(hvel t ht).1]
    rfl
  refine ⟨hμs.congr hμeq, fun t ht ↦ ?_, fun i hi t ht ↦ ?_, hκs.congr hκeq, fun t ht ↦
      ?_, fun i hi1 hi t ht ↦ ?_,
    hxs.congr hXera, fun t ht ↦ ?_, fun i hi t ht ↦ ?_⟩
  · rw [hμeq ht]; exact hμ0 t ht
  · rw [iteratedDerivWithin_congr hμeq ht]; exact hμ i hi t ht
  · rw [hκeq ht]; exact hκ0 t ht
  · rw [iteratedDerivWithin_congr hκeq ht]; exact hκ i hi1 hi t ht
  · rw [iteratedDerivWithin_congr hXera ht]; exact hv1 t ht
  · rw [iteratedDerivWithin_congr hXera ht]; exact hx i hi t ht

set_option maxHeartbeats 1000000 in
-- 414267 heartbeats: 39 `linarith`, 36 `omega`, 11 `positivity`; 714-line proof, 63-line statement
/-- The background seen by layer `m` has the time data `BgTimeDataRing` with a rate `L` at least the
regularity rate and at most `K₀ envU`, when the older layers have their time rows. -/
theorem timeReg_bgTimeData_ring (NStar Cr Cg : ℝ → ℝ)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (n : ℕ)
    (Ψ X : ℕ → ℝ) (hΨ1 : ∀ i, 1 ≤ Ψ i) (hX0 : ∀ i, 0 ≤ X i)
    (hbase : ∀ j' ≤ n, ∀ k : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.θL 0 τ y else 0) t) ≤
        ENNReal.ofReal (CbaseRT Pr g b κc T Ψ X j' k) ∧
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.omL 0 τ y else 0) t) ≤
        ENNReal.ofReal (CbaseRT Pr g b κc T Ψ X j' k) ∧
      ∀ i : Fin 2, Analysis.cnormOn (Layer.halfPlaneN g (T.xc t) ∩
        Ring3D.halfPlane (3 * g.r₀ / 4)) k
        (SolutionConstruction.Designed.dtj j' (fun τ y ↦
          if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y i else 0) t) ≤
          ENNReal.ofReal (CbaseRT Pr g b κc T Ψ X j' k))
    (hsteer : ∀ j' ≤ n, ∀ k : ℕ, ∀ t ∈ Ico 0 T.pl.Tstar,
      cnorm k (SolutionConstruction.Designed.dtj j' T.omSt t) ≤
        ENNReal.ofReal (EsteerKinR g b η Ψ X j' k) ∧
      ∀ i : Fin 2, cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦ T.vSt τ y i) t) ≤
        ENNReal.ofReal (EsteerKinR g b η Ψ X j' k))
    (hxcRows : ∀ j' ≤ n + 1, ∀ t ∈ Ico 0 T.pl.Tstar, ‖iteratedDerivWithin j' T.xc (Ici 0) t‖ ≤ X j')
    (hnode : ∀ j' ≤ n + 1, ∃ C : ℝ, ∀ t ∈ Ico 0 T.pl.Tstar, ∀ m : ℕ, 1 ≤ m → T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin j' (T.node m) (Ici (T.pl.tIn m)) t‖ ≤ C)
    (Kn : ℝ) (hKn : 1 ≤ Kn)
    (hnodeRel : ∀ m, 1 ≤ m → ∀ j', 1 ≤ j' → j' ≤ n + 1 → j' ≤ Tower.m0β (T.pl.P m).β + 2 →
      ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      (T.pl.t m ≤ t → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * Snd Cg T n m) * (Kn * Rnd Cg T n m) ^ (j' - 1)) ∧
      (t < T.pl.t m → ‖iteratedDerivWithin j' (T.nodeRel m) (Ici (T.pl.tIn m)) t‖ ≤
        (Kn * SndGrow Cg T n m) * (Kn * RndGrow Cg T n m) ^ (j' - 1)))
    (m₁ : ℕ)
    (hsupp : ∀ m, m₁ ≤ m → 1 ≤ m → ∀ s ≤ n,
      Real.log (T.pl.N m) ^ EbudRT b η T n (T.pl.P m).β *
        (Kn * SndGrow Cg T n m * T.pl.N m ^ (3 / 4 * (T.pl.P m).β * n) * T.pl.N (m - 1)) *
          (2 * Kn * (T.pl.psi0 (m + 1) * T.pl.sigmaFlat m)) ^ s ≤ 1)
    (hSndle : ∀ m, 1 ≤ m → Snd Cg T n m ≤ SndGrow Cg T n m)
    (hVel0 : ∀ t ∈ Ico 0 T.pl.Tstar, ∀ m : ℕ, 1 ≤ m → T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin 1 (T.node m) (Ici (T.pl.tIn m)) t‖ ≤ T.pl.N (m - 1))
    (hprof : ∀ m, 1 ≤ m → CprofR Pr g b T.pl.base.N0 (fun j' k ↦ CsteerKinR g η j' k) (T.pl.P m).β ^
      3 ≤ Real.log (T.pl.N m)) :
    ∃ K' : ℝ, ∀ (m : ℕ), 1 ≤ m → n + 1 ≤ Tower.m0β (T.pl.P m).β + 2 → ∀ (K₀ : ℝ), 1 ≤ K₀ →
      (∀ l, 1 ≤ l → l < m → ∃ L Ls Ls' Lv Lv' : ℝ, SolutionConstruction.Reg.rate T.pl Cg l ≤ L ∧
        L ≤ K₀ * envU Cg T n l ∧
        LayerTimeRowsRing Cr Cg K hK χ₀ hχ T n l L Ls Ls' Lv Lv') →
      ∃ L : ℝ, SolutionConstruction.Reg.rate T.pl Cg m ≤ L ∧
        L ≤ (1 / 2) * max K₀ K' * ((1 + JunkRatioR Cr K hK χ₀ hχ T n m) * envU Cg T n m) ∧
        ∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
          ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
            T.IsKinOnRing m t' R →
            Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
            Layer.AmpBound (T.pl.P m) R →
            Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ →
            T.pl.N (m - 1) ≤ K₄.P → Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ n L := by
  classical
  set Fsupp : ℕ → ℕ → ℝ := fun m' s' ↦ Real.log (T.pl.N m') ^ EbudRT b η T n (T.pl.P m').β *
      (Kn * (SndGrow Cg T n m' * T.pl.N m' ^ (3 / 4 * (T.pl.P m').β * n)) * T.pl.N (m' - 1)) *
        (2 * Kn * (T.pl.psi0 (m' + 1) * T.pl.sigmaFlat m')) ^ s' with hFdef
  have hsuppF : ∀ m, m₁ ≤ m → 1 ≤ m → ∀ s ≤ n, Fsupp m s ≤ 1 := by grind
  set Θ : ℝ := 1 + ∑ m' ∈ Finset.range m₁, ∑ s' ∈ Finset.range (n + 1), |Fsupp m' s'| with hΘdef
  have hΘsum0 : 0 ≤ ∑ m' ∈ Finset.range m₁, ∑ s' ∈ Finset.range (n + 1), |Fsupp m' s'| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hΘ1 : 1 ≤ Θ := by rw [hΘdef]; linarith
  have hsuppΘ : ∀ m, 1 ≤ m → ∀ s ≤ n, Fsupp m s ≤ Θ := by
    intro m hm s hs
    by_cases hm₁ : m₁ ≤ m
    · exact (hsuppF m hm₁ hm s hs).trans hΘ1
    · have h1 : |Fsupp m s| ≤ ∑ s' ∈ Finset.range (n + 1), |Fsupp m s'| :=
        Finset.single_le_sum (f := fun s' ↦ |Fsupp m s'|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_range.2 (by omega))
      have h2 : ∑ s' ∈ Finset.range (n + 1), |Fsupp m s'| ≤ ∑ m' ∈ Finset.range m₁,
          ∑ s' ∈ Finset.range (n + 1), |Fsupp m' s'| :=
        Finset.single_le_sum (f := fun m' ↦ ∑ s' ∈ Finset.range (n + 1), |Fsupp m' s'|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_range.2 (by omega))
      have h3 := le_abs_self (Fsupp m s)
      rw [hΘdef]; linarith
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hCg0 : ∀ β : ℝ, 0 < β → 0 ≤ Cg β := fun β hβ ↦ (hCg β hβ).le
  have hNg : ∀ l, 1 ≤ l → Real.log (T.pl.N l) ^ Cg (T.pl.P l).β ≤
      T.pl.N l ^ ((T.pl.P l).β / 4) := by
    intro l hl
    have hNl : T.pl.N l = (T.pl.P l).N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
    have h := (SolutionConstruction.nthrReg_spec Pr Cg (T.pl.P l).β (T.pl.N l) (T.pl.P l).β_pos
      ((hNreg _ (T.pl.P l).β_pos).trans (hT.thresholds l hl))).2
    exact h
  obtain ⟨hlog100, _, hN1all, hlogmono, -, _⟩ :=
    junkRatio_eventually_ring_aux_ladder NStar Cr Cg T hT
  set Xb : ℝ := ∑ j' ∈ Finset.range (n + 2), X j'
  have hXb0 : 0 ≤ Xb := Finset.sum_nonneg fun j _ ↦ hX0 j
  have hXle : ∀ j' ≤ n + 1, X j' ≤ Xb := fun j' hj' ↦
    Finset.single_le_sum (f := X) (fun j _ ↦ hX0 j) (Finset.mem_range.2 (by omega))
  have hnode' : ∀ j', ∃ C : ℝ, 0 ≤ C ∧
      (j' ≤ n + 1 → ∀ t ∈ Ico 0 T.pl.Tstar, ∀ m : ℕ, 1 ≤ m → T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin j' (T.node m) (Ici (T.pl.tIn m)) t‖ ≤ C) := by
    intro j'
    by_cases hj : j' ≤ n + 1
    · obtain ⟨C, hC⟩ := hnode j' hj
      exact ⟨max C 0, le_max_right _ _, fun _ t ht m hm1 hm ↦
          (hC t ht m hm1 hm).trans (le_max_left _ _)⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h hj⟩
  choose Cnd hCnd0 hCnd using hnode'
  set Dn : ℝ := 2 * ∑ q ∈ Finset.range (n + 2), (Cnd q + X q) with hDndef
  have hDn0 : 0 ≤ Dn := by rw [hDndef]; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun q _ ↦
      add_nonneg (hCnd0 q) (hX0 q))
  have hDnle : ∀ q ≤ n + 1, 2 * (Cnd q + X q) ≤ Dn := by
    intro q hq; rw [hDndef]
    have := Finset.single_le_sum (f := fun q ↦ Cnd q + X q) (fun q _ ↦ add_nonneg (hCnd0 q) (hX0 q))
        (Finset.mem_range.2 (by omega : q < n + 2))
    linarith
  obtain ⟨Cμ, Cκ, hCμ0, hCκ0, hnodeLin⟩ := timeReg_bgTimeData_ring_s_cyl_7_aux_nodeLin g (κc := κc)
      (Pr := Pr) n (Xb + Θ) (by linarith)
  set PB : ℝ := ∑ j' ∈ Finset.range (n + 1),
      (PbaseR T.pl.base.N0 T.pl.base.A0 T.pl.base.Theta0 κc T.pl.Tstar Ψ j' *
      (supUpTo X j' 0 + 1) ^ j' +
        (2 * (Ψ (j' + 1) * (1 + Ψ (j' + 1)) * (1 + X (j' + 1)) ^ (j' + 1)) + 4)) with hPBdef
  have hPB0 : 0 ≤ PB := by
    refine Finset.sum_nonneg fun j _ ↦
        add_nonneg (mul_nonneg (PbaseR_nonneg _ _ _ _ _ _ _) (pow_nonneg ?_ _)) ?_
    · have := le_supUpTo X j 0; linarith
    · have h1 : 0 ≤ Ψ (j + 1) := le_trans zero_le_one (hΨ1 _); have h2 := hX0 (j + 1); positivity
  set cX : ℝ := 1 + Cμ + 4 * Cκ + (Xb + Θ) + PB with hcX
  have hcX1 : 1 ≤ cX := by rw [hcX]; linarith
  have hcXμ : Cμ ≤ cX := by rw [hcX]; linarith
  have hcXκ : 4 * Cκ ≤ cX := by rw [hcX]; linarith
  have hcXb : Xb + Θ ≤ cX := by rw [hcX]; linarith
  have hcXPB : PB ≤ cX := by rw [hcX]; linarith
  obtain ⟨K', hK'1, _, hK'cX, _, hA⟩ :=
    timeReg_bgTimeData_ring_s_tr_1_aux_A2iiiD K hK χ₀ hχ NStar Cr Cg T hT n hCg0 hCrle hNg Kn Xb cX
        Dn Θ hKn hXb0 hcX1 hDn0 hΘ1
  refine ⟨K', fun m hm hcap K₀ hK₀ holder ↦ ?_⟩
  have hch : ∀ l, ∃ L : ℝ, (1 ≤ l → l < m → SolutionConstruction.Reg.rate T.pl Cg l ≤ L ∧
      L ≤ K₀ * envU Cg T n l ∧
      ∃ Ls Ls' Lv Lv', LayerTimeRowsRing Cr Cg K hK χ₀ hχ T n l L Ls Ls' Lv Lv') := by
    intro l
    by_cases h : 1 ≤ l ∧ l < m
    · obtain ⟨L, Ls, Ls', Lv, Lv', h1, h2, h3⟩ := holder l h.1 h.2
      exact ⟨L, fun _ _ ↦ ⟨h1, h2, Ls, Ls', Lv, Lv', h3⟩⟩
    · exact ⟨0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose Lf hLf using hch
  set L : ℝ := 1 / 2 * max K₀ K' * ((1 + JunkRatioR Cr K hK χ₀ hχ T n m) * envU Cg T n m) with hL
  have ht0 : T.pl.t 0 = 0 := hSF.t_zero
  have hmono : StrictMono T.pl.t := hSF.t_strictMono
  have hNm : T.pl.N m = (T.pl.P m).N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
  have hβ : 0 < (T.pl.P m).β := (T.pl.P m).β_pos
  set Y : ℝ := Kn * (SndGrow Cg T n m * T.pl.N m ^ (3 / 4 * (T.pl.P m).β * n)) with hYdef
  set Λ : ℝ := Kn * Rnd Cg T n m with hΛdef
  have hKn0 : 0 ≤ Kn := le_trans zero_le_one hKn
  have hRnd1 : 1 ≤ Rnd Cg T n m := one_le_Rnd NStar Cr Cg T hT hCg n m hm
  have hΛ1 : 1 ≤ Λ := by rw [hΛdef]; nlinarith
  have henvU0 : 0 ≤ envU Cg T n m := by
    have h2 : 0 ≤ Real.log (T.pl.P m).N := by rw [← hNm]; exact Real.log_nonneg (hN1all m)
    unfold envU
    exact mul_nonneg (mul_nonneg
        (le_trans zero_le_one
          (by unfold Layer.Kreg; exact one_le_pow₀
               (by have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _; have : (0 : ℝ) ≤
                    (Layer.kmaxβ (T.pl.P m).β : ℝ) := Nat.cast_nonneg _; linarith)))
        (Real.rpow_nonneg (by rw [hNm]; exact h2) _))
        (pow_nonneg (le_trans zero_le_one (hN1all _)) 3)
  have hσ0 : 0 ≤ T.pl.sigmaFlat m := by unfold Tower.TowerData.sigmaFlat; exact Real.sqrt_nonneg _
  have hG0 : 0 ≤ T.gaugeL Cg m := by
    unfold Tower.TowerData.gaugeL Layer.LayerParams.gauge
    exact Real.rpow_nonneg (by rw [← hNm]; exact Real.log_nonneg (hN1all m)) _
  have hNm0 : 0 ≤ T.pl.N m := le_trans zero_le_one (hN1all m)
  have hRnd0 : 0 ≤ Rnd Cg T n m := by positivity
  have hSG0 : 0 ≤ SndGrow Cg T n m := by
    unfold SndGrow
    exact mul_nonneg (mul_nonneg hRnd0 (Real.rpow_nonneg hNm0 _)) (pow_nonneg hG0 2)
  have hNpow1 : 1 ≤ T.pl.N m ^ (3 / 4 * (T.pl.P m).β * n) :=
    Real.one_le_rpow (hN1all m) (by have := hβ.le; positivity)
  have hSnd0 : 0 ≤ SndGrow Cg T n m * T.pl.N m ^ (3 / 4 * (T.pl.P m).β * n) :=
    mul_nonneg hSG0 (le_trans zero_le_one hNpow1)
  have hSndle' : Snd Cg T n m ≤ SndGrow Cg T n m * T.pl.N m ^ (3 / 4 * (T.pl.P m).β * n) :=
    (hSndle m hm).trans (le_mul_of_one_le_right hSG0 hNpow1)
  have hY0 : 0 ≤ Y := mul_nonneg hKn0 hSnd0
  set C0 : ℕ → ℝ := fun k ↦ ∑ j' ∈ Finset.range (n + 1), CbaseRT Pr g b κc T Ψ X j' k with hC0def
  have hC0 : ∀ k, 0 ≤ C0 k := fun k ↦ Finset.sum_nonneg fun j _ ↦ CbaseRT_nonneg Pr g b κc T Ψ X j k
  have hC0le : ∀ j' ≤ n, ∀ k, CbaseRT Pr g b κc T Ψ X j' k ≤ C0 k := fun j' hj' k ↦
    Finset.single_le_sum (f := fun j ↦ CbaseRT Pr g b κc T Ψ X j k)
      (fun j _ ↦ CbaseRT_nonneg Pr g b κc T Ψ X j k) (Finset.mem_range.2 (by omega))
  set CSt : ℕ → ℝ := fun k ↦ ∑ j' ∈ Finset.range (n + 1), EsteerKinR g b η Ψ X j' k with hCStdef
  have hEst0 : ∀ j k, 0 ≤ EsteerKinR g b η Ψ X j k := by
    intro j k
    have h1 := timeReg_bgTimeData_ring_s_for_3_aux_CsteerKinR_nonneg g η j k
    have h2 : 0 ≤ Ψ (j + 1) := le_trans zero_le_one (hΨ1 _)
    have h3 : 0 ≤ CgamR g b (k + j + 2) := ENNReal.toReal_nonneg
    have h4 : 0 ≤ X (j + 1) := hX0 _
    unfold EsteerKinR; positivity
  have hCSt : ∀ k, 0 ≤ CSt k := fun k ↦ Finset.sum_nonneg fun j _ ↦ hEst0 j k
  have hCStle : ∀ j' ≤ n, ∀ k, EsteerKinR g b η Ψ X j' k ≤ CSt k := fun j' hj' k ↦
    Finset.single_le_sum (f := fun j ↦ EsteerKinR g b η Ψ X j k) (fun j _ ↦ hEst0 j k)
      (Finset.mem_range.2 (by omega))
  set CΓ : ℕ → ℝ := fun k ↦ CgamR g b k with hCΓdef
  have hCΓ0 : ∀ k, 0 ≤ CΓ k := fun k ↦ ENNReal.toReal_nonneg
  have hΓfin : ∀ k, Analysis.cnorm k b.GamBar < ⊤ := fun k ↦
    Analysis.cnorm_lt_top ((timeReg_layer_ampRows_ring_s_pot_12_aux_bg_gamBar_smooth b).of_le
      (by exact_mod_cast le_top))
      (timeReg_bgTimeData_ring_s_tr_1_aux_gamBar_supp b)
  have hCΓ : ∀ k ≤ ((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2)) + n + n,
      Analysis.cnorm k T.GamBar ≤ ENNReal.ofReal (CΓ k) := by
    intro k _
    rw [hT.base.GamBar_eq, ← cnorm_eq_cm24,
        cnorm_gamBar_eq g b k (by rw [cnorm_eq_cm24]; exact hΓfin k)]
  have hbase0 :
      ∀ j' ≤ n, ∀ k ≤ ((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2)) + n,
      ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.θL 0 τ y else 0) t) ≤
        ENNReal.ofReal (C0 k) ∧
      ∀ i : Fin 2, Analysis.cnormOn (Layer.halfPlaneN g (T.xc t) ∩
        Ring3D.halfPlane (3 * g.r₀ / 4)) k
        (SolutionConstruction.Designed.dtj j' (fun τ y ↦
          if T.pl.tIn 0 ≤ τ then T.pl.uL 0 τ y i else 0) t) ≤
          ENNReal.ofReal (C0 k) := by
    intro j' hj' k _ t ht
    obtain ⟨h1, -, h3⟩ := hbase j' hj' k t ht
    exact ⟨h1.trans (ENNReal.ofReal_le_ofReal (hC0le j' hj' k)), fun i ↦
        (h3 i).trans (ENNReal.ofReal_le_ofReal (hC0le j' hj' k))⟩
  have hsteer0 :
      ∀ j' ≤ n, ∀ k ≤ ((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2)) + n + n,
      ∀ t ∈ Ico 0 T.pl.Tstar, ∀ i : Fin 2,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦ T.vSt τ y i) t) ≤
        ENNReal.ofReal (CSt k) := by
    intro j' hj' k _ t ht i
    have h := ((hsteer j' hj' k t ht).2 i).trans (ENNReal.ofReal_le_ofReal (hCStle j' hj' k))
    rwa [cnorm_eq_cm24] at h
  have hLr0 : ∀ l, 1 ≤ l → l < m → 0 ≤ Lf l := by
    intro l hl hlm
    have h := (hLf l hl hlm).1
    refine le_trans ?_ h
    unfold SolutionConstruction.Reg.rate Tower.TowerData.gaugeJ
    exact add_nonneg (Real.rpow_nonneg (Real.log_nonneg (hN1all l)) _) (Real.sqrt_nonneg _)
  have hrec : ∀ l, ∃ Ls Ls' Lv Lv' : ℝ, 1 ≤ l → l < m →
      LayerTimeRowsRing Cr Cg K hK χ₀ hχ T n l (Lf l) Ls Ls' Lv Lv' := by
    intro l
    by_cases h : 1 ≤ l ∧ l < m
    · obtain ⟨Ls, Ls', Lv, Lv', hr⟩ := (hLf l h.1 h.2).2.2; exact ⟨Ls, Ls', Lv, Lv', fun _ _ ↦ hr⟩
    · exact ⟨0, 0, 0, 0, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose Lsf Ls'f Lvf Lv'f hLTR using hrec
  have hInle : ∀ l, l < m → T.pl.tIn l ≤ T.pl.tIn m := fun l hl ↦ by
    unfold Tower.TowerData.tIn; exact hmono.monotone (by omega)
  have hInlt : ∀ l, 1 ≤ l → l < m → T.pl.tIn l < T.pl.tIn m := fun l hl hlm ↦ by
    unfold Tower.TowerData.tIn; exact hmono (by omega)
  have hN1 : ∀ l, 1 ≤ l → l < m → 1 ≤ T.pl.N l := fun l _ _ ↦ hN1all l
  have hxc8 : ∀ s ∈ Ico 0 T.pl.Tstar, ‖T.xc s‖ ≤ g.r₀ / 8 := by
    intro s hs
    have hex : ∃ k : ℕ, s < T.pl.t (k + 1) :=
      fanBridge_base_jointSmooth_aux_horizon NStar Cr Cg T hT s hs
    classical
    let k := Nat.find hex
    have hk1 : s < T.pl.t (k + 1) := Nat.find_spec hex
    have hk0 : T.pl.t k ≤ s := by
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · rw [h0, ht0]; exact hs.1
      · have := Nat.find_min hex (m := k - 1) (by omega)
        push Not at this
        have e : k - 1 + 1 = k := by omega
        rw [e] at this; exact this
    have hI : s ∈ T.pl.I k := ⟨hk0, hk1.le⟩
    have hd := hT.dtot k s hI
    have hsm : ContDiffOn ℝ 1 T.xc (Icc 0 s) :=
      (hΘ.xc.of_le (by exact_mod_cast le_top)).mono fun x hx ↦ ⟨hx.1, lt_of_le_of_lt hx.2 hs.2⟩
    have h1 := (Tower.site_within_dTot T s hs.1 hT.base.xc_zero hsm).1
    have hc := hΘ.core0
    have hl := b.ell0_le
    have hR := g.R₀_le
    have hR1 := g.one_le_R₀
    linarith
  have hTr := fun {a b : ℝ} (hab : a < b) ↦
      @timeReg_bgTimeData_ring_s_for_3_aux_rowTransportOnTriE n
      (((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2)) + n) a b hab
  have hTrW := fun {a b : ℝ} (hab : a < b) ↦
      @rowTransportWsplit_ring n ((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) *
        (2 * (T.pl.P m).M + 2)) a b hab
  have hgauge : ∀ l, 1 ≤ l → l ≤ m → κc ≤ (T.pl.P l).gauge (Cg (T.pl.P l).β) ∧ 1 ≤ T.pl.Aflat4 l ∧
      T.pl.Aflat4 l ≤ (T.pl.P l).gauge (Cg (T.pl.P l).β) := by
    intro l hl _
    have hIl : T.pl.t l ∈ T.pl.I l := ⟨le_rfl, hmono.monotone (Nat.le_succ _)⟩
    obtain ⟨-, -, ⟨R, _, -, Kc, hH, -⟩, -, -⟩ := hT.older l hl (T.pl.t l) hIl l hl le_rfl
    have htIn0 : 0 ≤ T.pl.tIn l := by
      unfold Tower.TowerData.tIn; rw [← ht0]; exact hmono.monotone (Nat.zero_le _)
    have htlt : T.pl.tIn l < T.pl.t l := by unfold Tower.TowerData.tIn; exact hmono (by omega)
    have htInT : T.pl.tIn l < T.pl.Tstar := htlt.trans (hSF.t_lt l)
    have hc0 := hΘ.core (T.pl.tIn l) htIn0 htInT
    have hdiff : ∀ i < l, DifferentiableAt ℝ (T.pl.θL i (T.pl.tIn l)) 0 := by
      intro i hi
      obtain ⟨Cε, -, hjets⟩ := hT.jets
      exact (hjets i (T.pl.tIn l) (show T.pl.t i ≤
          T.pl.t (l - 1) from hmono.monotone (by omega)) htInT).diffθ
    have hins : T.node l (T.pl.tIn l) = T.xc (T.pl.tIn l) :=
      (hT.state l hl).1.node_ins l hl (by omega)
    obtain ⟨hAf, -, -⟩ := Tower.K0e_nbg_Aflat T l (T.pl.t l) htlt.le hc0.fderiv
        hc0.differentiableAt hdiff hins
    have hG := hH.gauge
    have hβl : 0 < (T.pl.P l).β := (T.pl.P l).β_pos
    have hβl1 : (T.pl.P l).β ≤ 1 / 80 :=
      (junkRatio_eventually_ring_aux_beta NStar Cr Cg T hT l l hl le_rfl).2.2.1
    have hNl : T.pl.N l = (T.pl.P l).N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
    have hlg1 : 1 ≤ Real.log (T.pl.P l).N := by rw [← hNl]; have := hlogmono 1 l le_rfl hl; linarith
    have hgm : (T.pl.P l).gauge (Cr (T.pl.P l).β) ≤ (T.pl.P l).gauge (Cg (T.pl.P l).β) := by
      unfold Layer.LayerParams.gauge; exact Real.rpow_le_rpow_of_exponent_le hlg1 (hCrle _ hβl hβl1)
    have hA := hG.Aflat
    rw [hAf] at hA
    exact ⟨hG.kappa.2.1.trans hgm, hA.1, hA.2.trans hgm⟩
  have hν : ∀ l, 1 ≤ l → l < m → 0 ≤ T.pl.nu l ∧
      T.pl.nu l ≤ T.pl.N l * Real.sqrt (Real.log (T.pl.N l) ^ Cg (T.pl.P l).β) := by
    intro l hl hlm
    obtain ⟨hκ, hA1, -⟩ := hgauge l hl hlm.le
    have hNl : T.pl.N l = (T.pl.P l).N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
    have hN0 : 0 ≤ T.pl.N l := le_trans zero_le_one (hN1all l)
    unfold Tower.TowerData.nu
    refine ⟨mul_nonneg hN0 (Real.sqrt_nonneg _),
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hN0⟩
    unfold Layer.LayerParams.gauge at hκ
    rw [← hNl] at hκ
    have hg0 : 0 ≤ Real.log (T.pl.N l) ^ Cg (T.pl.P l).β :=
      Real.rpow_nonneg (Real.log_nonneg (hN1all l)) _
    by_cases hk : 0 ≤ κc
    · exact (div_le_self hk hA1).trans hκ
    · push Not at hk
      exact le_trans (div_nonpos_of_nonpos_of_nonneg hk.le (by linarith)) hg0
  set B : ℝ := CprofR Pr g b T.pl.base.N0 (fun j' k ↦ CsteerKinR g η j' k)
      (T.pl.P m).β ^ 3 with hBdef
  have hB1 : 1 ≤ B := by
    rw [hBdef]; exact one_le_pow₀ (one_le_CprofR Pr g b T.pl.base.N0 _ (fun j k ↦
        timeReg_bgTimeData_ring_s_for_3_aux_CsteerKinR_nonneg g η j k) _)
  have hBenv : B ≤ envU Cg T n m := by
    have hBlg : B ≤ Real.log (T.pl.N m) := by rw [hBdef]; exact hprof m hm
    refine hBlg.trans ?_
    unfold envU
    have hlg1 : 1 ≤ Real.log (T.pl.N m) := by have := hlogmono 1 m le_rfl hm; linarith
    have hK1 : 1 ≤ Layer.Kreg n (T.pl.P m).β := by
      unfold Layer.Kreg; exact one_le_pow₀
          (by have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _; have : (0 : ℝ) ≤
               (Layer.kmaxβ (T.pl.P m).β : ℝ) := Nat.cast_nonneg _; linarith)
    have hE1 : 1 ≤ SolutionConstruction.EregS7 Pr Cg n (T.pl.P m).β := by
      obtain ⟨h1, h2, -⟩ := timeReg_bgTimeData_ring_s_tr_1_aux_E NStar Cr Cg T hT n m m hm le_rfl
      have hC : 0 ≤ Cg (T.pl.P m).β := hCg0 _ hβ
      linarith
    have hN3 : 1 ≤ T.pl.N (m - 1) ^ 3 := one_le_pow₀ (hN1all _)
    have h1 : Real.log (T.pl.N m) ≤
        Real.log (T.pl.N m) ^ SolutionConstruction.EregS7 Pr Cg n (T.pl.P m).β := by
      calc Real.log (T.pl.N m) = Real.log (T.pl.N m) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hlg1 hE1
    have h0 : 0 ≤ Real.log (T.pl.N m) ^ SolutionConstruction.EregS7 Pr Cg n (T.pl.P m).β :=
      Real.rpow_nonneg (by linarith) _
    calc Real.log (T.pl.N m) ≤
          Real.log (T.pl.N m) ^ SolutionConstruction.EregS7 Pr Cg n (T.pl.P m).β := h1
      _ ≤ Layer.Kreg n (T.pl.P m).β * Real.log (T.pl.N m) ^ SolutionConstruction.EregS7 Pr Cg n
          (T.pl.P m).β :=
        le_mul_of_one_le_left h0 hK1
      _ ≤ Layer.Kreg n (T.pl.P m).β * Real.log (T.pl.N m) ^ SolutionConstruction.EregS7 Pr Cg
          n (T.pl.P m).β *
          T.pl.N (m - 1) ^ 3 :=
          le_mul_of_one_le_right (by positivity) hN3
  have hptw : ∀ j < n + Layer.kmaxβ (T.pl.P m).β + 3, C0 j ≤ cX * B ∧ CSt j ≤ cX * B ∧
      CΓ j ≤ cX * B := by
    intro j hj
    have h := timeReg_bgTimeData_ring_s_for_3_aux_ptw Pr g b κc T η Ψ X hΨ1 hX0 n m hcap cX hcX1
        (by rw [← hPBdef]; exact hcXPB) j hj
    rw [hC0def, hCStdef, hCΓdef, hBdef]; exact h
  set y : ℝ := Kn * (SndGrow Cg T n m * T.pl.N m ^ (3 / 4 * (T.pl.P m).β * n)) *
      T.pl.N (m - 1) with hydef
  set S : ℝ := T.pl.psi0 (m + 1) * T.pl.sigmaFlat m with hSdef
  have hYy : Y * T.pl.N (m - 1) ≤ y := by rw [hYdef, hydef]
  have hlg1 : 1 ≤ Real.log (T.pl.N m) := by have := hlogmono 1 m le_rfl hm; linarith
  have hEb0 : 0 ≤ EbudRT b η T n (T.pl.P m).β := by
    unfold EbudRT
    have h1 := EbudR_one_le Pr g b T.pl.base.N0 T.pl.base.A0 T.pl.base.Theta0 κc T.pl.Tstar
        (PsiBar T) (CsteerKinR g η)
      (fun j k ↦ timeReg_bgTimeData_ring_s_for_3_aux_CsteerKinR_nonneg g η j k) (fun l ↦
        le_trans zero_le_one (one_le_PsiBar T l)) n (T.pl.P m).β
    linarith
  have hlgE1 : 1 ≤ Real.log (T.pl.N m) ^ EbudRT b η T n (T.pl.P m).β := Real.one_le_rpow hlg1 hEb0
  have hy0 : 0 ≤ y := by rw [hydef]; exact mul_nonneg hY0 (le_trans zero_le_one (hN1all _))
  have hsupp0 := hsuppΘ m hm 0 (Nat.zero_le _)
  simp only [hFdef, pow_zero, mul_one] at hsupp0
  have hy1 : y ≤ Θ := by
    rw [hydef]
    calc Kn * (SndGrow Cg T n m * T.pl.N m ^ (3 / 4 * (T.pl.P m).β * n)) * T.pl.N (m - 1) ≤
          Real.log (T.pl.N m) ^ EbudRT b η T n (T.pl.P m).β *
          (Kn * (SndGrow Cg T n m * T.pl.N m ^ (3 / 4 * (T.pl.P m).β * n)) * T.pl.N (m - 1)) :=
          le_mul_of_one_le_left (by rw [← hydef]; exact hy0) hlgE1
      _ ≤ Θ := hsupp0
  have hYB : Y * B ≤ Θ := by
    have hBlg : B ≤ Real.log (T.pl.N m) := by rw [hBdef]; exact hprof m hm
    have hElg : Real.log (T.pl.N m) ≤ Real.log (T.pl.N m) ^ EbudRT b η T n (T.pl.P m).β := by
      have hE1 : 1 ≤ EbudRT b η T n (T.pl.P m).β := by
        unfold EbudRT
        have h1 := EbudR_one_le Pr g b T.pl.base.N0 T.pl.base.A0 T.pl.base.Theta0 κc T.pl.Tstar
            (PsiBar T) (CsteerKinR g η)
          (fun j k ↦ timeReg_bgTimeData_ring_s_for_3_aux_CsteerKinR_nonneg g η j k) (fun l ↦
            le_trans zero_le_one (one_le_PsiBar T l)) n (T.pl.P m).β
        linarith
      calc Real.log (T.pl.N m) = Real.log (T.pl.N m) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ Real.log (T.pl.N m) ^ EbudRT b η T n (T.pl.P m).β :=
          Real.rpow_le_rpow_of_exponent_le hlg1 hE1
    have hNp1 : 1 ≤ T.pl.N (m - 1) := hN1all _
    calc Y * B ≤ Y * Real.log (T.pl.N m) ^ EbudRT b η T n (T.pl.P m).β := mul_le_mul_of_nonneg_left
          (hBlg.trans hElg) hY0
      _ ≤ Y * Real.log (T.pl.N m) ^ EbudRT b η T n (T.pl.P m).β * T.pl.N (m - 1) :=
        le_mul_of_one_le_right (by positivity) hNp1
      _ = Real.log (T.pl.N m) ^ EbudRT b η T n (T.pl.P m).β *
          (Kn * (SndGrow Cg T n m * T.pl.N m ^ (3 / 4 * (T.pl.P m).β * n)) * T.pl.N (m - 1)) := by
        rw [hYdef]; ring
      _ ≤ Θ := hsupp0
  have hS0 : 0 ≤ S := by
    rw [hSdef]; unfold Tower.TowerData.sigmaFlat
    exact mul_nonneg (timeReg_bgTimeData_ring_s_for_3_aux_psi0_pos NStar Cr Cg K hK χ₀ hχ η T
        hT (m + 1) (by omega)).le (Real.sqrt_nonneg _)
  have henvS0 : 0 ≤ envU Cg T n m + S := by positivity
  have hΛle : Λ ≤ 2 * Kn * (envU Cg T n m + S) := by
    rw [hΛdef, hSdef]; unfold Rnd
    rw [hSdef] at henvS0
    nlinarith [hKn0, henvS0]
  have hsupp' : ∀ s, 1 ≤ s → s ≤ n → y * (2 * Kn * S) ^ s ≤ Θ := by
    intro s _ hs
    have h := hsuppΘ m hm s hs
    simp only [hFdef] at h
    have hp : 0 ≤ (2 * Kn * S) ^ s := pow_nonneg (by positivity) s
    calc y * (2 * Kn * S) ^ s ≤ Real.log (T.pl.N m) ^ EbudRT b η T n (T.pl.P m).β * y *
          (2 * Kn * S) ^ s := by
          have : y * (2 * Kn * S) ^ s ≤ (Real.log (T.pl.N m) ^ EbudRT b η T n (T.pl.P m).β * y) *
              (2 * Kn * S) ^ s :=
            mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hy0 hlgE1) hp
          linarith
      _ = _ := by rw [hydef, hSdef]
      _ ≤ Θ := h
  have hLfb : ∀ l, 1 ≤ l → l < m → 0 ≤ Lf l ∧ Lf l ≤ K₀ * envU Cg T n l :=
    fun l hl hlm ↦ ⟨hLr0 l hl hlm, (hLf l hl hlm).2.1⟩
  obtain ⟨hrate, hrest⟩ := hA m hm hν C0 CSt CΓ (fun k ↦ ⟨hC0 k, hCSt k, hCΓ0 k⟩) B hB1 hBenv hptw
      (hgauge m hm le_rfl).1
    (hgauge m hm le_rfl).2.1 (hgauge m hm le_rfl).2.2 Y y S Λ hY0 hYy hy1 hYB hS0 hΛ1 hΛle
      hsupp' K₀ hK₀ Lf hLfb
  refine ⟨L, hrate, le_rfl, fun k₁ hk₁ t' ht' R K₄ _ hH _ hGl hKP ↦ ?_⟩
  have ha0 : 0 ≤ T.pl.tIn m := by
    unfold Tower.TowerData.tIn; rw [← ht0]; exact hmono.monotone (Nat.zero_le _)
  have htIn_lt : T.pl.tIn m < T.pl.t m := by unfold Tower.TowerData.tIn; exact hmono (by omega)
  have hab : T.pl.tIn m < t' := lt_of_lt_of_le (htIn_lt.trans_le (hmono.monotone hk₁)) ht'.1
  have hb : t' < T.pl.t (k₁ + 2) := lt_of_le_of_lt ht'.2 (hmono (by omega))
  have hT2 : T.pl.t (k₁ + 2) < T.pl.Tstar := hSF.t_lt (k₁ + 2)
  have ht'T : t' < T.pl.Tstar := hb.trans hT2
  have hera : ∀ s ∈ Icc (T.pl.tIn m) t', s ∈ Ico 0 T.pl.Tstar :=
    fun s hs ↦ ⟨ha0.trans hs.1, lt_of_le_of_lt hs.2 ht'T⟩
  have hk1 : 1 ≤ k₁ := le_trans hm hk₁
  obtain ⟨_, -, _, -, -⟩ := hT.older k₁ hk1 t' ht' m hm hk₁
  have hN4 : ∀ l, 1 ≤ l → (4 : ℝ) ≤ T.pl.N l := by
    intro l hl
    have hlg : 100 ≤ Real.log (T.pl.N l) := le_trans hlog100 (hlogmono 1 l le_rfl hl)
    by_contra hlt; push Not at hlt
    have h0 : 0 < T.pl.N l := lt_of_lt_of_le one_pos (hN1all l)
    have : Real.log (T.pl.N l) ≤ Real.log 4 := Real.log_le_log h0 hlt.le
    have : Real.log 4 < 2 := by cega
    linarith
  have hr4 : 4 ≤ g.r₀ := by have h₁ := g.one_le_R₀; have h₂ := g.R₀_le; linarith
  have hrelGen : ∀ l, 1 ≤ l → l ≤ m → ∀ s ∈ Icc (T.pl.tIn m) t', ‖T.nodeRel l s‖ ≤ g.r₀ / 16 := by
    intro l hl hlm s hs
    have hIL' := (hT.older k₁ hk1 t' ht' l hl (hlm.trans hk₁)).1
    have hs' : s ∈ Icc (T.pl.tIn l) t' :=
      ⟨le_trans (by unfold Tower.TowerData.tIn; exact hmono.monotone (by omega)) hs.1, hs.2⟩
    refine (hIL'.Lnode.dist s hs').trans ?_
    have hNl : T.pl.N l = (T.pl.P l).N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
    have hg : T.gaugeL Cg l ≤ T.pl.N l ^ ((T.pl.P l).β / 4) := by
      unfold Tower.TowerData.gaugeL Layer.LayerParams.gauge; rw [← hNl]; exact hNg l hl
    exact timeReg_bgTimeData_ring_s_for_3_aux_relSmall (T.pl.N l) (T.pl.P l).β (T.gaugeL Cg l)
        g.r₀ (hN4 l hl) hg
      (junkRatio_eventually_ring_aux_beta NStar Cr Cg T hT l l hl le_rfl).2.2.1 hr4
  have hrel : ∀ s ∈ Icc (T.pl.tIn m) t', ‖T.nodeRel m s‖ ≤ g.r₀ / 8 := fun s hs ↦ by
    have := hrelGen m hm le_rfl s hs; have hr0 : 0 < g.r₀ := by linarith
    linarith
  have hxcSm0 : ContDiffOn ℝ ∞ T.xc (Ici 0 ∩ Iio T.pl.Tstar) := by
    have : (Ici 0 ∩ Iio T.pl.Tstar : Set ℝ) = Ico 0 T.pl.Tstar := by ext x; simp [mem_Ico]
    rw [this]; exact hΘ.xc
  have hndSm0 : ContDiffOn ℝ ∞ (T.node m) (Ici (T.pl.tIn m) ∩ Iio T.pl.Tstar) := hΘ.node m
  have hsubx : Icc (T.pl.tIn m) t' ⊆ Ici 0 ∩ Iio T.pl.Tstar :=
    fun x hx ↦ ⟨ha0.trans hx.1, hx.2.trans_lt ht'T⟩
  have hsubn : Icc (T.pl.tIn m) t' ⊆ Ici (T.pl.tIn m) ∩ Iio T.pl.Tstar :=
    fun x hx ↦ ⟨hx.1, hx.2.trans_lt ht'T⟩
  have hxcSm : ContDiffOn ℝ ∞ T.xc (Icc (T.pl.tIn m) t') := hxcSm0.mono hsubx
  have hnodeSm : ContDiffOn ℝ ∞ (T.node m) (Icc (T.pl.tIn m) t') := hndSm0.mono hsubn
  have hrelSm : ContDiffOn ℝ ∞ (T.nodeRel m) (Icc (T.pl.tIn m) t') := hnodeSm.sub hxcSm
  have hrelSm0 : ContDiffOn ℝ ∞ (T.nodeRel m) (Ici (T.pl.tIn m) ∩ Iio T.pl.Tstar) :=
    hndSm0.sub (hxcSm0.mono fun x hx ↦ ⟨ha0.trans hx.1, hx.2⟩)
  have hxcEra : ∀ q ≤ n + 1, ∀ s ∈ Icc (T.pl.tIn m) t',
      iteratedDerivWithin q T.xc (Icc (T.pl.tIn m) t') s = iteratedDerivWithin q T.xc (Ici 0) s :=
    fun q _ ↦ timeReg_layer_ampRows_ring_s_cyl_7_aux_rowsEra T.xc ha0 hab ht'T hxcSm0 q
  have hxcRowsEra : ∀ q, 1 ≤ q → q ≤ n + 1 → ∀ s ∈ Icc (T.pl.tIn m) t',
      ‖iteratedDerivWithin q T.xc (Icc (T.pl.tIn m) t') s‖ ≤ Xb := by
    intro q _ hq s hs
    rw [hxcEra q hq s hs]
    exact (hxcRows q hq s (hera s hs)).trans (hXle q hq)
  have hrelRows : ∀ q, 1 ≤ q → q ≤ n + 1 → ∀ s ∈ Icc (T.pl.tIn m) t',
      ‖iteratedDerivWithin q (T.nodeRel m) (Icc (T.pl.tIn m) t') s‖ ≤ Y * Λ ^ (q - 1) := by
    intro q hq1 hq s hs
    rw [timeReg_layer_ampRows_ring_s_cyl_7_aux_rowsEra (T.nodeRel m) le_rfl hab ht'T hrelSm0 q s hs]
    obtain ⟨hpark, hgrow⟩ := hnodeRel m hm q hq1 hq (by omega) s (hera s hs) hs.1
    have hΛ0 : 0 ≤ Kn * Rnd Cg T n m := mul_nonneg hKn0 hRnd0
    rcases le_or_gt (T.pl.t m) s with hle | hlt
    · refine (hpark hle).trans ?_
      rw [hYdef, hΛdef]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSndle' hKn0) (pow_nonneg hΛ0 _)
    · refine (hgrow hlt).trans ?_
      rw [hYdef, hΛdef]
      have hq'' : q - 1 ≤ n := by omega
      have hq' : ((q - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hq''
      have hN1 : 1 ≤ T.pl.N m := hN1all m
      unfold RndGrow
      rw [show (Kn * (Rnd Cg T n m * T.pl.N m ^ (3 / 4 * (T.pl.P m).β))) ^ (q - 1) =
          (Kn * Rnd Cg T n m) ^ (q - 1) * (T.pl.N m ^ (3 / 4 * (T.pl.P m).β)) ^
            (q - 1) by rw [← mul_pow]; ring]
      rw [← Real.rpow_natCast (T.pl.N m ^ (3 / 4 * (T.pl.P m).β)) (q - 1), ← Real.rpow_mul hNm0]
      have hexp : T.pl.N m ^ (3 / 4 * (T.pl.P m).β * ((q - 1 : ℕ) : ℝ)) ≤
          T.pl.N m ^ (3 / 4 * (T.pl.P m).β * n) :=
        Real.rpow_le_rpow_of_exponent_le hN1
          (mul_le_mul_of_nonneg_left hq' (by have := hβ.le; positivity))
      have hA : 0 ≤ Kn * SndGrow Cg T n m := mul_nonneg hKn0 hSG0
      calc Kn * SndGrow Cg T n m * ((Kn * Rnd Cg T n m) ^ (q - 1) * T.pl.N m ^
          (3 / 4 * (T.pl.P m).β * ((q - 1 : ℕ) : ℝ)))
          = (Kn * SndGrow Cg T n m * T.pl.N m ^ (3 / 4 * (T.pl.P m).β * ((q - 1 : ℕ) : ℝ))) *
            (Kn * Rnd Cg T n m) ^ (q - 1) := by ring
        _ ≤ (Kn * SndGrow Cg T n m * T.pl.N m ^ (3 / 4 * (T.pl.P m).β * n)) *
            (Kn * Rnd Cg T n m) ^ (q - 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hA) (pow_nonneg hΛ0 _)
        _ = Kn * (SndGrow Cg T n m * T.pl.N m ^ (3 / 4 * (T.pl.P m).β * n)) * (Kn * Rnd Cg T n m) ^
            (q - 1) := by ring
  have htInl0 : ∀ l, 0 ≤ T.pl.tIn l := fun l ↦ by
    unfold Tower.TowerData.tIn; rw [← ht0]; exact hmono.monotone (Nat.zero_le _)
  have hrelSmL : ∀ l, 1 ≤ l → l < m →
      ContDiffOn ℝ ∞ (T.nodeRel l) (Ici (T.pl.tIn l) ∩ Iio T.pl.Tstar) := fun l _ _ ↦
    (hΘ.node l).sub (hxcSm0.mono fun x hx ↦ ⟨le_trans (htInl0 l) hx.1, hx.2⟩)
  have hInle' : ∀ l, l < m → T.pl.tIn l ≤ T.pl.tIn m := fun l hl ↦ by
    unfold Tower.TowerData.tIn; exact hmono.monotone (by omega)
  have hrelSmLera : ∀ l, 1 ≤ l → l < m → ContDiffOn ℝ ∞ (T.nodeRel l) (Icc (T.pl.tIn m) t') :=
    fun l hl hlm ↦
    (hrelSmL l hl hlm).mono fun x hx ↦ ⟨(hInle' l hlm).trans hx.1, hx.2.trans_lt ht'T⟩
  have hαlSm : ∀ l, 1 ≤ l → l < m →
      ContDiffOn ℝ ∞ (fun s ↦ T.nodeRel m s - T.nodeRel l s) (Icc (T.pl.tIn m) t') :=
    fun l hl hlm ↦ hrelSm.sub (hrelSmLera l hl hlm)
  have hrelL16 : ∀ l, 1 ≤ l → l < m → ∀ s ∈ Icc (T.pl.tIn m) t', ‖T.nodeRel l s‖ ≤ g.r₀ / 16 :=
    fun l hl hlm ↦ hrelGen l hl hlm.le
  have hαl : ∀ l, 1 ≤ l → l < m → ∀ q, 1 ≤ q → q ≤ n → ∀ t ∈ Icc (T.pl.tIn m) t',
      ‖iteratedDerivWithin q (fun s ↦ T.nodeRel m s - T.nodeRel l s) (Icc (T.pl.tIn m) t') t‖ ≤
        Dn := by
    intro l hl hlm q _ hq t ht
    have hU := uniqueDiffOn_Icc hab
    have e : (fun s ↦ T.nodeRel m s - T.nodeRel l s) = (T.node m) - (T.node l) := by
      funext s; simp only [Pi.sub_apply, Tower.TowerData.nodeRel]; abel
    have hndl : ContDiffOn ℝ ∞ (T.node l) (Ici (T.pl.tIn l) ∩ Iio T.pl.Tstar) := hΘ.node l
    have hnlEra : ContDiffOn ℝ ∞ (T.node l) (Icc (T.pl.tIn m) t') := hndl.mono fun x hx ↦
        ⟨(hInle' l hlm).trans hx.1, hx.2.trans_lt ht'T⟩
    rw [e, iteratedDerivWithin_sub ht hU ((hnodeSm t ht).of_le (by exact_mod_cast le_top))
        ((hnlEra t ht).of_le (by exact_mod_cast le_top))]
    have h1 : ‖iteratedDerivWithin q (T.node m) (Icc (T.pl.tIn m) t') t‖ ≤ Cnd q := by
      rw [timeReg_layer_ampRows_ring_s_cyl_7_aux_rowsEra (T.node m) le_rfl hab
          ht'T (hΘ.node m) q t ht]
      exact hCnd q (by omega) t (hera t ht) m hm ht.1
    have h2 : ‖iteratedDerivWithin q (T.node l) (Icc (T.pl.tIn m) t') t‖ ≤ Cnd q := by
      rw [timeReg_layer_ampRows_ring_s_cyl_7_aux_rowsEra (T.node l) (hInle' l hlm)
          hab ht'T hndl q t ht]
      exact hCnd q (by omega) t (hera t ht) l hl ((hInle' l hlm).trans ht.1)
    have h3 := hDnle q (by omega)
    have hX := hX0 q
    calc ‖iteratedDerivWithin q (T.node m) (Icc (T.pl.tIn m) t') t -
          iteratedDerivWithin q (T.node l) (Icc (T.pl.tIn m) t') t‖
        ≤ Cnd q + Cnd q := (norm_sub_le _ _).trans (add_le_add h1 h2)
      _ ≤ Dn := by linarith
  have hTrC := fun {a b : ℝ} (hab : a < b) ↦
      @timeReg_bgTimeData_ring_s_for_3_aux_rowTransportCsplit n ((T.pl.P m).m0 + 2 +
        ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2)) a b hab
  obtain ⟨hstOm, hstV⟩ := timeReg_bgTimeData_ring_s_unq_2_aux_steerSmooth NStar Cr Cg K hK χ₀ hχ η T
      hT hΘ (k₁ + 1) (by omega)
  have hv1 : T.pl.N (m - 1) ≤ K₄.P := hKP
  have hP1 : 1 ≤ K₄.P := le_trans (hN1all _) hKP
  have hPg : K₄.P ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) := hH.gauge.P
  obtain ⟨hPL, hP2L, hTs, hUs⟩ := hrest K₄.P hKP hP1 hPg
  have hplanar := timeReg_bgTimeData_ring_s_tr_5_aux_planarD NStar Cr Cg thr4 Kc hKc hNring
      hCg K hK χ₀ hχ η
    hΘ.cutR T hT hΘ hT.base m hm k₁ hk₁ t' ha0 hab hb hT2 n R K₄ hH hGl Lf Lsf Ls'f Lvf Lv'f hLr0
      (fun l hl hlm ↦ hLTR l hl hlm)
    hInle hInlt hN1 C0 hC0 hbase0 CSt hCSt hsteer0 hstV CΓ hCΓ0 hCΓ hnodeSm hxcSm hrelSm Λ Y
      Xb hΛ1 hY0 hXb0
    hrelRows hxcRowsEra hrel hxc8 Dn hDn0 hαl hαlSm hrelSmL hrelL16 hTrC hTr hTrW L hPL hP2L hTs hUs
  have hbase0ω :
      ∀ j' ≤ n, ∀ k ≤ ((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2)) + n,
      ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.omL 0 τ y else 0) t) ≤
        ENNReal.ofReal (C0 k) := by
    intro j' hj' k _ t ht
    exact (hbase j' hj' k t ht).2.1.trans (ENNReal.ofReal_le_ofReal (hC0le j' hj' k))
  have hsteer0ω : ∀ j' ≤ n,
      ∀ k ≤ ((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2)) + n + n,
      ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' T.omSt t) ≤
        ENNReal.ofReal (CSt k) := by
    intro j' hj' k _ t ht
    have h := (hsteer j' hj' k t ht).1.trans (ENNReal.ofReal_le_ofReal (hCStle j' hj' k))
    rwa [cnorm_eq_cm24] at h
  have hOm_sum : ∀ i, 1 ≤ i → i ≤ n →
      ∀ k ≤ ((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2)),
      ((n : ℝ) + 3) ^ n *
        ((((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (i + 1),
          ∑ q' ∈ Finset.range (i + 1 - p'), CSt (k + q')) * (1 + Xb) ^ i) +
          ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
            (((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (p + 1),
              ∑ q' ∈ Finset.range (p + 1 - p'), CSt ((k + q) + q')) * (1 + Xb) ^ p) * Y ^ q * Λ ^
            (i - p)) * (max 1 Y) ^ i +
        (((n : ℝ) + 3) ^ n * (C0 k + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
          C0 (k + q) * Y ^ q * Λ ^ (i - p)) * (max 1 Y) ^ i +
        ∑ l ∈ Finset.Ico 1 m, ((n : ℝ) + 3) ^ n *
          (CfR Cr K hK χ₀ hχ T l (i + k) * Real.log (T.pl.N l) ^ CfR Cr K hK χ₀ hχ T l
            (i + k) * Lf l ^ i *
              T.pl.nu l * (T.pl.P l).thetaPark * T.pl.N l ^ ((i + k : ℕ) : ℝ) +
            ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
              CfR Cr K hK χ₀ hχ T l (p + (k + q)) * Real.log (T.pl.N l) ^ CfR Cr K hK χ₀ hχ T l
                (p + (k + q)) * Lf l ^ p *
                T.pl.nu l * (T.pl.P l).thetaPark * T.pl.N l ^ ((p + (k + q) : ℕ) : ℝ) *
                  (1 + Dn) ^ (i - p))) ≤
      K₄.P ^ (k + 1) * L ^ i := by
    intro i hi1 hi k hk
    have h := hUs i hi1 hi k hk
    have hnn : 0 ≤ Xb + Y * Λ ^ i :=
      add_nonneg hXb0 (mul_nonneg hY0 (pow_nonneg (le_trans zero_le_one hΛ1) _))
    linarith
  have hom := timeReg_bgTimeData_ring_s_tr_5_aux_omD NStar Cr Cg thr4 Kc hKc hNring hCg K hK χ₀ hχ η
    hΘ.cutR T hT hΘ hT.base m hm k₁ hk₁ t' ha0 hab hb hT2 n K₄ hGl Lf Lsf Ls'f Lvf Lv'f hLr0
      (fun l hl hlm ↦ hLTR l hl hlm)
    hInle hInlt hN1 C0 hC0 hbase0ω CSt hCSt hsteer0ω hstOm hnodeSm hxcSm hrelSm Λ Y Xb hΛ1 hY0 hXb0
    hrelRows hxcRowsEra Dn hDn0 hαl hαlSm hrelSmL hTrC hTr hTrW L hOm_sum
  set Λ₁ : ℝ := 16 * Kn * (envU Cg T n m + 1) with hΛ₁def
  have henv1 : 1 ≤ envU Cg T n m := le_trans hB1 hBenv
  have hΛ₁1 : 1 ≤ Λ₁ := by
    rw [hΛ₁def]
    have h1 : (1 : ℝ) ≤ 16 * Kn := by linarith
    have h2 : (1 : ℝ) ≤ envU Cg T n m + 1 := by linarith
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ 16 * Kn * (envU Cg T n m + 1) := mul_le_mul h1 h2 zero_le_one (by linarith)
  have hJ0 : 0 ≤ JunkRatioR Cr K hK χ₀ hχ T n m :=
    junkRatio_nonneg_ring NStar Cr Cg K hK χ₀ hχ η T hT n m
  have hLbig : 4 * cX * Λ₁ ≤ L := by
    have henv0 : 0 ≤ envU Cg T n m := le_trans zero_le_one henv1
    have h1 : K' ≤ max K₀ K' := le_max_right _ _
    have h2 : envU Cg T n m ≤ (1 + JunkRatioR Cr K hK χ₀ hχ T n m) * envU Cg T n m :=
      le_mul_of_one_le_left henv0 (by linarith)
    have h3 : envU Cg T n m + 1 ≤ 2 * envU Cg T n m := by linarith
    calc 4 * cX * Λ₁ = 64 * (cX * Kn) * (envU Cg T n m + 1) := by rw [hΛ₁def]; ring
      _ ≤ 64 * (cX * Kn) * (2 * envU Cg T n m) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 1 / 2 * (2 ^ 8 * cX * Kn) * envU Cg T n m := by ring
      _ ≤ 1 / 2 * K' * envU Cg T n m := by
          apply mul_le_mul_of_nonneg_right _ henv0; exact mul_le_mul_of_nonneg_left
              hK'cX (by norm_num)
      _ ≤ 1 / 2 * max K₀ K' * ((1 + JunkRatioR Cr K hK χ₀ hχ T n m) * envU Cg T n m) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) h2 henv0
          exact mul_nonneg (by norm_num) (le_trans (le_trans zero_le_one hK'1) h1)
      _ = L := by rw [hL]
  have hΛ₁L : Λ₁ ≤ L := by
    have : Λ₁ ≤ 4 * cX * Λ₁ := le_mul_of_one_le_left (le_trans zero_le_one hΛ₁1) (by linarith)
    exact this.trans hLbig
  have hYΛ : ∀ i ≤ n, Y * Λ ^ i ≤ Θ * Λ₁ ^ i := by
    rw [hΛ₁def]
    exact timeReg_bgTimeData_ring_s_for_3_aux_YΛ Kn Y y Λ (envU Cg T n m) S Θ n hKn hY0
      (by rw [hydef, hYdef]; exact le_mul_of_one_le_right (mul_nonneg hKn0 hSnd0) (hN1all _)) hΘ1
        hy1 hΛ1 hΛle henv1 hS0 hsupp'
  have hnode_eq : ∀ q, ∀ t ∈ Icc (T.pl.tIn m) t',
      iteratedDerivWithin q (T.node m) (Icc (T.pl.tIn m) t') t =
      iteratedDerivWithin q T.xc (Icc (T.pl.tIn m) t') t +
        iteratedDerivWithin q (T.nodeRel m) (Icc (T.pl.tIn m) t') t := by
    intro q t ht
    have hU := uniqueDiffOn_Icc hab
    have e : T.node m = T.xc + T.nodeRel m := by
      funext s; simp only [Pi.add_apply, Tower.TowerData.nodeRel]; abel
    rw [e]
    exact iteratedDerivWithin_add ht hU ((hxcSm t ht).of_le (by exact_mod_cast le_top))
        ((hrelSm t ht).of_le (by exact_mod_cast le_top))
  have hnodeRow1 : ∀ t ∈ Icc (T.pl.tIn m) t',
      ‖iteratedDerivWithin 1 (T.node m) (Icc (T.pl.tIn m) t') t‖ ≤ T.pl.N (m - 1) := by
    intro t ht
    rw [timeReg_layer_ampRows_ring_s_cyl_7_aux_rowsEra (T.node m) le_rfl hab ht'T hndSm0 1 t ht]
    exact hVel0 t (hera t ht) m hm ht.1
  have hnodeRows2 : ∀ i ≤ n, ∀ t ∈ Icc (T.pl.tIn m) t',
      ‖iteratedDerivWithin (i + 1) (T.node m) (Icc (T.pl.tIn m) t') t‖ ≤ (Xb + Θ) * Λ₁ ^ i := by
    intro i hi t ht
    rw [hnode_eq (i + 1) t ht]
    refine (norm_add_le _ _).trans ?_
    have h1 := hxcRowsEra (i + 1) (by omega) (by omega) t ht
    have h2 := hrelRows (i + 1) (by omega) (by omega) t ht
    simp only [Nat.add_sub_cancel] at h2
    have h3 := hYΛ i hi
    have hΛ₁i : 1 ≤ Λ₁ ^ i := one_le_pow₀ hΛ₁1
    have h4 : Xb ≤ Xb * Λ₁ ^ i := le_mul_of_one_le_right hXb0 hΛ₁i
    calc ‖iteratedDerivWithin (i + 1) T.xc (Icc (T.pl.tIn m) t') t‖ +
          ‖iteratedDerivWithin (i + 1) (T.nodeRel m) (Icc (T.pl.tIn m) t') t‖
        ≤ Xb + Y * Λ ^ i := add_le_add h1 h2
      _ ≤ Xb * Λ₁ ^ i + Θ * Λ₁ ^ i := add_le_add h4 h3
      _ = (Xb + Θ) * Λ₁ ^ i := by ring
  have hnode_r : ∀ t ∈ Icc (T.pl.tIn m) t', ‖T.node m t‖ ≤ g.r₀ / 2 := by
    intro t ht
    have h1 := hxc8 t (hera t ht); have h2 := hrel t ht
    have : T.node m t = T.xc t + T.nodeRel m t := by simp only [Tower.TowerData.nodeRel]; abel
    rw [this]; have := norm_add_le (T.xc t) (T.nodeRel m t); have := g.one_le_R₀; have :=
      g.R₀_le; linarith
  have hΘ0sm : ContDiffOn ℝ ∞ (fun s ↦ (T.nbg m t').toBackground.Th s 0) (Icc (T.pl.tIn m) t') := by
    have hJ := timeReg_layer_ampRows_ring_s_pot_12_aux_bg_thJoint NStar Cr Cg thr4 Kc hKc hNring
        hCg K hK χ₀ hχ η
      hΘ.cutR T hT hΘ hT.base m k₁ hk₁ t' ha0 hab hb hT2 hInle hnodeSm hrelSm
    exact hJ.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, mem_univ _⟩)
  have hΘ0rows : ∀ i ≤ n, ∀ t ∈ Icc (T.pl.tIn m) t',
      |iteratedDerivWithin i (fun s ↦ (T.nbg m t').toBackground.Th s 0) (Icc (T.pl.tIn m) t') t| ≤
          K₄.P * L ^ i := by
    intro i hi t ht
    have h := hplanar.dtThG i hi t ht 0 (Nat.zero_le _)
    rw [show K₄.P ^ (0 + 1) * L ^ i = K₄.P * L ^ i by ring] at h
    have hPL0 : 0 ≤ K₄.P * L ^ i := by have := hP1; have := hPL; positivity
    rw [← Analysis.cnormOn_univ] at h
    have h2 := (BoussinesqBlowup.Evolution.cnormOn_zero_le_iff hPL0).1 h 0 (mem_univ _)
    exact h2
  have hV10 : 0 ≤ T.pl.N (m - 1) := le_trans zero_le_one (hN1all _)
  obtain ⟨hμs, hμ0, hμi, hκs, hκ0, hκi, hxs, hx1, hxi⟩ :=
    hnodeLin T m t' ha0 hab (T.pl.N (m - 1)) K₄.P L Λ₁ hV10 (by linarith) hΛ₁1 hΛ₁L
    hnodeSm hnodeRow1 hnodeRows2 hnode_r hΘ0sm hΘ0rows
  obtain ⟨hom1, hom2⟩ := hom
  have hr4 : 4 ≤ g.r₀ := by have h₁ := g.one_le_R₀; have h₂ := g.R₀_le; linarith
  have hXbΘ0 : 0 ≤ Xb + Θ := by linarith
  have hdtMu : ∀ i ≤ n, ∀ t ∈ Icc (T.nbg m t').tIn (T.nbg m t').τ,
      |iteratedDerivWithin i (T.nbg m t').mu (Icc (T.nbg m t').tIn (T.nbg m t').τ) t| ≤
          K₄.P * L ^ i := by
    intro i hi t ht
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      simp only [iteratedDerivWithin_zero, pow_zero, mul_one]
      refine (hμ0 t ht).trans ?_
      have h2r : 2 / g.r₀ ≤ 1 :=
        (timeReg_bgTimeData_ring_s_for_3_aux_nodeTail g.r₀ K₄.P L Λ₁ cX Cμ Cκ (Xb + Θ) hr4 hP1 hΛ₁1
            hΛ₁L hLbig hCμ0 hcXμ hcXκ hcXb hXbΘ0 0).2.2.2.1
      calc 2 / g.r₀ * T.pl.N (m - 1) ≤ 1 * T.pl.N (m - 1) := mul_le_mul_of_nonneg_right h2r hV10
        _ ≤ K₄.P := by rw [one_mul]; exact hv1
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      exact (hμi _ hi t ht).trans (timeReg_bgTimeData_ring_s_for_3_aux_nodeTail g.r₀ K₄.P L Λ₁ cX Cμ
          Cκ (Xb + Θ) hr4 hP1 hΛ₁1 hΛ₁L hLbig hCμ0 hcXμ hcXκ hcXb hXbΘ0 i').1
  have hdtK : ∀ i ≤ n, ∀ t ∈ Icc (T.nbg m t').tIn (T.nbg m t').τ,
      |iteratedDerivWithin i (T.nbg m t').kappaC (Icc (T.nbg m t').tIn (T.nbg m t').τ) t| ≤
          K₄.P * L ^ i := by
    intro i hi t ht
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      simp only [iteratedDerivWithin_zero, pow_zero, mul_one]
      refine (hκ0 t ht).trans ?_
      have h16 : 16 / g.r₀ ^ 3 ≤ 1 :=
        (timeReg_bgTimeData_ring_s_for_3_aux_nodeTail g.r₀ K₄.P L Λ₁ cX Cμ Cκ (Xb + Θ) hr4 hP1 hΛ₁1
            hΛ₁L hLbig hCμ0 hcXμ hcXκ hcXb hXbΘ0 0).2.2.2.2
      calc 16 / g.r₀ ^ 3 * K₄.P ≤ 1 * K₄.P := mul_le_mul_of_nonneg_right h16 (by linarith)
        _ = K₄.P := one_mul _
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      exact (hκi _ hpos hi t ht).trans (timeReg_bgTimeData_ring_s_for_3_aux_nodeTail g.r₀ K₄.P L Λ₁
          cX Cμ Cκ (Xb + Θ) hr4 hP1 hΛ₁1 hΛ₁L hLbig hCμ0 hcXμ hcXκ hcXb hXbΘ0 i').2.1
  have hdtX : ∀ i ≤ n, ∀ t ∈ Icc (T.nbg m t').tIn (T.nbg m t').τ,
      ‖iteratedDerivWithin (i + 1) (T.nbg m t').xc (Icc (T.nbg m t').tIn (T.nbg m t').τ) t‖ ≤
        K₄.P * L ^ i := by
    intro i hi t ht
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; simp only [zero_add, pow_zero, mul_one]; exact (hx1 t ht).trans hv1
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      exact (hxi _ hi t ht).trans (timeReg_bgTimeData_ring_s_for_3_aux_nodeTail g.r₀ K₄.P L Λ₁ cX Cμ
          Cκ (Xb + Θ) hr4 hP1 hΛ₁1 hΛ₁L hLbig hCμ0 hcXμ hcXκ hcXb hXbΘ0 i').2.2.1
  exact { planar := hplanar, dtOm' := hom1, dtOmG := hom2, smoothMu := hμs, dtMu := hdtMu,
           smoothKappaC := hκs,
          dtKappaC := hdtK, smoothXc := hxs, dtXc := hdtX }

end SolutionConstruction
end Ring
end EulerBlowup
