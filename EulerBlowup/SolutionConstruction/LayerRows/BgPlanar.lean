/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.CurlInversion.Basic
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.ScheduleSizes
import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth.Smoothness
import EulerBlowup.Steering.TimeRows
import PDE.Spaces.Sobolev.Approximation.Density.UpToBoundary.Translation

public import EulerBlowup.SolutionConstruction.LayerRows.BgPlanar.Generators

/-!
# Planar data of the background

Helpers for `timeReg_bgTimeData_ring`: the rows of the background velocity on the half-plane and of
the background vorticity (`timeReg_bgTimeData_ring_s_tr_5_aux_omD`), split row transport with an
explicit constant (`timeReg_bgTimeData_ring_s_for_3_aux_rowTransportCsplit`), and the arithmetic
that absorbs the node drift rows and compares the base, steering and swirl constants. The time rows
of a layer of known structure, `timeReg_plain_of_struct_ring`, are in
`EulerBlowup.SolutionConstruction.LayerRows.BgPlanar.PlainLayer`, and the rows of the
generators in `EulerBlowup.SolutionConstruction.LayerRows.BgPlanar.Generators`.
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
open PDE
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {b : Tower.RingBaseParams g}

/-- The angle `psi0` of each layer is positive. -/
theorem timeReg_bgTimeData_ring_s_for_3_aux_psi0_pos (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (m : ℕ) (hm : 1 ≤ m) : 0 < (T.pl.P m).psi0 := by
  have hmono := (staircase_facts_ring NStar Cr Cg T hT).t_strictMono.monotone
  have hI : T.pl.t m ∈ T.pl.I m := ⟨le_rfl, hmono (Nat.le_succ _)⟩
  obtain ⟨-, -, ⟨R, -, -, Kc, hH, -⟩, -⟩ := hT.older m hm (T.pl.t m) hI m hm le_rfl
  exact hH.gauge.psi0_pos

/-- Rows of the background velocity on the half-plane and of the background vorticity, of size
`K₄.P^(k+1) L^i`. -/
theorem timeReg_bgTimeData_ring_s_tr_5_aux_omD (NStar Cr Cg : ℝ → ℝ)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (hNcutR : ∀ β : ℝ, 0 < β →
      Classical.choose (Layer.layer_cut_jointSmooth_ring g K hK Pr β (Cr β) χ₀ hχ) ≤ NStar β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hB : T.BaseOKRing Cg b)
    (m : ℕ) (hm : 1 ≤ m) (k₁ : ℕ) (hk₁ : m ≤ k₁) (t' : ℝ)
    (ha0 : 0 ≤ T.pl.tIn m) (hab : T.pl.tIn m < t') (hb : t' < T.pl.t (k₁ + 2))
    (hT2 : T.pl.t (k₁ + 2) < T.pl.Tstar)
    (n : ℕ) (K₄ : Layer.S4Const)
    (hGl : Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄)
    (Lr Ls Ls' Lv Lv' : ℕ → ℝ) (hLr0 : ∀ l, 1 ≤ l → l < m → 0 ≤ Lr l)
    (hLf : ∀ l, 1 ≤ l → l < m →
      LayerTimeRowsRing Cr Cg K hK χ₀ hχ T n l (Lr l) (Ls l) (Ls' l) (Lv l) (Lv' l))
    (hInle : ∀ l, l < m → T.pl.tIn l ≤ T.pl.tIn m)
    (hInlt : ∀ l, 1 ≤ l → l < m → T.pl.tIn l < T.pl.tIn m)
    (hN1 : ∀ l, 1 ≤ l → l < m → 1 ≤ T.pl.N l)
    (C0 : ℕ → ℝ) (hC0 : ∀ k, 0 ≤ C0 k)
    (hbase0 : ∀ j' ≤ n, ∀ k ≤ ((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2)) + n,
      ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' (fun τ y ↦
        if T.pl.tIn 0 ≤ τ then T.pl.omL 0 τ y else 0) t) ≤
        ENNReal.ofReal (C0 k))
    (CSt : ℕ → ℝ) (hCSt : ∀ k, 0 ≤ CSt k)
    (hsteer0 : ∀ j' ≤ n, ∀ k ≤ ((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) *
      (2 * (T.pl.P m).M + 2)) + n + n, ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j' T.omSt t) ≤ ENNReal.ofReal (CSt k))
    (hstOm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.omSt z.1 z.2) (Icc 0 (T.pl.t (k₁ + 2)) ×ˢ univ))
    (hnodeSm : ContDiffOn ℝ ∞ (T.node m) (Icc (T.pl.tIn m) t'))
    (hxcSm : ContDiffOn ℝ ∞ T.xc (Icc (T.pl.tIn m) t'))
    (hrelSm : ContDiffOn ℝ ∞ (T.nodeRel m) (Icc (T.pl.tIn m) t'))
    (Λ Y Xb : ℝ) (hΛ : 1 ≤ Λ) (hY : 0 ≤ Y) (hXb : 0 ≤ Xb)
    (hrelRows : ∀ q, 1 ≤ q → q ≤ n + 1 → ∀ t ∈ Icc (T.pl.tIn m) t',
      ‖iteratedDerivWithin q (T.nodeRel m) (Icc (T.pl.tIn m) t') t‖ ≤ Y * Λ ^ (q - 1))
    (hxcRowsEra : ∀ q, 1 ≤ q → q ≤ n + 1 → ∀ t ∈ Icc (T.pl.tIn m) t',
      ‖iteratedDerivWithin q T.xc (Icc (T.pl.tIn m) t') t‖ ≤ Xb)
    (Dn : ℝ) (hDn : 0 ≤ Dn)
    (hαl : ∀ l, 1 ≤ l → l < m → ∀ q, 1 ≤ q → q ≤ n → ∀ t ∈ Icc (T.pl.tIn m) t',
      ‖iteratedDerivWithin q (fun s ↦ T.nodeRel m s - T.nodeRel l s) (Icc (T.pl.tIn m) t') t‖ ≤ Dn)
    (hαlSm : ∀ l, 1 ≤ l → l < m →
      ContDiffOn ℝ ∞ (fun s ↦ T.nodeRel m s - T.nodeRel l s) (Icc (T.pl.tIn m) t'))
    (hrelSmL : ∀ l, 1 ≤ l → l < m →
      ContDiffOn ℝ ∞ (T.nodeRel l) (Ici (T.pl.tIn l) ∩ Iio T.pl.Tstar))
    (hTrC : ∀ {a b : ℝ}, a < b → ∀ (f : ℝ → R2 → ℝ) (α : ℝ → R2) (V W : Set R2),
      IsOpen V → IsOpen W →
      (∀ s ∈ Icc a b, ∀ x ∈ W, x + α s ∈ V) →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ V) → ContDiffOn ℝ ∞ α (Icc a b) →
      ∀ (A : ℕ → ℕ → ℝ), (∀ p k, 0 ≤ A p k) →
      (∀ p ≤ n, ∀ k ≤ ((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2)) + n,
        ∀ t ∈ Icc a b,
        Analysis.cnormOn V k (fun x ↦ iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) t) ≤
          ENNReal.ofReal (A p k)) →
      ∀ (Y' : ℝ), 0 ≤ Y' → (∀ l, 1 ≤ l → l ≤ n →
        ∀ t ∈ Icc a b, ‖iteratedDerivWithin l α (Icc a b) t‖ ≤ Y') →
      ∀ i ≤ n, ∀ k ≤ ((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2)),
        ∀ t ∈ Icc a b,
        Analysis.cnormOn W k (fun x ↦ iteratedDerivWithin i (fun s ↦ f s (x + α s)) (Icc a b) t) ≤
          ENNReal.ofReal (((n : ℝ) + 3) ^ n * (A i k + ∑ p ∈ Finset.range i,
            ∑ q ∈ Finset.Icc 1 (i - p), A p (k + q) * (1 + Y') ^ (i - p))))
    (hTr : ∀ {a b : ℝ}, a < b → ∀ (f : ℝ → R2 → ℝ) (α : ℝ → R2) (V W : Set R2),
      IsOpen V → IsOpen W →
      (∀ s ∈ Icc a b, ∀ x ∈ W, x + α s ∈ V) →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ V) → ContDiffOn ℝ ∞ α (Icc a b) →
      ∀ (A : ℕ → ℕ → ℝ), (∀ p k, 0 ≤ A p k) →
      (∀ p ≤ n, ∀ k ≤ ((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2)) + n + n,
        ∀ t ∈ Icc a b,
        Analysis.cnormOn V k (fun x ↦ iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) t) ≤
          ENNReal.ofReal (A p k)) →
      ∀ (Na : ℝ), 0 ≤ Na → (∀ l, 1 ≤ l → l ≤ n →
        ∀ t ∈ Icc a b, ‖iteratedDerivWithin l α (Icc a b) t‖ ≤ Na) →
      ∀ i ≤ n, ∀ k ≤ ((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2)) + n,
        ∀ t ∈ Icc a b,
        Analysis.cnormOn W k (fun x ↦ iteratedDerivWithin i (fun s ↦ f s (x + α s)) (Icc a b) t) ≤
          ENNReal.ofReal (((n : ℝ) + 3) ^ n * (∑ p ∈ Finset.range (i + 1),
            ∑ q ∈ Finset.range (i + 1 - p), A p (k + q)) * (1 + Na) ^ i))
    (hTrW : ∀ {a b : ℝ}, a < b → ∀ (f : ℝ → R2 → ℝ) (α : ℝ → R2) (V W : Set R2),
      IsOpen V → IsOpen W →
      (∀ s ∈ Icc a b, ∀ x ∈ W, x + α s ∈ V) →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ V) → ContDiffOn ℝ ∞ α (Icc a b) →
      ∀ (A : ℕ → ℕ → ℝ), (∀ p k, 0 ≤ A p k) →
      (∀ p ≤ n, ∀ k ≤ ((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2)) + n,
        ∀ t ∈ Icc a b,
        Analysis.cnormOn V k (fun x ↦ iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) t) ≤
          ENNReal.ofReal (A p k)) →
      ∀ (Λ' : ℝ), 0 < Λ' → ∀ (Y' : ℝ), 0 ≤ Y' →
      (∀ l, 1 ≤ l → l ≤ n → ∀ t ∈ Icc a b, ‖iteratedDerivWithin l α (Icc a b) t‖ ≤ Y' * Λ' ^ l) →
      ∀ i ≤ n, ∀ k ≤ ((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2)),
        ∀ t ∈ Icc a b,
        Analysis.cnormOn W k (fun x ↦ iteratedDerivWithin i (fun s ↦ f s (x + α s)) (Icc a b) t) ≤
          ENNReal.ofReal (((n : ℝ) + 3) ^ n * (A i k + ∑ p ∈ Finset.range i,
            ∑ q ∈ Finset.Icc 1 (i - p), A p (k + q) * Y' ^ q * Λ' ^ (i - p)) *
            (max 1 Y') ^ i))
    (L : ℝ)
    (hOm_sum : ∀ i, 1 ≤ i → i ≤ n →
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
            (i + k) * Lr l ^ i *
              T.pl.nu l * (T.pl.P l).thetaPark * T.pl.N l ^ ((i + k : ℕ) : ℝ) +
            ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
              CfR Cr K hK χ₀ hχ T l (p + (k + q)) * Real.log (T.pl.N l) ^ CfR Cr K hK χ₀ hχ T l
                (p + (k + q)) * Lr l ^ p *
                T.pl.nu l * (T.pl.P l).thetaPark * T.pl.N l ^ ((p + (k + q) : ℕ) : ℝ) *
                  (1 + Dn) ^ (i - p))) ≤
      K₄.P ^ (k + 1) * L ^ i) :
    (∀ i ≤ n, ∀ t ∈ Icc (T.nbg m t').tIn (T.nbg m t').τ,
      ∀ k ≤ ((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2)),
      Analysis.cnormOn (Metric.ball (0 : R2) 2) k
        (fun x ↦ iteratedDerivWithin i (fun s ↦ (T.nbg m t').Om s x)
          (Icc (T.nbg m t').tIn (T.nbg m t').τ) t) ≤
        ENNReal.ofReal (K₄.P ^ (k + 1) * L ^ i)) ∧
    (∀ i ≤ n, ∀ t ∈ Icc (T.nbg m t').tIn (T.nbg m t').τ,
      ∀ k ≤ ((T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2)),
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ (T.nbg m t').Om s x)
        (Icc (T.nbg m t').tIn (T.nbg m t').τ) t) ≤
        ENNReal.ofReal (K₄.P ^ (k + 1) * L ^ i)) := by
  set a := T.pl.tIn m
  set kmax := (T.pl.P m).m0 + 2 + ((T.pl.P m).M + 1) * (2 * (T.pl.P m).M + 2)
  set T₂ := T.pl.t (k₁ + 2)
  set V : Set R2 := Ring3D.halfPlane (3 * g.r₀ / 4)
  set W : Set R2 := Ring3D.halfPlane (g.r₀ / 2)
  set W' : Set R2 := Ring3D.halfPlane (5 * g.r₀ / 8)
  have hUD : UniqueDiffOn ℝ (Icc a t') := uniqueDiffOn_Icc hab
  have hera : ∀ t ∈ Icc a t', t ∈ Ico 0 T.pl.Tstar :=
    fun t ht ↦ ⟨ha0.trans ht.1, lt_of_le_of_lt ht.2 (hb.trans hT2)⟩
  have hT2pos : 0 < T₂ := lt_of_le_of_lt ha0 (hab.trans hb)
  have hopen : ∀ r : ℝ, IsOpen (Ring3D.halfPlane r) := fun r ↦ by
    have hc : Continuous fun x : R2 ↦ x 1 := by fun_prop
    exact isOpen_lt continuous_const hc
  have hVo : IsOpen V := hopen _
  have hαeq : T.nodeRel m = fun s ↦ T.node m s - T.xc s := by funext s; rfl
  have hα : ContDiffOn ℝ ∞ (T.nodeRel m) (Icc a t') := hrelSm
  have hΛpos : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  have hαrows : ∀ q, 1 ≤ q → q ≤ n →
      ∀ t ∈ Icc a t', ‖iteratedDerivWithin q (T.nodeRel m) (Icc a t') t‖ ≤ Y * Λ ^ q := by
    intro q hq1 hqn t ht
    refine (hrelRows q hq1 (by omega) t ht).trans (mul_le_mul_of_nonneg_left ?_ hY)
    exact pow_le_pow_right₀ hΛ (by omega)
  have hxcrows : ∀ q, 1 ≤ q → q ≤ n →
      ∀ t ∈ Icc a t', ‖iteratedDerivWithin q T.xc (Icc a t') t‖ ≤ Xb :=
    fun q hq1 hqn t ht ↦ hxcRowsEra q hq1 (by omega) t ht
  have hnodeEq : ∀ s, T.xc s + T.nodeRel m s = T.node m s := fun s ↦ by rw [hαeq]; simp
  set Vn : ℕ → ℝ := fun q ↦ Xb + Y * Λ ^ (q - 1)
  have hcut : ∀ l, 1 ≤ l → l < m →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.pl.tIn l ≤ z.1 then T.pl.omL l z.1 z.2 else 0)
        (Icc 0 T₂ ×ˢ univ) := by
    intro l hl hlm
    obtain ⟨-, hom, -⟩ := fanBridge_layer_cut NStar Cr Cg thr4 Kc hKc hNring hCg K hK χ₀ hχ η hNcutR
      T hT hΘ l hl (k₁ + 2) (by omega) (by omega)
    exact hom.mono (prod_mono (fun s hs ↦ hs.2) le_rfl)
  set Au : ℕ → ℕ → ℕ → ℝ :=
    fun l p k ↦ CfR Cr K hK χ₀ hχ T l (p + k) * Real.log (T.pl.N l) ^
        CfR Cr K hK χ₀ hχ T l (p + k) *
    Lr l ^ p * T.pl.nu l * (T.pl.P l).thetaPark * T.pl.N l ^ ((p + k : ℕ) : ℝ) with hAu
  have hCf0 : ∀ l q, 0 ≤ CfR Cr K hK χ₀ hχ T l q := fun l q ↦ by
    unfold CfR
    exact ((Classical.choose_spec
        (Layer.nthrRatesRing_spec g K hK Pr (T.pl.P l).β (max (Cr (T.pl.P l).β) 0)
      (le_max_right _ _) χ₀ hχ)).choose_spec.1 q).1
  have hNl : ∀ l, 0 < T.pl.N l := fun l ↦ TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl l
  have hθP : ∀ l, 0 < (T.pl.P l).thetaPark := fun l ↦ (T.pl.P l).thetaPark_pos
  have hnu0 : ∀ l, 0 ≤ T.pl.nu l := fun l ↦ by
    unfold Tower.TowerData.nu; exact mul_nonneg (hNl l).le (Real.sqrt_nonneg _)
  have hAu0' : ∀ l, 1 ≤ l → l < m → ∀ p k, 0 ≤ Au l p k := by
    intro l hl hlm p k
    have hlog : 0 ≤ Real.log (T.pl.N l) := Real.log_nonneg (hN1 l hl hlm)
    simp only [hAu]
    exact mul_nonneg (mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (hCf0 l _) (Real.rpow_nonneg hlog _))
      (pow_nonneg (hLr0 l hl hlm) _)) (hnu0 l)) (hθP l).le) (Real.rpow_nonneg (hNl l).le _)
  have hrowsOm : ∀ l, 1 ≤ l → l < m → ∀ p ≤ n, ∀ k ≤ kmax + n, ∀ t ∈ Icc a t',
      Analysis.cnorm k (SolutionConstruction.Designed.dtj p (fun τ y ↦
        if T.pl.tIn l ≤ τ then T.pl.omL l τ (T.nodeRel l τ + y) else 0) t) ≤
        ENNReal.ofReal (Au l p k) := by
    intro l hl hlm p hp k _ t ht
    have h := (hLf l hl hlm).fieldOm p (by omega) k t (hera t ht)
        (lt_of_lt_of_le (hInlt l hl hlm) ht.1)
    simp only [hAu]; exact h
  have ht00 : T.pl.t 0 = 0 := hB.t_zero
  have htIn0 : T.pl.tIn 0 = 0 := by unfold Tower.TowerData.tIn; simpa using ht00
  obtain ⟨-, h0omsm, -⟩ := fanBridge_base_jointSmooth NStar Cr Cg K hK χ₀ hχ η T hT T₂ hT2pos hT2
  have h0cut : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.pl.tIn 0 ≤ z.1 then T.pl.omL 0 z.1 z.2 else 0)
      (Icc 0 T₂ ×ˢ univ) :=
    h0omsm.congr fun z hz ↦ by rw [htIn0]; exact ite_eq_left (Set.mem_prod.1 hz).1.1
  have hcT0 : (0 : ℝ) ≤ ((n : ℝ) + 3) ^ n := by positivity
  set S0 : ℕ → ℕ → ℝ := fun i k ↦
      ((n : ℝ) + 3) ^ n * (C0 k + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
        C0 (k + q) * Y ^ q * Λ ^ (i - p)) * (max 1 Y) ^ i with hS0
  have hS00 : ∀ i k, 0 ≤ S0 i k := fun i k ↦ by
    simp only [hS0]
    exact mul_nonneg (mul_nonneg hcT0 (add_nonneg (hC0 k) (Finset.sum_nonneg fun p _ ↦
        Finset.sum_nonneg fun q _ ↦
      mul_nonneg (mul_nonneg (hC0 (k + q)) (pow_nonneg hY _)) (pow_nonneg hΛpos.le _)))) (pow_nonneg
        (le_trans zero_le_one (le_max_left _ _)) _)
  have hbaseOm : ∀ i ≤ n, ∀ k ≤ kmax, ∀ t ∈ Icc a t',
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦
        T.pl.omL 0 s (T.nodeRel m s + x)) (Icc a t') t) ≤ ENNReal.ofReal (S0 i k) :=
    fun i hi k hk t ht ↦ timeReg_bgTimeData_ring_s_for_3_aux_olderScalarW n kmax _ hTrW (T.pl.omL 0)
      (T.pl.tIn 0) T₂ a t' ha0 hab hb
      (by rw [htIn0]; exact ha0) h0cut (fun _ k ↦ C0 k) (fun _ k ↦ hC0 k) (fun p hp k hk t ht ↦
        hbase0 p hp k hk t (hera t ht))
      (T.nodeRel m) hα Λ Y hΛpos hY hαrows i hi k hk t ht
  set SSt : ℕ → ℕ → ℝ := fun i k ↦
      ((n : ℝ) + 3) ^ n *
      ((((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (i + 1),
        ∑ q' ∈ Finset.range (i + 1 - p'), CSt (k + q')) * (1 + Xb) ^ i) +
      ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
        (((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (p + 1),
          ∑ q' ∈ Finset.range (p + 1 - p'), CSt ((k + q) + q')) * (1 + Xb) ^ p) * Y ^ q * Λ ^
        (i - p)) * (max 1 Y) ^ i with hSSt
  have hSSt0 : ∀ i k, 0 ≤ SSt i k := fun i k ↦ by
    simp only [hSSt]
    have h1 : ∀ j p, 0 ≤ ((n : ℝ) + 3) ^ n * (∑ p' ∈ Finset.range (p + 1),
        ∑ q' ∈ Finset.range (p + 1 - p'), CSt (j + q')) * (1 + Xb) ^ p :=
      fun j p ↦
        mul_nonneg (mul_nonneg hcT0 (Finset.sum_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ hCSt _)) (pow_nonneg (by linarith) _)
    exact mul_nonneg (mul_nonneg hcT0 (add_nonneg (h1 k i) (Finset.sum_nonneg fun p _ ↦
        Finset.sum_nonneg fun q _ ↦
      mul_nonneg (mul_nonneg (h1 (k + q) p) (pow_nonneg hY _)) (pow_nonneg hΛpos.le _))))
        (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
  have hsteerOm : ∀ i ≤ n, ∀ k ≤ kmax, ∀ t ∈ Icc a t',
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦
        T.omSt s (T.node m s + x)) (Icc a t') t) ≤ ENNReal.ofReal (SSt i k) := by
    intro i hi k hk t ht
    have h := timeReg_bgTimeData_ring_s_for_3_aux_twoStageScalar n kmax _ hcT0 hTr hTrW T.omSt T₂ a
        t' ha0 hab hb hstOm
      (fun _ k ↦ CSt k) (fun _ k ↦ hCSt k) (fun p hp k hk t ht ↦ hsteer0 p hp k hk t (hera t ht))
        T.xc (T.nodeRel m) hxcSm hα
      Xb hXb hxcrows Λ Y hΛpos hY hαrows i hi k hk t ht
    have e : (fun x ↦ iteratedDerivWithin i (fun s ↦ T.omSt s (T.node m s + x)) (Icc a t') t) =
        fun x ↦ iteratedDerivWithin i (fun s ↦ T.omSt s ((T.xc s + T.nodeRel m s) + x))
          (Icc a t') t := by
      cas
    rw [e]; simpa only [hSSt] using h
  have hsh : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ((z.1, T.nodeRel m z.1 + z.2) : ℝ × R2))
      (Icc a t' ×ˢ univ) :=
    contDiffOn_fst.prodMk ((hα.comp contDiffOn_fst (fun _ ↦ And.left)).add contDiffOn_snd)
  have hmaps : MapsTo (fun z : ℝ × R2 ↦ ((z.1, T.nodeRel m z.1 + z.2) : ℝ × R2)) (Icc a t' ×ˢ univ)
      (Icc 0 T₂ ×ˢ univ) :=
    fun z hz ↦ ⟨⟨ha0.trans hz.1.1, hz.1.2.trans hb.le⟩, mem_univ _⟩
  have h0omsm' : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.omL 0 z.1 (T.nodeRel m z.1 + z.2))
      (Icc a t' ×ˢ univ) := h0omsm.comp hsh hmaps
  have hStOmsm' : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.omSt z.1 (T.node m z.1 + z.2))
      (Icc a t' ×ˢ univ) := by
    have hsh2 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ((z.1, T.node m z.1 + z.2) : ℝ × R2))
        (Icc a t' ×ˢ univ) :=
      contDiffOn_fst.prodMk ((hnodeSm.comp contDiffOn_fst (fun _ ↦ And.left)).add contDiffOn_snd)
    exact hstOm.comp hsh2 (fun z hz ↦ ⟨⟨ha0.trans hz.1.1, hz.1.2.trans hb.le⟩, mem_univ _⟩)
  have holdOm : ∀ l, 1 ≤ l → l < m →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.omL l z.1 (T.nodeRel m z.1 + z.2))
      (Icc a t' ×ˢ univ) := by
    intro l hl hlm
    refine ((hcut l hl hlm).comp hsh hmaps).congr ?_
    rintro ⟨s, x⟩ ⟨hs, -⟩
    change T.pl.omL l s (T.nodeRel m s + x) = if T.pl.tIn l ≤
        s then T.pl.omL l s (T.nodeRel m s + x) else 0
    rw [ite_eq_left ((hInle l hlm).trans hs.1)]
  set SoldOm : ℕ → ℕ → ℕ → ℝ := fun l i k ↦ if 1 ≤ l ∧ l < m then ((n : ℝ) + 3) ^ n *
      (Au l i k + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
        Au l p (k + q) * (1 + Dn) ^ (i - p)) else 0 with hSoldOm
  have hSoldOm0 : ∀ l i k, 0 ≤ SoldOm l i k := fun l i k ↦ by
    simp only [hSoldOm]; split_ifs with h
    · exact mul_nonneg hcT0 (add_nonneg (hAu0' l h.1 h.2 i k) (Finset.sum_nonneg fun p _ ↦
          Finset.sum_nonneg fun q _ ↦
        mul_nonneg (hAu0' l h.1 h.2 _ _) (pow_nonneg (by linarith) _)))
    · exact le_rfl
  have ha0' : ∀ l, 1 ≤ l → l < m → 0 < a := fun l hl hlm ↦ by
    have h := hInlt 1 le_rfl (by omega)
    have e : T.pl.tIn 1 = 0 := by unfold Tower.TowerData.tIn; simpa using ht00
    rw [e] at h; exact h
  have hrelLAt : ∀ l, 1 ≤ l → l < m → ∀ s ∈ Icc a t', ContDiffAt ℝ ∞ (T.nodeRel l) s :=
    fun l hl hlm s hs ↦
    (hrelSmL l hl hlm).contDiffAt
      (Filter.inter_mem (Ici_mem_nhds (lt_of_lt_of_le (hInlt l hl hlm) hs.1))
        (Iio_mem_nhds (lt_of_le_of_lt hs.2 (hb.trans hT2))))
  have hrelL : ∀ l, 1 ≤ l → l < m → ContDiffOn ℝ ∞ (T.nodeRel l) (Icc a t') := fun l hl hlm ↦
    (hrelSmL l hl hlm).mono fun s hs ↦
      ⟨((hInlt l hl hlm).le.trans hs.1 : T.pl.tIn l ≤ s), lt_of_le_of_lt hs.2 (hb.trans hT2)⟩
  have holdOmRows : ∀ l, 1 ≤ l → l < m → ∀ i ≤ n, ∀ k ≤ kmax, ∀ t ∈ Icc a t',
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦
        T.pl.omL l s (T.nodeRel m s + x)) (Icc a t') t) ≤ ENNReal.ofReal (SoldOm l i k) := by
    intro l hl hlm i hi k hk t ht
    have hψ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ((z.1, T.nodeRel l z.1 + z.2) : ℝ × R2))
        (Icc a t' ×ˢ (univ : Set R2)) :=
      contDiffOn_fst.prodMk
        (((hrelL l hl hlm).comp contDiffOn_fst (fun _ ↦ And.left)).add contDiffOn_snd)
    have hFS : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.pl.omL l z.1 (T.nodeRel l z.1 + z.2))
        (Icc a t' ×ˢ (univ : Set R2)) := by
      have h := (hcut l hl hlm).comp hψ (fun z hz ↦
          ⟨⟨ha0.trans hz.1.1, hz.1.2.trans hb.le⟩, mem_univ _⟩)
      refine h.congr ?_
      rintro ⟨s, y⟩ ⟨hs, -⟩
      change T.pl.omL l s (T.nodeRel l s + y) = if T.pl.tIn l ≤
          s then T.pl.omL l s (T.nodeRel l s + y) else 0
      rw [ite_eq_left ((hInlt l hl hlm).le.trans hs.1)]
    have hFrows : ∀ p ≤ n, ∀ k' ≤ kmax + n, ∀ t'' ∈ Icc a t',
        Analysis.cnormOn univ k' (fun y ↦
          iteratedDerivWithin p (fun s ↦ T.pl.omL l s (T.nodeRel l s + y)) (Icc a t') t'') ≤
          ENNReal.ofReal (Au l p k') := by
      intro p hp k' hk' t'' ht''
      have ht0 : 0 < t'' := (ha0' l hl hlm).trans_le ht''.1
      have htIn' : T.pl.tIn l < t'' := lt_of_lt_of_le (hInlt l hl hlm) ht''.1
      have htT2 : t'' < T₂ := lt_of_le_of_lt ht''.2 hb
      have hEq : Set.EqOn (fun y ↦
          iteratedDerivWithin p (fun s ↦ T.pl.omL l s (T.nodeRel l s + y)) (Icc a t') t'')
          (SolutionConstruction.Designed.dtj p (fun τ y ↦
            if T.pl.tIn l ≤ τ then T.pl.omL l τ (T.nodeRel l τ + y) else 0) t'') univ := by
        intro y _
        have hgAt : ContDiffAt ℝ ∞ (fun τ : ℝ ↦ ((τ, T.nodeRel l τ + y) : ℝ × R2)) t'' :=
          contDiffAt_id.prodMk ((hrelLAt l hl hlm t'' ht'').add contDiffAt_const)
        have huAt : ContDiffAt ℝ ∞ (fun z : ℝ × R2 ↦
            if T.pl.tIn l ≤ z.1 then T.pl.omL l z.1 z.2 else 0) (t'', T.nodeRel l t'' + y) :=
          (hcut l hl hlm).contDiffAt (prod_mem_nhds (Icc_mem_nhds ht0 htT2) Filter.univ_mem)
        have hcutAt : ContDiffAt ℝ ∞ (fun τ ↦
            if T.pl.tIn l ≤ τ then T.pl.omL l τ (T.nodeRel l τ + y) else 0) t'' := by
          have h := huAt.comp t'' hgAt
          simpa only [Function.comp_def] using h
        have hev : (fun τ ↦ if T.pl.tIn l ≤
            τ then T.pl.omL l τ (T.nodeRel l τ + y) else 0) =ᶠ[nhds t''] (fun s ↦
            T.pl.omL l s (T.nodeRel l s + y)) := by
          filter_upwards [Ioi_mem_nhds htIn'] with τ hτ
          exact ite_eq_left (le_of_lt hτ)
        have hfAt : ContDiffAt ℝ ∞ (fun s ↦ T.pl.omL l s (T.nodeRel l s + y)) t'' :=
          hcutAt.congr_of_eventuallyEq hev.symm
        have hfAtp : ContDiffAt ℝ (p : ℕ∞) (fun s ↦ T.pl.omL l s (T.nodeRel l s + y)) t'' :=
          hfAt.of_le (by exact_mod_cast le_top)
        have hcAtp : ContDiffAt ℝ (p : ℕ∞) (fun τ ↦
            if T.pl.tIn l ≤ τ then T.pl.omL l τ (T.nodeRel l τ + y) else 0) t'' :=
          hcutAt.of_le (by exact_mod_cast le_top)
        have h1 : iteratedDerivWithin p (fun s ↦ T.pl.omL l s (T.nodeRel l s + y)) (Icc a t') t'' =
            iteratedDeriv p (fun s ↦ T.pl.omL l s (T.nodeRel l s + y)) t'' := by
          unfold iteratedDerivWithin iteratedDeriv
          rw [iteratedFDerivWithin_eq_iteratedFDeriv hUD hfAtp ht'']
        have h2 : SolutionConstruction.Designed.dtj p (fun τ y ↦
            if T.pl.tIn l ≤ τ then T.pl.omL l τ (T.nodeRel l τ + y) else 0) t'' y =
            iteratedDeriv p (fun τ ↦ if T.pl.tIn l ≤
              τ then T.pl.omL l τ (T.nodeRel l τ + y) else 0) t'' := by
          change iteratedDerivWithin p (fun τ ↦
              if T.pl.tIn l ≤ τ then T.pl.omL l τ (T.nodeRel l τ + y) else 0) (Ici 0) t'' = _
          unfold iteratedDerivWithin iteratedDeriv
          rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Ici 0) hcAtp (mem_Ici.2 ht0.le)]
        change iteratedDerivWithin p (fun s ↦ T.pl.omL l s (T.nodeRel l s + y)) (Icc a t') t'' =
            SolutionConstruction.Designed.dtj p _ t'' y
        rw [h1, h2, hev.symm.iteratedDeriv_eq]
      rw [BoussinesqBlowup.Evolution.cnormOn_congr isOpen_univ hEq k', Analysis.cnormOn_univ]
      exact hrowsOm l hl hlm p hp k' hk' t'' ht''
    have h := hTrC hab (fun s y ↦ T.pl.omL l s (T.nodeRel l s + y)) (fun s ↦
        T.nodeRel m s - T.nodeRel l s) univ univ isOpen_univ isOpen_univ
      (fun _ _ _ _ ↦ mem_univ _) hFS (hαlSm l hl hlm) (Au l) (hAu0' l hl hlm) hFrows Dn hDn
        (hαl l hl hlm) i hi k hk t ht
    have hαlid : ∀ s (x : R2), T.nodeRel l s + (x + (T.nodeRel m s - T.nodeRel l s)) =
        T.nodeRel m s + x := fun s x ↦ by abel
    have hfun :
        (fun x ↦ iteratedDerivWithin i (fun s ↦
          T.pl.omL l s (T.nodeRel l s + (x + (T.nodeRel m s - T.nodeRel l s)))) (Icc a t') t) =
        fun x ↦ iteratedDerivWithin i (fun s ↦ T.pl.omL l s (T.nodeRel m s + x)) (Icc a t') t := by
      funext x; simp only [hαlid]
    rw [hfun, Analysis.cnormOn_univ] at h
    simp only [hSoldOm, ite_eq_left (And.intro hl hlm)]; exact h
  have hSigOm := timeReg_bgTimeData_ring_s_pot_10_aux_sigmaOmGen T m hm t' hab n kmax holdOm SoldOm
      hSoldOm0 holdOmRows
    h0omsm' S0 hS00 hbaseOm hStOmsm' SSt hSSt0 hsteerOm
  have hOmG : ∀ i, 1 ≤ i → i ≤ n → ∀ k ≤ kmax, ∀ t ∈ Icc a t',
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ (T.nbg m t').Om s x) (Icc a t') t) ≤
        ENNReal.ofReal (K₄.P ^ (k + 1) * L ^ i) := by
    intro i hi1 hi k hk t ht
    refine (hSigOm i hi k hk t ht).trans (ENNReal.ofReal_le_ofReal ?_)
    have e : (∑ l ∈ Finset.Ico 1 m, SoldOm l i k) = ∑ l ∈ Finset.Ico 1 m, ((n : ℝ) + 3) ^ n *
        (Au l i k + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
          Au l p (k + q) * (1 + Dn) ^ (i - p)) :=
      Finset.sum_congr rfl fun l hl ↦ by
        have h := Finset.mem_Ico.1 hl
        simp only [hSoldOm, ite_eq_left (And.intro h.1 h.2)]
    rw [e]
    have h := hOm_sum i hi1 hi k hk
    simp only [hAu, hSSt, hS0] at h ⊢
    linarith
  have hOmsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (T.nbg m t').Om z.1 z.2) (Icc a t' ×ˢ univ) := by
    have hsum : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.omSt z.1 (T.node m z.1 + z.2) +
        ∑ l ∈ Finset.range m, T.pl.omL l z.1 (T.nodeRel m z.1 + z.2)) (Icc a t' ×ˢ univ) := by
      refine hStOmsm'.add (ContDiffOn.sum fun l hl ↦ ?_)
      rcases Nat.eq_zero_or_pos l with rfl | hl1
      · exact h0omsm'
      · exact holdOm l hl1 (Finset.mem_range.1 hl)
    refine hsum.congr ?_
    rintro ⟨s, x⟩ ⟨hs, -⟩
    exact (timeReg_layer_ampRows_ring_s_pot_12_aux_bg_nbgEra T m t' s hs x).2.1
  have hOm0G : ∀ t ∈ Icc a t', ∀ k ≤ kmax, Analysis.cnorm k ((T.nbg m t').Om t) ≤
      ENNReal.ofReal (K₄.P ^ (k + 1)) := by
    intro t ht k hk
    have hsm : ContDiff ℝ ∞ ((T.nbg m t').Om t) := by
      have hsl := hOmsm.comp (contDiffOn_const.prodMk contDiffOn_id)
          (fun x (_ : x ∈ (univ : Set R2)) ↦ ⟨ht, mem_univ x⟩)
      exact contDiffOn_univ.1 hsl
    have hsupp : tsupport ((T.nbg m t').Om t) ⊆ Ring3D.halfPlane (3 * g.r₀ / 4) :=
      (hGl.omSupp t ht).trans (RingGeom.closedBall_two_R₀_subset g)
    rw [← Analysis.cnormOn_eq_cnorm_of_tsupport_subset hsupp]
    exact hGl.omGlobal t ht k hk
  have hall : ∀ i ≤ n, ∀ t ∈ Icc a t', ∀ k ≤ kmax,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ (T.nbg m t').Om s x) (Icc a t') t) ≤
        ENNReal.ofReal (K₄.P ^ (k + 1) * L ^ i) := by
    intro i hi t ht k hk
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · have e : (fun x ↦ iteratedDerivWithin 0 (fun s ↦ (T.nbg m t').Om s x) (Icc a t') t) =
          (T.nbg m t').Om t := by
        rfl
      rw [e, pow_zero, mul_one]; exact hOm0G t ht k hk
    · exact hOmG i hi1 hi k hk t ht
  refine ⟨fun i hi t ht k hk ↦ ?_, fun i hi t ht k hk ↦ hall i hi t ht k hk⟩
  exact (Analysis.cnormOn_mono_set (subset_univ _) k _).trans
      ((Analysis.cnormOn_univ k _).le.trans (hall i hi t ht k hk))

/-- Arithmetic absorbing the node drift rows into `P L^(i+1)`. -/
theorem timeReg_bgTimeData_ring_s_for_3_aux_nodeTail (r₀ P L Λ₁ cX Cμ Cκ Cx : ℝ)
    (hr4 : 4 ≤ r₀) (hP1 : 1 ≤ P)
    (hΛ₁1 : 1 ≤ Λ₁) (hΛ₁L : Λ₁ ≤ L) (hLbig : 4 * cX * Λ₁ ≤ L) (hCμ0 : 0 ≤ Cμ)
    (hcXμ : Cμ ≤ cX) (hcXκ : 4 * Cκ ≤ cX) (hcXb : Cx ≤ cX) (hXb0 : 0 ≤ Cx) (i' : ℕ) :
    Cμ * Λ₁ ^ (i' + 1) ≤ P * L ^ (i' + 1) ∧
    16 / r₀ ^ 3 * P * L ^ (i' + 1) + Cκ * P * Λ₁ * L ^ (i' + 1 - 1) ≤ P * L ^ (i' + 1) ∧
    Cx * Λ₁ ^ (i' + 1) ≤ P * L ^ (i' + 1) ∧ 2 / r₀ ≤ 1 ∧ 16 / r₀ ^ 3 ≤ 1 := by
  have hL0 : 0 ≤ L := le_trans (le_trans zero_le_one hΛ₁1) hΛ₁L
  have hΛ₁0 : 0 ≤ Λ₁ := le_trans zero_le_one hΛ₁1
  have hP0 : 0 ≤ P := le_trans zero_le_one hP1
  have hr0 : 0 < r₀ := by linarith
  have h1 : Λ₁ ^ (i' + 1) ≤ Λ₁ * L ^ i' := by
    rw [pow_succ']; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hΛ₁0 hΛ₁L i') hΛ₁0
  have hr3 : (64 : ℝ) ≤ r₀ ^ 3 := by
    have : (4 : ℝ) ^ 3 ≤ r₀ ^ 3 := pow_le_pow_left₀ (by norm_num) hr4 3
    norm_num at this; exact this
  have h14 : 16 / r₀ ^ 3 ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h2r : 2 / r₀ ≤ 1 := by rw [div_le_one hr0]; linarith
  have h16 : 16 / r₀ ^ 3 ≤ 1 := h14.trans (by norm_num)
  have hgen : ∀ c : ℝ, 0 ≤ c → c ≤ cX → c * Λ₁ ^ (i' + 1) ≤ P * L ^ (i' + 1) := by
    intro c hc0 hc
    have hcΛ : c * Λ₁ ≤ L := by nlinarith
    calc c * Λ₁ ^ (i' + 1) ≤ c * (Λ₁ * L ^ i') := mul_le_mul_of_nonneg_left h1 hc0
      _ = (c * Λ₁) * L ^ i' := by ring
      _ ≤ L * L ^ i' := mul_le_mul_of_nonneg_right hcΛ (pow_nonneg hL0 _)
      _ = 1 * L ^ (i' + 1) := by ring
      _ ≤ P * L ^ (i' + 1) := mul_le_mul_of_nonneg_right hP1 (pow_nonneg hL0 _)
  refine ⟨hgen Cμ hCμ0 hcXμ, ?_, hgen Cx hXb0 hcXb, h2r, h16⟩
  simp only [Nat.add_sub_cancel]
  have h2 : Cκ * Λ₁ ≤ L / 4 := by nlinarith
  have hA : 0 ≤ P * L ^ (i' + 1) := mul_nonneg hP0 (pow_nonneg hL0 _)
  have hB : 0 ≤ P * L ^ i' := mul_nonneg hP0 (pow_nonneg hL0 _)
  calc 16 / r₀ ^ 3 * P * L ^ (i' + 1) + Cκ * P * Λ₁ * L ^ i'
      = (16 / r₀ ^ 3) * (P * L ^ (i' + 1)) + (Cκ * Λ₁) * (P * L ^ i') := by ring
    _ ≤ (1 / 4) * (P * L ^ (i' + 1)) + (L / 4) * (P * L ^ i') :=
        add_le_add (mul_le_mul_of_nonneg_right h14 hA) (mul_le_mul_of_nonneg_right h2 hB)
    _ = (1 / 2) * (P * L ^ (i' + 1)) := by ring
    _ ≤ P * L ^ (i' + 1) := by linarith

/-- Arithmetic: `Y Λ^i ≤ Θ (16 Kn (U + 1))^i`. -/
theorem timeReg_bgTimeData_ring_s_for_3_aux_YΛ (Kn Y y Λ U S Θ : ℝ) (n : ℕ) (hKn : 1 ≤ Kn)
    (hY0 : 0 ≤ Y) (hYy : Y ≤ y)
    (hΘ : 1 ≤ Θ) (hy1 : y ≤ Θ)
    (hΛ1 : 1 ≤ Λ) (hΛle : Λ ≤ 2 * Kn * (U + S)) (hU1 : 1 ≤ U) (hS0 : 0 ≤ S)
    (hsupp : ∀ s, 1 ≤ s → s ≤ n → y * (2 * Kn * S) ^ s ≤ Θ) :
    ∀ i ≤ n, Y * Λ ^ i ≤ Θ * (16 * Kn * (U + 1)) ^ i := by
  intro i hi
  have hY1 : Y ≤ Θ := hYy.trans hy1
  have hΘ0 : 0 ≤ Θ := le_trans zero_le_one hΘ
  have hU0 : 0 ≤ U := by linarith
  rcases Nat.eq_zero_or_pos i with h0 | hpos
  · subst h0; simpa using hY1
  have hΛ0 : 0 ≤ Λ := by linarith
  have hUS : U + S ≤ 2 * max U S := by grind
  have hmax : (max U S) ^ i ≤ U ^ i + S ^ i := by
    rcases le_total U S with h | h
    · rw [max_eq_right h]; linarith [pow_nonneg hU0 i]
    · rw [max_eq_left h]; linarith [pow_nonneg hS0 i]
  have hΛi : Λ ^ i ≤ (2 * Kn) ^ i * (2 ^ i * (U ^ i + S ^ i)) := by
    calc Λ ^ i ≤ (2 * Kn * (U + S)) ^ i := pow_le_pow_left₀ hΛ0 hΛle i
      _ = (2 * Kn) ^ i * (U + S) ^ i := mul_pow _ _ _
      _ ≤ (2 * Kn) ^ i * (2 * max U S) ^ i :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hUS i)
            (pow_nonneg (by linarith) _)
      _ = (2 * Kn) ^ i * (2 ^ i * (max U S) ^ i) := by rw [mul_pow (2 : ℝ) (max U S) i]
      _ ≤ (2 * Kn) ^ i * (2 ^ i * (U ^ i + S ^ i)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmax (pow_nonneg (by norm_num) _))
            (pow_nonneg (by linarith) _)
  have hYS : Y * ((2 * Kn) ^ i * S ^ i) ≤ Θ := by
    rw [← mul_pow]
    calc Y * (2 * Kn * S) ^ i ≤
          y * (2 * Kn * S) ^ i := mul_le_mul_of_nonneg_right hYy (pow_nonneg (by positivity) _)
      _ ≤ Θ := hsupp i hpos hi
  have hYU : Y * U ^ i ≤ Θ * U ^ i := mul_le_mul_of_nonneg_right hY1 (pow_nonneg hU0 _)
  have hKi : (1 : ℝ) ≤ (2 * Kn) ^ i := one_le_pow₀ (by linarith)
  have hKi0 : (0 : ℝ) ≤ (2 * Kn) ^ i := pow_nonneg (by linarith) _
  calc Y * Λ ^ i ≤
        Y * ((2 * Kn) ^ i * (2 ^ i * (U ^ i + S ^ i))) := mul_le_mul_of_nonneg_left hΛi hY0
    _ = 2 ^ i * ((2 * Kn) ^ i * (Y * U ^ i) + Y * ((2 * Kn) ^ i * S ^ i)) := by ring
    _ ≤ 2 ^ i * ((2 * Kn) ^ i * (Θ * U ^ i) + Θ) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by norm_num) _)
        exact add_le_add (mul_le_mul_of_nonneg_left hYU hKi0) hYS
    _ ≤ 2 ^ i * ((2 * Kn) ^ i * (Θ * U ^ i) + (2 * Kn) ^ i * (Θ * 1 ^ i)) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by norm_num) _)
        rw [one_pow, mul_one]
        have : Θ ≤ (2 * Kn) ^ i * Θ := le_mul_of_one_le_left hΘ0 hKi
        linarith
    _ = Θ * ((4 * Kn) ^ i * (U ^ i + 1 ^ i)) := by
      rw [show (4 : ℝ) * Kn = 2 * (2 * Kn) by ring, mul_pow (2 : ℝ) (2 * Kn) i]; ring
    _ ≤ Θ * ((4 * Kn) ^ i * (U + 1) ^ i) := by
        apply mul_le_mul_of_nonneg_left _ hΘ0
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
        exact pow_add_pow_le hU0 zero_le_one (by omega)
    _ = Θ * (4 * Kn * (U + 1)) ^ i := by rw [← mul_pow]
    _ ≤ Θ * (16 * Kn * (U + 1)) ^ i :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by nlinarith) i) hΘ0

/-- Split row transport with explicit constant `(j + 3)^j`. -/
theorem timeReg_bgTimeData_ring_s_for_3_aux_rowTransportCsplit (j kTop : ℕ) :
    ∀ {a b : ℝ}, a < b → ∀ (f : ℝ → R2 → ℝ) (α : ℝ → R2) (V W : Set R2), IsOpen V → IsOpen W →
    (∀ s ∈ Icc a b, ∀ x ∈ W, x + α s ∈ V) →
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ V) → ContDiffOn ℝ ∞ α (Icc a b) →
    ∀ (A : ℕ → ℕ → ℝ), (∀ p k, 0 ≤ A p k) →
    (∀ p ≤ j, ∀ k ≤ kTop + j, ∀ t ∈ Icc a b,
      Analysis.cnormOn V k (fun x ↦ iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) t) ≤
        ENNReal.ofReal (A p k)) →
    ∀ (Y : ℝ), 0 ≤ Y → (∀ l, 1 ≤ l → l ≤ j →
      ∀ t ∈ Icc a b, ‖iteratedDerivWithin l α (Icc a b) t‖ ≤ Y) →
    ∀ i ≤ j, ∀ k ≤ kTop, ∀ t ∈ Icc a b,
      Analysis.cnormOn W k (fun x ↦ iteratedDerivWithin i (fun s ↦ f s (x + α s)) (Icc a b) t) ≤
        ENNReal.ofReal (((j : ℝ) + 3) ^ j * (A i k + ∑ p ∈ Finset.range i,
          ∑ q ∈ Finset.Icc 1 (i - p), A p (k + q) * (1 + Y) ^ (i - p))) := by
  intro a b hab f α V W hV hW hWV hf hα A hA0 hrows Y hY hαrows i hi k hk t ht
  set Wt : ℕ → ℝ := fun _ ↦ 1 with hWt
  obtain ⟨L, hLlen, hLspec, hLeq⟩ := rowTransportW_ring_s_for_3_aux_reprW hab V W hV f hf α hα hWV i
  have hW0 : ∀ n, 0 < Wt n := fun _ ↦ by rw [hWt]; exact one_pos
  have hαrows' : ∀ l, 1 ≤ l → l ≤ j → ∀ t ∈ Icc a b, ‖iteratedDerivWithin l α (Icc a b) t‖ ≤
      Y * Wt l := fun l h1 h2 t ht ↦ by rw [hWt]; simpa using hαrows l h1 h2 t ht
  set S : ℝ := A i k + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
      A p (k + q) * (1 + Y) ^ (i - p) with hS
  have hY1' : 1 ≤ 1 + Y := by linarith
  have hS0 : 0 ≤ S :=
    add_nonneg (hA0 _ _) (Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦
      mul_nonneg (hA0 _ _) (pow_nonneg (by linarith) _))
  apply BoussinesqBlowup.Analysis.cnormOn_le_of_forall
  intro w' hw' x hx
  have hxt : x + α t ∈ V := hWV t ht x hx
  have hgerm : (fun x ↦ iteratedDerivWithin i (fun s ↦ f s (x + α s)) (Icc a b) t) =ᶠ[𝓝 x]
      fun x ↦
        (L.map fun T ↦ (T.2.2.map fun cl ↦ (iteratedDerivWithin cl.2 α (Icc a b) t) cl.1).prod *
        iteratedDerivWithin T.1 (fun u ↦ iteratedPartialDeriv T.2.1 (f u) (x + α t))
          (Icc a b) t).sum :=
    Filter.eventually_of_mem (hW.mem_nhds hx) fun x' hx' ↦ hLeq x' hx' t ht
  rw [(Filter.EventuallyEq.iteratedPartialDeriv hgerm w').eq_of_nhds]
  have hGsm : ∀ T : ℕ × List (Fin 2) × List (Fin 2 × ℕ),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        iteratedDerivWithin T.1 (fun u ↦ iteratedPartialDeriv T.2.1 (f u) z.2) (Icc a b) z.1)
        (Icc a b ×ˢ V) :=
    fun T ↦ rowTransportOn_ring_s_for_3_aux_dtp hab V hV T.1 _
      (rowTransportOn_ring_s_for_3_aux_pdw V hV T.2.1 f hf)
  have hcutT : ∀ T : ℕ × List (Fin 2) × List (Fin 2 × ℕ), ∃ χ : R2 → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ᶠ y in 𝓝 (x + α t), χ y = 1) ∧
      Layer.EnvSmooth (Icc a b) (fun s y ↦
        χ y * iteratedDerivWithin T.1 (fun u ↦ iteratedPartialDeriv T.2.1 (f u) y) (Icc a b) s) :=
    fun T ↦ rowTransportOn_ring_s_for_3_aux_cut V hV (x + α t) hxt _ (hGsm T)
  choose χ _ hχ1 hχE using hcutT
  have hFsm : ∀ T ∈ L, ContDiff ℝ ∞ (fun y ↦
      (fun y' ↦ χ T y' * iteratedDerivWithin T.1 (fun u ↦
        iteratedPartialDeriv T.2.1 (f u) y') (Icc a b) t) (y + α t)) := by
    intro T _
    exact (timeRows_recip_aux_slice hab _ (hχE T) t ht).comp (contDiff_id.add contDiff_const)
  have hFeq : ∀ T, (fun y ↦
      (fun y' ↦ χ T y' * iteratedDerivWithin T.1 (fun u ↦
        iteratedPartialDeriv T.2.1 (f u) y') (Icc a b) t) (y + α t)) =ᶠ[𝓝 x]
      fun y ↦ iteratedDerivWithin T.1 (fun u ↦ iteratedPartialDeriv T.2.1 (f u) (y + α t))
        (Icc a b) t := by
    intro T
    have hc : ContinuousAt (fun y : R2 ↦ y + α t) x :=
      (continuous_id.add continuous_const).continuousAt
    have := hc.preimage_mem_nhds (hχ1 T)
    exact Filter.mem_of_superset this fun y hy ↦ by grind
  have hsumeq :
      (fun x' ↦
        (L.map fun T ↦ (T.2.2.map fun cl ↦ (iteratedDerivWithin cl.2 α (Icc a b) t) cl.1).prod *
        iteratedDerivWithin T.1 (fun u ↦ iteratedPartialDeriv T.2.1 (f u) (x' + α t)) (Icc a b)
          t).sum) =ᶠ[𝓝 x]
      fun x' ↦
        (L.map fun T ↦ (T.2.2.map fun cl ↦ (iteratedDerivWithin cl.2 α (Icc a b) t) cl.1).prod *
        (fun y ↦
          (fun y' ↦ χ T y' * iteratedDerivWithin T.1 (fun u ↦
            iteratedPartialDeriv T.2.1 (f u) y') (Icc a b) t) (y + α t)) x').sum := by
    have hall : ∀ᶠ x' in 𝓝 x, ∀ T ∈ L,
        (fun y' ↦ χ T y' * iteratedDerivWithin T.1 (fun u ↦
          iteratedPartialDeriv T.2.1 (f u) y') (Icc a b) t) (x' + α t) =
        iteratedDerivWithin T.1 (fun u ↦ iteratedPartialDeriv T.2.1 (f u) (x' + α t))
          (Icc a b) t := by
      have : ∀ T ∈ L, ∀ᶠ x' in 𝓝 x,
          (fun y' ↦ χ T y' * iteratedDerivWithin T.1 (fun u ↦
            iteratedPartialDeriv T.2.1 (f u) y') (Icc a b) t) (x' + α t) =
          iteratedDerivWithin T.1 (fun u ↦ iteratedPartialDeriv T.2.1 (f u) (x' + α t)) (Icc a b)
            t := fun T _ ↦ hFeq T
      exact (Filter.eventually_all_finite (L.finite_toSet)).2 (fun T hT ↦ this T hT) |>.mono
          fun x' h T hT ↦ h T hT
    refine hall.mono fun x' h ↦ ?_
    exact congrArg List.sum (List.map_congr_left fun T hT ↦ by rw [h T hT])
  rw [(Filter.EventuallyEq.iteratedPartialDeriv hsumeq w').eq_of_nhds]
  obtain ⟨-, hpart⟩ := rowTransport_ring_s_for_3_aux_listPartial
    (fun T : ℕ × List (Fin 2) × List (Fin 2 × ℕ) ↦
      (T.2.2.map fun cl ↦ (iteratedDerivWithin cl.2 α (Icc a b) t) cl.1).prod)
    (fun T y ↦
      (fun y' ↦ χ T y' * iteratedDerivWithin T.1 (fun u ↦
        iteratedPartialDeriv T.2.1 (f u) y') (Icc a b) t) (y + α t)) w' L hFsm
  rw [hpart x]
  have hterm : ∀ T ∈ L, |(T.2.2.map fun cl ↦ (iteratedDerivWithin cl.2 α (Icc a b) t) cl.1).prod *
      iteratedPartialDeriv w' (fun y ↦
        (fun y' ↦ χ T y' * iteratedDerivWithin T.1 (fun u ↦
          iteratedPartialDeriv T.2.1 (f u) y') (Icc a b) t) (y + α t)) x|
      ≤ S := by
    intro T hT
    obtain ⟨hpw, hMlen, hcl, hsumI, hwM⟩ := hLspec T hT
    have hm := rowTransportW_ring_s_for_3_aux_monoBoundW α j Y hY Wt hW0 hαrows' t ht T.2.2
        (fun cl h ↦ ⟨(hcl cl h).1, (hcl cl h).2.trans hi⟩)
    have hd : |iteratedPartialDeriv w' (fun y ↦
        (fun y' ↦ χ T y' * iteratedDerivWithin T.1 (fun u ↦
          iteratedPartialDeriv T.2.1 (f u) y') (Icc a b) t) (y + α t)) x|
        ≤ A T.1 (k + T.2.1.length) * Wt T.1 := by
      rw [show A T.1 (k + T.2.1.length) * Wt T.1 = A T.1 (k + T.2.1.length) by rw [hWt]; ring]
      rw [(Filter.EventuallyEq.iteratedPartialDeriv (hFeq T) w').eq_of_nhds]
      have htr := SobolevSpace.Approximation.UpToBoundary.iteratedPartialDeriv_comp_add w'
        (fun y ↦ iteratedDerivWithin T.1 (fun u ↦
          iteratedPartialDeriv T.2.1 (f u) y) (Icc a b) t) (α t) x
      rw [htr]
      have hcommw :
          (fun y ↦ iteratedDerivWithin T.1 (fun u ↦
            iteratedPartialDeriv T.2.1 (f u) y) (Icc a b) t) =ᶠ[𝓝 (x + α t)]
          iteratedPartialDeriv T.2.1 (fun y' ↦
            iteratedDerivWithin T.1 (fun u ↦ f u y') (Icc a b) t) :=
        Filter.eventually_of_mem (hV.mem_nhds hxt) fun y hy ↦
          rowTransportOn_ring_s_for_3_aux_commw hab V hV T.1 t ht T.2.1 f hf y hy
      rw [(Filter.EventuallyEq.iteratedPartialDeriv hcommw w').eq_of_nhds,
          ← congrFun (Analysis.iterPartial_append w' T.2.1 _) (x + α t)]
      have hk' : (w' ++ T.2.1).length ≤ k + T.2.1.length := by simp; omega
      have hrow := hrows T.1 (by omega) (k + T.2.1.length) (by omega) t ht
      exact BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn (hA0 _ _) hrow (w' ++ T.2.1)
          hk' (x + α t) hxt
    have hAS : A T.1 (k + T.2.1.length) * Y ^ T.2.1.length ≤ S := by
      rw [hS]
      have hnn : 0 ≤ ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
          A p (k + q) * (1 + Y) ^ (i - p) :=
        Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦
          mul_nonneg (hA0 _ _) (pow_nonneg (by linarith) _)
      rcases Nat.lt_or_ge T.1 i with hlt | hge
      · have hq1 : 1 ≤ T.2.1.length := by grind
        have hqi : T.2.1.length ≤ i - T.1 := by omega
        have hYq : Y ^ T.2.1.length ≤ (1 + Y) ^ (i - T.1) :=
          (pow_le_pow_left₀ hY (by linarith) _).trans (pow_le_pow_right₀ hY1' hqi)
        have h0 : A T.1 (k + T.2.1.length) * Y ^ T.2.1.length ≤
            A T.1 (k + T.2.1.length) * (1 + Y) ^ (i - T.1) :=
          mul_le_mul_of_nonneg_left hYq (hA0 _ _)
        have h1 : A T.1 (k + T.2.1.length) * (1 + Y) ^ (i - T.1) ≤ ∑ q ∈ Finset.Icc 1 (i - T.1),
            A T.1 (k + q) * (1 + Y) ^ (i - T.1) :=
          Finset.single_le_sum (f := fun q ↦ A T.1 (k + q) * (1 + Y) ^ (i - T.1)) (fun q _ ↦
            mul_nonneg (hA0 _ _) (pow_nonneg (by linarith) _))
            (Finset.mem_Icc.2 ⟨hq1, hqi⟩)
        have h2 : ∑ q ∈ Finset.Icc 1 (i - T.1), A T.1 (k + q) * (1 + Y) ^ (i - T.1) ≤
            ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p), A p (k + q) * (1 + Y) ^ (i - p) :=
          Finset.single_le_sum (f := fun p ↦ ∑ q ∈ Finset.Icc 1 (i - p),
            A p (k + q) * (1 + Y) ^ (i - p))
            (fun p _ ↦ Finset.sum_nonneg fun q _ ↦
              mul_nonneg (hA0 _ _) (pow_nonneg (by linarith) _)) (Finset.mem_range.2 hlt)
        linarith [hA0 i k]
      · have hpi : T.1 = i := le_antisymm (by omega) hge
        have hw0 : T.2.1.length = 0 := by omega
        rw [hpi, hw0, pow_zero, mul_one, add_zero]
        linarith
    have hP1 : (T.2.2.map fun cl ↦ Wt cl.2).prod = 1 := by norm_num
    rw [abs_mul]
    calc |(T.2.2.map fun cl ↦ (iteratedDerivWithin cl.2 α (Icc a b) t) cl.1).prod| *
          |iteratedPartialDeriv w' (fun y ↦
              (fun y' ↦ χ T y' * iteratedDerivWithin T.1 (fun u ↦
                iteratedPartialDeriv T.2.1 (f u) y') (Icc a b) t) (y + α t)) x|
        ≤ (Y ^ T.2.2.length * (T.2.2.map fun cl ↦ Wt cl.2).prod) *
              (A T.1 (k + T.2.1.length) * Wt T.1) :=
          mul_le_mul hm hd (abs_nonneg _) (by positivity)
      _ = A T.1 (k + T.2.1.length) * Y ^ T.2.1.length := by rw [hP1, hWt, hwM]; ring
      _ ≤ S := hAS
  refine (CurlInversion.abs_list_sum_le_length_mul _ _ L hterm).trans ?_
  have hlen : (L.length : ℝ) ≤ ((j : ℝ) + 3) ^ j := by
    have h1 : (L.length : ℝ) ≤ ((i + 3) ^ i : ℕ) := by exact_mod_cast hLlen
    refine h1.trans ?_
    have h2 : ((i + 3) ^ i : ℕ) ≤ (j + 3) ^ j :=
      (Nat.pow_le_pow_left (by omega) i).trans (Nat.pow_le_pow_right (by omega) hi)
    exact_mod_cast h2
  exact mul_le_mul_of_nonneg_right hlen hS0

/-- The steering kinematic row constants are nonnegative. -/
theorem timeReg_bgTimeData_ring_s_for_3_aux_CsteerKinR_nonneg (g : RingGeom) (η : ℝ → ℝ) (j k : ℕ) :
    0 ≤ CsteerKinR g η j k := by
  unfold CsteerKinR; split_ifs with h
  · exact (Classical.choose_spec (ReducedSystem.steer_timeRows_kin g η h j k)).1
  · exact le_rfl

/-- `N^(-2+2β) G ≤ r₀ / 16` under the size hypotheses. -/
theorem timeReg_bgTimeData_ring_s_for_3_aux_relSmall (N β G r₀ : ℝ) (hN : 4 ≤ N)
    (hG : G ≤ N ^ (β / 4))
    (hβ1 : β ≤ 1 / 80) (hr4 : 4 ≤ r₀) : N ^ (-2 + 2 * β) * G ≤ r₀ / 16 := by
  have hN1 : 1 ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have h1 : N ^ (-2 + 2 * β) * G ≤ N ^ (-2 + 2 * β) * N ^ (β / 4) :=
    mul_le_mul_of_nonneg_left hG (Real.rpow_nonneg hN0.le _)
  rw [← Real.rpow_add hN0] at h1
  have h2 : N ^ (-2 + 2 * β + β / 4) ≤ N ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have h3 : N ^ (-1 : ℝ) ≤ 1 / 4 := by
    rw [Real.rpow_neg_one]; exact inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  linarith

/-- The base, steering and swirl constants are at most `cX CprofR³`. -/
theorem timeReg_bgTimeData_ring_s_for_3_aux_ptw (Pr : Profiles) (g : RingGeom)
    (b : Tower.RingBaseParams g) (κc : ℝ) (T : Tower.TowerData g κc Pr)
    (η : ℝ → ℝ) (Ψ X : ℕ → ℝ) (hΨ1 : ∀ i, 1 ≤ Ψ i) (hX0 : ∀ i, 0 ≤ X i) (n m : ℕ)
    (hcap : n + 1 ≤ Tower.m0β (T.pl.P m).β + 2) (cX : ℝ) (hcX1 : 1 ≤ cX)
    (hcXPB : ∑ j' ∈ Finset.range (n + 1),
      (PbaseR T.pl.base.N0 T.pl.base.A0 T.pl.base.Theta0 κc T.pl.Tstar Ψ j' *
      (supUpTo X j' 0 + 1) ^ j' +
        (2 * (Ψ (j' + 1) * (1 + Ψ (j' + 1)) * (1 + X (j' + 1)) ^ (j' + 1)) + 4)) ≤ cX) :
    ∀ j < n + Layer.kmaxβ (T.pl.P m).β + 3,
      (∑ j' ∈ Finset.range (n + 1), CbaseRT Pr g b κc T Ψ X j' j) ≤
        cX * CprofR Pr g b T.pl.base.N0 (fun j' k ↦ CsteerKinR g η j' k) (T.pl.P m).β ^ 3 ∧
      (∑ j' ∈ Finset.range (n + 1), EsteerKinR g b η Ψ X j' j) ≤
        cX * CprofR Pr g b T.pl.base.N0 (fun j' k ↦ CsteerKinR g η j' k) (T.pl.P m).β ^ 3 ∧
      CgamR g b j ≤ cX * CprofR Pr g b T.pl.base.N0 (fun j' k ↦ CsteerKinR g η j' k)
        (T.pl.P m).β ^ 3 := by
  set PB : ℝ := ∑ j' ∈ Finset.range (n + 1),
      (PbaseR T.pl.base.N0 T.pl.base.A0 T.pl.base.Theta0 κc T.pl.Tstar Ψ j' *
      (supUpTo X j' 0 + 1) ^ j' +
        (2 * (Ψ (j' + 1) * (1 + Ψ (j' + 1)) * (1 + X (j' + 1)) ^ (j' + 1)) + 4)) with hPBdef
  set B : ℝ := CprofR Pr g b T.pl.base.N0 (fun j' k ↦ CsteerKinR g η j' k)
      (T.pl.P m).β ^ 3 with hBdef
  set C0 : ℕ → ℝ := fun k ↦ ∑ j' ∈ Finset.range (n + 1), CbaseRT Pr g b κc T Ψ X j' k with hC0def
  set CSt : ℕ → ℝ := fun k ↦ ∑ j' ∈ Finset.range (n + 1), EsteerKinR g b η Ψ X j' k with hCStdef
  set CΓ : ℕ → ℝ := fun k ↦ CgamR g b k with hCΓdef
  have hB1 : 1 ≤ B := by
    rw [hBdef]; exact one_le_pow₀ (one_le_CprofR Pr g b T.pl.base.N0 _ (fun j k ↦
        timeReg_bgTimeData_ring_s_for_3_aux_CsteerKinR_nonneg g η j k) _)
  intro j hj
  change C0 j ≤ cX * B ∧ CSt j ≤ cX * B ∧ CΓ j ≤ cX * B
  have hCp1 : 1 ≤ CprofR Pr g b T.pl.base.N0 (fun j' k ↦ CsteerKinR g η j' k) (T.pl.P m).β :=
    one_le_CprofR Pr g b T.pl.base.N0 _ (fun j k ↦
      timeReg_bgTimeData_ring_s_for_3_aux_CsteerKinR_nonneg g η j k) _
  set Cp := CprofR Pr g b T.pl.base.N0 (fun j' k ↦ CsteerKinR g η j' k) (T.pl.P m).β
  have hCp0 : 0 ≤ Cp := le_trans zero_le_one hCp1
  have hCpB : Cp ≤ B := by
    rw [hBdef]; calc Cp = Cp ^ 1 := (pow_one _).symm
      _ ≤ Cp ^ 3 := pow_le_pow_right₀ hCp1 (by norm_num)
  have hCp2B : Cp ^ 2 ≤ B := by rw [hBdef]; exact pow_le_pow_right₀ hCp1 (by norm_num)
  have hB0 : 0 ≤ B := le_trans zero_le_one hB1
  have hsum : ∀ k ≤ Layer.kmaxβ (T.pl.P m).β + 3 * Tower.m0β (T.pl.P m).β + 8, ∀ j' ≤ n,
      CbaseS Pr g b.ell0 T.pl.base.N0 k j' ≤ Cp ∧ CsteerKinR g η j' k ≤ Cp ∧ CgamR g b k ≤ Cp := by
    intro k hk j' hj'
    have h := summand_le_CprofR Pr g b T.pl.base.N0 (fun j' k ↦ CsteerKinR g η j' k) (fun j k ↦
        timeReg_bgTimeData_ring_s_for_3_aux_CsteerKinR_nonneg g η j k)
      (T.pl.P m).β (k := k) (j' := j') hk (by omega)
    have h1 := CbaseS_nonneg Pr g b.ell0 T.pl.base.N0 k j'
    have h2 := timeReg_bgTimeData_ring_s_for_3_aux_CsteerKinR_nonneg g η j' k
    have h3 := CgamR_nonneg g b k
    exact ⟨by linarith, by linarith, by linarith⟩
  have hjr : j ≤ Layer.kmaxβ (T.pl.P m).β + 3 * Tower.m0β (T.pl.P m).β + 8 := by omega
  refine ⟨?_, ?_, ?_⟩
  · have hterm : ∀ j' ∈ Finset.range (n + 1), CbaseRT Pr g b κc T Ψ X j' j ≤
        (PbaseR T.pl.base.N0 T.pl.base.A0 T.pl.base.Theta0 κc T.pl.Tstar Ψ j' *
          (supUpTo X j' 0 + 1) ^ j' +
          (2 * (Ψ (j' + 1) * (1 + Ψ (j' + 1)) * (1 + X (j' + 1)) ^ (j' + 1)) + 4)) * Cp := by
      intro j' hj'
      have hj'n : j' ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj')
      rw [CbaseRT_eq, CbaseR_eq]
      have hX1 : 0 ≤ (supUpTo X j' 0 + 1) ^ j' :=
        pow_nonneg (by have := le_supUpTo X j' 0; linarith) _
      have hf := CbaseR0_le Pr g b.ell0 T.pl.base.N0 T.pl.base.A0 T.pl.base.Theta0 κc
          T.pl.Tstar Ψ j' j
      have hS := (hsum j hjr j' hj'n).1
      have hP0 := PbaseR_nonneg T.pl.base.N0 T.pl.base.A0 T.pl.base.Theta0 κc T.pl.Tstar Ψ j'
      have hextra :
          0 ≤ (2 * (Ψ (j' + 1) * (1 + Ψ (j' + 1)) * (1 + X (j' + 1)) ^ (j' + 1)) + 4) := by
        have h1 : 0 ≤ Ψ (j' + 1) := le_trans zero_le_one (hΨ1 _); have h2 :=
          hX0 (j' + 1); positivity
      calc CbaseR0 Pr g b.ell0 T.pl.base.N0 T.pl.base.A0 T.pl.base.Theta0 κc T.pl.Tstar Ψ j' j *
            (supUpTo X j' 0 + 1) ^ j'
          ≤ (PbaseR T.pl.base.N0 T.pl.base.A0 T.pl.base.Theta0 κc T.pl.Tstar Ψ j' *
            CbaseS Pr g b.ell0 T.pl.base.N0 j j') *
              (supUpTo X j' 0 + 1) ^ j' := mul_le_mul_of_nonneg_right hf hX1
        _ ≤ (PbaseR T.pl.base.N0 T.pl.base.A0 T.pl.base.Theta0 κc T.pl.Tstar Ψ j' * Cp) *
            (supUpTo X j' 0 + 1) ^ j' :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS hP0) hX1
        _ = (PbaseR T.pl.base.N0 T.pl.base.A0 T.pl.base.Theta0 κc T.pl.Tstar Ψ j' *
            (supUpTo X j' 0 + 1) ^ j') * Cp := by ring
        _ ≤ _ := by nlinarith [mul_nonneg hextra hCp0, mul_nonneg hP0 hX1]
    calc C0 j = ∑ j' ∈ Finset.range (n + 1), CbaseRT Pr g b κc T Ψ X j' j := by rw [hC0def]
      _ ≤ ∑ j' ∈ Finset.range (n + 1),
          (PbaseR T.pl.base.N0 T.pl.base.A0 T.pl.base.Theta0 κc T.pl.Tstar Ψ j' *
            (supUpTo X j' 0 + 1) ^ j' +
              (2 * (Ψ (j' + 1) * (1 + Ψ (j' + 1)) * (1 + X (j' + 1)) ^ (j' + 1)) + 4)) * Cp :=
          Finset.sum_le_sum hterm
      _ = PB * Cp := by rw [hPBdef, Finset.sum_mul]
      _ ≤ cX * B := mul_le_mul hcXPB hCpB hCp0 (le_trans zero_le_one hcX1)
  · have hterm : ∀ j' ∈ Finset.range (n + 1), EsteerKinR g b η Ψ X j' j ≤
        (PbaseR T.pl.base.N0 T.pl.base.A0 T.pl.base.Theta0 κc T.pl.Tstar Ψ j' *
          (supUpTo X j' 0 + 1) ^ j' +
          (2 * (Ψ (j' + 1) * (1 + Ψ (j' + 1)) * (1 + X (j' + 1)) ^ (j' + 1)) + 4)) * B := by
      intro j' hj'
      have hj'n : j' ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj')
      have hS : CsteerKinR g η j' j ≤ Cp := (hsum j hjr j' hj'n).2.1
      have hG := (hsum (j + j' + 2) (by omega) j' hj'n).2.2
      have hΨ0 : 0 ≤ Ψ (j' + 1) := le_trans zero_le_one (hΨ1 _)
      have hQ0 : 0 ≤ Ψ (j' + 1) * (1 + Ψ (j' + 1)) * (1 + X (j' + 1)) ^ (j' + 1) := by
        have := hX0 (j' + 1); positivity
      have hP0 := PbaseR_nonneg T.pl.base.N0 T.pl.base.A0 T.pl.base.Theta0 κc T.pl.Tstar Ψ j'
      have hX1 : 0 ≤ (supUpTo X j' 0 + 1) ^ j' :=
        pow_nonneg (by have := le_supUpTo X j' 0; linarith) _
      have h1G : 1 + CgamR g b (j + j' + 2) ≤ 2 * Cp := by linarith
      unfold EsteerKinR
      have hA : CsteerKinR g η j' j * Ψ (j' + 1) * (1 + Ψ (j' + 1)) * (1 + X (j' + 1)) ^ (j' + 1) *
          (1 + CgamR g b (j + j' + 2))
          ≤ 2 * (Ψ (j' + 1) * (1 + Ψ (j' + 1)) * (1 + X (j' + 1)) ^ (j' + 1)) * B := by
        calc _ = (Ψ (j' + 1) * (1 + Ψ (j' + 1)) * (1 + X (j' + 1)) ^ (j' + 1)) *
              (CsteerKinR g η j' j * (1 + CgamR g b (j + j' + 2))) := by ring
          _ ≤ (Ψ (j' + 1) * (1 + Ψ (j' + 1)) * (1 + X (j' + 1)) ^ (j' + 1)) * (Cp * (2 * Cp)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hS h1G (by linarith [CgamR_nonneg g b (j + j' + 2)]) hCp0) hQ0
          _ = 2 * (Ψ (j' + 1) * (1 + Ψ (j' + 1)) * (1 + X (j' + 1)) ^ (j' + 1)) * Cp ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hCp2B (by positivity)
      nlinarith [mul_nonneg hP0 hX1, hB0]
    calc CSt j = ∑ j' ∈ Finset.range (n + 1), EsteerKinR g b η Ψ X j' j := by rw [hCStdef]
      _ ≤ ∑ j' ∈ Finset.range (n + 1),
          (PbaseR T.pl.base.N0 T.pl.base.A0 T.pl.base.Theta0 κc T.pl.Tstar Ψ j' *
            (supUpTo X j' 0 + 1) ^ j' +
              (2 * (Ψ (j' + 1) * (1 + Ψ (j' + 1)) * (1 + X (j' + 1)) ^ (j' + 1)) + 4)) * B :=
          Finset.sum_le_sum hterm
      _ = PB * B := by rw [hPBdef, Finset.sum_mul]
      _ ≤ cX * B := mul_le_mul_of_nonneg_right hcXPB hB0
  · have hG := (hsum j hjr 0 (Nat.zero_le _)).2.2
    calc CΓ j = CgamR g b j := by rw [hCΓdef]
      _ ≤ B := hG.trans hCpB
      _ = 1 * B := (one_mul _).symm
      _ ≤ cX * B := mul_le_mul_of_nonneg_right hcX1 hB0

end SolutionConstruction
end Ring
end EulerBlowup
