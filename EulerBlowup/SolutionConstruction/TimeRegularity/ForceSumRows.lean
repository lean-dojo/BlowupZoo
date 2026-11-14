/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Kit.ParamLinearOp
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.DesignedResidual.UniformRows
import EulerBlowup.SolutionConstruction.LayerRows.FanBridgeRows.LayerGradients
import EulerBlowup.SolutionConstruction.TimeRegularity.ForceRowsBase
import EulerBlowup.Steering.TimeRows

public import EulerBlowup.SolutionConstruction.TimeRegularity.ForceSumRows.DesignedFields
public import EulerBlowup.Layer.TimeRates.Total

/-!
# Rows of the force sum

The swirl and vorticity layer forces `FlayerGam` and `FlayerOm` of a tower layer have time rows of
size `L^(p+1) (M + 2) N^(-1/4)`, and the tail envelope of the layer forces is eventually at most
`Cp N_m^(-1/16)` (`forceSumRows_exist_order_s_unq_4_aux_tailEnvelope`). Summable tail bounds for
the layers with `m0 ≥ 2j + k + 2` then give the time rows of the summed force at every order
(`forceSumRows_exist_order`). The designed fields of Lemma 7.51 and the smoothness of the residuals
are in `EulerBlowup.SolutionConstruction.TimeRegularity.ForceSumRows.DesignedFields`.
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
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {pde : Tower.PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {b : Tower.RingBaseParams g}

/-- The time derivatives of a field that vanishes before `t₀` are zero before `t₀`. -/
private theorem forceSumRows_exist_order_s_tr_3_aux_dtjBefore (F : ℝ → R2 → ℝ)
    (t₀ t : ℝ) (htt : t < t₀)
    (hF : ∀ τ, τ < t₀ → ∀ y, F τ y = 0) (i : ℕ) : SolutionConstruction.Designed.dtj i F t =
      fun _ ↦ 0 := by
  funext y
  simp only [SolutionConstruction.Designed.dtj]
  have hev : (fun s ↦ F s y) =ᶠ[nhdsWithin t (Ici 0)] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htt)] with s hs
    exact hF s hs y
  rw [hev.iteratedDerivWithin_eq (hF t htt y)]
  simp

/-- Summable tail bounds for the swirl forces `fG m / r` of the layers with `m0 ≥ 2j + k + 2`. -/
private theorem forceSumRows_exist_order_s_tr_3_aux_tailGamJ_of (NStar Cr Cg : ℝ → ℝ) (thr4 : ℝ → ℝ)
    (Kc : Tower.ThrConsts)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) (j k : ℕ)
    (fG : ℕ → ℝ → R2 → ℝ) {ρ : ℝ} (hρ : ρ < g.r₀ / 2)
    (hvan : ∀ m, ∀ τ ∈ Ico 0 T.pl.Tstar, ∀ y : R2, ρ < ‖y‖ → fG m τ y = 0)
    (hbefore : ∀ m τ, τ < T.pl.tIn m → ∀ y, fG m τ y = 0)
    (hslice : ∀ m, ∀ t ∈ Ico 0 T.pl.Tstar,
      ContDiff ℝ ∞ (SolutionConstruction.Designed.dtj j (fG m) t))
    (hjointQ : ∀ m, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      SolutionConstruction.Designed.dtj j (fun τ y ↦ fG m τ y / g.rad y) z.1 z.2)
      (Ico 0 T.pl.Tstar ×ˢ univ))
    (htin0 : ∀ m, 1 ≤ m → 0 ≤ T.pl.tIn m)
    (hSup : ∃ n₀ : ℕ, ∃ Cp : ℝ, 0 ≤ Cp ∧ ∃ B : ℕ → ℝ, (∀ m, 0 ≤ B m) ∧
      (∀ m, n₀ < m → B m ≤ Cp * T.pl.N m ^ (-(1 / 16 : ℝ))) ∧
      ∀ m, 1 ≤ m → (2 * (j : ℝ) + (k : ℝ) + 2) ≤ (T.pl.P m).m0 → ∀ t ∈ Ico 0 T.pl.Tstar,
        T.pl.tIn m < t →
        ∃ (a H : ℝ) (F : ℝ → R2 → ℝ) (A : ℕ → ℕ → ℝ) (Na : ℝ),
          T.pl.tIn m ≤ a ∧ a < t ∧ t < H ∧
          ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a H ×ˢ univ) ∧
          ContDiffOn ℝ ∞ (fun s ↦ -T.node m s) (Icc a H) ∧
          (∀ τ ∈ Icc a H, ∀ y : R2, fG m τ y = F τ (y + -T.node m τ)) ∧
          (∀ p k', 0 ≤ A p k') ∧ 0 ≤ Na ∧
          (∀ p ≤ j, ∀ k' ≤ k + j, ∀ τ ∈ Icc a H,
            Analysis.cnorm k' (fun x ↦ iteratedDerivWithin p (fun s ↦ F s x) (Icc a H) τ) ≤
              ENNReal.ofReal (A p k')) ∧
          (∀ l, 1 ≤ l → l ≤ j → ∀ τ ∈ Icc a H,
            ‖iteratedDerivWithin l (fun s ↦ -T.node m s) (Icc a H) τ‖ ≤ Na) ∧
          (∑ p ∈ Finset.range (j + 1), ∑ q ∈ Finset.range (j + 1), A p (k + q)) *
            (1 + Na) ^ j ≤ B m) :
    ∃ tailGam : ℕ → ℝ, (∀ m, 0 ≤ tailGam m) ∧ Summable tailGam ∧
      ∀ m, 1 ≤ m → (2 * (j : ℝ) + (k : ℝ) + 2) ≤ (T.pl.P m).m0 → ∀ t ∈ Ico 0 T.pl.Tstar,
        Analysis.cnorm k (SolutionConstruction.Designed.dtj j (fun τ y ↦ fG m τ y / g.rad y) t) ≤
          ENNReal.ofReal (tailGam m) := by
  obtain ⟨n₀, Cp, hCp0, B, hB0, hBle, hSup⟩ := hSup
  obtain ⟨Crt, hCrt0, hrt⟩ := forceSumRows_exist_order_s_tr_3_aux_fixedRowsJ j k
  obtain ⟨Cq, hCq0, hq⟩ := forceSumRows_exist_order_s_tr_3_aux_quotJ g k hρ
  refine ⟨fun m ↦ Cq * (Crt * B m), fun m ↦ by have := hB0 m; positivity, ?_, ?_⟩
  · have hs := forceSumRows_exist_order_s_tr_3_aux_summable16 NStar Cr Cg thr4 Kc hNring hCg T hT n₀
        Cp hCp0 B hB0 hBle
    exact hs.mul_left (Cq * Crt) |>.congr fun m ↦ by ring
  intro m hm hm0 t ht
  have hpast : ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t →
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j (fun τ y ↦ fG m τ y / g.rad y) t) ≤
        ENNReal.ofReal (Cq * (Crt * B m)) := by
    intro t ht htin
    obtain ⟨a, H, F, A, Na, haI, hat, htH, hF, hα, hid, hA0, hNa0, hrows, hNa, henv⟩ :=
      hSup m hm hm0 t ht htin
    have ha0 : 0 ≤ a := (htin0 m hm).trans haI
    have h1 := hrt (hat.trans htH) (fG m) F (fun s ↦ -T.node m s) hF hα hid A hA0 hrows Na hNa0 hNa
        ha0 t ⟨hat, htH⟩ j le_rfl k
      le_rfl
    have h2 : Analysis.cnorm k (SolutionConstruction.Designed.dtj j (fG m) t) ≤
        ENNReal.ofReal (Crt * B m) :=
      h1.trans (ENNReal.ofReal_le_ofReal (by nlinarith))
    exact hq T.pl.Tstar (fG m) (hvan m) j t ht (hslice m t ht) (Crt * B m)
        (by have := hB0 m; positivity) h2
  rcases lt_trichotomy t (T.pl.tIn m) with hlt | heq | hgt
  · have hz := forceSumRows_exist_order_s_tr_3_aux_dtjBefore (fun τ y ↦ fG m τ y / g.rad y)
        (T.pl.tIn m) t hlt
      (fun τ hτ y ↦ by show fG m τ y / g.rad y = 0; rw [hbefore m τ hτ y, zero_div]) j
    rw [hz]
    exact (SolutionConstruction.designed_residual_rows_zero_aux_cnorm_zero k).trans
        (ENNReal.ofReal_le_ofReal (by have := hB0 m; positivity))
  · subst heq
    exact forceSumRows_exist_s_tr_2_aux_edge _ (hjointQ m) k _
        (by have := hB0 m; positivity) _ ht hpast
  · exact hpast t ht hgt

/-- Summable tail bounds for the vorticity forces `fO m` of the layers with `m0 ≥ 2j + k + 2`. -/
private theorem forceSumRows_exist_order_s_tr_3_aux_tailOmJ_of (NStar Cr Cg : ℝ → ℝ) (thr4 : ℝ → ℝ)
    (Kc : Tower.ThrConsts)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) (j k : ℕ)
    (fO : ℕ → ℝ → R2 → ℝ) (V : Set R2) (hVo : IsOpen V) {R ρ : ℝ} (hρR : ρ < R)
    (hvan : ∀ m, ∀ τ ∈ Ico 0 T.pl.Tstar, ∀ y : R2, ρ < ‖y‖ → fO m τ y = 0)
    (hbefore : ∀ m τ, τ < T.pl.tIn m → ∀ y, fO m τ y = 0)
    (hjoint : ∀ m, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      SolutionConstruction.Designed.dtj j (fO m) z.1 z.2)
      (Ico 0 T.pl.Tstar ×ˢ univ))
    (htin0 : ∀ m, 1 ≤ m → 0 ≤ T.pl.tIn m)
    (hSup : ∃ n₀ : ℕ, ∃ Cp : ℝ, 0 ≤ Cp ∧ ∃ B : ℕ → ℝ, (∀ m, 0 ≤ B m) ∧
      (∀ m, n₀ < m → B m ≤ Cp * T.pl.N m ^ (-(1 / 16 : ℝ))) ∧
      ∀ m, 1 ≤ m → (2 * (j : ℝ) + (k : ℝ) + 2) ≤ (T.pl.P m).m0 → ∀ t ∈ Ico 0 T.pl.Tstar,
        T.pl.tIn m < t →
        ∃ (a H : ℝ) (F : ℝ → R2 → ℝ) (A : ℕ → ℕ → ℝ) (Na : ℝ),
          T.pl.tIn m ≤ a ∧ a < t ∧ t < H ∧ H < T.pl.Tstar ∧
          (∀ s ∈ Icc a H, ∀ x ∈ Metric.ball (0 : R2) R, x + -T.node m s ∈ V) ∧
          ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a H ×ˢ V) ∧
          ContDiffOn ℝ ∞ (fun s ↦ -T.node m s) (Icc a H) ∧
          (∀ τ ∈ Icc a H, ∀ y ∈ Metric.ball (0 : R2) R, fO m τ y = F τ (y + -T.node m τ)) ∧
          (∀ p k', 0 ≤ A p k') ∧ 0 ≤ Na ∧
          (∀ p ≤ j, ∀ k' ≤ k + j, ∀ τ ∈ Icc a H,
            Analysis.cnormOn V k' (fun x ↦ iteratedDerivWithin p (fun s ↦ F s x) (Icc a H) τ) ≤
              ENNReal.ofReal (A p k')) ∧
          (∀ l, 1 ≤ l → l ≤ j → ∀ τ ∈ Icc a H,
            ‖iteratedDerivWithin l (fun s ↦ -T.node m s) (Icc a H) τ‖ ≤ Na) ∧
          (∑ p ∈ Finset.range (j + 1), ∑ q ∈ Finset.range (j + 1), A p (k + q)) *
            (1 + Na) ^ j ≤ B m) :
    ∃ tailOm : ℕ → ℝ, (∀ m, 0 ≤ tailOm m) ∧ Summable tailOm ∧
      ∀ m, 1 ≤ m → (2 * (j : ℝ) + (k : ℝ) + 2) ≤ (T.pl.P m).m0 → ∀ t ∈ Ico 0 T.pl.Tstar,
        Analysis.cnorm k (SolutionConstruction.Designed.dtj j (fO m) t) ≤
          ENNReal.ofReal (tailOm m) := by
  obtain ⟨n₀, Cp, hCp0, B, hB0, hBle, hSup⟩ := hSup
  obtain ⟨Crt, hCrt0, hrt⟩ := forceSumRows_exist_order_s_tr_3_aux_fixedRowsOnJ j k
  refine ⟨fun m ↦ Crt * B m, fun m ↦ by have := hB0 m; positivity, ?_, ?_⟩
  · have hs := forceSumRows_exist_order_s_tr_3_aux_summable16 NStar Cr Cg thr4 Kc hNring hCg T hT n₀
        Cp hCp0 B hB0 hBle
    exact hs.mul_left Crt
  intro m hm hm0 t ht
  have hpast : ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t →
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j (fO m) t) ≤
        ENNReal.ofReal (Crt * B m) := by
    intro t ht htin
    obtain ⟨a, H, F, A, Na, haI, hat, htH, hHT, hWV, hF, hα, hid, hA0, hNa0, hrows, hNa, henv⟩ :=
      hSup m hm hm0 t ht htin
    have ha0 : 0 ≤ a := (htin0 m hm).trans haI
    have hvan' : ∀ τ ∈ Icc a H, ∀ y : R2, ρ < ‖y‖ → fO m τ y = 0 :=
      fun τ hτ y hy ↦ hvan m τ ⟨ha0.trans hτ.1, lt_of_le_of_lt hτ.2 hHT⟩ y hy
    have h1 := hrt (hat.trans htH) (fO m) F (fun s ↦ -T.node m s) V R ρ hVo hρR hWV hF hα hid hvan'
        A hA0 hrows Na hNa0 hNa
      ha0 t ⟨hat, htH⟩ j le_rfl k le_rfl
    exact h1.trans (ENNReal.ofReal_le_ofReal (by nlinarith))
  rcases lt_trichotomy t (T.pl.tIn m) with hlt | heq | hgt
  · have hz := forceSumRows_exist_order_s_tr_3_aux_dtjBefore (fO m) (T.pl.tIn m) t hlt
        (fun τ hτ y ↦ hbefore m τ hτ y) j
    rw [hz]
    exact (SolutionConstruction.designed_residual_rows_zero_aux_cnorm_zero k).trans
        (ENNReal.ofReal_le_ofReal (by have := hB0 m; positivity))
  · subst heq
    exact forceSumRows_exist_s_tr_2_aux_edge _ (hjoint m) k _
        (by have := hB0 m; positivity) _ ht hpast
  · exact hpast t ht hgt

/-- Time rows of the swirl layer force `FlayerGam` of a tower layer, of size
`L^(p+1) (M + 2) N^(-1/4)`. -/
private theorem forceSumRows_exist_order_s_tr_3_aux_towerRowsGam (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (hCr0 : ∀ β : ℝ, 0 < β → 0 < Cr β)
    (hNforceR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrForceRing g K hK Pr β (Cr β) (hCr0 β hβ).le χ₀ hχ ≤ NStar β)
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (m : ℕ) (hm : 1 ≤ m) (H : ℝ) (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m H))
    (K₄ : Layer.S4Const)
    (hRH : Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β))
    (hGl : Layer.S4GlobalHypRing (T.nbg m H) (T.pl.P m) K₄) (hA : Layer.AmpBound (T.pl.P m) R)
    (hRtil : ∀ t ∈ Icc (T.nbg m H).tIn (T.nbg m H).τ, t ≤ (T.nbg m H).tIn + (T.pl.N (m - 1))⁻¹ →
      ‖R.Rtil t (T.nbg m H).tIn‖ ≤ Real.exp 3)
    (hNprev : (T.pl.N (m - 1))⁻¹ ≤ 2 / (T.nbg m H).sigma κc)
    (j : ℕ) (L : ℝ) (hBT : Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m H) K₄ j L)
    (hNL : T.pl.N (m - 1) ≤ L) :
    Layer.EnvSmooth (Icc (T.nbg m H).tIn (T.nbg m H).τ)
      (Layer.FlayerGam K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀) ∧
    (∀ s ∈ Icc (T.nbg m H).tIn (T.nbg m H).τ, ∀ x ∉ Metric.closedBall (0 : R2) (2 * g.R₀),
      Layer.FlayerGam K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s x = 0) ∧
    ∀ p ≤ j, p ≤ (T.pl.P m).m0 → ∀ k' ≤ (T.pl.P m).m0 - p, ∀ t ∈ Icc (T.nbg m H).tIn (T.nbg m H).τ,
      Analysis.cnorm k' (fun x ↦ iteratedDerivWithin p (fun s ↦
        Layer.FlayerGam K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s x)
        (Icc (T.nbg m H).tIn (T.nbg m H).τ) t) ≤
        ENNReal.ofReal (L ^ (p + 1) * ((((T.pl.P m).M : ℝ) + 2) * T.pl.N m ^ (-(1 / 4 : ℝ)))) := by
  have hβ : 0 < (T.pl.P m).β := (T.pl.P m).β_pos
  have hNm : T.pl.N m = (T.pl.P m).N := by simp [Tower.TowerData.N]; omega
  have hpN : Layer.NthrForceRing g K hK Pr (T.pl.P m).β (Cr (T.pl.P m).β) (hCr0 _ hβ).le χ₀ hχ ≤
      (T.pl.P m).N :=
    ((hNforceR _ hβ).trans (hT.thresholds m hm)).trans (le_of_eq hNm)
  obtain ⟨hEnv, hzero⟩ := Layer.FlayerGam_dt_admSrc_ring_s_unq_4_aux_core g K hK Pr (T.pl.P m).β
      (Cr (T.pl.P m).β) (hCr0 _ hβ).le χ₀ hχ
    (T.pl.P m) rfl hpN R K₄ (T.pl.N (m - 1)) hRH hGl hA hRtil hNprev
  refine ⟨hEnv, hzero, fun p hp hpm k' hk' t ht ↦ ?_⟩
  have h := Layer.nthrForceRing_spec g K hK Pr (T.pl.P m).β (Cr (T.pl.P m).β) (hCr0 _ hβ).le χ₀ hχ
      (T.pl.P m) rfl hpN R K₄
    (T.pl.N (m - 1)) hRH hGl hA hRtil hNprev j L hBT hNL p hp hpm t ht
  rw [← hNm] at h
  exact ((Kit.integral_iteratedDerivWithin_comm_aux_mono hk' _).trans le_self_add).trans h

/-- The derivatives of `-node m` up to order `j + 1` are at most `K₄.P ∑_(i ≤ j) L^i`. -/
private theorem forceSumRows_exist_order_s_tr_3_aux_nodeRows (T : Tower.TowerData g κc Pr)
    (m : ℕ) (H : ℝ)
    (K₄ : Layer.S4Const) (j : ℕ) (L : ℝ)
    (hL : 0 ≤ L) (hBT : Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m H) K₄ j L) {a : ℝ}
    (ha : T.pl.tIn m ≤ a) (haH : a < H) :
    ContDiffOn ℝ ∞ (fun s ↦ -T.node m s) (Icc a H) ∧
    ∀ l, 1 ≤ l → l ≤ j + 1 → ∀ τ ∈ Icc a H,
      ‖iteratedDerivWithin l (fun s ↦ -T.node m s) (Icc a H) τ‖ ≤
        K₄.P * ∑ i ∈ Finset.range (j + 1), L ^ i := by
  have hxc : ∀ t ∈ Icc (T.pl.tIn m) H, (T.nbg m H).xc t = T.node m t := by
    intro t ht
    simp [Tower.TowerData.nbg, min_eq_left ht.2, max_eq_left ht.1]
  have hsm0 : ContDiffOn ℝ ∞ (T.nbg m H).xc (Icc (T.pl.tIn m) H) := hBT.smoothXc
  have hsm : ContDiffOn ℝ ∞ (T.node m) (Icc (T.pl.tIn m) H) := hsm0.congr fun t ht ↦ (hxc t ht).symm
  have hsub : Icc a H ⊆ Icc (T.pl.tIn m) H := Icc_subset_Icc ha le_rfl
  refine ⟨(hsm.mono hsub).neg, fun l hl1 hlj τ hτ ↦ ?_⟩
  rw [iteratedDerivWithin_fun_neg, norm_neg,
    iteratedDerivWithin_Icc_subset (f := T.node m) (i := l) haH ha le_rfl hsm hτ,
    ← iteratedDerivWithin_congr (s := Icc (T.pl.tIn m) H) (f := (T.nbg m H).xc)
      (g := T.node m) hxc (hsub hτ)]
  obtain ⟨i, rfl⟩ : ∃ i, l = i + 1 := ⟨l - 1, by omega⟩
  have h := hBT.dtXc i (by omega) τ (hsub hτ)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (le_trans zero_le_one K₄.P_one))
  exact Finset.single_le_sum (f := fun i ↦ L ^ i) (fun i _ ↦ pow_nonneg hL i)
      (Finset.mem_range.2 (by omega))

/-- The node and force row bounds that feed the transport of the swirl layer force. -/
private theorem forceSumRows_exist_order_s_tr_3_aux_supGamCore (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (hCr0 : ∀ β : ℝ, 0 < β → 0 < Cr β)
    (hNrateR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrRatesRing g K hK Pr β (Cr β) (hCr0 β hβ).le χ₀ hχ ≤ NStar β)
    (hNforceR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrForceRing g K hK Pr β (Cr β) (hCr0 β hβ).le χ₀ hχ ≤ NStar β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (j k m : ℕ) (hm : 1 ≤ m)
    (hm0 : (2 * (j : ℝ) + (k : ℝ) + 2) ≤ (T.pl.P m).m0) (L : ℝ) (hL0 : 0 ≤ L)
    (hNL : T.pl.N (m - 1) ≤ L)
    (hbgm : ∀ k₁ : ℕ, m ≤ k₁ →
      ∀ t' ∈ T.pl.I k₁,
        ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
      T.IsKinOnRing m t' R → Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
      Layer.AmpBound (T.pl.P m) R →
      Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
      Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ j L)
    (hburn : ∀ s : ℝ, T.pl.t m ≤ s → s < T.pl.Tstar →
      ∀ R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m s), T.IsKinOnRing m s R →
      (∀ t ∈ Icc (T.pl.tIn m) s, t ≤ T.pl.tIn m + (T.pl.N (m - 1))⁻¹ →
        ‖R.Rtil t (T.pl.tIn m)‖ ≤ Real.exp 3) ∧
      (T.pl.N (m - 1))⁻¹ ≤ 2 / (T.nbg m s).sigma κc)
    (hzero : ∀ τ ∈ Ico 0 T.pl.Tstar, ∀ y : R2, g.R₀ + 1e-7 * g.r₀ < ‖y‖ →
      Tower.fGamma T.GamBar T.vSt (Designed.vL T) (Designed.GamL T) m τ y = 0)
    (htin0 : 0 ≤ T.pl.tIn m) (t : ℝ) (ht : t ∈ Ico 0 T.pl.Tstar) (htin : T.pl.tIn m < t) :
    ∃ (a H : ℝ) (F : ℝ → R2 → ℝ) (A : ℕ → ℕ → ℝ) (Na : ℝ),
      T.pl.tIn m ≤ a ∧ a < t ∧ t < H ∧ H < T.pl.Tstar ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a H ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun s ↦ -T.node m s) (Icc a H) ∧
      (∀ τ ∈ Icc a H, ∀ y : R2,
        Tower.fGamma T.GamBar T.vSt (Designed.vL T) (Designed.GamL T) m τ y =
        F τ (y + -T.node m τ)) ∧
      (∀ p k', 0 ≤ A p k') ∧ 0 ≤ Na ∧
      (∀ p ≤ j, ∀ k' ≤ k + j, ∀ τ ∈ Icc a H,
        Analysis.cnorm k' (fun x ↦ iteratedDerivWithin p (fun s ↦ F s x) (Icc a H) τ) ≤
          ENNReal.ofReal (A p k')) ∧
      (∀ l, 1 ≤ l → l ≤ j → ∀ τ ∈ Icc a H,
        ‖iteratedDerivWithin l (fun s ↦ -T.node m s) (Icc a H) τ‖ ≤ Na) ∧
      (∀ p k', A p k' ≤ L ^ (p + 1) * ((((T.pl.P m).M : ℝ) + 2) * T.pl.N m ^ (-(1 / 4 : ℝ)))) ∧
      Na = (T.pl.P m).gauge (Cr (T.pl.P m).β) * ∑ i ∈ Finset.range (j + 1), L ^ i := by
  have hNm : T.pl.N m = (T.pl.P m).N := by simp [Tower.TowerData.N]; omega
  have hm0' : 2 * j + k + 2 ≤ (T.pl.P m).m0 := by exact_mod_cast hm0
  have hfin := Tstar_finite NStar Cr Cg T hT
  obtain ⟨n, hnI, hnlt⟩ := layerRes_frame_stage_aux NStar Cr Cg T hT t ht
  obtain ⟨H, k₁, htH, hHT, hk₁, hHI, htmH, hst⟩ : ∃ H : ℝ, ∃ k₁ : ℕ, t < H ∧ H < T.pl.Tstar ∧
      m ≤ k₁ ∧ H ∈ T.pl.I k₁ ∧
      T.pl.t m ≤ H ∧ T.StagePDEAtRing Cr m H := by
    by_cases hmn : m ≤ n
    · have hT1 : T.pl.t (n + 1) < T.pl.Tstar := hfin.2.1 (n + 1)
      have hI : (t + T.pl.t (n + 1)) / 2 ∈ T.pl.I n := ⟨by linarith [hnI.1], by linarith⟩
      obtain ⟨-, -, hst, -, -⟩ := hT.older n (by omega) _ hI m hm hmn
      have htm : T.pl.t m ≤ T.pl.t n :=
        (hT.state (n + 1) (by omega)).1.t_mono.monotoneOn (by simp; omega) (by simp) hmn
      exact ⟨(t + T.pl.t (n + 1)) / 2, n, by linarith, by linarith, hmn, hI,
          by linarith [hnI.1], hst⟩
    · have hm1 : m = n + 1 := by
        by_contra h
        have : T.pl.t (n + 1) ≤ T.pl.tIn m :=
          (hT.state (m - 1) (by omega)).1.t_mono.monotoneOn (by simp; omega) (by simp) (by omega)
        linarith
      have hmono2 : T.pl.t m ≤ T.pl.t (m + 1) :=
        (hT.state (m + 1) (by omega)).1.t_mono.monotoneOn (by simp) (by simp) (by omega)
      have hmT : T.pl.t m < T.pl.Tstar := hfin.2.1 m
      obtain ⟨-, -, hst, -, -⟩ := hT.older m hm (T.pl.t m) ⟨le_rfl, hmono2⟩ m hm le_rfl
      exact ⟨T.pl.t m, m, by rw [hm1]; exact hnlt, hmT, le_rfl, ⟨le_rfl, hmono2⟩, le_rfl, hst⟩
  obtain ⟨Rb, hRbkin, hAmp, Kc', hRH, hGl, -⟩ := hst
  obtain ⟨K', hK'P, -, -, -, hNK', -, hRH', hGl'⟩ :=
    fanBridge_E_rows_s_cyl_1_aux_kinConst_raise (T.pl.P m) Rb Kc' (T.pl.N (m - 1))
      (Cr (T.pl.P m).β) hRH hGl
  have hBT := hbgm k₁ hk₁ H hHI Rb K' hRbkin hRH' hAmp hGl' hNK'
  obtain ⟨hRtil, hNprev⟩ := hburn H htmH hHT Rb hRbkin
  have etIn : (T.nbg m H).tIn = T.pl.tIn m := rfl
  have eτ : (T.nbg m H).τ = H := rfl
  obtain ⟨hEnv, hzF, hrows⟩ :=
    forceSumRows_exist_order_s_tr_3_aux_towerRowsGam NStar Cr Cg K hK χ₀ hχ hCr0
        hNforceR T hT m hm H
    Rb K' hRH' hGl' hAmp (by rw [etIn, eτ]; exact hRtil) (by exact hNprev) j L hBT hNL
  rw [etIn, eτ] at hEnv hzF hrows
  obtain ⟨F, hF⟩ : ∃ F : ℝ → R2 → ℝ, F = Layer.FlayerGam K Pr (T.pl.P m) Rb (T.pl.N (m - 1)) χ₀ :=
    ⟨_, rfl⟩
  have hEnvC : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc (T.pl.tIn m) H ×ˢ univ) := by
    rw [hF]; exact hEnv
  have hzF' : ∀ s ∈ Icc (T.pl.tIn m) H, ∀ x ∉ Metric.closedBall (0 : R2) (2 * g.R₀), F s x = 0 := by
    rw [hF]; exact hzF
  have hrows' : ∀ p ≤ j, p ≤ (T.pl.P m).m0 → ∀ k' ≤ (T.pl.P m).m0 - p, ∀ t ∈ Icc (T.pl.tIn m) H,
      Analysis.cnorm k' (fun x ↦ iteratedDerivWithin p (fun s ↦ F s x) (Icc (T.pl.tIn m) H) t) ≤
        ENNReal.ofReal (L ^ (p + 1) * ((((T.pl.P m).M : ℝ) + 2) * T.pl.N m ^ (-(1 / 4 : ℝ)))) := by
          rw [hF]; exact hrows
  have haI : T.pl.tIn m ≤ (T.pl.tIn m + t) / 2 := by linarith
  have hat : (T.pl.tIn m + t) / 2 < t := by linarith
  have haH : (T.pl.tIn m + t) / 2 < H := hat.trans htH
  obtain ⟨hα, hNa⟩ := forceSumRows_exist_order_s_tr_3_aux_nodeRows T m H K' j L hL0 hBT haI haH
  have hxc : ∀ τ ∈ Icc (T.pl.tIn m) H, (T.nbg m H).xc τ = T.node m τ := by
    intro τ hτ; simp [Tower.TowerData.nbg, min_eq_left hτ.2, max_eq_left hτ.1]
  have hnode : ∀ τ ∈ Icc (T.pl.tIn m) H, ‖T.node m τ‖ ≤ g.R₀ / 2 := fun τ hτ ↦ by
    rw [← hxc τ hτ]; exact hRH.wf.node_ok τ hτ
  have hOmW : ∀ τ' : ℝ, ∀ t₁ ∈ Icc (T.pl.tIn m) τ', ∀ x : R2, T.node m t₁ + x ∈ g.halfPlane →
      (T.nbg m τ').Om t₁ x = T.Wlt m t₁ (T.nodeRel m t₁ + x) := by
    intro τ' t₁ ht₁ x _
    simp [Tower.TowerData.nbg, min_eq_left ht₁.2, max_eq_left ht₁.1]
  have hfr := layerRes_frame NStar Cr Cg K hK χ₀ hχ η hCr0 hNrateR T hT m hm H
      ⟨ht.1.trans htH.le, hHT⟩
    (htin.le.trans htH.le) Rb hRbkin hOmW
  have hgauge0 : 0 ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) := by
    rw [← hK'P]; exact le_trans zero_le_one K'.P_one
  have hNpos : 0 < T.pl.N m := by rw [hNm]; exact lt_of_lt_of_le (Real.exp_pos 1) hRH.gauge.N_ge
  refine ⟨(T.pl.tIn m + t) / 2, H, F,
    fun p k' ↦
      if p ≤ j then L ^ (p + 1) * ((((T.pl.P m).M : ℝ) + 2) * T.pl.N m ^ (-(1 / 4 : ℝ))) else 0,
    (T.pl.P m).gauge (Cr (T.pl.P m).β) * ∑ i ∈ Finset.range (j + 1), L ^ i,
    haI, hat, htH, hHT, hEnvC.mono (prod_mono (Icc_subset_Icc haI le_rfl) subset_rfl), hα, ?_, ?_,
      ?_, ?_, ?_, ?_, rfl⟩
  · intro τ hτ y
    have hτI : τ ∈ Icc (T.pl.tIn m) H := ⟨haI.trans hτ.1, hτ.2⟩
    have hτ0 : τ ∈ Ico 0 T.pl.Tstar := ⟨htin0.trans hτI.1, lt_of_le_of_lt hτ.2 hHT⟩
    by_cases hy : y ∈ g.halfPlane
    · rw [((hfr τ ⟨lt_of_lt_of_le (by linarith) hτ.1, hτ.2⟩) y hy).1, hF, sub_eq_add_neg]
    · have hy1 : |y 1| ≤ ‖y‖ := by have h := PiLp.norm_apply_le y 1; rwa [Real.norm_eq_abs] at h
      have hyr : g.r₀ ≤ ‖y‖ := by
        have h1 : ¬ (-g.r₀ < y 1) := hy
        have := neg_le_abs (y 1); linarith
      have hyn : g.R₀ + 1e-7 * g.r₀ < ‖y‖ := by linarith [g.R₀_le, g.r₀_pos]
      rw [hzero τ hτ0 y hyn]
      symm
      apply hzF' τ hτI
      rw [Metric.mem_closedBall, dist_zero_right, not_le]
      have h2 : ‖y‖ ≤ ‖y + -T.node m τ‖ + ‖T.node m τ‖ := by
        have := norm_add_le (y + -T.node m τ) (T.node m τ); simpa using this
      linarith [hnode τ hτI, g.R₀_le, g.r₀_pos, g.R₀_pos]
  · intro p k'; dsimp only; split_ifs
    · exact mul_nonneg (pow_nonneg hL0 _) (mul_nonneg (by positivity) (Real.rpow_nonneg hNpos.le _))
    · exact le_rfl
  · exact mul_nonneg hgauge0 (Finset.sum_nonneg fun i _ ↦ pow_nonneg hL0 i)
  · intro p hp k' hk' τ hτ
    have hτI : τ ∈ Icc (T.pl.tIn m) H := ⟨haI.trans hτ.1, hτ.2⟩
    have hslice : ∀ x : R2, ContDiffOn ℝ ∞ (fun s ↦ F s x) (Icc (T.pl.tIn m) H) :=
      fun x ↦ hEnvC.comp (contDiffOn_id.prodMk contDiffOn_const) fun s hs ↦ ⟨hs, mem_univ _⟩
    have e : (fun x ↦ iteratedDerivWithin p (fun s ↦ F s x) (Icc ((T.pl.tIn m + t) / 2) H) τ) =
        fun x ↦ iteratedDerivWithin p (fun s ↦ F s x) (Icc (T.pl.tIn m) H) τ :=
      funext fun x ↦ iteratedDerivWithin_Icc_subset (i := p) haH haI le_rfl (hslice x) hτ
    rw [e]; dsimp only; rw [ite_eq_left hp]
    exact hrows' p hp (by omega) k' (by omega) τ hτI
  · intro l hl1 hlj τ hτ
    have h := hNa l hl1 (by omega) τ hτ
    rwa [hK'P] at h
  · intro p k'; dsimp only; split_ifs
    · exact le_rfl
    · exact mul_nonneg (pow_nonneg hL0 _) (mul_nonneg (by positivity) (Real.rpow_nonneg hNpos.le _))

/-- `N_(m-1)` is at most the rate `SolutionConstruction.Reg.rate`. -/
private theorem forceSumRows_exist_order_s_unq_4_aux_Nprev_le_rate (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (m : ℕ) (hm : 1 ≤ m) : T.pl.N (m - 1) ≤ SolutionConstruction.Reg.rate T.pl Cg m := by
  obtain ⟨-, -, hNpg, -, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle m hm
  unfold SolutionConstruction.Reg.rate Tower.TowerData.gaugeJ
  have h0 : 0 ≤ Real.sqrt (κc * T.pl.Aflat4 m) := Real.sqrt_nonneg _
  linarith

/-- `envU ≥ 1` and `envU ≥ (M + 2)^4`. -/
private theorem forceSumRows_exist_order_s_unq_4_aux_unit_ge (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (j' m : ℕ) (hm : 1 ≤ m) :
    1 ≤ envU Cg T j' m ∧ (((T.pl.P m).M : ℝ) + 2) ^ 4 ≤ envU Cg T j' m := by
  obtain ⟨hNe, hNp1, -, -, -, -⟩ :=
    Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle m hm
  obtain ⟨hR1, hRl, -, -, -, -⟩ :=
    timeReg_bgTimeData_ring_s_tr_1_aux_E NStar Cr Cg T hT j' m m hm le_rfl
  have hcg := hCg _ (T.pl.P m).β_pos
  have hE0 : 0 ≤ SolutionConstruction.EregS7 Pr Cg j' (T.pl.P m).β := by linarith
  have hN1 : 1 ≤ T.pl.N m := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hlog1 : 1 ≤ Real.log (T.pl.N m) := by rw [Real.le_log_iff_exp_le (by linarith)]; exact hNe
  have hpoly : 1 ≤ Real.log (T.pl.N m) ^ SolutionConstruction.EregS7 Pr Cg j' (T.pl.P m).β *
      T.pl.N (m - 1) ^ 3 :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hlog1 hE0) (one_le_pow₀ hNp1)
  have hKreg : (((T.pl.P m).M : ℝ) + 2) ^ 4 ≤ Layer.Kreg j' (T.pl.P m).β := by
    unfold Layer.Kreg
    apply pow_le_pow_left₀ (by positivity)
    have hk : (T.pl.P m).M + 2 ≤ Layer.kmaxβ (T.pl.P m).β := by
      unfold Layer.kmaxβ LayerParams.M
      nlinarith [Nat.zero_le (Nat.floor (1 / (8 * (T.pl.P m).β)) - 10),
          Nat.zero_le (Nat.ceil (1 / (T.pl.P m).β ^ 2))]
    have hk' : (((T.pl.P m).M : ℕ) : ℝ) + 2 ≤ (Layer.kmaxβ (T.pl.P m).β : ℝ) := by exact_mod_cast hk
    have := Nat.cast_nonneg (α := ℝ) j'
    linarith
  have hK1 : 1 ≤ Layer.Kreg j' (T.pl.P m).β := by
    unfold Layer.Kreg
    have : (1 : ℝ) ≤ (j' : ℝ) + (Layer.kmaxβ (T.pl.P m).β : ℝ) + 2 := by linarith
    exact one_le_pow₀ this
  have hK0 : 0 ≤ Layer.Kreg j' (T.pl.P m).β := zero_le_one.trans hK1
  unfold envU
  refine ⟨?_, ?_⟩
  · calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ Layer.Kreg j' (T.pl.P m).β *
          (Real.log (T.pl.N m) ^ SolutionConstruction.EregS7 Pr Cg j'
            (T.pl.P m).β * T.pl.N (m - 1) ^ 3) :=
          mul_le_mul hK1 hpoly zero_le_one hK0
      _ = _ := by ring
  · calc (((T.pl.P m).M : ℝ) + 2) ^ 4 ≤
          Layer.Kreg j' (T.pl.P m).β * 1 := by rw [mul_one]; exact hKreg
      _ ≤ Layer.Kreg j' (T.pl.P m).β *
          (Real.log (T.pl.N m) ^ SolutionConstruction.EregS7 Pr Cg j'
            (T.pl.P m).β * T.pl.N (m - 1) ^ 3) :=
          mul_le_mul_of_nonneg_left hpoly hK0
      _ = _ := by ring

/-- The tail envelope of the layer forces is eventually at most `Cp N_m^(-1/16)`. -/
private theorem forceSumRows_exist_order_s_unq_4_aux_tailEnvelope (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (j : ℕ) (Kb : ℝ) (hKb : 1 ≤ Kb) (L : ℕ → ℝ)
    (hL : ∀ m, 1 ≤ m → 0 ≤ L m ∧ L m ≤ Kb * envU Cg T j m) :
    ∃ n₀ : ℕ, ∃ Cp : ℝ, 0 ≤ Cp ∧
      (∀ m, 1 ≤ m →
        0 ≤ ((j + 1 : ℝ) ^ 2 * (max 1 (L m)) ^ (j + 1) *
          ((((T.pl.P m).M : ℝ) + 2) * T.pl.N m ^ (-(1 / 4 : ℝ)))) *
        (1 + (T.pl.P m).gauge (Cr (T.pl.P m).β) * ∑ i ∈ Finset.range (j + 1), (L m) ^ i) ^ j) ∧
      ∀ m, n₀ < m →
      ((j + 1 : ℝ) ^ 2 * (max 1 (L m)) ^ (j + 1) *
        ((((T.pl.P m).M : ℝ) + 2) * T.pl.N m ^ (-(1 / 4 : ℝ)))) *
        (1 + (T.pl.P m).gauge (Cr (T.pl.P m).β) * ∑ i ∈ Finset.range (j + 1), (L m) ^ i) ^ j ≤
          Cp * T.pl.N m ^ (-(1 / 16 : ℝ)) := by
  obtain ⟨l₀, hl₀⟩ := (SolutionConstruction.fan_sched NStar T.pl hT.toCore).exceptional j
  set Cp : ℝ := (j + 1 : ℝ) ^ 2 * Kb ^ (j + 1) * (((j : ℝ) + 2) * Kb ^ j) ^ j with hCp
  have hgauge0 : ∀ m, 1 ≤ m → 0 ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) ∧
      (T.pl.P m).gauge (Cr (T.pl.P m).β) ≤ T.pl.N m ^ ((T.pl.P m).β / 4) := by
    intro m hm
    obtain ⟨hNe, -, -, hgauge, -, -⟩ :=
      Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle m hm
    have hNm : T.pl.N m = (T.pl.P m).N := by simp [TowerData.N, show m ≠ 0 by omega]
    have hN1 : 1 ≤ T.pl.N m := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
    have hlog1 : 1 ≤ Real.log (T.pl.N m) := by rw [Real.le_log_iff_exp_le (by linarith)]; exact hNe
    refine ⟨?_, ?_⟩
    · unfold LayerParams.gauge; rw [← hNm]; exact Real.rpow_nonneg (by linarith) _
    · refine le_trans ?_ hgauge
      unfold LayerParams.gauge; rw [← hNm]
      exact Real.rpow_le_rpow_of_exponent_le hlog1 (hCrle _ (T.pl.P m).β_pos (T.pl.P m).β_le)
  refine ⟨l₀, Cp, by positivity, ?_, ?_⟩
  · intro m hm
    obtain ⟨hNe, -, -, -, -, -⟩ :=
      Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle m hm
    have hN0 : 0 ≤ T.pl.N m := le_trans (by positivity) hNe
    have hL0 := (hL m hm).1
    have hg0 := (hgauge0 m hm).1
    positivity
  · intro m hlm
    have hm : 1 ≤ m := by omega
    have hjm : j ≤ Tower.m0β (T.pl.P m).β := hl₀ m hlm.le
    obtain ⟨hNe, _, hNpg, hgauge, hprev, hroom⟩ :=
      Snd_scale4_ring_aux_room NStar Cr Cg K hK χ₀ hχ η T hT hNreg hCrle m hm
    obtain ⟨hg0, hgle⟩ := hgauge0 m hm
    obtain ⟨hL0, hLle⟩ := hL m hm
    obtain ⟨hu1, -⟩ := forceSumRows_exist_order_s_unq_4_aux_unit_ge NStar Cr Cg K hK χ₀ hχ η T hT
        hNreg hCrle hCg j m hm
    obtain ⟨hu01, hMK⟩ := forceSumRows_exist_order_s_unq_4_aux_unit_ge NStar Cr Cg K hK χ₀ hχ η T hT
        hNreg hCrle hCg 0 m hm
    set N : ℝ := T.pl.N m
    set β : ℝ := (T.pl.P m).β
    set m0 : ℕ := Tower.m0β β with hm0def
    set eU : ℝ := envU Cg T j m
    set G : ℝ := (T.pl.P m).gauge (Cr β)
    have hβ : 0 < β := (T.pl.P m).β_pos
    have hβle : β ≤ 1 / 80 := (T.pl.P m).β_le
    have hN1 : 1 ≤ N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
    have hNpos : 0 < N := by linarith
    have hrp0 : ∀ e : ℝ, 0 ≤ N ^ e := fun e ↦ Real.rpow_nonneg hNpos.le e
    have hrp1 : ∀ e : ℝ, 0 ≤ e → 1 ≤ N ^ e := fun e he ↦ Real.one_le_rpow hN1 he
    have heU0 : 0 ≤ eU := zero_le_one.trans hu1
    have hm0β : (m0 : ℝ) * β ≤ 1 / 8 := by
      have h2 : (m0 : ℝ) ≤ 1 / (8 * β) := by
        rw [hm0def]; unfold Tower.m0β
        have h3 : ((Nat.floor (1 / (8 * β)) - 10 : ℕ) : ℝ) ≤ (Nat.floor (1 / (8 * β)) : ℝ) := by
          exact_mod_cast Nat.sub_le _ _
        exact h3.trans (Nat.floor_le (by positivity))
      have h4 : (m0 : ℝ) * β ≤ 1 / (8 * β) * β := mul_le_mul_of_nonneg_right h2 hβ.le
      have h5 : 1 / (8 * β) * β = 1 / 8 := by field_simp
      linarith
    have hjβ : (j : ℝ) * β ≤ 1 / 8 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hjm) hβ.le).trans hm0β
    have hroom' : ∀ j', j' ≤ m0 → 1 ≤ envU Cg T j' m → envU Cg T j' m ^ (m0 + 1) ≤ N ^ (β / 8) := by
      intro j' hj' _
      have hr := hroom j' hj'
      have hX : 0 < N ^ (13 / 8 * β) := Real.rpow_pos_of_pos hNpos _
      have h2 := mul_le_mul_of_nonneg_right hr hX.le
      rw [mul_assoc, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos] at h2
      have e1 : -(13 / 8 * β) + 13 / 8 * β = 0 := by ring
      have e2 : -(3 / 2 * β) + 13 / 8 * β = β / 8 := by ring
      rw [e1, Real.rpow_zero, mul_one, e2] at h2
      exact h2
    have heUm0 : eU ^ (m0 + 1) ≤ N ^ (β / 8) := hroom' j hjm hu1
    have heUj1 : eU ^ (j + 1) ≤ N ^ (β / 8) := (pow_le_pow_right₀ hu1 (by omega)).trans heUm0
    have heUj : eU ^ j ≤ N ^ (β / 8) := (pow_le_pow_right₀ hu1 (by omega)).trans heUm0
    have heUjj : (eU ^ j) ^ j ≤ N ^ (1 / 64 : ℝ) := by
      calc (eU ^ j) ^ j ≤ (N ^ (β / 8)) ^ j := pow_le_pow_left₀ (pow_nonneg heU0 _) heUj j
        _ = N ^ (β / 8 * j) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
        _ ≤ N ^ (1 / 64 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)
    have hM2 : ((T.pl.P m).M : ℝ) + 2 ≤ N ^ (1 / 2560 : ℝ) := by
      have h1 : envU Cg T 0 m ≤ N ^ (β / 8) := by
        calc envU Cg T 0 m = envU Cg T 0 m ^ 1 := (pow_one _).symm
          _ ≤ envU Cg T 0 m ^ (m0 + 1) := pow_le_pow_right₀ hu01 (by omega)
          _ ≤ N ^ (β / 8) := hroom' 0 (Nat.zero_le _) hu01
      have h2 : (((T.pl.P m).M : ℝ) + 2) ^ 4 ≤ N ^ (β / 8) := hMK.trans h1
      have hM0 : 0 ≤ ((T.pl.P m).M : ℝ) + 2 := by positivity
      have h3 : ((T.pl.P m).M : ℝ) + 2 = ((((T.pl.P m).M : ℝ) + 2) ^ 4) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hM0]; norm_num
      rw [h3]
      calc ((((T.pl.P m).M : ℝ) + 2) ^ 4) ^ (1 / 4 : ℝ) ≤ (N ^ (β / 8)) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h2 (by norm_num)
        _ = N ^ (β / 32) := by rw [← Real.rpow_mul hNpos.le]; ring_nf
        _ ≤ N ^ (1 / 2560 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hKe1 : 1 ≤ Kb * eU := one_le_mul_of_one_le_of_one_le hKb hu1
    have hmaxL : max 1 (L m) ≤ Kb * eU := max_le hKe1 hLle
    have hmax0 : 0 ≤ max 1 (L m) := le_trans zero_le_one (le_max_left _ _)
    have hpowL : (max 1 (L m)) ^ (j + 1) ≤ Kb ^ (j + 1) * N ^ (β / 8) := by
      calc (max 1 (L m)) ^ (j + 1) ≤ (Kb * eU) ^ (j + 1) := pow_le_pow_left₀ hmax0 hmaxL _
        _ = Kb ^ (j + 1) * eU ^ (j + 1) := mul_pow _ _ _
        _ ≤ Kb ^ (j + 1) * N ^ (β / 8) := mul_le_mul_of_nonneg_left heUj1 (by positivity)
    have hsum : ∑ i ∈ Finset.range (j + 1), (L m) ^ i ≤ (j + 1 : ℝ) * (Kb * eU) ^ j := by
      calc ∑ i ∈ Finset.range (j + 1), (L m) ^ i ≤ ∑ _ ∈ Finset.range (j + 1), (Kb * eU) ^ j := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hij : i ≤ j := by have := Finset.mem_range.1 hi; omega
            calc (L m) ^ i ≤ (max 1 (L m)) ^ i := pow_le_pow_left₀ hL0 (le_max_right _ _) i
              _ ≤ (Kb * eU) ^ i := pow_le_pow_left₀ hmax0 hmaxL i
              _ ≤ (Kb * eU) ^ j := pow_le_pow_right₀ hKe1 hij
        _ = (j + 1 : ℝ) * (Kb * eU) ^ j := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hG4 : G ≤ N ^ (β / 4) := hgle
    have hbr1 : 1 + G * ∑ i ∈ Finset.range (j + 1), (L m) ^ i ≤
        ((j : ℝ) + 2) * Kb ^ j * (N ^ (β / 4) * eU ^ j) := by
      have h1 : G * ∑ i ∈ Finset.range (j + 1), (L m) ^ i ≤
          N ^ (β / 4) * ((j + 1 : ℝ) * (Kb * eU) ^ j) :=
        mul_le_mul hG4 hsum (Finset.sum_nonneg fun i _ ↦ pow_nonneg hL0 _) (hrp0 _)
      have h2 : (1 : ℝ) ≤ Kb ^ j * (N ^ (β / 4) * eU ^ j) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hKb)
          (one_le_mul_of_one_le_of_one_le (hrp1 _ (by positivity)) (one_le_pow₀ hu1))
      calc 1 + G * ∑ i ∈ Finset.range (j + 1), (L m) ^ i ≤
            1 + N ^ (β / 4) * ((j + 1 : ℝ) * (Kb * eU) ^ j) := by linarith
        _ = 1 + (j + 1 : ℝ) * (Kb ^ j * (N ^ (β / 4) * eU ^ j)) := by rw [mul_pow]; ring
        _ ≤ Kb ^ j * (N ^ (β / 4) * eU ^ j) + (j + 1 : ℝ) * (Kb ^ j * (N ^ (β / 4) * eU ^ j)) := by
          linarith
        _ = ((j : ℝ) + 2) * Kb ^ j * (N ^ (β / 4) * eU ^ j) := by ring
    have hbr0 : 0 ≤ 1 + G * ∑ i ∈ Finset.range (j + 1), (L m) ^ i :=
      add_nonneg zero_le_one (mul_nonneg hg0 (Finset.sum_nonneg fun i _ ↦ pow_nonneg hL0 _))
    have hG' : (N ^ (β / 4)) ^ j ≤ N ^ (1 / 32 : ℝ) := by
      calc (N ^ (β / 4)) ^ j = N ^ (β / 4 * j) := by rw [← Real.rpow_natCast,
          ← Real.rpow_mul hNpos.le]
        _ ≤ N ^ (1 / 32 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)
    have hNe2 : (N ^ (β / 4)) ^ j * (eU ^ j) ^ j ≤ N ^ (1 / 32 : ℝ) * N ^ (1 / 64 : ℝ) :=
      mul_le_mul hG' heUjj (pow_nonneg (pow_nonneg heU0 _) _) (hrp0 _)
    have hC0 : 0 ≤ (((j : ℝ) + 2) * Kb ^ j) ^ j := by positivity
    have hbrj : (1 + G * ∑ i ∈ Finset.range (j + 1), (L m) ^ i) ^ j ≤
        (((j : ℝ) + 2) * Kb ^ j) ^ j * (N ^ (1 / 32 : ℝ) * N ^ (1 / 64 : ℝ)) := by
      have h1 : (1 + G * ∑ i ∈ Finset.range (j + 1), (L m) ^ i) ^ j ≤
          (((j : ℝ) + 2) * Kb ^ j * (N ^ (β / 4) * eU ^ j)) ^ j :=
        pow_le_pow_left₀ hbr0 hbr1 j
      have e : (((j : ℝ) + 2) * Kb ^ j * (N ^ (β / 4) * eU ^ j)) ^ j =
          (((j : ℝ) + 2) * Kb ^ j) ^ j * ((N ^ (β / 4)) ^ j * (eU ^ j) ^ j) := by
        cas
      rw [e] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hNe2 hC0)
    have hpow : N ^ (β / 8) * N ^ (1 / 2560 : ℝ) * N ^ (-(1 / 4 : ℝ)) *
        (N ^ (1 / 32 : ℝ) * N ^ (1 / 64 : ℝ)) ≤ N ^ (-(1 / 16 : ℝ)) := by
      rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos, ← Real.rpow_add hNpos,
          ← Real.rpow_add hNpos]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by nlinarith)
    have hA : (j + 1 : ℝ) ^ 2 * (max 1 (L m)) ^ (j + 1) *
        ((((T.pl.P m).M : ℝ) + 2) * N ^ (-(1 / 4 : ℝ))) ≤
        (j + 1 : ℝ) ^ 2 * (Kb ^ (j + 1) * N ^ (β / 8)) *
          (N ^ (1 / 2560 : ℝ) * N ^ (-(1 / 4 : ℝ))) := by
      have h1 : (((T.pl.P m).M : ℝ) + 2) * N ^ (-(1 / 4 : ℝ)) ≤
          N ^ (1 / 2560 : ℝ) * N ^ (-(1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right hM2 (hrp0 _)
      have h0 : 0 ≤ (((T.pl.P m).M : ℝ) + 2) * N ^ (-(1 / 4 : ℝ)) :=
        mul_nonneg (by positivity) (hrp0 _)
      have hj0 : 0 ≤ (j + 1 : ℝ) ^ 2 := by positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_left hpowL hj0) h1 h0 (by positivity)
    have hB0 : 0 ≤ (j + 1 : ℝ) ^ 2 * (Kb ^ (j + 1) * N ^ (β / 8)) *
        (N ^ (1 / 2560 : ℝ) * N ^ (-(1 / 4 : ℝ))) := by positivity
    have hprod := mul_le_mul hA hbrj (pow_nonneg hbr0 _) hB0
    have e : (j + 1 : ℝ) ^ 2 * (Kb ^ (j + 1) * N ^ (β / 8)) *
        (N ^ (1 / 2560 : ℝ) * N ^ (-(1 / 4 : ℝ))) *
        ((((j : ℝ) + 2) * Kb ^ j) ^ j * (N ^ (1 / 32 : ℝ) * N ^ (1 / 64 : ℝ))) =
        Cp * (N ^ (β / 8) * N ^ (1 / 2560 : ℝ) * N ^ (-(1 / 4 : ℝ)) *
          (N ^ (1 / 32 : ℝ) * N ^ (1 / 64 : ℝ))) := by rw [hCp]; ring
    rw [e] at hprod
    exact hprod.trans (mul_le_mul_of_nonneg_left hpow (by positivity))

/-- Time rows of the vorticity layer force `FlayerOm` of a tower layer, of size
`2 L^(p+1) (M + 2) N^(-1/4)`. -/
private theorem forceSumRows_exist_order_s_unq_4_aux_towerRowsOm (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (hCr0 : ∀ β : ℝ, 0 < β → 0 < Cr β)
    (hNforceR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrForceRing g K hK Pr β (Cr β) (hCr0 β hβ).le χ₀ hχ ≤ NStar β)
    (T : Tower.TowerData g κc Pr) (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T)
    (m : ℕ) (hm : 1 ≤ m) (H : ℝ) (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m H))
    (K₄ : Layer.S4Const)
    (hRH : Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β))
    (hGl : Layer.S4GlobalHypRing (T.nbg m H) (T.pl.P m) K₄) (hA : Layer.AmpBound (T.pl.P m) R)
    (hRtil : ∀ t ∈ Icc (T.nbg m H).tIn (T.nbg m H).τ, t ≤ (T.nbg m H).tIn + (T.pl.N (m - 1))⁻¹ →
      ‖R.Rtil t (T.nbg m H).tIn‖ ≤ Real.exp 3)
    (hNprev : (T.pl.N (m - 1))⁻¹ ≤ 2 / (T.nbg m H).sigma κc)
    (j : ℕ) (L : ℝ) (hBT : Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m H) K₄ j L)
    (hNL : T.pl.N (m - 1) ≤ L) :
    Layer.EnvSmooth (Icc (T.nbg m H).tIn (T.nbg m H).τ)
      (Layer.FlayerOm K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀) ∧
    (∀ s ∈ Icc (T.nbg m H).tIn (T.nbg m H).τ, ∀ x ∉ Metric.closedBall (0 : R2) (2 * g.R₀),
      Layer.FlayerOm K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s x = 0) ∧
    ∀ p ≤ j, p + 1 ≤ (T.pl.P m).m0 → ∀ k' ≤ (T.pl.P m).m0 - p - 1,
      ∀ t ∈ Icc (T.nbg m H).tIn (T.nbg m H).τ,
      Analysis.cnormOn (Ring3D.halfPlane (3 * g.r₀ / 4)) k'
        (fun x ↦ iteratedDerivWithin p (fun s ↦
          Layer.FlayerOm K Pr (T.pl.P m) R (T.pl.N (m - 1)) χ₀ s x)
          (Icc (T.nbg m H).tIn (T.nbg m H).τ) t) ≤
        ENNReal.ofReal
          (2 * (L ^ (p + 1) * ((((T.pl.P m).M : ℝ) + 2) * T.pl.N m ^ (-(1 / 4 : ℝ))))) := by
  have hβ : 0 < (T.pl.P m).β := (T.pl.P m).β_pos
  have hNm : T.pl.N m = (T.pl.P m).N := by simp [Tower.TowerData.N]; omega
  have hpN : Layer.NthrForceRing g K hK Pr (T.pl.P m).β (Cr (T.pl.P m).β) (hCr0 _ hβ).le χ₀ hχ ≤
      (T.pl.P m).N :=
    ((hNforceR _ hβ).trans (hT.thresholds m hm)).trans (le_of_eq hNm)
  obtain ⟨hEnv, hzero⟩ := Layer.FlayerOm_admSrc_ring_s_unq_4_aux_core0 g K hK Pr (T.pl.P m).β
      (Cr (T.pl.P m).β) (hCr0 _ hβ).le χ₀ hχ
    (T.pl.P m) rfl hpN R K₄ (T.pl.N (m - 1)) hRH hGl
  refine ⟨hEnv, hzero, fun p hp hpm k' hk' t ht ↦ ?_⟩
  have h := Layer.force_om_vorticity_rows_ring g K hK Pr (T.pl.P m).β
      (Cr (T.pl.P m).β) (hCr0 _ hβ).le
      χ₀ hχ (T.pl.P m) rfl hpN R K₄
    (T.pl.N (m - 1)) hRH hGl hA hRtil hNprev j L hBT hNL p hp hpm t ht
  rw [← hNm] at h
  refine le_trans ?_ h
  unfold Analysis.cnormOn
  exact iSup₂_le fun w hw ↦ le_iSup₂_of_le w (hw.trans hk') le_rfl

/-- The node and force row bounds that feed the transport of the vorticity layer force. -/
private theorem forceSumRows_exist_order_s_unq_4_aux_supOmCore (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (hCr0 : ∀ β : ℝ, 0 < β → 0 < Cr β)
    (hNrateR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrRatesRing g K hK Pr β (Cr β) (hCr0 β hβ).le χ₀ hχ ≤ NStar β)
    (hNforceR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrForceRing g K hK Pr β (Cr β) (hCr0 β hβ).le χ₀ hχ ≤ NStar β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (j k m : ℕ) (hm : 1 ≤ m)
    (hm0 : (2 * (j : ℝ) + (k : ℝ) + 2) ≤ (T.pl.P m).m0) (L : ℝ) (hL0 : 0 ≤ L)
    (hNL : T.pl.N (m - 1) ≤ L)
    (hbgm : ∀ k₁ : ℕ, m ≤ k₁ →
      ∀ t' ∈ T.pl.I k₁,
        ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
      T.IsKinOnRing m t' R → Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
      Layer.AmpBound (T.pl.P m) R →
      Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
      Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ j L)
    (hburn : ∀ s : ℝ, T.pl.t m ≤ s → s < T.pl.Tstar →
      ∀ R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m s), T.IsKinOnRing m s R →
      (∀ t ∈ Icc (T.pl.tIn m) s, t ≤ T.pl.tIn m + (T.pl.N (m - 1))⁻¹ →
        ‖R.Rtil t (T.pl.tIn m)‖ ≤ Real.exp 3) ∧
      (T.pl.N (m - 1))⁻¹ ≤ 2 / (T.nbg m s).sigma κc)
    (t : ℝ) (ht : t ∈ Ico 0 T.pl.Tstar) (htin : T.pl.tIn m < t) :
    ∃ (a H : ℝ) (F : ℝ → R2 → ℝ) (A : ℕ → ℕ → ℝ) (Na : ℝ),
      T.pl.tIn m ≤ a ∧ a < t ∧ t < H ∧ H < T.pl.Tstar ∧
      (∀ s ∈ Icc a H, ∀ x ∈ Metric.ball (0 : R2) (g.r₀ / 2), x + -T.node m s ∈
        Ring3D.halfPlane (3 * g.r₀ / 4)) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc a H ×ˢ Ring3D.halfPlane (3 * g.r₀ / 4)) ∧
      ContDiffOn ℝ ∞ (fun s ↦ -T.node m s) (Icc a H) ∧
      (∀ τ ∈ Icc a H, ∀ y ∈ Metric.ball (0 : R2) (g.r₀ / 2),
        Tower.fOmega g T.GamBar T.vSt T.omSt (Designed.vL T) (Designed.GamL T) (Designed.omL T) m τ
          y = F τ (y + -T.node m τ)) ∧
      (∀ p k', 0 ≤ A p k') ∧ 0 ≤ Na ∧
      (∀ p ≤ j, ∀ k' ≤ k + j, ∀ τ ∈ Icc a H,
        Analysis.cnormOn (Ring3D.halfPlane (3 * g.r₀ / 4)) k' (fun x ↦
          iteratedDerivWithin p (fun s ↦ F s x) (Icc a H) τ) ≤
          ENNReal.ofReal (A p k')) ∧
      (∀ l, 1 ≤ l → l ≤ j → ∀ τ ∈ Icc a H,
        ‖iteratedDerivWithin l (fun s ↦ -T.node m s) (Icc a H) τ‖ ≤ Na) ∧
      (∀ p k', A p k' ≤
        2 * (L ^ (p + 1) * ((((T.pl.P m).M : ℝ) + 2) * T.pl.N m ^ (-(1 / 4 : ℝ))))) ∧
      Na = (T.pl.P m).gauge (Cr (T.pl.P m).β) * ∑ i ∈ Finset.range (j + 1), L ^ i := by
  have hNm : T.pl.N m = (T.pl.P m).N := by simp [Tower.TowerData.N]; omega
  have hm0' : 2 * j + k + 2 ≤ (T.pl.P m).m0 := by exact_mod_cast hm0
  have hfin := Tstar_finite NStar Cr Cg T hT
  obtain ⟨n, hnI, hnlt⟩ := layerRes_frame_stage_aux NStar Cr Cg T hT t ht
  obtain ⟨H, k₁, htH, hHT, hk₁, hHI, htmH, hst⟩ : ∃ H : ℝ, ∃ k₁ : ℕ, t < H ∧ H < T.pl.Tstar ∧
      m ≤ k₁ ∧ H ∈ T.pl.I k₁ ∧
      T.pl.t m ≤ H ∧ T.StagePDEAtRing Cr m H := by
    by_cases hmn : m ≤ n
    · have hT1 : T.pl.t (n + 1) < T.pl.Tstar := hfin.2.1 (n + 1)
      have hI : (t + T.pl.t (n + 1)) / 2 ∈ T.pl.I n := ⟨by linarith [hnI.1], by linarith⟩
      obtain ⟨-, -, hst, -, -⟩ := hT.older n (by omega) _ hI m hm hmn
      have htm : T.pl.t m ≤ T.pl.t n :=
        (hT.state (n + 1) (by omega)).1.t_mono.monotoneOn (by simp; omega) (by simp) hmn
      exact ⟨(t + T.pl.t (n + 1)) / 2, n, by linarith, by linarith, hmn, hI,
          by linarith [hnI.1], hst⟩
    · have hm1 : m = n + 1 := by
        by_contra h
        have : T.pl.t (n + 1) ≤ T.pl.tIn m :=
          (hT.state (m - 1) (by omega)).1.t_mono.monotoneOn (by simp; omega) (by simp) (by omega)
        linarith
      have hmono2 : T.pl.t m ≤ T.pl.t (m + 1) :=
        (hT.state (m + 1) (by omega)).1.t_mono.monotoneOn (by simp) (by simp) (by omega)
      have hmT : T.pl.t m < T.pl.Tstar := hfin.2.1 m
      obtain ⟨-, -, hst, -, -⟩ := hT.older m hm (T.pl.t m) ⟨le_rfl, hmono2⟩ m hm le_rfl
      exact ⟨T.pl.t m, m, by rw [hm1]; exact hnlt, hmT, le_rfl, ⟨le_rfl, hmono2⟩, le_rfl, hst⟩
  obtain ⟨Rb, hRbkin, hAmp, Kc', hRH, hGl, -⟩ := hst
  obtain ⟨K', hK'P, -, -, -, hNK', -, hRH', hGl'⟩ :=
    fanBridge_E_rows_s_cyl_1_aux_kinConst_raise (T.pl.P m) Rb Kc' (T.pl.N (m - 1))
      (Cr (T.pl.P m).β) hRH hGl
  have hBT := hbgm k₁ hk₁ H hHI Rb K' hRbkin hRH' hAmp hGl' hNK'
  obtain ⟨hRtil, hNprev⟩ := hburn H htmH hHT Rb hRbkin
  have etIn : (T.nbg m H).tIn = T.pl.tIn m := rfl
  have eτ : (T.nbg m H).τ = H := rfl
  obtain ⟨hEnv, hzF, hrows⟩ :=
    forceSumRows_exist_order_s_unq_4_aux_towerRowsOm NStar Cr Cg K hK χ₀ hχ hCr0
        hNforceR T hT m hm H
    Rb K' hRH' hGl' hAmp (by rw [etIn, eτ]; exact hRtil) (by exact hNprev) j L hBT hNL
  rw [etIn, eτ] at hEnv hzF hrows
  obtain ⟨F, hF⟩ : ∃ F : ℝ → R2 → ℝ, F = Layer.FlayerOm K Pr (T.pl.P m) Rb (T.pl.N (m - 1)) χ₀ :=
    ⟨_, rfl⟩
  have hEnvC : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc (T.pl.tIn m) H ×ˢ univ) := by
    rw [hF]; exact hEnv
  have hrows' : ∀ p ≤ j, p + 1 ≤ (T.pl.P m).m0 → ∀ k' ≤ (T.pl.P m).m0 - p - 1,
      ∀ t ∈ Icc (T.pl.tIn m) H,
      Analysis.cnormOn (Ring3D.halfPlane (3 * g.r₀ / 4)) k' (fun x ↦
        iteratedDerivWithin p (fun s ↦ F s x) (Icc (T.pl.tIn m) H) t) ≤
        ENNReal.ofReal
          (2 * (L ^ (p + 1) * ((((T.pl.P m).M : ℝ) + 2) * T.pl.N m ^ (-(1 / 4 : ℝ))))) := by
          rw [hF]; exact hrows
  have haI : T.pl.tIn m ≤ (T.pl.tIn m + t) / 2 := by linarith
  have hat : (T.pl.tIn m + t) / 2 < t := by linarith
  have haH : (T.pl.tIn m + t) / 2 < H := hat.trans htH
  obtain ⟨hα, hNa⟩ := forceSumRows_exist_order_s_tr_3_aux_nodeRows T m H K' j L hL0 hBT haI haH
  have hxc : ∀ τ ∈ Icc (T.pl.tIn m) H, (T.nbg m H).xc τ = T.node m τ := by
    intro τ hτ; simp [Tower.TowerData.nbg, min_eq_left hτ.2, max_eq_left hτ.1]
  have hnode : ∀ τ ∈ Icc (T.pl.tIn m) H, ‖T.node m τ‖ ≤ g.R₀ / 2 := fun τ hτ ↦ by
    rw [← hxc τ hτ]; exact hRH.wf.node_ok τ hτ
  have hOmW : ∀ τ' : ℝ, ∀ t₁ ∈ Icc (T.pl.tIn m) τ', ∀ x : R2, T.node m t₁ + x ∈ g.halfPlane →
      (T.nbg m τ').Om t₁ x = T.Wlt m t₁ (T.nodeRel m t₁ + x) := by
    intro τ' t₁ ht₁ x _
    simp [Tower.TowerData.nbg, min_eq_left ht₁.2, max_eq_left ht₁.1]
  have hfr := layerRes_frame NStar Cr Cg K hK χ₀ hχ η hCr0 hNrateR T hT m hm H
      ⟨ht.1.trans htH.le, hHT⟩
    (htin.le.trans htH.le) Rb hRbkin hOmW
  have hgauge0 : 0 ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) := by
    rw [← hK'P]; exact le_trans zero_le_one K'.P_one
  have hNpos : 0 < T.pl.N m := by rw [hNm]; exact lt_of_lt_of_le (Real.exp_pos 1) hRH.gauge.N_ge
  have hR₀r : g.R₀ ≤ g.r₀ / 4 := by linarith [g.R₀_le, g.r₀_pos]
  refine ⟨(T.pl.tIn m + t) / 2, H, F,
    fun p k' ↦
      if p ≤ j then
      2 * (L ^ (p + 1) * ((((T.pl.P m).M : ℝ) + 2) * T.pl.N m ^ (-(1 / 4 : ℝ)))) else 0,
    (T.pl.P m).gauge (Cr (T.pl.P m).β) * ∑ i ∈ Finset.range (j + 1), L ^ i,
    haI, hat, htH, hHT, ?_, hEnvC.mono (prod_mono (Icc_subset_Icc haI le_rfl) (subset_univ _)), hα,
      ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro s hs x hx
    have hsI : s ∈ Icc (T.pl.tIn m) H := ⟨haI.trans hs.1, hs.2⟩
    change -(3 * g.r₀ / 4) < (x + -T.node m s) 1
    have hx1 : |x 1| ≤ ‖x‖ := by have h := PiLp.norm_apply_le x 1; rwa [Real.norm_eq_abs] at h
    have hn1 : |T.node m s 1| ≤ ‖T.node m s‖ := by
      have h := PiLp.norm_apply_le (T.node m s) 1; rwa [Real.norm_eq_abs] at h
    have hxr : ‖x‖ < g.r₀ / 2 := by rwa [Metric.mem_ball, dist_zero_right] at hx
    have e : (x + -T.node m s) 1 = x 1 - T.node m s 1 := by simp [sub_eq_add_neg]
    rw [e]
    have := neg_abs_le (x 1); have := abs_le.1 (hn1.trans (hnode s hsI)); linarith [g.r₀_pos]
  · intro τ hτ y hy
    have hyr : ‖y‖ < g.r₀ / 2 := by rwa [Metric.mem_ball, dist_zero_right] at hy
    have hy1 : |y 1| ≤ ‖y‖ := by have h := PiLp.norm_apply_le y 1; rwa [Real.norm_eq_abs] at h
    have hyh : y ∈ g.halfPlane := by
      change -g.r₀ < y 1
      have := neg_abs_le (y 1); linarith [g.r₀_pos]
    rw [((hfr τ ⟨lt_of_lt_of_le (by linarith) hτ.1, hτ.2⟩) y hyh).2, hF, sub_eq_add_neg]
  · intro p k'; dsimp only; split_ifs
    · exact mul_nonneg (by norm_num)
          (mul_nonneg (pow_nonneg hL0 _) (mul_nonneg (by positivity) (Real.rpow_nonneg hNpos.le _)))
    · exact le_rfl
  · exact mul_nonneg hgauge0 (Finset.sum_nonneg fun i _ ↦ pow_nonneg hL0 i)
  · intro p hp k' hk' τ hτ
    have hτI : τ ∈ Icc (T.pl.tIn m) H := ⟨haI.trans hτ.1, hτ.2⟩
    have hslice : ∀ x : R2, ContDiffOn ℝ ∞ (fun s ↦ F s x) (Icc (T.pl.tIn m) H) :=
      fun x ↦ hEnvC.comp (contDiffOn_id.prodMk contDiffOn_const) fun s hs ↦ ⟨hs, mem_univ _⟩
    have e : (fun x ↦ iteratedDerivWithin p (fun s ↦ F s x) (Icc ((T.pl.tIn m + t) / 2) H) τ) =
        fun x ↦ iteratedDerivWithin p (fun s ↦ F s x) (Icc (T.pl.tIn m) H) τ :=
      funext fun x ↦ iteratedDerivWithin_Icc_subset (i := p) haH haI le_rfl (hslice x) hτ
    rw [e]; dsimp only; rw [ite_eq_left hp]
    exact hrows' p hp (by omega) k' (by omega) τ hτI
  · intro l hl1 hlj τ hτ
    have h := hNa l hl1 (by omega) τ hτ
    rwa [hK'P] at h
  · intro p k'; dsimp only; split_ifs
    · exact le_rfl
    · exact mul_nonneg (by norm_num)
          (mul_nonneg (pow_nonneg hL0 _) (mul_nonneg (by positivity) (Real.rpow_nonneg hNpos.le _)))

/-- The time derivatives of a jointly smooth field are jointly smooth. -/
private theorem forceSumRows_exist_order_slit32_aux_dtjSmooth (Tst : ℝ) (F : ℝ → R2 → ℝ)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Ico 0 Tst ×ˢ univ)) (j : ℕ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ SolutionConstruction.Designed.dtj j F z.1 z.2)
      (Ico 0 Tst ×ˢ univ) := by
  induction j with
  | zero =>
    have e0 : SolutionConstruction.Designed.dtj 0 F = F := by rfl
    simpa only [e0] using hF
  | succ j ih =>
    have e : SolutionConstruction.Designed.dtj (j + 1) F = fun t x ↦
        pdt (SolutionConstruction.Designed.dtj j F) t x := by
      funext t x; unfold SolutionConstruction.Designed.dtj pdt; rw [iteratedDerivWithin_succ]
    rw [e]; exact ReducedSystem.steer_timeRows_s_pot_9_aux_pdt Tst
        (SolutionConstruction.Designed.dtj j F) ih

/-- A space slice of a jointly smooth function is smooth in time. -/
private theorem forceSumRows_exist_order_slit32_aux_tslice (S : Set ℝ) (F : ℝ → R2 → ℝ)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (S ×ˢ univ)) (y : R2) :
    ContDiffOn ℝ ∞ (fun τ ↦ F τ y) S :=
  hF.comp (contDiffOn_id.prodMk contDiffOn_const) fun _τ hτ ↦ ⟨hτ, mem_univ _⟩

/-- Smoothness facts on the layer velocities and the steering residuals used by the force rows. -/
private theorem forceSumRows_exist_order_slit32_aux_regFields (Tst : ℝ) (L : ℕ → ℝ → Fin 2 → R2 → ℝ)
    (fS rS : ℝ → R2 → ℝ)
    (hL : ∀ m (i : Fin 2), ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ L m z.1 i z.2) (Ico 0 Tst ×ˢ univ))
    (hfS : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ fS z.1 z.2) (Ico 0 Tst ×ˢ univ))
    (hrS : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ rS z.1 z.2) (Ico 0 Tst ×ˢ univ)) (j : ℕ) :
    (∀ m, ∀ t ∈ Ico 0 Tst, ∀ i : Fin 2,
      ContDiff ℝ ∞ (SolutionConstruction.Designed.dtj j (fun τ y ↦ L m τ i y) t)) ∧
    (∀ t ∈ Ico 0 Tst, ContDiff ℝ ∞ (SolutionConstruction.Designed.dtj j fS t) ∧
      ContDiff ℝ ∞ (SolutionConstruction.Designed.dtj j rS t)) ∧
    (∀ m, ∀ i : Fin 2, ∀ y : R2, ContDiffOn ℝ ∞ (fun τ ↦ L m τ i y) (Ico 0 Tst)) ∧
    (∀ y : R2, ContDiffOn ℝ ∞ (fun τ ↦ fS τ y) (Ico 0 Tst) ∧
      ContDiffOn ℝ ∞ (fun τ ↦ rS τ y) (Ico 0 Tst)) := by
  refine ⟨fun m t ht i ↦ ?_, fun t ht ↦ ⟨?_, ?_⟩, fun m i y ↦ ?_, fun y ↦ ⟨?_, ?_⟩⟩
  · exact BoussinesqBlowup.contDiff_time_slice
        (forceSumRows_exist_order_slit32_aux_dtjSmooth Tst (fun τ y ↦ L m τ i y) (hL m i) j) ht
  · exact BoussinesqBlowup.contDiff_time_slice
        (forceSumRows_exist_order_slit32_aux_dtjSmooth Tst fS hfS j) ht
  · exact BoussinesqBlowup.contDiff_time_slice
        (forceSumRows_exist_order_slit32_aux_dtjSmooth Tst rS hrS j) ht
  · exact forceSumRows_exist_order_slit32_aux_tslice _ (fun τ y ↦ L m τ i y) (hL m i) y
  · exact forceSumRows_exist_order_slit32_aux_tslice _ fS hfS y
  · exact forceSumRows_exist_order_slit32_aux_tslice _ rS hrS y

/-- The time derivatives of a field vanishing outside a disc vanish there. -/
private theorem forceSumRows_exist_order_slit32_aux_dtjVanish (Tst R : ℝ) (F : ℝ → R2 → ℝ)
    (h : ∀ t ∈ Ico 0 Tst, ∀ y : R2, R < ‖y‖ → F t y = 0) (j : ℕ) :
    ∀ t ∈ Ico 0 Tst, ∀ y : R2, R < ‖y‖ → SolutionConstruction.Designed.dtj j F t y = 0 := by
  induction j with
  | zero =>
    intro t ht y hy; unfold SolutionConstruction.Designed.dtj; rw [iteratedDerivWithin_zero];
        exact h t ht y hy
  | succ j ih =>
    intro t ht y hy
    rw [forceRows_ring_succ_aux_dtj_succ]
    exact (forceRows_ring_succ_aux_flat Tst R
        (SolutionConstruction.Designed.dtj j F) ih t ht y hy).1

/-- The time derivatives of the zero field are zero. -/
private theorem forceSumRows_exist_order_slit32_aux_dtjZero (j : ℕ) (t : ℝ) (ht : 0 ≤ t) (y : R2) :
    SolutionConstruction.Designed.dtj j (fun (_ : ℝ) (_ : R2) ↦ (0 : ℝ)) t y = 0 :=
  forceSumRows_exist_order_slit32_aux_dtjVanish (t + 1) (‖y‖ - 1) (fun _ _ ↦ (0 : ℝ))
    (fun _ _ _ _ ↦ rfl) j t
    ⟨ht, by linarith⟩ y (by linarith)

/-- The time derivatives at `t < a` of a field vanishing on `[0, a)` are zero. -/
private theorem forceSumRows_exist_order_slit32_aux_dtjBefore (F : ℝ → R2 → ℝ)
    (a t : ℝ) (ht0 : 0 ≤ t)
    (hta : t < a) (y : R2)
    (h : ∀ τ : ℝ, 0 ≤ τ → τ < a → F τ y = 0) (j : ℕ) :
      SolutionConstruction.Designed.dtj j F t y = 0 := by
  have hev : (fun τ ↦ F τ y) =ᶠ[𝓝[Ici 0] t] fun τ ↦ (fun (_ : ℝ) (_ : R2) ↦ (0 : ℝ)) τ y := by
    filter_upwards [inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hta)] with τ hτ using h τ hτ.1 hτ.2
  unfold SolutionConstruction.Designed.dtj
  rw [hev.iteratedDerivWithin_eq (h t ht0 hta)]
  exact forceSumRows_exist_order_slit32_aux_dtjZero j t ht0 y

/-- Time derivatives commute with division by the distance to the axis. -/
private theorem forceSumRows_exist_order_slit32_aux_dtjQuot (g' : RingGeom) (F : ℝ → R2 → ℝ)
    (j : ℕ) (t : ℝ) :
    SolutionConstruction.Designed.dtj j (fun τ y ↦ F τ y / g'.rad y) t = fun y ↦
      SolutionConstruction.Designed.dtj j F t y / g'.rad y := by
  funext y
  unfold SolutionConstruction.Designed.dtj
  have e : (fun τ ↦ F τ y / g'.rad y) = fun τ ↦ (g'.rad y)⁻¹ * F τ y := by
    funext τ; rw [div_eq_inv_mul]
  rw [e, iteratedDerivWithin_const_mul_field, ← div_eq_inv_mul]

/-- Summable tail bounds for the swirl residuals `fGamma m / r` of the layers with
`m0 ≥ 2j + k + 2`. -/
private theorem forceSumRows_exist_s_tr_2_aux_tailGamJ (NStar Cr Cg : ℝ → ℝ)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (hCr0 : ∀ β : ℝ, 0 < β → 0 < Cr β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hNrateR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrRatesRing g K hK Pr β (Cr β) (hCr0 β hβ).le χ₀ hχ ≤ NStar β)
    (hNforceR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrForceRing g K hK Pr β (Cr β) (hCr0 β hβ).le χ₀ hχ ≤ NStar β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hreg : ∀ j : ℕ, TimeRegR Cr Cg K hK χ₀ hχ η b T j)
    (hburn : ∀ m : ℕ, 1 ≤ m → ∀ s : ℝ, T.pl.t m ≤ s → s < T.pl.Tstar →
      ∀ R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m s), T.IsKinOnRing m s R →
        (∀ t ∈ Icc (T.pl.tIn m) s, t ≤ T.pl.tIn m + (T.pl.N (m - 1))⁻¹ →
          ‖R.Rtil t (T.pl.tIn m)‖ ≤ Real.exp 3) ∧
        (T.pl.N (m - 1))⁻¹ ≤ 2 / (T.nbg m s).sigma κc) (j k : ℕ) :
    ∃ tailGam : ℕ → ℝ, (∀ m, 0 ≤ tailGam m) ∧ Summable tailGam ∧
      ∀ m, 1 ≤ m → (2 * (j : ℝ) + (k : ℝ) + 2) ≤ (T.pl.P m).m0 → ∀ t ∈ Ico 0 T.pl.Tstar,
        Analysis.cnorm k (SolutionConstruction.Designed.dtj j (fun τ y ↦
          Tower.fGamma T.GamBar T.vSt (Designed.vL T) (Designed.GamL T) m τ y / g.rad y) t) ≤
          ENNReal.ofReal (tailGam m) := by
  classical
  obtain ⟨Kb, hKb, hbg⟩ := (hreg j).bg
  have hbg' : ∀ m : ℕ, ∃ L : ℝ, (1 ≤ m → SolutionConstruction.Reg.rate T.pl Cg m ≤ L ∧
      L ≤ Kb * envU Cg T j m ∧
      ∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
        ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
        T.IsKinOnRing m t' R → Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
        Layer.AmpBound (T.pl.P m) R →
        Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
        Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ j L) ∧
      (m = 0 → L = 0) := by
    intro m
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · exact ⟨0, fun h ↦ absurd h (by omega), fun _ ↦ rfl⟩
    · obtain ⟨L, hL⟩ := hbg m hpos
      exact ⟨L, fun _ ↦ hL, fun h ↦ absurd h (by omega)⟩
  choose L hL hL00 using hbg'
  have hNprev : ∀ m, 1 ≤ m → T.pl.N (m - 1) ≤ L m := fun m hm ↦
    (forceSumRows_exist_order_s_unq_4_aux_Nprev_le_rate NStar Cr Cg K hK χ₀ hχ η
      T hT hNreg hCrle m hm).trans (hL m hm).1
  have hNpos : ∀ m, 0 < T.pl.N m := fun m ↦ by
    unfold Tower.TowerData.N; split_ifs
    · exact T.pl.base.N0_pos
    · exact Real.exp_pos _
  have hL0 : ∀ m, 0 ≤ L m := fun m ↦ by grind
  obtain ⟨n₀, Cp, hCp0, hB0, hBle⟩ :=
    forceSumRows_exist_order_s_unq_4_aux_tailEnvelope NStar Cr Cg K hK χ₀ hχ η T hT hNreg
        hCrle hCg j Kb hKb L
    (fun m hm ↦ ⟨hL0 m, (hL m hm).2.1⟩)
  set B : ℕ → ℝ := fun m ↦ if 1 ≤ m then ((j + 1 : ℝ) ^ 2 * (max 1 (L m)) ^ (j + 1) *
      ((((T.pl.P m).M : ℝ) + 2) * T.pl.N m ^ (-(1 / 4 : ℝ)))) *
      (1 + (T.pl.P m).gauge (Cr (T.pl.P m).β) * ∑ i ∈ Finset.range (j + 1), (L m) ^ i) ^
        j else 0 with hBdef
  have hBnn : ∀ m, 0 ≤ B m := fun m ↦ by
    simp only [hBdef]; split_ifs with h
    · exact hB0 m h
    · exact le_rfl
  have hBdom : ∀ m, n₀ < m → B m ≤ Cp * T.pl.N m ^ (-(1 / 16 : ℝ)) := fun m hm ↦ by
    simp only [hBdef, ite_eq_left (show 1 ≤ m by omega)]; exact hBle m hm
  have hRS := fun m ↦ forceSumRows_exist_s_tr_2_aux_resSmooth NStar Cr Cg K hK χ₀ hχ η thr4 Kc hKc
      hNring hCg T hT hΘ hreg m
  have hρ : g.R₀ + 1e-7 * g.r₀ < g.r₀ / 2 := by have := g.R₀_le; have := g.r₀_pos; linarith
  have hsm0 : StrictMono T.pl.t := fun a c hac ↦
    ((hT.state (c + 1) (by omega)).1).t_mono (show a ≤ c + 1 by omega) (show c ≤ c + 1 by omega) hac
  have htin0 : ∀ m, 1 ≤ m → 0 ≤ T.pl.tIn m := fun m _ ↦ by
    have h0 : T.pl.t 0 = 0 := ((hT.state 1 le_rfl).1).t_zero
    unfold Tower.TowerData.tIn; rw [← h0]; exact hsm0.monotone (Nat.zero_le _)
  refine forceSumRows_exist_order_s_tr_3_aux_tailGamJ_of NStar Cr Cg thr4 Kc hNring hCg T hT j k
    (fun m ↦ Tower.fGamma T.GamBar T.vSt (Designed.vL T) (Designed.GamL T) m) hρ (fun m τ hτ y hy ↦
      ((hRS m).2.2.2 τ hτ y hy).1)
    (fun m τ hτ y ↦ (forceSumRows_exist_s_tr_2_aux_before T m τ hτ y).1)
    (fun m t ht ↦ BoussinesqBlowup.contDiff_time_slice
      (forceSumRows_exist_order_slit32_aux_dtjSmooth T.pl.Tstar _ (hRS m).2.2.1 j) ht)
    (fun m ↦ forceSumRows_exist_order_slit32_aux_dtjSmooth T.pl.Tstar _ (hRS m).1 j) htin0 ?_
  refine ⟨n₀, Cp, hCp0, B, hBnn, hBdom, fun m hm hm0 t ht htin ↦ ?_⟩
  obtain ⟨a, H, F, A, Na, haI, hat, htH, -, hF, hα, hid, hA0, hNa0, hrows, hNa, hAle, hNaeq⟩ :=
    forceSumRows_exist_order_s_tr_3_aux_supGamCore NStar Cr Cg K hK χ₀ hχ η hCr0 hNrateR hNforceR T
      hT j k m hm hm0 (L m) (hL0 m) (hNprev m hm)
      ((hL m hm).2.2) (hburn m hm) (fun τ hτ y hy ↦ ((hRS m).2.2.2 τ hτ y hy).1)
        (htin0 m hm) t ht htin
  refine ⟨a, H, F, A, Na, haI, hat, htH, hF, hα, hid, hA0, hNa0, hrows, hNa, ?_⟩
  set X : ℝ := (((T.pl.P m).M : ℝ) + 2) * T.pl.N m ^ (-(1 / 4 : ℝ)) with hX
  have hX0 : 0 ≤ X := by rw [hX]; exact mul_nonneg (by positivity) (Real.rpow_nonneg (hNpos m).le _)
  have hML : 1 ≤ max 1 (L m) := le_max_left _ _
  have hLle : L m ≤ max 1 (L m) := le_max_right _ _
  have hterm : ∀ p ∈ Finset.range (j + 1), ∀ q ∈ Finset.range (j + 1), A p (k + q) ≤
      (max 1 (L m)) ^ (j + 1) * X := by
    intro p hp q _
    have hp' : p + 1 ≤ j + 1 := by have := Finset.mem_range.1 hp; omega
    calc A p (k + q) ≤ L m ^ (p + 1) * X := hAle p (k + q)
      _ ≤ (max 1 (L m)) ^ (p + 1) * X :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hL0 m) hLle _) hX0
      _ ≤ (max 1 (L m)) ^ (j + 1) * X := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hML hp') hX0
  have hsum : ∑ p ∈ Finset.range (j + 1), ∑ q ∈ Finset.range (j + 1), A p (k + q) ≤
      (j + 1 : ℝ) ^ 2 * (max 1 (L m)) ^ (j + 1) * X := by
    calc ∑ p ∈ Finset.range (j + 1), ∑ q ∈ Finset.range (j + 1), A p (k + q)
        ≤ ∑ _ ∈ Finset.range (j + 1), ∑ _ ∈ Finset.range (j + 1), (max 1 (L m)) ^ (j + 1) * X :=
          Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ hterm p hp q hq
      _ = (j + 1 : ℝ) ^ 2 * (max 1 (L m)) ^ (j + 1) * X := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hpow0 : 0 ≤ (1 + Na) ^ j := pow_nonneg (by linarith) _
  have hB : B m = ((j + 1 : ℝ) ^ 2 * (max 1 (L m)) ^ (j + 1) * X) * (1 + Na) ^ j := by grind
  rw [hB]
  exact mul_le_mul_of_nonneg_right hsum hpow0

/-- Summable tail bounds for the vorticity residuals `fOmega m` of the layers with
`m0 ≥ 2j + k + 2`. -/
private theorem forceSumRows_exist_s_tr_2_aux_tailOmJ (NStar Cr Cg : ℝ → ℝ)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (hCr0 : ∀ β : ℝ, 0 < β → 0 < Cr β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hNrateR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrRatesRing g K hK Pr β (Cr β) (hCr0 β hβ).le χ₀ hχ ≤ NStar β)
    (hNforceR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrForceRing g K hK Pr β (Cr β) (hCr0 β hβ).le χ₀ hχ ≤ NStar β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hreg : ∀ j : ℕ, TimeRegR Cr Cg K hK χ₀ hχ η b T j)
    (hburn : ∀ m : ℕ, 1 ≤ m → ∀ s : ℝ, T.pl.t m ≤ s → s < T.pl.Tstar →
      ∀ R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m s), T.IsKinOnRing m s R →
        (∀ t ∈ Icc (T.pl.tIn m) s, t ≤ T.pl.tIn m + (T.pl.N (m - 1))⁻¹ →
          ‖R.Rtil t (T.pl.tIn m)‖ ≤ Real.exp 3) ∧
        (T.pl.N (m - 1))⁻¹ ≤ 2 / (T.nbg m s).sigma κc) (j k : ℕ) :
    ∃ tailOm : ℕ → ℝ, (∀ m, 0 ≤ tailOm m) ∧ Summable tailOm ∧
      ∀ m, 1 ≤ m → (2 * (j : ℝ) + (k : ℝ) + 2) ≤ (T.pl.P m).m0 → ∀ t ∈ Ico 0 T.pl.Tstar,
        Analysis.cnorm k (SolutionConstruction.Designed.dtj j
          (Tower.fOmega g T.GamBar T.vSt T.omSt (Designed.vL T)
            (Designed.GamL T) (Designed.omL T) m)
          t) ≤ ENNReal.ofReal (tailOm m) := by
  classical
  obtain ⟨Kb, hKb, hbg⟩ := (hreg j).bg
  have hbg' : ∀ m : ℕ, ∃ L : ℝ, (1 ≤ m → SolutionConstruction.Reg.rate T.pl Cg m ≤ L ∧
      L ≤ Kb * envU Cg T j m ∧
      ∀ k₁ : ℕ, m ≤ k₁ → ∀ t' ∈ T.pl.I k₁,
        ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m t')) (K₄ : Layer.S4Const),
        T.IsKinOnRing m t' R → Layer.RecipeHyp (T.pl.P m) R K₄ (T.pl.N (m - 1)) (Cr (T.pl.P m).β) →
        Layer.AmpBound (T.pl.P m) R →
        Layer.S4GlobalHypRing (T.nbg m t') (T.pl.P m) K₄ → T.pl.N (m - 1) ≤ K₄.P →
        Layer.BgTimeDataRing κc (T.pl.P m) (T.nbg m t') K₄ j L) ∧
      (m = 0 → L = 0) := by
    intro m
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · exact ⟨0, fun h ↦ absurd h (by omega), fun _ ↦ rfl⟩
    · obtain ⟨L, hL⟩ := hbg m hpos
      exact ⟨L, fun _ ↦ hL, fun h ↦ absurd h (by omega)⟩
  choose L hL hL00 using hbg'
  have hNprev : ∀ m, 1 ≤ m → T.pl.N (m - 1) ≤ L m := fun m hm ↦
    (forceSumRows_exist_order_s_unq_4_aux_Nprev_le_rate NStar Cr Cg K hK χ₀ hχ η
      T hT hNreg hCrle m hm).trans (hL m hm).1
  have hNpos : ∀ m, 0 < T.pl.N m := fun m ↦ by
    unfold Tower.TowerData.N; split_ifs
    · exact T.pl.base.N0_pos
    · exact Real.exp_pos _
  have hL0 : ∀ m, 0 ≤ L m := fun m ↦ by grind
  obtain ⟨n₀, Cp, hCp0, hB0, hBle⟩ :=
    forceSumRows_exist_order_s_unq_4_aux_tailEnvelope NStar Cr Cg K hK χ₀ hχ η T hT hNreg
        hCrle hCg j Kb hKb L
    (fun m hm ↦ ⟨hL0 m, (hL m hm).2.1⟩)
  set B : ℕ → ℝ := fun m ↦ if 1 ≤ m then 2 * (((j + 1 : ℝ) ^ 2 * (max 1 (L m)) ^ (j + 1) *
      ((((T.pl.P m).M : ℝ) + 2) * T.pl.N m ^ (-(1 / 4 : ℝ)))) *
      (1 + (T.pl.P m).gauge (Cr (T.pl.P m).β) * ∑ i ∈ Finset.range (j + 1), (L m) ^ i) ^ j) else 0
      with hBdef
  have hBnn : ∀ m, 0 ≤ B m := fun m ↦ by
    simp only [hBdef]; split_ifs with h
    · exact mul_nonneg (by norm_num) (hB0 m h)
    · exact le_rfl
  have hBdom : ∀ m, n₀ < m → B m ≤ 2 * Cp * T.pl.N m ^ (-(1 / 16 : ℝ)) := fun m hm ↦ by
    simp only [hBdef, ite_eq_left (show 1 ≤ m by omega)]
    have := hBle m hm
    nlinarith
  have hRS := fun m ↦ forceSumRows_exist_s_tr_2_aux_resSmooth NStar Cr Cg K hK χ₀ hχ η thr4 Kc hKc
      hNring hCg T hT hΘ hreg m
  have hρR : g.R₀ + 1e-7 * g.r₀ < g.r₀ / 2 := by have := g.R₀_le; have := g.r₀_pos; linarith
  have hVo : IsOpen (Ring3D.halfPlane (3 * g.r₀ / 4)) :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  have hsm0 : StrictMono T.pl.t := fun a c hac ↦
    ((hT.state (c + 1) (by omega)).1).t_mono (show a ≤ c + 1 by omega) (show c ≤ c + 1 by omega) hac
  have htin0 : ∀ m, 1 ≤ m → 0 ≤ T.pl.tIn m := fun m _ ↦ by
    have h0 : T.pl.t 0 = 0 := ((hT.state 1 le_rfl).1).t_zero
    unfold Tower.TowerData.tIn; rw [← h0]; exact hsm0.monotone (Nat.zero_le _)
  refine forceSumRows_exist_order_s_tr_3_aux_tailOmJ_of NStar Cr Cg thr4 Kc hNring hCg T hT j k
    (fun m ↦ Tower.fOmega g T.GamBar T.vSt T.omSt (Designed.vL T)
      (Designed.GamL T) (Designed.omL T) m) (Ring3D.halfPlane (3 * g.r₀ / 4)) hVo hρR
    (fun m τ hτ y hy ↦ ((hRS m).2.2.2 τ hτ y hy).2)
    (fun m τ hτ y ↦ (forceSumRows_exist_s_tr_2_aux_before T m τ hτ y).2)
    (fun m ↦ forceSumRows_exist_order_slit32_aux_dtjSmooth T.pl.Tstar _ (hRS m).2.1 j) htin0 ?_
  refine ⟨n₀, 2 * Cp, by positivity, B, hBnn, hBdom, fun m hm hm0 t ht htin ↦ ?_⟩
  obtain ⟨a, H, F, A, Na, haI, hat, htH, hHT, hWin, hF, hα, hid, hA0, hNa0,
      hrows, hNa, hAle, hNaeq⟩ :=
    forceSumRows_exist_order_s_unq_4_aux_supOmCore NStar Cr Cg K hK χ₀ hχ η hCr0 hNrateR hNforceR T
      hT j k m hm hm0
      (L m) (hL0 m) (hNprev m hm) ((hL m hm).2.2) (hburn m hm) t ht htin
  refine ⟨a, H, F, A, Na, haI, hat, htH, hHT, hWin, hF, hα, hid, hA0, hNa0, hrows, hNa, ?_⟩
  set X : ℝ := (((T.pl.P m).M : ℝ) + 2) * T.pl.N m ^ (-(1 / 4 : ℝ)) with hX
  have hX0 : 0 ≤ X := by rw [hX]; exact mul_nonneg (by positivity) (Real.rpow_nonneg (hNpos m).le _)
  have hML : 1 ≤ max 1 (L m) := le_max_left _ _
  have hLle : L m ≤ max 1 (L m) := le_max_right _ _
  have hterm : ∀ p ∈ Finset.range (j + 1), ∀ q ∈ Finset.range (j + 1), A p (k + q) ≤
      2 * ((max 1 (L m)) ^ (j + 1) * X) := by
    intro p hp q _
    have hp' : p + 1 ≤ j + 1 := by have := Finset.mem_range.1 hp; omega
    calc A p (k + q) ≤ 2 * (L m ^ (p + 1) * X) := hAle p (k + q)
      _ ≤ 2 * ((max 1 (L m)) ^ (p + 1) * X) := by
          have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hL0 m) hLle (p + 1)) hX0; linarith
      _ ≤ 2 * ((max 1 (L m)) ^ (j + 1) * X) := by
          have := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hML hp') hX0; linarith
  have hsum : ∑ p ∈ Finset.range (j + 1), ∑ q ∈ Finset.range (j + 1), A p (k + q) ≤
      2 * ((j + 1 : ℝ) ^ 2 * (max 1 (L m)) ^ (j + 1) * X) := by
    calc ∑ p ∈ Finset.range (j + 1), ∑ q ∈ Finset.range (j + 1), A p (k + q)
        ≤ ∑ p ∈ Finset.range (j + 1), ∑ q ∈ Finset.range (j + 1),
          2 * ((max 1 (L m)) ^ (j + 1) * X) :=
          Finset.sum_le_sum fun p hp ↦ Finset.sum_le_sum fun q hq ↦ hterm p hp q hq
      _ = 2 * ((j + 1 : ℝ) ^ 2 * (max 1 (L m)) ^ (j + 1) * X) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hpow0 : 0 ≤ (1 + Na) ^ j := pow_nonneg (by linarith) _
  have hB : B m = (2 * ((j + 1 : ℝ) ^ 2 * (max 1 (L m)) ^ (j + 1) * X)) * (1 + Na) ^ j := by grind
  rw [hB]
  exact mul_le_mul_of_nonneg_right hsum hpow0

/-- The summed force has time rows at every order `j` and `k`: `ForceSumRowsOrder Cg T j k` is
inhabited. -/
theorem forceSumRows_exist_order (NStar Cr Cg : ℝ → ℝ)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (hCr0 : ∀ β : ℝ, 0 < β → 0 < Cr β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hNrateR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrRatesRing g K hK Pr β (Cr β) (hCr0 β hβ).le χ₀ hχ ≤ NStar β)
    (hNforceR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrForceRing g K hK Pr β (Cr β) (hCr0 β hβ).le χ₀ hχ ≤ NStar β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hreg : ∀ j : ℕ, TimeRegR Cr Cg K hK χ₀ hχ η b T j) (j k : ℕ) :
    Nonempty (ForceSumRowsOrder Cg T j k) := by
  classical
  have hr := g.r₀_pos
  have hburn := hΘ.burn
  obtain ⟨nk, hnk⟩ := forceSumRows_exist_s_tr_2_aux_nk NStar Cr Cg T hT ((2 * j : ℝ) + k + 2)
  have hCst := (hreg (j + 1)).steerRes j (by omega) k
  obtain ⟨ΦB, hΦB0, hΦB⟩ := baseRes_rows_order NStar Cr Cg K hK χ₀ hχ η thr4 Kc hKc
    hNring hCg T hT hΘ hreg j k
  have hrows : ∀ m, 1 ≤ m → ∃ Φ : ℝ, 0 ≤ Φ ∧ ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t →
      cnorm k (SolutionConstruction.Designed.dtj j
        (Tower.fGamma T.GamBar T.vSt (Designed.vL T) (Designed.GamL T) m) t) ≤ ENNReal.ofReal Φ ∧
      cnorm k (SolutionConstruction.Designed.dtj j
        (Tower.fOmega g T.GamBar T.vSt T.omSt (Designed.vL T) (Designed.GamL T) (Designed.omL T) m)
        t) ≤ ENNReal.ofReal Φ := fun m hm ↦ (hreg (j + 1)).forceRows m hm j (by omega) k
  choose! Φr hΦr0 hΦr using hrows
  obtain ⟨tG, htG0, htGs, htG⟩ :=
    forceSumRows_exist_s_tr_2_aux_tailGamJ NStar Cr Cg hNreg K hK χ₀ hχ η thr4 Kc hKc hNring hCg
        hCr0 hCrle hNrateR hNforceR T hT hΘ hreg hburn j k
  obtain ⟨tO, htO0, htOs, htO⟩ :=
    forceSumRows_exist_s_tr_2_aux_tailOmJ NStar Cr Cg hNreg K hK χ₀ hχ η thr4 Kc hKc hNring hCg hCr0
        hCrle hNrateR hNforceR T hT hΘ hreg hburn j k
  obtain ⟨Cq, hCq0, hCq⟩ :=
    forceSumRows_exist_s_tr_2_aux_quot g k (show g.R₀ + 1e-7 * g.r₀ <
        3 * g.r₀ / 4 by linarith [g.R₀_le, g.r₀_pos])
  set Ck : ℝ := 1 + Cq with hCk
  have hCk1 : 1 ≤ Ck := by rw [hCk]; linarith
  have hCk0 : 0 ≤ Ck := le_trans zero_le_one hCk1
  set layerRes : ℕ → ℝ → Fin 2 → R2 → ℝ := fun m t i y ↦
    if i =
      0 then
      Tower.fGamma T.GamBar T.vSt (Designed.vL T) (Designed.GamL T) m t y /
       g.rad y else
       Tower.fOmega g T.GamBar T.vSt T.omSt (Designed.vL T) (Designed.GamL T)
        (Designed.omL T) m t y with hLR
  have hRS := fun m ↦ forceSumRows_exist_s_tr_2_aux_resSmooth NStar Cr Cg K hK χ₀ hχ η thr4 Kc hKc
      hNring hCg T hT hΘ hreg m
  have hL : ∀ m (i : Fin 2),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ layerRes m z.1 i z.2) (Ico 0 T.pl.Tstar ×ˢ univ) := by
    intro m i
    obtain ⟨hq, hω, -, -⟩ := hRS m
    fin_cases i
    · exact hq.congr fun z _ ↦ by simp [hLR]
    · exact hω.congr fun z _ ↦ by simp [hLR]
  obtain ⟨hfS, hrS⟩ := forceSumRows_exist_s_tr_2_aux_steerResSmooth NStar Cr Cg K hK χ₀ hχ η thr4 Kc
      hKc hNring hCg T hT hΘ hreg
  obtain ⟨hsmooth, hsteer_smooth, htsmooth, hsteer_tsmooth⟩ :=
    forceSumRows_exist_order_slit32_aux_regFields T.pl.Tstar layerRes (Designed.fSteerPhi T)
      (Designed.rSt T) hL hfS hrS j
  have hzeroN : ∀ (X : ℝ), 0 ≤ X → Analysis.cnorm k (fun _ : R2 ↦ (0 : ℝ)) ≤ ENNReal.ofReal X :=
    fun X hX ↦ by
    rw [← Analysis.cnormOn_univ]
    exact (Evolution.cnormOn_const_le _ _ _).trans
        (by rw [abs_zero]; exact ENNReal.ofReal_le_ofReal hX)
  have hall : ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar,
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j (fun τ y ↦
        Tower.fGamma T.GamBar T.vSt (Designed.vL T) (Designed.GamL T) m τ y / g.rad y) t) ≤
        ENNReal.ofReal (Cq * Φr m) ∧
      Analysis.cnorm k (SolutionConstruction.Designed.dtj j
        (Tower.fOmega g T.GamBar T.vSt T.omSt (Designed.vL T) (Designed.GamL T) (Designed.omL T) m)
        t) ≤ ENNReal.ofReal (Φr m) := by
    intro m hm t ht
    obtain ⟨hGs, hOs, hNs, hz⟩ := hRS m
    have hΦ0 := hΦr0 m hm
    have hafterG : ∀ t' ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t' →
        Analysis.cnorm k (SolutionConstruction.Designed.dtj j (fun τ y ↦
          Tower.fGamma T.GamBar T.vSt (Designed.vL T) (Designed.GamL T) m τ y / g.rad y) t') ≤
          ENNReal.ofReal (Cq * Φr m) := by
      intro t' ht' hlt
      obtain ⟨h1, -⟩ := hΦr m hm t' ht' hlt
      rw [cnorm_eq_cm24] at h1
      have hsm :=
        BoussinesqBlowup.contDiff_time_slice
            (forceSumRows_exist_order_slit32_aux_dtjSmooth T.pl.Tstar _ hNs j) ht'
      have hzj := forceSumRows_exist_order_slit32_aux_dtjVanish T.pl.Tstar _
          (Tower.fGamma T.GamBar T.vSt (Designed.vL T) (Designed.GamL T) m)
          (fun s hs y hy ↦ (hz s hs y hy).1) j
      rw [forceSumRows_exist_order_slit32_aux_dtjQuot]
      exact (hCq _ hsm (fun x hx ↦ hzj t' ht' x hx)).2 (Φr m) hΦ0 h1
    have hafterO : ∀ t' ∈ Ico 0 T.pl.Tstar, T.pl.tIn m < t' →
        Analysis.cnorm k (SolutionConstruction.Designed.dtj j
          (Tower.fOmega g T.GamBar T.vSt T.omSt (Designed.vL T)
            (Designed.GamL T) (Designed.omL T) m)
          t') ≤ ENNReal.ofReal (Φr m) := by
      intro t' ht' hlt
      obtain ⟨-, h2⟩ := hΦr m hm t' ht' hlt
      rw [cnorm_eq_cm24] at h2
      exact h2
    constructor
    · rcases lt_trichotomy t (T.pl.tIn m) with hlt | heq | hgt
      · have e : SolutionConstruction.Designed.dtj j (fun τ y ↦
            Tower.fGamma T.GamBar T.vSt (Designed.vL T) (Designed.GamL T) m τ y / g.rad y) t =
            fun _ ↦ (0 : ℝ) := by
          funext y
          exact forceSumRows_exist_order_slit32_aux_dtjBefore _ (T.pl.tIn m) t ht.1 hlt y
            (fun τ _ hτ ↦ by rw [(forceSumRows_exist_s_tr_2_aux_before T m τ hτ y).1, zero_div]) j
        rw [e]; exact hzeroN _ (mul_nonneg hCq0 hΦ0)
      · exact forceSumRows_exist_s_tr_2_aux_edge
            (SolutionConstruction.Designed.dtj j (fun τ y ↦
              Tower.fGamma T.GamBar T.vSt (Designed.vL T) (Designed.GamL T) m τ y / g.rad y))
          (forceSumRows_exist_order_slit32_aux_dtjSmooth T.pl.Tstar _ hGs j) k (Cq * Φr m)
          (mul_nonneg hCq0 hΦ0) t ht (fun t' ht' hlt ↦ hafterG t' ht' (heq ▸ hlt))
      · exact hafterG t ht hgt
    · rcases lt_trichotomy t (T.pl.tIn m) with hlt | heq | hgt
      · have e :
            SolutionConstruction.Designed.dtj j
              (Tower.fOmega g T.GamBar T.vSt T.omSt (Designed.vL T)
              (Designed.GamL T) (Designed.omL T) m) t = fun _ ↦ (0 : ℝ) := by
          funext y
          exact forceSumRows_exist_order_slit32_aux_dtjBefore _ (T.pl.tIn m) t ht.1 hlt y
            (fun τ _ hτ ↦ (forceSumRows_exist_s_tr_2_aux_before T m τ hτ y).2) j
        rw [e]; exact hzeroN _ hΦ0
      · exact forceSumRows_exist_s_tr_2_aux_edge
            (SolutionConstruction.Designed.dtj j
              (Tower.fOmega g T.GamBar T.vSt T.omSt (Designed.vL T)
              (Designed.GamL T) (Designed.omL T) m))
          (forceSumRows_exist_order_slit32_aux_dtjSmooth T.pl.Tstar _ hOs j) k (Φr m)
          hΦ0 t ht (fun t' ht' hlt ↦ hafterO t' ht' (heq ▸ hlt))
      · exact hafterO t ht hgt
  have eLR0 : ∀ m t, SolutionConstruction.Designed.dtj j (fun τ y ↦ layerRes m τ 0 y) t =
      SolutionConstruction.Designed.dtj j (fun τ y ↦
        Tower.fGamma T.GamBar T.vSt (Designed.vL T) (Designed.GamL T) m τ y / g.rad y) t := by
    intro m t; rfl
  have eLR1 : ∀ m t, SolutionConstruction.Designed.dtj j (fun τ y ↦ layerRes m τ 1 y) t =
      SolutionConstruction.Designed.dtj j (Tower.fOmega g T.GamBar T.vSt T.omSt (Designed.vL T)
        (Designed.GamL T) (Designed.omL T) m) t := by
    intro m t; rfl
  refine ⟨⟨nk, Ck, hCk0, fun m ↦ Cq * max (Φr m) 0 + max (Φr m) 0, fun _ ↦
      0, tG, tO, ΦB, max (EsteerR g b η (PsiMax T) (XMax T) j k) 0, le_max_right _ _,
    fun m ↦ ⟨by positivity, le_rfl, htG0 m, htO0 m⟩, hΦB0, htGs, htOs, fun m hm ↦ by
      have := hnk m hm; linarith, layerRes,
    fun m t y ↦ ⟨by simp [hLR], by simp [hLR]⟩, hsmooth, hsteer_smooth, ?_, ?_, ?_, ?_, ?_,
      htsmooth, hsteer_tsmooth, ?_⟩⟩
  · intro m hm _ t ht i
    obtain ⟨hG, hO⟩ := hall m hm t ht
    have hmax : Φr m ≤ max (Φr m) 0 := le_max_left _ _
    have hM0 : 0 ≤ max (Φr m) 0 := le_max_right _ _
    have hsum0 : 0 ≤ Cq * max (Φr m) 0 + max (Φr m) 0 := by positivity
    have hb1 : Cq * Φr m ≤ Ck * (Cq * max (Φr m) 0 + max (Φr m) 0 + 0) := by nlinarith
    have hb2 : Φr m ≤ Ck * (Cq * max (Φr m) 0 + max (Φr m) 0 + 0) := by nlinarith
    fin_cases i
    · change cnorm k (SolutionConstruction.Designed.dtj j (fun τ y ↦ layerRes m τ 0 y) t) ≤ _
      rw [cnorm_eq_cm24, eLR0]
      exact hG.trans (ENNReal.ofReal_le_ofReal hb1)
    · change cnorm k (SolutionConstruction.Designed.dtj j (fun τ y ↦ layerRes m τ 1 y) t) ≤ _
      rw [cnorm_eq_cm24, eLR1]
      exact hO.trans (ENNReal.ofReal_le_ofReal hb2)
  · intro m hmn t ht
    have hm : 1 ≤ m := by omega
    have hm0 : (2 * (j : ℝ) + (k : ℝ) + 2) ≤ (T.pl.P m).m0 := by have := hnk m hmn; linarith
    constructor
    · rw [cnorm_eq_cm24, eLR0]; exact htG m hm hm0 t ht
    · rw [cnorm_eq_cm24, eLR1]; exact htO m hm hm0 t ht
  · intro t ht
    obtain ⟨h2, h3⟩ := hCst t ht
    exact ⟨h2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)),
        h3.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩
  · intro t ht i
    obtain ⟨hG, hO⟩ := hΦB t ht
    fin_cases i
    · change cnorm k (SolutionConstruction.Designed.dtj j (fun τ y ↦ layerRes 0 τ 0 y) t) ≤ _
      rw [eLR0]; exact hG
    · change cnorm k (SolutionConstruction.Designed.dtj j (fun τ y ↦ layerRes 0 τ 1 y) t) ≤ _
      rw [eLR1]; exact hO
  · intro t ht y n _ ht1
    have hJ : Ico 0 T.pl.Tstar ∈ 𝓝[Ici 0] t :=
      mem_nhdsWithin.2 ⟨Iio T.pl.Tstar, isOpen_Iio, ht.2, fun τ hτ ↦ ⟨hτ.2, hτ.1⟩⟩
    have hLK := fun i ↦ forceRows_ring_succ_aux_layerK NStar Cr Cg K hK χ₀ hχ η T hT hΘ i
    have hSS := lemma751R_fields_slit32_aux_steerSmooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ
    have hG := fun i (_ : i < n + 2) ↦
      forceSumRows_exist_s_tr_2_aux_pointwise (fun τ y ↦ Designed.GamL T i τ y)
        (hLK i).2.1 t ht hJ y
    have hO := fun i (_ : i < n + 2) ↦
      forceSumRows_exist_s_tr_2_aux_pointwise (fun τ y ↦ Designed.omL T i τ y) (hLK i).1 t ht hJ y
    have hS := forceSumRows_exist_s_tr_2_aux_pointwise (fun τ y ↦ T.omSt τ y) hSS t ht hJ y
    have hΓb : DifferentiableAt ℝ T.GamBar y :=
      ((hreg 0).gamBar.1.differentiable (by simp)).differentiableAt
    have htot := forceSumRows_exist_s_tr_2_aux_total NStar Cr Cg T hT t y n ht1
        (fun i hi ↦ (hG i hi).1)
      (fun i hi ↦ (hG i hi).2) (fun i hi ↦ (hO i hi).1) (fun i hi ↦ (hO i hi).2) hΓb hS.1 hS.2
    simpa [hLR] using htot
  · intro t _ n _ hnt m hm τ hτ i y
    have hsm : StrictMono T.pl.t := fun a c hac ↦
      ((hT.state (c + 1) (by omega)).1).t_mono (show a ≤ c + 1 by omega)
        (show c ≤ c + 1 by omega) hac
    have htin : τ < T.pl.tIn m := by
      have : T.pl.t (n + 1) ≤ T.pl.tIn m := by
        unfold Tower.TowerData.tIn; exact hsm.monotone (by omega)
      linarith
    obtain ⟨h1, h2⟩ := forceSumRows_exist_s_tr_2_aux_before T m τ htin y
    fin_cases i
    · simp [hLR, h1]
    · simp [hLR, h2]

end SolutionConstruction
end Ring
end EulerBlowup
