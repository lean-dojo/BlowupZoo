/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Basic
import Mathlib.Data.Set.Finite.List

public import EulerBlowup.Evolution.Tower.LayersReg

/-!
# Lipschitz bounds on the backgrounds of a layer

On an open convex set a `C^(n+1)` bound makes partials of order at most `n` Lipschitz, so
translates and smooth families supported in a fixed ball move by a multiple of the shift
(`tower_layers_lip_aux_transLip`, `tower_layers_lip_aux_lipFam`). The base layer and the stirrer
fields are Lipschitz in the state, the rate and the centre, and the velocity law at two nodes
differs by a multiple of the vorticity difference and the node displacement
(`tower_layers_lip_aux_Kdiff`). Along two paths within `C` the background fields and node
velocities of a layer differ by at most `A (D + C + C')` (`tower_layers_lip_aux_bgDiffA`,
`tower_layers_lip_aux_bgDiffB`), and the conjugation factor is `4 / r₀`-Lipschitz in the nodes.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Evolution

open BoussinesqBlowup.Layer BoussinesqBlowup.Evolution PDE

variable {g : RingGeom} (F : Frame g)

variable (Kop : (R2 → ℝ) → R2 → R2) (Pr : Profiles) (κc : ℝ) (ops : RingRecipeOps g Pr κc)

/-- On an open convex set, a `C^(n+1)` bound `B` makes every partial of order at most `n`
`2B`-Lipschitz. -/
private theorem tower_layers_lip_aux_ptLip {H : Set R2} (hH : IsOpen H)
    (hHc : Convex ℝ H) {ψ : R2 → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ H)
    {n : ℕ} {B : ℝ} (hB : 0 ≤ B) (hb : Analysis.cnormOn H (n + 1) ψ ≤ ENNReal.ofReal B)
    (w : List (Fin 2)) (hw : w.length ≤ n)
    {a b : R2} (ha : a ∈ H) (hbH : b ∈ H) :
    |iteratedPartialDeriv w ψ a - iteratedPartialDeriv w ψ b| ≤ 2 * B * ‖a - b‖ := by
  have hd : ∀ y ∈ H, HasFDerivWithinAt (iteratedPartialDeriv w ψ)
      (fderiv ℝ (iteratedPartialDeriv w ψ) y) H y := fun y hy ↦
    (Evolution.cnormOn_add_le_aux_diff hH hψ w hy).hasFDerivAt.hasFDerivWithinAt
  have hbd : ∀ y ∈ H, ‖fderiv ℝ (iteratedPartialDeriv w ψ) y‖ ≤ 2 * B := by
    intro y hy
    refine (BoussinesqBlowup.norm_le_abs_apply_e_add _).trans ?_
    have h0 : |fderiv ℝ (iteratedPartialDeriv w ψ) y (e 0)| ≤ B :=
      Evolution.abs_iterPartial_le_of_cnormOn hB hb (0 :: w) (by simp; omega) y hy
    have h1 : |fderiv ℝ (iteratedPartialDeriv w ψ) y (e 1)| ≤ B :=
      Evolution.abs_iterPartial_le_of_cnormOn hB hb (1 :: w) (by simp; omega) y hy
    linarith
  have := hHc.norm_image_sub_le_of_norm_hasFDerivWithin_le hd hbd hbH ha
  rw [Real.norm_eq_abs] at this
  exact this

/-- The ring half-plane is convex. -/
theorem tower_layers_lip_aux_Hconv (g : RingGeom) : Convex ℝ g.halfPlane :=
  convex_halfSpace_gt (f := fun x : R2 ↦ x 1) ⟨fun _x _y ↦ rfl, fun _c _x ↦ rfl⟩ _

/-- Translates of a function with `C^(n+1)` bound `B` by `a` and by `b` differ in `C^n` by at most
`2 B |a - b|`. -/
private theorem tower_layers_lip_aux_transLip {H S : Set R2} (hH : IsOpen H) (hHc : Convex ℝ H)
    (hS : IsOpen S) {ψ : R2 → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ H) {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hb : Analysis.cnormOn H (n + 1) ψ ≤ ENNReal.ofReal B)
    {a b : R2} (ha : ∀ x ∈ S, x + a ∈ H) (hbS : ∀ x ∈ S, x + b ∈ H) :
    Analysis.cnormOn S n (fun x ↦ ψ (x + a) - ψ (x + b)) ≤ ENNReal.ofReal (2 * B * ‖a - b‖) := by
  refine Analysis.cnormOn_le_of_forall fun w hw x hx ↦ ?_
  have hfa : ContDiffOn ℝ ∞ (fun x ↦ ψ (x + a)) S :=
    hψ.comp (contDiff_id.add contDiff_const).contDiffOn ha
  have hfb : ContDiffOn ℝ ∞ (fun x ↦ ψ (x + b)) S :=
    hψ.comp (contDiff_id.add contDiff_const).contDiffOn hbS
  rw [Evolution.cnormOn_sub_le_aux_eq hS hfa hfb w hx, tower_layers_reg_aux_iter_translate ψ a w,
      tower_layers_reg_aux_iter_translate ψ b w]
  have := tower_layers_lip_aux_ptLip hH hHc hψ hB hb w hw (ha x hx) (hbS x hx)
  rwa [show x + a - (x + b) = a - b by abel] at this

/-- A smooth family supported in a fixed ball is Lipschitz in the parameter in `C^Mx` on compact
parameter sets. -/
private theorem tower_layers_lip_aux_lipFam {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {P K : Set α} (hP : IsOpen P)
    (hK : IsCompact K) (hKc : Convex ℝ K) (hKP : K ⊆ P) {f : α → R2 → ℝ}
    (hf : Evolution.SmoothFamN ⊤ P univ f)
    {ρ : ℝ} (hz : ∀ θ ∈ P, ∀ x, ρ < ‖x‖ → f θ x = 0) (Mx : ℕ) :
    ∃ Lf : ℝ, 0 ≤ Lf ∧ ∀ θ ∈ K, ∀ θ' ∈ K,
      Analysis.cnorm Mx (fun x ↦ f θ x - f θ' x) ≤ ENNReal.ofReal (Lf * ‖θ - θ'‖) := by
  have hsm : ∀ θ ∈ P, ContDiff ℝ ∞ (f θ) := fun θ hθ ↦ contDiffOn_univ.1 (hf.smooth θ hθ)
  have hPo : IsOpen (P ×ˢ (univ : Set R2)) := hP.prod isOpen_univ
  have hKx : IsCompact (K ×ˢ Metric.closedBall (0 : R2) (ρ + 1)) :=
    hK.prod (isCompact_closedBall _ _)
  have hbd : ∀ w : List (Fin 2), ∃ M : ℝ, 0 ≤ M ∧ ∀ θ ∈ K, ∀ θ' ∈ K, ∀ x : R2,
      |iteratedPartialDeriv w (f θ) x - iteratedPartialDeriv w (f θ') x| ≤ M * ‖θ - θ'‖ := by
    intro w
    set G : α × R2 → ℝ := fun q ↦ iteratedPartialDeriv w (f q.1) q.2
    have hGc : ContDiffOn ℝ ∞ G (P ×ˢ univ) := hf.joint w
    have hDc : ContinuousOn (fderiv ℝ G) (P ×ˢ univ) :=
      hGc.continuousOn_fderiv_of_isOpen hPo (by simp)
    obtain ⟨M, hM⟩ :=
      hKx.exists_bound_of_continuousOn (hDc.mono (Set.prod_mono hKP (Set.subset_univ _)))
    refine ⟨max M 0, le_max_right _ _, fun θ hθ θ' hθ' x ↦ ?_⟩
    by_cases hx : ‖x‖ ≤ ρ + 1
    · have hxB : x ∈ Metric.closedBall (0 : R2)
          (ρ + 1) := by rw [Metric.mem_closedBall, dist_zero_right]; exact hx
      have hdiff : ∀ ϑ ∈ K, HasFDerivWithinAt (fun ϑ ↦ G (ϑ, x))
          ((fderiv ℝ G (ϑ, x)).comp (ContinuousLinearMap.inl ℝ α R2)) K ϑ := by
        intro ϑ hϑ
        have h1 : HasFDerivAt G (fderiv ℝ G (ϑ, x)) (ϑ, x) :=
          ((hGc.contDiffAt (hPo.mem_nhds ⟨hKP hϑ, Set.mem_univ _⟩)).differentiableAt
            (by simp)).hasFDerivAt
        have h2 : HasFDerivAt (fun ϑ : α ↦ ((ϑ, x) : α × R2)) (ContinuousLinearMap.inl ℝ α R2) ϑ :=
          (hasFDerivAt_id ϑ).prodMk (hasFDerivAt_const x ϑ)
        exact (h1.comp ϑ h2).hasFDerivWithinAt
      have hnb : ∀ ϑ ∈ K, ‖(fderiv ℝ G (ϑ, x)).comp (ContinuousLinearMap.inl ℝ α R2)‖ ≤
          max M 0 := by
        intro ϑ hϑ
        refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right _ _) fun h ↦ ?_
        calc ‖((fderiv ℝ G (ϑ, x)).comp (ContinuousLinearMap.inl ℝ α R2)) h‖ =
              ‖fderiv ℝ G (ϑ, x) (h, 0)‖ := rfl
          _ ≤ ‖fderiv ℝ G (ϑ, x)‖ * ‖((h, (0 : R2)) : α × R2)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ max M 0 * ‖h‖ := by
              rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg h)]
              exact mul_le_mul_of_nonneg_right
                  ((hM (ϑ, x) (Set.mk_mem_prod hϑ hxB)).trans (le_max_left _ _)) (norm_nonneg h)
      have := hKc.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff hnb hθ' hθ
      rw [Real.norm_eq_abs] at this
      exact this
    · have hx' : ρ < ‖x‖ := by linarith [not_le.mp hx]
      have hz' : ∀ ϑ ∈ P, iteratedPartialDeriv w (f ϑ) x = 0 := fun ϑ hϑ ↦
        smoothFamN_Kop_aux_iter_zero (Kc := Metric.closedBall (0 : R2) ρ) Metric.isClosed_closedBall
          (fun y hy ↦
            hz ϑ hϑ y (by rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy; exact hy)) w x
          (by rw [Metric.mem_closedBall, dist_zero_right, not_le]; exact hx')
      rw [hz' θ (hKP hθ), hz' θ' (hKP hθ'), sub_zero, abs_zero]
      positivity
  choose M hM0 hM using hbd
  obtain ⟨T, hT⟩ : ∃ T : Finset (List (Fin 2)), ∀ w : List (Fin 2), w.length ≤ Mx → w ∈ T :=
    ⟨(List.finite_length_le (Fin 2) Mx).toFinset, fun w hw ↦ by simpa using hw⟩
  refine ⟨∑ w ∈ T, M w, Finset.sum_nonneg fun w _ ↦ hM0 w, fun θ hθ θ' hθ' ↦ ?_⟩
  rw [← Analysis.cnormOn_univ]
  refine Analysis.cnormOn_le_of_forall fun w hw x _ ↦ ?_
  rw [Evolution.cnormOn_sub_le_aux_eq isOpen_univ (hsm θ (hKP hθ)).contDiffOn
      (hsm θ' (hKP hθ')).contDiffOn w (Set.mem_univ x)]
  refine (hM w θ hθ θ' hθ' x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact Finset.single_le_sum (f := fun w ↦ M w) (fun w _ ↦ hM0 w) (hT w hw)

/-- The components of a state are 1-Lipschitz. -/
theorem tower_layers_lip_aux_comps (z z' : E F) :
    |z.1 - z'.1| ≤ ‖z - z'‖ ∧ |z.2.1 - z'.2.1| ≤ ‖z - z'‖ ∧ |z.2.2.1 - z'.2.2.1| ≤ ‖z - z'‖ ∧
    ‖z.2.2.2.1 - z'.2.2.2.1‖ ≤ ‖z - z'‖ ∧ ∀ j : Fin (F.k + 2),
        ‖z.2.2.2.2.1 j - z'.2.2.2.2.1 j‖ ≤ ‖z - z'‖ := by
  have h1 : ‖(z - z').1‖ ≤ ‖z - z'‖ := norm_fst_le _
  have h2 : ‖(z - z').2‖ ≤ ‖z - z'‖ := norm_snd_le _
  have h21 : ‖(z - z').2.1‖ ≤ ‖(z - z').2‖ := norm_fst_le _
  have h22 : ‖(z - z').2.2‖ ≤ ‖(z - z').2‖ := norm_snd_le _
  have h221 : ‖(z - z').2.2.1‖ ≤ ‖(z - z').2.2‖ := norm_fst_le _
  have h222 : ‖(z - z').2.2.2‖ ≤ ‖(z - z').2.2‖ := norm_snd_le _
  have h2221 : ‖(z - z').2.2.2.1‖ ≤ ‖(z - z').2.2.2‖ := norm_fst_le _
  have h2222 : ‖(z - z').2.2.2.2‖ ≤ ‖(z - z').2.2.2‖ := norm_snd_le _
  have h22221 : ‖(z - z').2.2.2.2.1‖ ≤ ‖(z - z').2.2.2.2‖ := norm_fst_le _
  refine ⟨?_, ?_, ?_, ?_, fun j ↦ ?_⟩
  · rw [← Real.norm_eq_abs]; exact h1
  · rw [← Real.norm_eq_abs]; exact h21.trans h2
  · rw [← Real.norm_eq_abs]; exact h221.trans (h22.trans h2)
  · exact h2221.trans (h222.trans (h22.trans h2))
  · have hj : ‖(z - z').2.2.2.2.1 j‖ ≤ ‖(z - z').2.2.2.2.1‖ := norm_le_pi_norm _ j
    exact hj.trans (h22221.trans (h2222.trans (h222.trans (h22.trans h2))))

/-- The base layer depends Lipschitz on the state: bounded ψ, base data and allowed centres give
base fields within `Lb` times the state difference. -/
theorem tower_layers_lip_aux_baseLipR (R : ℝ) (Mx : ℕ) :
    ∃ Lb : ℝ, 0 ≤ Lb ∧ ∀ (Z W : ℝ → E F) (s : ℝ),
      |ψOf F Z s| ≤ R → |Om0Of F Z s| ≤ R → |cOf F Z s| ≤ R → g.NodeOK (xcOf F Z s) →
      |ψOf F W s| ≤ R → |Om0Of F W s| ≤ R → |cOf F W s| ≤ R → g.NodeOK (xcOf F W s) →
      Analysis.cnorm Mx (fun x ↦ (baseLF F Pr Z).Gam s x - (baseLF F Pr W).Gam s x) ≤
          ENNReal.ofReal (Lb * ‖Z s - W s‖) ∧
      Analysis.cnorm Mx (fun x ↦ (baseLF F Pr Z).om s x - (baseLF F Pr W).om s x) ≤
          ENNReal.ofReal (Lb * ‖Z s - W s‖) ∧
      ∀ q : Fin 2, Analysis.cnorm Mx (fun y ↦
          (baseLF F Pr Z).v s (y - nodeOf F Z ⟨0, by omega⟩ s) q -
        (baseLF F Pr W).v s (y - nodeOf F W ⟨0, by omega⟩ s) q) ≤
          ENNReal.ofReal (Lb * ‖Z s - W s‖) := by
  set K : Set (ℝ × ℝ × ℝ × R2) :=
    Icc (-R) R ×ˢ Icc (-R) R ×ˢ Icc (-R) R ×ˢ Metric.closedBall (0 : R2) (g.R₀ / 2)
  have hKc : IsCompact K :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall _ _)))
  have hKcv : Convex ℝ K :=
    (convex_Icc _ _).prod ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_closedBall _ _)))
  have hKP : K ⊆ (univ : Set (ℝ × ℝ × ℝ × R2)) := Set.subset_univ _
  set G : (ℝ × ℝ × ℝ × R2) → R2 → ℝ := fun θ y ↦
    F.base.Theta0 * Real.sin (F.base.N0 * (inner ℝ (frameE2 θ.1) (y - θ.2.2.2) + θ.2.2.1)) *
      Pr.f (F.rbase.ell0⁻¹ • y)
  set O : (ℝ × ℝ × ℝ × R2) → R2 → ℝ := fun θ y ↦
    -(g.rad y)⁻¹ * opL g (fun y ↦
      F.rbase.Psi0 F.base Pr.f θ.2.1 (fun y ↦ inner ℝ (frameE2 θ.1) (y - θ.2.2.2) + θ.2.2.1) y) y
  set V : Fin 2 → (ℝ × ℝ × ℝ × R2) → R2 → ℝ := fun q θ y ↦
    vOfPsi g (fun y ↦ F.rbase.Psi0 F.base Pr.f θ.2.1 (fun y ↦
      inner ℝ (frameE2 θ.1) (y - θ.2.2.2) + θ.2.2.1) y) y q
  obtain ⟨hGf, hGz⟩ := tower_layers_reg_aux_rbGamY F Pr (g := g) (univ : Set (ℝ × ℝ × ℝ × R2))
  obtain ⟨hOf, hOz⟩ := tower_layers_reg_aux_rbOmY F Pr (g := g)
  have hVf := fun q ↦ (tower_layers_reg_aux_rbVY F Pr (g := g) q).1
  have hVz := fun q ↦ (tower_layers_reg_aux_rbVY F Pr (g := g) q).2
  obtain ⟨LG, hLG0, hLG⟩ :=
    tower_layers_lip_aux_lipFam isOpen_univ hKc hKcv hKP hGf (fun θ _ x hx ↦ hGz θ x hx) Mx
  obtain ⟨LO, hLO0, hLO⟩ :=
    tower_layers_lip_aux_lipFam isOpen_univ hKc hKcv hKP hOf (fun θ _ x hx ↦ hOz θ x hx) Mx
  obtain ⟨L0, hL00, hL0⟩ :=
    tower_layers_lip_aux_lipFam isOpen_univ hKc hKcv hKP (hVf 0) (fun θ _ x hx ↦ hVz 0 θ x hx) Mx
  obtain ⟨L1, hL10, hL1⟩ :=
    tower_layers_lip_aux_lipFam isOpen_univ hKc hKcv hKP (hVf 1) (fun θ _ x hx ↦ hVz 1 θ x hx) Mx
  have hρ1 : F.rbase.ell0 < F.rbase.ell0 + 1 := lt_add_one _
  have hcl : IsCompact (closure (Metric.ball (0 : R2) (F.rbase.ell0 + 1))) :=
    (isCompact_closedBall 0 (F.rbase.ell0 + 1)).of_isClosed_subset isClosed_closure
      Metric.closure_ball_subset_closedBall
  obtain ⟨bG, hbG0, hbG⟩ :=
    (hGf.mono hKP subset_rfl).smoothFam.exists_cnormOn_le hKc hcl (Set.subset_univ _) (Mx + 1)
  obtain ⟨bO, hbO0, hbO⟩ :=
    (hOf.mono hKP subset_rfl).smoothFam.exists_cnormOn_le hKc hcl (Set.subset_univ _) (Mx + 1)
  have hGb : ∀ θ ∈ K, Analysis.cnorm (Mx + 1) (G θ) ≤ ENNReal.ofReal bG := fun θ hθ ↦ by
    rw [Evolution.cnorm_eq_cnormOn_ball_of_vanish hρ1 (hGz θ) (Mx + 1)]; exact hbG θ hθ
  have hOb : ∀ θ ∈ K, Analysis.cnorm (Mx + 1) (O θ) ≤ ENNReal.ofReal bO := fun θ hθ ↦ by
    rw [Evolution.cnorm_eq_cnormOn_ball_of_vanish hρ1 (hOz θ) (Mx + 1)]; exact hbO θ hθ
  refine ⟨LG + LO + L0 + L1 + 2 * (bG + bO), by positivity,
      fun Z W s hψ hΩ hc hxc hψ' hΩ' hc' hxc' ↦ ?_⟩
  set θZ : ℝ × ℝ × ℝ × R2 := (ψOf F Z s, Om0Of F Z s, cOf F Z s, xcOf F Z s) with hθZ
  set θW : ℝ × ℝ × ℝ × R2 := (ψOf F W s, Om0Of F W s, cOf F W s, xcOf F W s) with hθW
  have hθZK : θZ ∈ K := ⟨abs_le.mp hψ, abs_le.mp hΩ, abs_le.mp hc,
      by rw [Metric.mem_closedBall, dist_zero_right]; exact hxc⟩
  have hθWK : θW ∈ K := ⟨abs_le.mp hψ', abs_le.mp hΩ', abs_le.mp hc',
      by rw [Metric.mem_closedBall, dist_zero_right]; exact hxc'⟩
  obtain ⟨c1, c2, c3, c4, c5⟩ := tower_layers_lip_aux_comps F (Z s) (W s)
  have hdθ : ‖θZ - θW‖ ≤ ‖Z s - W s‖ := by
    rw [hθZ, hθW, Prod.mk_sub_mk, Prod.mk_sub_mk, Prod.mk_sub_mk, Prod.norm_mk,
        Prod.norm_mk, Prod.norm_mk]
    refine max_le ?_ (max_le ?_ (max_le ?_ c4))
    · rw [Real.norm_eq_abs]; exact c1
    · rw [Real.norm_eq_abs]; exact c2
    · rw [Real.norm_eq_abs]; exact c3
  set aZ : R2 := nodeOf F Z ⟨0, by omega⟩ s
  set aW : R2 := nodeOf F W ⟨0, by omega⟩ s
  have hdx : ‖aZ - aW‖ ≤ ‖Z s - W s‖ := c5 ⟨0, by omega⟩
  have hn0 := norm_nonneg (Z s - W s)
  have hsmG : ∀ θ, ContDiff ℝ ∞ (G θ) := fun θ ↦ contDiffOn_univ.1 (hGf.smooth θ (Set.mem_univ _))
  have hsmO : ∀ θ, ContDiff ℝ ∞ (O θ) := fun θ ↦ contDiffOn_univ.1 (hOf.smooth θ (Set.mem_univ _))
  have key : ∀ (Φ : (ℝ × ℝ × ℝ × R2) → R2 → ℝ) (Lf b : ℝ), 0 ≤ Lf → 0 ≤ b →
      (∀ θ, ContDiff ℝ ∞ (Φ θ)) →
      Analysis.cnorm Mx (fun x ↦ Φ θZ x - Φ θW x) ≤ ENNReal.ofReal (Lf * ‖θZ - θW‖) →
      Analysis.cnorm (Mx + 1) (Φ θW) ≤ ENNReal.ofReal b →
      Analysis.cnorm Mx (fun x ↦ Φ θZ (x + aZ) - Φ θW (x + aW)) ≤
        ENNReal.ofReal ((Lf + 2 * b) * ‖Z s - W s‖) := by
    intro Φ Lf b hL hb hsm hLip hsize
    have hsplit : (fun x ↦ Φ θZ (x + aZ) - Φ θW (x + aW)) = fun x ↦
        (Φ θZ (x + aZ) - Φ θW (x + aZ)) + (Φ θW (x + aZ) - Φ θW (x + aW)) := by
      norm_num
    have h1 : Analysis.cnormOn univ Mx (fun x ↦ Φ θZ (x + aZ) - Φ θW (x + aZ)) ≤
        ENNReal.ofReal (Lf * ‖Z s - W s‖) := by
      rw [Analysis.cnormOn_univ]
      exact (tower_layers_reg_aux_cnorm_translate (by positivity) hLip aZ).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hdθ hL))
    have h2 : Analysis.cnormOn univ Mx (fun x ↦ Φ θW (x + aZ) - Φ θW (x + aW)) ≤
        ENNReal.ofReal (2 * b * ‖Z s - W s‖) := by
      have hb' : Analysis.cnormOn univ (Mx + 1) (Φ θW) ≤ ENNReal.ofReal b := by
        rw [Analysis.cnormOn_univ]; exact hsize
      exact (tower_layers_lip_aux_transLip isOpen_univ convex_univ isOpen_univ
          (hsm θW).contDiffOn hb hb'
        (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left hdx (by positivity)))
    rw [hsplit, ← Analysis.cnormOn_univ]
    have := Evolution.cnormOn_add_le isOpen_univ
      ((((hsm θZ).comp (contDiff_id.add contDiff_const)).sub
        ((hsm θW).comp (contDiff_id.add contDiff_const))).contDiffOn)
      ((((hsm θW).comp (contDiff_id.add contDiff_const)).sub
        ((hsm θW).comp (contDiff_id.add contDiff_const))).contDiffOn)
      (by positivity) (by positivity) h1 h2
    refine this.trans (ENNReal.ofReal_le_ofReal (le_of_eq (by ring)))
  have hE : ∀ {a : ℝ} {x : ENNReal}, 0 ≤ a → a ≤ LG + LO + L0 + L1 + 2 * (bG + bO) →
      x ≤ ENNReal.ofReal (a * ‖Z s - W s‖) →
      x ≤ ENNReal.ofReal ((LG + LO + L0 + L1 + 2 * (bG + bO)) * ‖Z s - W s‖) := fun _ hle hx ↦
    hx.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hle hn0))
  have eV : ∀ (q : Fin 2) (V' : ℝ → E F),
      (fun y ↦ (baseLF F Pr V').v s (y - nodeOf F V' ⟨0, by omega⟩ s) q) =
      fun y ↦ V q (ψOf F V' s, Om0Of F V' s, cOf F V' s, xcOf F V' s) y := by
    intro q V'; funext y
    change vOfPsi g (fun y ↦ F.rbase.Psi0 F.base Pr.f (Om0Of F V' s) (fun y ↦
        inner ℝ (frameE2 (ψOf F V' s)) (y - xcOf F V' s) + cOf F V' s) y)
      (nodeOf F V' ⟨0, by omega⟩ s + (y - nodeOf F V' ⟨0, by omega⟩ s)) q = _
    rw [add_sub_cancel]
  refine ⟨?_, ?_, fun q ↦ ?_⟩
  · have h := key G LG bG hLG0 hbG0 hsmG (hLG θZ hθZK θW hθWK) (hGb θW hθWK)
    rw [show (fun x ↦ (baseLF F Pr Z).Gam s x - (baseLF F Pr W).Gam s x) = fun x ↦
        G θZ (x + aZ) - G θW (x + aW) from by
      cas]
    exact hE (by positivity) (by linarith) h
  · have h := key O LO bO hLO0 hbO0 hsmO (hLO θZ hθZK θW hθWK) (hOb θW hθWK)
    rw [show (fun x ↦ (baseLF F Pr Z).om s x - (baseLF F Pr W).om s x) = fun x ↦
        O θZ (x + aZ) - O θW (x + aW) from by
      cas]
    exact hE (by positivity) (by linarith) h
  · have hLq : ∃ Lq : ℝ, 0 ≤ Lq ∧ Lq ≤ L0 + L1 ∧ Analysis.cnorm Mx (fun x ↦ V q θZ x - V q θW x) ≤
        ENNReal.ofReal (Lq * ‖θZ - θW‖) := by
      fin_cases q
      · exact ⟨L0, hL00, by linarith, hL0 θZ hθZK θW hθWK⟩
      · exact ⟨L1, hL10, by linarith, hL1 θZ hθZK θW hθWK⟩
    obtain ⟨Lq, hLq0, hLqle, hLq⟩ := hLq
    rw [show (fun y ↦ (baseLF F Pr Z).v s (y - nodeOf F Z ⟨0, by omega⟩ s) q -
        (baseLF F Pr W).v s (y - nodeOf F W ⟨0, by omega⟩ s) q) =
        fun y ↦ V q θZ y - V q θW y from by
      funext y; rw [show (baseLF F Pr Z).v s (y - nodeOf F Z ⟨0, by omega⟩ s) q =
          (fun y ↦ (baseLF F Pr Z).v s (y - nodeOf F Z ⟨0, by omega⟩ s) q) y from rfl,
        eV q Z, show (baseLF F Pr W).v s (y - nodeOf F W ⟨0, by omega⟩ s) q =
          (fun y ↦ (baseLF F Pr W).v s (y - nodeOf F W ⟨0, by omega⟩ s) q) y from rfl, eV q W]]
    exact hE hLq0 (by linarith)
        (hLq.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hdθ hLq0)))

/-- The stirrer velocity and vorticity are Lipschitz in `C^Mx` in the rate and the centre. -/
private theorem tower_layers_lip_aux_stLip (Mυ : ℝ) (Mx : ℕ) :
    ∃ Ls : ℝ, 0 ≤ Ls ∧ ∀ (υ υ' : ℝ) (xc xc' : R2), |υ| ≤ Mυ → |υ'| ≤ Mυ →
    g.NodeOK xc → g.NodeOK xc' →
      (∀ q : Fin 2, Analysis.cnorm Mx (fun y ↦ vSt F υ (g.rad xc) y q - vSt F υ' (g.rad xc') y q) ≤
        ENNReal.ofReal (Ls * (|υ - υ'| + ‖xc - xc'‖))) ∧
      Analysis.cnorm Mx (fun y ↦ omSt F υ (g.rad xc) y - omSt F υ' (g.rad xc') y) ≤
        ENNReal.ofReal (Ls * (|υ - υ'| + ‖xc - xc'‖)) := by
  set P1 : Set (ℝ × ℝ) := {θ | g.r₀ / 2 < θ.2}
  set K1 : Set (ℝ × ℝ) := Icc (-Mυ) Mυ ×ˢ Icc (g.r₀ - g.R₀ / 2) (g.r₀ + g.R₀ / 2)
  have hP1o : IsOpen P1 := isOpen_lt continuous_const continuous_snd
  have hK1c : IsCompact K1 := isCompact_Icc.prod isCompact_Icc
  have hK1cv : Convex ℝ K1 := (convex_Icc _ _).prod (convex_Icc _ _)
  have hKP : K1 ⊆ P1 := fun θ hθ ↦ by
    change g.r₀ / 2 < θ.2
    have := hθ.2.1; linarith [g.R₀_le, g.r₀_pos]
  have hVf := fun q ↦ (tower_layers_reg_aux_stV F (g := g) q).1
  have hVz := fun q ↦ (tower_layers_reg_aux_stV F (g := g) q).2
  obtain ⟨hOf, hOz⟩ := tower_layers_reg_aux_stOm F (g := g)
  obtain ⟨L0, hL00, hL0⟩ :=
    tower_layers_lip_aux_lipFam hP1o hK1c hK1cv hKP (hVf 0) (fun θ _ x hx ↦ hVz 0 θ x hx) Mx
  obtain ⟨L1, hL10, hL1⟩ :=
    tower_layers_lip_aux_lipFam hP1o hK1c hK1cv hKP (hVf 1) (fun θ _ x hx ↦ hVz 1 θ x hx) Mx
  obtain ⟨LO, hLO0, hLO⟩ :=
    tower_layers_lip_aux_lipFam hP1o hK1c hK1cv hKP hOf (fun θ _ x hx ↦ hOz θ x hx) Mx
  refine ⟨L0 + L1 + LO, by positivity, fun υ υ' xc xc' hυ hυ' hxc hxc' ↦ ?_⟩
  have hmem : ∀ (u : ℝ) (x : R2), |u| ≤ Mυ → g.NodeOK x → ((u, g.rad x) : ℝ × ℝ) ∈ K1 := by
    intro u x hu hx
    have h1 : |x 1| ≤ ‖x‖ := abs_apply_le_norm _ 1
    have h2 : ‖x‖ ≤ g.R₀ / 2 := hx
    obtain ⟨h3, h4⟩ := abs_le.mp h1
    refine ⟨abs_le.mp hu, ?_, ?_⟩
    · change g.r₀ - g.R₀ / 2 ≤ g.r₀ + x 1
      linarith
    · change g.r₀ + x 1 ≤ g.r₀ + g.R₀ / 2
      linarith
  have hθ := hmem υ xc hυ hxc
  have hθ' := hmem υ' xc' hυ' hxc'
  have hd : ‖((υ, g.rad xc) : ℝ × ℝ) - (υ', g.rad xc')‖ ≤ |υ - υ'| + ‖xc - xc'‖ := by
    have h1 : |(xc - xc') 1| ≤ ‖xc - xc'‖ := abs_apply_le_norm _ 1
    have h2 : g.rad xc - g.rad xc' = (xc - xc') 1 := by
      change g.r₀ + xc 1 - (g.r₀ + xc' 1) = (xc - xc') 1
      rw [PiLp.sub_apply]; ring
    have h3 : ‖((υ, g.rad xc) : ℝ × ℝ) - (υ', g.rad xc')‖ = max |υ - υ'| |g.rad xc -
        g.rad xc'| := by
      rfl
    rw [h3, h2]
    exact max_le (by linarith [norm_nonneg (xc - xc')]) (by linarith [abs_nonneg (υ - υ')])
  have hmono : ∀ (Lx : ℝ), 0 ≤ Lx → Lx ≤ L0 + L1 + LO →
      Lx * ‖((υ, g.rad xc) : ℝ × ℝ) - (υ', g.rad xc')‖ ≤ (L0 + L1 + LO) * (|υ - υ'| + ‖xc - xc'‖) :=
    fun Lx h0 hle ↦ (mul_le_mul_of_nonneg_left hd h0).trans
      (mul_le_mul_of_nonneg_right hle (by positivity))
  have hO := hLO (υ, g.rad xc) hθ (υ', g.rad xc') hθ'
  have hV0 := hL0 (υ, g.rad xc) hθ (υ', g.rad xc') hθ'
  have hV1 := hL1 (υ, g.rad xc) hθ (υ', g.rad xc') hθ'
  simp only at hO hV0 hV1
  refine ⟨fun q ↦ ?_, hO.trans (ENNReal.ofReal_le_ofReal (hmono LO hLO0 (by linarith)))⟩
  fin_cases q
  · exact hV0.trans (ENNReal.ofReal_le_ofReal (hmono L0 hL00 (by linarith)))
  · exact hV1.trans (ENNReal.ofReal_le_ofReal (hmono L1 hL10 (by linarith)))

/-- A vorticity supported in the disc of radius `R₀ / 2`, moved to an allowed node, is supported in
the core disc around the node and away from the axis. -/
theorem tower_layers_lip_aux_srcSupp {om : R2 → ℝ} {x : R2} (hx : g.NodeOK x)
    (hsupp : tsupport om ⊆ Metric.closedBall (0 : R2) (g.R₀ / 2)) :
    tsupport (fun y ↦ om (y - x)) ⊆ Metric.closedBall (0 : R2) g.R₀ ∩ {y | g.r₀ / 2 ≤ g.rad y} := by
  have h1 : tsupport (fun y ↦ om (y - x)) ⊆ Metric.closedBall x (g.R₀ / 2) := by
    refine closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall
    have : y - x ∈ tsupport om := subset_tsupport _ hy
    have := hsupp this
    rw [Metric.mem_closedBall, dist_zero_right] at this
    rw [Metric.mem_closedBall, dist_eq_norm]; exact this
  refine h1.trans fun y hy ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm] at hy
  have hxn : ‖x‖ ≤ g.R₀ / 2 := hx
  have hy' : ‖y‖ ≤ g.R₀ := by
    calc ‖y‖ = ‖(y - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ g.R₀ := by linarith
  refine ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hy', ?_⟩
  have h2 : |y 1| ≤ ‖y‖ := abs_apply_le_norm _ 1
  change g.r₀ / 2 ≤ g.r₀ + y 1
  linarith [(abs_le.mp h2).1, g.R₀_le, hy', g.r₀_pos]

/-- The velocity law at two nodes, applied to two vorticities within `d` in `C^Mx`, differs on the
half-plane by at most `CK (d + 2 B |x - x'|)`. -/
theorem tower_layers_lip_aux_Kdiff (hK : Ring3D.KaxiFacts g.r₀ Kop) (Mx : ℕ) :
    ∃ CK : ℝ, 0 ≤ CK ∧ ∀ (om om' : R2 → ℝ) (x x' : R2) (d B : ℝ), 0 ≤ d → 0 ≤ B →
      ContDiff ℝ ∞ om → ContDiff ℝ ∞ om' → g.NodeOK x → g.NodeOK x' →
      tsupport om ⊆ Metric.closedBall (0 : R2) (g.R₀ / 2) →
      tsupport om' ⊆ Metric.closedBall (0 : R2) (g.R₀ / 2) →
      Analysis.cnorm Mx (fun y ↦ om y - om' y) ≤ ENNReal.ofReal d → Analysis.cnorm (Mx + 1) om' ≤
        ENNReal.ofReal B →
      ∀ q : Fin 2, Analysis.cnormOn g.halfPlane Mx (fun y ↦
        KN Kop x om (y - x) q - KN Kop x' om' (y - x') q) ≤
        ENNReal.ofReal (CK * (d + 2 * B * ‖x - x'‖)) := by
  obtain ⟨CK, hCK0, hCK⟩ := cnorm_Kop_le Kop hK Mx
  refine ⟨CK, hCK0, fun om om' x x' d B hd hB hom hom' hx hx' hs hs' hδ hb q ↦ ?_⟩
  have hok0 : g.NodeOK (0 : R2) := by
    change ‖(0 : R2)‖ ≤ g.R₀ / 2; rw [norm_zero]; linarith [g.R₀_pos]
  set src : R2 → ℝ := fun y ↦ om (y - x)
  set src' : R2 → ℝ := fun y ↦ om' (y - x')
  have hsm : ContDiff ℝ ∞ src := hom.comp (contDiff_id.sub contDiff_const)
  have hsm' : ContDiff ℝ ∞ src' := hom'.comp (contDiff_id.sub contDiff_const)
  have hsup := tower_layers_lip_aux_srcSupp (g := g) hx hs
  have hsup' := tower_layers_lip_aux_srcSupp (g := g) hx' hs'
  have hadm : Ring3D.AdmSrc g.r₀ src := smoothFam_Kop_aux_adm g 0 hsm hsup
  have hadm' : Ring3D.AdmSrc g.r₀ src' := smoothFam_Kop_aux_adm g 0 hsm' hsup'
  have heq : (fun y ↦ KN Kop x om (y - x) q - KN Kop x' om' (y - x') q) = fun y ↦
      Kop (fun y ↦ src y - src' y) y q := by
    rw [smoothFam_Kop_aux_sub hK hadm hadm' q]
    funext y; unfold KN; rw [add_sub_cancel, add_sub_cancel]
  rw [heq]
  have hds : ContDiff ℝ ∞ (fun y ↦ src y - src' y) := hsm.sub hsm'
  have hdsupp : tsupport (fun y ↦ src y - src' y) ⊆ Metric.closedBall (0 : R2) g.R₀ ∩
      {y | g.r₀ / 2 ≤ g.rad y} :=
    (reg_uLayer_aux2 _ _).trans (Set.union_subset hsup hsup')
  have hsplit : (fun y ↦ src y - src' y) = fun y ↦
      (om (y - x) - om' (y - x)) + (om' (y - x) - om' (y - x')) := by
    grind
  have h1 : Analysis.cnormOn univ Mx (fun y ↦ om (y - x) - om' (y - x)) ≤ ENNReal.ofReal d := by
    rw [Analysis.cnormOn_univ]
    have := tower_layers_reg_aux_cnorm_translate hd hδ (-x)
    simp only [← sub_eq_add_neg] at this
    exact this
  have h2 : Analysis.cnormOn univ Mx (fun y ↦ om' (y - x) - om' (y - x')) ≤
      ENNReal.ofReal (2 * B * ‖x - x'‖) := by
    have hb' : Analysis.cnormOn univ (Mx + 1) om' ≤ ENNReal.ofReal B := by
      rw [Analysis.cnormOn_univ]; exact hb
    have := tower_layers_lip_aux_transLip isOpen_univ convex_univ isOpen_univ hom'.contDiffOn hB hb'
      (a := -x) (b := -x') (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)
    rw [show -x - -x' = -(x - x') by abel, norm_neg] at this
    simp only [← sub_eq_add_neg] at this
    exact this
  have hdn : Analysis.cnorm Mx (fun y ↦ src y - src' y) ≤
      ENNReal.ofReal (d + 2 * B * ‖x - x'‖) := by
    rw [hsplit, ← Analysis.cnormOn_univ]
    exact Evolution.cnormOn_add_le isOpen_univ
      (((hom.comp (contDiff_id.sub contDiff_const)).sub
        (hom'.comp (contDiff_id.sub contDiff_const))).contDiffOn)
      (((hom'.comp (contDiff_id.sub contDiff_const)).sub
        (hom'.comp (contDiff_id.sub contDiff_const))).contDiffOn)
      hd (by positivity) h1 h2
  exact hCK 0 hok0 _ _ (by positivity) hds hdsupp hdn q

/-- Triangle inequality for `C^n` distances through a third function. -/
private theorem tower_layers_lip_aux_via {S : Set R2} (hS : IsOpen S) {n : ℕ} {f g h : R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f S)
    (hg : ContDiffOn ℝ ∞ g S) (hh : ContDiffOn ℝ ∞ h S) {b₁ b₂ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (h₁ : Analysis.cnormOn S n (fun x ↦ f x - h x) ≤ ENNReal.ofReal b₁)
    (h₂ : Analysis.cnormOn S n (fun x ↦ h x - g x) ≤ ENNReal.ofReal b₂) :
    Analysis.cnormOn S n (fun x ↦ f x - g x) ≤ ENNReal.ofReal (b₁ + b₂) := by
  rw [show (fun x ↦ f x - g x) = fun x ↦ (f x - h x) + (h x - g x) from funext fun x ↦
      (sub_add_sub_cancel _ _ _).symm]
  exact Evolution.cnormOn_add_le hS (hf.sub hh) (hh.sub hg) hb₁ hb₂ h₁ h₂

/-- `|f a - g b| ≤ d + 2 B |a - b|` when `f` is within `d` of `g` and `g` has `C^(n+1)` bound
`B`. -/
theorem tower_layers_lip_aux_ptVia {H : Set R2} (hH : IsOpen H)
    (hHc : Convex ℝ H) {f g : R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f H)
    (hg : ContDiffOn ℝ ∞ g H) {n : ℕ} {d B : ℝ} (hd : 0 ≤ d) (hB : 0 ≤ B)
    (h₁ : Analysis.cnormOn H n (fun x ↦ f x - g x) ≤ ENNReal.ofReal d)
    (h₂ : Analysis.cnormOn H (n + 1) g ≤ ENNReal.ofReal B)
    {a b : R2} (ha : a ∈ H) (hb : b ∈ H) : |f a - g b| ≤ d + 2 * B * ‖a - b‖ := by
  have e1 : f a - g b = (f a - g a) + (g a - g b) := by ring
  rw [e1]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have := Evolution.abs_iterPartial_le_of_cnormOn hd h₁ [] (by simp) a ha
    rwa [Evolution.cnormOn_sub_le_aux_eq hH hf hg [] ha] at this
  · exact tower_layers_lip_aux_ptLip hH hHc hg hB h₂ [] (by simp) ha hb

/-- The same for partials of order at most `n`. -/
theorem tower_layers_lip_aux_ptViaW {H : Set R2} (hH : IsOpen H)
    (hHc : Convex ℝ H) {f g : R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f H)
    (hg : ContDiffOn ℝ ∞ g H) {n : ℕ} {d B : ℝ} (hd : 0 ≤ d) (hB : 0 ≤ B)
    (h₁ : Analysis.cnormOn H n (fun x ↦ f x - g x) ≤ ENNReal.ofReal d)
    (h₂ : Analysis.cnormOn H (n + 1) g ≤ ENNReal.ofReal B)
    (w : List (Fin 2)) (hw : w.length ≤ n) {a b : R2} (ha : a ∈ H) (hb : b ∈ H) :
    |iteratedPartialDeriv w f a - iteratedPartialDeriv w g b| ≤ d + 2 * B * ‖a - b‖ := by
  have e1 : iteratedPartialDeriv w f a - iteratedPartialDeriv w g b =
      (iteratedPartialDeriv w f a - iteratedPartialDeriv w g a) +
        (iteratedPartialDeriv w g a - iteratedPartialDeriv w g b) := by ring
  rw [e1]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have := Evolution.abs_iterPartial_le_of_cnormOn hd h₁ w hw a ha
    rwa [Evolution.cnormOn_sub_le_aux_eq hH hf hg w ha] at this
  · exact tower_layers_lip_aux_ptLip hH hHc hg hB h₂ w hw ha hb

/-- Two fields whose first partials at `a` and `b` differ by at most `β` have derivatives there
within `4 β`. -/
theorem tower_layers_lip_aux_fderivDiffPt {H : Set R2} (hH : IsOpen H) (v w : R2 → R2)
    (hv : ∀ q : Fin 2, ContDiffOn ℝ ∞ (fun y ↦ v y q) H)
    (hw : ∀ q : Fin 2, ContDiffOn ℝ ∞ (fun y ↦ w y q) H)
    {a b : R2} (ha : a ∈ H) (hb : b ∈ H) (β : ℝ)
    (hβ : ∀ q j : Fin 2, |iteratedPartialDeriv [j] (fun y ↦ v y q) a -
      iteratedPartialDeriv [j] (fun y ↦ w y q) b| ≤ β) :
    ‖fderiv ℝ v a - fderiv ℝ w b‖ ≤ 4 * β := by
  have hentry : ∀ (u : R2 → R2) (x : R2), (∀ q : Fin 2, ContDiffOn ℝ ∞ (fun y ↦ u y q) H) → x ∈ H →
      ∀ j q : Fin 2, fderiv ℝ u x (e j) q = iteratedPartialDeriv [j] (fun y ↦ u y q) x := by
    intro u x hu hx j q
    have hdiff : DifferentiableAt ℝ u x :=
      ((contDiffOn_euclidean.2 hu).contDiffAt (hH.mem_nhds hx)).differentiableAt (by simp)
    have hc := ((EuclideanSpace.proj (𝕜 := ℝ) q).hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
    change _ = fderiv ℝ (fun y ↦ u y q) x (e j)
    have e1 : (fun y ↦ u y q) = (EuclideanSpace.proj q) ∘ u := rfl
    rw [e1, hc]; rfl
  set Lm := fderiv ℝ v a - fderiv ℝ w b with hLm
  have hcol : ∀ j : Fin 2, ‖Lm (e j)‖ ≤ 2 * β := by
    intro j
    rw [eq_smul_e_add_smul_e (Lm (e j))]
    refine (BoussinesqBlowup.norm_smul_e_add_smul_e_le _ _).trans ?_
    have h0 : Lm (e j) 0 = iteratedPartialDeriv [j] (fun y ↦ v y 0) a -
        iteratedPartialDeriv [j] (fun y ↦ w y 0) b := by
      rw [hLm, sub_apply, PiLp.sub_apply, hentry v a hv ha, hentry w b hw hb]
    have h1 : Lm (e j) 1 = iteratedPartialDeriv [j] (fun y ↦ v y 1) a -
        iteratedPartialDeriv [j] (fun y ↦ w y 1) b := by
      rw [hLm, sub_apply, PiLp.sub_apply, hentry v a hv ha, hentry w b hw hb]
    rw [h0, h1]
    linarith [hβ 0 j, hβ 1 j]
  refine (Layer.opNorm_le_norm_apply_e_add _).trans ?_
  linarith [hcol 0, hcol 1]

/-- The background swirl and vorticity of a layer along two paths within `C`, with rates within
`C'`, differ in `C^Mx` by at most `A (D + C + C')`. -/
theorem tower_layers_lip_aux_bgDiffA (Mυ : ℝ) (Mx n : ℕ) (C0 : ℝ) (hC0 : 0 ≤ C0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (t : ℝ) (Z W : ℝ → E F) (υ υ' : ℝ → ℝ) (D C C' : ℝ), 0 ≤ D → 0 ≤ C → 0 ≤ C' →
      ContinuousOn Z (Icc 0 t) → ContinuousOn W (Icc 0 t) → ContinuousOn υ (Icc 0 t) →
      ContinuousOn υ' (Icc 0 t) →
      (∀ s ∈ Icc 0 t, |υ s| ≤ Mυ) → (∀ s ∈ Icc 0 t, |υ' s| ≤ Mυ) →
      (∀ s ∈ Icc 0 t, g.NodeOK (xcOf F Z s) ∧ ∀ m, g.NodeOK (nodeN F Z m s)) →
      (∀ s ∈ Icc 0 t, g.NodeOK (xcOf F W s) ∧ ∀ m, g.NodeOK (nodeN F W m s)) →
      0 ≤ F.tIn n → (∀ i, i < n → F.tIn i ≤ F.tIn n) →
      (∀ i, i < n →
        Evolution.SmoothFam (Icc (F.tIn i) t) univ (fieldOf F Kop Pr κc ops Z υ i).Gam ∧
        Evolution.SmoothFam (Icc (F.tIn i) t) univ (fieldOf F Kop Pr κc ops Z υ i).om ∧
        (∀ q : Fin 2, Evolution.SmoothFam (Icc (F.tIn i) t) g.halfPlane (fun s y ↦
          (fieldOf F Kop Pr κc ops Z υ i).v s (y - nodeN F Z i s) q)) ∧
        ∀ s ∈ Icc (F.tIn i) t, Analysis.cnorm (Mx + 1) ((fieldOf F Kop Pr κc ops Z υ i).Gam s) ≤
          ENNReal.ofReal C0 ∧
          Analysis.cnorm (Mx + 1) ((fieldOf F Kop Pr κc ops Z υ i).om s) ≤ ENNReal.ofReal C0 ∧
          ∀ q : Fin 2, Analysis.cnormOn g.halfPlane (Mx + 1) (fun y ↦
            (fieldOf F Kop Pr κc ops Z υ i).v s (y - nodeN F Z i s) q) ≤
            ENNReal.ofReal C0) →
      (∀ i, i < n →
        Evolution.SmoothFam (Icc (F.tIn i) t) univ (fieldOf F Kop Pr κc ops W υ' i).Gam ∧
        Evolution.SmoothFam (Icc (F.tIn i) t) univ (fieldOf F Kop Pr κc ops W υ' i).om ∧
        (∀ q : Fin 2, Evolution.SmoothFam (Icc (F.tIn i) t) g.halfPlane (fun s y ↦
          (fieldOf F Kop Pr κc ops W υ' i).v s (y - nodeN F W i s) q)) ∧
        ∀ s ∈ Icc (F.tIn i) t, Analysis.cnorm (Mx + 1) ((fieldOf F Kop Pr κc ops W υ' i).Gam s) ≤
          ENNReal.ofReal C0 ∧
          Analysis.cnorm (Mx + 1) ((fieldOf F Kop Pr κc ops W υ' i).om s) ≤ ENNReal.ofReal C0 ∧
          ∀ q : Fin 2, Analysis.cnormOn g.halfPlane (Mx + 1) (fun y ↦
            (fieldOf F Kop Pr κc ops W υ' i).v s (y - nodeN F W i s) q) ≤
            ENNReal.ofReal C0) →
      (∀ i, i < n → ∀ s ∈ Icc (F.tIn i) t,
        Analysis.cnorm Mx (fun x ↦ (fieldOf F Kop Pr κc ops Z υ i).Gam s x -
          (fieldOf F Kop Pr κc ops W υ' i).Gam s x) ≤ ENNReal.ofReal D ∧
        Analysis.cnorm Mx (fun x ↦ (fieldOf F Kop Pr κc ops Z υ i).om s x -
          (fieldOf F Kop Pr κc ops W υ' i).om s x) ≤ ENNReal.ofReal D ∧
        ∀ q : Fin 2, Analysis.cnormOn g.halfPlane Mx (fun y ↦
          (fieldOf F Kop Pr κc ops Z υ i).v s (y - nodeN F Z i s) q -
          (fieldOf F Kop Pr κc ops W υ' i).v s (y - nodeN F W i s) q) ≤ ENNReal.ofReal D) →
      (∀ s ∈ Icc 0 t, ‖Z s - W s‖ ≤ C) → (∀ s ∈ Icc 0 t, |υ s - υ' s| ≤ C') →
      ∀ s ∈ Icc (F.tIn n) t,
        Analysis.cnorm Mx (fun x ↦ (bg F Kop Pr κc ops Z υ n).Th s x -
          (bg F Kop Pr κc ops W υ' n).Th s x) ≤ ENNReal.ofReal (A * (D + C + C')) ∧
        Analysis.cnorm Mx (fun x ↦ (bg F Kop Pr κc ops Z υ n).Om s x -
          (bg F Kop Pr κc ops W υ' n).Om s x) ≤ ENNReal.ofReal (A * (D + C + C')) := by
  obtain ⟨CΓ, hCΓ0, hΓs, hΓb⟩ := tower_layers_reg_aux_GamBar F (g := g) (Mx + 1)
  obtain ⟨Cst, hCst0, hst⟩ := tower_layers_reg_aux_steerPath F (g := g) Mυ (Mx + 1)
  obtain ⟨Ls, hLs0, hLs⟩ := tower_layers_lip_aux_stLip F (g := g) Mυ Mx
  set A : ℝ := 4 * (Ls + 4 * Cst + 2 * CΓ + n + 4 * n * C0) with hA
  refine ⟨A, by positivity, ?_⟩
  intro t Z W υ υ' D C C' hD hC hC' hZc hWc hυc hυ'c hυb hυ'b hokZ hokW htIn hmono hfZ hfW
      hd hZW hυυ s hs
  set I : Set ℝ := Icc (F.tIn n) t
  have hI0 : I ⊆ Icc 0 t := Icc_subset_Icc_left htIn
  have hs0 : s ∈ Icc 0 t := hI0 hs
  have hIi : ∀ i, i < n → I ⊆ Icc (F.tIn i) t := fun i hi ↦ Icc_subset_Icc_left (hmono i hi)
  set S : ℝ := D + C + C' with hSdef
  have hSD : D ≤ S := by rw [hSdef]; linarith
  have hSC : C ≤ S := by rw [hSdef]; linarith
  have hSCC : C + C' ≤ S := by rw [hSdef]; linarith
  obtain ⟨_, -, -, c4, c5⟩ := tower_layers_lip_aux_comps F (Z s) (W s)
  have hdZ : ‖Z s - W s‖ ≤ C := hZW s hs0
  have hdxc : ‖xcOf F Z s - xcOf F W s‖ ≤ C := c4.trans hdZ
  have hdnode : ∀ m, ‖nodeN F Z m s - nodeN F W m s‖ ≤ C := by
    intro m; unfold nodeN
    split
    · exact (c5 _).trans hdZ
    · exact (c5 _).trans hdZ
  have hdυ : |υ s - υ' s| ≤ C' := hυυ s hs0
  set xnZ : R2 := nodeN F Z n s
  set xnW : R2 := nodeN F W n s
  have hxn : ‖xnZ - xnW‖ ≤ C := hdnode n
  have hxcZok : g.NodeOK (xcOf F Z s) := (hokZ s hs0).1
  have hxcWok : g.NodeOK (xcOf F W s) := (hokW s hs0).1
  have hxcZc : ContinuousOn (xcOf F Z) (Icc 0 t) := continuousOn_xcOf F hZc
  have hxcWc : ContinuousOn (xcOf F W) (Icc 0 t) := continuousOn_xcOf F hWc
  obtain ⟨_, hstOZ, _⟩ := hst (Icc 0 t) υ (xcOf F Z) hυc hxcZc hυb (fun s hs ↦ (hokZ s hs).1)
  obtain ⟨_, hstOW, hstObW⟩ :=
    hst (Icc 0 t) υ' (xcOf F W) hυ'c hxcWc hυ'b (fun s hs ↦ (hokW s hs).1)
  obtain ⟨_, hLsO⟩ := hLs (υ s) (υ' s) (xcOf F Z s) (xcOf F W s) (hυb s hs0)
      (hυ'b s hs0) hxcZok hxcWok
  have hLsb : Ls * (|υ s - υ' s| + ‖xcOf F Z s - xcOf F W s‖) ≤ Ls * (C + C') :=
    mul_le_mul_of_nonneg_left (by linarith) hLs0
  have hsi : ∀ i : Fin n, s ∈ Icc (F.tIn i.val) t := fun i ↦ hIi i.val i.isLt hs
  have hGZs : ∀ i : Fin n, ContDiff ℝ ∞ ((fieldOf F Kop Pr κc ops Z υ i.val).Gam s) := fun i ↦
    contDiffOn_univ.1 ((hfZ i.val i.isLt).1.smooth s (hsi i))
  have hGWs : ∀ i : Fin n, ContDiff ℝ ∞ ((fieldOf F Kop Pr κc ops W υ' i.val).Gam s) := fun i ↦
    contDiffOn_univ.1 ((hfW i.val i.isLt).1.smooth s (hsi i))
  have hOZs : ∀ i : Fin n, ContDiff ℝ ∞ ((fieldOf F Kop Pr κc ops Z υ i.val).om s) := fun i ↦
    contDiffOn_univ.1 ((hfZ i.val i.isLt).2.1.smooth s (hsi i))
  have hOWs : ∀ i : Fin n, ContDiff ℝ ∞ ((fieldOf F Kop Pr κc ops W υ' i.val).om s) := fun i ↦
    contDiffOn_univ.1 ((hfW i.val i.isLt).2.1.smooth s (hsi i))
  have hGWb : ∀ i : Fin n, Analysis.cnorm (Mx + 1) ((fieldOf F Kop Pr κc ops W υ' i.val).Gam s) ≤
      ENNReal.ofReal C0 := fun i ↦
    ((hfW i.val i.isLt).2.2.2 s (hsi i)).1
  have hOWb : ∀ i : Fin n, Analysis.cnorm (Mx + 1) ((fieldOf F Kop Pr κc ops W υ' i.val).om s) ≤
      ENNReal.ofReal C0 := fun i ↦
    ((hfW i.val i.isLt).2.2.2 s (hsi i)).2.1
  have hdG : ∀ i : Fin n, Analysis.cnorm Mx (fun x ↦ (fieldOf F Kop Pr κc ops Z υ i.val).Gam s x -
      (fieldOf F Kop Pr κc ops W υ' i.val).Gam s x) ≤
      ENNReal.ofReal D := fun i ↦ (hd i.val i.isLt s (hsi i)).1
  have hdO : ∀ i : Fin n, Analysis.cnorm Mx (fun x ↦ (fieldOf F Kop Pr κc ops Z υ i.val).om s x -
      (fieldOf F Kop Pr κc ops W υ' i.val).om s x) ≤
      ENNReal.ofReal D := fun i ↦ (hd i.val i.isLt s (hsi i)).2.1
  have hcdiff : ∀ i : Fin n, ‖(xnZ - nodeN F Z i.val s) - (xnW - nodeN F W i.val s)‖ ≤
      2 * C := fun i ↦ by
    calc ‖(xnZ - nodeN F Z i.val s) - (xnW - nodeN F W i.val s)‖ =
          ‖(xnZ - xnW) - (nodeN F Z i.val s - nodeN F W i.val s)‖ := by
          congr 1; abel
      _ ≤ ‖xnZ - xnW‖ + ‖nodeN F Z i.val s - nodeN F W i.val s‖ := norm_sub_le _ _
      _ ≤ 2 * C := by linarith [hdnode i.val]
  have hsumC : ∀ (b : ℝ), ∑ _i : Fin n, b = n * b := fun b ↦ by
    simp [Finset.sum_const, nsmul_eq_mul]
  have keyU : ∀ (f g : R2 → ℝ) (a b : R2) (Bf : ℝ), 0 ≤ Bf → ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      Analysis.cnorm Mx (fun x ↦ f x - g x) ≤ ENNReal.ofReal D → Analysis.cnorm (Mx + 1) g ≤
        ENNReal.ofReal Bf → ‖a - b‖ ≤ 2 * C →
      Analysis.cnormOn univ Mx (fun x ↦ f (x + a) - g (x + b)) ≤
        ENNReal.ofReal (D + 4 * Bf * C) := by
    intro f g a b Bf hBf hf hg hfg hgb hab
    have h1 : Analysis.cnormOn univ Mx (fun x ↦ f (x + a) - g (x + a)) ≤ ENNReal.ofReal D := by
      rw [Analysis.cnormOn_univ]; exact tower_layers_reg_aux_cnorm_translate hD hfg a
    have h2 : Analysis.cnormOn univ Mx (fun x ↦ g (x + a) - g (x + b)) ≤
        ENNReal.ofReal (4 * Bf * C) := by
      have hgb' : Analysis.cnormOn univ (Mx + 1) g ≤ ENNReal.ofReal Bf := by
        rw [Analysis.cnormOn_univ]; exact hgb
      exact (tower_layers_lip_aux_transLip isOpen_univ convex_univ isOpen_univ
          hg.contDiffOn hBf hgb'
        (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)).trans (ENNReal.ofReal_le_ofReal
          (by nlinarith))
    have :=
      tower_layers_lip_aux_via isOpen_univ (hf.comp (contDiff_id.add contDiff_const)).contDiffOn
      (hg.comp (contDiff_id.add contDiff_const)).contDiffOn
        (hg.comp (contDiff_id.add contDiff_const)).contDiffOn hD (by positivity) h1 h2
    exact this
  have hThZ : (bg F Kop Pr κc ops Z υ n).Th s = fun x ↦ F.rbase.GamBar (x + xnZ) +
      ∑ i : Fin n, (fieldOf F Kop Pr κc ops Z υ i.val).Gam s (x + (xnZ - nodeN F Z i.val s)) := by
    funext x
    change F.rbase.GamBar (xnZ + x) + ∑ i : Fin n,
        (fieldsUpTo F Kop Pr κc ops Z υ n i).Gam s (xnZ + x - nodeN F Z i.val s) = _
    rw [add_comm xnZ x]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fieldsUpTo_apply, add_sub_assoc]
  have hThW : (bg F Kop Pr κc ops W υ' n).Th s = fun x ↦ F.rbase.GamBar (x + xnW) +
      ∑ i : Fin n, (fieldOf F Kop Pr κc ops W υ' i.val).Gam s (x + (xnW - nodeN F W i.val s)) := by
    funext x
    change F.rbase.GamBar (xnW + x) + ∑ i : Fin n,
        (fieldsUpTo F Kop Pr κc ops W υ' n i).Gam s (xnW + x - nodeN F W i.val s) = _
    rw [add_comm xnW x]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fieldsUpTo_apply, add_sub_assoc]
  have hTh : Analysis.cnorm Mx (fun x ↦
      (bg F Kop Pr κc ops Z υ n).Th s x - (bg F Kop Pr κc ops W υ' n).Th s x) ≤
      ENNReal.ofReal (2 * CΓ * C + n * (D + 4 * C0 * C)) := by
    rw [hThZ, hThW, ← Analysis.cnormOn_univ]
    simp only
    rw [show (fun x ↦ F.rbase.GamBar (x + xnZ) + ∑ i : Fin n,
        (fieldOf F Kop Pr κc ops Z υ i.val).Gam s (x + (xnZ - nodeN F Z i.val s)) -
        (F.rbase.GamBar (x + xnW) + ∑ i : Fin n,
          (fieldOf F Kop Pr κc ops W υ' i.val).Gam s (x + (xnW - nodeN F W i.val s)))) =
      fun x ↦ (F.rbase.GamBar (x + xnZ) - F.rbase.GamBar (x + xnW)) +
        ∑ i : Fin n, ((fieldOf F Kop Pr κc ops Z υ i.val).Gam s (x + (xnZ - nodeN F Z i.val s)) -
          (fieldOf F Kop Pr κc ops W υ' i.val).Gam s (x + (xnW - nodeN F W i.val s))) from by
      funext x; rw [Finset.sum_sub_distrib]; ring]
    have hΓ : Analysis.cnormOn univ Mx (fun x ↦
        F.rbase.GamBar (x + xnZ) - F.rbase.GamBar (x + xnW)) ≤
        ENNReal.ofReal (2 * CΓ * C) := by
      have hb : Analysis.cnormOn univ (Mx + 1) (fun y ↦ F.rbase.GamBar y) ≤ ENNReal.ofReal CΓ := by
        rw [Analysis.cnormOn_univ]; exact hΓb
      exact (tower_layers_lip_aux_transLip isOpen_univ convex_univ isOpen_univ
          hΓs.contDiffOn hCΓ0 hb
        (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)).trans (ENNReal.ofReal_le_ofReal
          (by nlinarith))
    have hS := Evolution.cnormOn_sum_le isOpen_univ (Finset.univ : Finset (Fin n))
      (fun i x ↦ (fieldOf F Kop Pr κc ops Z υ i.val).Gam s (x + (xnZ - nodeN F Z i.val s)) -
        (fieldOf F Kop Pr κc ops W υ' i.val).Gam s (x + (xnW - nodeN F W i.val s)))
      (fun i _ ↦
        (((hGZs i).comp (contDiff_id.add contDiff_const)).sub
          ((hGWs i).comp (contDiff_id.add contDiff_const))).contDiffOn)
      (fun _ ↦ D + 4 * C0 * C) (fun _ _ ↦ by positivity)
      (fun i _ ↦ keyU _ _ _ _ C0 hC0 (hGZs i) (hGWs i) (hdG i) (hGWb i) (hcdiff i))
    rw [hsumC] at hS
    exact Evolution.cnormOn_add_le isOpen_univ
        ((hΓs.comp (contDiff_id.add contDiff_const)).sub
          (hΓs.comp (contDiff_id.add contDiff_const))).contDiffOn
      (ContDiff.contDiffOn (ContDiff.sum fun i _ ↦
        ((hGZs i).comp (contDiff_id.add contDiff_const)).sub
        ((hGWs i).comp (contDiff_id.add contDiff_const))))
      (by positivity) (by positivity) hΓ hS
  set pZ : R2 := xnZ - xcOf F Z s with hpZ
  set pW : R2 := xnW - xcOf F W s with hpW
  have hp : ‖pZ - pW‖ ≤ 2 * C := by
    calc ‖pZ - pW‖ = ‖(xnZ - xnW) - (xcOf F Z s - xcOf F W s)‖ := by rw [hpZ, hpW]; congr 1; abel
      _ ≤ ‖xnZ - xnW‖ + ‖xcOf F Z s - xcOf F W s‖ := norm_sub_le _ _
      _ ≤ 2 * C := by linarith
  have hstOsZ : ContDiff ℝ ∞ (fun y ↦ omSt F (υ s) (g.rad (xcOf F Z s)) y) :=
    contDiffOn_univ.1 (hstOZ.smooth s hs0)
  have hstOsW : ContDiff ℝ ∞ (fun y ↦ omSt F (υ' s) (g.rad (xcOf F W s)) y) :=
    contDiffOn_univ.1 (hstOW.smooth s hs0)
  have keySt : ∀ (f g : R2 → ℝ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      Analysis.cnorm Mx (fun x ↦ f x - g x) ≤
        ENNReal.ofReal (Ls * (|υ s - υ' s| + ‖xcOf F Z s - xcOf F W s‖)) →
      Analysis.cnorm (Mx + 1) g ≤ ENNReal.ofReal Cst → ∀ (S' : Set R2), IsOpen S' →
      Analysis.cnormOn S' Mx (fun x ↦ f (x + pZ) - g (x + pW)) ≤
        ENNReal.ofReal (Ls * (C + C') + 4 * Cst * C) := by
    intro f g hf hg hfg hgb S' hS'
    have h1 : Analysis.cnormOn S' Mx (fun x ↦ f (x + pZ) - g (x + pZ)) ≤
        ENNReal.ofReal (Ls * (C + C')) := by
      refine (Analysis.cnormOn_mono_set (Set.subset_univ _) Mx _).trans ?_
      rw [Analysis.cnormOn_univ]; exact (tower_layers_reg_aux_cnorm_translate
          (by positivity) hfg pZ).trans (ENNReal.ofReal_le_ofReal hLsb)
    have h2 : Analysis.cnormOn S' Mx (fun x ↦ g (x + pZ) - g (x + pW)) ≤
        ENNReal.ofReal (4 * Cst * C) := by
      have hgb' : Analysis.cnormOn univ (Mx + 1) g ≤ ENNReal.ofReal Cst := by
        rw [Analysis.cnormOn_univ]; exact hgb
      exact (tower_layers_lip_aux_transLip isOpen_univ convex_univ hS' hg.contDiffOn hCst0 hgb'
        (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)).trans (ENNReal.ofReal_le_ofReal
          (by nlinarith))
    exact tower_layers_lip_aux_via hS' ((hf.comp (contDiff_id.add contDiff_const)).contDiffOn)
      ((hg.comp (contDiff_id.add contDiff_const)).contDiffOn)
        ((hg.comp (contDiff_id.add contDiff_const)).contDiffOn)
      (by positivity) (by positivity) h1 h2
  have hOmZ : (bg F Kop Pr κc ops Z υ n).Om s = fun x ↦ omSt F (υ s) (g.rad (xcOf F Z s)) (x + pZ) +
      ∑ i : Fin n, (fieldOf F Kop Pr κc ops Z υ i.val).om s (x + (xnZ - nodeN F Z i.val s)) := by
    funext x
    change omStAt F Z υ s (xnZ + x) + ∑ i : Fin n,
        (fieldsUpTo F Kop Pr κc ops Z υ n i).om s (xnZ + x - nodeN F Z i.val s) = _
    unfold omStAt
    rw [add_comm xnZ x, add_sub_assoc]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fieldsUpTo_apply, add_sub_assoc]
  have hOmW : (bg F Kop Pr κc ops W υ' n).Om s = fun x ↦
      omSt F (υ' s) (g.rad (xcOf F W s)) (x + pW) +
      ∑ i : Fin n, (fieldOf F Kop Pr κc ops W υ' i.val).om s (x + (xnW - nodeN F W i.val s)) := by
    funext x
    change omStAt F W υ' s (xnW + x) + ∑ i : Fin n,
        (fieldsUpTo F Kop Pr κc ops W υ' n i).om s (xnW + x - nodeN F W i.val s) = _
    unfold omStAt
    rw [add_comm xnW x, add_sub_assoc]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fieldsUpTo_apply, add_sub_assoc]
  have hOm : Analysis.cnorm Mx (fun x ↦
      (bg F Kop Pr κc ops Z υ n).Om s x - (bg F Kop Pr κc ops W υ' n).Om s x) ≤
      ENNReal.ofReal ((Ls * (C + C') + 4 * Cst * C) + n * (D + 4 * C0 * C)) := by
    rw [hOmZ, hOmW, ← Analysis.cnormOn_univ]
    simp only
    rw [show (fun x ↦ omSt F (υ s) (g.rad (xcOf F Z s)) (x + pZ) + ∑ i : Fin n,
        (fieldOf F Kop Pr κc ops Z υ i.val).om s (x + (xnZ - nodeN F Z i.val s)) -
        (omSt F (υ' s) (g.rad (xcOf F W s)) (x + pW) + ∑ i : Fin n,
          (fieldOf F Kop Pr κc ops W υ' i.val).om s (x + (xnW - nodeN F W i.val s)))) =
      fun x ↦ (omSt F (υ s) (g.rad (xcOf F Z s)) (x + pZ) -
        omSt F (υ' s) (g.rad (xcOf F W s)) (x + pW)) +
        ∑ i : Fin n, ((fieldOf F Kop Pr κc ops Z υ i.val).om s (x + (xnZ - nodeN F Z i.val s)) -
          (fieldOf F Kop Pr κc ops W υ' i.val).om s (x + (xnW - nodeN F W i.val s))) from by
      funext x; rw [Finset.sum_sub_distrib]; ring]
    have hS := Evolution.cnormOn_sum_le isOpen_univ (Finset.univ : Finset (Fin n))
      (fun i x ↦ (fieldOf F Kop Pr κc ops Z υ i.val).om s (x + (xnZ - nodeN F Z i.val s)) -
        (fieldOf F Kop Pr κc ops W υ' i.val).om s (x + (xnW - nodeN F W i.val s)))
      (fun i _ ↦
        (((hOZs i).comp (contDiff_id.add contDiff_const)).sub
          ((hOWs i).comp (contDiff_id.add contDiff_const))).contDiffOn)
      (fun _ ↦ D + 4 * C0 * C) (fun _ _ ↦ by positivity)
      (fun i _ ↦ keyU _ _ _ _ C0 hC0 (hOZs i) (hOWs i) (hdO i) (hOWb i) (hcdiff i))
    rw [hsumC] at hS
    exact Evolution.cnormOn_add_le isOpen_univ
        ((hstOsZ.comp (contDiff_id.add contDiff_const)).sub
          (hstOsW.comp (contDiff_id.add contDiff_const))).contDiffOn
      (ContDiff.contDiffOn (ContDiff.sum fun i _ ↦
        ((hOZs i).comp (contDiff_id.add contDiff_const)).sub
        ((hOWs i).comp (contDiff_id.add contDiff_const))))
      (by positivity) (by positivity)
        (keySt _ _ hstOsZ hstOsW hLsO (hstObW s hs0) univ isOpen_univ) hS
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hfin : 4 * ((Ls * (C + C') + 4 * Cst * C + 2 * CΓ * C) + n * (D + 4 * C0 * C)) ≤ A * S := by
    rw [hA]
    have h1 : Ls * (C + C') ≤ Ls * S := mul_le_mul_of_nonneg_left hSCC hLs0
    have h2 : Cst * C ≤ Cst * S := mul_le_mul_of_nonneg_left hSC hCst0
    have h3 : CΓ * C ≤ CΓ * S := mul_le_mul_of_nonneg_left hSC hCΓ0
    have h4 : (n : ℝ) * D ≤ n * S := mul_le_mul_of_nonneg_left hSD hnn
    have h5 : (n : ℝ) * C0 * C ≤ n * C0 * S := mul_le_mul_of_nonneg_left hSC (by positivity)
    nlinarith
  have hE : ∀ {x : ℝ}, x ≤ 4 * ((Ls * (C + C') + 4 * Cst * C + 2 * CΓ * C) + n * (D + 4 * C0 * C)) →
      x ≤ A * S := fun h ↦ h.trans hfin
  have hpos1 : 0 ≤ Ls * (C + C') := by positivity
  have hpos2 : 0 ≤ Cst * C := by positivity
  have hpos3 : 0 ≤ CΓ * C := by positivity
  have hpos4 : 0 ≤ (n : ℝ) * (D + 4 * C0 * C) := by positivity
  exact ⟨hTh.trans (ENNReal.ofReal_le_ofReal (hE (by nlinarith))),
      hOm.trans (ENNReal.ofReal_le_ofReal (hE (by nlinarith)))⟩

set_option maxHeartbeats 400000 in
-- 256374 heartbeats: 8 `nlinarith`, 16 `positivity`; 297-line proof, 46-line statement
/-- The background velocity and the node velocity of a layer along two such paths differ by at most
`A (D + C + C')`. -/
theorem tower_layers_lip_aux_bgDiffB (Mυ : ℝ) (Mx n : ℕ) (C0 : ℝ) (hC0 : 0 ≤ C0) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (t : ℝ) (Z W : ℝ → E F) (υ υ' : ℝ → ℝ) (D C C' : ℝ), 0 ≤ D → 0 ≤ C → 0 ≤ C' →
      ContinuousOn Z (Icc 0 t) → ContinuousOn W (Icc 0 t) → ContinuousOn υ (Icc 0 t) →
      ContinuousOn υ' (Icc 0 t) →
      (∀ s ∈ Icc 0 t, |υ s| ≤ Mυ) → (∀ s ∈ Icc 0 t, |υ' s| ≤ Mυ) →
      (∀ s ∈ Icc 0 t, g.NodeOK (xcOf F Z s) ∧ ∀ m, g.NodeOK (nodeN F Z m s)) →
      (∀ s ∈ Icc 0 t, g.NodeOK (xcOf F W s) ∧ ∀ m, g.NodeOK (nodeN F W m s)) →
      0 ≤ F.tIn n → (∀ i, i < n → F.tIn i ≤ F.tIn n) →
      (∀ i, i < n →
        Evolution.SmoothFam (Icc (F.tIn i) t) univ (fieldOf F Kop Pr κc ops Z υ i).Gam ∧
        Evolution.SmoothFam (Icc (F.tIn i) t) univ (fieldOf F Kop Pr κc ops Z υ i).om ∧
        (∀ q : Fin 2, Evolution.SmoothFam (Icc (F.tIn i) t) g.halfPlane (fun s y ↦
          (fieldOf F Kop Pr κc ops Z υ i).v s (y - nodeN F Z i s) q)) ∧
        ∀ s ∈ Icc (F.tIn i) t, Analysis.cnorm (Mx + 1) ((fieldOf F Kop Pr κc ops Z υ i).Gam s) ≤
          ENNReal.ofReal C0 ∧
          Analysis.cnorm (Mx + 1) ((fieldOf F Kop Pr κc ops Z υ i).om s) ≤ ENNReal.ofReal C0 ∧
          ∀ q : Fin 2, Analysis.cnormOn g.halfPlane (Mx + 1) (fun y ↦
            (fieldOf F Kop Pr κc ops Z υ i).v s (y - nodeN F Z i s) q) ≤
            ENNReal.ofReal C0) →
      (∀ i, i < n →
        Evolution.SmoothFam (Icc (F.tIn i) t) univ (fieldOf F Kop Pr κc ops W υ' i).Gam ∧
        Evolution.SmoothFam (Icc (F.tIn i) t) univ (fieldOf F Kop Pr κc ops W υ' i).om ∧
        (∀ q : Fin 2, Evolution.SmoothFam (Icc (F.tIn i) t) g.halfPlane (fun s y ↦
          (fieldOf F Kop Pr κc ops W υ' i).v s (y - nodeN F W i s) q)) ∧
        ∀ s ∈ Icc (F.tIn i) t, Analysis.cnorm (Mx + 1) ((fieldOf F Kop Pr κc ops W υ' i).Gam s) ≤
          ENNReal.ofReal C0 ∧
          Analysis.cnorm (Mx + 1) ((fieldOf F Kop Pr κc ops W υ' i).om s) ≤ ENNReal.ofReal C0 ∧
          ∀ q : Fin 2, Analysis.cnormOn g.halfPlane (Mx + 1) (fun y ↦
            (fieldOf F Kop Pr κc ops W υ' i).v s (y - nodeN F W i s) q) ≤
            ENNReal.ofReal C0) →
      (∀ i, i < n → ∀ s ∈ Icc (F.tIn i) t,
        Analysis.cnorm Mx (fun x ↦ (fieldOf F Kop Pr κc ops Z υ i).Gam s x -
          (fieldOf F Kop Pr κc ops W υ' i).Gam s x) ≤ ENNReal.ofReal D ∧
        Analysis.cnorm Mx (fun x ↦ (fieldOf F Kop Pr κc ops Z υ i).om s x -
          (fieldOf F Kop Pr κc ops W υ' i).om s x) ≤ ENNReal.ofReal D ∧
        ∀ q : Fin 2, Analysis.cnormOn g.halfPlane Mx (fun y ↦
          (fieldOf F Kop Pr κc ops Z υ i).v s (y - nodeN F Z i s) q -
          (fieldOf F Kop Pr κc ops W υ' i).v s (y - nodeN F W i s) q) ≤ ENNReal.ofReal D) →
      (∀ s ∈ Icc 0 t, ‖Z s - W s‖ ≤ C) → (∀ s ∈ Icc 0 t, |υ s - υ' s| ≤ C') →
      ∀ s ∈ Icc (F.tIn n) t,
        (∀ q : Fin 2, Analysis.cnormOn (Metric.ball (0 : R2) g.R₀) Mx
          (fun x ↦ (bg F Kop Pr κc ops Z υ n).U s x q - (bg F Kop Pr κc ops W υ' n).U s x q) ≤
            ENNReal.ofReal (A * (D + C + C'))) ∧
        ‖nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) s -
          nodeVelOf F W υ' n (fieldsUpTo F Kop Pr κc ops W υ' n) s‖ ≤
          A * (D + C + C') := by
  obtain ⟨CΓ, hCΓ0, _, _⟩ := tower_layers_reg_aux_GamBar F (g := g) (Mx + 1)
  obtain ⟨Cst, hCst0, hst⟩ := tower_layers_reg_aux_steerPath F (g := g) Mυ (Mx + 1)
  obtain ⟨Ls, hLs0, hLs⟩ := tower_layers_lip_aux_stLip F (g := g) Mυ Mx
  set A : ℝ := 4 * (Ls + 4 * Cst + 2 * CΓ + n + 4 * n * C0) with hA
  refine ⟨A, by positivity, ?_⟩
  intro t Z W υ υ' D C C' hD hC hC' hZc hWc hυc hυ'c hυb hυ'b hokZ hokW htIn hmono hfZ hfW
      hd hZW hυυ s hs
  have hH : IsOpen g.halfPlane :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  have hHc : Convex ℝ g.halfPlane := tower_layers_lip_aux_Hconv g
  set I : Set ℝ := Icc (F.tIn n) t
  have hI0 : I ⊆ Icc 0 t := Icc_subset_Icc_left htIn
  have hs0 : s ∈ Icc 0 t := hI0 hs
  have hIi : ∀ i, i < n → I ⊆ Icc (F.tIn i) t := fun i hi ↦ Icc_subset_Icc_left (hmono i hi)
  set S : ℝ := D + C + C' with hSdef
  have hSD : D ≤ S := by rw [hSdef]; linarith
  have hSC : C ≤ S := by rw [hSdef]; linarith
  have hSCC : C + C' ≤ S := by rw [hSdef]; linarith
  obtain ⟨_, -, -, c4, c5⟩ := tower_layers_lip_aux_comps F (Z s) (W s)
  have hdZ : ‖Z s - W s‖ ≤ C := hZW s hs0
  have hdxc : ‖xcOf F Z s - xcOf F W s‖ ≤ C := c4.trans hdZ
  have hdnode : ∀ m, ‖nodeN F Z m s - nodeN F W m s‖ ≤ C := by
    intro m; unfold nodeN
    split
    · exact (c5 _).trans hdZ
    · exact (c5 _).trans hdZ
  have hdυ : |υ s - υ' s| ≤ C' := hυυ s hs0
  set xnZ : R2 := nodeN F Z n s
  set xnW : R2 := nodeN F W n s
  have hxn : ‖xnZ - xnW‖ ≤ C := hdnode n
  have hball : ∀ (x : R2), g.NodeOK x → ∀ y ∈ Metric.ball (0 : R2) g.R₀, y + x ∈ g.halfPlane := by
    intro x hx y hy
    have h1 : ‖x‖ ≤ g.R₀ / 2 := hx
    rw [Metric.mem_ball, dist_zero_right] at hy
    have h2 : |y 1| ≤ ‖y‖ := abs_apply_le_norm _ 1
    have h3 : |x 1| ≤ ‖x‖ := abs_apply_le_norm _ 1
    change -g.r₀ < (y + x) 1
    rw [PiLp.add_apply]
    linarith [(abs_le.mp h2).1, (abs_le.mp h3).1, g.R₀_le, g.r₀_pos]
  have hptH : ∀ (x : R2), g.NodeOK x → x ∈ g.halfPlane := fun x hx ↦ by
    have := hball x hx 0 (Metric.mem_ball_self g.R₀_pos); rwa [zero_add] at this
  have hxnZok : g.NodeOK xnZ := (hokZ s hs0).2 n
  have hxnWok : g.NodeOK xnW := (hokW s hs0).2 n
  have hxcZok : g.NodeOK (xcOf F Z s) := (hokZ s hs0).1
  have hxcWok : g.NodeOK (xcOf F W s) := (hokW s hs0).1
  have hxcZc : ContinuousOn (xcOf F Z) (Icc 0 t) := continuousOn_xcOf F hZc
  have hxcWc : ContinuousOn (xcOf F W) (Icc 0 t) := continuousOn_xcOf F hWc
  obtain ⟨hstVZ, _, _⟩ := hst (Icc 0 t) υ (xcOf F Z) hυc hxcZc hυb (fun s hs ↦ (hokZ s hs).1)
  obtain ⟨hstVW, _, _⟩ := hst (Icc 0 t) υ' (xcOf F W) hυ'c hxcWc hυ'b (fun s hs ↦ (hokW s hs).1)
  obtain ⟨hLsV, _⟩ := hLs (υ s) (υ' s) (xcOf F Z s) (xcOf F W s) (hυb s hs0)
      (hυ'b s hs0) hxcZok hxcWok
  have hLsb : Ls * (|υ s - υ' s| + ‖xcOf F Z s - xcOf F W s‖) ≤ Ls * (C + C') :=
    mul_le_mul_of_nonneg_left (by linarith) hLs0
  have hsi : ∀ i : Fin n, s ∈ Icc (F.tIn i.val) t := fun i ↦ hIi i.val i.isLt hs
  have hVZs : ∀ (i : Fin n) (q : Fin 2),
      ContDiffOn ℝ ∞ (fun y ↦ (fieldOf F Kop Pr κc ops Z υ i.val).v s (y - nodeN F Z i.val s) q)
      g.halfPlane :=
    fun i q ↦ ((hfZ i.val i.isLt).2.2.1 q).smooth s (hsi i)
  have hVWs : ∀ (i : Fin n) (q : Fin 2),
      ContDiffOn ℝ ∞ (fun y ↦ (fieldOf F Kop Pr κc ops W υ' i.val).v s (y - nodeN F W i.val s) q)
      g.halfPlane :=
    fun i q ↦ ((hfW i.val i.isLt).2.2.1 q).smooth s (hsi i)
  have hVWb : ∀ (i : Fin n) (q : Fin 2), Analysis.cnormOn g.halfPlane (Mx + 1)
      (fun y ↦ (fieldOf F Kop Pr κc ops W υ' i.val).v s (y - nodeN F W i.val s) q) ≤
        ENNReal.ofReal C0 := fun i q ↦
    ((hfW i.val i.isLt).2.2.2 s (hsi i)).2.2 q
  have hdV : ∀ (i : Fin n) (q : Fin 2),
      Analysis.cnormOn g.halfPlane Mx (fun y ↦
        (fieldOf F Kop Pr κc ops Z υ i.val).v s (y - nodeN F Z i.val s) q -
      (fieldOf F Kop Pr κc ops W υ' i.val).v s (y - nodeN F W i.val s) q) ≤
        ENNReal.ofReal D := fun i q ↦ (hd i.val i.isLt s (hsi i)).2.2 q
  have hsumC : ∀ (b : ℝ), ∑ _i : Fin n, b = n * b := fun b ↦ by
    simp [Finset.sum_const, nsmul_eq_mul]
  set pZ : R2 := xnZ - xcOf F Z s with hpZ
  set pW : R2 := xnW - xcOf F W s with hpW
  have hp : ‖pZ - pW‖ ≤ 2 * C := by
    calc ‖pZ - pW‖ = ‖(xnZ - xnW) - (xcOf F Z s - xcOf F W s)‖ := by rw [hpZ, hpW]; congr 1; abel
      _ ≤ ‖xnZ - xnW‖ + ‖xcOf F Z s - xcOf F W s‖ := norm_sub_le _ _
      _ ≤ 2 * C := by linarith
  have hstVsZ : ∀ q : Fin 2, ContDiff ℝ ∞ (fun y ↦ vSt F (υ s) (g.rad (xcOf F Z s)) y q) :=
    fun q ↦ contDiffOn_univ.1 ((hstVZ q).1.smooth s hs0)
  have hstVsW : ∀ q : Fin 2, ContDiff ℝ ∞ (fun y ↦ vSt F (υ' s) (g.rad (xcOf F W s)) y q) :=
    fun q ↦ contDiffOn_univ.1 ((hstVW q).1.smooth s hs0)
  have keySt : ∀ (f g : R2 → ℝ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      Analysis.cnorm Mx (fun x ↦ f x - g x) ≤
        ENNReal.ofReal (Ls * (|υ s - υ' s| + ‖xcOf F Z s - xcOf F W s‖)) →
      Analysis.cnorm (Mx + 1) g ≤ ENNReal.ofReal Cst → ∀ (S' : Set R2), IsOpen S' →
      Analysis.cnormOn S' Mx (fun x ↦ f (x + pZ) - g (x + pW)) ≤
        ENNReal.ofReal (Ls * (C + C') + 4 * Cst * C) := by
    intro f g hf hg hfg hgb S' hS'
    have h1 : Analysis.cnormOn S' Mx (fun x ↦ f (x + pZ) - g (x + pZ)) ≤
        ENNReal.ofReal (Ls * (C + C')) := by
      refine (Analysis.cnormOn_mono_set (Set.subset_univ _) Mx _).trans ?_
      rw [Analysis.cnormOn_univ]; exact (tower_layers_reg_aux_cnorm_translate
          (by positivity) hfg pZ).trans (ENNReal.ofReal_le_ofReal hLsb)
    have h2 : Analysis.cnormOn S' Mx (fun x ↦ g (x + pZ) - g (x + pW)) ≤
        ENNReal.ofReal (4 * Cst * C) := by
      have hgb' : Analysis.cnormOn univ (Mx + 1) g ≤ ENNReal.ofReal Cst := by
        rw [Analysis.cnormOn_univ]; exact hgb
      exact (tower_layers_lip_aux_transLip isOpen_univ convex_univ hS' hg.contDiffOn hCst0 hgb'
        (fun _ _ ↦ Set.mem_univ _) (fun _ _ ↦ Set.mem_univ _)).trans (ENNReal.ofReal_le_ofReal
          (by nlinarith))
    exact tower_layers_lip_aux_via hS' ((hf.comp (contDiff_id.add contDiff_const)).contDiffOn)
      ((hg.comp (contDiff_id.add contDiff_const)).contDiffOn)
        ((hg.comp (contDiff_id.add contDiff_const)).contDiffOn)
      (by positivity) (by positivity) h1 h2
  have hvelZ : nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) s =
      vSt F (υ s) (g.rad (xcOf F Z s)) pZ +
      ∑ i : Fin n, (fieldOf F Kop Pr κc ops Z υ i.val).v s (xnZ - nodeN F Z i.val s) :=
    tower_layers_reg_aux_UltAt_eq F Kop Pr κc ops Z υ n s xnZ
  have hvelW : nodeVelOf F W υ' n (fieldsUpTo F Kop Pr κc ops W υ' n) s =
      vSt F (υ' s) (g.rad (xcOf F W s)) pW +
      ∑ i : Fin n, (fieldOf F Kop Pr κc ops W υ' i.val).v s (xnW - nodeN F W i.val s) :=
    tower_layers_reg_aux_UltAt_eq F Kop Pr κc ops W υ' n s xnW
  have hvelq : ∀ q : Fin 2, |nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) s q -
      nodeVelOf F W υ' n (fieldsUpTo F Kop Pr κc ops W υ' n) s q| ≤
      (Ls * (C + C') + 4 * Cst * C) + n * (D + 2 * C0 * C) := by
    intro q
    rw [hvelZ, hvelW, PiLp.add_apply, PiLp.add_apply, tower_layers_reg_aux_sumApplyFin,
        tower_layers_reg_aux_sumApplyFin]
    have e1 : vSt F (υ s) (g.rad (xcOf F Z s)) pZ q + ∑ i : Fin n,
        (fieldOf F Kop Pr κc ops Z υ i.val).v s (xnZ - nodeN F Z i.val s) q -
        (vSt F (υ' s) (g.rad (xcOf F W s)) pW q + ∑ i : Fin n,
          (fieldOf F Kop Pr κc ops W υ' i.val).v s (xnW - nodeN F W i.val s) q) =
      (vSt F (υ s) (g.rad (xcOf F Z s)) pZ q - vSt F (υ' s) (g.rad (xcOf F W s)) pW q) +
        ∑ i : Fin n, ((fieldOf F Kop Pr κc ops Z υ i.val).v s (xnZ - nodeN F Z i.val s) q -
          (fieldOf F Kop Pr κc ops W υ' i.val).v s (xnW - nodeN F W i.val s) q) := by
      cas
    rw [e1]
    have hstv : |vSt F (υ s) (g.rad (xcOf F Z s)) pZ q - vSt F (υ' s) (g.rad (xcOf F W s)) pW q| ≤
        Ls * (C + C') + 4 * Cst * C := by
      have h1 : Analysis.cnormOn univ Mx (fun y ↦
          vSt F (υ s) (g.rad (xcOf F Z s)) y q - vSt F (υ' s) (g.rad (xcOf F W s)) y q) ≤
          ENNReal.ofReal (Ls * (C + C')) := by
            rw [Analysis.cnormOn_univ]; exact (hLsV q).trans (ENNReal.ofReal_le_ofReal hLsb)
      have h2 : Analysis.cnormOn univ (Mx + 1) (fun y ↦ vSt F (υ' s) (g.rad (xcOf F W s)) y q) ≤
          ENNReal.ofReal Cst := by
        rw [Analysis.cnormOn_univ]; exact (hstVW q).2 s hs0
      have := tower_layers_lip_aux_ptVia isOpen_univ convex_univ (hstVsZ q).contDiffOn
          (hstVsW q).contDiffOn (by positivity) hCst0 h1 h2
        (a := pZ) (b := pW) (Set.mem_univ _) (Set.mem_univ _)
      refine this.trans ?_
      nlinarith
    have hWv : ∀ i : Fin n, |(fieldOf F Kop Pr κc ops Z υ i.val).v s (xnZ - nodeN F Z i.val s) q -
        (fieldOf F Kop Pr κc ops W υ' i.val).v s (xnW - nodeN F W i.val s) q| ≤
        D + 2 * C0 * C := by
      intro i
      have := tower_layers_lip_aux_ptVia hH hHc (hVZs i q) (hVWs i q) hD hC0 (hdV i q) (hVWb i q)
          (hptH _ hxnZok) (hptH _ hxnWok)
      refine this.trans ?_
      nlinarith [hxn]
    calc |(vSt F (υ s) (g.rad (xcOf F Z s)) pZ q - vSt F (υ' s) (g.rad (xcOf F W s)) pW q) +
          ∑ i : Fin n, ((fieldOf F Kop Pr κc ops Z υ i.val).v s (xnZ - nodeN F Z i.val s) q -
            (fieldOf F Kop Pr κc ops W υ' i.val).v s (xnW - nodeN F W i.val s) q)|
        ≤ |vSt F (υ s) (g.rad (xcOf F Z s)) pZ q - vSt F (υ' s) (g.rad (xcOf F W s)) pW q| +
          ∑ i : Fin n, |(fieldOf F Kop Pr κc ops Z υ i.val).v s (xnZ - nodeN F Z i.val s) q -
            (fieldOf F Kop Pr κc ops W υ' i.val).v s (xnW - nodeN F W i.val s) q| :=
          (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ (Ls * (C + C') + 4 * Cst * C) + ∑ _i : Fin n, (D + 2 * C0 * C) :=
        add_le_add hstv (Finset.sum_le_sum fun i _ ↦ hWv i)
      _ = (Ls * (C + C') + 4 * Cst * C) + n * (D + 2 * C0 * C) := by rw [hsumC]
  have hvel : ‖nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) s -
      nodeVelOf F W υ' n (fieldsUpTo F Kop Pr κc ops W υ' n) s‖ ≤
      2 * ((Ls * (C + C') + 4 * Cst * C) + n * (D + 2 * C0 * C)) := by
    rw [eq_smul_e_add_smul_e (nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) s -
        nodeVelOf F W υ' n (fieldsUpTo F Kop Pr κc ops W υ' n) s)]
    refine (BoussinesqBlowup.norm_smul_e_add_smul_e_le _ _).trans ?_
    rw [PiLp.sub_apply, PiLp.sub_apply]
    linarith [hvelq 0, hvelq 1]
  have hUZ : ∀ q : Fin 2, (fun x ↦ (bg F Kop Pr κc ops Z υ n).U s x q) = fun x ↦
      vSt F (υ s) (g.rad (xcOf F Z s)) (x + pZ) q + ∑ i : Fin n,
        (fieldOf F Kop Pr κc ops Z υ i.val).v s ((x + xnZ) - nodeN F Z i.val s) q -
        nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) s q := by
    intro q; funext x
    change (UltAt F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) s (xnZ + x) -
        nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) s) q = _
    rw [PiLp.sub_apply, tower_layers_reg_aux_UltAt_eq, PiLp.add_apply,
        tower_layers_reg_aux_sumApplyFin, add_comm xnZ x, add_sub_assoc x xnZ (xcOf F Z s)]
  have hUW : ∀ q : Fin 2, (fun x ↦ (bg F Kop Pr κc ops W υ' n).U s x q) = fun x ↦
      vSt F (υ' s) (g.rad (xcOf F W s)) (x + pW) q + ∑ i : Fin n,
        (fieldOf F Kop Pr κc ops W υ' i.val).v s ((x + xnW) - nodeN F W i.val s) q -
        nodeVelOf F W υ' n (fieldsUpTo F Kop Pr κc ops W υ' n) s q := by
    intro q; funext x
    change (UltAt F W υ' n (fieldsUpTo F Kop Pr κc ops W υ' n) s (xnW + x) -
        nodeVelOf F W υ' n (fieldsUpTo F Kop Pr κc ops W υ' n) s) q = _
    rw [PiLp.sub_apply, tower_layers_reg_aux_UltAt_eq, PiLp.add_apply,
        tower_layers_reg_aux_sumApplyFin, add_comm xnW x, add_sub_assoc x xnW (xcOf F W s)]
  have hU : ∀ q : Fin 2, Analysis.cnormOn (Metric.ball (0 : R2) g.R₀) Mx
      (fun x ↦ (bg F Kop Pr κc ops Z υ n).U s x q - (bg F Kop Pr κc ops W υ' n).U s x q) ≤
      ENNReal.ofReal (((Ls * (C + C') + 4 * Cst * C) + n * (D + 2 * C0 * C)) +
        2 * ((Ls * (C + C') + 4 * Cst * C) + n * (D + 2 * C0 * C))) := by
    intro q
    have hBo : IsOpen (Metric.ball (0 : R2) g.R₀) := Metric.isOpen_ball
    rw [show (fun x ↦ (bg F Kop Pr κc ops Z υ n).U s x q - (bg F Kop Pr κc ops W υ' n).U s x q) =
        fun x ↦ (fun x ↦ (bg F Kop Pr κc ops Z υ n).U s x q) x -
          (fun x ↦ (bg F Kop Pr κc ops W υ' n).U s x q) x from rfl, hUZ q, hUW q]
    simp only
    rw [show (fun x ↦ vSt F (υ s) (g.rad (xcOf F Z s)) (x + pZ) q + ∑ i : Fin n,
        (fieldOf F Kop Pr κc ops Z υ i.val).v s ((x + xnZ) - nodeN F Z i.val s) q -
          nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) s q -
        (vSt F (υ' s) (g.rad (xcOf F W s)) (x + pW) q + ∑ i : Fin n,
          (fieldOf F Kop Pr κc ops W υ' i.val).v s ((x + xnW) - nodeN F W i.val s) q -
          nodeVelOf F W υ' n (fieldsUpTo F Kop Pr κc ops W υ' n) s q)) =
      fun x ↦
        ((vSt F (υ s) (g.rad (xcOf F Z s)) (x + pZ) q -
          vSt F (υ' s) (g.rad (xcOf F W s)) (x + pW) q) +
        ∑ i : Fin n, ((fieldOf F Kop Pr κc ops Z υ i.val).v s ((x + xnZ) - nodeN F Z i.val s) q -
          (fieldOf F Kop Pr κc ops W υ' i.val).v s ((x + xnW) - nodeN F W i.val s) q)) -
        (fun _ ↦ nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) s q -
          nodeVelOf F W υ' n (fieldsUpTo F Kop Pr κc ops W υ' n) s q) x from by
      funext x; rw [Finset.sum_sub_distrib]; ring]
    have hWfam : ∀ i : Fin n,
        ContDiffOn ℝ ∞ (fun x ↦ (fieldOf F Kop Pr κc ops Z υ i.val).v s
          ((x + xnZ) - nodeN F Z i.val s) q) (Metric.ball 0 g.R₀) ∧
        ContDiffOn ℝ ∞ (fun x ↦ (fieldOf F Kop Pr κc ops W υ' i.val).v s
          ((x + xnW) - nodeN F W i.val s) q) (Metric.ball 0 g.R₀) ∧
        Analysis.cnormOn (Metric.ball (0 : R2) g.R₀) Mx (fun x ↦
          (fieldOf F Kop Pr κc ops Z υ i.val).v s ((x + xnZ) - nodeN F Z i.val s) q -
          (fieldOf F Kop Pr κc ops W υ' i.val).v s ((x + xnW) - nodeN F W i.val s) q) ≤
            ENNReal.ofReal (D + 2 * C0 * C) := by
      intro i
      have htr : ∀ (φ : R2 → ℝ) (c : R2), ContDiffOn ℝ ∞ φ g.halfPlane → g.NodeOK c →
          ContDiffOn ℝ ∞ (fun x ↦ φ (x + c)) (Metric.ball (0 : R2) g.R₀) := fun φ c hφ hc ↦
        hφ.comp (contDiff_id.add contDiff_const).contDiffOn (fun x hx ↦ hball c hc x hx)
      have hcZ : ContDiffOn ℝ ∞ (fun x ↦
          (fieldOf F Kop Pr κc ops Z υ i.val).v s ((x + xnZ) - nodeN F Z i.val s) q)
          (Metric.ball 0 g.R₀) :=
        htr (fun y ↦ (fieldOf F Kop Pr κc ops Z υ i.val).v s (y - nodeN F Z i.val s) q) xnZ
          (hVZs i q) hxnZok
      have hcW : ContDiffOn ℝ ∞ (fun x ↦
          (fieldOf F Kop Pr κc ops W υ' i.val).v s ((x + xnW) - nodeN F W i.val s) q)
          (Metric.ball 0 g.R₀) :=
        htr (fun y ↦ (fieldOf F Kop Pr κc ops W υ' i.val).v s (y - nodeN F W i.val s) q) xnW
          (hVWs i q) hxnWok
      have hcWZ : ContDiffOn ℝ ∞ (fun x ↦
          (fieldOf F Kop Pr κc ops W υ' i.val).v s ((x + xnZ) - nodeN F W i.val s) q)
          (Metric.ball 0 g.R₀) :=
        htr (fun y ↦ (fieldOf F Kop Pr κc ops W υ' i.val).v s (y - nodeN F W i.val s) q) xnZ
          (hVWs i q) hxnZok
      refine ⟨hcZ, hcW, ?_⟩
      have h1 := tower_layers_reg_aux_cnormOn_translate hD (hdV i q)
          (S := Metric.ball (0 : R2) g.R₀) (c := xnZ) (fun x hx ↦ hball _ hxnZok x hx)
      have h2 := tower_layers_lip_aux_transLip hH hHc hBo (hVWs i q) hC0 (hVWb i q)
          (a := xnZ) (b := xnW)
        (fun x hx ↦ hball _ hxnZok x hx) (fun x hx ↦ hball _ hxnWok x hx)
      have := tower_layers_lip_aux_via hBo hcZ hcW hcWZ hD (by positivity) h1 h2
      exact this.trans (ENNReal.ofReal_le_ofReal (by nlinarith [hxn]))
    have hS := Evolution.cnormOn_sum_le hBo (Finset.univ : Finset (Fin n))
      (fun i x ↦ (fieldOf F Kop Pr κc ops Z υ i.val).v s ((x + xnZ) - nodeN F Z i.val s) q -
        (fieldOf F Kop Pr κc ops W υ' i.val).v s ((x + xnW) - nodeN F W i.val s) q)
      (fun i _ ↦ (hWfam i).1.sub (hWfam i).2.1) (fun _ ↦ D + 2 * C0 * C) (fun _ _ ↦ by positivity)
        (fun i _ ↦ (hWfam i).2.2)
    rw [hsumC] at hS
    have hst := keySt (fun y ↦ vSt F (υ s) (g.rad (xcOf F Z s)) y q) (fun y ↦
        vSt F (υ' s) (g.rad (xcOf F W s)) y q)
      (hstVsZ q) (hstVsW q) (hLsV q) ((hstVW q).2 s hs0) (Metric.ball (0 : R2) g.R₀) hBo
    have hsm1 : ContDiffOn ℝ ∞ (fun x ↦ vSt F (υ s) (g.rad (xcOf F Z s)) (x + pZ) q -
        vSt F (υ' s) (g.rad (xcOf F W s)) (x + pW) q) (Metric.ball 0 g.R₀) :=
      (((hstVsZ q).comp (contDiff_id.add contDiff_const)).sub
        ((hstVsW q).comp (contDiff_id.add contDiff_const))).contDiffOn
    have hsm2 : ContDiffOn ℝ ∞ (fun x ↦
        ∑ i : Fin n, ((fieldOf F Kop Pr κc ops Z υ i.val).v s ((x + xnZ) - nodeN F Z i.val s) q -
        (fieldOf F Kop Pr κc ops W υ' i.val).v s ((x + xnW) - nodeN F W i.val s) q))
          (Metric.ball 0 g.R₀) :=
      ContDiffOn.sum fun i _ ↦ (hWfam i).1.sub (hWfam i).2.1
    have hadd := Evolution.cnormOn_add_le hBo hsm1 hsm2 (by positivity) (by positivity) hst hS
    have hK : Analysis.cnormOn (Metric.ball (0 : R2) g.R₀) Mx (fun _ ↦
        nodeVelOf F Z υ n (fieldsUpTo F Kop Pr κc ops Z υ n) s q -
        nodeVelOf F W υ' n (fieldsUpTo F Kop Pr κc ops W υ' n) s q) ≤
          ENNReal.ofReal (2 * ((Ls * (C + C') + 4 * Cst * C) + n * (D + 2 * C0 * C))) :=
      (Evolution.cnormOn_const_le _ _ _).trans
        (ENNReal.ofReal_le_ofReal
          (by linarith [hvelq q, abs_nonneg (nodeVelOf F Z υ n
            (fieldsUpTo F Kop Pr κc ops Z υ n) s q -
        nodeVelOf F W υ' n (fieldsUpTo F Kop Pr κc ops W υ' n) s q)]))
    exact Evolution.cnormOn_sub_le hBo (hsm1.add hsm2) contDiffOn_const (by positivity)
        (by positivity) hadd hK
  have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hfin : 4 * ((Ls * (C + C') + 4 * Cst * C + 2 * CΓ * C) + n * (D + 4 * C0 * C)) ≤ A * S := by
    rw [hA]
    have h1 : Ls * (C + C') ≤ Ls * S := mul_le_mul_of_nonneg_left hSCC hLs0
    have h2 : Cst * C ≤ Cst * S := mul_le_mul_of_nonneg_left hSC hCst0
    have h3 : CΓ * C ≤ CΓ * S := mul_le_mul_of_nonneg_left hSC hCΓ0
    have h4 : (n : ℝ) * D ≤ n * S := mul_le_mul_of_nonneg_left hSD hnn
    have h5 : (n : ℝ) * C0 * C ≤ n * C0 * S := mul_le_mul_of_nonneg_left hSC (by positivity)
    nlinarith
  have hE : ∀ {x : ℝ}, x ≤ 4 * ((Ls * (C + C') + 4 * Cst * C + 2 * CΓ * C) + n * (D + 4 * C0 * C)) →
      x ≤ A * S := fun h ↦ h.trans hfin
  have hpos1 : 0 ≤ Ls * (C + C') := by positivity
  have hpos2 : 0 ≤ Cst * C := by positivity
  have hpos3 : 0 ≤ CΓ * C := by positivity
  have hpos4 : 0 ≤ (n : ℝ) * (D + 4 * C0 * C) := by positivity
  have hpos5 : (n : ℝ) * (D + 2 * C0 * C) ≤ n * (D + 4 * C0 * C) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hnn
  exact ⟨fun q ↦ (hU q).trans (ENNReal.ofReal_le_ofReal (hE (by nlinarith))),
      hvel.trans (hE (by nlinarith))⟩

/-- `|A X - A' X'| ≤ |A - A'| |X| + |A'| |X - X'|`. -/
theorem tower_layers_lip_aux_comp_diff (A A' X X' : R2 →L[ℝ] R2) :
    ‖A.comp X - A'.comp X'‖ ≤ ‖A - A'‖ * ‖X‖ + ‖A'‖ * ‖X - X'‖ := by
  have e1 : A.comp X - A'.comp X' = (A - A').comp X + A'.comp (X - X') := by norm_num
  rw [e1]
  exact (norm_add_le _ _).trans
      (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _))

/-- Ratios of numbers in `[7 r₀/8, 9 r₀/8]` that differ by at most `C` differ by at most
`4 C / r₀`. -/
private theorem tower_layers_lip_aux_ratio {a a' b b' C : ℝ} (ha : 7 * g.r₀ / 8 ≤ a)
    (ha2 : a ≤ 9 * g.r₀ / 8) (ha' : 7 * g.r₀ / 8 ≤ a') (ha2' : a' ≤ 9 * g.r₀ / 8)
    (hb : 7 * g.r₀ / 8 ≤ b) (hb' : 7 * g.r₀ / 8 ≤ b') (hb2' : b' ≤ 9 * g.r₀ / 8)
    (hda : |a - a'| ≤ C) (hdb : |b - b'| ≤ C) : |a / b - a' / b'| ≤ 4 / g.r₀ * C := by
  have hr := g.r₀_pos
  have hb0 : 0 < b := by linarith
  have hb0' : 0 < b' := by linarith
  have hC : 0 ≤ C := (abs_nonneg _).trans hda
  rw [div_sub_div _ _ hb0.ne' hb0'.ne', abs_div, abs_of_pos (mul_pos hb0 hb0'),
      div_le_iff₀ (mul_pos hb0 hb0')]
  have hnum : |a * b' - b * a'| ≤ 9 * g.r₀ / 4 * C := by
    have e1 : a * b' - b * a' = (a - a') * b' + a' * (b' - b) := by ring
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos hb0',
        abs_of_pos (by linarith : (0 : ℝ) < a'), abs_sub_comm b' b]
    nlinarith
  have hden : (7 * g.r₀ / 8) * (7 * g.r₀ / 8) ≤ b * b' :=
    mul_le_mul hb hb' (by positivity) (by linarith)
  calc |a * b' - b * a'| ≤ 9 * g.r₀ / 4 * C := hnum
    _ ≤ 4 / g.r₀ * C * ((7 * g.r₀ / 8) * (7 * g.r₀ / 8)) := by
        rw [show 4 / g.r₀ * C * ((7 * g.r₀ / 8) * (7 * g.r₀ / 8)) =
            (49 / 16) * g.r₀ * C by field_simp; ring]
        nlinarith
    _ ≤ 4 / g.r₀ * C * (b * b') := mul_le_mul_of_nonneg_left hden (by positivity)

/-- The conjugation factor and its inverse are `4 / r₀`-Lipschitz in the nodes. -/
theorem tower_field_aux_cfLip (Z W : ℝ → E F) (n : ℕ) (u C : ℝ)
    (hZu : g.NodeOK (nodeN F Z n u)) (hWu : g.NodeOK (nodeN F W n u))
    (hZ0 : g.NodeOK (nodeN F Z n (F.tIn n))) (hW0 : g.NodeOK (nodeN F W n (F.tIn n)))
    (hdu : ‖nodeN F Z n u - nodeN F W n u‖ ≤ C)
    (hd0 : ‖nodeN F Z n (F.tIn n) - nodeN F W n (F.tIn n)‖ ≤ C) :
    |conjFactor F Z n u - conjFactor F W n u| ≤ 4 / g.r₀ * C ∧
        |(conjFactor F Z n u)⁻¹ - (conjFactor F W n u)⁻¹| ≤ 4 / g.r₀ * C := by
  obtain ⟨a1, a2⟩ := tower_layers_reg_aux_rad_bounds (g := g) hZu
  obtain ⟨a1', a2'⟩ := tower_layers_reg_aux_rad_bounds (g := g) hWu
  obtain ⟨b1, b2⟩ := tower_layers_reg_aux_rad_bounds (g := g) hZ0
  obtain ⟨b1', b2'⟩ := tower_layers_reg_aux_rad_bounds (g := g) hW0
  have hrd : ∀ (x y : R2), ‖x - y‖ ≤ C → |g.rad x - g.rad y| ≤ C := fun x y hxy ↦ by
    have : g.rad x - g.rad y = (x - y) 1 := by
      change g.r₀ + x 1 - (g.r₀ + y 1) = (x - y) 1
      rw [PiLp.sub_apply]; ring
    rw [this]; exact (abs_apply_le_norm _ 1).trans hxy
  constructor
  · exact tower_layers_lip_aux_ratio (g := g) a1 a2 a1' a2' b1 b1' b2' (hrd _ _ hdu) (hrd _ _ hd0)
  · unfold conjFactor; rw [inv_div, inv_div]
    exact tower_layers_lip_aux_ratio (g := g) b1 b2 b1' b2' a1 a1' a2' (hrd _ _ hd0) (hrd _ _ hdu)

end Evolution
end Ring
end EulerBlowup
