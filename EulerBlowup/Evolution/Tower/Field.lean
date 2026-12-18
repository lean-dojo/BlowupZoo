/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

public import EulerBlowup.Evolution.Tower.Field.Volterra

/-!
# Smoothness in time of the tower field

Along a `C^n` path that stays where a steering law is `C^n`, the tower field `G0` is `C^n` in time
(`tower_timeSmooth`), since the base layer, the stirrer, the backgrounds, the propagators and the
layers are (`tower_timeSmooth_aux_layersN`). A solution of the tower system with a smooth steering
law lies in the smooth path class, by bootstrapping one order at a time (`stage_path_smooth`), and
along it the layer fields, backgrounds and stirrer are jointly smooth in time and space
(`tower_fields_jointSmooth`). The steering rate `rate_fixedPoint` and the field `G` are in
`EulerBlowup.Evolution.Tower.Field.SteeringRate`, and the Volterra property `tower_field` and
the path class in `EulerBlowup.Evolution.Tower.Field.Volterra`.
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

/-- Translating a `C^n` family by a `C^n` path gives a `C^n` family. -/
private theorem tower_timeSmooth_aux_translateN {n : ℕ∞} {P : Set ℝ} {f : ℝ → R2 → ℝ}
    (hf : Evolution.SmoothFamN n P univ f)
    {c : ℝ → R2} (hc : ContDiffOn ℝ n c P) :
      Evolution.SmoothFamN n P univ (fun t x ↦ f t (x + c t)) := by
  refine ⟨fun t ht ↦
      ((contDiffOn_univ.1 (hf.smooth t ht)).comp (contDiff_id.add contDiff_const)).contDiffOn,
      fun w ↦ ?_⟩
  have hmap : ContDiffOn ℝ n (fun z : ℝ × R2 ↦ (z.1, z.2 + c z.1)) (P ×ˢ (univ : Set R2)) :=
    contDiffOn_fst.prodMk (contDiffOn_snd.add (hc.comp contDiffOn_fst fun z hz ↦ hz.1))
  refine ((hf.joint w).comp hmap fun z hz ↦ ⟨hz.1, Set.mem_univ _⟩).congr fun z _ ↦ ?_
  change iteratedPartialDeriv w (fun x ↦ f z.1 (x + c z.1)) z.2 =
      iteratedPartialDeriv w (f z.1) (z.2 + c z.1)
  rw [tower_layers_reg_aux_iter_translate]

/-- The same on subsets. -/
private theorem tower_timeSmooth_aux_translateNOn {n : ℕ∞} {P : Set ℝ} {H S : Set R2}
    {f : ℝ → R2 → ℝ} (hf : Evolution.SmoothFamN n P H f) {c : ℝ → R2} (hc : ContDiffOn ℝ n c P)
    (hcS : ∀ t ∈ P, ∀ x ∈ S, x + c t ∈ H) :
      Evolution.SmoothFamN n P S (fun t x ↦ f t (x + c t)) := by
  refine ⟨fun t ht ↦ (hf.smooth t ht).comp (contDiff_id.add contDiff_const).contDiffOn
      (fun x hx ↦ hcS t ht x hx), fun w ↦ ?_⟩
  have hmap : ContDiffOn ℝ n (fun z : ℝ × R2 ↦ (z.1, z.2 + c z.1)) (P ×ˢ S) :=
    contDiffOn_fst.prodMk (contDiffOn_snd.add (hc.comp contDiffOn_fst fun z hz ↦ hz.1))
  refine ((hf.joint w).comp hmap fun z hz ↦ ⟨hz.1, hcS z.1 hz.1 z.2 hz.2⟩).congr fun z _ ↦ ?_
  change iteratedPartialDeriv w (fun x ↦ f z.1 (x + c z.1)) z.2 =
      iteratedPartialDeriv w (f z.1) (z.2 + c z.1)
  rw [tower_layers_reg_aux_iter_translate]

/-- Iterated partials of a `C^n` family evaluated along a `C^n` path are `C^n` in time. -/
private theorem tower_timeSmooth_aux_evalN {n : ℕ∞} {P : Set ℝ} {S : Set R2} {f : ℝ → R2 → ℝ}
    (hf : Evolution.SmoothFamN n P S f)
    {γ : ℝ → R2} (hγ : ContDiffOn ℝ n γ P) (hγS : ∀ t ∈ P, γ t ∈ S) (w : List (Fin 2)) :
    ContDiffOn ℝ n (fun t ↦ iteratedPartialDeriv w (f t) (γ t)) P :=
  (hf.joint w).comp (contDiffOn_id.prodMk hγ) fun t ht ↦ ⟨ht, hγS t ht⟩

/-- The gradient of a `C^n` vector family along a `C^n` path is `C^n` in time. -/
theorem tower_timeSmooth_aux_gradN {n : ℕ∞} {P : Set ℝ} {H : Set R2} (hH : IsOpen H)
    (v : ℝ → R2 → R2)
    (hv : ∀ q : Fin 2, Evolution.SmoothFamN n P H (fun t x ↦ v t x q)) {γ : ℝ → R2}
    (hγ : ContDiffOn ℝ n γ P) (hγS : ∀ t ∈ P, γ t ∈ H) :
    ContDiffOn ℝ n (fun t ↦ fderiv ℝ (v t) (γ t)) P := by
  have hentry : ∀ t ∈ P, ∀ j q : Fin 2, fderiv ℝ (v t) (γ t) (e j) q =
      iteratedPartialDeriv [j] (fun x ↦ v t x q) (γ t) := by
    intro t ht j q
    have hdiff : DifferentiableAt ℝ (v t) (γ t) :=
      ((contDiffOn_euclidean.2 fun q ↦ (hv q).smooth t ht).contDiffAt
        (hH.mem_nhds (hγS t ht))).differentiableAt (by simp)
    have hc := ((EuclideanSpace.proj (𝕜 := ℝ) q).hasFDerivAt.comp (γ t) hdiff.hasFDerivAt).fderiv
    change _ = fderiv ℝ (fun x ↦ v t x q) (γ t) (e j)
    have e1 : (fun x ↦ v t x q) = (EuclideanSpace.proj q) ∘ v t := rfl
    rw [e1, hc]; rfl
  refine contDiffOn_clm_apply.2 fun y ↦ ?_
  have hv2 : ∀ w : R2, w = (w 0) • e 0 + (w 1) • e 1 := fun w ↦ by ext i; fin_cases i <;> simp [e]
  have hexp : ∀ t ∈ P, fderiv ℝ (v t) (γ t) y =
      ∑ j : Fin 2, ∑ q : Fin 2, (y j * iteratedPartialDeriv [j] (fun x ↦ v t x q) (γ t)) • e q := by
    intro t ht
    conv_lhs => rw [hv2 y]
    rw [map_add, map_smul, map_smul, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    rw [hv2 (fderiv ℝ (v t) (γ t) (e 0)), hv2 (fderiv ℝ (v t) (γ t) (e 1))]
    simp only [hentry t ht, smul_add, smul_smul]
  refine ContDiffOn.congr ?_ hexp
  refine ContDiffOn.sum fun j _ ↦ ContDiffOn.sum fun q _ ↦ ?_
  exact (contDiffOn_const.mul (tower_timeSmooth_aux_evalN (hv q) hγ hγS [j])).smul contDiffOn_const

/-- The base layer is `C^n` in time along a `C^n` path. -/
private theorem tower_timeSmooth_aux_baseN {n : ℕ∞} (T' : ℝ) (hT0 : F.tIn 0 < T') (h0 : 0 ≤ F.tIn 0)
    (Z : ℝ → E F) (υ : ℝ → ℝ)
    (hψ : ContDiffOn ℝ n (ψOf F Z) (Icc 0 T')) (hΩ : ContDiffOn ℝ n (Om0Of F Z) (Icc 0 T'))
    (hc : ContDiffOn ℝ n (cOf F Z) (Icc 0 T'))
    (hxc : ContDiffOn ℝ n (xcOf F Z) (Icc 0 T'))
    (hx0 : ContDiffOn ℝ n (nodeOf F Z ⟨0, by omega⟩) (Icc (F.tIn 0) T')) :
    Evolution.SmoothFamN n (Icc (F.tIn 0) T') univ (fieldOf F Kop Pr κc ops Z υ 0).Gam ∧
    Evolution.SmoothFamN n (Icc (F.tIn 0) T') univ (fieldOf F Kop Pr κc ops Z υ 0).om ∧
    ∀ q : Fin 2, Evolution.SmoothFamN n (Icc (F.tIn 0) T') g.halfPlane (fun t y ↦
      (fieldOf F Kop Pr κc ops Z υ 0).v t (y - nodeN F Z 0 t) q) := by
  set I : Set ℝ := Icc (F.tIn 0) T'
  have hIu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hT0
  have hI0 : I ⊆ Icc 0 T' := Icc_subset_Icc_left h0
  set θZ : ℝ → ℝ × ℝ × ℝ × R2 := fun s ↦ (ψOf F Z s, Om0Of F Z s, cOf F Z s, xcOf F Z s)
  have hθc : ContDiffOn ℝ n θZ I :=
    (hψ.mono hI0).prodMk ((hΩ.mono hI0).prodMk ((hc.mono hI0).prodMk (hxc.mono hI0)))
  set x0 : ℝ → R2 := fun s ↦ nodeOf F Z ⟨0, by omega⟩ s
  obtain ⟨hGf, -⟩ := tower_layers_reg_aux_rbGamY F Pr (g := g) (univ : Set (ℝ × ℝ × ℝ × R2))
  obtain ⟨hOf, -⟩ := tower_layers_reg_aux_rbOmY F Pr (g := g)
  have hVf := fun q ↦ (tower_layers_reg_aux_rbVY F Pr (g := g) q).1
  have hGs := (hGf.of_le le_top).comp_param θZ hθc (fun _ _ ↦ Set.mem_univ _)
  have hOs := (hOf.of_le le_top).comp_param θZ hθc (fun _ _ ↦ Set.mem_univ _)
  have hVs := fun q ↦ ((hVf q).of_le le_top).comp_param θZ hθc (fun _ _ ↦ Set.mem_univ _)
  have eG : (baseLF F Pr Z).Gam = fun s x ↦ (fun θ y ↦
      F.base.Theta0 * Real.sin (F.base.N0 * (inner ℝ (frameE2 θ.1) (y - θ.2.2.2) + θ.2.2.1)) *
        Pr.f (F.rbase.ell0⁻¹ • y)) (θZ s) (x + x0 s) := by
    funext s x
    change F.base.Theta0 * Real.sin
        (F.base.N0 * (inner ℝ (frameE2 (ψOf F Z s))
          (nodeOf F Z ⟨0, by omega⟩ s + x - xcOf F Z s) + cOf F Z s)) *
      Pr.f (F.rbase.ell0⁻¹ • (nodeOf F Z ⟨0, by omega⟩ s + x)) = _
    rw [add_comm (nodeOf F Z ⟨0, by omega⟩ s) x]
  have eO : (baseLF F Pr Z).om = fun s x ↦ (fun θ y ↦
      -(g.rad y)⁻¹ * opL g (fun y ↦
        F.rbase.Psi0 F.base Pr.f θ.2.1 (fun y ↦ inner ℝ (frameE2 θ.1) (y - θ.2.2.2) + θ.2.2.1) y) y)
        (θZ s) (x + x0 s) := by
    funext s x
    change -(g.rad (nodeOf F Z ⟨0, by omega⟩ s + x))⁻¹ * opL g (fun y ↦
        F.rbase.Psi0 F.base Pr.f (Om0Of F Z s)
      (fun y ↦ inner ℝ (frameE2 (ψOf F Z s)) (y - xcOf F Z s) + cOf F Z s) y) (nodeOf F Z
        ⟨0, by omega⟩ s + x) = _
    rw [add_comm (nodeOf F Z ⟨0, by omega⟩ s) x]
  have hn0 : ∀ t, nodeN F Z 0 t = nodeOf F Z ⟨0, by omega⟩ t := fun t ↦ by rfl
  have eV : ∀ q : Fin 2, (fun s y ↦ (baseLF F Pr Z).v s (y - nodeN F Z 0 s) q) =
      fun s y ↦ (fun θ y ↦
      vOfPsi g (fun y ↦ F.rbase.Psi0 F.base Pr.f θ.2.1 (fun y ↦
        inner ℝ (frameE2 θ.1) (y - θ.2.2.2) + θ.2.2.1) y) y q) (θZ s) y := by
    intro q; funext s y
    rw [hn0]
    change vOfPsi g (fun y ↦ F.rbase.Psi0 F.base Pr.f (Om0Of F Z s) (fun y ↦
        inner ℝ (frameE2 (ψOf F Z s)) (y - xcOf F Z s) + cOf F Z s) y)
      (nodeOf F Z ⟨0, by omega⟩ s + (y - nodeOf F Z ⟨0, by omega⟩ s)) q = _
    rw [add_sub_cancel]
  rw [tower_layers_reg_aux_fieldOf_zero]
  refine ⟨?_, ?_, fun q ↦ ?_⟩
  · rw [eG]; exact tower_timeSmooth_aux_translateN hGs hx0
  · rw [eO]; exact tower_timeSmooth_aux_translateN hOs hx0
  · rw [eV q]; exact (hVs q).mono subset_rfl (Set.subset_univ _)

/-- The stirrer velocity and vorticity are `C^n` families along `C^n` rate and centre. -/
private theorem tower_timeSmooth_aux_steerN {n : ℕ∞} {P : Set ℝ} (υ : ℝ → ℝ) (xc : ℝ → R2)
    (hυ : ContDiffOn ℝ n υ P) (hxc : ContDiffOn ℝ n xc P) (hok : ∀ t ∈ P, g.NodeOK (xc t)) :
    (∀ q : Fin 2, Evolution.SmoothFamN n P univ (fun t x ↦ vSt F (υ t) (g.rad (xc t)) x q)) ∧
    Evolution.SmoothFamN n P univ (fun t x ↦ omSt F (υ t) (g.rad (xc t)) x) := by
  have hθ : ContDiffOn ℝ n (fun t ↦ ((υ t, g.rad (xc t)) : ℝ × ℝ)) P := by
    refine hυ.prodMk ?_
    change ContDiffOn ℝ n (fun t ↦ g.r₀ + (xc t) 1) P
    exact contDiffOn_const.add
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.comp_contDiffOn hxc)
  have hmaps : Set.MapsTo (fun t ↦ ((υ t, g.rad (xc t)) : ℝ × ℝ)) P
      {θ : ℝ × ℝ | g.r₀ / 2 < θ.2} := by
    intro t ht
    obtain ⟨h1, -⟩ := tower_layers_reg_aux_rad_bounds (g := g) (hok t ht)
    change g.r₀ / 2 < g.rad (xc t)
    linarith [g.r₀_pos]
  have hV := fun q ↦ ((tower_layers_reg_aux_stV F (g := g) q).1.of_le (le_top (a := n))).comp_param
    (fun t ↦ ((υ t, g.rad (xc t)) : ℝ × ℝ)) hθ hmaps
  have hO := ((tower_layers_reg_aux_stOm F (g := g)).1.of_le (le_top (a := n))).comp_param
    (fun t ↦ ((υ t, g.rad (xc t)) : ℝ × ℝ)) hθ hmaps
  exact ⟨fun q ↦ hV q, hO⟩

/-- The velocity law of a `C^n` vorticity family supported in the core, at a `C^n` node, is
`C^n`. -/
private theorem tower_timeSmooth_aux_KstepN (hK : Ring3D.KaxiFacts g.r₀ Kop) {n : ℕ∞} {a T' : ℝ}
    (haT : a < T') {om : ℝ → R2 → ℝ}
    (hom : Evolution.SmoothFamN n (Icc a T') univ om)
    (hsupp : ∀ t ∈ Icc a T', tsupport (om t) ⊆ Metric.closedBall (0 : R2) (g.R₀ / 2))
    {x : ℝ → R2} (hx : ContDiffOn ℝ n x (Icc a T'))
    (hok : ∀ t ∈ Icc a T', g.NodeOK (x t)) (q : Fin 2) :
    Evolution.SmoothFamN n (Icc a T') g.halfPlane (fun t y ↦ KN Kop (x t) (om t) (y - x t) q) := by
  have hsrc : Evolution.SmoothFamN n (Icc a T') univ (fun t y ↦ om t (y - x t)) := by
    have := tower_timeSmooth_aux_translateN hom hx.neg
    refine (show (fun t y ↦ om t (y - x t)) = fun t y ↦ om t (y + -x t) from ?_) ▸ this
    funext t y; rw [sub_eq_add_neg]
  have hok0 : g.NodeOK (0 : R2) := by
    change ‖(0 : R2)‖ ≤ g.R₀ / 2; rw [norm_zero]; linarith [g.R₀_pos]
  have hsupp' : ∀ t ∈ Icc a T', tsupport (fun y ↦ om t (y - x t)) ⊆
      Metric.closedBall (0 : R2) g.R₀ ∩ {y | g.r₀ / 2 ≤ g.rad y} :=
    fun t ht ↦ tower_layers_lip_aux_srcSupp (g := g) (hok t ht) (hsupp t ht)
  have hK' := smoothFamN_Kop Kop hK (convex_Icc a T') (uniqueDiffOn_Icc haT)
    (by rw [interior_Icc]; exact Set.nonempty_Ioo.2 haT) 0 hok0 hsrc hsupp' q
  refine (show (fun t y ↦ Kop (fun y ↦ om t (y - x t)) y q) = fun t y ↦
      KN Kop (x t) (om t) (y - x t) q from ?_) ▸ hK'
  funext t y; unfold KN; rw [add_sub_cancel]

/-- The background of each layer and its node velocity are `C^n` along a `C^n` path. -/
private theorem tower_timeSmooth_aux_bgN {n : ℕ∞} (nn : ℕ) (T' : ℝ) (hT : F.tIn nn < T')
    (h0 : 0 ≤ F.tIn nn)
    (Z : ℝ → E F) (υ : ℝ → ℝ)
    (hmono : ∀ i, i < nn → F.tIn i ≤ F.tIn nn) (hυ : ContDiffOn ℝ n υ (Icc 0 T'))
    (hxc : ContDiffOn ℝ n (xcOf F Z) (Icc 0 T'))
    (hxn : ContDiffOn ℝ n (nodeN F Z nn) (Icc (F.tIn nn) T'))
    (hnodes : ∀ i, i < nn → ContDiffOn ℝ n (nodeN F Z i) (Icc (F.tIn i) T'))
    (hok : ∀ t ∈ Icc 0 T', g.NodeOK (xcOf F Z t) ∧ ∀ m, g.NodeOK (nodeN F Z m t))
    (hf : ∀ i, i < nn →
      Evolution.SmoothFamN n (Icc (F.tIn i) T') univ (fieldOf F Kop Pr κc ops Z υ i).Gam ∧
      Evolution.SmoothFamN n (Icc (F.tIn i) T') univ (fieldOf F Kop Pr κc ops Z υ i).om ∧
      ∀ q : Fin 2, Evolution.SmoothFamN n (Icc (F.tIn i) T') g.halfPlane (fun t y ↦
        (fieldOf F Kop Pr κc ops Z υ i).v t (y - nodeN F Z i t) q)) :
    Evolution.SmoothFamN n (Icc (F.tIn nn) T') univ (bg F Kop Pr κc ops Z υ nn).Th ∧
    Evolution.SmoothFamN n (Icc (F.tIn nn) T') univ (bg F Kop Pr κc ops Z υ nn).Om ∧
    (∀ q : Fin 2, Evolution.SmoothFamN n (Icc (F.tIn nn) T') (Metric.ball (0 : R2) g.R₀) (fun t x ↦
      (bg F Kop Pr κc ops Z υ nn).U t x q)) ∧
    ContDiffOn ℝ n (nodeVelOf F Z υ nn (fieldsUpTo F Kop Pr κc ops Z υ nn))
      (Icc (F.tIn nn) T') := by
  set I : Set ℝ := Icc (F.tIn nn) T'
  have hIu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hT
  have hI0 : I ⊆ Icc 0 T' := Icc_subset_Icc_left h0
  have hIi : ∀ i, i < nn → I ⊆ Icc (F.tIn i) T' := fun i hi ↦ Icc_subset_Icc_left (hmono i hi)
  have hBo : IsOpen (Metric.ball (0 : R2) g.R₀) := Metric.isOpen_ball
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
  obtain ⟨-, hΓs, -⟩ := tower_layers_reg_aux_steerProf F (g := g)
  obtain ⟨hstV, hstO⟩ := tower_timeSmooth_aux_steerN F (g := g) υ (xcOf F Z) (hυ.mono hI0)
      (hxc.mono hI0) (fun t ht ↦ (hok t (hI0 ht)).1)
  have hGi := fun (i : Fin nn) ↦ ((hf i.val i.isLt).1).mono (hIi i.val i.isLt) (subset_refl _)
  have hOi := fun (i : Fin nn) ↦ ((hf i.val i.isLt).2.1).mono (hIi i.val i.isLt) (subset_refl _)
  have hWi := fun (i : Fin nn) (q : Fin 2) ↦
      ((hf i.val i.isLt).2.2 q).mono (hIi i.val i.isLt) (subset_refl _)
  have hxi := fun (i : Fin nn) ↦ (hnodes i.val i.isLt).mono (hIi i.val i.isLt)
  have hxcI := hxc.mono hI0
  have hTh_eq : (bg F Kop Pr κc ops Z υ nn).Th = fun t x ↦ F.rbase.GamBar (x + nodeN F Z nn t) +
      ∑ i : Fin nn, (fieldOf F Kop Pr κc ops Z υ i.val).Gam t
        (x + (nodeN F Z nn t - nodeN F Z i.val t)) := by
    funext t x
    change F.rbase.GamBar (nodeN F Z nn t + x) + ∑ i : Fin nn,
        (fieldsUpTo F Kop Pr κc ops Z υ nn i).Gam t (nodeN F Z nn t + x - nodeN F Z i.val t) = _
    rw [add_comm (nodeN F Z nn t) x]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fieldsUpTo_apply, add_sub_assoc]
  have hTh : Evolution.SmoothFamN n I univ (bg F Kop Pr κc ops Z υ nn).Th := by
    rw [hTh_eq]
    exact Evolution.smoothFamN_add isOpen_univ
        (tower_timeSmooth_aux_translateN (Evolution.smoothFamN_fixed I univ hΓs) hxn)
      (Evolution.smoothFamN_sum isOpen_univ (Finset.univ : Finset (Fin nn)) (fun i t x ↦
        (fieldOf F Kop Pr κc ops Z υ i.val).Gam t (x + (nodeN F Z nn t - nodeN F Z i.val t)))
        fun i _ ↦ tower_timeSmooth_aux_translateN (hGi i) (hxn.sub (hxi i)))
  have hOm_eq : (bg F Kop Pr κc ops Z υ nn).Om = fun t x ↦
      omSt F (υ t) (g.rad (xcOf F Z t)) (x + (nodeN F Z nn t - xcOf F Z t)) +
      ∑ i : Fin nn, (fieldOf F Kop Pr κc ops Z υ i.val).om t
        (x + (nodeN F Z nn t - nodeN F Z i.val t)) := by
    funext t x
    change omStAt F Z υ t (nodeN F Z nn t + x) + ∑ i : Fin nn,
        (fieldsUpTo F Kop Pr κc ops Z υ nn i).om t (nodeN F Z nn t + x - nodeN F Z i.val t) = _
    unfold omStAt
    rw [add_comm (nodeN F Z nn t) x, add_sub_assoc]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fieldsUpTo_apply, add_sub_assoc]
  have hOm : Evolution.SmoothFamN n I univ (bg F Kop Pr κc ops Z υ nn).Om := by
    rw [hOm_eq]
    exact Evolution.smoothFamN_add isOpen_univ (tower_timeSmooth_aux_translateN hstO (hxn.sub hxcI))
      (Evolution.smoothFamN_sum isOpen_univ (Finset.univ : Finset (Fin nn)) (fun i t x ↦
        (fieldOf F Kop Pr κc ops Z υ i.val).om t (x + (nodeN F Z nn t - nodeN F Z i.val t)))
        fun i _ ↦ tower_timeSmooth_aux_translateN (hOi i) (hxn.sub (hxi i)))
  have hvel_eq : nodeVelOf F Z υ nn (fieldsUpTo F Kop Pr κc ops Z υ nn) = fun t ↦
      vSt F (υ t) (g.rad (xcOf F Z t)) (nodeN F Z nn t - xcOf F Z t) +
      ∑ i : Fin nn, (fieldOf F Kop Pr κc ops Z υ i.val).v t (nodeN F Z nn t - nodeN F Z i.val t) :=
    funext fun t ↦ tower_layers_reg_aux_UltAt_eq F Kop Pr κc ops Z υ nn t (nodeN F Z nn t)
  have hvelq : ∀ q : Fin 2,
      ContDiffOn ℝ n (fun t ↦ nodeVelOf F Z υ nn (fieldsUpTo F Kop Pr κc ops Z υ nn) t q) I := by
    intro q
    rw [hvel_eq]
    simp only [PiLp.add_apply, tower_layers_reg_aux_sumApplyFin]
    refine ContDiffOn.add ?_ (ContDiffOn.sum fun i _ ↦ ?_)
    · exact tower_timeSmooth_aux_evalN (hstV q) (hxn.sub hxcI) (fun _ _ ↦ Set.mem_univ _) []
    · have := tower_timeSmooth_aux_evalN (hWi i q) hxn (fun t ht ↦
          hptH _ ((hok t (hI0 ht)).2 nn)) []
      exact this
  have hvel : ContDiffOn ℝ n (nodeVelOf F Z υ nn (fieldsUpTo F Kop Pr κc ops Z υ nn)) I :=
    contDiffOn_euclidean.2 hvelq
  have hU : ∀ q : Fin 2, Evolution.SmoothFamN n I (Metric.ball (0 : R2) g.R₀) (fun t x ↦
      (bg F Kop Pr κc ops Z υ nn).U t x q) := by
    intro q
    have hU_eq : (fun t x ↦ (bg F Kop Pr κc ops Z υ nn).U t x q) = fun t x ↦
        (vSt F (υ t) (g.rad (xcOf F Z t)) (x + (nodeN F Z nn t - xcOf F Z t)) q +
          ∑ i : Fin nn, (fieldOf F Kop Pr κc ops Z υ i.val).v t
            ((x + nodeN F Z nn t) - nodeN F Z i.val t) q) -
        nodeVelOf F Z υ nn (fieldsUpTo F Kop Pr κc ops Z υ nn) t q := by
      funext t x
      change (UltAt F Z υ nn (fieldsUpTo F Kop Pr κc ops Z υ nn) t (nodeN F Z nn t + x) -
          nodeVelOf F Z υ nn (fieldsUpTo F Kop Pr κc ops Z υ nn) t) q = _
      rw [PiLp.sub_apply, tower_layers_reg_aux_UltAt_eq, PiLp.add_apply,
          tower_layers_reg_aux_sumApplyFin, add_comm (nodeN F Z nn t) x,
        add_sub_assoc x (nodeN F Z nn t) (xcOf F Z t)]
    rw [hU_eq]
    refine Evolution.smoothFamN_sub hBo (Evolution.smoothFamN_add hBo ?_ ?_)
        (Evolution.smoothFamN_const _ (hvelq q))
    · exact (tower_timeSmooth_aux_translateN (hstV q) (hxn.sub hxcI)).mono subset_rfl
          (Set.subset_univ _)
    · exact Evolution.smoothFamN_sum hBo (Finset.univ : Finset (Fin nn)) (fun i t x ↦
          (fieldOf F Kop Pr κc ops Z υ i.val).v t ((x + nodeN F Z nn t) - nodeN F Z i.val t) q)
        fun i _ ↦ tower_timeSmooth_aux_translateNOn (hWi i q) hxn (fun t ht x hx ↦
          hball _ ((hok t (hI0 ht)).2 nn) x hx)
  exact ⟨hTh, hOm, hU, hvel⟩

/-- The conjugated two-time propagator is `C^n` in both times. -/
private theorem tower_timeSmooth_aux_conjN {n : ℕ∞} (Z : ℝ → E F) (nn : ℕ) {a T' : ℝ}
    (hatIn : F.tIn nn ∈ Icc a T')
    (hxn : ContDiffOn ℝ n (nodeN F Z nn) (Icc a T'))
    (hok : ∀ u ∈ Icc a T', g.NodeOK (nodeN F Z nn u))
    {Y : ℝ → (R2 →L[ℝ] R2)} (hY : ContDiffOn ℝ n Y (Icc a T'))
    (hYu : ∀ t ∈ Icc a T', IsUnit (Y t)) :
    ContDiffOn ℝ n (fun z : ℝ × ℝ ↦
      (conjDiag F Z nn z.1).comp
      (((Y z.1).comp (Ring.inverse (Y z.2))).comp (conjDiagInv F Z nn z.2)))
      (Icc a T' ×ˢ Icc a T') := by
  set I : Set ℝ := Icc a T'
  obtain ⟨hb1, -⟩ := tower_layers_reg_aux_rad_bounds (g := g) (hok _ hatIn)
  have hr := g.r₀_pos
  have hcf : ContDiffOn ℝ n (conjFactor F Z nn) I := by
    unfold conjFactor
    refine ContDiffOn.div_const ?_ _
    change ContDiffOn ℝ n (fun u ↦ g.r₀ + (nodeN F Z nn u) 1) I
    exact contDiffOn_const.add
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.comp_contDiffOn hxn)
  have hne : ∀ u ∈ I, conjFactor F Z nn u ≠ 0 := fun u hu ↦ by
    obtain ⟨ha1, -⟩ := tower_layers_reg_aux_rad_bounds (g := g) (hok u hu)
    unfold conjFactor; exact div_ne_zero (by linarith) (by linarith)
  have hcfi : ContDiffOn ℝ n (fun u ↦ (conjFactor F Z nn u)⁻¹) I := hcf.inv hne
  have hsm : ContDiff ℝ ⊤ fun c : ℝ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight (c • (e 1 : R2)) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ R2 R2
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))).contDiff.comp (contDiff_id.smul contDiff_const)
  have hD : ContDiffOn ℝ n (conjDiag F Z nn) I := by
    unfold conjDiag
    exact contDiffOn_const.add ((hsm.of_le le_top).comp_contDiffOn hcf)
  have hDi : ContDiffOn ℝ n (conjDiagInv F Z nn) I := by
    unfold conjDiagInv
    exact contDiffOn_const.add ((hsm.of_le le_top).comp_contDiffOn hcfi)
  have hB := Evolution.Tower.tower_timeSmooth_aux_kinN Y I hY hYu
  exact (hD.comp contDiffOn_fst fun _ ↦ And.left).clm_comp
      (hB.clm_comp (hDi.comp contDiffOn_snd fun z hz ↦ hz.2))

/-- The layers, backgrounds and coefficients are `C^n` in time along a `C^n` path. -/
theorem tower_timeSmooth_aux_layersN (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (opsN : RingRecipeOpsN Pr κc ops) (T R γ c : ℝ)
    (r₀ : Fin (F.k + 1) → ℝ) (hF : FrameOK F κc T R γ c r₀) {n : ℕ∞} (t₀ T' : ℝ)
    (h Z : ℝ → E F) (υh υ : ℝ → ℝ)
    (ht₀ : 0 ≤ t₀) (hT' : t₀ < T') (hT : T' ≤ T) (htIn : ∀ m, m ≤ F.k + 1 → F.tIn m < T')
    (hh : ContinuousOn h (Icc 0 t₀)) (hhR : ∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀)
    (hH : HistOK F Kop Pr κc ops h υh t₀ R) (hZ : Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z)
    (hcl : PathClass F n Z T') (hυ : ContDiffOn ℝ n υ (Icc 0 T'))
    (hυh : ∀ s ∈ Icc 0 t₀, υ s = υh s) :
    ∀ m : ℕ, m ≤ F.k + 1 →
      (Evolution.SmoothFamN n (Icc (F.tIn m) T') univ (fieldOf F Kop Pr κc ops Z υ m).Gam ∧
        Evolution.SmoothFamN n (Icc (F.tIn m) T') univ (fieldOf F Kop Pr κc ops Z υ m).om ∧
        ∀ q : Fin 2, Evolution.SmoothFamN n (Icc (F.tIn m) T') g.halfPlane (fun t y ↦
          (fieldOf F Kop Pr κc ops Z υ m).v t (y - nodeN F Z m t) q)) ∧
      (∀ q : Fin 2, Evolution.SmoothFamN n (Icc (F.tIn m) T') (Metric.ball (0 : R2) g.R₀) (fun t x ↦
        (bg F Kop Pr κc ops Z υ m).U t x q)) ∧
      ContDiffOn ℝ n (nodeVelOf F Z υ m (fieldsUpTo F Kop Pr κc ops Z υ m)) (Icc (F.tIn m) T') ∧
      ∀ i : Fin (F.k + 1), i.val + 1 = m →
        ContDiffOn ℝ n (ops.ad (F.P (i.val + 1)) (bg F Kop Pr κc ops Z υ (i.val + 1)) (kinOf F Z i))
          (Icc (F.tIn (i.val + 1)) T') ∧
        ContDiffOn ℝ n (ops.bd (F.P (i.val + 1)) (bg F Kop Pr κc ops Z υ (i.val + 1)) (kinOf F Z i))
          (Icc (F.tIn (i.val + 1)) T') := by
  have htIn0 : ∀ m, m ≤ F.k + 1 → 0 ≤ F.tIn m := fun m hm ↦ (hF.tIn_mem m hm).1
  obtain ⟨hreg, hok⟩ := tower_layers_reg_aux_path F hhR hZ
  obtain ⟨Bυ, hBυ⟩ := (isCompact_Icc : IsCompact (Icc 0 T')).exists_bound_of_continuousOn
      hυ.continuousOn
  have hυb : ∀ s ∈ Icc 0 T', |υ s| ≤ Bυ := fun s hs ↦ by
    have := hBυ s hs; rwa [Real.norm_eq_abs] at this
  obtain ⟨Rb, -, hRb⟩ := tower_layers_reg F Kop Pr κc ops hK T R γ c r₀ hF Bυ
  obtain ⟨hRD, -, -, -, -, -, -, -⟩ :=
    hRb t₀ T' h Z υh υ ht₀ hT'.le hT hh hhR hH hZ hυ.continuousOn hυh hυb
  have hnodeN : ∀ m, m ≤ F.k + 1 → ContDiffOn ℝ n (nodeN F Z m) (Icc (F.tIn m) T') := by
    intro m hm
    have : nodeN F Z m = nodeOf F Z ⟨m, by omega⟩ := by
      funext t; unfold nodeN; rw [dite_eq_left (show m < F.k + 2 by omega)]
    rw [this]; exact hcl.node ⟨m, by omega⟩
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hmk
    have hImT : F.tIn m < T' := htIn m hmk
    have hI0 : Icc (F.tIn m) T' ⊆ Icc 0 T' := Icc_subset_Icc_left (htIn0 m hmk)
    have hIu : UniqueDiffOn ℝ (Icc (F.tIn m) T') := uniqueDiffOn_Icc hImT
    obtain ⟨hTh, hOm, hU, hvel⟩ :=
      tower_timeSmooth_aux_bgN F Kop Pr κc ops (g := g) m T' hImT (htIn0 m hmk) Z υ
      (fun i hi ↦ hF.tIn_mono i m hi.le) hυ hcl.xc (hnodeN m hmk) (fun i hi ↦ hnodeN i (by omega))
        hok (fun i hi ↦ (ih i hi (by omega)).1)
    refine ⟨?_, hU, hvel, fun i hi ↦ ?_⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · exact tower_timeSmooth_aux_baseN F Kop Pr κc ops (g := g) T' hImT (htIn0 0 (by omega)) Z υ
            hcl.ψ hcl.Om0 hcl.c0 hcl.xc (hcl.node ⟨0, by omega⟩)
      · obtain ⟨i', rfl⟩ : ∃ i', m = i' + 1 := ⟨m - 1, by omega⟩
        have hi' : i' < F.k + 1 := by omega
        set i : Fin (F.k + 1) := ⟨i', hi'⟩
        have hRI := hRD i
        set I : Set ℝ := Icc (F.tIn (i' + 1)) T'
        have hregI := fun t (ht : t ∈ I) ↦ (hreg t (hI0 ht)).2.2.2.2.2 i
        have hPhi := Evolution.Tower.tower_timeSmooth_aux_kinN (YOf F Z i) I (hcl.Y i)
            (fun t ht ↦ (hregI t ht).2.1)
        have htInI : F.tIn (i' + 1) ∈ I := ⟨le_rfl, hImT.le⟩
        have hRhat := tower_timeSmooth_aux_conjN F Z (i' + 1) htInI (hnodeN (i' + 1) hmk)
          (fun u hu ↦ (hok u (hI0 hu)).2 (i' + 1)) (hcl.YR i) (fun t ht ↦ (hregI t ht).2.2.2.2.1)
        have h0b : (0 : R2) ∈ Metric.ball (0 : R2) g.R₀ := Metric.mem_ball_self g.R₀_pos
        have hjTh : ∀ a b : ℕ, ContDiffOn ℝ n (fun t ↦
            (bg F Kop Pr κc ops Z υ (i' + 1)).toBackground.jTh a b t) I := fun a b ↦
          hTh.contDiffOn_eval (List.replicate a 0 ++ List.replicate b 1) (Set.mem_univ 0)
        have hjOm : ∀ a b : ℕ, ContDiffOn ℝ n (fun t ↦
            (bg F Kop Pr κc ops Z υ (i' + 1)).toBackground.jOm a b t) I := fun a b ↦
          hOm.contDiffOn_eval (List.replicate a 0 ++ List.replicate b 1) (Set.mem_univ 0)
        have hjU : ∀ (q : Fin 2) (a b : ℕ),
            ContDiffOn ℝ n (fun t ↦ (bg F Kop Pr κc ops Z υ (i' + 1)).toBackground.jU q a b t) I :=
          fun q a b ↦
          (hU q).contDiffOn_eval (List.replicate a 0 ++ List.replicate b 1) h0b
        obtain ⟨hGamN, homN, _, _⟩ :=
          opsN.famN n (F.P (i' + 1)) (bg F Kop Pr κc ops Z υ (i' + 1)) (kinOf F Z i)
              (F.Nof i') T' Rb
          (γL F r₀ i ^ 2) c (r₀ i) hRI (hcl.Xt i) hPhi hRhat (fun a b _ ↦
            ⟨hjTh a b, fun q ↦ hjU q a b, hjOm a b⟩) (fun a b _ ↦ hjTh a b)
          (hnodeN (i' + 1) hmk) hvel
        rw [tower_layers_reg_aux_fieldOf_succ F Kop Pr κc ops Z υ i' hi']
        refine ⟨hGamN, homN, fun q ↦ ?_⟩
        obtain ⟨-, -, hsupp⟩ := ops.pkg (F.P (i' + 1)) (bg F Kop Pr κc ops Z υ (i' + 1))
            (kinOf F Z i) (F.Nof i') T' Rb
          (γL F r₀ i ^ 2) c (r₀ i) hRI
        have hrad : γL F r₀ i ^ 2 * (F.P (i' + 1)).ell ≤ g.R₀ / 2 := by
          have hℓ : 0 < (F.P (i' + 1)).ell := (F.P (i' + 1)).ell_pos
          have hr := hF.radii i
          unfold γL
          rw [Real.sq_sqrt (by positivity)]
          have : r₀ i / (2 * (F.P (i.val + 1)).ell) * (F.P (i' + 1)).ell = r₀ i / 2 := by
            change r₀ i / (2 * (F.P (i' + 1)).ell) * (F.P (i' + 1)).ell = _
            field_simp
          rw [this]; linarith [hF.r₀_le i]
        exact tower_timeSmooth_aux_KstepN Kop hK (g := g) hImT homN
          (fun t ht ↦ (hsupp t ht).2.trans
            (Set.union_subset (Metric.closedBall_subset_closedBall hrad) subset_rfl))
            (hnodeN (i' + 1) hmk)
          (fun t ht ↦ (hok t (hI0 ht)).2 (i' + 1)) q
    · subst hi
      have hRI := hRD i
      set I : Set ℝ := Icc (F.tIn (i.val + 1)) T'
      have hregI := fun t (ht : t ∈ I) ↦ (hreg t (hI0 ht)).2.2.2.2.2 i
      have hPhi := Evolution.Tower.tower_timeSmooth_aux_kinN (YOf F Z i) I (hcl.Y i)
          (fun t ht ↦ (hregI t ht).2.1)
      have htInI : F.tIn (i.val + 1) ∈ I := ⟨le_rfl, hImT.le⟩
      have hRhat := tower_timeSmooth_aux_conjN F Z (i.val + 1) htInI (hnodeN (i.val + 1) hmk)
        (fun u hu ↦ (hok u (hI0 hu)).2 (i.val + 1)) (hcl.YR i) (fun t ht ↦ (hregI t ht).2.2.2.2.1)
      have h0b : (0 : R2) ∈ Metric.ball (0 : R2) g.R₀ := Metric.mem_ball_self g.R₀_pos
      have hjTh : ∀ a b : ℕ, ContDiffOn ℝ n (fun t ↦
          (bg F Kop Pr κc ops Z υ (i.val + 1)).toBackground.jTh a b t) I := fun a b ↦
        hTh.contDiffOn_eval (List.replicate a 0 ++ List.replicate b 1) (Set.mem_univ 0)
      have hjOm : ∀ a b : ℕ, ContDiffOn ℝ n (fun t ↦
          (bg F Kop Pr κc ops Z υ (i.val + 1)).toBackground.jOm a b t) I := fun a b ↦
        hOm.contDiffOn_eval (List.replicate a 0 ++ List.replicate b 1) (Set.mem_univ 0)
      have hjU : ∀ (q : Fin 2) (a b : ℕ),
          ContDiffOn ℝ n (fun t ↦ (bg F Kop Pr κc ops Z υ (i.val + 1)).toBackground.jU q a b t) I :=
        fun q a b ↦
        (hU q).contDiffOn_eval (List.replicate a 0 ++ List.replicate b 1) h0b
      obtain ⟨-, -, hadN, hbdN⟩ :=
        opsN.famN n (F.P (i.val + 1)) (bg F Kop Pr κc ops Z υ (i.val + 1)) (kinOf F Z i)
            (F.Nof i.val) T' Rb
        (γL F r₀ i ^ 2) c (r₀ i) hRI (hcl.Xt i) hPhi hRhat (fun a b _ ↦
          ⟨hjTh a b, fun q ↦ hjU q a b, hjOm a b⟩) (fun a b _ ↦ hjTh a b)
        (hnodeN (i.val + 1) hmk) hvel
      exact ⟨hadN, hbdN⟩

/-- Along a `C^n` path that stays where a steering law is `C^n`, the tower field `G0` is `C^n` in
time. -/
theorem tower_timeSmooth (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (opsN : RingRecipeOpsN Pr κc ops) (T R γ c : ℝ)
    (r₀ : Fin (F.k + 1) → ℝ) (hF : FrameOK F κc T R γ c r₀) {n : ℕ∞} (φ : SteeringLaw F) (t₀ T' : ℝ)
    (h Z : ℝ → E F) (υh υ : ℝ → ℝ) (ht₀ : 0 ≤ t₀) (hT' : t₀ < T') (hT : T' ≤ T)
    (htIn : ∀ m, m ≤ F.k + 1 → F.tIn m < T')
    (hh : ContinuousOn h (Icc 0 t₀)) (hhR : ∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀)
    (hH : HistOK F Kop Pr κc ops h υh t₀ R) (hZ : Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z)
    (hcl : PathClass F n Z T') (hυ : ContDiffOn ℝ n υ (Icc 0 T')) (hυh : ∀ s ∈ Icc 0 t₀, υ s = υh s)
    (U : Set (ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) → (R2 →L[ℝ] R2))))
    (hφ : ContDiffOn ℝ ∞
      (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) ↦
        φ w.1 w.2.1 w.2.2.1 w.2.2.2) U)
    (htraj : ∀ t ∈ Icc t₀ T',
      (t, Z t, siteGrads F Kop Pr κc ops Z υ t, nodeGrads F Kop Pr κc ops Z υ t) ∈ U)
    (cw : ℕ → ℝ → ℝ) (hcw : CentreWeightOK cw) :
    ContDiffOn ℝ n (fun t ↦ G0 F Kop Pr κc ops φ cw t Z υ) (Icc t₀ T') := by
  classical
  set I : Set ℝ := Icc t₀ T'
  have hsub0 : I ⊆ Icc 0 T' := Icc_subset_Icc_left ht₀
  have hsubm : ∀ m, m ≤ F.k + 1 → I ⊆ Icc (F.tIn m) T' :=
    fun m hm ↦ Icc_subset_Icc_left (hH.tIn_le m hm)
  have hH' : IsOpen g.halfPlane :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  have hBo : IsOpen (Metric.ball (0 : R2) g.R₀) := Metric.isOpen_ball
  have h0b : (0 : R2) ∈ Metric.ball (0 : R2) g.R₀ := Metric.mem_ball_self g.R₀_pos
  have hr0pos := g.r₀_pos
  have hcast : ∀ {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α] {f : α → ℝ}, ContDiff ℝ ∞ f →
      ContDiff ℝ n f :=
    fun hf ↦ hf.of_le (by exact_mod_cast le_top)
  obtain ⟨_, hok⟩ := tower_layers_reg_aux_path F hhR hZ
  have hL := tower_timeSmooth_aux_layersN F Kop Pr κc ops hK opsN T R γ c r₀ hF t₀ T' h Z υh υ ht₀
      hT' hT htIn hh hhR hH hZ hcl hυ hυh
  have hptH : ∀ (x : R2), g.NodeOK x → x ∈ g.halfPlane := fun x hx ↦ smoothFam_Kop_aux_half g (by
    have h1 : ‖x‖ ≤ g.R₀ / 2 := hx
    have h2 : |x 1| ≤ ‖x‖ := abs_apply_le_norm _ 1
    change g.r₀ / 2 ≤ g.r₀ + x 1
    linarith [(abs_le.mp h2).1, g.R₀_le, g.r₀_pos])
  have hxcI : ContDiffOn ℝ n (xcOf F Z) I := hcl.xc.mono hsub0
  have hψI : ContDiffOn ℝ n (ψOf F Z) I := hcl.ψ.mono hsub0
  have hnodeN : ∀ m, m ≤ F.k + 1 → ContDiffOn ℝ n (nodeN F Z m) I := by
    intro m hm
    have : nodeN F Z m = nodeOf F Z ⟨m, by omega⟩ := by
      funext t; unfold nodeN; rw [dite_eq_left (show m < F.k + 2 by omega)]
    rw [this]; exact (hcl.node ⟨m, by omega⟩).mono (hsubm m hm)
  have hW : ∀ m, m ≤ F.k + 1 →
      ∀ q : Fin 2, Evolution.SmoothFamN n I g.halfPlane (fun t y ↦
        (fieldOf F Kop Pr κc ops Z υ m).v t (y - nodeN F Z m t) q) :=
    fun m hm q ↦ ((hL m hm).1.2.2 q).mono (hsubm m hm) subset_rfl
  have hZs : ContDiffOn ℝ n Z I := by
    have e : Z = fun t ↦ (ψOf F Z t, Om0Of F Z t, cOf F Z t, xcOf F Z t, fun j ↦
        nodeOf F Z j t, fun i ↦ (XtOf F Z i t, YOf F Z i t, YROf F Z i t)) := by
      rfl
    rw [e]
    exact hψI.prodMk ((hcl.Om0.mono hsub0).prodMk ((hcl.c0.mono hsub0).prodMk (hxcI.prodMk
      ((contDiffOn_pi.2 fun j ↦ (hcl.node j).mono (hsubm j.val (by omega))).prodMk
        (contDiffOn_pi.2 fun i ↦
        ((hcl.Xt i).mono (hsubm _ (by omega))).prodMk
          (((hcl.Y i).mono (hsubm _ (by omega))).prodMk ((hcl.YR i).mono (hsubm _ (by omega)))))))))
  have hgradW : ∀ m, m ≤ F.k + 1 → ∀ (γp : ℝ → R2), ContDiffOn ℝ n γp I →
      (∀ t ∈ I, g.NodeOK (γp t)) →
      ContDiffOn ℝ n (fun t ↦ fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ m).v t)
        (γp t - nodeN F Z m t)) I := by
    intro m hm γp hγ hγok
    have h := tower_timeSmooth_aux_gradN hH' (fun t y ↦
        (fieldOf F Kop Pr κc ops Z υ m).v t (y - nodeN F Z m t)) (hW m hm) hγ
        (fun t ht ↦ hptH _ (hγok t ht))
    refine h.congr fun t _ ↦ ?_
    show fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ m).v t) (γp t - nodeN F Z m t) =
        fderiv ℝ (fun y ↦ (fieldOf F Kop Pr κc ops Z υ m).v t (y - nodeN F Z m t)) (γp t)
    rw [show (fun y ↦ (fieldOf F Kop Pr κc ops Z υ m).v t (y - nodeN F Z m t)) = fun y ↦
        (fieldOf F Kop Pr κc ops Z υ m).v t (y + -nodeN F Z m t)
      from by simp only [sub_eq_add_neg], fderiv_comp_add_right, ← sub_eq_add_neg]
  have hJ : ContDiffOn ℝ n (fun t ↦ siteGrads F Kop Pr κc ops Z υ t) I :=
    contDiffOn_pi.2 fun i ↦ hgradW i.val (by omega) (xcOf F Z) hxcI (fun t ht ↦
      (hok t (hsub0 ht)).1)
  have hD : ContDiffOn ℝ n (fun t ↦ nodeGrads F Kop Pr κc ops Z υ t) I := by
    refine contDiffOn_pi.2 fun i ↦ ?_
    change ContDiffOn ℝ n (fun t ↦ ∑ m : Fin (i.val + 1),
        fderiv ℝ ((fieldOf F Kop Pr κc ops Z υ m.val).v t)
        (nodeN F Z (i.val + 1) t - nodeN F Z m.val t)) I
    exact ContDiffOn.sum fun m _ ↦
        hgradW m.val (by omega) (nodeN F Z (i.val + 1)) (hnodeN (i.val + 1) (by omega)) (fun t ht ↦
          (hok t (hsub0 ht)).2 _)
  have r1 : ContDiffOn ℝ n (fun t ↦ rateMap F Kop Pr κc ops φ Z υ t) I :=
    (hφ.of_le (by exact_mod_cast le_top)).comp
      (contDiffOn_id.prodMk (hZs.prodMk (hJ.prodMk hD))) htraj
  have r2 : ContDiffOn ℝ n (fun t ↦ κc * F.base.A0 * Real.sin (ψOf F Z t)) I :=
    contDiffOn_const.mul ((hcast Real.contDiff_sin).comp_contDiffOn hψI)
  have hUc_eq :
      (fun t ↦ UltAtW F cw Z υ (F.k + 2)
        (fieldsUpTo F Kop Pr κc ops Z υ (F.k + 2)) t (xcOf F Z t)) =
      fun t ↦ ∑ i : Fin (F.k + 2),
        cw i.val t • (fieldOf F Kop Pr κc ops Z υ i.val).v t (xcOf F Z t - nodeN F Z i.val t) := by
    funext t
    rw [tower_layers_reg_aux_UltAtW_eq]
    have h0 := vStAt_centre F Z υ t
    unfold vStAt at h0
    rw [h0, zero_add]
  have r4 : ContDiffOn ℝ n (fun t ↦
      UltAtW F cw Z υ (F.k + 2) (fieldsUpTo F Kop Pr κc ops Z υ (F.k + 2)) t (xcOf F Z t)) I := by
    rw [hUc_eq]
    refine contDiffOn_euclidean.2 fun q ↦ ?_
    simp only [tower_layers_reg_aux_sumApplyFin, PiLp.smul_apply, smul_eq_mul]
    exact ContDiffOn.sum fun i _ ↦
        (((hcw.smooth i.val).of_le (by exact_mod_cast le_top)).contDiffOn).mul
      (tower_timeSmooth_aux_evalN (hW i.val (by omega) q) hxcI (fun t ht ↦
        hptH _ ((hok t (hsub0 ht)).1)) [])
  have hFr : ContDiff ℝ ∞ frameE2 := by
    unfold frameE2; exact (Real.contDiff_sin.neg.smul contDiff_const).add
        (Real.contDiff_cos.smul contDiff_const)
  have r3 : ContDiffOn ℝ n (fun t ↦
      inner ℝ (frameE2 (ψOf F Z t))
      (UltAtW F cw Z υ (F.k + 2) (fieldsUpTo F Kop Pr κc ops Z υ (F.k + 2)) t (xcOf F Z t))) I :=
    ((hFr.of_le (by exact_mod_cast le_top)).comp_contDiffOn hψI).inner (𝕜 := ℝ) r4
  have r5 : ContDiffOn ℝ n (fun t ↦ fun j : Fin (F.k + 2) ↦
      nodeVelOf F Z υ j.val (fieldsUpTo F Kop Pr κc ops Z υ j.val) t) I :=
    contDiffOn_pi.2 fun j ↦ (hL j.val (by omega)).2.2.1.mono (hsubm j.val (by omega))
  have r6 : ∀ i : Fin (F.k + 1), ContDiffOn ℝ n (fun t ↦
      (Analysis.truncField (F.P (i.val + 1)).M (F.P (i.val + 1)).M
        (bg F Kop Pr κc ops Z υ (i.val + 1)).U t (XtOf F Z i t),
        (fderiv ℝ ((bg F Kop Pr κc ops Z υ (i.val + 1)).U t) 0).comp (YOf F Z i t),
        (Layer.ampGenRing
          ((bg F Kop Pr κc ops Z υ (i.val + 1)).toBackground.sigma κc * ops.ad (F.P (i.val + 1))
            (bg F Kop Pr κc ops Z υ (i.val + 1)) (kinOf F Z i) t *
            conjFactor F Z (i.val + 1) t)
          ((bg F Kop Pr κc ops Z υ (i.val + 1)).toBackground.sigma κc * ops.bd (F.P (i.val + 1))
            (bg F Kop Pr κc ops Z υ (i.val + 1)) (kinOf F Z i) t *
            (conjFactor F Z (i.val + 1) t)⁻¹) 0).comp (YROf F Z i t))) I := by
    intro i
    obtain ⟨-, hUf, -, hamp⟩ := hL (i.val + 1) (by omega)
    obtain ⟨hadN, hbdN⟩ := hamp i rfl
    have hUI := fun q ↦ (hUf q).mono (hsubm _ (by omega)) (subset_refl _)
    have hjet : ∀ (q : Fin 2) (a b : ℕ), ContDiffOn ℝ n
        (fun t ↦ Analysis.truncJet (F.P (i.val + 1)).M
          ((bg F Kop Pr κc ops Z υ (i.val + 1)).U t) q a b) I := by
      intro q a b
      unfold Analysis.truncJet Analysis.vjet
      split_ifs
      · exact (hUI q).contDiffOn_eval (List.replicate a 0 ++ List.replicate b 1) h0b
      · exact contDiffOn_const
    have hco : ∀ a b : ℕ, ContDiffOn ℝ n (fun t ↦ (XtOf F Z i t).coeff a b) I := fun a b ↦
      (hcast (Evolution.Tower.tower_timeSmooth_aux_coeff _ a b)).comp_contDiffOn
        ((hcl.Xt i).mono (hsubm _ (by omega)))
    have rX : ContDiffOn ℝ n (fun t ↦
        Analysis.truncField (F.P (i.val + 1)).M (F.P (i.val + 1)).M
        (bg F Kop Pr κc ops Z υ (i.val + 1)).U t (XtOf F Z i t)) I := by
      refine contDiffOn_pi.2 fun idx ↦ ?_
      change ContDiffOn ℝ n (fun t ↦
          (-(∑ a ∈ Finset.range (idx.val.1.val + 1), ∑ b ∈ Finset.range (idx.val.2.val + 1),
          Analysis.truncJet (F.P (i.val + 1)).M ((bg F Kop Pr κc ops Z υ (i.val + 1)).U t) 0 a b *
            ((Nat.factorial idx.val.1.val : ℝ) * Nat.factorial idx.val.2.val /
              (Nat.factorial a * Nat.factorial b)) *
            (XtOf F Z i t).coeff (idx.val.1.val - a + 1) (idx.val.2.val - b) /
              ((Nat.factorial (idx.val.1.val - a) : ℝ) * Nat.factorial (idx.val.2.val - b))) -
        (∑ a ∈ Finset.range (idx.val.1.val + 1), ∑ b ∈ Finset.range (idx.val.2.val + 1),
          Analysis.truncJet (F.P (i.val + 1)).M ((bg F Kop Pr κc ops Z υ (i.val + 1)).U t) 1 a b *
            ((Nat.factorial idx.val.1.val : ℝ) * Nat.factorial idx.val.2.val /
              (Nat.factorial a * Nat.factorial b)) *
            (XtOf F Z i t).coeff (idx.val.1.val - a) (idx.val.2.val - b + 1) /
              ((Nat.factorial (idx.val.1.val - a) : ℝ) * Nat.factorial (idx.val.2.val - b))))) I
      refine (ContDiffOn.neg (ContDiffOn.sum fun a _ ↦ ContDiffOn.sum fun b _ ↦ ?_)).sub
        (ContDiffOn.sum fun a _ ↦ ContDiffOn.sum fun b _ ↦ ?_)
      · exact (((hjet 0 a b).mul contDiffOn_const).mul (hco _ _)).div_const _
      · exact (((hjet 1 a b).mul contDiffOn_const).mul (hco _ _)).div_const _
    have hgrad0 : ContDiffOn ℝ n (fun t ↦
        fderiv ℝ ((bg F Kop Pr κc ops Z υ (i.val + 1)).U t) 0) I := by
      have := tower_timeSmooth_aux_gradN hBo (fun t x ↦ (bg F Kop Pr κc ops Z υ (i.val + 1)).U t x)
          hUI (contDiffOn_const (c := (0 : R2))) (fun _ _ ↦ h0b)
      exact this
    have rY := hgrad0.clm_comp ((hcl.Y i).mono (hsubm _ (by omega)))
    have hcf : ContDiffOn ℝ n (conjFactor F Z (i.val + 1)) I := by
      unfold conjFactor
      refine ContDiffOn.div_const ?_ _
      change ContDiffOn ℝ n (fun u ↦ g.r₀ + (nodeN F Z (i.val + 1) u) 1) I
      exact contDiffOn_const.add
          ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.comp_contDiffOn
            (hnodeN (i.val + 1) (by omega)))
    have hne : ∀ u ∈ I, conjFactor F Z (i.val + 1) u ≠ 0 := fun u hu ↦ by
      obtain ⟨ha1, -⟩ := tower_layers_reg_aux_rad_bounds (g := g) ((hok u (hsub0 hu)).2 (i.val + 1))
      obtain ⟨hb1, -⟩ := tower_layers_reg_aux_rad_bounds (g := g)
          ((hok (F.tIn (i.val + 1)) ⟨(hF.tIn_mem _ (by omega)).1,
        (hH.tIn_le _ (by omega)).trans hT'.le⟩).2 (i.val + 1))
      unfold conjFactor; exact div_ne_zero (by linarith) (by linarith)
    have ha : ContDiffOn ℝ n (fun t ↦ (bg F Kop Pr κc ops Z υ (i.val + 1)).toBackground.sigma κc *
        ops.ad (F.P (i.val + 1)) (bg F Kop Pr κc ops Z υ (i.val + 1)) (kinOf F Z i) t *
          conjFactor F Z (i.val + 1) t) I :=
      (contDiffOn_const.mul (hadN.mono (hsubm _ (by omega)))).mul hcf
    have hb : ContDiffOn ℝ n (fun t ↦ (bg F Kop Pr κc ops Z υ (i.val + 1)).toBackground.sigma κc *
        ops.bd (F.P (i.val + 1)) (bg F Kop Pr κc ops Z υ (i.val + 1)) (kinOf F Z i) t *
          (conjFactor F Z (i.val + 1) t)⁻¹) I :=
      (contDiffOn_const.mul (hbdN.mono (hsubm _ (by omega)))).mul (hcf.inv hne)
    have hampEq : ∀ a b : ℝ, Layer.ampGenRing a b 0 =
        a • (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
        b • (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 1) +
          (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight ((0 : ℝ) • e 1) := by
      intro a b
      change Layer.ampGen a b + _ = _
      rw [Evolution.Tower.tower_timeSmooth_aux_ampGen]
    have hA : ContDiffOn ℝ n (fun t ↦ Layer.ampGenRing
        ((bg F Kop Pr κc ops Z υ (i.val + 1)).toBackground.sigma κc * ops.ad (F.P (i.val + 1))
          (bg F Kop Pr κc ops Z υ (i.val + 1)) (kinOf F Z i) t *
          conjFactor F Z (i.val + 1) t)
        ((bg F Kop Pr κc ops Z υ (i.val + 1)).toBackground.sigma κc * ops.bd (F.P (i.val + 1))
          (bg F Kop Pr κc ops Z υ (i.val + 1)) (kinOf F Z i) t *
          (conjFactor F Z (i.val + 1) t)⁻¹) 0) I := by
      simp only [hampEq]
      exact ((ha.smul contDiffOn_const).add (hb.smul contDiffOn_const)).add contDiffOn_const
    have rR := hA.clm_comp ((hcl.YR i).mono (hsubm _ (by omega)))
    exact rX.prodMk (rY.prodMk rR)
  change ContDiffOn ℝ n (fun t ↦ G0 F Kop Pr κc ops φ cw t Z υ) I
  unfold G0
  exact r1.prodMk (r2.prodMk (r3.prodMk (r4.prodMk (r5.prodMk (contDiffOn_pi.2 r6)))))

/-- A path whose derivative is `C^n` is `C^(n+1)`. -/
theorem stage_path_smooth_aux_rowUp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ}
    {a b : ℝ} (hab : a < b)
    {f r : ℝ → V} (hf : ∀ t ∈ Icc a b, HasDerivWithinAt f (r t) (Icc a b) t)
    (hr : ContDiffOn ℝ (n : ℕ∞) r (Icc a b)) :
    ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) f (Icc a b) := by
  have hU := uniqueDiffOn_Icc hab
  have h1 : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f (Icc a b) := by
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hU]
    refine ⟨fun t ht ↦ (hf t ht).differentiableWithinAt, fun h ↦ absurd h (by simp), ?_⟩
    have hr' : ContDiffOn ℝ (n : WithTop ℕ∞) r (Icc a b) := by exact_mod_cast hr
    exact hr'.congr fun t ht ↦ (hf t ht).derivWithin (hU t ht)
  exact_mod_cast h1

/-- The layer rows of a solution are one order smoother than its field. -/
theorem stage_path_smooth_aux_layerRows {n : ℕ∞}
    (T' : ℝ) (Z : ℝ → E F) (υ : ℝ → ℝ) (i : Fin (F.k + 1)) (hIT : F.tIn (i.val + 1) < T')
    (hXt : ContDiffOn ℝ n (XtOf F Z i) (Icc (F.tIn (i.val + 1)) T'))
    (hY : ContDiffOn ℝ n (YOf F Z i) (Icc (F.tIn (i.val + 1)) T'))
    (hYR : ContDiffOn ℝ n (YROf F Z i) (Icc (F.tIn (i.val + 1)) T'))
    (hxn : ContDiffOn ℝ n (nodeN F Z (i.val + 1)) (Icc (F.tIn (i.val + 1)) T'))
    (hok : ∀ u ∈ Icc (F.tIn (i.val + 1)) T', g.NodeOK (nodeN F Z (i.val + 1) u))
    (hU : ∀ q : Fin 2, Evolution.SmoothFamN n (Icc (F.tIn (i.val + 1)) T')
      (Metric.ball (0 : R2) g.R₀)
      (fun t x ↦ (bg F Kop Pr κc ops Z υ (i.val + 1)).U t x q))
    (had : ContDiffOn ℝ n (ops.ad (F.P (i.val + 1))
      (bg F Kop Pr κc ops Z υ (i.val + 1)) (kinOf F Z i)) (Icc (F.tIn (i.val + 1)) T'))
    (hbd : ContDiffOn ℝ n (ops.bd (F.P (i.val + 1))
      (bg F Kop Pr κc ops Z υ (i.val + 1)) (kinOf F Z i)) (Icc (F.tIn (i.val + 1)) T')) :
    ContDiffOn ℝ n (fun t ↦ Analysis.truncField (F.P (i.val + 1)).M (F.P (i.val + 1)).M
      (bg F Kop Pr κc ops Z υ (i.val + 1)).U t (XtOf F Z i t))
      (Icc (F.tIn (i.val + 1)) T') ∧
    ContDiffOn ℝ n (fun t ↦
      (fderiv ℝ ((bg F Kop Pr κc ops Z υ (i.val + 1)).U t) 0).comp (YOf F Z i t))
      (Icc (F.tIn (i.val + 1)) T') ∧
    ContDiffOn ℝ n (fun t ↦ (Layer.ampGenRing
          ((bg F Kop Pr κc ops Z υ (i.val + 1)).toBackground.sigma κc * ops.ad (F.P (i.val + 1))
            (bg F Kop Pr κc ops Z υ (i.val + 1)) (kinOf F Z i) t *
            conjFactor F Z (i.val + 1) t)
          ((bg F Kop Pr κc ops Z υ (i.val + 1)).toBackground.sigma κc * ops.bd (F.P (i.val + 1))
            (bg F Kop Pr κc ops Z υ (i.val + 1)) (kinOf F Z i) t *
            (conjFactor F Z (i.val + 1) t)⁻¹) 0).comp (YROf F Z i t)) (Icc (F.tIn
              (i.val + 1)) T') := by
  set I : Set ℝ := Icc (F.tIn (i.val + 1)) T'
  have hBo : IsOpen (Metric.ball (0 : R2) g.R₀) := Metric.isOpen_ball
  have h0b : (0 : R2) ∈ Metric.ball (0 : R2) g.R₀ := Metric.mem_ball_self g.R₀_pos
  have hr0 := g.r₀_pos
  have hcast : ∀ {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α] {f : α → ℝ}, ContDiff ℝ ∞ f →
      ContDiff ℝ n f :=
    fun hf ↦ hf.of_le (by exact_mod_cast le_top)
  have hjet : ∀ (q : Fin 2) (a b : ℕ), ContDiffOn ℝ n
      (fun t ↦ Analysis.truncJet (F.P (i.val + 1)).M
        ((bg F Kop Pr κc ops Z υ (i.val + 1)).U t) q a b) I := by
    intro q a b
    unfold Analysis.truncJet Analysis.vjet
    split_ifs
    · exact (hU q).contDiffOn_eval (List.replicate a 0 ++ List.replicate b 1) h0b
    · exact contDiffOn_const
  have hco : ∀ a b : ℕ, ContDiffOn ℝ n (fun t ↦ (XtOf F Z i t).coeff a b) I := fun a b ↦
    (hcast (Evolution.Tower.tower_timeSmooth_aux_coeff _ a b)).comp_contDiffOn hXt
  have rX : ContDiffOn ℝ n (fun t ↦
      Analysis.truncField (F.P (i.val + 1)).M (F.P (i.val + 1)).M
      (bg F Kop Pr κc ops Z υ (i.val + 1)).U t (XtOf F Z i t)) I := by
    refine contDiffOn_pi.2 fun idx ↦ ?_
    change ContDiffOn ℝ n (fun t ↦
        (-(∑ a ∈ Finset.range (idx.val.1.val + 1), ∑ b ∈ Finset.range (idx.val.2.val + 1),
        Analysis.truncJet (F.P (i.val + 1)).M ((bg F Kop Pr κc ops Z υ (i.val + 1)).U t) 0 a b *
          ((Nat.factorial idx.val.1.val : ℝ) * Nat.factorial idx.val.2.val /
            (Nat.factorial a * Nat.factorial b)) *
          (XtOf F Z i t).coeff (idx.val.1.val - a + 1) (idx.val.2.val - b) /
            ((Nat.factorial (idx.val.1.val - a) : ℝ) * Nat.factorial (idx.val.2.val - b))) -
      (∑ a ∈ Finset.range (idx.val.1.val + 1), ∑ b ∈ Finset.range (idx.val.2.val + 1),
        Analysis.truncJet (F.P (i.val + 1)).M ((bg F Kop Pr κc ops Z υ (i.val + 1)).U t) 1 a b *
          ((Nat.factorial idx.val.1.val : ℝ) * Nat.factorial idx.val.2.val /
            (Nat.factorial a * Nat.factorial b)) *
          (XtOf F Z i t).coeff (idx.val.1.val - a) (idx.val.2.val - b + 1) /
            ((Nat.factorial (idx.val.1.val - a) : ℝ) * Nat.factorial (idx.val.2.val - b))))) I
    refine (ContDiffOn.neg (ContDiffOn.sum fun a _ ↦ ContDiffOn.sum fun b _ ↦ ?_)).sub
      (ContDiffOn.sum fun a _ ↦ ContDiffOn.sum fun b _ ↦ ?_)
    · exact (((hjet 0 a b).mul contDiffOn_const).mul (hco _ _)).div_const _
    · exact (((hjet 1 a b).mul contDiffOn_const).mul (hco _ _)).div_const _
  have hgrad0 : ContDiffOn ℝ n (fun t ↦ fderiv ℝ ((bg F Kop Pr κc ops Z υ (i.val + 1)).U t) 0) I :=
    tower_timeSmooth_aux_gradN hBo (fun t x ↦ (bg F Kop Pr κc ops Z υ (i.val + 1)).U t x) hU
      (contDiffOn_const (c := (0 : R2))) (fun _ _ ↦ h0b)
  have rY := hgrad0.clm_comp hY
  have hcf : ContDiffOn ℝ n (conjFactor F Z (i.val + 1)) I := by
    unfold conjFactor
    refine ContDiffOn.div_const ?_ _
    change ContDiffOn ℝ n (fun u ↦ g.r₀ + (nodeN F Z (i.val + 1) u) 1) I
    exact contDiffOn_const.add
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.comp_contDiffOn hxn)
  have hne : ∀ u ∈ I, conjFactor F Z (i.val + 1) u ≠ 0 := fun u hu ↦ by
    obtain ⟨ha1, -⟩ := tower_layers_reg_aux_rad_bounds (g := g) (hok u hu)
    obtain ⟨hb1, -⟩ := tower_layers_reg_aux_rad_bounds (g := g)
        (hok (F.tIn (i.val + 1)) ⟨le_rfl, hIT.le⟩)
    unfold conjFactor; exact div_ne_zero (by linarith) (by linarith)
  have ha : ContDiffOn ℝ n (fun t ↦ (bg F Kop Pr κc ops Z υ (i.val + 1)).toBackground.sigma κc *
      ops.ad (F.P (i.val + 1)) (bg F Kop Pr κc ops Z υ (i.val + 1)) (kinOf F Z i) t *
        conjFactor F Z (i.val + 1) t) I :=
    (contDiffOn_const.mul had).mul hcf
  have hb : ContDiffOn ℝ n (fun t ↦ (bg F Kop Pr κc ops Z υ (i.val + 1)).toBackground.sigma κc *
      ops.bd (F.P (i.val + 1)) (bg F Kop Pr κc ops Z υ (i.val + 1)) (kinOf F Z i) t *
        (conjFactor F Z (i.val + 1) t)⁻¹) I :=
    (contDiffOn_const.mul hbd).mul (hcf.inv hne)
  have hampEq : ∀ a b : ℝ, Layer.ampGenRing a b 0 =
      a • (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
      b • (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 1) +
        (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight ((0 : ℝ) • e 1) := by
    intro a b
    change Layer.ampGen a b + _ = _
    rw [Evolution.Tower.tower_timeSmooth_aux_ampGen]
  have hA : ContDiffOn ℝ n (fun t ↦ Layer.ampGenRing
      ((bg F Kop Pr κc ops Z υ (i.val + 1)).toBackground.sigma κc * ops.ad (F.P (i.val + 1))
        (bg F Kop Pr κc ops Z υ (i.val + 1)) (kinOf F Z i) t *
        conjFactor F Z (i.val + 1) t)
      ((bg F Kop Pr κc ops Z υ (i.val + 1)).toBackground.sigma κc * ops.bd (F.P (i.val + 1))
        (bg F Kop Pr κc ops Z υ (i.val + 1)) (kinOf F Z i) t *
        (conjFactor F Z (i.val + 1) t)⁻¹) 0) I := by
    simp only [hampEq]
    exact ((ha.smul contDiffOn_const).add (hb.smul contDiffOn_const)).add contDiffOn_const
  exact ⟨rX, rY, hA.clm_comp hYR⟩

/-- The background swirl of a layer is `C^n` along a `C^n` path. -/
private theorem stage_path_smooth_aux_bgThN {n : ℕ∞} (nn : ℕ) (T' : ℝ) (Z : ℝ → E F) (υ : ℝ → ℝ)
    (hmono : ∀ i, i < nn → F.tIn i ≤ F.tIn nn)
    (hxn : ContDiffOn ℝ n (nodeN F Z nn) (Icc (F.tIn nn) T'))
    (hnodes : ∀ i, i < nn → ContDiffOn ℝ n (nodeN F Z i) (Icc (F.tIn i) T'))
    (hf : ∀ i, i < nn → Evolution.SmoothFamN n (Icc (F.tIn i) T') univ
      (fieldOf F Kop Pr κc ops Z υ i).Gam) :
    Evolution.SmoothFamN n (Icc (F.tIn nn) T') univ (bg F Kop Pr κc ops Z υ nn).Th := by
  set I : Set ℝ := Icc (F.tIn nn) T'
  have hIi : ∀ i, i < nn → I ⊆ Icc (F.tIn i) T' := fun i hi ↦ Icc_subset_Icc_left (hmono i hi)
  obtain ⟨-, hΓs, -⟩ := tower_layers_reg_aux_steerProf F (g := g)
  have hGi := fun (i : Fin nn) ↦ (hf i.val i.isLt).mono (hIi i.val i.isLt) (subset_refl _)
  have hxi := fun (i : Fin nn) ↦ (hnodes i.val i.isLt).mono (hIi i.val i.isLt)
  have hTh_eq : (bg F Kop Pr κc ops Z υ nn).Th = fun t x ↦ F.rbase.GamBar (x + nodeN F Z nn t) +
      ∑ i : Fin nn, (fieldOf F Kop Pr κc ops Z υ i.val).Gam t
        (x + (nodeN F Z nn t - nodeN F Z i.val t)) := by
    funext t x
    change F.rbase.GamBar (nodeN F Z nn t + x) + ∑ i : Fin nn,
        (fieldsUpTo F Kop Pr κc ops Z υ nn i).Gam t (nodeN F Z nn t + x - nodeN F Z i.val t) = _
    rw [add_comm (nodeN F Z nn t) x]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fieldsUpTo_apply, add_sub_assoc]
  rw [hTh_eq]
  exact Evolution.smoothFamN_add isOpen_univ
      (tower_timeSmooth_aux_translateN (Evolution.smoothFamN_fixed I univ hΓs) hxn)
    (Evolution.smoothFamN_sum isOpen_univ (Finset.univ : Finset (Fin nn)) (fun i t x ↦
      (fieldOf F Kop Pr κc ops Z υ i.val).Gam t (x + (nodeN F Z nn t - nodeN F Z i.val t)))
      fun i _ ↦ tower_timeSmooth_aux_translateN (hGi i) (hxn.sub (hxi i)))

/-- The layer fields gain one order of time smoothness along a solution. -/
theorem stage_path_smooth_aux_layersGain (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (opsN : RingRecipeOpsN Pr κc ops) (T R γ c : ℝ)
    (r₀ : Fin (F.k + 1) → ℝ) (hF : FrameOK F κc T R γ c r₀) {n : ℕ} (t₀ T' : ℝ)
    (h Z : ℝ → E F) (υh υ : ℝ → ℝ)
    (ht₀ : 0 ≤ t₀) (hT' : t₀ < T') (hT : T' ≤ T) (htIn : ∀ m, m ≤ F.k + 1 → F.tIn m < T')
    (hh : ContinuousOn h (Icc 0 t₀)) (hhR : ∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀)
    (hH : HistOK F Kop Pr κc ops h υh t₀ R) (hZ : Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z)
    (hcl : PathClass F ((n + 1 : ℕ) : ℕ∞) Z T') (hυ : ContDiffOn ℝ (n : ℕ∞) υ (Icc 0 T'))
    (hυh : ∀ s ∈ Icc 0 t₀, υ s = υh s) :
    ∀ m : ℕ, m ≤ F.k + 1 →
      Evolution.SmoothFamN ((n + 1 : ℕ) : ℕ∞) (Icc (F.tIn m) T') univ
        (fieldOf F Kop Pr κc ops Z υ m).Gam ∧
      Evolution.SmoothFamN ((n + 1 : ℕ) : ℕ∞) (Icc (F.tIn m) T') univ
        (fieldOf F Kop Pr κc ops Z υ m).om ∧
      ∀ q : Fin 2, Evolution.SmoothFamN ((n + 1 : ℕ) : ℕ∞) (Icc (F.tIn m) T') g.halfPlane (fun t y ↦
        (fieldOf F Kop Pr κc ops Z υ m).v t (y - nodeN F Z m t) q) := by
  have hle : (((n : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ (((n + 1 : ℕ) : ℕ∞) : WithTop ℕ∞) := by
    exact_mod_cast Nat.le_succ n
  have hcl' : PathClass F (n : ℕ∞) Z T' :=
    ⟨hcl.ψ.of_le hle, hcl.Om0.of_le hle, hcl.c0.of_le hle, hcl.xc.of_le hle, fun j ↦
      (hcl.node j).of_le hle,
      fun i ↦ (hcl.Xt i).of_le hle, fun i ↦ (hcl.Y i).of_le hle, fun i ↦ (hcl.YR i).of_le hle⟩
  have htIn0 : ∀ m, m ≤ F.k + 1 → 0 ≤ F.tIn m := fun m hm ↦ (hF.tIn_mem m hm).1
  obtain ⟨hreg, hok⟩ := tower_layers_reg_aux_path F hhR hZ
  obtain ⟨Bυ, hBυ⟩ := (isCompact_Icc : IsCompact (Icc 0 T')).exists_bound_of_continuousOn
      hυ.continuousOn
  have hυb : ∀ s ∈ Icc 0 T', |υ s| ≤ Bυ := fun s hs ↦ by
    have := hBυ s hs; rwa [Real.norm_eq_abs] at this
  obtain ⟨Rb, -, hRb⟩ := tower_layers_reg F Kop Pr κc ops hK T R γ c r₀ hF Bυ
  obtain ⟨hRD, -, -, -, -, -, -, -⟩ :=
    hRb t₀ T' h Z υh υ ht₀ hT'.le hT hh hhR hH hZ hυ.continuousOn hυh hυb
  have hnodeN : ∀ m, m ≤ F.k + 1 →
      ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) (nodeN F Z m) (Icc (F.tIn m) T') := by
    intro m hm
    have : nodeN F Z m = nodeOf F Z ⟨m, by omega⟩ := by
      funext t; unfold nodeN; rw [dite_eq_left (show m < F.k + 2 by omega)]
    rw [this]; exact hcl.node ⟨m, by omega⟩
  have hLn := tower_timeSmooth_aux_layersN F Kop Pr κc ops hK opsN T R γ c r₀ hF t₀ T' h Z υh υ ht₀
      hT' hT htIn hh hhR hH hZ hcl' hυ hυh
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hmk
    have hImT : F.tIn m < T' := htIn m hmk
    have hI0 : Icc (F.tIn m) T' ⊆ Icc 0 T' := Icc_subset_Icc_left (htIn0 m hmk)
    have hIu : UniqueDiffOn ℝ (Icc (F.tIn m) T') := uniqueDiffOn_Icc hImT
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · exact tower_timeSmooth_aux_baseN F Kop Pr κc ops (g := g) T' hImT (htIn0 0 (by omega)) Z υ
          hcl.ψ hcl.Om0 hcl.c0 hcl.xc (hcl.node ⟨0, by omega⟩)
    · obtain ⟨i', rfl⟩ : ∃ i', m = i' + 1 := ⟨m - 1, by omega⟩
      have hi' : i' < F.k + 1 := by omega
      set i : Fin (F.k + 1) := ⟨i', hi'⟩
      have hRI := hRD i
      set I : Set ℝ := Icc (F.tIn (i' + 1)) T'
      obtain ⟨-, hU, hvel, -⟩ := hLn (i' + 1) hmk
      obtain ⟨-, hOm, -, -⟩ := tower_timeSmooth_aux_bgN F Kop Pr κc ops (g := g) (i' + 1) T' hImT
          (htIn0 _ hmk) Z υ
        (fun j hj ↦ hF.tIn_mono j (i' + 1) hj.le) hυ hcl'.xc ((hnodeN (i' + 1) hmk).of_le hle)
          (fun j hj ↦ ((hnodeN j (by omega)).of_le hle)) hok
        (fun j hj ↦ (hLn j (by omega)).1)
      have hTh := stage_path_smooth_aux_bgThN F Kop Pr κc ops (g := g) (i' + 1) T' Z υ (fun j hj ↦
          hF.tIn_mono j (i' + 1) hj.le)
        (hnodeN (i' + 1) hmk) (fun j hj ↦ hnodeN j (by omega)) (fun j hj ↦ (ih j hj (by omega)).1)
      have hregI := fun t (ht : t ∈ I) ↦ (hreg t (hI0 ht)).2.2.2.2.2 i
      have hPhi := Evolution.Tower.tower_timeSmooth_aux_kinN (YOf F Z i) I (hcl.Y i)
          (fun t ht ↦ (hregI t ht).2.1)
      have htInI : F.tIn (i' + 1) ∈ I := ⟨le_rfl, hImT.le⟩
      have hRhat := tower_timeSmooth_aux_conjN F Z (i' + 1) htInI (hnodeN (i' + 1) hmk)
        (fun u hu ↦ (hok u (hI0 hu)).2 (i' + 1)) (hcl.YR i) (fun t ht ↦ (hregI t ht).2.2.2.2.1)
      have h0b : (0 : R2) ∈ Metric.ball (0 : R2) g.R₀ := Metric.mem_ball_self g.R₀_pos
      have hjTh : ∀ a b : ℕ, ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) (fun t ↦
          (bg F Kop Pr κc ops Z υ (i' + 1)).toBackground.jTh a b t) I := fun a b ↦
        hTh.contDiffOn_eval (List.replicate a 0 ++ List.replicate b 1) (Set.mem_univ 0)
      have hjOm : ∀ a b : ℕ, ContDiffOn ℝ (n : ℕ∞) (fun t ↦
          (bg F Kop Pr κc ops Z υ (i' + 1)).toBackground.jOm a b t) I := fun a b ↦
        hOm.contDiffOn_eval (List.replicate a 0 ++ List.replicate b 1) (Set.mem_univ 0)
      have hjU : ∀ (q : Fin 2) (a b : ℕ),
          ContDiffOn ℝ (n : ℕ∞) (fun t ↦ (bg F Kop Pr κc ops Z υ (i' + 1)).toBackground.jU q a b t)
          I := fun q a b ↦
        (hU q).contDiffOn_eval (List.replicate a 0 ++ List.replicate b 1) h0b
      obtain ⟨hGamN, homN, -, -⟩ :=
        opsN.famNgain n (F.P (i' + 1)) (bg F Kop Pr κc ops Z υ (i' + 1)) (kinOf F Z i)
            (F.Nof i') T' Rb
        (γL F r₀ i ^ 2) c (r₀ i) hRI (by exact_mod_cast hcl.Xt i) (by exact_mod_cast hPhi)
          (by exact_mod_cast hRhat)
        (fun a b _ ↦ by exact_mod_cast hjTh a b) (fun a b _ ↦
          ⟨fun q ↦ by exact_mod_cast hjU q a b, by exact_mod_cast hjOm a b⟩)
        (by exact_mod_cast hnodeN (i' + 1) hmk) (by exact_mod_cast hvel)
      rw [tower_layers_reg_aux_fieldOf_succ F Kop Pr κc ops Z υ i' hi']
      refine ⟨hGamN, homN, fun q ↦ ?_⟩
      obtain ⟨-, -, hsupp⟩ := ops.pkg (F.P (i' + 1)) (bg F Kop Pr κc ops Z υ (i' + 1)) (kinOf F Z i)
          (F.Nof i') T' Rb
        (γL F r₀ i ^ 2) c (r₀ i) hRI
      have hrad : γL F r₀ i ^ 2 * (F.P (i' + 1)).ell ≤ g.R₀ / 2 := by
        have hℓ : 0 < (F.P (i' + 1)).ell := (F.P (i' + 1)).ell_pos
        have hr := hF.radii i
        unfold γL
        rw [Real.sq_sqrt (by positivity)]
        have : r₀ i / (2 * (F.P (i.val + 1)).ell) * (F.P (i' + 1)).ell = r₀ i / 2 := by
          change r₀ i / (2 * (F.P (i' + 1)).ell) * (F.P (i' + 1)).ell = _
          field_simp
        rw [this]; linarith [hF.r₀_le i]
      exact tower_timeSmooth_aux_KstepN Kop hK (g := g) hImT homN
        (fun t ht ↦ (hsupp t ht).2.trans
          (Set.union_subset (Metric.closedBall_subset_closedBall hrad) subset_rfl))
          (hnodeN (i' + 1) hmk)
        (fun t ht ↦ (hok t (hI0 ht)).2 (i' + 1)) q

/-- A solution of the tower system with a smooth steering law is in the smooth path class, by
bootstrapping one order at a time. -/
theorem stage_path_smooth (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (opsN : RingRecipeOpsN Pr κc ops) (T R γ c : ℝ)
    (r₀ : Fin (F.k + 1) → ℝ) (hF : FrameOK F κc T R γ c r₀) (φ : SteeringLaw F) (t₀ t_s ε T' : ℝ)
    (h Z : ℝ → E F)
    (υh : ℝ → ℝ) (ht₀ : 0 ≤ t₀) (hT' : t₀ < T') (hT : T' ≤ T) (hts : t_s ≤ t₀) (hε : 0 < ε)
    (htsε : t_s + ε ≤ T')
    (htIn : ∀ m, m ≤ F.k + 1 → F.tIn m ≤ t_s) (htIn' : ∀ m, m ≤ F.k + 1 → F.tIn m < T')
    (hh : ContinuousOn h (Icc 0 t₀)) (hhR : ∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀)
    (hH : HistOK F Kop Pr κc ops h υh t₀ R) (hZ : Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z)
    (hψ0 : ContDiffOn ℝ ∞ (ψOf F Z) (Icc 0 (t_s + ε)))
    (hxc0 : ContDiffOn ℝ ∞ (xcOf F Z) (Icc 0 (t_s + ε)))
    (hc00 : ContDiffOn ℝ ∞ (cOf F Z) (Icc 0 (t_s + ε))) (ψdot : ℝ → ℝ)
    (hψdot : ∀ t ∈ Icc 0 T', HasDerivWithinAt (ψOf F Z) (ψdot t) (Icc 0 T') t)
    (hψh : ∀ s ∈ Icc 0 t₀, ψdot s = υh s)
    (hψdc : ContinuousOn ψdot (Icc 0 T'))
    (U : Set (ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) → (R2 →L[ℝ] R2))))
    (hφ : ContDiffOn ℝ ∞
      (fun w : ℝ × E F × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) × (Fin (F.k + 1) → (R2 →L[ℝ] R2)) ↦
        φ w.1 w.2.1 w.2.2.1 w.2.2.2) U)
    (htraj : ∀ t ∈ Icc t_s T',
      (t, Z t, siteGrads F Kop Pr κc ops Z ψdot t, nodeGrads F Kop Pr κc ops Z ψdot t) ∈ U)
    (cw : ℕ → ℝ → ℝ) (hcw : CentreWeightOK cw)
    (hψ : ∀ t ∈ Icc t_s T', HasDerivWithinAt (ψOf F Z)
      (rateMap F Kop Pr κc ops φ Z ψdot t) (Icc t_s T') t)
    (hOm : ∀ t ∈ Icc 0 T', HasDerivWithinAt (Om0Of F Z)
      (κc * F.base.A0 * Real.sin (ψOf F Z t)) (Icc 0 T') t)
    (hc0 : ∀ t ∈ Icc t_s T', HasDerivWithinAt (cOf F Z)
      (inner ℝ (frameE2 (ψOf F Z t))
        (UltAtW F cw Z ψdot (F.k + 2) (fieldsUpTo F Kop Pr κc ops Z ψdot (F.k + 2)) t (xcOf F Z t)))
          (Icc t_s T') t)
    (hxc : ∀ t ∈ Icc t_s T', HasDerivWithinAt (xcOf F Z)
      (UltAtW F cw Z ψdot (F.k + 2) (fieldsUpTo F Kop Pr κc ops Z ψdot (F.k + 2)) t (xcOf F Z t))
        (Icc t_s T') t)
    (hnode : ∀ j : Fin (F.k + 2), ∀ t ∈ Icc (F.tIn j.val) T', HasDerivWithinAt (nodeOf F Z j)
      (nodeVelOf F Z ψdot j.val (fieldsUpTo F Kop Pr κc ops Z ψdot j.val) t)
        (Icc (F.tIn j.val) T') t)
    (hX : ∀ i : Fin (F.k + 1), ∀ t ∈ Icc (F.tIn (i.val + 1)) T',
      HasDerivWithinAt (XtOf F Z i)
        (Analysis.truncField (F.P (i.val + 1)).M (F.P (i.val + 1)).M
          (bg F Kop Pr κc ops Z ψdot (i.val + 1)).U t (XtOf F Z i t))
        (Icc (F.tIn (i.val + 1)) T') t)
    (hY : ∀ i : Fin (F.k + 1), ∀ t ∈ Icc (F.tIn (i.val + 1)) T',
      HasDerivWithinAt (YOf F Z i)
        ((fderiv ℝ ((bg F Kop Pr κc ops Z ψdot (i.val + 1)).U t) 0).comp (YOf F Z i t))
        (Icc (F.tIn (i.val + 1)) T') t)
    (hR : ∀ i : Fin (F.k + 1), ∀ t ∈ Icc (F.tIn (i.val + 1)) T',
      HasDerivWithinAt (YROf F Z i)
        ((Layer.ampGenRing
            ((bg F Kop Pr κc ops Z ψdot (i.val + 1)).toBackground.sigma κc *
              ops.ad (F.P (i.val + 1)) (bg F Kop Pr κc ops Z ψdot (i.val + 1)) (kinOf F Z i) t *
                conjFactor F Z (i.val + 1) t)
            ((bg F Kop Pr κc ops Z ψdot (i.val + 1)).toBackground.sigma κc *
              ops.bd (F.P (i.val + 1)) (bg F Kop Pr κc ops Z ψdot (i.val + 1)) (kinOf F Z i) t *
                (conjFactor F Z (i.val + 1) t)⁻¹)
            0).comp (YROf F Z i t))
        (Icc (F.tIn (i.val + 1)) T') t) :
    PathClass F ⊤ Z T' := by
  classical
  have hts0 : 0 ≤ t_s := (hF.tIn_mem 0 (by omega)).1.trans (htIn 0 (by omega))
  have htsT : t_s < T' := by linarith
  have hT0 : 0 < T' := by linarith
  have htsε0 : 0 < t_s + ε := by linarith
  have hUs : UniqueDiffOn ℝ (Icc t_s T') := uniqueDiffOn_Icc htsT
  have hUε : UniqueDiffOn ℝ (Icc 0 (t_s + ε)) := uniqueDiffOn_Icc htsε0
  have htIn0 : ∀ m, m ≤ F.k + 1 → 0 ≤ F.tIn m := fun m hm ↦ (hF.tIn_mem m hm).1
  have hH' : IsOpen g.halfPlane :=
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  have hZs : Kit.VolterraAdm 0 t_s T' h (Region F R γ c r₀) Z := by
    refine ⟨fun s hs ↦ hZ.hist s ⟨hs.1, hs.2.trans hts⟩, hZ.cont, fun s hs ↦ ?_⟩
    by_cases hst : s ≤ t₀
    · rw [hZ.hist s ⟨hts0.trans hs.1, hst⟩]; exact hhR s ⟨hts0.trans hs.1, hst⟩
    · exact hZ.mem s ⟨le_of_not_ge hst, hs.2⟩
  have hHs : HistOK F Kop Pr κc ops h υh t_s R :=
    ⟨htIn, hH.Aflat, hH.rate_cont.mono (Icc_subset_Icc_right hts), fun s hs ↦
      hH.rate_bd s ⟨hs.1, hs.2.trans hts⟩⟩
  have hhs : ContinuousOn h (Icc 0 t_s) := hh.mono (Icc_subset_Icc_right hts)
  have hhRs : ∀ s ∈ Icc 0 t_s, h s ∈ Region F R γ c r₀ := fun s hs ↦ hhR s ⟨hs.1, hs.2.trans hts⟩
  have hψhs : ∀ s ∈ Icc 0 t_s, ψdot s = υh s := fun s hs ↦ hψh s ⟨hs.1, hs.2.trans hts⟩
  obtain ⟨_, hok⟩ := tower_layers_reg_aux_path F hhR hZ
  have hptH : ∀ (x : R2), g.NodeOK x → x ∈ g.halfPlane := fun x hx ↦ smoothFam_Kop_aux_half g (by
    have h1 : ‖x‖ ≤ g.R₀ / 2 := hx
    have h2 : |x 1| ≤ ‖x‖ := abs_apply_le_norm _ 1
    change g.r₀ / 2 ≤ g.r₀ + x 1
    linarith [(abs_le.mp h2).1, g.R₀_le, g.r₀_pos])
  have hψeq : ∀ t ∈ Icc t_s T', ψdot t = rateMap F Kop Pr κc ops φ Z ψdot t := by
    intro t ht
    have h1 :=
      ((hψdot t ⟨hts0.trans ht.1, ht.2⟩).mono (Icc_subset_Icc_left hts0)).derivWithin (hUs t ht)
    have h2 := (hψ t ht).derivWithin (hUs t ht)
    rw [← h1, h2]
  have hψeq0 : ∀ t ∈ Icc 0 (t_s + ε), ψdot t = derivWithin (ψOf F Z) (Icc 0 (t_s + ε)) t := by
    intro t ht
    exact (((hψdot t ⟨ht.1, ht.2.trans htsε⟩).mono (Icc_subset_Icc_right htsε)).derivWithin
        (hUε t ht)).symm
  have claim : ∀ n : ℕ, PathClass F (n : ℕ∞) Z T' ∧ ContDiffOn ℝ (n : ℕ∞) ψdot (Icc 0 T') := by
    intro n
    induction n with
    | zero =>
      have hc := hZ.cont
      have e0 : ((0 : ℕ) : ℕ∞) = 0 := Nat.cast_zero
      rw [e0]
      have hL6 : ∀ i : Fin (F.k + 1), ContinuousOn (fun s ↦ (Z s).2.2.2.2.2 i) (Icc 0 T') := fun i ↦
        ((continuous_apply i).comp
          (continuous_snd.comp (continuous_snd.comp
            (continuous_snd.comp (continuous_snd.comp continuous_snd))))).comp_continuousOn hc
      refine ⟨⟨?_, ?_, ?_, ?_, fun j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩,
          contDiffOn_zero.2 hψdc⟩
      · exact contDiffOn_zero.2 (continuous_fst.comp_continuousOn hc)
      · exact contDiffOn_zero.2 ((continuous_fst.comp continuous_snd).comp_continuousOn hc)
      · exact contDiffOn_zero.2
            ((continuous_fst.comp (continuous_snd.comp continuous_snd)).comp_continuousOn hc)
      · exact contDiffOn_zero.2
            ((continuous_fst.comp (continuous_snd.comp
              (continuous_snd.comp continuous_snd))).comp_continuousOn hc)
      · exact contDiffOn_zero.2
            ((((continuous_apply j).comp
              (continuous_fst.comp (continuous_snd.comp
                (continuous_snd.comp (continuous_snd.comp continuous_snd))))).comp_continuousOn
            hc).mono
          (Icc_subset_Icc_left (htIn0 j.val (by omega))))
      · exact contDiffOn_zero.2
            ((continuous_fst.comp_continuousOn (hL6 i)).mono
              (Icc_subset_Icc_left (htIn0 _ (by omega))))
      · exact contDiffOn_zero.2
            (((continuous_fst.comp continuous_snd).comp_continuousOn (hL6 i)).mono
              (Icc_subset_Icc_left (htIn0 _ (by omega))))
      · exact contDiffOn_zero.2
            (((continuous_snd.comp continuous_snd).comp_continuousOn (hL6 i)).mono
              (Icc_subset_Icc_left (htIn0 _ (by omega))))
    | succ n ih =>
      obtain ⟨hclN, hψdN⟩ := ih
      have hL := tower_timeSmooth_aux_layersN F Kop Pr κc ops hK opsN T R γ c r₀ hF t_s T' h Z υh
          ψdot hts0 htsT hT htIn' hhs hhRs hHs hZs hclN hψdN hψhs
      have hG := tower_timeSmooth F Kop Pr κc ops hK opsN T R γ c r₀ hF φ t_s T' h Z υh ψdot hts0
          htsT hT htIn' hhs hhRs hHs hZs hclN hψdN hψhs U hφ htraj cw hcw
      have hnodeNn : ∀ m, m ≤ F.k + 1 → ContDiffOn ℝ (n : ℕ∞) (nodeN F Z m) (Icc (F.tIn m) T') := by
        intro m hm
        have : nodeN F Z m = nodeOf F Z ⟨m, by omega⟩ := by
          funext t; unfold nodeN; rw [dite_eq_left (show m < F.k + 2 by omega)]
        rw [this]; exact hclN.node ⟨m, by omega⟩
      have hψs : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) (ψOf F Z) (Icc t_s T') :=
        stage_path_smooth_aux_rowUp htsT hψ (hG.fst.congr fun t _ ↦ rfl)
      have hψ1 : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) (ψOf F Z) (Icc 0 T') :=
        Evolution.Tower.stage_path_smooth_aux_glue (lt_add_of_pos_right t_s hε)
          (hψ0.of_le (by exact_mod_cast le_top)) hψs
      have hΩ1 : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) (Om0Of F Z) (Icc 0 T') :=
        stage_path_smooth_aux_rowUp hT0 hOm
          (contDiffOn_const.mul
            ((Real.contDiff_sin.of_le (by exact_mod_cast le_top)).comp_contDiffOn hclN.ψ))
      have hc0s : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) (cOf F Z) (Icc t_s T') :=
        stage_path_smooth_aux_rowUp htsT hc0 (hG.snd.snd.fst.congr fun t _ ↦ rfl)
      have hc01 : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) (cOf F Z) (Icc 0 T') :=
        Evolution.Tower.stage_path_smooth_aux_glue (lt_add_of_pos_right t_s hε)
          (hc00.of_le (by exact_mod_cast le_top)) hc0s
      have hxcs : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) (xcOf F Z) (Icc t_s T') :=
        stage_path_smooth_aux_rowUp htsT hxc (hG.snd.snd.snd.fst.congr fun t _ ↦ rfl)
      have hxc1 : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) (xcOf F Z) (Icc 0 T') :=
        Evolution.Tower.stage_path_smooth_aux_glue (lt_add_of_pos_right t_s hε)
          (hxc0.of_le (by exact_mod_cast le_top)) hxcs
      have hnode1 : ∀ j : Fin (F.k + 2),
          ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) (nodeOf F Z j) (Icc (F.tIn j.val) T') := fun j ↦
        stage_path_smooth_aux_rowUp (htIn' j.val (by omega)) (hnode j) (hL j.val (by omega)).2.2.1
      have hrows : ∀ i : Fin (F.k + 1),
          ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) (XtOf F Z i) (Icc (F.tIn (i.val + 1)) T') ∧
          ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) (YOf F Z i) (Icc (F.tIn (i.val + 1)) T') ∧
          ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) (YROf F Z i) (Icc (F.tIn (i.val + 1)) T') := by
        intro i
        obtain ⟨-, hUf, -, hamp⟩ := hL (i.val + 1) (by omega)
        obtain ⟨hadN, hbdN⟩ := hamp i rfl
        obtain ⟨rX, rY, rR⟩ := stage_path_smooth_aux_layerRows F Kop Pr κc ops T' Z ψdot i
            (htIn' _ (by omega))
          (hclN.Xt i) (hclN.Y i) (hclN.YR i) (hnodeNn (i.val + 1) (by omega)) (fun u hu ↦
            (hok u ⟨(htIn0 _ (by omega)).trans hu.1, hu.2⟩).2 _) hUf hadN hbdN
        exact ⟨stage_path_smooth_aux_rowUp (htIn' _ (by omega)) (hX i) rX,
            stage_path_smooth_aux_rowUp (htIn' _ (by omega)) (hY i) rY,
          stage_path_smooth_aux_rowUp (htIn' _ (by omega)) (hR i) rR⟩
      have hcl1 : PathClass F ((n + 1 : ℕ) : ℕ∞) Z T' :=
        ⟨hψ1, hΩ1, hc01, hxc1, hnode1, fun i ↦ (hrows i).1, fun i ↦
          (hrows i).2.1, fun i ↦ (hrows i).2.2⟩
      refine ⟨hcl1, ?_⟩
      have hWg := stage_path_smooth_aux_layersGain F Kop Pr κc ops hK opsN T R γ c r₀ hF t_s T' h Z
          υh ψdot hts0 htsT hT htIn' hhs hhRs hHs hZs hcl1 hψdN hψhs
      set I : Set ℝ := Icc t_s T'
      have hsub0 : I ⊆ Icc 0 T' := Icc_subset_Icc_left hts0
      have hsubm : ∀ m, m ≤ F.k + 1 → I ⊆ Icc (F.tIn m) T' :=
        fun m hm ↦ Icc_subset_Icc_left (htIn m hm)
      have hW1 : ∀ m, m ≤ F.k + 1 →
          ∀ q : Fin 2, Evolution.SmoothFamN ((n + 1 : ℕ) : ℕ∞) I g.halfPlane
          (fun t y ↦ (fieldOf F Kop Pr κc ops Z ψdot m).v t (y - nodeN F Z m t) q) :=
            fun m hm q ↦ ((hWg m hm).2.2 q).mono (hsubm m hm) subset_rfl
      have hnodeN1 : ∀ m, m ≤ F.k + 1 → ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) (nodeN F Z m) I := by
        intro m hm
        have : nodeN F Z m = nodeOf F Z ⟨m, by omega⟩ := by
          funext t; unfold nodeN; rw [dite_eq_left (show m < F.k + 2 by omega)]
        rw [this]; exact (hcl1.node ⟨m, by omega⟩).mono (hsubm m hm)
      have hxcI := hxc1.mono hsub0
      have hZ1 : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) Z I := by
        have e : Z = fun t ↦ (ψOf F Z t, Om0Of F Z t, cOf F Z t, xcOf F Z t, fun j ↦
            nodeOf F Z j t, fun i ↦ (XtOf F Z i t, YOf F Z i t, YROf F Z i t)) := by
          rfl
        rw [e]
        exact (hψ1.mono hsub0).prodMk
            ((hΩ1.mono hsub0).prodMk ((hc01.mono hsub0).prodMk (hxcI.prodMk
          ((contDiffOn_pi.2 fun j ↦ (hnode1 j).mono (hsubm j.val (by omega))).prodMk
            (contDiffOn_pi.2 fun i ↦
            ((hrows i).1.mono (hsubm _ (by omega))).prodMk
              (((hrows i).2.1.mono (hsubm _ (by omega))).prodMk
                ((hrows i).2.2.mono (hsubm _ (by omega)))))))))
      have hgradW : ∀ m, m ≤ F.k + 1 → ∀ (γp : ℝ → R2), ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) γp I →
          (∀ t ∈ I, g.NodeOK (γp t)) →
          ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) (fun t ↦
            fderiv ℝ ((fieldOf F Kop Pr κc ops Z ψdot m).v t) (γp t - nodeN F Z m t)) I := by
        intro m hm γp hγ hγok
        have h := tower_timeSmooth_aux_gradN hH' (fun t y ↦
            (fieldOf F Kop Pr κc ops Z ψdot m).v t (y - nodeN F Z m t)) (hW1 m hm) hγ
            (fun t ht ↦ hptH _ (hγok t ht))
        refine h.congr fun t _ ↦ ?_
        show fderiv ℝ ((fieldOf F Kop Pr κc ops Z ψdot m).v t) (γp t - nodeN F Z m t) =
            fderiv ℝ (fun y ↦ (fieldOf F Kop Pr κc ops Z ψdot m).v t (y - nodeN F Z m t)) (γp t)
        rw [show (fun y ↦ (fieldOf F Kop Pr κc ops Z ψdot m).v t (y - nodeN F Z m t)) = fun y ↦
            (fieldOf F Kop Pr κc ops Z ψdot m).v t (y + -nodeN F Z m t)
          from by simp only [sub_eq_add_neg], fderiv_comp_add_right, ← sub_eq_add_neg]
      have hJ : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) (fun t ↦ siteGrads F Kop Pr κc ops Z ψdot t) I :=
        contDiffOn_pi.2 fun i ↦ hgradW i.val (by omega) (xcOf F Z) hxcI (fun t ht ↦
          (hok t (hsub0 ht)).1)
      have hD : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) (fun t ↦ nodeGrads F Kop Pr κc ops Z ψdot t) I := by
        refine contDiffOn_pi.2 fun i ↦ ?_
        change ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) (fun t ↦ ∑ m : Fin (i.val + 1),
            fderiv ℝ ((fieldOf F Kop Pr κc ops Z ψdot m.val).v t)
            (nodeN F Z (i.val + 1) t - nodeN F Z m.val t)) I
        exact ContDiffOn.sum fun m _ ↦
            hgradW m.val (by omega) (nodeN F Z (i.val + 1)) (hnodeN1 (i.val + 1) (by omega))
            (fun t ht ↦ (hok t (hsub0 ht)).2 _)
      have hr1 : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) (fun t ↦ rateMap F Kop Pr κc ops φ Z ψdot t) I :=
        (hφ.of_le (by exact_mod_cast le_top)).comp
          (contDiffOn_id.prodMk (hZ1.prodMk (hJ.prodMk hD))) htraj
      have hψdI : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) ψdot I := hr1.congr hψeq
      have hψd0 : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) ψdot (Icc 0 (t_s + ε)) := by
        have hd : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞) (derivWithin (ψOf F Z) (Icc 0 (t_s + ε)))
            (Icc 0 (t_s + ε)) :=
          hψ0.derivWithin hUε (by exact_mod_cast le_top)
        exact hd.congr hψeq0
      exact Evolution.Tower.stage_path_smooth_aux_glue (lt_add_of_pos_right t_s hε) hψd0 hψdI
  refine ⟨?_, ?_, ?_, ?_, fun j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    first
    | exact contDiffOn_infty.2 fun n ↦ (claim n).1.ψ
    | exact contDiffOn_infty.2 fun n ↦ (claim n).1.Om0
    | exact contDiffOn_infty.2 fun n ↦ (claim n).1.c0
    | exact contDiffOn_infty.2 fun n ↦ (claim n).1.xc
    | exact contDiffOn_infty.2 fun n ↦ (claim n).1.node j
    | exact contDiffOn_infty.2 fun n ↦ (claim n).1.Xt i
    | exact contDiffOn_infty.2 fun n ↦ (claim n).1.Y i
    | exact contDiffOn_infty.2 fun n ↦ (claim n).1.YR i

/-- Along a smooth solution the layer fields, backgrounds and stirrer are jointly smooth in time and
space. -/
theorem tower_fields_jointSmooth (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (opsN : RingRecipeOpsN Pr κc ops) (T R γ c : ℝ)
    (r₀ : Fin (F.k + 1) → ℝ) (hF : FrameOK F κc T R γ c r₀) (t₀ T' : ℝ)
    (h Z : ℝ → E F) (υh υ : ℝ → ℝ)
    (ht₀ : 0 ≤ t₀) (hT' : t₀ < T') (hT : T' ≤ T) (htIn : ∀ m, m ≤ F.k + 1 → F.tIn m < T')
    (hh : ContinuousOn h (Icc 0 t₀)) (hhR : ∀ s ∈ Icc 0 t₀, h s ∈ Region F R γ c r₀)
    (hH : HistOK F Kop Pr κc ops h υh t₀ R) (hZ : Kit.VolterraAdm 0 t₀ T' h (Region F R γ c r₀) Z)
    (hcl : PathClass F ⊤ Z T') (hυ : ContDiffOn ℝ ∞ υ (Icc 0 T'))
    (hυh : ∀ s ∈ Icc 0 t₀, υ s = υh s) :
    (∀ m, m ≤ F.k + 1 →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        (fieldOf F Kop Pr κc ops Z υ m).Gam z.1 (z.2 - (nodeN F Z m z.1 - xcOf F Z z.1)))
        (Icc (F.tIn m) T' ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        (fieldOf F Kop Pr κc ops Z υ m).om z.1 (z.2 - (nodeN F Z m z.1 - xcOf F Z z.1)))
        (Icc (F.tIn m) T' ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        (fieldOf F Kop Pr κc ops Z υ m).v z.1 (z.2 - (nodeN F Z m z.1 - xcOf F Z z.1)))
        {z : ℝ × R2 | z.1 ∈ Icc (F.tIn m) T' ∧ z.2 ∈ Layer.halfPlaneN g (xcOf F Z z.1)}) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ vStAt F Z υ z.1 z.2) (Icc 0 T' ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ omStAt F Z υ z.1 z.2) (Icc 0 T' ×ˢ univ) := by
  have hT0 : 0 < T' := ht₀.trans_lt hT'
  have htIn0 : ∀ m, m ≤ F.k + 1 → 0 ≤ F.tIn m := fun m hm ↦ (hF.tIn_mem m hm).1
  obtain ⟨_, hok⟩ := tower_layers_reg_aux_path F hhR hZ
  have hL := tower_timeSmooth_aux_layersN F Kop Pr κc ops hK opsN T R γ c r₀ hF t₀ T' h Z υh υ ht₀
      hT' hT htIn hh hhR hH hZ hcl hυ hυh
  have hxc : ContDiffOn ℝ ∞ (xcOf F Z) (Icc 0 T') := hcl.xc
  have hnodeN : ∀ m, m ≤ F.k + 1 → ContDiffOn ℝ ∞ (nodeN F Z m) (Icc (F.tIn m) T') := by
    intro m hm
    have : nodeN F Z m = nodeOf F Z ⟨m, by omega⟩ := by
      funext t; unfold nodeN; rw [dite_eq_left (show m < F.k + 2 by omega)]
    rw [this]; exact hcl.node ⟨m, by omega⟩
  have hjoint : ∀ {P : Set ℝ} {S : Set R2} {f : ℝ → R2 → ℝ}, Evolution.SmoothFamN ⊤ P S f →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (P ×ˢ S) := fun hf ↦ by
    have := hf.joint []
    exact this
  have hshift : ∀ m, m ≤ F.k + 1 →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ((z.1, z.2 - (nodeN F Z m z.1 - xcOf F Z z.1)) : ℝ × R2))
      (Icc (F.tIn m) T' ×ˢ (univ : Set R2)) := by
    intro m hm
    refine contDiffOn_fst.prodMk
        (contDiffOn_snd.sub ((((hnodeN m hm).comp contDiffOn_fst fun _ ↦ And.left)).sub
      ((hxc.mono (Icc_subset_Icc_left (htIn0 m hm))).comp contDiffOn_fst fun z hz ↦ hz.1)))
  refine ⟨fun m hm ↦ ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨⟨hG, -, -⟩, -⟩ := hL m hm
    exact (hjoint hG).comp (hshift m hm) fun z hz ↦ ⟨hz.1, mem_univ _⟩
  · obtain ⟨⟨-, hO, -⟩, -⟩ := hL m hm
    exact (hjoint hO).comp (hshift m hm) fun z hz ↦ ⟨hz.1, mem_univ _⟩
  · obtain ⟨⟨-, -, hV⟩, -⟩ := hL m hm
    refine contDiffOn_euclidean.2 fun q ↦ ?_
    have hlab : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ((z.1, z.2 + xcOf F Z z.1) : ℝ × R2))
        {z : ℝ × R2 | z.1 ∈ Icc (F.tIn m) T' ∧ z.2 ∈ Layer.halfPlaneN g (xcOf F Z z.1)} :=
      contDiffOn_fst.prodMk (contDiffOn_snd.add
        ((hxc.mono (Icc_subset_Icc_left (htIn0 m hm))).comp contDiffOn_fst fun z hz ↦ hz.1))
    have h := (hjoint (hV q)).comp hlab fun z hz ↦ ⟨hz.1, ?_⟩
    · refine h.congr fun z _ ↦ ?_
      change (fieldOf F Kop Pr κc ops Z υ m).v z.1 (z.2 - (nodeN F Z m z.1 - xcOf F Z z.1)) q =
        (fieldOf F Kop Pr κc ops Z υ m).v z.1 (z.2 + xcOf F Z z.1 - nodeN F Z m z.1) q
      rw [show z.2 - (nodeN F Z m z.1 - xcOf F Z z.1) = z.2 + xcOf F Z z.1 -
          nodeN F Z m z.1 from by abel]
    · have h2 : 0 < g.rad (xcOf F Z z.1 + z.2) := hz.2
      change -g.r₀ < (z.2 + xcOf F Z z.1) 1
      have : g.rad (xcOf F Z z.1 + z.2) = g.r₀ + (z.2 + xcOf F Z z.1) 1 := by cas
      linarith [this ▸ h2]
  · obtain ⟨hv, -⟩ := tower_timeSmooth_aux_steerN F υ (xcOf F Z) hυ hxc fun t ht ↦ (hok t ht).1
    refine contDiffOn_euclidean.2 fun q ↦ ?_
    have hlab : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ((z.1, z.2 - xcOf F Z z.1) : ℝ × R2))
        (Icc 0 T' ×ˢ (univ : Set R2)) :=
      contDiffOn_fst.prodMk (contDiffOn_snd.sub (hxc.comp contDiffOn_fst fun z hz ↦ hz.1))
    exact ((hjoint (hv q)).comp hlab fun z hz ↦ ⟨hz.1, mem_univ _⟩).congr fun z _ ↦ rfl
  · obtain ⟨-, ho⟩ := tower_timeSmooth_aux_steerN F υ (xcOf F Z) hυ hxc fun t ht ↦ (hok t ht).1
    have hlab : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ((z.1, z.2 - xcOf F Z z.1) : ℝ × R2))
        (Icc 0 T' ×ˢ (univ : Set R2)) :=
      contDiffOn_fst.prodMk (contDiffOn_snd.sub (hxc.comp contDiffOn_fst fun z hz ↦ hz.1))
    exact ((hjoint ho).comp hlab fun z hz ↦ ⟨hz.1, mem_univ _⟩).congr fun z _ ↦ rfl

end Evolution
end Ring
end EulerBlowup
