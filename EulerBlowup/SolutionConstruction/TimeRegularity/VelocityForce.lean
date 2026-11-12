/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Kit.MixedBounds
import EulerBlowup.SolutionConstruction.TimeRegularity.ForceRowsBase.NodeComponent
import EulerBlowup.SolutionConstruction.TimeRegularity.Readout

public import EulerBlowup.SolutionConstruction.TimeRegularity.VelocityForce.VelocityBounds
public import EulerBlowup.SolutionConstruction.DesignOutput

/-!
# Lemma 7.51 for the ring and the design output

Lemma 7.51 for the ring (`lemma751R`): the designed forces are jointly smooth and supported in the
disc of radius `R₀ + 10⁻⁷ r₀`. At time `0` the designed vorticity and velocity vanish and the swirl
is not identically zero on the half-plane (`rest_ring`), and the ring tower yields a
`RingDesignOutput` whose time, swirl and vorticity are `Tstar` and the designed fields
(`ringDesignOutput_of_tower`). The stage lengths, the divergent time integral of the readout
amplitude (`bkm_ring`), the bounded velocities and the node speed are in
`EulerBlowup.SolutionConstruction.TimeRegularity.VelocityForce.VelocityBounds`.

## How it works

The designed swirl `Designed.Gam` is the background swirl plus every layer of the tower, and the
designed vorticity `Designed.om` is the steering vorticity plus every layer; each layer is written
around the moving centre and switched on at its insertion time. The designed forces `Designed.FGam`
and `Designed.Fom` are what these fields leave in the swirl and vorticity equations. They are
jointly smooth on `[0, Tstar)` (`contDiffOn_designed_fields_ring`), and `force_sum_ring_order`
bounds every time derivative of them in `C^k`, uniformly up to `Tstar`, by the rows of finitely many
layers plus a summable tail, so they are smooth forces although the flow blows up. The vorticity has
integral zero at every time (`om_moment_zero`), which `Ring3D.resOm_moment` needs for the meridional
force. The readout points are the newest node and the node shifted by half a wavelength (`xHalf`):
the growing layer has opposite gradients there and the older layers add almost the same gradient, so
at one of the two points the swirl gradient is at least `0.98 Agrad k` (`readout_two_points_ring`),
and `readout_merid_final` turns this into the readouts over `r`. Stage `k` lasts at least
`0.7 / σ_flat (k - 1)` and `Aflat (n + 1) / σ_flat n → ∞`, so the time integral of `A / (2 r₀)`
diverges (`bkm_ring`).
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
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {pde : Tower.PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {b : Tower.RingBaseParams g}

/-- The designed forces, the swirl minus `GamBar` and the vorticity are supported in the disc of
radius `R₀ + 10⁻⁷ r₀`. -/
private theorem lemma751R_s_cyl_8_aux_supports (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T) :
    ∀ t ∈ Ico 0 T.pl.Tstar,
      tsupport (Designed.FGam T t) ⊆ Metric.closedBall 0 (g.R₀ + 1e-7 * g.r₀) ∧
      tsupport (Designed.Fom T t) ⊆ Metric.closedBall 0 (g.R₀ + 1e-7 * g.r₀) ∧
      tsupport (Designed.Gam T t - T.GamBar) ⊆ Metric.closedBall 0 (g.R₀ + 1e-7 * g.r₀) ∧
      tsupport (Designed.om T t) ⊆ Metric.closedBall 0 (g.R₀ + 1e-7 * g.r₀) := by
  intro t ht
  have hV := forceRows_ring_succ_aux_vanish NStar Cr Cg K hK χ₀ hχ η thr4 Kc hKc hNring hCg T hT
  set Rb : ℝ := g.R₀ + 1e-7 * g.r₀
  have hopen : IsOpen {z : R2 | Rb < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hcl : ∀ (F : R2 → ℝ), (∀ y : R2, Rb < ‖y‖ → F y = 0) →
      tsupport F ⊆ Metric.closedBall (0 : R2) Rb := by
    intro F hF
    refine closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra h
    exact hy (hF y (not_le.1 h))
  have hpd : ∀ (G : R2 → ℝ) (y : R2), Rb < ‖y‖ → (∀ z : R2, Rb < ‖z‖ → G z = 0) →
      ∀ j : Fin 2, pd j G y = 0 := by
    intro G y hy hG j
    have hev : G =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hy] with z hz; exact hG z hz
    change fderiv ℝ G y (e j) = 0
    rw [Filter.EventuallyEq.fderiv_eq hev]; simp
  have hpdt : ∀ (G : ℝ → R2 → ℝ) (y : R2), (∀ s ∈ Ico 0 T.pl.Tstar, G s y = 0) → pdt G t y = 0 := by
    intro G y hG
    change derivWithin (fun τ ↦ G τ y) (Ici 0) t = 0
    have hev : (fun τ ↦ G τ y) =ᶠ[𝓝[Ici 0] t] fun _ ↦ (0 : ℝ) := by
      have h1 : Iio T.pl.Tstar ∈ 𝓝 t := Iio_mem_nhds ht.2
      filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with s hs hs0
      exact hG s ⟨hs0, hs⟩
    rw [hev.derivWithin_eq (hG t ht)]; simp
  have hGam : ∀ y : R2, Rb < ‖y‖ → ∀ s ∈ Ico 0 T.pl.Tstar, Designed.Gam T s y = 0 :=
    fun y hy s hs ↦ (hV s hs y hy).2.2.2.2
  have hom : ∀ y : R2, Rb < ‖y‖ → ∀ s ∈ Ico 0 T.pl.Tstar, Designed.om T s y = 0 :=
    fun y hy s hs ↦ (hV s hs y hy).2.2.2.1
  have hFG : ∀ y : R2, Rb < ‖y‖ → Designed.FGam T t y = 0 := by
    intro y hy
    unfold Designed.FGam advect
    rw [hpdt _ y (hGam y hy), hpd _ y hy (fun z hz ↦ hGam z hz t ht) 0,
        hpd _ y hy (fun z hz ↦ hGam z hz t ht) 1]
    ring
  have hFO : ∀ y : R2, Rb < ‖y‖ → Designed.Fom T t y = 0 := by
    intro y hy
    unfold Designed.Fom advect torque
    rw [hpdt _ y (hom y hy), hpd _ y hy (fun z hz ↦ hom z hz t ht) 0,
        hpd _ y hy (fun z hz ↦ hom z hz t ht) 1,
      hom y hy t ht, hpd (fun z ↦ Designed.Gam T t z ^ 2) y hy (fun z hz ↦ by
        rw [hGam z hz t ht]; ring) 0]
    ring
  refine ⟨hcl _ hFG, hcl _ hFO, hcl _ fun y hy ↦ ?_, hcl _ fun y hy ↦ hom y hy t ht⟩
  change Designed.Gam T t y - T.GamBar y = 0
  rw [hGam y hy t ht, (hV t ht y hy).2.1, sub_zero]

/-- The time derivatives of a jointly smooth field are smooth in space at each time. -/
private theorem lemma751R_s_cyl_8_aux_dtj_smooth (F : ℝ → R2 → ℝ) {Tst t : ℝ} (ht : t ∈ Ico 0 Tst)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Ico 0 Tst ×ˢ univ)) (j : ℕ) :
    ContDiff ℝ ∞ (SolutionConstruction.Designed.dtj j F t) := by
  set τ₁ : ℝ := (t + Tst) / 2 with hτ₁
  have htτ : t < τ₁ := by rw [hτ₁]; linarith [ht.2]
  have hτT : τ₁ < Tst := by rw [hτ₁]; linarith [ht.2]
  have hτ0 : 0 < τ₁ := lt_of_le_of_lt ht.1 htτ
  have hF' : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc 0 τ₁ ×ˢ univ) :=
    hF.mono (prod_mono (fun s hs ↦ ⟨hs.1, lt_of_le_of_lt hs.2 hτT⟩) le_rfl)
  have hd := Kit.contDiffOn_iteratedDerivWithin_slice_fst 0 τ₁ hτ0 (fun z ↦ F z.1 z.2) hF' j
  have hslice : ContDiffOn ℝ ∞ (fun y : R2 ↦
      iteratedDerivWithin j (fun s ↦ F s y) (Icc 0 τ₁) t) univ := by
    have h1 : ContDiffOn ℝ ∞ (fun y : R2 ↦ ((t, y) : ℝ × R2)) univ :=
      contDiffOn_const.prodMk contDiffOn_id
    exact hd.comp h1 fun y _ ↦ ⟨⟨ht.1, htτ.le⟩, mem_univ _⟩
  have hfun : SolutionConstruction.Designed.dtj j F t = fun y ↦
      iteratedDerivWithin j (fun s ↦ F s y) (Icc 0 τ₁) t := by
    funext y
    change iteratedDerivWithin j (fun τ ↦ F τ y) (Ici 0) t = _
    rw [Analysis.iteratedDerivWithin_Icc_eq_Ici (fun s ↦ F s y) τ₁ t htτ j]
  rw [hfun]
  exact contDiffOn_univ.1 hslice

/-- Iterated partial derivatives of the distance to the axis `r₀ + x 1`. -/
private theorem lemma751R_s_cyl_8_aux_rad_iter (g : RingGeom) : ∀ (w : List (Fin 2)) (x : R2),
    iteratedPartialDeriv w g.rad x =
      (match w with | [] => g.r₀ + x 1 | [i] => if i = 1 then 1 else 0 | _ :: _ :: _ => 0) := by
  have hrad : (g.rad : R2 → ℝ) = fun y : R2 ↦ g.r₀ + y 1 := rfl
  have hpd : ∀ i : Fin 2, pd i g.rad = fun _ ↦ if i = 1 then (1 : ℝ) else 0 := by
    intro i; funext x
    rw [hrad]
    change fderiv ℝ (fun y : R2 ↦ g.r₀ + y 1) x (e i) = _
    have h1 : HasFDerivAt (fun y : R2 ↦ g.r₀ + y 1)
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) x := by
      have := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt (x := x)
      exact this.const_add g.r₀
    rw [h1.fderiv]
    fin_cases i <;> simp [e]
  intro w x
  match w with
  | [] => rfl
  | [i] =>
    change pd i g.rad x = _
    rw [hpd i]
  | i :: j :: w' =>
    change ∂[i] (iteratedPartialDeriv (j :: w') g.rad) x = 0
    have hconst : ∃ c : ℝ, iteratedPartialDeriv (j :: w') g.rad = fun _ ↦ c := by
      induction w' generalizing j with
      | nil => exact ⟨_, hpd j⟩
      | cons j' w'' ih =>
        obtain ⟨c, hc⟩ := ih j'
        refine ⟨0, ?_⟩
        change ∂[j] (iteratedPartialDeriv (j' :: w'') g.rad) = fun _ ↦ 0
        rw [hc]; funext y
        change fderiv ℝ (fun _ : R2 ↦ c) y (e j) = 0
        simp
    obtain ⟨c, hc⟩ := hconst
    rw [hc]
    change fderiv ℝ (fun _ : R2 ↦ c) x (e i) = 0
    simp

/-- `C^k` bound for `r G` from a `C^k` bound for `G` supported in the disc of radius `Rb < r₀/2`. -/
private theorem lemma751R_s_cyl_8_aux_FGam_rows (g : RingGeom) (k : ℕ) (G : R2 → ℝ)
    (hG : ContDiff ℝ ∞ G)
    (Φ : ℝ) (hΦ0 : 0 ≤ Φ)
    (hGΦ : Analysis.cnorm k G ≤ ENNReal.ofReal Φ) (Rb : ℝ) (hRb : Rb < g.r₀ / 2)
    (hsupp : ∀ y : R2, Rb < ‖y‖ → ∀ w : List (Fin 2),
      iteratedPartialDeriv w (fun z ↦ g.rad z * G z) y = 0) :
    Analysis.cnorm k (fun y ↦ g.rad y * G y) ≤ ENNReal.ofReal (2 ^ k * (2 * g.r₀ + 1) * Φ) := by
  have hr := g.r₀_pos
  set S : Set R2 := Metric.ball (0 : R2) (g.r₀ / 2) with hS
  have hSo : IsOpen S := Metric.isOpen_ball
  have hradS : Analysis.cnormOn S k g.rad ≤ ENNReal.ofReal (2 * g.r₀ + 1) := by
    refine Analysis.cnormOn_le_of_forall fun w _ x hx ↦ ?_
    rw [lemma751R_s_cyl_8_aux_rad_iter g w x]
    have hx' : ‖x‖ < g.r₀ / 2 := by rwa [hS, mem_ball_zero_iff] at hx
    have hx1 : |x 1| ≤ ‖x‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le x 1
    rcases w with _ | ⟨i, _ | ⟨j, w'⟩⟩
    · change |g.r₀ + x 1| ≤ _
      rw [abs_le]; constructor <;> linarith [neg_abs_le (x 1), le_abs_self (x 1)]
    · change |(if i = 1 then (1 : ℝ) else 0)| ≤ _
      split_ifs <;> simp <;> linarith
    · change |(0 : ℝ)| ≤ _; simp; linarith
  have hGS : Analysis.cnormOn S k G ≤ ENNReal.ofReal Φ :=
    ((Analysis.cnormOn_mono_set (subset_univ S) k G).trans
      (by rw [Analysis.cnormOn_univ])).trans hGΦ
  have hradC : ContDiff ℝ ∞ (g.rad) := by
    change ContDiff ℝ ∞ (fun y : R2 ↦ g.r₀ + y 1)
    exact contDiff_const.add (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
  have hprod := Evolution.cnormOn_mul_le hSo hradC.contDiffOn hG.contDiffOn
      (by positivity) hΦ0 hradS hGS
  unfold Analysis.cnorm
  refine iSup₂_le fun w hw ↦ iSup_le fun x ↦ ?_
  by_cases hx : x ∈ S
  · calc (‖iteratedPartialDeriv w (fun y ↦ g.rad y * G y) x‖₊ : ℝ≥0∞)
        ≤ Analysis.cnormOn S k (fun y ↦ g.rad y * G y) := by
          unfold Analysis.cnormOn; exact le_iSup₂_of_le w hw (le_iSup₂_of_le x hx le_rfl)
      _ ≤ _ := hprod
  · have hfar : Rb < ‖x‖ := by
      rw [hS, mem_ball_zero_iff, not_lt] at hx; linarith
    rw [hsupp x hfar w]; simp

/-- Iterated partial derivatives of a function vanishing near `y` vanish near `y`. -/
private theorem lemma751R_s_cyl_8_aux_iterPartial_zero (y : R2) : ∀ (w : List (Fin 2)) (F : R2 → ℝ),
    F =ᶠ[𝓝 y] (fun _ ↦ (0 : ℝ)) → iteratedPartialDeriv w F =ᶠ[𝓝 y] (fun _ ↦ (0 : ℝ)) :=
  fun w F hF ↦ by
    exact (hF.iteratedPartialDeriv w).trans (.of_eq (funext (iteratedPartialDeriv_zero w)))

/-- Lemma 7.51 for the ring: the designed forces are jointly smooth and supported in the disc of
radius `R₀ + 10⁻⁷ r₀`, `GamBar` is supported in the torus, the forces have time rows of every order,
and the vorticity and its force have zero mean. -/
private theorem lemma751R (NStar Cr Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (hNregR : ∀ β : ℝ, 0 < β → NthrRegR g K hK Pr Cr χ₀ hχ β ≤ NStar β)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (hCr0 : ∀ β : ℝ, 0 < β → 0 < Cr β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hNrateR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrRatesRing g K hK Pr β (Cr β) (hCr0 β hβ).le χ₀ hχ ≤ NStar β)
    (hNforceR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrForceRing g K hK Pr β (Cr β) (hCr0 β hβ).le χ₀ hχ ≤ NStar β)
    (hNssR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrSSRing g K Pr χ₀ (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ) β (Cr β)
        (hCr0 β hβ).le ≤ NStar β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hNdispR : ∀ β : ℝ, 0 < β → NthrDispRing g K hK Pr Cr Cg χ₀ hχ β ≤ NStar β)
    (hNnodeThR : ∀ β : ℝ, 0 < β → Layer.NthrNodeThRing g Pr Cg β ≤ NStar β)
(hNprofR : ∀ β : ℝ, 0 < β →
    NthrProfR Pr g b T.pl.base.N0 (fun j' k ↦ CsteerKinR g η j' k) β ≤ NStar β)
    (hSndle : ∀ n m : ℕ, 1 ≤ m → Snd Cg T n m ≤ SndGrow Cg T n m)
    (hθΓ : ∀ l : ℕ, (∑ i ∈ Finset.Ico 1 l, (T.pl.P i).thetaPark * T.gaugeL Cg i) ≤ b.Gbar0)
    (hθΓsz : ∀ l : ℕ, (∑ i ∈ Finset.Ico 1 l,
      |Tower.CszRingOf g K hK Pr (T.pl.P i).β (Cg (T.pl.P i).β) χ₀ hχ 0| * Real.log (T.pl.P i).N ^
      |Tower.CszRingOf g K hK Pr (T.pl.P i).β (Cg (T.pl.P i).β) χ₀ hχ 0| *
      (T.pl.P i).thetaPark) ≤ b.Gbar0)
    (hgrad0 : ∃ Kg : ℝ, 0 ≤ Kg ∧ ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)),
        DifferentiableAt ℝ (T.Vlt m t) x ∧ ‖fderiv ℝ (T.Vlt m t) x‖ ≤ Kg * T.gaugeL Cg m ^ 2)
    (hhess0 : ∃ Kg : ℝ, 0 ≤ Kg ∧ ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)),
        DifferentiableAt ℝ (fderiv ℝ (T.Vlt m t)) x ∧ ‖fderiv ℝ (fderiv ℝ (T.Vlt m t)) x‖ ≤
          Kg * T.gaugeL Cg m ^ 3)
    (hNdispValR : ∀ β : ℝ, 0 < β →
      NthrDispValRing g K hK Pr β (max (Cr β) 0) (max (Cg β) 0) (le_max_right _ _)
      (le_max_right _ _) χ₀ hχ
      (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ) ≤ NStar β)
    (hNnodeNormalR : ∀ β : ℝ, 0 < β →
      NthrNodeNormalRing g K hK Pr β (max (Cr β) 0) (le_max_right _ _) χ₀ hχ ≤ NStar β)
    (hNdispVal0R : ∀ (β : ℝ) (hβ : 0 < β),
      NthrDispVal0Ring g K hK Pr β (Cr β) (hCr0 β hβ).le χ₀ hχ ≤ NStar β)
    (hNsaR : ∀ (n : ℕ) (β : ℝ) (hβ : 0 < β), n ≤ Tower.m0β β + 2 →
      NthrSiteAmpsRing g Pr β (Cr β) hβ n ≤ NStar β)
    (hbox : ∀ m : ℕ, 1 ≤ m → T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ≤
      min (1 / 8) (g.R₀ / 16))
    (hVel0 : ∀ t ∈ Ico 0 T.pl.Tstar, ∀ m : ℕ, 1 ≤ m → T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin 1 (T.node m) (Ici (T.pl.tIn m)) t‖ ≤ T.pl.N (m - 1)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Designed.fphi T z.1 z.2) (Ico 0 T.pl.Tstar ×ˢ univ) ∧
    (∀ t ∈ Ico 0 T.pl.Tstar,
      tsupport (Designed.FGam T t) ⊆ Metric.closedBall 0 (g.R₀ + 1e-7 * g.r₀) ∧
      tsupport (Designed.Fom T t) ⊆ Metric.closedBall 0 (g.R₀ + 1e-7 * g.r₀) ∧
      tsupport (Designed.Gam T t - T.GamBar) ⊆ Metric.closedBall 0 (g.R₀ + 1e-7 * g.r₀) ∧
      tsupport (Designed.om T t) ⊆ Metric.closedBall 0 (g.R₀ + 1e-7 * g.r₀)) ∧
    tsupport T.GamBar ⊆ g.torus ∧
    (∀ j k : ℕ, ∃ Φ : ℝ, 0 ≤ Φ ∧ ∀ t ∈ Ico 0 T.pl.Tstar,
      cnorm k (SolutionConstruction.Designed.dtj j (Designed.FGam T) t) ≤ ENNReal.ofReal Φ ∧
      cnorm k (SolutionConstruction.Designed.dtj j (Designed.fphi T) t) ≤ ENNReal.ofReal Φ ∧
      cnorm k (SolutionConstruction.Designed.dtj j (Designed.Fom T) t) ≤ ENNReal.ofReal Φ) ∧
    (∀ t ∈ Ico 0 T.pl.Tstar, (∫ y, Designed.om T t y) = 0 ∧ (∫ y, Designed.Fom T t y) = 0) := by
  obtain ⟨hψC, hψr, hxcC, hxcr, hGamJ, homJ, hvelJ, hFGamJ, hFomJ, hAdm, hLrows, hStrows⟩ :=
    contDiffOn_designed_fields_ring NStar Cr Cg hNuni hNreg K hK χ₀ hχ η hNregR thr4 Kc hKc
      hNring hCg hCr0
      hCrle hNrateR hNssR T hT hΘ hNdispR hNnodeThR hNprofR hSndle hθΓ hθΓsz hgrad0 hhess0
        hNdispValR hNnodeNormalR hNdispVal0R hNsaR hbox hVel0
  have hsupp := lemma751R_s_cyl_8_aux_supports NStar Cr Cg K hK χ₀ hχ η thr4 Kc hKc hNring hCg T hT
  have hGB := forceRows_ring_succ_aux_gamBar_supp T hT.base
  have hmom : ∀ t ∈ Ico 0 T.pl.Tstar, ∫ y, Designed.om T t y = 0 := fun t ht ↦
    (om_moment_zero NStar Cr Cg K hK χ₀ hχ η thr4 Kc hKc hNring hCg T hT t ht).2.2
  have hvel := vel_eq_K NStar Cr Cg K hK T hT (fun t ht ↦ ⟨(hAdm t ht).1, (hAdm t ht).2.1⟩)
  have hFmom := Fom_moment_zero NStar Cr Cg K hK χ₀ hχ η T hT ⟨homJ, hGamJ, hvelJ⟩
    (fun t ht ↦ ⟨(hsupp t ht).2.2.2, (hsupp t ht).2.2.1⟩) hmom hvel
  have hr := g.r₀_pos
  have hfphi : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Designed.fphi T z.1 z.2)
      (Ico 0 T.pl.Tstar ×ˢ univ) := by
    intro z hz
    by_cases hin : z.2 ∈ Ring3D.halfPlane g.r₀
    · have hrad : ContDiffWithinAt ℝ ∞ (fun w : ℝ × R2 ↦ g.rad w.2)
          (Ico 0 T.pl.Tstar ×ˢ univ) z := by
        have : ContDiff ℝ ∞ (fun w : ℝ × R2 ↦ g.rad w.2) := by
          change ContDiff ℝ ∞ (fun w : ℝ × R2 ↦ g.r₀ + w.2 1)
          exact contDiff_const.add
            ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp contDiff_snd)
        exact this.contDiffAt.contDiffWithinAt
      have hne : g.rad z.2 ≠ 0 := by
        have h : -g.r₀ < z.2 1 := hin
        change g.r₀ + z.2 1 ≠ 0; linarith
      exact ((hFGamJ z hz).div hrad hne).congr (fun w _ ↦ rfl) rfl
    · have hfar : g.R₀ + 1e-7 * g.r₀ < ‖z.2‖ := by
        by_contra h
        exact hin (forceRows_ring_succ_aux_ball_halfPlane g
            (by rw [mem_closedBall_zero_iff]; exact not_lt.1 h))
      have hopen : IsOpen {y : R2 | g.R₀ + 1e-7 * g.r₀ < ‖y‖} :=
        isOpen_lt continuous_const continuous_norm
      have hev : (fun w : ℝ × R2 ↦ Designed.fphi T w.1 w.2) =ᶠ[𝓝[Ico 0 T.pl.Tstar ×ˢ univ] z]
          fun _ ↦ 0 := by
        have h1 : (univ : Set ℝ) ×ˢ {y : R2 | g.R₀ + 1e-7 * g.r₀ < ‖y‖} ∈ 𝓝 z :=
          prod_mem_nhds univ_mem (hopen.mem_nhds hfar)
        filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with w hw hw'
        have h0 : Designed.FGam T w.1 w.2 = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ by
            have := (hsupp w.1 hw'.1).1 hm
            rw [mem_closedBall_zero_iff] at this
            exact absurd hw.2 (not_lt.2 this)
        change Designed.FGam T w.1 w.2 / g.rad w.2 = 0
        rw [h0, zero_div]
      exact (contDiffWithinAt_const.congr_of_eventuallyEq hev (by
        have h0 : Designed.FGam T z.1 z.2 = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm ↦ by
            have := (hsupp z.1 hz.1).1 hm
            rw [mem_closedBall_zero_iff] at this
            linarith
        change Designed.FGam T z.1 z.2 / g.rad z.2 = (0 : ℝ)
        rw [h0, zero_div]))
  have hreg := timeRegR_all NStar Cr Cg hNuni hNreg K hK χ₀ hχ η hNregR thr4 Kc hKc hNring hCg hCr0
    hCrle hNrateR hNssR T hT hΘ hNdispR hNnodeThR hNprofR hSndle hθΓ hθΓsz hgrad0 hhess0 hNdispValR
      hNnodeNormalR hNdispVal0R hNsaR hbox hVel0
  have hRb : g.R₀ + 1e-7 * g.r₀ < g.r₀ / 2 := by linarith [g.R₀_le, g.r₀_pos]
  have hrows : ∀ j k : ℕ, ∃ Φ : ℝ, 0 ≤ Φ ∧ ∀ t ∈ Ico 0 T.pl.Tstar,
      cnorm k (SolutionConstruction.Designed.dtj j (Designed.FGam T) t) ≤ ENNReal.ofReal Φ ∧
      cnorm k (SolutionConstruction.Designed.dtj j (Designed.fphi T) t) ≤ ENNReal.ofReal Φ ∧
      cnorm k (SolutionConstruction.Designed.dtj j (Designed.Fom T) t) ≤ ENNReal.ofReal Φ := by
    intro j k
    obtain ⟨Rw⟩ := forceSumRows_exist_order NStar Cr Cg hNreg K hK χ₀ hχ η thr4 Kc hKc
      hNring hCg hCr0 hCrle hNrateR hNforceR T hT hΘ hreg j k
    obtain ⟨hA0, hB0, hAB⟩ := force_sum_ring_order NStar Cr Cg K T hT j k Rw
    have hpack : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ t ∈ Ico 0 T.pl.Tstar,
        cnorm k (SolutionConstruction.Designed.dtj j (Designed.fphi T) t) ≤ ENNReal.ofReal A ∧
        cnorm k (SolutionConstruction.Designed.dtj j (Designed.Fom T) t) ≤ ENNReal.ofReal B :=
          ⟨_, _, hA0, hB0, hAB⟩
    obtain ⟨A, B, hA0', hB0', hAB'⟩ := hpack
    have hr0 := g.r₀_pos
    have hPA : 0 ≤ 2 ^ k * (2 * g.r₀ + 1) * A := by positivity
    refine ⟨2 ^ k * (2 * g.r₀ + 1) * A + A + B, by positivity, fun t ht ↦ ⟨?_, ?_, ?_⟩⟩
    · have hGs : ContDiff ℝ ∞ (SolutionConstruction.Designed.dtj j (Designed.fphi T) t) :=
        lemma751R_s_cyl_8_aux_dtj_smooth (Designed.fphi T) ht hfphi j
      have hslice : ∀ y : R2, ContDiffWithinAt ℝ j (fun s ↦ Designed.fphi T s y) (Ici 0) t := by
        intro y
        have h1 : ContDiffOn ℝ ∞ (fun s ↦ Designed.fphi T s y) (Ico 0 T.pl.Tstar) :=
          hfphi.comp (contDiffOn_id.prodMk contDiffOn_const) fun s hs ↦ ⟨hs, mem_univ _⟩
        have hnh : Ico 0 T.pl.Tstar ∈ 𝓝[Ici 0] t := by
          have : Iio T.pl.Tstar ∈ 𝓝 t := Iio_mem_nhds ht.2
          filter_upwards [mem_nhdsWithin_of_mem_nhds this, self_mem_nhdsWithin] with s hs hs0
          exact ⟨hs0, hs⟩
        exact ((h1 t ht).of_le (by exact_mod_cast le_top)).mono_of_mem_nhdsWithin hnh
      have heq : SolutionConstruction.Designed.dtj j (Designed.FGam T) t = fun y ↦
          g.rad y * SolutionConstruction.Designed.dtj j (Designed.fphi T) t y := by
        funext y
        change iteratedDerivWithin j (fun τ ↦ Designed.FGam T τ y) (Ici 0) t =
          g.rad y * iteratedDerivWithin j (fun τ ↦ Designed.fphi T τ y) (Ici 0) t
        have hU : UniqueDiffOn ℝ (Ici (0 : ℝ)) := uniqueDiffOn_Ici 0
        rw [← iteratedDerivWithin_const_mul (mem_Ici.2 ht.1) hU _ (hslice y)]
        have hpt : ∀ s ∈ Ico 0 T.pl.Tstar, Designed.FGam T s y = g.rad y * Designed.fphi T s y := by
          intro s hs
          by_cases hry : g.rad y = 0
          · have hfar : g.R₀ + 1e-7 * g.r₀ < ‖y‖ := by
              by_contra h
              have hm := forceRows_ring_succ_aux_ball_halfPlane g (show y ∈
                  Metric.closedBall (0 : R2) _ by
                rw [mem_closedBall_zero_iff]; exact not_lt.1 h)
              have : -g.r₀ < y 1 := hm
              have : g.rad y = g.r₀ + y 1 := rfl
              linarith
            rw [hry, zero_mul]
            exact image_eq_zero_of_notMem_tsupport fun hm ↦ by
              have := (hsupp s hs).1 hm; rw [mem_closedBall_zero_iff] at this; linarith
          · change Designed.FGam T s y = g.rad y * (Designed.FGam T s y / g.rad y)
            field_simp
        have hev : (fun τ ↦ Designed.FGam T τ y) =ᶠ[𝓝[Ici 0] t] fun τ ↦
            g.rad y * Designed.fphi T τ y := by
          have : Iio T.pl.Tstar ∈ 𝓝 t := Iio_mem_nhds ht.2
          filter_upwards [mem_nhdsWithin_of_mem_nhds this, self_mem_nhdsWithin] with s hs hs0
          exact hpt s ⟨hs0, hs⟩
        exact hev.iteratedDerivWithin_eq (hpt t ht)
      rw [heq]
      have hsuppG : ∀ y : R2, g.R₀ + 1e-7 * g.r₀ < ‖y‖ →
          ∀ w : List (Fin 2), iteratedPartialDeriv w (fun z ↦
            g.rad z * SolutionConstruction.Designed.dtj j (Designed.fphi T) t z) y = 0 := by
        intro y hy w
        have hopen : IsOpen {z : R2 | g.R₀ + 1e-7 * g.r₀ < ‖z‖} :=
          isOpen_lt continuous_const continuous_norm
        have hev :
            (fun z ↦ g.rad z * SolutionConstruction.Designed.dtj j
              (Designed.fphi T) t z) =ᶠ[𝓝 y] fun _ ↦
            (0 : ℝ) := by
          filter_upwards [hopen.mem_nhds hy] with z hz
          have h0 : SolutionConstruction.Designed.dtj j (Designed.fphi T) t z = 0 := by
            change iteratedDerivWithin j (fun τ ↦ Designed.fphi T τ z) (Ici 0) t = 0
            have hz0 : ∀ s ∈ Ico 0 T.pl.Tstar, Designed.fphi T s z = 0 := fun s hs ↦ by
              change Designed.FGam T s z / g.rad z = 0
              rw [image_eq_zero_of_notMem_tsupport (f := Designed.FGam T s) (fun hm ↦ by
                have := (hsupp s hs).1 hm; rw [mem_closedBall_zero_iff] at this; linarith),
                    zero_div]
            have hev' : (fun τ ↦ Designed.fphi T τ z) =ᶠ[𝓝[Ici 0] t] fun _ ↦ (0 : ℝ) := by
              have : Iio T.pl.Tstar ∈ 𝓝 t := Iio_mem_nhds ht.2
              filter_upwards [mem_nhdsWithin_of_mem_nhds this, self_mem_nhdsWithin] with s hs hs0
              exact hz0 s ⟨hs0, hs⟩
            rw [hev'.iteratedDerivWithin_eq (hz0 t ht)]; simp
          rw [h0, mul_zero]
        exact (lemma751R_s_cyl_8_aux_iterPartial_zero y w _ hev).self_of_nhds
      have hb := lemma751R_s_cyl_8_aux_FGam_rows g k _ hGs A hA0' (by
        have := (hAB' t ht).1; rwa [cnorm_eq_cm24] at this) _ hRb hsuppG
      rw [cnorm_eq_cm24]
      exact hb.trans (ENNReal.ofReal_le_ofReal (by linarith))
    · exact (hAB' t ht).1.trans (ENNReal.ofReal_le_ofReal (by linarith))
    · exact (hAB' t ht).2.trans (ENNReal.ofReal_le_ofReal (by linarith))
  exact ⟨hfphi, hsupp, hGB, hrows, fun t ht ↦ ⟨hmom t ht, hFmom t ht⟩⟩

/-- The steering vorticity and velocity vanish at time `0`. -/
private theorem steer_rest_ring (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T) :
    (∀ y, T.omSt 0 y = 0) ∧ ∀ y, T.vSt 0 y = 0 := by
  obtain ⟨h12, hrun⟩ := hT.run 1 le_rfl
  have hst : T.SteerAlongRun η (T.pl.t (1 + 1)) := hrun.steering
  obtain ⟨-, hst2⟩ := hst
  have hR2 := (hT.state 2 (by norm_num)).1
  have ht02 : T.pl.t 0 < T.pl.t (1 + 1) := hR2.t_mono (by simp) (by simp) (by norm_num)
  have ht2 : (0 : ℝ) ≤ T.pl.t (1 + 1) := by rw [hR2.t_zero] at ht02; exact ht02.le
  obtain ⟨hv, hom, -⟩ := hst2 0 ⟨le_rfl, ht2⟩
  have hR1 := (hT.state 1 le_rfl).1
  have ht1 : 0 < T.pl.t 1 := by
    have := hR1.t_mono (show (0 : ℕ) ∈ {i | i ≤ 1} by simp)
        (show 1 ∈ {i | i ≤ 1} by simp) zero_lt_one
    rwa [hR1.t_zero] at this
  have hrest := hT.base.rest
  have hd : deriv T.pl.ψ 0 = 0 := by
    by_cases h : DifferentiableAt ℝ T.pl.ψ 0
    · rw [← h.derivWithin (uniqueDiffOn_Icc ht1 0 ⟨le_rfl, ht1.le⟩)]; exact hrest.2
    · exact deriv_zero_of_not_differentiableAt h
  have hPsi : ReducedSystem.PsiSt g η T.xc T.pl.ψ 0 = fun _ ↦ 0 := by
    funext y; simp [ReducedSystem.PsiSt, hd]
  have hvst : ReducedSystem.vSt g η T.xc T.pl.ψ 0 = fun _ ↦ 0 := by
    funext y; simp [ReducedSystem.vSt, vOfPsi, Ring3D.streamVel, hPsi, perpGrad, pd]
  constructor
  · intro y; rw [hom, hvst]; simp [vorPhi, curl2, pd]
  · intro y; rw [hv, hvst]

/-- The first layer vanishes at time `0`. -/
private theorem layer1_rest_ring (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T) :
    (∀ y, T.pl.θL 1 0 y = 0) ∧ (∀ y, T.pl.omL 1 0 y = 0) ∧ ∀ y, T.pl.uL 1 0 y = 0 := by
  have hsz : T.StageSizesAtRing K hK χ₀ hχ Cr 1 (T.pl.t 1) := hT.child 1 le_rfl
  obtain ⟨R, _, tv, _, -, -, hθ, hω, hu, -⟩ := hsz
  have hR1 := (hT.state 1 le_rfl).1
  have ht0 : T.pl.t 0 = 0 := hR1.t_zero
  have htin : T.pl.tIn 1 = 0 := by simp [Tower.TowerData.tIn, ht0]
  have ht1 : (0 : ℝ) ≤ T.pl.t 1 := by
    have := hR1.t_mono (show (0 : ℕ) ∈ {i | i ≤ 1} by simp)
        (show 1 ∈ {i | i ≤ 1} by simp) zero_lt_one
    rw [ht0] at this; exact this.le
  have hmem : (0 : ℝ) ∈ Icc (T.pl.tIn 1) (T.pl.t 1) := ⟨htin.le, ht1⟩
  have hv := Layer.layer_vanishes_at_insertion_ring K hK Pr (T.pl.P 1) R (T.pl.N (1 - 1)) χ₀
  have htB : (T.nbg 1 (T.pl.t 1)).tIn = 0 := htin
  rw [htB] at hv
  obtain ⟨hg, -, -, hol, hvl⟩ := hv
  refine ⟨fun y ↦ ?_, fun y ↦ ?_, fun y ↦ ?_⟩
  · rw [hθ 0 hmem y, hg]; rfl
  · rw [hω 0 hmem y, hol]; rfl
  · rw [hu 0 hmem y, hvl]; rfl

/-- At time `0` the designed vorticity and velocity vanish and the swirl is not identically zero on
the half-plane. -/
private theorem rest_ring (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hst0 : (∀ y, T.omSt 0 y = 0) ∧ ∀ y, T.vSt 0 y = 0)
    (hL1 : (∀ y, T.pl.θL 1 0 y = 0) ∧ (∀ y, T.pl.omL 1 0 y = 0) ∧ ∀ y, T.pl.uL 1 0 y = 0) :
    (∀ y, Designed.om T 0 y = 0) ∧ (∀ y, Designed.vel T 0 y = 0) ∧
    ∃ x ∈ g.halfPlane, Designed.Gam T 0 x ≠ 0 := by
  have hred : ∀ k, 1 ≤ k → T.StateRed Cg k := fun k hk ↦ (hT.state k hk).1
  have ht0 : T.pl.t 0 = 0 := hT.base.t_zero
  have hsm : StrictMono T.pl.t := fun a b' hab ↦
    (hred (b' + 1) (by omega)).t_mono (show a ≤ b' + 1 by omega) (show b' ≤ b' + 1 by omega) hab
  have ht1 : 0 < T.pl.t 1 := by rw [← ht0]; exact hsm (by norm_num)
  have hxc : T.xc 0 = 0 := hT.base.xc_zero
  have hnot : ∀ m, 2 ≤ m → ¬ T.pl.tIn m ≤ 0 := by
    intro m hm hle
    have : T.pl.t 1 ≤ T.pl.tIn m := by unfold Tower.TowerData.tIn; exact hsm.monotone (by omega)
    linarith
  have hcases : ∀ m : ℕ, m = 0 ∨ m = 1 ∨ 2 ≤ m := fun m ↦ by omega
  have homL : ∀ m y, Designed.omL T m 0 y = 0 := by
    intro m y
    unfold Designed.omL
    rcases hcases m with h0 | h1 | h2
    · subst h0; rw [hxc, sub_zero]; split_ifs
      · exact hT.base.om0_init y
      · rfl
    · subst h1; rw [hxc, sub_zero]; split_ifs
      · exact hL1.2.1 y
      · rfl
    · rw [ite_eq_right (hnot m h2)]
  have hvL : ∀ m y, Designed.vL T m 0 y = 0 := by
    intro m y
    unfold Designed.vL
    rcases hcases m with h0 | h1 | h2
    · subst h0; rw [hxc, sub_zero]; split_ifs
      · exact hT.base.v0_init y
      · rfl
    · subst h1; rw [hxc, sub_zero]; split_ifs
      · exact hL1.2.2 y
      · rfl
    · rw [ite_eq_right (hnot m h2)]
  have hGamL : ∀ m, Designed.GamL T m 0 0 = 0 := by
    intro m
    unfold Designed.GamL
    rcases hcases m with h0 | h1 | h2
    · subst h0; rw [hxc, sub_zero]; split_ifs
      · rw [hT.base.gam0_init]; simp [Tower.RingBaseParams.Gam0]
      · rfl
    · subst h1; rw [hxc, sub_zero]; split_ifs
      · exact hL1.1 0
      · rfl
    · rw [ite_eq_right (hnot m h2)]
  refine ⟨fun y ↦ ?_, fun y ↦ ?_, ⟨0, ?_, ?_⟩⟩
  · unfold Designed.om
    rw [hst0.1 y, zero_add]
    simp [homL]
  · unfold Designed.vel
    rw [hst0.2 y, zero_add]
    simp [hvL]
  · change -g.r₀ < (0 : R2) 1
    simp [g.r₀_pos]
  · unfold Designed.Gam
    simp only [hGamL, tsum_zero, add_zero]
    rw [hT.base.GamBar_eq]
    unfold Tower.RingBaseParams.GamBar
    rw [norm_zero, b.η_one 0 (by linarith [g.R₀_pos])]
    simp [b.Gbar0_pos.ne']

/-- A function and its partial derivatives vanish outside a closed disc containing its support. -/
private theorem ringDesignOutput_of_tower_pd_aux (f : R2 → ℝ) (R : ℝ)
    (hf : tsupport f ⊆ Metric.closedBall (0 : R2) R)
    (y : R2) (hy : R < ‖y‖) : (∀ i : Fin 2, pd i f y = 0) ∧ f y = 0 := by
  have hy' : y ∉ tsupport f := fun h ↦ by
    have := hf h
    rw [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  refine ⟨fun i ↦ ?_, image_eq_zero_of_notMem_tsupport hy'⟩
  have hev : f =ᶠ[𝓝 y] (fun _ ↦ (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hy'
  unfold pd
  rw [hev.fderiv_eq]
  simp

/-- The swirl and vorticity residuals in terms of the advection and the torque. -/
private theorem ringDesignOutput_of_tower_res_aux (g : RingGeom) (K : (R2 → ℝ) → R2 → R2)
    (Γ Om : ℝ → R2 → ℝ)
    (V : ℝ → R2 → R2) (R t : ℝ) (hR : R < g.r₀)
    (hΓ : tsupport (Γ t) ⊆ Metric.closedBall (0 : R2) R)
    (hOm : tsupport (Om t) ⊆ Metric.closedBall (0 : R2) R)
    (hV : ∀ x ∈ g.halfPlane, V t x = K (Om t) x) (y : R2) :
    Ring3D.resGam K Γ Om t y = pdt Γ t y + advect (V t) (Γ t) y ∧
    Ring3D.resOm g.r₀ K Γ Om t y =
      pdt Om t y + advect (V t) (Om t) y - (V t y) 1 / g.rad y * Om t y - torque g (Γ t) y := by
  by_cases hy : y ∈ g.halfPlane
  · constructor
    · simp [Ring3D.resGam, advect, hV y hy]
    · simp [Ring3D.resOm, advect, torque, RingGeom.rad, hV y hy]
  · have hy1 : ¬ (-g.r₀ < y 1) := hy
    have hn : R < ‖y‖ := by
      have h1 : |y 1| ≤ ‖y‖ := abs_apply_le_norm y 1
      have hr := g.r₀_pos
      have : g.r₀ ≤ |y 1| := by rw [abs_of_nonpos (by linarith)]; linarith
      linarith
    obtain ⟨hΓ0, -⟩ := ringDesignOutput_of_tower_pd_aux (Γ t) R hΓ y hn
    obtain ⟨hO0, hO⟩ := ringDesignOutput_of_tower_pd_aux (Om t) R hOm y hn
    constructor
    · simp [Ring3D.resGam, advect, hΓ0 0, hΓ0 1]
    · simp [Ring3D.resOm, advect, torque, RingGeom.rad, hO0 0, hO0 1, hO]

/-- A force supported in a fixed disc with time rows of every order is a `SmoothForce`. -/
private theorem ringDesignOutput_of_tower_force_aux (Tst : ℝ) (F : ℝ → R2 → ℝ) (Rb : ℝ)
    (hsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Ico 0 Tst ×ˢ univ))
    (hsupp : ∀ t ∈ Ico 0 Tst, tsupport (F t) ⊆ Metric.closedBall (0 : R2) Rb)
    (hrows : ∀ j k : ℕ, ∃ Φ : ℝ, 0 ≤ Φ ∧
      ∀ t ∈ Ico 0 Tst, cnorm k (SolutionConstruction.Designed.dtj j F t) ≤ ENNReal.ofReal Φ) :
    SmoothForce Tst (fun z : ℝ × R2 ↦ F z.1 z.2) := by
  choose Φ _ hΦ using hrows
  have hslab : ∀ τ : ℝ, τ < Tst →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc 0 τ ×ˢ univ) :=
    fun τ hτ ↦ hsm.mono (Set.prod_mono (Icc_subset_Ico_right hτ) subset_rfl)
  have hrow : ∀ τ : ℝ, 0 < τ → τ < Tst → ∀ (j k : ℕ), ∀ t ∈ Icc 0 τ,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin j (fun s ↦ F s x) (Icc 0 τ) t) ≤
        ENNReal.ofReal (Φ j k) := by
    intro τ hτ0 hτ j k t ht
    have hτ' : τ < (τ + Tst) / 2 := by linarith
    have hτ'' : (τ + Tst) / 2 < Tst := by linarith
    have hj := hslab _ hτ''
    have e : (fun x ↦ iteratedDerivWithin j (fun s ↦ F s x) (Icc 0 τ) t) =
        SolutionConstruction.Designed.dtj j F t := by
      funext x
      exact Analysis.iteratedDerivWithin_Icc_eq_Ici_of_lt _ τ _ hτ0 hτ'
        (hj.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, mem_univ x⟩)) j t ht
    rw [← cnorm_eq_cm24, e]
    exact hΦ j k t ⟨ht.1, lt_of_le_of_lt ht.2 hτ⟩
  refine ⟨hsm, ⟨Rb, fun t ht x hx ↦ ?_⟩, fun n ↦
      ⟨3 ^ n * ∑ j ∈ Finset.range (n + 1), |Φ j (n - j)|, fun z hz ↦ ?_⟩⟩
  · exact image_eq_zero_of_notMem_tsupport (fun h ↦ by
      have := hsupp t ht h
      rw [Metric.mem_closedBall, dist_zero_right] at this
      linarith)
  · have hτ0 : 0 < (z.1 + Tst) / 2 := by linarith [hz.1.1, hz.1.2]
    have hτ : (z.1 + Tst) / 2 < Tst := by linarith [hz.1.2]
    have hzτ : z.1 < (z.1 + Tst) / 2 := by linarith [hz.1.2]
    rw [Kit.iteratedFDerivWithin_slab_congr Tst _ hτ _ n z hzτ]
    exact Kit.norm_iteratedFDerivWithin_le_of_mixed 0 _ hτ0 F (hslab _ hτ) Φ
      (fun j k t ht ↦ hrow _ hτ0 hτ j k t ht) n z ⟨⟨hz.1.1, hzτ.le⟩, mem_univ _⟩

/-- `SmoothForce` passes to a function equal on `[0, Tst) × R²`. -/
private theorem ringDesignOutput_of_tower_transfer_aux (Tst : ℝ) (F G : ℝ × R2 → ℝ)
    (hFG : ∀ z ∈ Ico 0 Tst ×ˢ (univ : Set R2), G z = F z) (hF : SmoothForce Tst F) :
      SmoothForce Tst G := by
  obtain ⟨hs, ⟨Rb, hR⟩, hb⟩ := hF
  refine ⟨hs.congr hFG, ⟨Rb, fun t ht x hx ↦
      (hFG (t, x) ⟨ht, mem_univ _⟩).trans (hR t ht x hx)⟩, fun n ↦ ?_⟩
  obtain ⟨M, hM⟩ := hb n
  exact ⟨M, fun z hz ↦ by rw [iteratedFDerivWithin_congr hFG hz]; exact hM z hz⟩

/-- Points of the torus lie in the disc of radius `R₀ + 10⁻⁷ r₀`. -/
private theorem ringDesignOutput_of_tower_tor_aux (g : RingGeom) (x : R2) (hx : x ∈ g.torus) :
    ‖x‖ ≤ g.R₀ + 1e-7 * g.r₀ := by
  have hn : ‖x‖ ≤ g.R₀ := by
    have := hx
    rw [RingGeom.torus, Metric.mem_closedBall, dist_zero_right] at this
    exact this
  have hr := g.r₀_pos
  linarith

/-- A point where the derivative of `f` is nonzero lies in the closed disc containing its
support. -/
private theorem ringDesignOutput_of_tower_loc_aux (f : R2 → ℝ) (R a : ℝ)
    (hf : tsupport f ⊆ Metric.closedBall (0 : R2) R)
    (y : R2) (ha : 0 < a) (hy : a ≤ ‖fderiv ℝ f y‖) : ‖y‖ ≤ R := by
  by_contra h
  have hy' : y ∉ tsupport f := fun hm ↦ h (by
    have := hf hm
    rwa [Metric.mem_closedBall, dist_zero_right] at this)
  have hev : f =ᶠ[𝓝 y] (fun _ ↦ (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hy'
  rw [hev.fderiv_eq] at hy
  simp at hy
  linarith

/-- `tsupport (F + G) ⊆ tsupport F ∪ tsupport G`. -/
private theorem ringDesignOutput_of_tower_tsupp_aux (F G : R2 → ℝ) :
    tsupport (F + G) ⊆ tsupport F ∪ tsupport G := by
  rw [tsupport, tsupport, tsupport, ← closure_union]
  exact closure_mono (Function.support_add _ _)

/-- The ring tower yields a `RingDesignOutput` whose time, swirl and vorticity are `Tstar` and the
designed fields. -/
theorem ringDesignOutput_of_tower (NStar Cr Cg : ℝ → ℝ) (Kexp : ℕ)
    (hNdom : ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (hNreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (hNsh : ∀ β : ℝ, 0 < β → NthrShRing g K hK Pr Cr χ₀ hχ β ≤ NStar β)
    (hNsize : ∀ β : ℝ, 0 < β → NthrSizeRing g K hK Pr Cr χ₀ hχ β ≤ NStar β)
    (hNregR : ∀ β : ℝ, 0 < β → NthrRegR g K hK Pr Cr χ₀ hχ β ≤ NStar β)
    (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts) (hKc : Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀)
    (hNring : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β)
    (hCg : ∀ β : ℝ, 0 < β → 0 < Cg β) (hCr0 : ∀ β : ℝ, 0 < β → 0 < Cr β)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hNrateR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrRatesRing g K hK Pr β (Cr β) (hCr0 β hβ).le χ₀ hχ ≤ NStar β)
    (hNforceR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrForceRing g K hK Pr β (Cr β) (hCr0 β hβ).le χ₀ hχ ≤ NStar β)
    (hNssR : ∀ (β : ℝ) (hβ : 0 < β),
      Layer.NthrSSRing g K Pr χ₀ (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ) β (Cr β)
        (hCr0 β hβ).le ≤ NStar β)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hNdispR : ∀ β : ℝ, 0 < β → NthrDispRing g K hK Pr Cr Cg χ₀ hχ β ≤ NStar β)
    (hNnodeThR : ∀ β : ℝ, 0 < β → Layer.NthrNodeThRing g Pr Cg β ≤ NStar β)
(hNprofR : ∀ β : ℝ, 0 < β →
    NthrProfR Pr g b T.pl.base.N0 (fun j' k ↦ CsteerKinR g η j' k) β ≤ NStar β)
    (hSndle : ∀ n m : ℕ, 1 ≤ m → Snd Cg T n m ≤ SndGrow Cg T n m)
    (hθΓ : ∀ l : ℕ, (∑ i ∈ Finset.Ico 1 l, (T.pl.P i).thetaPark * T.gaugeL Cg i) ≤ b.Gbar0)
    (hθΓsz : ∀ l : ℕ, (∑ i ∈ Finset.Ico 1 l,
      |Tower.CszRingOf g K hK Pr (T.pl.P i).β (Cg (T.pl.P i).β) χ₀ hχ 0| * Real.log (T.pl.P i).N ^
      |Tower.CszRingOf g K hK Pr (T.pl.P i).β (Cg (T.pl.P i).β) χ₀ hχ 0| *
      (T.pl.P i).thetaPark) ≤ b.Gbar0)
    (hgrad0 : ∃ Kg : ℝ, 0 ≤ Kg ∧ ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)),
        DifferentiableAt ℝ (T.Vlt m t) x ∧ ‖fderiv ℝ (T.Vlt m t) x‖ ≤ Kg * T.gaugeL Cg m ^ 2)
    (hhess0 : ∃ Kg : ℝ, 0 ≤ Kg ∧ ∀ m, 1 ≤ m → ∀ t ∈ Ico 0 T.pl.Tstar, T.pl.tIn m ≤ t →
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T.pl.N m ^ (-2 + 9 / 4 * (T.pl.P m).β)),
        DifferentiableAt ℝ (fderiv ℝ (T.Vlt m t)) x ∧ ‖fderiv ℝ (fderiv ℝ (T.Vlt m t)) x‖ ≤
          Kg * T.gaugeL Cg m ^ 3)
    (hNdispValR : ∀ β : ℝ, 0 < β →
      NthrDispValRing g K hK Pr β (max (Cr β) 0) (max (Cg β) 0) (le_max_right _ _)
      (le_max_right _ _) χ₀ hχ
      (Layer.structuredShearTimeRows_ring g K hK Pr χ₀ hχ) ≤ NStar β)
    (hNnodeNormalR : ∀ β : ℝ, 0 < β →
      NthrNodeNormalRing g K hK Pr β (max (Cr β) 0) (le_max_right _ _) χ₀ hχ ≤ NStar β)
    (hNdispVal0R : ∀ (β : ℝ) (hβ : 0 < β),
      NthrDispVal0Ring g K hK Pr β (Cr β) (hCr0 β hβ).le χ₀ hχ ≤ NStar β)
    (hNsaR : ∀ (n : ℕ) (β : ℝ) (hβ : 0 < β), n ≤ Tower.m0β β + 2 →
      NthrSiteAmpsRing g Pr β (Cr β) hβ n ≤ NStar β)
    (hbox : ∀ m : ℕ, 1 ≤ m → T.pl.N m ^ (-2 + 2 * (T.pl.P m).β) * T.gaugeL Cg m ≤
      min (1 / 8) (g.R₀ / 16))
    (hVel0 : ∀ t ∈ Ico 0 T.pl.Tstar, ∀ m : ℕ, 1 ≤ m → T.pl.tIn m ≤ t →
      ‖iteratedDerivWithin 1 (T.node m) (Ici (T.pl.tIn m)) t‖ ≤ T.pl.N (m - 1)) :
    ∃ D : Ring3D.RingDesignOutput g.r₀ K,
      D.T = T.pl.Tstar ∧ D.Gam = Designed.Gam T ∧ D.om = Designed.om T ∧
      D.S.t = T.pl.t ∧ D.S.A = T.pl.Aflat ∧ (∀ τ, D.xc τ = T.node (D.S.stage τ + 1) τ) := by
  have hsf := staircase_facts_ring NStar Cr Cg T hT
  obtain ⟨-, -, -, -, hGs, homs, -, hFGs, hFos, hadm, -, -⟩ :=
    contDiffOn_designed_fields_ring NStar Cr Cg hNuni hNreg K hK χ₀ hχ η hNregR thr4 Kc hKc
      hNring hCg hCr0 hCrle
        hNrateR hNssR T hT hΘ hNdispR hNnodeThR hNprofR hSndle hθΓ hθΓsz hgrad0 hhess0 hNdispValR
        hNnodeNormalR hNdispVal0R hNsaR hbox hVel0
  obtain ⟨-, hsuppF, hGamBar, hFrows, hmom⟩ :=
    lemma751R NStar Cr Cg hNuni hNreg K hK χ₀ hχ η hNregR thr4 Kc hKc hNring hCg hCr0 hCrle hNrateR
        hNforceR hNssR T hT hΘ hNdispR hNnodeThR hNprofR hSndle hθΓ hθΓsz hgrad0 hhess0 hNdispValR
        hNnodeNormalR hNdispVal0R hNsaR hbox hVel0
  obtain ⟨hrest, -, hswirl⟩ := rest_ring NStar Cr Cg K hK χ₀ hχ η T hT
    (steer_rest_ring NStar Cr Cg K hK χ₀ hχ η T hT) (layer1_rest_ring NStar Cr Cg K hK χ₀ hχ η T hT)
  have hvelK := vel_eq_K NStar Cr Cg K hK T hT (fun t ht ↦ ⟨(hadm t ht).1, (hadm t ht).2.1⟩)
  have hGamBdd := gamma_near_base NStar Cr Cg K hK χ₀ hχ η hNsize thr4 Kc hNring hCg T hT
  obtain ⟨-, -, -, -, M, hM⟩ :=
    vel_bounded_ring NStar Cr Cg Kexp hNdom K hK χ₀ hχ η hNsh thr4 Kc hKc hNring hCg T hT
  have hro := readout_merid_final NStar Cr Cg Kexp hNdom K hK χ₀ hχ η hNsh thr4 Kc hKc hNring hCg
      hCr0 hCrle T hT hsf
  have hro2 := fun k τ hτT hτ ↦
      readout_two_points_ring NStar Cr Cg Kexp hNdom K hK χ₀ hχ η hNsh thr4 Kc hKc hNring hCg hCr0
      hCrle T hT k τ hτT hτ
  obtain ⟨-, -, hbkm⟩ := bkm_ring NStar Cr Cg T hT hsf
  have hr0 := g.r₀_pos
  have hR0 := g.R₀_pos
  have hR0le := g.R₀_le
  have hTpos : 0 < T.pl.Tstar := by have := hsf.t_lt 0; rw [hsf.t_zero] at this; exact this
  have hR'lt : g.R₀ + 1e-7 * g.r₀ < g.r₀ := by linarith
  have hsuppGam : ∀ t ∈ Ico 0 T.pl.Tstar,
      tsupport (Designed.Gam T t) ⊆ Metric.closedBall (0 : R2) (g.R₀ + 1e-7 * g.r₀) := by
    intro t ht
    have h1 := (hsuppF t ht).2.2.1
    have h2 : tsupport T.GamBar ⊆ Metric.closedBall (0 : R2) (g.R₀ + 1e-7 * g.r₀) :=
      hGamBar.trans (Metric.closedBall_subset_closedBall (by nlinarith))
    have heq : Designed.Gam T t = (Designed.Gam T t - T.GamBar) + T.GamBar :=
      (sub_add_cancel _ _).symm
    rw [heq]
    exact (ringDesignOutput_of_tower_tsupp_aux _ _).trans (union_subset h1 h2)
  have hres := fun t (ht : t ∈ Ico 0 T.pl.Tstar) (y : R2) ↦
    ringDesignOutput_of_tower_res_aux g K (Designed.Gam T) (Designed.om T)
      (Designed.vel T) _ t hR'lt
      (hsuppGam t ht) (hsuppF t ht).2.2.2 (hvelK t ht) y
  have heqG : ∀ z ∈ Ico 0 T.pl.Tstar ×ˢ (univ : Set R2),
      Ring3D.resGam K (Designed.Gam T) (Designed.om T) z.1 z.2 = Designed.FGam T z.1 z.2 :=
    fun z hz ↦ (hres z.1 hz.1 z.2).1
  have heqO : ∀ z ∈ Ico 0 T.pl.Tstar ×ˢ (univ : Set R2),
      Ring3D.resOm g.r₀ K (Designed.Gam T) (Designed.om T) z.1 z.2 = Designed.Fom T z.1 z.2 :=
    fun z hz ↦ (hres z.1 hz.1 z.2).2
  have hFG : SmoothForce T.pl.Tstar (fun z : ℝ × R2 ↦ Designed.FGam T z.1 z.2) :=
    ringDesignOutput_of_tower_force_aux T.pl.Tstar (Designed.FGam T) _ hFGs
      (fun t ht ↦ (hsuppF t ht).1)
      (fun j k ↦ by obtain ⟨Φ, h0, h⟩ := hFrows j k; exact ⟨Φ, h0, fun t ht ↦ (h t ht).1⟩)
  have hFO : SmoothForce T.pl.Tstar (fun z : ℝ × R2 ↦ Designed.Fom T z.1 z.2) :=
    ringDesignOutput_of_tower_force_aux T.pl.Tstar (Designed.Fom T) _ hFos
      (fun t ht ↦ (hsuppF t ht).2.1)
      (fun j k ↦ by obtain ⟨Φ, h0, h⟩ := hFrows j k; exact ⟨Φ, h0, fun t ht ↦ (h t ht).2.2⟩)
  have hR₀le : g.R₀ + 1e-7 * g.r₀ ≤ g.r₀ / 4 + g.r₀ / 10 ^ 7 := by linarith
  refine ⟨⟨T.pl.Tstar, hTpos, g.R₀ + 1e-7 * g.r₀, by positivity, by linarith, hR₀le,
      SolutionConstruction.staircaseOf T.pl hsf,
      Designed.Gam T, Designed.om T, hGs, homs, hsuppGam, fun t ht ↦ (hsuppF t ht).2.2.2,
      fun t ht ↦ (hmom t ht).1, hrest, hswirl,
      ringDesignOutput_of_tower_transfer_aux _ _ _ heqG hFG,
      ringDesignOutput_of_tower_transfer_aux _ _ _ heqO hFO,
      hGamBdd, ⟨M, fun t ht x hx ↦ by rw [← hvelK t ht x hx]; exact hM t ht x hx⟩, ?_,
      fun τ ↦ T.node ((SolutionConstruction.staircaseOf T.pl hsf).stage τ + 1) τ,
      fun τ ↦ xHalf T ((SolutionConstruction.staircaseOf T.pl hsf).stage τ) τ, ?_, ?_, hbkm⟩,
        rfl, rfl, rfl, rfl,
        rfl, fun τ ↦ rfl⟩
  · intro τ hτ
    obtain ⟨k, hk⟩ := vel_bounded_ring_stage_aux (SolutionConstruction.staircaseOf T.pl hsf) τ hτ
    obtain ⟨hst, -, x, -, hgrad⟩ := hro τ hτ k hk
    rw [hst]
    exact ⟨x, ringDesignOutput_of_tower_loc_aux _ _ _ (hsuppGam τ hτ) x
        (half_pos ((SolutionConstruction.staircaseOf T.pl hsf).A_pos k)) hgrad,
      hgrad⟩
  · intro τ hτ
    beta_reduce
    obtain ⟨k, hk⟩ := vel_bounded_ring_stage_aux (SolutionConstruction.staircaseOf T.pl hsf) τ hτ
    obtain ⟨hst, -, -⟩ := hro τ hτ k hk
    obtain ⟨-, htor1, htor0, -⟩ := hro2 k τ hτ hk
    rw [hst]
    exact ⟨ringDesignOutput_of_tower_tor_aux g _ htor0, ringDesignOutput_of_tower_tor_aux g _ htor1⟩
  · intro τ hτ
    beta_reduce
    obtain ⟨k, hk⟩ := vel_bounded_ring_stage_aux (SolutionConstruction.staircaseOf T.pl hsf) τ hτ
    obtain ⟨hst, hvort, -⟩ := hro τ hτ k hk
    rw [hst]
    exact hvort

end SolutionConstruction
end Ring
end EulerBlowup
