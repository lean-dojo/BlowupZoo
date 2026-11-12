/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Kit.BiotSavartGlobal
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Prod

public import BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.TimeRegLayer.LayerRows
import BoussinesqBlowup.Original.Lit.PotentialTheory

/-!
# Plain time bounds of the layer fields and the stirrer

`timeReg_plain_of_struct` turns the structured rows of a layer into plain `C^k` bounds on the time
derivatives of its fields. It uses that time derivatives commute with the Biot-Savart law for
compactly supported smooth families (`timeReg_plain_of_struct_aux_dtBS`) and that a switched field
has zero time derivatives up to its switch-on time. `timeReg_zero_control` bounds the stirrer angle
and its derivative before `Tstar`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace SolutionConstruction
open Layer Tower
variable {κ : ℝ} {Pr : Profiles}
open Reg

/-- Time derivatives commute with the Biot–Savart law for compactly supported smooth families. -/
private theorem timeReg_plain_of_struct_aux_dtBS (S : Set ℝ)
    (hS : IsOpen S)
    (ζ : ℝ → R2 → ℝ) (ρ : ℝ) (hζ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ζ z.1 z.2) (S ×ˢ univ))
    (hsupp : ∀ p ∈ S, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ → ζ p x = 0) :
    ∀ j : ℕ,
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ iteratedDeriv j (fun p ↦ ζ p z.2) z.1) (S ×ˢ univ) ∧
      (∀ p ∈ S, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ → iteratedDeriv j (fun p ↦ ζ p x) p = 0) ∧
      ∀ p ∈ S, ∀ (x : R2) (i : Fin 2),
        iteratedDeriv j (fun p ↦ biotSavart (ζ p) x i) p =
          biotSavart (fun y ↦ iteratedDeriv j (fun p ↦ ζ p y) p) x i := by
  have hP := Lit.potential_theory_R2
  have hO : IsOpen (S ×ˢ (univ : Set R2)) := hS.prod isOpen_univ
  have hslice : ∀ (Z : ℝ × R2 → ℝ), ContDiffOn ℝ ∞ Z (S ×ˢ univ) → ∀ p ∈ S, ∀ y : R2,
      HasDerivAt (fun q ↦ Z (q, y)) (fderiv ℝ Z (p, y) ((1 : ℝ), (0 : R2))) p := by
    intro Z hZ p hp y
    have hd : HasFDerivAt Z (fderiv ℝ Z (p, y)) (p, y) :=
      ((hZ.differentiableOn (by simp)) (p, y) ⟨hp, mem_univ _⟩).differentiableAt
        (hO.mem_nhds ⟨hp, mem_univ _⟩)
        |>.hasFDerivAt
    have hι : HasDerivAt (fun q : ℝ ↦ ((q, y) : ℝ × R2)) ((1 : ℝ), (0 : R2)) p :=
      (hasDerivAt_id p).prodMk (hasDerivAt_const p y)
    exact hd.comp_hasDerivAt p hι
  have hxs : ∀ (Z : ℝ × R2 → ℝ), ContDiffOn ℝ ∞ Z (S ×ˢ univ) → ∀ p ∈ S,
      ContDiff ℝ ∞ (fun y : R2 ↦ Z (p, y)) := by
    intro Z hZ p hp
    rw [← contDiffOn_univ]
    exact hZ.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y _ ↦ ⟨hp, mem_univ _⟩)
  have hcs : ∀ (Z : ℝ × R2 → ℝ), (∀ p ∈ S, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ → Z (p, x) = 0) →
      ∀ p ∈ S,
      HasCompactSupport (fun y : R2 ↦ Z (p, y)) := by
    intro Z hZ p hp
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R2) ρ)
    intro y hy
    by_contra h
    exact hy (hZ p hp y h)
  intro j
  induction j with
  | zero =>
    refine ⟨by simpa only [iteratedDeriv_zero] using hζ,
        by simpa only [iteratedDeriv_zero] using hsupp,
      fun p _ x i ↦ by simp only [iteratedDeriv_zero]⟩
  | succ j ih =>
    obtain ⟨hZ, hZ0, hid⟩ := ih
    set Z : ℝ × R2 → ℝ := fun z ↦ iteratedDeriv j (fun p ↦ ζ p z.2) z.1
    have hD : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ fderiv ℝ Z z ((1 : ℝ), (0 : R2))) (S ×ˢ univ) :=
      (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : R2))).contDiff.comp_contDiffOn
        (hZ.fderiv_of_isOpen hO (by norm_cast))
    have hnext : ∀ z ∈ S ×ˢ (univ : Set R2),
        iteratedDeriv (j + 1) (fun p ↦ ζ p z.2) z.1 = fderiv ℝ Z z ((1 : ℝ), (0 : R2)) := by
      intro z hz
      rw [iteratedDeriv_succ]
      exact (hslice Z hZ z.1 hz.1 z.2).deriv
    have hZ' : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        iteratedDeriv (j + 1) (fun p ↦ ζ p z.2) z.1) (S ×ˢ univ) :=
      hD.congr hnext
    have hZ0' : ∀ p ∈ S, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ →
        iteratedDeriv (j + 1) (fun p ↦ ζ p x) p = 0 := by
      intro p hp x hx
      rw [iteratedDeriv_succ]
      have hev : (iteratedDeriv j fun p ↦ ζ p x) =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := by
        filter_upwards [hS.mem_nhds hp] with q hq
        exact hZ0 q hq x hx
      rw [hev.deriv_eq, deriv_const]
    refine ⟨hZ', hZ0', fun p hp x i ↦ ?_⟩
    rw [iteratedDeriv_succ]
    have hev : (iteratedDeriv j fun p ↦ biotSavart (ζ p) x i) =ᶠ[𝓝 p]
        fun q ↦ biotSavart (fun y ↦ Z (q, y)) x i := by
      filter_upwards [hS.mem_nhds hp] with q hq
      exact hid q hq x i
    rw [hev.deriv_eq]
    obtain ⟨hK, -⟩ := Kit.biotSavart_cnorm_global_aux_kernel i
    set g : ℝ → R2 → ℝ := fun q y ↦ Z (q, y)
    have hconv : ∀ q ∈ S, biotSavart (fun y ↦ Z (q, y)) x i =
        MeasureTheory.convolution (fun z ↦ Kker z i) (g q)
          (ContinuousLinearMap.mul ℝ ℝ) volume x := by
      intro q hq
      have := Kit.biotSavart_cnorm_global_aux_repr hP (g q) (hxs Z hZ q hq)
          (hcs Z (fun p hp x hx ↦ hZ0 p hp x hx) q hq) i
      exact congrFun this x
    have hev2 : (fun q ↦ biotSavart (fun y ↦ Z (q, y)) x i) =ᶠ[𝓝 p]
        fun q ↦ MeasureTheory.convolution (fun z ↦ Kker z i) (g q)
          (ContinuousLinearMap.mul ℝ ℝ) volume x := by
      filter_upwards [hS.mem_nhds hp] with q hq
      exact hconv q hq
    rw [hev2.deriv_eq]
    have hgu : ContDiffOn ℝ 1 (↿g) (S ×ˢ univ) := hZ.of_le (by exact_mod_cast le_top)
    have hgs : ∀ q, ∀ y, q ∈ S → y ∉ Metric.closedBall (0 : R2) ρ → g q y = 0 :=
      fun q y hq hy ↦ hZ0 q hq y hy
    have hF := hasFDerivAt_convolution_right_with_param (ContinuousLinearMap.mul ℝ ℝ) hS
      (isCompact_closedBall (0 : R2) ρ) hgs hK hgu (p, x) hp
    have hι : HasDerivAt (fun q : ℝ ↦ ((q, x) : ℝ × R2)) ((1 : ℝ), (0 : R2)) p :=
      (hasDerivAt_id p).prodMk (hasDerivAt_const p x)
    have h0 := hF.comp_hasDerivAt p hι
    have hcomp : HasDerivAt
        (fun q : ℝ ↦ MeasureTheory.convolution (fun z ↦ Kker z i) (g q)
          (ContinuousLinearMap.mul ℝ ℝ) volume x)
        ((MeasureTheory.convolution (fun z ↦ Kker z i) (fun y ↦ fderiv ℝ (↿g) (p, y))
          ((ContinuousLinearMap.mul ℝ ℝ).precompR (ℝ × R2)) volume x) ((1 : ℝ), (0 : R2))) p := h0
    rw [hcomp.deriv]
    have hg'c : HasCompactSupport (fun y : R2 ↦ fderiv ℝ (↿g) (p, y)) := by
      apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R2) ρ)
      intro y hy
      by_contra h
      apply hy
      refine (hasFDerivAt_zero_of_eventually_const (0 : ℝ) ?_).fderiv
      have M2 : (Metric.closedBall (0 : R2) ρ)ᶜ ∈ 𝓝 y :=
        Metric.isClosed_closedBall.isOpen_compl.mem_nhds h
      have M1 : S ∈ 𝓝 p := hS.mem_nhds hp
      rw [nhds_prod_eq]
      filter_upwards [Filter.prod_mem_prod M1 M2] with q hq
      exact hgs q.1 q.2 hq.1 hq.2
    have hg'cont : Continuous (fun y : R2 ↦ fderiv ℝ (↿g) (p, y)) :=
      ((hgu.continuousOn_fderiv_of_isOpen hO le_rfl).comp_continuous
        (Continuous.prodMk_right p) (fun y ↦ ⟨hp, mem_univ _⟩))
    have happly : (MeasureTheory.convolution (fun z ↦ Kker z i) (fun y ↦ fderiv ℝ (↿g) (p, y))
          ((ContinuousLinearMap.mul ℝ ℝ).precompR (ℝ × R2)) volume x) ((1 : ℝ), (0 : R2)) =
        MeasureTheory.convolution (fun z ↦ Kker z i) (fun y ↦
          fderiv ℝ (↿g) (p, y) ((1 : ℝ), (0 : R2)))
          (ContinuousLinearMap.mul ℝ ℝ) volume x :=
      convolution_precompR_apply (L := ContinuousLinearMap.mul ℝ ℝ)
        (E'' := ℝ × R2) hK hg'c hg'cont x ((1 : ℝ), (0 : R2))
    rw [happly]
    have hdir : (fun y : R2 ↦ fderiv ℝ (↿g) (p, y) ((1 : ℝ), (0 : R2))) =
        fun y ↦ iteratedDeriv (j + 1) (fun q ↦ ζ q y) p := by
      funext y
      exact (hnext (p, y) ⟨hp, mem_univ _⟩).symm
    rw [hdir]
    have hsm' : ContDiff ℝ ∞ (fun y ↦ iteratedDeriv (j + 1) (fun q ↦ ζ q y) p) :=
      hxs (fun z : ℝ × R2 ↦ iteratedDeriv (j + 1) (fun q ↦ ζ q z.2) z.1) hZ' p hp
    have hcs' : HasCompactSupport (fun y ↦ iteratedDeriv (j + 1) (fun q ↦ ζ q y) p) :=
      hcs (fun z : ℝ × R2 ↦ iteratedDeriv (j + 1) (fun q ↦ ζ q z.2) z.1)
        (fun p hp x hx ↦ hZ0' p hp x hx) p hp
    have hrepr := Kit.biotSavart_cnorm_global_aux_repr hP (fun y ↦
        iteratedDeriv (j + 1) (fun q ↦ ζ q y) p)
      hsm' hcs' i
    exact (congrFun hrepr x).symm

/-- Before the switch-on time a switched field has zero time derivatives. -/
theorem timeReg_plain_of_struct_aux_below (G : ℝ → R2 → ℝ) (a t : ℝ) (hta : t < a)
    (j : ℕ) (y : R2) :
    iteratedDerivWithin j (fun τ ↦ if a ≤ τ then G τ y else 0) (Ici 0) t = 0 := by
  have hev : (fun τ ↦ if a ≤ τ then G τ y else 0) =ᶠ[𝓝[Ici 0] t] fun _ ↦ (0 : ℝ) := by
    apply mem_nhdsWithin_of_mem_nhds
    filter_upwards [Iio_mem_nhds hta] with τ hτ
    exact ite_eq_right (not_le.2 hτ)
  have h0 : (fun τ ↦ if a ≤ τ then G τ y else 0) t = (fun _ ↦ (0 : ℝ)) t :=
    ite_eq_right (not_le.2 hta)
  unfold iteratedDerivWithin
  rw [hev.iteratedFDerivWithin_eq h0 j, iteratedFDerivWithin_fun_zero]
  rfl

/-- At the switch-on time a smooth field that vanishes before it has zero time derivatives. -/
theorem timeReg_plain_of_struct_aux_at (f : ℝ → ℝ) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (hf : ContDiffOn ℝ ∞ f (Iic b)) (hzero : ∀ τ < a, f τ = 0) (j : ℕ) :
    iteratedDerivWithin j f (Ici 0) a = 0 := by
  have hca : ContDiffAt ℝ ∞ f a := hf.contDiffAt (Iic_mem_nhds hab)
  have hcaj : ContDiffAt ℝ (j : ℕ∞) f a := hca.of_le (by exact_mod_cast le_top)
  have h1 : iteratedDerivWithin j f (Ici 0) a = iteratedDeriv j f a := by
    unfold iteratedDerivWithin iteratedDeriv
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Ici 0) hcaj (mem_Ici.2 ha)]
  have h2 : iteratedDerivWithin j f (Iic a) a = iteratedDeriv j f a := by
    unfold iteratedDerivWithin iteratedDeriv
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Iic a) hcaj (mem_Iic.2 le_rfl)]
  have hfa : f a = 0 := by
    have hcont : ContinuousAt f a := hca.continuousAt
    have t1 : Tendsto f (𝓝[<] a) (𝓝 (f a)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
    have t2 : Tendsto f (𝓝[<] a) (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      exact (hzero τ hτ).symm
    exact tendsto_nhds_unique t1 t2
  have h3 : iteratedDerivWithin j f (Iic a) a = 0 := by
    have heq : EqOn f (fun _ ↦ (0 : ℝ)) (Iic a) := by
      intro τ hτ
      rcases eq_or_lt_of_le (mem_Iic.1 hτ) with h | h
      · rw [h]; exact hfa
      · exact hzero τ h
    rw [iteratedDerivWithin_congr heq (mem_Iic.2 le_rfl)]
    unfold iteratedDerivWithin
    rw [iteratedFDerivWithin_fun_zero]; rfl
  rw [h1, ← h2, h3]

/-- At positive times the derivatives within `[0, ∞)` are the ordinary derivatives. -/
theorem timeReg_plain_of_struct_aux_interior {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : ℝ → F) (t : ℝ) (ht : 0 < t) (j : ℕ) : iteratedDerivWithin j f (Ici 0) t =
      iteratedDeriv j f t := by
  rw [← iteratedDerivWithin_univ]
  unfold iteratedDerivWithin
  rw [iteratedFDerivWithin_congr_set]
  filter_upwards [Ioi_mem_nhds ht] with s hs
  apply propext
  show s ∈ Ici 0 ↔ s ∈ univ
  exact ⟨fun _ ↦ mem_univ _, fun _ ↦ mem_Ici.2 (le_of_lt hs)⟩

/-- The structured rows of a layer give plain `C^k` bounds on the time derivatives of its fields. -/
theorem timeReg_plain_of_struct (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (n m : ℕ) (hm : 1 ≤ m) (L Ls : ℝ)
    (hrows : LayerTimeRows Cg T n m L Ls) :
    ∀ j' ≤ n, ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ico 0 T.Tstar,
      Analysis.cnorm k (Designed.dtj j' (fun τ y ↦ if T.tIn m ≤ τ then T.θL m τ y else 0) t) ≤
        ENNReal.ofReal C ∧
      Analysis.cnorm k (Designed.dtj j' (fun τ y ↦ if T.tIn m ≤ τ then T.omL m τ y else 0) t) ≤
        ENNReal.ofReal C ∧
      ∀ i : Fin 2,
        Analysis.cnorm k (Designed.dtj j' (fun τ y ↦ if T.tIn m ≤ τ then T.uL m τ y i else 0) t) ≤
          ENNReal.ofReal C := by
  have hP := Lit.potential_theory_R2
  intro j' hj' k
  have hmono := theta_bounded_mono_aux NStar Cg T hT
  have htlt := bg_coeff_smooth_aux_tlt NStar Cg T hT
  obtain ⟨hbdd, -, -, -⟩ := Tstar_le NStar Cg T hT
  have ht00 : T.t 0 = 0 := (hT.state 1 le_rfl).1.t_zero
  have ha0 : 0 ≤ T.tIn m := by
    change 0 ≤ T.t (m - 1); rw [← ht00]; exact hmono (Nat.zero_le _)
  have htinm : T.tIn m < T.t m := by
    have := htlt (m - 1); rwa [show m - 1 + 1 = m by omega] at this
  set Bθ : ℝ := Cf T Cg m (j' + k) * Real.log (T.N m) ^ Cf T Cg m (j' + k) * L ^ j' *
    (T.P m).thetaPark * T.N m ^ ((j' + k : ℕ) : ℝ)
  set Bω : ℝ := Cf T Cg m (j' + k) * Real.log (T.N m) ^ Cf T Cg m (j' + k) * L ^ j' * T.nu m *
    (T.P m).thetaPark * T.N m ^ ((j' + k : ℕ) : ℝ)
  set Mω : ℝ := Cf T Cg m (j' + (k + 1)) * Real.log (T.N m) ^ Cf T Cg m (j' + (k + 1)) *
      L ^ j' * T.nu m *
    (T.P m).thetaPark * T.N m ^ ((j' + (k + 1) : ℕ) : ℝ)
  obtain ⟨r, hr⟩ := Pr.hχc.compact.isCompact.isBounded.subset_closedBall (0 : R2)
  set ρm : ℝ := max ((T.P m).gammaStar * (T.P m).ell) r
  set Rm : ℝ := |ρm| + 1
  have hRm0 : 0 < Rm := by positivity
  have hρR : ρm < Rm := by have := le_abs_self ρm; linarith
  obtain ⟨Cbs, hCbs0, hBS⟩ := Kit.biotSavart_cnorm_global hP Rm hRm0 k
  set C : ℝ := |Bθ| + |Bω| + Cbs * |Mω|
  have hC0 : 0 ≤ C := by positivity
  have hnn : 0 ≤ Cbs * |Mω| := by positivity
  have hCθ : |Bθ| ≤ C := by linarith [abs_nonneg Bω]
  have hCω : |Bω| ≤ C := by linarith [abs_nonneg Bθ]
  have hCu : Cbs * |Mω| ≤ C := by linarith [abs_nonneg Bθ, abs_nonneg Bω]
  refine ⟨C, hC0, fun t ht ↦ ?_⟩
  rcases lt_trichotomy t (T.tIn m) with hlt | heq | hgt
  · have hz : ∀ (G : ℝ → R2 → ℝ), Designed.dtj j' (fun τ y ↦ if T.tIn m ≤ τ then G τ y else 0) t =
        fun _ ↦ 0 :=
      fun G ↦ funext fun y ↦ timeReg_plain_of_struct_aux_below G (T.tIn m) t hlt j' y
    refine ⟨?_, ?_, fun i ↦ ?_⟩
    · rw [hz (fun τ y ↦ T.θL m τ y)]; exact Analysis.cnorm_zero_le k C hC0
    · rw [hz (fun τ y ↦ T.omL m τ y)]; exact Analysis.cnorm_zero_le k C hC0
    · rw [hz (fun τ y ↦ T.uL m τ y i)]; exact Analysis.cnorm_zero_le k C hC0
  · subst heq
    obtain ⟨hθ, hω, hu⟩ := bg_coeff_smooth_aux_layer_cut NStar Cg hNuni T hT m hm (m + 1)
        (by omega) (by omega)
    have hb : T.tIn m < T.t (m + 1) := htinm.trans (htlt m)
    have hsl : ∀ (F : ℝ × R2 → ℝ), ContDiffOn ℝ ∞ F (Iic (T.t (m + 1)) ×ˢ univ) → ∀ y : R2,
        ContDiffOn ℝ ∞ (fun τ ↦ F (τ, y)) (Iic (T.t (m + 1))) := fun F hF y ↦
      hF.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, mem_univ _⟩)
    have hz : ∀ (G : ℝ → R2 → ℝ),
        ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.tIn m ≤ z.1 then G z.1 z.2 else 0)
          (Iic (T.t (m + 1)) ×ˢ univ) →
        Designed.dtj j' (fun τ y ↦ if T.tIn m ≤ τ then G τ y else 0) (T.tIn m) = fun _ ↦ 0 := by
      intro G hG; funext y
      exact timeReg_plain_of_struct_aux_at _ (T.tIn m) (T.t (m + 1)) ha0 hb (hsl _ hG y)
        (fun τ hτ ↦ ite_eq_right (not_le.2 hτ)) j'
    refine ⟨?_, ?_, fun i ↦ ?_⟩
    · rw [hz (fun τ y ↦ T.θL m τ y) hθ]; exact Analysis.cnorm_zero_le k C hC0
    · rw [hz (fun τ y ↦ T.omL m τ y) hω]; exact Analysis.cnorm_zero_le k C hC0
    · rw [hz (fun τ y ↦ T.uL m τ y i) (hu i)]; exact Analysis.cnorm_zero_le k C hC0
  · have hθrow := hrows.fieldTh j' hj' k t ht hgt
    have hωrow := hrows.fieldOm j' hj' k t ht hgt
    refine ⟨hθrow.trans (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hCθ)),
      hωrow.trans (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hCω)), fun i ↦ ?_⟩
    have ht0 : 0 < t := lt_of_le_of_lt ha0 hgt
    obtain ⟨k₀, hk₀⟩ : ∃ k₀, t < T.t k₀ := by
      have := ht.2; unfold TowerData.Tstar at this; exact (lt_ciSup_iff hbdd).1 this
    set k' := max k₀ m
    have hk1 : 1 ≤ k' := le_trans hm (le_max_right _ _)
    have htk : t < T.t (k' + 1) := lt_of_lt_of_le hk₀ (hmono (by omega))
    obtain ⟨hD, hrun⟩ := hT.run k' hk1
    have hI : T.t (k' + 1) ∈ T.I (k' + 1) := ⟨le_rfl, hmono (by omega)⟩
    obtain ⟨-, -, ⟨R, hKin, _, K, _, _, -⟩, -⟩ :=
      hT.older (k' + 1) (by omega) (T.t (k' + 1)) hI m hm (by omega)
    obtain ⟨tv, hSO⟩ := hT.sizes (k' + 1) (by omega) (T.t (k' + 1)) hI m hm (by omega) R hKin
    have hreal := hrun.realised m hm (by omega) R hKin
    obtain ⟨-, hωcut, -⟩ := bg_coeff_smooth_aux_layer_cut NStar Cg hNuni T hT m hm (k' + 2)
        (by omega) (by omega)
    set S : Set ℝ := Ioo (T.tIn m) (T.t (k' + 1))
    have htS : t ∈ S := ⟨hgt, htk⟩
    set ζ : ℝ → R2 → ℝ := fun τ y ↦ if T.tIn m ≤ τ then T.omL m τ y else 0
    have hSsub : S ×ˢ (univ : Set R2) ⊆ Iic (T.t (k' + 2)) ×ˢ univ :=
      Set.prod_mono (fun τ hτ ↦ (hτ.2.le.trans (htlt (k' + 1)).le : τ ≤ T.t (k' + 2))) subset_rfl
    have hζS : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ζ z.1 z.2) (S ×ˢ univ) := hωcut.mono hSsub
    have hζω : ∀ τ ∈ S, ζ τ = omegaLayer Pr (T.P m) R (T.N (m - 1)) τ := by grind
    have hsuppS : ∀ p ∈ S, ∀ x, x ∉ Metric.closedBall (0 : R2) ρm → ζ p x = 0 := by
      intro p hp x hx
      rw [hζω p hp]
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have h := hSO.supp_om p ⟨hp.1.le, hp.2.le⟩ hmem
      apply hx
      rcases h with h | h
      · exact Metric.closedBall_subset_closedBall (le_max_left _ _) h
      · exact Metric.closedBall_subset_closedBall (le_max_right _ _) (hr h)
    obtain ⟨hZsm, hZ0, hid⟩ := timeReg_plain_of_struct_aux_dtBS S isOpen_Ioo ζ ρm hζS hsuppS j'
    have hζt : Designed.dtj j' ζ t = fun y ↦ iteratedDeriv j' (fun p ↦ ζ p y) t :=
      funext fun y ↦ timeReg_plain_of_struct_aux_interior _ t ht0 j'
    have hut : Designed.dtj j' (fun τ y ↦ if T.tIn m ≤ τ then T.uL m τ y i else 0) t =
        fun x ↦ biotSavart (Designed.dtj j' ζ t) x i := by
      funext x
      change iteratedDerivWithin j' (fun τ ↦ if T.tIn m ≤ τ then T.uL m τ x i else 0) (Ici 0) t = _
      rw [timeReg_plain_of_struct_aux_interior _ t ht0 j', hζt]
      have hev : (fun τ ↦ if T.tIn m ≤ τ then T.uL m τ x i else 0) =ᶠ[𝓝 t] fun τ ↦
          biotSavart (ζ τ) x i := by
        filter_upwards [Ioo_mem_nhds hgt htk] with τ hτ
        rw [ite_eq_left hτ.1.le, (hreal τ ⟨hτ.1.le, hτ.2.le⟩ x).2.2, hζω τ hτ]
        rfl
      rw [hev.iteratedDeriv_eq]
      exact hid t htS x i
    have hsm : ContDiff ℝ ∞ (fun y ↦ iteratedDeriv j' (fun p ↦ ζ p y) t) := by
      rw [← contDiffOn_univ]
      exact hZsm.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y _ ↦ ⟨htS, mem_univ _⟩)
    have hsub : Function.support (fun y ↦ iteratedDeriv j' (fun p ↦ ζ p y) t) ⊆
        Metric.closedBall (0 : R2) ρm := by
      intro y hy; by_contra h; exact hy (hZ0 t htS y h)
    have hcs : HasCompactSupport (fun y ↦ iteratedDeriv j' (fun p ↦ ζ p y) t) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R2) ρm) hsub
    have hts : tsupport (fun y ↦ iteratedDeriv j' (fun p ↦ ζ p y) t) ⊆ Metric.ball (0 : R2) Rm :=
      (closure_minimal hsub Metric.isClosed_closedBall).trans (Metric.closedBall_subset_ball hρR)
    have hssi : IsSmoothSupportedIn (Metric.ball (0 : R2) Rm) (Designed.dtj j' ζ t) := by
      rw [hζt]; exact ⟨hsm, hcs, hts⟩
    have hMrow : Analysis.cnorm (k + 1) (Designed.dtj j' ζ t) ≤ ENNReal.ofReal |Mω| :=
      (hrows.fieldOm j' hj' (k + 1) t ht hgt).trans (ENNReal.ofReal_le_ofReal (le_abs_self _))
    have hb := hBS _ hssi |Mω| (abs_nonneg _) hMrow i
    rw [hut]
    exact hb.trans (ENNReal.ofReal_le_ofReal hCu)

/-- Every time before `Tstar` lies before some parking time. -/
private theorem timeReg_zero_control_aux_stage (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T)
    (t : ℝ) (ht : t < T.Tstar) : ∃ k, 1 ≤ k ∧ t < T.t k := by
  obtain ⟨hbdd, -, _, -⟩ := Tstar_le NStar Cg T hT
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, t < T.t k₀ := by
    unfold TowerData.Tstar at ht; exact (lt_ciSup_iff hbdd).1 ht
  rcases Nat.eq_zero_or_pos k₀ with h0 | hpos
  · subst h0
    refine ⟨1, le_rfl, hk₀.trans ?_⟩
    exact (theta_bounded_red_aux NStar Cg T hT 1 le_rfl).t_mono (show 0 ≤ 1 by omega)
        (show 1 ≤ 1 by omega)
      zero_lt_one
  · exact ⟨k₀, hpos, hk₀⟩

/-- The stirrer angle and its derivative are bounded before `Tstar`. -/
theorem timeReg_zero_control (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) :
    ∀ j' ≤ 1, ∃ ψbar : ℝ, ∀ t ∈ Ico 0 T.Tstar, |iteratedDerivWithin j' T.ψ (Ici 0) t| ≤ ψbar := by
  intro j hj
  rcases Nat.lt_or_ge j 1 with h0 | h1
  · obtain rfl : j = 0 := by omega
    refine ⟨T.Tstar, fun t ht ↦ ?_⟩
    rw [iteratedDerivWithin_zero]
    obtain ⟨k, hk, htk⟩ := timeReg_zero_control_aux_stage NStar Cg T hT t ht.2
    have hred := theta_bounded_red_aux NStar Cg T hT k hk
    have hdiff : DifferentiableOn ℝ T.ψ (Icc 0 (T.t k)) :=
      hred.S9_smooth.differentiableOn (by simp)
    have hmvt := Convex.norm_image_sub_le_of_norm_derivWithin_le (𝕜 := ℝ) hdiff
      (fun x hx ↦ by simpa [Real.norm_eq_abs] using hred.S9_vel x hx) (convex_Icc 0 (T.t k))
      (left_mem_Icc.2 (ht.1.trans htk.le)) ⟨ht.1, htk.le⟩
    rw [hred.S9_rest.1, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, one_mul,
      abs_of_nonneg ht.1] at hmvt
    exact hmvt.trans ht.2.le
  · obtain rfl : j = 1 := by omega
    refine ⟨1, fun t ht ↦ ?_⟩
    rw [iteratedDerivWithin_one]
    obtain ⟨k, hk, htk⟩ := timeReg_zero_control_aux_stage NStar Cg T hT t ht.2
    have hred := theta_bounded_red_aux NStar Cg T hT k hk
    have hv := hred.S9_vel t ⟨ht.1, htk.le⟩
    rwa [← Set.Ici_inter_Iic, derivWithin_inter (Iic_mem_nhds htk)] at hv

end SolutionConstruction
end BoussinesqBlowup
