/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Kit.Bootstrap
import BoussinesqBlowup.Original.Kit.ParamConvolution
import BoussinesqBlowup.Original.Layer.Iteration.ExactEquation
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique

public import BoussinesqBlowup.Original.Layer.LayerSup.FlatStart

/-!
# Smooth start of a layer

The temperature, vorticity and velocity of a layer extended by zero before `t_in` are smooth in
space and time (`layer_cut_smooth`), because every piece vanishes to infinite order in time at
`t_in`. Together with the sup bound `|thetaLayer| ≤ 3 θ_park`, these are the two facts about one
layer that the tower uses besides Proposition 4.9. `layer_uniform_exports` packages both above one
threshold, and `NthrUniform` with `nthrUniform_spec` fixes that threshold by choice for the tower.
The sup bound `layer_sup_bound` and the flat start `pieces_flat_at_tIn` are in
`BoussinesqBlowup.Layer.LayerSup.FlatStart`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup
namespace Layer

/-- A product `f g` of jointly smooth functions on `[a, b] × ℝ²` whose first factor has all
derivatives zero at `t = a` has all derivatives zero at `t = a`. -/
private theorem layer_cut_smooth_aux_Jmul (a b : ℝ) (hab : a < b) (f g : ℝ × R2 → ℝ)
    (hf : ContDiffOn ℝ ∞ f (Icc a b ×ˢ univ)) (hg : ContDiffOn ℝ ∞ g (Icc a b ×ˢ univ))
    (hjf : ∀ (k : ℕ) (x : R2), iteratedFDerivWithin ℝ k f (Icc a b ×ˢ univ) (a, x) = 0) :
    ∀ (k : ℕ) (x : R2), iteratedFDerivWithin ℝ k (fun z ↦ f z * g z) (Icc a b ×ˢ univ)
      (a, x) = 0 := by
  intro k x
  have hU : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set R2)) :=
    (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hx : ((a, x) : ℝ × R2) ∈ Icc a b ×ˢ (univ : Set R2) := ⟨⟨le_rfl, hab.le⟩, mem_univ _⟩
  have hk : (k : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := by exact_mod_cast le_top
  have h := norm_iteratedFDerivWithin_mul_le (N := ((⊤ : ℕ∞) : ℕ∞ω)) hf hg hU hx (n := k) hk
  have h0 : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
      ‖iteratedFDerivWithin ℝ i f (Icc a b ×ˢ univ) (a, x)‖ *
        ‖iteratedFDerivWithin ℝ (k - i) g (Icc a b ×ˢ univ) (a, x)‖ = 0 :=
    Finset.sum_eq_zero (fun i _ ↦ by rw [hjf i x, norm_zero, mul_zero, zero_mul])
  exact norm_le_zero_iff.1 (h.trans h0.le)

/-- A finite sum of jointly smooth functions with all derivatives zero at `t = a` is jointly smooth
with all derivatives zero at `t = a`. -/
private theorem layer_cut_smooth_aux_Jsum {ι : Type*} (a b : ℝ) (hab : a < b) (u : Finset ι)
    (F : ι → ℝ × R2 → ℝ)
    (hF : ∀ j ∈ u, ContDiffOn ℝ ∞ (F j) (Icc a b ×ˢ univ))
    (hj : ∀ j ∈ u, ∀ (k : ℕ) (x : R2),
      iteratedFDerivWithin ℝ k (F j) (Icc a b ×ˢ univ) (a, x) = 0) :
    ContDiffOn ℝ ∞ (fun z ↦ ∑ j ∈ u, F j z) (Icc a b ×ˢ univ) ∧
    ∀ (k : ℕ) (x : R2), iteratedFDerivWithin ℝ k (fun z ↦ ∑ j ∈ u, F j z) (Icc a b ×ˢ univ)
      (a, x) = 0 := by
  have hU : UniqueDiffOn ℝ (Icc a b ×ˢ (univ : Set R2)) :=
    (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  refine ⟨ContDiffOn.sum hF, fun k x ↦ ?_⟩
  have hx : ((a, x) : ℝ × R2) ∈ Icc a b ×ˢ (univ : Set R2) := ⟨⟨le_rfl, hab.le⟩, mem_univ _⟩
  have hfun : (fun z ↦ ∑ j ∈ u, F j z) = ∑ j ∈ u, F j := by
    funext z; simp [Finset.sum_apply]
  rw [hfun, iteratedFDerivWithin_sum_apply hU hx (fun j hju ↦
      ((hF j hju) (a, x) hx).of_le (by exact_mod_cast le_top))]
  exact Finset.sum_eq_zero (fun j hju ↦ hj j hju k x)

/-- A function jointly smooth on `[a, b] × ℝ²` with all derivatives zero at `t = a`, extended by
zero for `t < a`, is smooth on `(-∞, b] × ℝ²`. -/
theorem layer_cut_smooth_aux_ext (a b : ℝ) (hab : a < b) (F : ℝ × R2 → ℝ)
    (hF : ContDiffOn ℝ ∞ F (Icc a b ×ˢ univ))
    (hjet : ∀ (k : ℕ) (x : R2), iteratedFDerivWithin ℝ k F (Icc a b ×ˢ univ) (a, x) = 0) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if a ≤ z.1 then F z else 0) (Iic b ×ˢ univ) := by
  have hFa : ∀ x : R2, F (a, x) = 0 := by
    intro x
    have h :=
      congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ ℝ × R2) ℝ ↦ M Fin.elim0)
          (hjet 0 x)
    simpa only [iteratedFDerivWithin_zero_apply, zero_apply] using h
  have heq1 : EqOn (fun z : ℝ × R2 ↦ if a ≤ z.1 then F z else 0) (fun _ ↦ (0 : ℝ))
      (Iic a ×ˢ univ) := by
    rintro ⟨t, x⟩ ⟨ht, -⟩
    replace ht : t ≤ a := ht
    rcases eq_or_lt_of_le ht with h | h
    · subst h; simp [hFa x]
    · simp [not_le.2 h]
  have heq2 : EqOn (fun z : ℝ × R2 ↦ if a ≤ z.1 then F z else 0) F (Icc a b ×ˢ univ) := by
    rintro ⟨t, x⟩ ⟨ht, -⟩
    simp [ht.1]
  refine Kit.contDiffOn_of_matching_jets a b hab _ (contDiffOn_const.congr heq1) (hF.congr heq2) ?_
  intro k x
  have hx1 : ((a, x) : ℝ × R2) ∈ Iic a ×ˢ (univ : Set R2) := ⟨mem_Iic.2 le_rfl, mem_univ _⟩
  have hx2 : ((a, x) : ℝ × R2) ∈ Icc a b ×ˢ (univ : Set R2) := ⟨⟨le_rfl, hab.le⟩, mem_univ _⟩
  rw [iteratedFDerivWithin_congr heq1 hx1, iteratedFDerivWithin_congr heq2 hx2,
      iteratedFDerivWithin_fun_zero,
    hjet k x]
  rfl

/-- A function vanishing for `t < c` and jointly smooth on `[a, b] × ℝ²` with `a < c` is smooth on
`(-∞, b] × ℝ²`. -/
theorem layer_cut_smooth_aux_two (a c b : ℝ) (hac : a < c) (G : ℝ × R2 → ℝ)
    (hG0 : ∀ z : ℝ × R2, z.1 < c → G z = 0) (hG : ContDiffOn ℝ ∞ G (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ ∞ G (Iic b ×ˢ univ) := by
  rintro ⟨t, x⟩ ⟨ht, -⟩
  replace ht : t ≤ b := ht
  by_cases hlt : t < c
  · have hopen : IsOpen (Iio c ×ˢ (univ : Set R2)) := isOpen_Iio.prod isOpen_univ
    have hnhds : Iio c ×ˢ (univ : Set R2) ∈ 𝓝 ((t, x) : ℝ × R2) := hopen.mem_nhds ⟨hlt, mem_univ _⟩
    have hev : G =ᶠ[𝓝[Iic b ×ˢ univ] (t, x)] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (mem_nhdsWithin_of_mem_nhds hnhds) (fun z hz ↦
        hG0 z (mem_Iio.1 hz.1))
    exact (contDiffWithinAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev (hG0 (t, x) hlt)
  · push Not at hlt
    have hat : a < t := hac.trans_le hlt
    have hmem : ((t, x) : ℝ × R2) ∈ Icc a b ×ˢ (univ : Set R2) := ⟨⟨hat.le, ht⟩, mem_univ _⟩
    apply (hG (t, x) hmem).mono_of_mem_nhdsWithin
    rw [mem_nhdsWithin]
    exact ⟨Ioi a ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨hat, mem_univ _⟩,
      fun z hz ↦ ⟨⟨le_of_lt (mem_Ioi.1 hz.1.1), mem_Iic.1 hz.2.1⟩, mem_univ _⟩⟩

/-- Above a threshold, every coefficient of every piece `j ≤ M` is jointly smooth on the stage and
has all derivatives zero at `t = t_in`. -/
private theorem layer_cut_smooth_aux_env (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K →
      ∀ j ∈ Finset.range (p.M + 1), ∀ (l : ℕ) (q : Fin 2),
        (ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (piece Pr p R Nprev j).th.g l q z.1 z.2)
          (Icc B.tIn B.τ ×ˢ univ) ∧
          ∀ (k : ℕ) (x : R2), iteratedFDerivWithin ℝ k (fun z : ℝ × R2 ↦
            (piece Pr p R Nprev j).th.g l q z.1 z.2)
            (Icc B.tIn B.τ ×ˢ univ) (B.tIn, x) = 0) ∧
        (ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (piece Pr p R Nprev j).om.g l q z.1 z.2)
          (Icc B.tIn B.τ ×ˢ univ) ∧
          ∀ (k : ℕ) (x : R2), iteratedFDerivWithin ℝ k (fun z : ℝ × R2 ↦
            (piece Pr p R Nprev j).om.g l q z.1 z.2)
            (Icc B.tIn B.τ ×ˢ univ) (B.tIn, x) = 0) := by
  obtain ⟨N1, h1⟩ := piece_jointSmooth Pr β Cg
  obtain ⟨N2, h2⟩ := pieces_flat_at_tIn Pr β Cg
  refine ⟨max N1 N2, fun p hpβ hpN κ B R K Nprev hG hH j hj l q ↦ ?_⟩
  have hN1 : N1 ≤ p.N := (le_max_left _ _).trans hpN
  have hN2 : N2 ≤ p.N := (le_max_right _ _).trans hpN
  have hwf := hH.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hflat := h2 p hpβ hN2 R K Nprev hG hH
  have hsm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (piece Pr p R Nprev j).th.g l q z.1 z.2)
      (Icc B.tIn B.τ ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (piece Pr p R Nprev j).om.g l q z.1 z.2)
        (Icc B.tIn B.τ ×ˢ univ) := by
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0
      rw [(piece_succ Pr p R Nprev).1]
      exact ⟨contDiffOn_const, contDiffOn_const⟩
    · have h := h1 p hpβ hN1 R K Nprev hG hH j hj0 l q
      exact ⟨h.1, h.2.1⟩
  have hjet : ∀ (g : ℝ → R2 → ℝ),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ g z.1 z.2) (Icc B.tIn B.τ ×ˢ univ) →
      (∀ n m : ℕ, ∃ C : ℝ, ∀ t ∈ Icc B.tIn B.τ, Analysis.cnorm m (g t) ≤
        ENNReal.ofReal (C * (t - B.tIn) ^ n)) →
      ∀ (k : ℕ) (x : R2), iteratedFDerivWithin ℝ k (fun z : ℝ × R2 ↦ g z.1 z.2)
        (Icc B.tIn B.τ ×ˢ univ) (B.tIn, x) = 0 := by
    intro g hg hcn
    apply Kit.iteratedFDerivWithin_eq_zero_of_flat B.tIn B.τ hab (fun z ↦ g z.1 z.2) hg
    intro w n x
    obtain ⟨C, hC⟩ := hcn n w.length
    refine ⟨|C|, 1, one_pos, fun t ht _ ↦ ?_⟩
    have h0 : 0 ≤ (t - B.tIn) ^ n := pow_nonneg (by linarith [ht.1]) n
    have hle : Analysis.cnorm w.length (g t) ≤ ENNReal.ofReal (|C| * (t - B.tIn) ^ n) :=
      (hC t ht).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self C) h0))
    exact Analysis.abs_iterPartial_le_of_cnorm_le (by positivity) hle w le_rfl x
  refine ⟨⟨hsm.1, hjet _ hsm.1 fun n m ↦ ?_⟩, ⟨hsm.2, hjet _ hsm.2 fun n m ↦ ?_⟩⟩
  · obtain ⟨C, hC⟩ := hflat n m
    exact ⟨C, fun t ht ↦ (hC j hj l q t ht).1⟩
  · obtain ⟨C, hC⟩ := hflat n m
    exact ⟨C, fun t ht ↦ (hC j hj l q t ht).2⟩

/-- Above a threshold, the temperature `thetaLayer` and the vorticity pieces `omegaPieces` of a
layer are jointly smooth on the stage with all derivatives zero at `t = t_in`. -/
theorem layer_cut_smooth_aux_real (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K →
      (ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ thetaLayer Pr p R Nprev z.1 z.2) (Icc B.tIn B.τ ×ˢ univ) ∧
        ∀ (k : ℕ) (x : R2), iteratedFDerivWithin ℝ k (fun z : ℝ × R2 ↦
          thetaLayer Pr p R Nprev z.1 z.2)
          (Icc B.tIn B.τ ×ˢ univ) (B.tIn, x) = 0) ∧
      (ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ omegaPieces Pr p R Nprev z.1 z.2) (Icc B.tIn B.τ ×ˢ univ) ∧
        ∀ (k : ℕ) (x : R2), iteratedFDerivWithin ℝ k (fun z : ℝ × R2 ↦
          omegaPieces Pr p R Nprev z.1 z.2)
          (Icc B.tIn B.τ ×ˢ univ) (B.tIn, x) = 0) := by
  obtain ⟨N0, h0⟩ := layer_cut_smooth_aux_env Pr β Cg
  refine ⟨N0, fun p hpβ hpN κ B R K Nprev hG hH ↦ ?_⟩
  have henv := h0 p hpβ hpN R K Nprev hG hH
  have hwf := hH.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hX : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ R.X z.1 z.2) (Icc B.tIn B.τ ×ˢ univ) :=
    piece_jointSmooth_auxX R hwf
  have hph : ∀ (l : ℕ) (q : Fin 2),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Pres2.phase R.X p.N l q z.1 z.2)
        (Icc B.tIn B.τ ×ˢ univ) := by
    intro l q
    unfold Pres2.phase
    exact (contDiffOn_const.mul hX).add contDiffOn_const
  have hterm : ∀ j ∈ Finset.range (p.M + 1), ∀ (l : ℕ) (q : Fin 2),
      (ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (piece Pr p R Nprev j).th.g l q z.1 z.2 *
          Real.sin (Pres2.phase R.X p.N l q z.1 z.2)) (Icc B.tIn B.τ ×ˢ univ) ∧
        ∀ (k : ℕ) (x : R2), iteratedFDerivWithin ℝ k (fun z : ℝ × R2 ↦
          (piece Pr p R Nprev j).th.g l q z.1 z.2 *
          Real.sin (Pres2.phase R.X p.N l q z.1 z.2)) (Icc B.tIn B.τ ×ˢ univ) (B.tIn, x) = 0) ∧
      (ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (piece Pr p R Nprev j).om.g l q z.1 z.2 *
          Real.cos (Pres2.phase R.X p.N l q z.1 z.2)) (Icc B.tIn B.τ ×ˢ univ) ∧
        ∀ (k : ℕ) (x : R2), iteratedFDerivWithin ℝ k (fun z : ℝ × R2 ↦
          (piece Pr p R Nprev j).om.g l q z.1 z.2 *
          Real.cos (Pres2.phase R.X p.N l q z.1 z.2)) (Icc B.tIn B.τ ×ˢ univ) (B.tIn, x) = 0) := by
    intro j hj l q
    obtain ⟨⟨hgs, hgj⟩, ⟨hos, hoj⟩⟩ := henv j hj l q
    have hs : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Real.sin (Pres2.phase R.X p.N l q z.1 z.2))
        (Icc B.tIn B.τ ×ˢ univ) := Real.contDiff_sin.comp_contDiffOn (hph l q)
    have hc : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Real.cos (Pres2.phase R.X p.N l q z.1 z.2))
        (Icc B.tIn B.τ ×ˢ univ) := Real.contDiff_cos.comp_contDiffOn (hph l q)
    exact ⟨⟨hgs.mul hs, layer_cut_smooth_aux_Jmul _ _ hab _ _ hgs hs hgj⟩,
      ⟨hos.mul hc, layer_cut_smooth_aux_Jmul _ _ hab _ _ hos hc hoj⟩⟩
  have hθq : ∀ j ∈ Finset.range (p.M + 1), ∀ (l : ℕ),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ∑ q : Fin 2, (piece Pr p R Nprev j).th.g l q z.1 z.2 *
          Real.sin (Pres2.phase R.X p.N l q z.1 z.2)) (Icc B.tIn B.τ ×ˢ univ) ∧
        ∀ (k : ℕ) (x : R2), iteratedFDerivWithin ℝ k (fun z : ℝ × R2 ↦ ∑ q : Fin 2,
          (piece Pr p R Nprev j).th.g l q z.1 z.2 * Real.sin (Pres2.phase R.X p.N l q z.1 z.2))
            (Icc B.tIn B.τ ×ˢ univ) (B.tIn, x) = 0 :=
    fun j hj l ↦ layer_cut_smooth_aux_Jsum B.tIn B.τ hab Finset.univ
      (fun q z ↦ (piece Pr p R Nprev j).th.g l q z.1 z.2 *
        Real.sin (Pres2.phase R.X p.N l q z.1 z.2))
      (fun q _ ↦ (hterm j hj l q).1.1) (fun q _ ↦ (hterm j hj l q).1.2)
  have hωq : ∀ j ∈ Finset.range (p.M + 1), ∀ (l : ℕ),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ∑ q : Fin 2, (piece Pr p R Nprev j).om.g l q z.1 z.2 *
          Real.cos (Pres2.phase R.X p.N l q z.1 z.2)) (Icc B.tIn B.τ ×ˢ univ) ∧
        ∀ (k : ℕ) (x : R2), iteratedFDerivWithin ℝ k (fun z : ℝ × R2 ↦ ∑ q : Fin 2,
          (piece Pr p R Nprev j).om.g l q z.1 z.2 * Real.cos (Pres2.phase R.X p.N l q z.1 z.2))
            (Icc B.tIn B.τ ×ˢ univ) (B.tIn, x) = 0 :=
    fun j hj l ↦ layer_cut_smooth_aux_Jsum B.tIn B.τ hab Finset.univ
      (fun q z ↦ (piece Pr p R Nprev j).om.g l q z.1 z.2 *
        Real.cos (Pres2.phase R.X p.N l q z.1 z.2))
      (fun q _ ↦ (hterm j hj l q).2.1) (fun q _ ↦ (hterm j hj l q).2.2)
  have hθl : ∀ j ∈ Finset.range (p.M + 1),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Pres2.realTh R.X p.N (piece Pr p R Nprev j) z.1 z.2)
        (Icc B.tIn B.τ ×ˢ univ) ∧
        ∀ (k : ℕ) (x : R2), iteratedFDerivWithin ℝ k
          (fun z : ℝ × R2 ↦ Pres2.realTh R.X p.N (piece Pr p R Nprev j) z.1 z.2)
            (Icc B.tIn B.τ ×ˢ univ) (B.tIn, x) = 0 :=
    fun j hj ↦ layer_cut_smooth_aux_Jsum B.tIn B.τ hab
      (Finset.range ((piece Pr p R Nprev j).th.L + 1))
      (fun l z ↦ ∑ q : Fin 2, (piece Pr p R Nprev j).th.g l q z.1 z.2 *
        Real.sin (Pres2.phase R.X p.N l q z.1 z.2))
      (fun l _ ↦ (hθq j hj l).1) (fun l _ ↦ (hθq j hj l).2)
  have hωl : ∀ j ∈ Finset.range (p.M + 1),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Pres2.realOm R.X p.N (piece Pr p R Nprev j) z.1 z.2)
        (Icc B.tIn B.τ ×ˢ univ) ∧
        ∀ (k : ℕ) (x : R2), iteratedFDerivWithin ℝ k
          (fun z : ℝ × R2 ↦ Pres2.realOm R.X p.N (piece Pr p R Nprev j) z.1 z.2)
            (Icc B.tIn B.τ ×ˢ univ) (B.tIn, x) = 0 :=
    fun j hj ↦ layer_cut_smooth_aux_Jsum B.tIn B.τ hab
      (Finset.range ((piece Pr p R Nprev j).om.L + 1))
      (fun l z ↦ ∑ q : Fin 2, (piece Pr p R Nprev j).om.g l q z.1 z.2 *
        Real.cos (Pres2.phase R.X p.N l q z.1 z.2))
      (fun l _ ↦ (hωq j hj l).1) (fun l _ ↦ (hωq j hj l).2)
  exact ⟨layer_cut_smooth_aux_Jsum B.tIn B.τ hab (Finset.range (p.M + 1))
      (fun j z ↦ Pres2.realTh R.X p.N (piece Pr p R Nprev j) z.1 z.2) (fun j hj ↦ (hθl j hj).1)
        (fun j hj ↦ (hθl j hj).2),
    layer_cut_smooth_aux_Jsum B.tIn B.τ hab (Finset.range (p.M + 1))
      (fun j z ↦ Pres2.realOm R.X p.N (piece Pr p R Nprev j) z.1 z.2) (fun j hj ↦ (hωl j hj).1)
        (fun j hj ↦ (hωl j hj).2)⟩

/-- Above a threshold, the temperature, vorticity and velocity of a layer, extended by zero before
`t_in`, are smooth on `(-∞, τ] × ℝ²`. A layer enters the tower smoothly. -/
theorem layer_cut_smooth (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if B.tIn ≤ z.1 then thetaLayer Pr p R Nprev z.1 z.2 else 0)
        (Iic B.τ ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if B.tIn ≤ z.1 then omegaLayer Pr p R Nprev z.1 z.2 else 0)
        (Iic B.τ ×ˢ univ) ∧
      (∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        if B.tIn ≤ z.1 then uLayer Pr p R Nprev z.1 z.2 i else 0)
        (Iic B.τ ×ˢ univ)) := by
  obtain ⟨N0, h0⟩ := layer_cut_smooth_aux_real Pr β Cg
  refine ⟨N0, fun p hpβ hpN κ B R K Nprev hG hH ↦ ?_⟩
  obtain ⟨⟨hθs, hθj⟩, ⟨hωs, hωj⟩⟩ := h0 p hpβ hpN R K Nprev hG hH
  have hwf := hH.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  set a := B.tIn - 1 with ha
  have haI : a < B.tIn := by rw [ha]; linarith
  have hab' : a < B.τ := haI.trans hab
  set ρ := p.gammaStar * p.ell
  have hsuppω : ∀ t ∈ Icc B.tIn B.τ, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ →
      omegaPieces Pr p R Nprev t x = 0 := by
    intro t ht x hx
    obtain ⟨hs, hball⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hH t ht
    have hx' : x ∉ seedSupp Pr p R t := fun h ↦ hx (Metric.ball_subset_closedBall (hball h))
    unfold omegaPieces
    apply Finset.sum_eq_zero
    intro j _
    unfold Pres2.realOm
    apply Finset.sum_eq_zero
    intro l _
    apply Finset.sum_eq_zero
    intro q _
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0
      rw [(piece_succ Pr p R Nprev).1]
      change (0 : ℝ) * _ = 0
      exact zero_mul _
    · have hsub := (hs j hj0 l q).2.1
      rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx' (hsub h)), zero_mul]
  have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      if B.tIn ≤ z.1 then thetaLayer Pr p R Nprev z.1 z.2 else 0)
      (Iic B.τ ×ˢ univ) := layer_cut_smooth_aux_ext B.tIn B.τ hab _ hθs hθj
  set Z0 : ℝ → R2 → ℝ := fun t x ↦ if B.tIn ≤ t then omegaPieces Pr p R Nprev t x else 0 with hZ0
  have hZ0s : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Z0 z.1 z.2) (Iic B.τ ×ˢ univ) :=
    layer_cut_smooth_aux_ext B.tIn B.τ hab _ hωs hωj
  have hZ0s' : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Z0 z.1 z.2) (Icc a B.τ ×ˢ univ) :=
    hZ0s.mono (Set.prod_mono Icc_subset_Iic_self subset_rfl)
  have hZ0supp : ∀ t ∈ Icc a B.τ, ∀ x, x ∉ Metric.closedBall (0 : R2) ρ → Z0 t x = 0 := by grind
  have hker := Kit.paramKernel_contDiffOn (P := ℝ)
      (E := ℝ) (Icc a B.τ) (convex_Icc a B.τ) isClosed_Icc
    (uniqueDiffOn_Icc hab') (fun _ ↦ (1 : ℝ)) (locallyIntegrable_const 1) Z0 ρ hZ0s' hZ0supp
  have hct : ContDiffOn ℝ ∞ (fun t ↦ ∫ y, Z0 t y) (Icc a B.τ) := by
    have hι : ContDiffOn ℝ ∞ (fun t : ℝ ↦ ((t, (0 : R2)) : ℝ × R2)) (Icc a B.τ) :=
      (contDiff_id.prodMk contDiff_const).contDiffOn
    have h := hker.comp hι (fun t ht ↦ ⟨ht, mem_univ _⟩)
    refine h.congr (fun t _ ↦ ?_)
    change ∫ y, Z0 t y = ∫ y, (1 : ℝ) • Z0 t (0 - y)
    simp only [one_smul, zero_sub]
    exact (integral_neg_eq_self (fun y ↦ Z0 t y) volume).symm
  have hχ : ContDiff ℝ ∞ Pr.χc := Pr.hχc.smooth
  have h2a : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      if B.tIn ≤ z.1 then omegaLayer Pr p R Nprev z.1 z.2 else 0)
      (Icc a B.τ ×ˢ univ) := by
    have h :=
      hZ0s'.add (((hct.comp contDiffOn_fst (fun _ ↦ And.left)).neg).mul
          (hχ.comp_contDiffOn contDiffOn_snd))
    refine h.congr ?_
    rintro ⟨t, x⟩ -
    change (if B.tIn ≤ t then omegaLayer Pr p R Nprev t x else 0) =
        Z0 t x + -(∫ y, Z0 t y) * Pr.χc x
    by_cases ht : B.tIn ≤ t
    · simp only [hZ0, ite_eq_left ht]
      rfl
    · simp only [hZ0, ite_eq_right ht, integral_zero, neg_zero, zero_mul, add_zero]
  have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
      if B.tIn ≤ z.1 then omegaLayer Pr p R Nprev z.1 z.2 else 0)
      (Iic B.τ ×ˢ univ) :=
    layer_cut_smooth_aux_two a B.tIn B.τ haI _ (fun z hz ↦ ite_eq_right (not_le.2 hz)) h2a
  obtain ⟨r, hr⟩ := (Pr.hχc.compact).isBounded.subset_closedBall (0 : R2)
  have hZ1supp : ∀ t ∈ Icc a B.τ, ∀ x, x ∉ Metric.closedBall (0 : R2) (max ρ r) →
      (fun t x ↦ if B.tIn ≤ t then omegaLayer Pr p R Nprev t x else 0) t x = 0 := by
    intro t ht x hx
    have hxρ : x ∉ Metric.closedBall (0 : R2) ρ := fun h ↦
      hx (Metric.closedBall_subset_closedBall (le_max_left _ _) h)
    have hxr : x ∉ tsupport Pr.χc := fun h ↦
      hx (Metric.closedBall_subset_closedBall (le_max_right _ _) (hr h))
    by_cases h : B.tIn ≤ t
    · simp only [ite_eq_left h]
      unfold omegaLayer
      rw [hsuppω t ⟨h, ht.2⟩ x hxρ, image_eq_zero_of_notMem_tsupport hxr, mul_zero, add_zero]
    · simp only [ite_eq_right h]
  have hBS := (Kit.biotSavart_contDiffOn_Icc a B.τ hab'
    (fun t x ↦ if B.tIn ≤ t then omegaLayer Pr p R Nprev t x else 0) (max ρ r) h2a hZ1supp).2.2
  have h3 : ∀ i : Fin 2, ContDiffOn ℝ ∞
      (fun z : ℝ × R2 ↦ if B.tIn ≤ z.1 then uLayer Pr p R Nprev z.1 z.2 i else 0)
        (Iic B.τ ×ˢ univ) := by
    intro i
    apply layer_cut_smooth_aux_two a B.tIn B.τ haI _ (fun z hz ↦ ite_eq_right (not_le.2 hz))
    refine (hBS i).congr ?_
    rintro ⟨t, x⟩ -
    change (if B.tIn ≤ t then uLayer Pr p R Nprev t x i else 0) =
      biotSavart (fun x ↦ if B.tIn ≤ t then omegaLayer Pr p R Nprev t x else 0) x i
    by_cases h : B.tIn ≤ t
    · simp only [ite_eq_left h]
      rfl
    · simp only [ite_eq_right h]
      simp [biotSavart_zero]
  exact ⟨h1, h2, h3⟩

/-- Above one threshold depending on the profiles, `β` and `Cg`, a layer satisfies the sup bound
`|thetaLayer| ≤ 3 θ_park` and the smooth start of `layer_cut_smooth`. -/
theorem layer_uniform_exports (Pr : Profiles) (β Cg : ℝ) :
    ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      (∀ t ∈ Icc B.tIn B.τ, ∀ x, |thetaLayer Pr p R Nprev t x| ≤ 3 * p.thetaPark) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if B.tIn ≤ z.1 then thetaLayer Pr p R Nprev z.1 z.2 else 0)
        (Iic B.τ ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if B.tIn ≤ z.1 then omegaLayer Pr p R Nprev z.1 z.2 else 0)
        (Iic B.τ ×ˢ univ) ∧
      (∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        if B.tIn ≤ z.1 then uLayer Pr p R Nprev z.1 z.2 i else 0)
        (Iic B.τ ×ˢ univ)) := by
  obtain ⟨N1, h1⟩ := layer_sup_bound Pr β Cg
  obtain ⟨N2, h2⟩ := layer_cut_smooth Pr β Cg
  refine ⟨max N1 N2, fun p hpβ hpN κ B R K Nprev hG hH hA ↦ ?_⟩
  obtain ⟨hθ, hω, hu⟩ := h2 p hpβ ((le_max_right _ _).trans hpN) R K Nprev hG hH
  exact ⟨h1 p hpβ ((le_max_left _ _).trans hpN) R K Nprev hG hH hA, hθ, hω, hu⟩

/-- The threshold of `layer_uniform_exports`, chosen by `Classical.choose`. -/
def NthrUniform (Pr : Profiles) (β Cg : ℝ) : ℝ := Classical.choose (layer_uniform_exports Pr β Cg)

/-- `layer_uniform_exports` at the chosen threshold `NthrUniform`. -/
theorem nthrUniform_spec (Pr : Profiles) (β Cg : ℝ) :
    ∀ (p : LayerParams), p.β = β → NthrUniform Pr β Cg ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      (∀ t ∈ Icc B.tIn B.τ, ∀ x, |thetaLayer Pr p R Nprev t x| ≤ 3 * p.thetaPark) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if B.tIn ≤ z.1 then thetaLayer Pr p R Nprev z.1 z.2 else 0)
        (Iic B.τ ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if B.tIn ≤ z.1 then omegaLayer Pr p R Nprev z.1 z.2 else 0)
        (Iic B.τ ×ˢ univ) ∧
      (∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        if B.tIn ≤ z.1 then uLayer Pr p R Nprev z.1 z.2 i else 0)
        (Iic B.τ ×ˢ univ)) := by
  exact Classical.choose_spec (layer_uniform_exports Pr β Cg)

end Layer
end BoussinesqBlowup
