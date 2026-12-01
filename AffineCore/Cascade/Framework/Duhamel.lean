/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Cascade.Framework.ParamIntegral
import BoussinesqBlowup.Hypotheses
import Mathlib.Analysis.Calculus.Deriv.Prod

public import AffineCore.Cascade.Framework.ClassesOps
public import AffineCore.Cascade.Framework.Constants
public import BoussinesqBlowup.Kit.SmoothODE

/-!
# Duhamel's formula for the levels

Each level of a layer solves the linear amplitude system `y' = A(t) y + F` with zero data at the
planting time. Given a propagator `R` of `A` (`Propagator`, with the weighted bound
`‖R(t, τ)‖ ≤ C_R wt(t) / wt(τ)`), the solution is
`duh D R F (t, s, a) = ∫_{t_in}^t R(t, τ) F(τ, s, a) dτ`. It satisfies the equation (`dd_t_duh`), is
smooth on the slab, vanishes before `t_in`, and commutes with phase and slow derivatives
(`dd_duh_letter`).

The main estimate `duh_estimate` bounds every derivative along a word of length at most `n`: the
Duhamel solution of a forcing with weighted word bounds `A'` has bounds `duhSeq C_R c n · Π · A'`.
`YMem.duhamel` puts the components of the solution for a pair of level functions into `YMem`, and
`Y0Mem.duhamel_mean_zero` and `duh_pair_flatCore` show that zero mean and vanishing on the flat core
pass to it.
-/

public section

noncomputable section
open Real Set MeasureTheory intervalIntegral
open scoped ContDiff Topology
open BoussinesqBlowup (R2 e)

namespace AffineCore.Framework.Cascade

open AffineCore.CascadeClasses

/-- A propagator of `y' = A(t) y` on the time domain with the weighted bound `C_R`. -/
structure Propagator (D : Frame) (Acoef : ℝ → Mat2) (R : ℝ → ℝ → Mat2) (CR : ℝ) : Prop where
  /-- `A` is smooth on the time domain. -/
  smoothA : ContDiffOn ℝ ∞ Acoef D.cdom
  /-- `R` is jointly smooth. -/
  smoothR : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ R p.1 p.2) (D.cdom ×ˢ D.cdom)
  /-- `R(τ, τ)` is the identity. -/
  init : ∀ τ ∈ D.cdom, R τ τ = ContinuousLinearMap.id ℝ R2
  /-- `∂_t R(t, τ) = A(t) R(t, τ)`. -/
  eqn : ∀ τ ∈ D.cdom, ∀ t ∈ D.cdom, HasDerivAt (fun t' ↦ R t' τ) ((Acoef t).comp (R t τ)) t
  /-- The cocycle law `R(t, u) R(u, τ) = R(t, τ)`. -/
  cocycle : ∀ τ ∈ D.cdom, ∀ u ∈ D.cdom, ∀ t ∈ D.cdom, (R t u).comp (R u τ) = R t τ
  /-- `‖R(t, τ)‖ ≤ C_R wt(t) / wt(τ)` for `t_in ≤ τ ≤ t`. -/
  bound : ∀ τ ∈ D.I, ∀ t ∈ D.I, τ ≤ t → ‖R t τ‖ ≤ CR * D.wt t / D.wt τ
  /-- `C_R ≥ 0`. -/
  CR_nonneg : 0 ≤ CR

/-- A forcing: smooth on the slab and zero up to the planting time. -/
structure Forcing (D : Frame) (F : P3 → R2) : Prop where
  /-- Smooth on the slab. -/
  smooth : ContDiffOn ℝ ∞ F D.slab
  /-- Zero up to the planting time. -/
  vanish : ∀ x : P3, x.1 ≤ D.tin → F x = 0

/-- The Duhamel solution `∫_{t_in}^t R(t, τ) F(τ, s, a) dτ`. -/
@[expose] def duh (D : Frame) (R : ℝ → ℝ → Mat2) (F : P3 → R2) (x : P3) : R2 :=
  ∫ τ in D.tin..x.1, R x.1 τ (F (τ, x.2))

section Pointwise

/-- A forcing is continuous in time on the time domain along each line `(s, a)` fixed. -/
private theorem Forcing.slice_cont {D : Frame} {F : P3 → R2} (hF : Forcing D F) (q : ℝ × R2) :
    ContinuousOn (fun τ ↦ F (τ, q)) D.cdom :=
  hF.smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _τ hτ ↦ hτ)

/-- The planting time lies in the time domain. -/
theorem tin_mem_cdom (D : Frame) : D.tin ∈ D.cdom := ⟨D.t0_lt_tin, D.tin_lt_Tstar⟩

/-- The interval between `t_in` and any `t` of the time domain lies in the time domain. -/
private theorem uIcc_subset_cdom {D : Frame} {t : ℝ} (ht : t ∈ D.cdom) : uIcc D.tin t ⊆ D.cdom := by
  intro τ hτ
  rw [mem_uIcc] at hτ
  rcases hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨D.t0_lt_tin.trans_le h1, h2.trans_lt ht.2⟩
  · exact ⟨ht.1.trans_le h1, h2.trans_lt D.tin_lt_Tstar⟩

/-- The Duhamel solution vanishes up to the planting time. -/
theorem duh_eq_zero_of_le {D : Frame} {R : ℝ → ℝ → Mat2} {F : P3 → R2} (hF : Forcing D F) {x : P3}
    (hx : x.1 ≤ D.tin) : duh D R F x = 0 := by
  unfold duh
  rw [intervalIntegral.integral_symm]
  have : ∫ τ in x.1..D.tin, R x.1 τ (F (τ, x.2)) = ∫ _ in x.1..D.tin, (0 : R2) := by
    apply intervalIntegral.integral_congr
    intro τ hτ
    rw [uIcc_of_le hx] at hτ
    simp [hF.vanish (τ, x.2) hτ.2]
  rw [this]; simp

/-- On the slab the Duhamel solution is `R(t, t_in)` applied to `∫_{t_in}^t R(t_in, τ) F dτ`. -/
private theorem duh_eq_prop_apply {D : Frame} {Acoef : ℝ → Mat2} {R : ℝ → ℝ → Mat2} {CR : ℝ}
    {F : P3 → R2} (hR : Propagator D Acoef R CR) (hF : Forcing D F) {x : P3} (hx : x ∈ D.slab) :
    duh D R F x = R x.1 D.tin (∫ τ in D.tin..x.1, R D.tin τ (F (τ, x.2))) := by
  unfold duh
  have hcont : ContinuousOn (fun τ ↦ R D.tin τ (F (τ, x.2))) D.cdom := by
    have hR2 : ContinuousOn (fun τ ↦ R D.tin τ) D.cdom :=
      hR.smoothR.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun τ hτ ↦ ⟨tin_mem_cdom D, hτ⟩)
    exact hR2.clm_apply (hF.slice_cont x.2)
  have hint : IntervalIntegrable (fun τ ↦ R D.tin τ (F (τ, x.2))) volume D.tin x.1 :=
    (hcont.mono (uIcc_subset_cdom hx)).intervalIntegrable
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm _ hint]
  apply intervalIntegral.integral_congr
  intro τ hτ
  have hτ' := uIcc_subset_cdom hx hτ
  change R x.1 τ (F (τ, x.2)) = R x.1 D.tin (R D.tin τ (F (τ, x.2)))
  rw [← ContinuousLinearMap.comp_apply, hR.cocycle τ hτ' D.tin (tin_mem_cdom D) x.1 hx]

/-- The Duhamel solution satisfies `y' = A(t) y + F` in time at every point of the time domain. -/
theorem duh_hasDerivAt {D : Frame} {Acoef : ℝ → Mat2} {R : ℝ → ℝ → Mat2} {CR : ℝ} {F : P3 → R2}
    (hR : Propagator D Acoef R CR) (hF : Forcing D F) (q : ℝ × R2) {t : ℝ}
    (ht : t ∈ D.cdom) :
    HasDerivAt (fun t' ↦ duh D R F (t', q)) (Acoef t (duh D R F (t, q)) + F (t, q)) t := by
  have hev : (fun t' ↦ duh D R F (t', q)) =ᶠ[𝓝 t]
      fun t' ↦ R t' D.tin (∫ τ in D.tin..t', R D.tin τ (F (τ, q))) := by
    filter_upwards [D.isOpen_cdom.mem_nhds ht] with t' ht'
    exact duh_eq_prop_apply hR hF (x := (t', q)) ht'
  have hcont : ContinuousOn (fun τ ↦ R D.tin τ (F (τ, q))) D.cdom := by
    have hR2 : ContinuousOn (fun τ ↦ R D.tin τ) D.cdom :=
      hR.smoothR.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun τ hτ ↦ ⟨tin_mem_cdom D, hτ⟩)
    exact hR2.clm_apply (hF.slice_cont q)
  have hG : HasDerivAt (fun t' ↦ ∫ τ in D.tin..t', R D.tin τ (F (τ, q)))
      (R D.tin t (F (t, q))) t := by
    apply intervalIntegral.integral_hasDerivAt_right
    · exact (hcont.mono (uIcc_subset_cdom ht)).intervalIntegrable
    · exact ContinuousOn.stronglyMeasurableAtFilter D.isOpen_cdom hcont t ht
    · exact hcont.continuousAt (D.isOpen_cdom.mem_nhds ht)
  have hP : HasDerivAt (fun t' ↦ R t' D.tin) ((Acoef t).comp (R t D.tin)) t :=
    hR.eqn D.tin (tin_mem_cdom D) t ht
  have hPG := hP.clm_apply hG
  refine (hPG.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [duh_eq_prop_apply hR hF (x := (t, q)) ht]
  simp only [ContinuousLinearMap.comp_apply]
  congr 1
  rw [← ContinuousLinearMap.comp_apply (R t D.tin), hR.cocycle t ht D.tin (tin_mem_cdom D) t ht,
    hR.init t ht, ContinuousLinearMap.id_apply]

/-- `‖duh F‖ ≤ C_R Π A' wt(t)` when `‖F(τ, ·)‖ ≤ A' wt(τ)` on `[t_in, T_*)`. -/
private theorem norm_duh_le {D : Frame} {Acoef : ℝ → Mat2} {R : ℝ → ℝ → Mat2} {CR : ℝ} {F : P3 → R2}
    (hR : Propagator D Acoef R CR) {A' : ℝ} (hA' : 0 ≤ A')
    {x : P3} (hx : x.1 ∈ D.I) (hb : ∀ τ ∈ D.I, ‖F (τ, x.2)‖ ≤ A' * D.wt τ) :
    ‖duh D R F x‖ ≤ CR * D.piL * A' * D.wt x.1 := by
  unfold duh
  have hle : D.tin ≤ x.1 := hx.1
  have h1 : ∀ τ ∈ uIoc D.tin x.1, ‖R x.1 τ (F (τ, x.2))‖ ≤ CR * A' * D.wt x.1 := by
    intro τ hτ
    rw [uIoc_of_le hle] at hτ
    have hτI : τ ∈ D.I := ⟨le_of_lt hτ.1, lt_of_le_of_lt hτ.2 hx.2⟩
    have hwτ := D.wt_pos τ hτI
    calc ‖R x.1 τ (F (τ, x.2))‖ ≤ ‖R x.1 τ‖ * ‖F (τ, x.2)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (CR * D.wt x.1 / D.wt τ) * (A' * D.wt τ) :=
        mul_le_mul (hR.bound τ hτI x.1 hx hτ.2) (hb τ hτI) (norm_nonneg _)
          (div_nonneg (mul_nonneg hR.CR_nonneg (D.wt_nonneg hx)) hwτ.le)
      _ = CR * A' * D.wt x.1 := by field_simp
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const h1
  rw [abs_of_nonneg (sub_nonneg.2 hle)] at h2
  refine h2.trans ?_
  have hlen : x.1 - D.tin ≤ D.piL := by linarith [D.length_le_piL, hx.2]
  have h0 : 0 ≤ CR * A' * D.wt x.1 := mul_nonneg (mul_nonneg hR.CR_nonneg hA') (D.wt_nonneg hx)
  calc CR * A' * D.wt x.1 * (x.1 - D.tin) ≤ CR * A' * D.wt x.1 * D.piL :=
        mul_le_mul_of_nonneg_left hlen h0
    _ = CR * D.piL * A' * D.wt x.1 := by ring

/-- If `F` vanishes along a time line, so does the Duhamel solution. -/
private theorem duh_eq_zero_of_slice {D : Frame} {R : ℝ → ℝ → Mat2} {F : P3 → R2} {q : ℝ × R2}
    (h : ∀ τ : ℝ, F (τ, q) = 0) (t : ℝ) : duh D R F (t, q) = 0 := by
  unfold duh; simp [h]

/-- The Duhamel solution vanishes on the flat core when the forcing does. -/
private theorem duh_flatCore {D : Frame} {R : ℝ → ℝ → Mat2} {F : P3 → R2}
    (h : FlatCore D F) : FlatCore D (duh D R F) := by
  intro x hs hx
  unfold duh
  have : ∫ τ in D.tin..x.1, R x.1 τ (F (τ, x.2)) = ∫ _ in D.tin..x.1, (0 : R2) := by
    apply intervalIntegral.integral_congr
    intro τ hτ
    have hτ' : ((τ, x.2) : P3) ∈ D.slab := uIcc_subset_cdom hs hτ
    simp [h (τ, x.2) hτ' hx]
  rw [this]; simp

/-- The Duhamel solution vanishes outside the tube when the forcing does. -/
private theorem duh_suppA {D : Frame} {R : ℝ → ℝ → Mat2} {F : P3 → R2}
    (h : ∀ x : P3, D.ell < ‖x.2.2‖ → F x = 0) :
    ∀ x : P3, D.ell < ‖x.2.2‖ → duh D R F x = 0 :=
  fun x hx ↦ duh_eq_zero_of_slice (fun τ ↦ h (τ, x.2) hx) x.1

/-- The Duhamel solution of a phase-periodic forcing is phase periodic. -/
theorem duh_periodic {D : Frame} {R : ℝ → ℝ → Mat2} {F : P3 → R2} (h : SPeriodic F) :
    SPeriodic (duh D R F) := by
  intro x
  unfold duh
  have : ∀ τ, F (τ, (x + sPer).2) = F (τ, x.2) := fun τ ↦ by
    have := h (τ, x.2)
    simpa [sPer] using this
  simp only [this]
  simp [sPer]

end Pointwise

section Smooth

/-- The primitive `x ↦ ∫_{t_in}^t R(t_in, τ) F(τ, s, a) dτ` is smooth on the slab. -/
private theorem contDiffOn_duhPrim {D : Frame} {Acoef : ℝ → Mat2} {R : ℝ → ℝ → Mat2} {CR : ℝ}
    {F : P3 → R2} (hR : Propagator D Acoef R CR) (hF : Forcing D F) :
    ContDiffOn ℝ ∞ (fun x : P3 ↦ ∫ τ in D.tin..x.1, R D.tin τ (F (τ, x.2))) D.slab := by
  intro x hx
  obtain ⟨a, ha0, ha1, ha2⟩ : ∃ a, D.t0 < a ∧ a < D.tin ∧ a < x.1 := by
    refine ⟨(D.t0 + min D.tin x.1) / 2, ?_, ?_, ?_⟩
    · have := lt_min D.t0_lt_tin hx.1; linarith
    · have := min_le_left D.tin x.1; have := lt_min D.t0_lt_tin hx.1; linarith
    · have := min_le_right D.tin x.1; have := lt_min D.t0_lt_tin hx.1; linarith
  obtain ⟨b, hb0, hb1, hb2⟩ : ∃ b, b < D.Tstar ∧ D.tin < b ∧ x.1 < b := by
    refine ⟨(max D.tin x.1 + D.Tstar) / 2, ?_, ?_, ?_⟩
    · have := max_lt D.tin_lt_Tstar hx.2; linarith
    · have := le_max_left D.tin x.1; have := max_lt D.tin_lt_Tstar hx.2; linarith
    · have := le_max_right D.tin x.1; have := max_lt D.tin_lt_Tstar hx.2; linarith
  have hab : a ≤ b := by linarith
  have hsub : Icc a b ⊆ D.cdom := fun τ hτ ↦ ⟨ha0.trans_le hτ.1, hτ.2.trans_lt hb0⟩
  have hG : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × (ℝ × R2) ↦ R D.tin z.2.1 (F (z.2.1, z.2.2)))
      (Icc a b ×ˢ Icc a b ×ˢ (univ : Set (ℝ × R2))) := by
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × (ℝ × R2) ↦ R D.tin z.2.1)
        (Icc a b ×ˢ Icc a b ×ˢ (univ : Set (ℝ × R2))) :=
      hR.smoothR.comp (contDiff_const.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
        (fun z hz ↦ ⟨tin_mem_cdom D, hsub hz.2.1⟩)
    have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × (ℝ × R2) ↦ F (z.2.1, z.2.2))
        (Icc a b ×ˢ Icc a b ×ˢ (univ : Set (ℝ × R2))) :=
      hF.smooth.comp contDiff_snd.contDiffOn (fun z hz ↦ hsub hz.2.1)
    exact h1.clm_apply h2
  have hprim := BoussinesqBlowup.Kit.parametricPrimitive_contDiffOn a b hab
    (fun _ σ q ↦ R D.tin σ (F (σ, q))) hG
  have hconst : ContDiffOn ℝ ∞ (fun z : ℝ × (ℝ × R2) ↦ ∫ τ in a..D.tin, R D.tin τ (F (τ, z.2)))
      (Icc a b ×ˢ (univ : Set (ℝ × R2))) := by
    have := hprim.comp (contDiff_const.prodMk contDiff_snd).contDiffOn
      (fun z (_ : z ∈ Icc a b ×ˢ (univ : Set (ℝ × R2))) ↦
        (⟨⟨ha1.le, hb1.le⟩, mem_univ _⟩ : ((D.tin, z.2) : ℝ × (ℝ × R2)) ∈ Icc a b ×ˢ univ))
    exact this
  have hdiff := hprim.sub hconst
  have heq : ∀ z ∈ Icc a b ×ˢ (univ : Set (ℝ × R2)),
      (∫ τ in a..z.1, R D.tin τ (F (τ, z.2))) - (∫ τ in a..D.tin, R D.tin τ (F (τ, z.2)))
        = ∫ τ in D.tin..z.1, R D.tin τ (F (τ, z.2)) := by
    intro z hz
    have hcont : ContinuousOn (fun τ ↦ R D.tin τ (F (τ, z.2))) D.cdom := by
      have hR2 : ContinuousOn (fun τ ↦ R D.tin τ) D.cdom :=
        hR.smoothR.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun τ hτ ↦ ⟨tin_mem_cdom D, hτ⟩)
      exact hR2.clm_apply (hF.slice_cont z.2)
    rw [sub_eq_iff_eq_add', intervalIntegral.integral_add_adjacent_intervals]
    · exact (hcont.mono (fun τ hτ ↦
          hsub ((uIcc_subset_Icc ⟨le_rfl, hab⟩ ⟨ha1.le, hb1.le⟩) hτ))).intervalIntegrable
    · exact (hcont.mono (fun τ hτ ↦
          hsub ((uIcc_subset_Icc ⟨ha1.le, hb1.le⟩ ⟨hz.1.1, hz.1.2⟩) hτ))).intervalIntegrable
  have hx' : (x : ℝ × (ℝ × R2)) ∈ Icc a b ×ˢ (univ : Set (ℝ × R2)) := ⟨⟨ha2.le, hb2.le⟩, mem_univ _⟩
  have hnhds : Icc a b ×ˢ (univ : Set (ℝ × R2)) ∈ 𝓝 x := by
    apply mem_nhds_prod_iff.2
    exact ⟨Icc a b, Icc_mem_nhds ha2 hb2, univ, Filter.univ_mem, subset_rfl⟩
  exact ((hdiff.congr (fun z hz ↦ (heq z hz).symm)).contDiffWithinAt hx').contDiffAt hnhds
    |>.contDiffWithinAt

/-- The Duhamel solution is smooth on the slab. -/
private theorem contDiffOn_duh {D : Frame} {Acoef : ℝ → Mat2} {R : ℝ → ℝ → Mat2} {CR : ℝ}
    {F : P3 → R2} (hR : Propagator D Acoef R CR) (hF : Forcing D F) :
    ContDiffOn ℝ ∞ (duh D R F) D.slab := by
  have hP : ContDiffOn ℝ ∞ (fun x : P3 ↦ R x.1 D.tin) D.slab :=
    hR.smoothR.comp (contDiff_fst.prodMk contDiff_const).contDiffOn
      (fun x hx ↦ ⟨hx, tin_mem_cdom D⟩)
  exact (hP.clm_apply (contDiffOn_duhPrim hR hF)).congr (fun x hx ↦ duh_eq_prop_apply hR hF hx)

/-- Time derivative on the slab: `∂_t duh = A(t) duh + F`. -/
private theorem dd_t_duh {D : Frame} {Acoef : ℝ → Mat2} {R : ℝ → ℝ → Mat2} {CR : ℝ} {F : P3 → R2}
    (hR : Propagator D Acoef R CR) (hF : Forcing D F) {x : P3} (hx : x ∈ D.slab) :
    dd Ltr.t.vec (duh D R F) x = Acoef x.1 (duh D R F x) + F x := by
  have hd : DifferentiableAt ℝ (duh D R F) x :=
    differentiableAt_of_contDiffOn D.isOpen_slab (contDiffOn_duh hR hF) hx
  have hl : HasDerivAt (fun t' : ℝ ↦ ((t', x.2) : P3)) Ltr.t.vec x.1 :=
    (hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2)
  have h1 := hd.hasFDerivAt.comp_hasDerivAt x.1 hl
  have h2 := duh_hasDerivAt hR hF x.2 hx
  have := h1.unique h2
  simpa [dd] using this

/-- Derivatives with no time component pass under the Duhamel integral. -/
private theorem dd_duh_of_fst_zero {D : Frame} {Acoef : ℝ → Mat2} {R : ℝ → ℝ → Mat2} {CR : ℝ}
    {F : P3 → R2} (hR : Propagator D Acoef R CR) (hF : Forcing D F) (v : P3) (hv : v.1 = 0)
    {x : P3} (hx : x ∈ D.slab) :
    dd v (duh D R F) x = duh D R (dd v F) x := by
  obtain ⟨v1, v2⟩ := v
  simp only at hv
  subst hv
  have hd : DifferentiableAt ℝ (duh D R F) x :=
    differentiableAt_of_contDiffOn D.isOpen_slab (contDiffOn_duh hR hF) hx
  have hj : HasFDerivAt (fun q : ℝ × R2 ↦ ((x.1, q) : P3))
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × R2)) x.2 :=
    (hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id x.2)
  have hcomp : HasFDerivAt ((duh D R F) ∘ fun q : ℝ × R2 ↦ ((x.1, q) : P3))
      ((fderiv ℝ (duh D R F) x).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × R2))) x.2 :=
    hd.hasFDerivAt.comp x.2 hj
  have lhs : dd ((0 : ℝ), v2) (duh D R F) x
      = fderiv ℝ ((duh D R F) ∘ fun q : ℝ × R2 ↦ ((x.1, q) : P3)) x.2 v2 := by
    rw [hcomp.fderiv]
    simp [dd]
  rw [lhs]
  change (fderiv ℝ (fun q : ℝ × R2 ↦ ∫ τ in D.tin..x.1, R x.1 τ (F (τ, q))) x.2) v2 = _
  have hΦ : ContDiffOn ℝ 1 (fun p : ℝ × (ℝ × R2) ↦ R x.1 p.1 (F p)) (D.cdom ×ˢ univ) := by
    have h1 : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × R2) ↦ R x.1 p.1) (D.cdom ×ˢ univ) :=
      hR.smoothR.comp (contDiff_const.prodMk contDiff_fst).contDiffOn (fun p hp ↦ ⟨hx, hp.1⟩)
    have h2 : ContDiffOn ℝ ∞ (fun p : ℝ × (ℝ × R2) ↦ F p) (D.cdom ×ˢ univ) :=
      hF.smooth.mono (fun p hp ↦ hp.1)
    exact (h1.clm_apply h2).of_le (by exact_mod_cast le_top)
  have hK := fderiv_integral_param_apply (Z := ℝ × R2) D.isOpen_cdom isOpen_univ
    (uIcc_subset_cdom hx) hΦ (mem_univ x.2) v2 (α := D.tin) (β := x.1)
  dsimp only at hK
  unfold duh
  rw [hK]
  apply intervalIntegral.integral_congr
  intro τ hτ
  have hτ' := uIcc_subset_cdom hx hτ
  have hRτ : DifferentiableAt ℝ (fun σ ↦ R x.1 σ) τ := by
    have : ContDiffOn ℝ ∞ (fun σ ↦ R x.1 σ) D.cdom :=
      hR.smoothR.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun σ hσ ↦ ⟨hx, hσ⟩)
    exact (this.contDiffAt (D.isOpen_cdom.mem_nhds hτ')).differentiableAt (by simp)
  have hL : HasFDerivAt (fun p : ℝ × (ℝ × R2) ↦ R x.1 p.1)
      ((fderiv ℝ (fun σ ↦ R x.1 σ) τ).comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × R2))) (τ, x.2) :=
    hRτ.hasFDerivAt.comp (τ, x.2) (hasFDerivAt_fst)
  have hFd : DifferentiableAt ℝ F (τ, x.2) :=
    differentiableAt_of_contDiffOn D.isOpen_slab hF.smooth hτ'
  have hM := hL.clm_apply hFd.hasFDerivAt
  change (fderiv ℝ (fun p : ℝ × (ℝ × R2) ↦ R x.1 p.1 (F p)) (τ, x.2)) (0, v2) =
      R x.1 τ (dd (0, v2) F (τ, x.2))
  rw [hM.fderiv]
  simp [dd]

/-- Phase and slow letters pass under the Duhamel integral. -/
private theorem dd_duh_letter {D : Frame} {Acoef : ℝ → Mat2} {R : ℝ → ℝ → Mat2} {CR : ℝ}
    {F : P3 → R2} (hR : Propagator D Acoef R CR) (hF : Forcing D F) (l : Ltr) (hl : l ≠ Ltr.t)
    {x : P3} (hx : x ∈ D.slab) : dd l.vec (duh D R F) x = duh D R (dd l.vec F) x :=
  dd_duh_of_fst_zero hR hF l.vec (by cases l <;> simp [Ltr.vec] at hl ⊢) hx

/-- Directional derivatives of a forcing are forcings. -/
theorem Forcing.dd {D : Frame} {F : P3 → R2} (hF : Forcing D F) (v : P3) : Forcing D (dd v F) where
  smooth := contDiffOn_dd D.isOpen_slab hF.smooth v
  vanish x hx := by
    by_cases hxd : DifferentiableAt ℝ F x
    · simp only [CascadeClasses.dd, fderiv_eq_zero_of_early hx hxd hF.vanish]; rfl
    · simp only [CascadeClasses.dd, fderiv_zero_of_not_differentiableAt hxd]; rfl

end Smooth

section MatLift

/-- A time-dependent matrix lifted to `P3`. -/
def mlift (M : ℝ → Mat2) : P3 → Mat2 := fun x ↦ M x.1

/-- The lift of a smooth matrix is smooth on the slab. -/
private theorem contDiffOn_mlift {D : Frame} {M : ℝ → Mat2} (hM : ContDiffOn ℝ ∞ M D.cdom) :
    ContDiffOn ℝ ∞ (mlift M) D.slab :=
  hM.comp contDiff_fst.contDiffOn (fun _x hx ↦ hx)

/-- The derivative of a lifted matrix in direction `v` is `v.1 M'(t)`. -/
private theorem dd_mlift {M : ℝ → Mat2} {x : P3} (hM : DifferentiableAt ℝ M x.1) (v : P3) :
    dd v (mlift M) x = v.1 • deriv M x.1 := by
  have h := hM.hasDerivAt.hasFDerivAt.comp x (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ × R2))
  simp only [dd]
  rw [show mlift M = (M ∘ Prod.fst) from rfl, h.fderiv]
  simp

/-- Iterated derivatives of a matrix function smooth on an open set are smooth there. -/
private theorem contDiffOn_iteratedDeriv_mat_of_isOpen {S : Set ℝ} (hS : IsOpen S) {M : ℝ → Mat2}
    (hM : ContDiffOn ℝ ∞ M S) : ∀ k : ℕ, ContDiffOn ℝ ∞ (iteratedDeriv k M) S := by
  intro k
  induction k generalizing M with
  | zero => simpa using hM
  | succ k ih =>
    rw [iteratedDeriv_succ']
    exact ih (hM.deriv_of_isOpen hS (le_of_eq (by simp)))

/-- Derivatives of a lifted matrix along a word: the `|w|`-th derivative for a pure time word, zero
otherwise. -/
private theorem iter_mlift {D : Frame} {M : ℝ → Mat2} (hM : ContDiffOn ℝ ∞ M D.cdom)
    (w : List Ltr) :
    EqOn (iter w (mlift M))
      (if nt w = w.length then mlift (iteratedDeriv w.length M) else fun _ ↦ 0) D.slab := by
  induction w with
  | nil => intro x _; simp [mlift]
  | cons l w ih =>
    intro x hx
    rw [iter_cons, dd_congr D.isOpen_slab ih l.vec hx]
    by_cases hw : nt w = w.length
    · simp only [hw, ite_true]
      have hck : ContDiffOn ℝ ∞ (iteratedDeriv w.length M) D.cdom :=
        contDiffOn_iteratedDeriv_mat_of_isOpen D.isOpen_cdom hM w.length
      have hdiff : DifferentiableAt ℝ (iteratedDeriv w.length M) x.1 :=
        (hck.contDiffAt (D.isOpen_cdom.mem_nhds hx)).differentiableAt (by simp)
      rw [dd_mlift hdiff]
      cases l with
      | t => simp [nt_cons, hw, mlift, iteratedDeriv_succ]
      | s => simp only [Ltr.vec_s_fst, nt_cons, hw, Ltr.isT_s, Bool.false_eq_true, ↓reduceIte,
              add_zero, List.length_cons, Nat.left_eq_add, one_ne_zero]; exact zero_smul ℝ
              (deriv (iteratedDeriv w.length M) x.1)
      | a k => simp only [Ltr.vec_a_fst, nt_cons, hw, Ltr.isT_a, Bool.false_eq_true, ↓reduceIte,
                add_zero, List.length_cons, Nat.left_eq_add, one_ne_zero]; exact zero_smul ℝ
                (deriv (iteratedDeriv w.length M) x.1)
    · have hle := nt_le_length w
      have hne : ¬ (nt (l :: w) = (l :: w).length) := by
        cases l <;> simp <;> omega
      rw [ite_eq_right hw, ite_eq_right hne, dd_const]

/-- Application of a matrix to a vector, as a continuous bilinear map. -/
def applyB : Mat2 →L[ℝ] R2 →L[ℝ] R2 := ContinuousLinearMap.id ℝ Mat2

/-- `applyB L v = L v`. -/
@[simp] theorem applyB_apply (L : Mat2) (v : R2) : applyB L v = L v := by rfl

end MatLift

section Estimate

/-- Weighted word bounds `‖iter w F‖ ≤ A' wt(t) wcost w` for vector forcings, on the tube. -/
def VBnd (D : Frame) (A' : ℝ) (N : ℕ) (F : P3 → R2) : Prop :=
  ∀ w : List Ltr, w.length ≤ N → ∀ x : P3, x.1 ∈ D.I → ‖x.2.2‖ ≤ D.ell →
    ‖iter w F x‖ ≤ A' * D.wt x.1 * D.wcost w

/-- The word bounds are monotone in the order. -/
theorem VBnd.mono {D : Frame} {A' : ℝ} {N N' : ℕ} {F : P3 → R2} (h : VBnd D A' N F) (hN : N' ≤ N) :
    VBnd D A' N' F :=
  fun w hw ↦ h w (hw.trans hN)

/-- A derivative along a letter costs that letter in the word bounds. -/
theorem VBnd.dd {D : Frame} {A' : ℝ} {N : ℕ} {F : P3 → R2} (h : VBnd D A' (N + 1) F) (l : Ltr) :
    VBnd D (D.lcost l * A') N (dd l.vec F) := by
  intro w hw x hx ha
  rw [← iter_single, ← iter_append]
  have := h (w ++ [l]) (by simp; omega) x hx ha
  rw [D.wcost_append, show [l] = l :: [] from rfl, D.wcost_cons, D.wcost_nil, mul_one] at this
  calc ‖iter (w ++ [l]) F x‖ ≤ A' * D.wt x.1 * (D.wcost w * D.lcost l) := this
    _ = D.lcost l * A' * D.wt x.1 * D.wcost w := by ring

/-- Induction behind `duh_estimate`: by induction on the order, the word derivatives of the Duhamel
solution are bounded by `duhSeq C_R c |w| · Π · A' wt(t) wcost w`. -/
private theorem duh_estimate_aux {D : Frame} {Acoef : ℝ → Mat2} {R : ℝ → ℝ → Mat2} {CR : ℝ}
    (hR : Propagator D Acoef R CR) (c : ℕ → ℝ) (hc : ∀ j, 0 ≤ c j) {n : ℕ}
    (hA : ∀ j ≤ n, ∀ t ∈ D.I, ‖iteratedDeriv j Acoef t‖ ≤ c j * D.piL ^ (j + 1)) :
    ∀ N : ℕ, N ≤ n → ∀ (F : P3 → R2) (A' : ℝ), 0 ≤ A' → Forcing D F → VBnd D A' N F →
      ∀ w : List Ltr, w.length ≤ N → ∀ x : P3, x.1 ∈ D.I → ‖x.2.2‖ ≤ D.ell →
        ‖iter w (duh D R F) x‖ ≤ duhSeq CR c w.length * D.piL * A' * D.wt x.1 * D.wcost w := by
  intro N
  induction N with
  | zero =>
    intro _ F A' hA' _ hb w hw x hx ha
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 hw)
    subst hw0
    simp only [iter_nil, List.length_nil, duhSeq, Frame.wcost_nil, mul_one]
    have := norm_duh_le hR hA' hx (fun τ hτ ↦ by
      have := hb [] (le_refl _) (τ, x.2) hτ ha
      simpa using this)
    linarith
  | succ N ih =>
    intro hNn F A' hA' hF hb w hw x hx ha
    have ih' := ih (Nat.le_of_succ_le hNn)
    rcases Nat.lt_or_ge w.length (N + 1) with hlt | hge
    · exact ih' F A' hA' hF (hb.mono (Nat.le_succ N)) w (Nat.lt_succ_iff.1 hlt) x hx ha
    have hlen : w.length = N + 1 := le_antisymm hw hge
    obtain ⟨w', l, rfl⟩ : ∃ w' l, w = w' ++ [l] := by
      rcases List.eq_nil_or_concat w with h | ⟨w', l, h⟩
      · subst h; simp at hlen
      · exact ⟨w', l, by rw [h, List.concat_eq_append]⟩
    have hlen' : w'.length = N := by simp at hlen; omega
    have hxU := D.mem_slab_of_I hx
    have hnonneg : 0 ≤ duhSeq CR c (N + 1) * D.piL * A' * D.wt x.1 * D.wcost (w' ++ [l]) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (duhSeq_nonneg hR.CR_nonneg c _) D.piL_pos.le)
        hA') (D.wt_nonneg hx)) (D.wcost_nonneg _)
    rw [hlen]
    by_cases hl : l = Ltr.t
    · subst hl
      rw [iter_append_single]
      have heq : EqOn (dd Ltr.t.vec (duh D R F))
          (fun y ↦ applyB (mlift Acoef y) (duh D R F y) + F y) D.slab := fun y hy ↦ by
        rw [dd_t_duh hR hF hy]; rfl
      rw [iter_congr D.isOpen_slab heq w' hxU]
      have hs1 : ContDiffOn ℝ ∞ (fun y ↦ applyB (mlift Acoef y) (duh D R F y)) D.slab :=
        contDiffOn_bilin applyB (contDiffOn_mlift hR.smoothA) (contDiffOn_duh hR hF)
      rw [show (fun y ↦ applyB (mlift Acoef y) (duh D R F y) + F y)
          = (fun y ↦ applyB (mlift Acoef y) (duh D R F y)) + F from rfl,
        iter_add D.isOpen_slab hs1 hF.smooth w' hxU, Pi.add_apply,
        iter_bilin applyB D.isOpen_slab (contDiffOn_mlift hR.smoothA) (contDiffOn_duh hR hF) w' hxU]
      have hterm : ∀ p ∈ splits w',
          ‖applyB (iter p.1 (mlift Acoef) x) (iter p.2 (duh D R F) x)‖
            ≤ cmax c N * duhSeq CR c N * D.piL * A' * D.wt x.1 * D.wcost (w' ++ [Ltr.t]) := by
        intro p hp
        obtain ⟨hnt, hns, hna, hpl⟩ := mem_splits_counts hp
        have h0 : 0 ≤ cmax c N * duhSeq CR c N * D.piL * A' * D.wt x.1 * D.wcost (w' ++ [Ltr.t]) :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (cmax_nonneg c hc N)
            (duhSeq_nonneg hR.CR_nonneg c N)) D.piL_pos.le) hA') (D.wt_nonneg hx))
              (D.wcost_nonneg _)
        rw [iter_mlift hR.smoothA p.1 hxU]
        by_cases hall : nt p.1 = p.1.length
        · rw [ite_eq_left hall]
          simp only [mlift, applyB_apply]
          have hj : p.1.length ≤ n := by omega
          have hAc := hA p.1.length hj x.1 hx
          have hy := ih' F A' hA' hF (hb.mono (Nat.le_succ N)) p.2 (by omega) x hx ha
          have hna1 : na p.1 = 0 := by have := counts_sum p.1; omega
          calc ‖iteratedDeriv p.1.length Acoef x.1 (iter p.2 (duh D R F) x)‖
              ≤ ‖iteratedDeriv p.1.length Acoef x.1‖ * ‖iter p.2 (duh D R F) x‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ (c p.1.length * D.piL ^ (p.1.length + 1))
                * (duhSeq CR c p.2.length * D.piL * A' * D.wt x.1 * D.wcost p.2) :=
                mul_le_mul hAc hy (norm_nonneg _) ((norm_nonneg _).trans hAc)
            _ ≤ (cmax c N * D.piL ^ (p.1.length + 1))
                * (duhSeq CR c N * D.piL * A' * D.wt x.1 * D.wcost p.2) := by
                apply mul_le_mul
                · exact mul_le_mul_of_nonneg_right (le_cmax c (by omega))
                      (pow_nonneg D.piL_pos.le _)
                · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (duhSeq_mono CR c (by omega)) D.piL_pos.le) hA')
                    (D.wt_nonneg hx) |> fun h ↦ mul_le_mul_of_nonneg_right h (D.wcost_nonneg _)
                · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
                    (duhSeq_nonneg hR.CR_nonneg c _) D.piL_pos.le) hA') (D.wt_nonneg hx))
                      (D.wcost_nonneg _)
                · exact mul_nonneg (cmax_nonneg c hc N) (pow_nonneg D.piL_pos.le _)
            _ = cmax c N * duhSeq CR c N * D.piL * A' * D.wt x.1 * D.wcost (w' ++ [Ltr.t]) := by
                rw [D.wcost_append, show [Ltr.t] = Ltr.t :: [] from rfl, D.wcost_cons, D.wcost_nil,
                  Frame.lcost_t, ← D.wcost_eq_of_counts hnt hna]
                simp only [Frame.wcost, hall, hna1, pow_zero, mul_one, pow_succ]
                ring
        · rw [ite_eq_right hall]
          simp only [map_zero, zero_apply, norm_zero]
          exact h0
      have hsum := norm_pairSum_le applyB (splits w') (mlift Acoef) (duh D R F) x _ hterm
      rw [length_splits, hlen'] at hsum
      have hFt : ‖iter w' F x‖ ≤ D.piL * A' * D.wt x.1 * D.wcost (w' ++ [Ltr.t]) := by
        have := hb w' (by omega) x hx ha
        refine this.trans ?_
        rw [D.wcost_append, show [Ltr.t] = Ltr.t :: [] from rfl, D.wcost_cons,
            D.wcost_nil, Frame.lcost_t]
        have h0 : 0 ≤ A' * D.wt x.1 * D.wcost w' :=
          mul_nonneg (mul_nonneg hA' (D.wt_nonneg hx)) (D.wcost_nonneg _)
        have h1 : (1 : ℝ) ≤ D.piL * D.piL :=
          one_le_mul_of_one_le_of_one_le D.one_le_piL D.one_le_piL
        nlinarith
      calc ‖pairSum applyB (splits w') (mlift Acoef) (duh D R F) x + iter w' F x‖
          ≤ ‖pairSum applyB (splits w') (mlift Acoef) (duh D R F) x‖ + ‖iter w' F x‖ :=
            norm_add_le _ _
        _ ≤ ((2 ^ N : ℕ) : ℝ) * (cmax c N * duhSeq CR c N * D.piL * A' * D.wt x.1 *
            D.wcost (w' ++ [Ltr.t]))
            + D.piL * A' * D.wt x.1 * D.wcost (w' ++ [Ltr.t]) := add_le_add hsum hFt
        _ = (2 ^ N * cmax c N * duhSeq CR c N + 1) * D.piL * A' * D.wt x.1 *
            D.wcost (w' ++ [Ltr.t]) := by
            grind
        _ ≤ duhSeq CR c (N + 1) * D.piL * A' * D.wt x.1 * D.wcost (w' ++ [Ltr.t]) := by
            have h0 : 0 ≤ D.piL * A' * D.wt x.1 * D.wcost (w' ++ [Ltr.t]) :=
              mul_nonneg (mul_nonneg (mul_nonneg D.piL_pos.le hA') (D.wt_nonneg hx))
                (D.wcost_nonneg _)
            have := duhSeq_succ_ge' CR c N
            calc _ = (2 ^ N * cmax c N * duhSeq CR c N + 1) *
                  (D.piL * A' * D.wt x.1 * D.wcost (w' ++ [Ltr.t])) := by ring
              _ ≤ duhSeq CR c (N + 1) * (D.piL * A' * D.wt x.1 * D.wcost (w' ++ [Ltr.t])) :=
                mul_le_mul_of_nonneg_right this h0
              _ = _ := by ring
    · rw [iter_append_single]
      have heq : EqOn (dd l.vec (duh D R F)) (duh D R (dd l.vec F)) D.slab :=
        fun y hy ↦ dd_duh_letter hR hF l hl hy
      rw [iter_congr D.isOpen_slab heq w' hxU]
      have hF' : Forcing D (dd l.vec F) := hF.dd l.vec
      have hb' : VBnd D (D.lcost l * A') N (dd l.vec F) := hb.dd l
      have hy := ih' (dd l.vec F) (D.lcost l * A') (mul_nonneg (D.lcost_nonneg l) hA') hF' hb' w'
        (by omega) x hx ha
      refine hy.trans ?_
      rw [hlen', D.wcost_append, show [l] = l :: [] from rfl, D.wcost_cons, D.wcost_nil, mul_one]
      have h0 : 0 ≤ D.piL * A' * D.wt x.1 * (D.wcost w' * D.lcost l) :=
        mul_nonneg (mul_nonneg (mul_nonneg D.piL_pos.le hA') (D.wt_nonneg hx))
          (mul_nonneg (D.wcost_nonneg _) (D.lcost_nonneg l))
      calc duhSeq CR c N * D.piL * (D.lcost l * A') * D.wt x.1 * D.wcost w'
          = duhSeq CR c N * (D.piL * A' * D.wt x.1 * (D.wcost w' * D.lcost l)) := by ring
        _ ≤ duhSeq CR c (N + 1) * (D.piL * A' * D.wt x.1 * (D.wcost w' * D.lcost l)) :=
          mul_le_mul_of_nonneg_right (duhSeq_succ_ge CR c N) h0
        _ = _ := by ring

/-- Duhamel estimate: if `‖A^(j)‖ ≤ c_j Π^(j+1)` for `j ≤ n` and the forcing has word bounds `A'` up
to order `n`, the Duhamel solution has word bounds `duhSeq C_R c n · Π · A'` up to order `n`. -/
private theorem duh_estimate {D : Frame} {Acoef : ℝ → Mat2} {R : ℝ → ℝ → Mat2} {CR : ℝ}
    (hR : Propagator D Acoef R CR) (c : ℕ → ℝ) (hc : ∀ j, 0 ≤ c j) {n : ℕ}
    (hA : ∀ j ≤ n, ∀ t ∈ D.I, ‖iteratedDeriv j Acoef t‖ ≤ c j * D.piL ^ (j + 1)) {F : P3 → R2}
    {A' : ℝ} (hA' : 0 ≤ A') (hF : Forcing D F) (hb : VBnd D A' n F) :
    VBnd D (duhSeq CR c n * D.piL * A') n (duh D R F) := by
  intro w hw x hx ha
  have := duh_estimate_aux hR c hc hA n le_rfl F A' hA' hF hb w hw x hx ha
  refine this.trans ?_
  have h0 : 0 ≤ D.piL * A' * D.wt x.1 * D.wcost w :=
    mul_nonneg (mul_nonneg (mul_nonneg D.piL_pos.le hA') (D.wt_nonneg hx)) (D.wcost_nonneg _)
  calc duhSeq CR c w.length * D.piL * A' * D.wt x.1 * D.wcost w
      = duhSeq CR c w.length * (D.piL * A' * D.wt x.1 * D.wcost w) := by ring
    _ ≤ duhSeq CR c n * (D.piL * A' * D.wt x.1 * D.wcost w) :=
      mul_le_mul_of_nonneg_right (duhSeq_mono CR c hw) h0
    _ = _ := by ring

end Estimate

section Pairs

/-- The pair `(φ, ψ)` as a vector field `φ e_0 + ψ e_1`. -/
@[expose] def pairOf (φ ψ : P3 → ℝ) : P3 → R2 := fun x ↦ φ x • e 0 + ψ x • e 1

/-- The `i`-th component of a vector field. -/
@[expose] def comp (i : Fin 2) (F : P3 → R2) : P3 → ℝ := fun x ↦ F x i

/-- First component of a pair. -/
theorem pairOf_apply_zero (φ ψ : P3 → ℝ) (x : P3) : pairOf φ ψ x 0 = φ x := by
  simp [pairOf, e]

/-- Second component of a pair. -/
theorem pairOf_apply_one (φ ψ : P3 → ℝ) (x : P3) : pairOf φ ψ x 1 = ψ x := by
  simp [pairOf, e]

/-- `‖pairOf φ ψ x‖ ≤ |φ x| + |ψ x|`. -/
private theorem norm_pairOf_le (φ ψ : P3 → ℝ) (x : P3) : ‖pairOf φ ψ x‖ ≤ |φ x| + |ψ x| := by
  unfold pairOf
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    simp [e]
  · rw [norm_smul, Real.norm_eq_abs]
    simp [e]

/-- Derivative of `φ` times a constant vector. -/
private theorem dd_smul_const {φ : P3 → ℝ} {x : P3} (hφ : DifferentiableAt ℝ φ x) (e : R2)
    (v : P3) :
    dd v (fun y ↦ φ y • e) x = dd v φ x • e := by
  simp only [dd, (hφ.hasFDerivAt.smul_const e).fderiv, ContinuousLinearMap.smulRight_apply]

/-- Derivatives of a pair are the pair of derivatives on the slab. -/
private theorem iter_pairOf {D : Frame} {φ ψ : P3 → ℝ} (hφ : ContDiffOn ℝ ∞ φ D.slab)
    (hψ : ContDiffOn ℝ ∞ ψ D.slab)
    (w : List Ltr) : EqOn (iter w (pairOf φ ψ)) (pairOf (iter w φ) (iter w ψ)) D.slab := by
  induction w with
  | nil => intro x _; rfl
  | cons l w ih =>
    intro x hx
    rw [iter_cons, dd_congr D.isOpen_slab ih l.vec hx]
    have h1 : DifferentiableAt ℝ (iter w φ) x :=
      differentiableAt_of_contDiffOn D.isOpen_slab (contDiffOn_iter D.isOpen_slab hφ w) hx
    have h2 : DifferentiableAt ℝ (iter w ψ) x :=
      differentiableAt_of_contDiffOn D.isOpen_slab (contDiffOn_iter D.isOpen_slab hψ w) hx
    unfold pairOf
    rw [dd_add' (h1.smul_const _) (h2.smul_const _), dd_smul_const h1, dd_smul_const h2]
    rfl

/-- A pair of smooth functions is smooth. -/
theorem contDiffOn_pairOf {D : Frame} {φ ψ : P3 → ℝ} (hφ : ContDiffOn ℝ ∞ φ D.slab)
    (hψ : ContDiffOn ℝ ∞ ψ D.slab) :
    ContDiffOn ℝ ∞ (pairOf φ ψ) D.slab :=
  (hφ.smul contDiffOn_const).add (hψ.smul contDiffOn_const)

/-- Derivatives of a component are the component of the derivative on the slab. -/
private theorem iter_comp {D : Frame} {F : P3 → R2} (hF : ContDiffOn ℝ ∞ F D.slab) (i : Fin 2)
    (w : List Ltr) :
    EqOn (iter w (comp i F)) (comp i (iter w F)) D.slab := by
  induction w with
  | nil => intro x _; rfl
  | cons l w ih =>
    intro x hx
    rw [iter_cons, dd_congr D.isOpen_slab ih l.vec hx]
    have hd : DifferentiableAt ℝ (iter w F) x :=
      differentiableAt_of_contDiffOn D.isOpen_slab (contDiffOn_iter D.isOpen_slab hF w) hx
    have h2 : HasFDerivAt (fun y ↦ EuclideanSpace.proj (𝕜 := ℝ) i (iter w F y))
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (iter w F) x)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hd.hasFDerivAt
    have hfun : comp i (iter w F) = fun y ↦ EuclideanSpace.proj (𝕜 := ℝ) i (iter w F y) := by rfl
    rw [hfun]
    simp only [dd]
    rw [h2.fderiv]
    simp [comp, dd]

/-- Components of a smooth field are smooth. -/
private theorem contDiffOn_comp {D : Frame} {F : P3 → R2} (hF : ContDiffOn ℝ ∞ F D.slab)
    (i : Fin 2) :
    ContDiffOn ℝ ∞ (comp i F) D.slab :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hF).congr (fun x _ ↦ by simp [comp])

/-- The components of the Duhamel solution forced by a pair of `wt`-weighted level functions of
amplitude `A` are level functions with amplitude `2 duhSeq C_R c n · Π · A`. -/
theorem _root_.AffineCore.CascadeClasses.YMem.duhamel {D : Frame} {Acoef : ℝ → Mat2}
    {R : ℝ → ℝ → Mat2} {CR : ℝ} (hR : Propagator D Acoef R CR) (c : ℕ → ℝ) (hc : ∀ j, 0 ≤ c j)
    {n : ℕ} (hA : ∀ j ≤ n, ∀ t ∈ D.I, ‖iteratedDeriv j Acoef t‖ ≤ c j * D.piL ^ (j + 1))
    {φ ψ : P3 → ℝ} {A : ℝ} (hφ : YMem D D.wt A n φ) (hψ : YMem D D.wt A n ψ) (i : Fin 2) :
    YMem D D.wt (2 * duhSeq CR c n * D.piL * A) n (comp i (Cascade.duh D R (pairOf φ ψ))) := by
  have hA0 : 0 ≤ A := hφ.amp_nonneg D.weight_wt
  have hF : Forcing D (pairOf φ ψ) :=
    ⟨contDiffOn_pairOf hφ.smooth hψ.smooth, fun x hx ↦ by
      simp [pairOf, hφ.vanish x hx, hψ.vanish x hx]⟩
  have hb : VBnd D (2 * A) n (pairOf φ ψ) := by
    intro w hw x hx ha
    rw [iter_pairOf hφ.smooth hψ.smooth w (D.mem_slab_of_I hx)]
    refine (norm_pairOf_le _ _ x).trans ?_
    have h1 := hφ.bound w hw x hx ha
    have h2 := hψ.bound w hw x hx ha
    linarith
  have hest := duh_estimate hR c hc hA (by linarith) hF hb
  have hsm := contDiffOn_duh hR hF
  have hper : SPeriodic (pairOf φ ψ) := fun y ↦ by simp [pairOf, hφ.periodic y, hψ.periodic y]
  have hsupp : ∀ y : P3, D.ell < ‖y.2.2‖ → pairOf φ ψ y = 0 := fun y hy ↦ by
    simp [pairOf, hφ.suppA y hy, hψ.suppA y hy]
  refine ⟨⟨contDiffOn_comp hsm i, ?_, ?_⟩, ?_, ?_⟩
  · intro x
    change Cascade.duh D R (pairOf φ ψ) (x + sPer) i = Cascade.duh D R (pairOf φ ψ) x i
    rw [duh_periodic (D := D) (R := R) hper x]
  · intro w hw x hx ha
    rw [iter_comp hsm i w (D.mem_slab_of_I hx)]
    refine (BoussinesqBlowup.abs_apply_le_norm _ i).trans ((hest w hw x hx ha).trans (le_of_eq ?_))
    ring
  · intro x hx
    change Cascade.duh D R (pairOf φ ψ) x i = 0
    rw [duh_suppA (D := D) (R := R) hsupp x hx]
    simp
  · intro x hx
    change Cascade.duh D R (pairOf φ ψ) x i = 0
    rw [duh_eq_zero_of_le (R := R) hF hx]
    simp

/-- Forced by a pair of zero-mean level functions, the components of the Duhamel solution have zero
phase mean. -/
theorem _root_.AffineCore.CascadeClasses.Y0Mem.duhamel_mean_zero {D : Frame} {Acoef : ℝ → Mat2}
    {R : ℝ → ℝ → Mat2} {CR : ℝ} (hR : Propagator D Acoef R CR) {n : ℕ} {φ ψ : P3 → ℝ} {A : ℝ}
    (hφ : Y0Mem D D.wt A n φ)
    (hψ : Y0Mem D D.wt A n ψ) (i : Fin 2) :
    ∀ x ∈ D.slab, smean (comp i (Cascade.duh D R (pairOf φ ψ))) x = 0 := by
  intro x hx
  set G : P3 → R2 := pairOf (sAnti φ) (sAnti ψ) with hG
  have hGs : ContDiffOn ℝ ∞ G D.slab := contDiffOn_pairOf
    (contDiffOn_sAnti D.isOpen_slab D.sCyl_slab hφ.smooth)
    (contDiffOn_sAnti D.isOpen_slab D.sCyl_slab hψ.smooth)
  have hGF : Forcing D G := ⟨hGs, fun y hy ↦ by
    simp [hG, pairOf, sAnti_eq_zero_of (fun σ ↦ hφ.vanish (sAt y σ) (by simpa using hy)),
      sAnti_eq_zero_of (fun σ ↦ hψ.vanish (sAt y σ) (by simpa using hy))]⟩
  have hGp : SPeriodic G := fun y ↦ by
    simp [hG, pairOf, sAnti_periodic hφ.periodic y, sAnti_periodic hψ.periodic y]
  have heq : EqOn (dd Ltr.s.vec G) (pairOf φ ψ) D.slab := by
    intro y hy
    rw [iter_single (E := R2) Ltr.s G |>.symm,
        iter_pairOf (contDiffOn_sAnti D.isOpen_slab D.sCyl_slab hφ.smooth)
      (contDiffOn_sAnti D.isOpen_slab D.sCyl_slab hψ.smooth) [Ltr.s] hy]
    simp only [iter_single, pairOf, hφ.dd_s_sAnti hy, hψ.dd_s_sAnti hy]
  have hsm := contDiffOn_duh hR hGF
  have hper : SPeriodic (comp i (duh D R G)) := fun y ↦ by
    simp only [comp, duh_periodic (D := D) (R := R) hGp y]
  have key : EqOn (comp i (duh D R (pairOf φ ψ))) (dd Ltr.s.vec (comp i (duh D R G))) D.slab := by
    intro y hy
    have h1 : Cascade.duh D R (pairOf φ ψ) y = dd Ltr.s.vec (Cascade.duh D R G) y := by
      rw [dd_duh_letter hR hGF Ltr.s (by intro h; cases h) hy]
      unfold Cascade.duh
      apply intervalIntegral.integral_congr
      intro τ hτ
      have hτ' := uIcc_subset_cdom hy hτ
      simp only [heq (show ((τ, y.2) : P3) ∈ D.slab from hτ')]
    have h2 := iter_comp hsm i [Ltr.s] hy
    simp only [iter_single] at h2
    rw [h2]
    simp only [comp, h1]
  rw [smean_congr D.sCyl_slab key hx]
  exact smean_dd_s D.isOpen_slab D.sCyl_slab (contDiffOn_comp hsm i) hper hx

/-- Forced by a pair vanishing on the flat core, the Duhamel components vanish there. -/
theorem duh_pair_flatCore {D : Frame} {R : ℝ → ℝ → Mat2} {φ ψ : P3 → ℝ}
    (hφ : FlatCore D φ) (hψ : FlatCore D ψ) (i : Fin 2) :
    FlatCore D (comp i (duh D R (pairOf φ ψ))) := by
  intro x hs hx
  have : FlatCore D (pairOf φ ψ) := fun y hys hy ↦ by simp [pairOf, hφ y hys hy, hψ y hys hy]
  simp [comp, duh_flatCore (R := R) this x hs hx]

end Pairs

end AffineCore.Framework.Cascade
