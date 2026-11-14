/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.Basic
import BoussinesqBlowup.Kit.MixedBounds
import BoussinesqBlowup.Layer.TimeRates.NodesB.PieceRows.DuhamelRows
import EulerBlowup.Layer.Recipe.Tables.SourceBound
import EulerBlowup.Layer.Stage.Output
import EulerBlowup.Layer.TimeRates.JointSmooth.Layer
import EulerBlowup.Layer.TimeRates.MovingNode
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import PDE.Analysis.Normed.PiLp.CompareExp

public import EulerBlowup.Layer.TimeRates.Fields.LayerSums

/-!
# Time rates of the layer fields and of the layer velocity

The velocity law commutes with time derivatives for a jointly smooth vorticity, and after a radial
cutoff it gives the time rows of the velocity at a moving node on the half-plane `x 1 > -3 r₀ / 4`
(`time_rates_force_good_leakSelf_ring_s_lit3_1_aux_v_KN_movingNode_cnorm_rows`). Past a threshold
in `N` the time derivatives of the layer swirl and vorticity are bounded in every `C^k` norm
(`time_rates_fields_ring`), and so are those of the layer velocity on that half-plane
(`time_rates_vel_ring`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Layer

open PDE
variable {g : RingGeom}

/-- Shifting time by `a` commutes with the derivative within the window. -/
private theorem time_rates_force_good_leakSelf_ring_s_lit3_1_aux_v_shift {E : Type*}
    [NormedAddCommGroup E]
    [NormedSpace ℝ E] {a b : ℝ} (hab : a < b)
    (φ : ℝ → E) (hφ : DifferentiableOn ℝ φ (Icc a b)) (t : ℝ) (ht : t ∈ Ico a b) :
    derivWithin (fun τ ↦ φ (a + τ)) (Ici 0) (t - a) = derivWithin φ (Icc a b) t := by
  have ht' : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
  have hd : HasDerivWithinAt φ (derivWithin φ (Icc a b) t) (Icc a b) (a + (t - a)) := by
    rw [add_sub_cancel]; exact (hφ t ht').hasDerivWithinAt
  have hg : HasDerivWithinAt (fun τ : ℝ ↦ a + τ) (1 : ℝ) (Icc 0 (b - a)) (t - a) :=
    ((hasDerivAt_id (t - a)).const_add a).hasDerivWithinAt
  have hmaps : MapsTo (fun τ : ℝ ↦ a + τ) (Icc 0 (b - a)) (Icc a b) := fun τ hτ ↦
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hcomp : HasDerivWithinAt (fun τ ↦ φ (a + τ)) ((1 : ℝ) • derivWithin φ (Icc a b) t)
      (Icc 0 (b - a)) (t - a) :=
    hd.scomp (t - a) hg hmaps
  rw [one_smul] at hcomp
  have h1 : derivWithin (fun τ ↦ φ (a + τ)) (Icc 0 (b - a)) (t - a) = derivWithin φ (Icc a b) t :=
    hcomp.derivWithin (uniqueDiffOn_Icc (by linarith) (t - a)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  rw [← h1]
  apply derivWithin_congr_set
  have hlt : t - a < b - a := by linarith [ht.2]
  filter_upwards [Iio_mem_nhds hlt] with y hy
  simp only [mem_Ici, mem_Icc, mem_Iio] at hy ⊢
  exact propext ⟨fun h ↦ ⟨h, hy.le⟩, fun h ↦ h.1⟩

/-- The velocity law commutes with one time derivative on the half-plane, for a jointly smooth
vorticity supported in a fixed disc of radius `R₀ < r₀`. -/
private theorem time_rates_force_good_leakSelf_ring_s_lit3_1_aux_v_dK1 (r₀ : ℝ)
    (K : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts r₀ K)
    (a b R₀ : ℝ) (hab : a < b) (hR : R₀ < r₀) (Om : ℝ → R2 → ℝ)
    (hOm : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Om z.1 z.2) (Icc a b ×ˢ univ))
    (hsupp : ∀ t ∈ Icc a b, tsupport (Om t) ⊆ Metric.closedBall (0 : R2) R₀) :
    (ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ derivWithin (fun s ↦ Om s z.2) (Icc a b) z.1)
      (Icc a b ×ˢ univ) ∧
      ∀ t ∈ Icc a b, tsupport (fun y ↦ derivWithin (fun s ↦ Om s y) (Icc a b) t) ⊆
        Metric.closedBall (0 : R2) R₀) ∧
    ∀ t ∈ Icc a b, ∀ z ∈ Ring3D.halfPlane r₀, ∀ i : Fin 2,
      derivWithin (fun s ↦ K (Om s) z i) (Icc a b) t =
        K (fun y ↦ derivWithin (fun s ↦ Om s y) (Icc a b) t) z i := by
  have hD : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ derivWithin (fun s ↦ Om s z.2) (Icc a b) z.1)
      (Icc a b ×ˢ univ) := by
    have h := Kit.contDiffOn_iteratedDerivWithin_slice_fst a b hab (fun z ↦ Om z.1 z.2) hOm 1
    simpa only [iteratedDerivWithin_one] using h
  have hDs : ∀ t ∈ Icc a b, tsupport (fun y ↦ derivWithin (fun s ↦ Om s y) (Icc a b) t) ⊆
      Metric.closedBall (0 : R2) R₀ := by
    intro t ht
    refine closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall
    by_contra hyB
    apply hy
    have hzero : ∀ s ∈ Icc a b, Om s y = 0 := fun s hs ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hyB (hsupp s hs h)
    change derivWithin (fun s ↦ Om s y) (Icc a b) t = 0
    have hc : derivWithin (fun s ↦ Om s y) (Icc a b) t =
        derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Icc a b) t :=
      derivWithin_congr (fun s hs ↦ hzero s hs) (hzero t ht)
    rw [hc]; simp
  refine ⟨⟨hD, hDs⟩, ?_⟩
  have hKO := pjw_s_pot_6_aux2_K_closed_era r₀ K hK a b R₀ hab hR Om hOm hsupp
  have hKD := pjw_s_pot_6_aux2_K_closed_era r₀ K hK a b R₀ hab hR _ hD hDs
  have hmap1 : ContDiff ℝ ∞ (fun z : ℝ × R2 ↦ (a + z.1, z.2)) :=
    (contDiff_const.add contDiff_fst).prodMk contDiff_snd
  have hOm1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Om (a + z.1) z.2) (Ico 0 (b - a) ×ˢ univ) := by
    refine hOm.comp hmap1.contDiffOn ?_
    intro z hz
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, mem_univ _⟩
  have hs1 : ∀ s ∈ Ico 0 (b - a), tsupport (Om (a + s)) ⊆ Metric.closedBall (0 : R2) R₀ :=
    fun s hs ↦
    hsupp (a + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hP := (hK.param (b - a) R₀ hR (fun s ↦ Om (a + s)) hOm1 hs1).2
  intro t ht z hz i
  have hsl : ∀ (F : ℝ × R2 → ℝ) (S : Set R2), ContDiffOn ℝ ∞ F (Icc a b ×ˢ S) → ∀ w ∈ S,
      ContDiffOn ℝ ∞ (fun s ↦ F (s, w)) (Icc a b) := by
    intro F S hF w hw
    exact hF.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun s hs ↦ ⟨hs, hw⟩
  have hcomp : ∀ i : Fin 2,
      ContDiffOn ℝ ∞ (fun z' : ℝ × R2 ↦ K (Om z'.1) z'.2 i) (Icc a b ×ˢ Ring3D.halfPlane r₀) :=
    fun i ↦ (contDiffOn_euclidean.1 hKO) i
  have hcompD : ∀ i : Fin 2,
      ContDiffOn ℝ ∞ (fun z' : ℝ × R2 ↦
        K (fun y ↦ derivWithin (fun s ↦ Om s y) (Icc a b) z'.1) z'.2 i)
      (Icc a b ×ˢ Ring3D.halfPlane r₀) := fun i ↦ (contDiffOn_euclidean.1 hKD) i
  have hLsm : ContDiffOn ℝ ∞ (fun s ↦ K (Om s) z i) (Icc a b) :=
    hsl (fun z' ↦ K (Om z'.1) z'.2 i) _ (hcomp i) z hz
  have hRct : ContinuousOn (fun t ↦
      K (fun y ↦ derivWithin (fun s ↦ Om s y) (Icc a b) t) z i) (Icc a b) :=
    (hsl (fun z' ↦ K (fun y ↦ derivWithin (fun s ↦ Om s y) (Icc a b) z'.1) z'.2 i) _ (hcompD i) z
      hz).continuousOn
  have hLct : ContinuousOn (derivWithin (fun s ↦ K (Om s) z i) (Icc a b)) (Icc a b) :=
    hLsm.continuousOn_derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
  have hIco : EqOn (derivWithin (fun s ↦ K (Om s) z i) (Icc a b))
      (fun t ↦ K (fun y ↦ derivWithin (fun s ↦ Om s y) (Icc a b) t) z i) (Ico a b) := by
    intro s hs
    have hτ : s - a ∈ Ico 0 (b - a) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h := hP (s - a) hτ z hz i
    have hL : pdt (fun τ y ↦ K (Om (a + τ)) y i) (s - a) z =
        derivWithin (fun s ↦ K (Om s) z i) (Icc a b) s := by
      unfold pdt
      exact time_rates_force_good_leakSelf_ring_s_lit3_1_aux_v_shift hab (fun s ↦ K (Om s) z i)
          (hLsm.differentiableOn (by norm_num)) s hs
    have hR' : (fun y ↦ pdt (fun τ ↦ Om (a + τ)) (s - a) y) = fun y ↦
        derivWithin (fun s ↦ Om s y) (Icc a b) s := by
      funext y
      unfold pdt
      exact time_rates_force_good_leakSelf_ring_s_lit3_1_aux_v_shift hab (fun s ↦ Om s y)
        ((Layer.timeRows_mul_fun_aux_tslice hab Om hOm y).differentiableOn (by norm_num)) s hs
    rw [hL, hR'] at h
    exact h
  exact Set.EqOn.of_subset_closure hIco hLct hRct Ico_subset_Icc_self
      (by rw [closure_Ico hab.ne]) ht

/-- The velocity law commutes with every iterated time derivative under the same hypotheses. -/
private theorem time_rates_force_good_leakSelf_ring_s_lit3_1_aux_v_dK (r₀ : ℝ)
    (K : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts r₀ K)
    (a b R₀ : ℝ) (hab : a < b) (hR : R₀ < r₀) :
    ∀ (j : ℕ) (Om : ℝ → R2 → ℝ), ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Om z.1 z.2) (Icc a b ×ˢ univ) →
      (∀ t ∈ Icc a b, tsupport (Om t) ⊆ Metric.closedBall (0 : R2) R₀) →
      (ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ iteratedDerivWithin j (fun s ↦ Om s z.2) (Icc a b) z.1)
        (Icc a b ×ˢ univ) ∧
        ∀ t ∈ Icc a b, tsupport (fun y ↦ iteratedDerivWithin j (fun s ↦ Om s y) (Icc a b) t) ⊆
          Metric.closedBall (0 : R2) R₀) ∧
      ∀ t ∈ Icc a b, ∀ z ∈ Ring3D.halfPlane r₀, ∀ i : Fin 2,
        iteratedDerivWithin j (fun s ↦ K (Om s) z i) (Icc a b) t =
          K (fun y ↦ iteratedDerivWithin j (fun s ↦ Om s y) (Icc a b) t) z i
  | 0, Om, hOm, hsupp => by
      refine ⟨⟨?_, fun t ht ↦ ?_⟩, fun t _ z _ i ↦ ?_⟩
      · simpa only [iteratedDerivWithin_zero] using hOm
      · simpa only [iteratedDerivWithin_zero] using hsupp t ht
      · simp only [iteratedDerivWithin_zero]
  | j + 1, Om, hOm, hsupp => by
      obtain ⟨⟨hD, hDs⟩, hid⟩ :=
        time_rates_force_good_leakSelf_ring_s_lit3_1_aux_v_dK1 r₀ K hK a b R₀ hab hR Om hOm hsupp
      obtain ⟨⟨hDj, hDjs⟩, hidj⟩ :=
        time_rates_force_good_leakSelf_ring_s_lit3_1_aux_v_dK r₀ K hK a b R₀ hab hR j _ hD hDs
      have e : ∀ (F : ℝ → ℝ) (t : ℝ), iteratedDerivWithin (j + 1) F (Icc a b) t =
          iteratedDerivWithin j (derivWithin F (Icc a b)) (Icc a b) t := fun F t ↦ by
        rw [iteratedDerivWithin_succ']
      refine ⟨⟨hDj.congr fun z _ ↦ by rw [e], fun t ht ↦ ?_⟩, fun t ht z hz i ↦ ?_⟩
      · have : (fun y ↦ iteratedDerivWithin (j + 1) (fun s ↦ Om s y) (Icc a b) t) =
            fun y ↦ iteratedDerivWithin j (fun s ↦ derivWithin (fun s ↦ Om s y) (Icc a b) s)
              (Icc a b) t := by
          grind
        rw [this]; exact hDjs t ht
      · rw [e, show (fun y ↦ iteratedDerivWithin (j + 1) (fun s ↦ Om s y) (Icc a b) t) =
            fun y ↦ iteratedDerivWithin j (fun s ↦ derivWithin (fun s ↦ Om s y) (Icc a b) s)
              (Icc a b) t from
            funext fun y ↦ e _ _]
        rw [← hidj t ht z hz i]
        apply iteratedDerivWithin_congr (fun s hs ↦ ?_) ht
        exact hid s hs z hz i

/-- A smooth cutoff of one variable, zero below `-15 r₀ / 16` and one above `-7 r₀ / 8`, with
bounded derivatives. -/
private theorem time_rates_force_good_leakSelf_ring_s_lit3_1_aux_v_cut1 (r₀ : ℝ) (hr₀ : 0 < r₀) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ u, u ≤ -(15 * r₀ / 16) → χ u = 0) ∧
    (∀ u, -(7 * r₀ / 8) ≤ u → χ u = 1) ∧
      ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ u, |iteratedDeriv n χ u| ≤ C := by
  set χ : ℝ → ℝ := fun u ↦ Real.smoothTransition ((16 * u + 15 * r₀) / r₀)
  have hs : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).add contDiff_const).div_const _)
  have h0 : ∀ u, u ≤ -(15 * r₀ / 16) → χ u = 0 := by
    intro u hu
    apply Real.smoothTransition.zero_of_nonpos
    rw [div_nonpos_iff]; right; constructor <;> nlinarith
  have h1 : ∀ u, -(7 * r₀ / 8) ≤ u → χ u = 1 := by
    intro u hu
    apply Real.smoothTransition.one_of_one_le
    rw [le_div_iff₀ hr₀]; nlinarith
  refine ⟨χ, hs, h0, h1, fun n ↦ ?_⟩
  obtain ⟨C₁, hC₁⟩ :=
    (isCompact_Icc (a := -(15 * r₀ / 16)) (b := -(7 * r₀ / 8))).exists_bound_of_continuousOn
    ((hs.continuous_iteratedDeriv n (by exact_mod_cast le_top)).continuousOn)
  refine ⟨max C₁ 1, le_max_of_le_right zero_le_one, fun u ↦ ?_⟩
  rcases lt_trichotomy u (-(15 * r₀ / 16)) with hlt | heq | hgt
  · have hev : χ =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with v hv using h0 v hv.le
    rw [hev.iteratedDeriv_eq n, iteratedDeriv_const]
    split_ifs <;> simp
  · have hu : u ∈ Icc (-(15 * r₀ / 16)) (-(7 * r₀ / 8)) := ⟨heq.symm.le, by rw [heq]; nlinarith⟩
    exact ((Real.norm_eq_abs _).symm.le.trans (hC₁ u hu)).trans (le_max_left _ _)
  · rcases le_or_gt u (-(7 * r₀ / 8)) with hle | hgt'
    · exact ((Real.norm_eq_abs _).symm.le.trans (hC₁ u ⟨hgt.le, hle⟩)).trans (le_max_left _ _)
    · have hev : χ =ᶠ[𝓝 u] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hgt'] with v hv using h1 v hv.le
      rw [hev.iteratedDeriv_eq n, iteratedDeriv_const]
      split_ifs <;> simp

/-- The radial coordinate as a continuous linear functional. -/
private theorem time_rates_force_good_leakSelf_ring_s_lit3_1_aux_v_proj1 :
    ∃ π₁ : R2 →L[ℝ] ℝ, ∀ z : R2, π₁ z = z 1 :=
  ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap, fun _z ↦ rfl⟩

/-- Partial derivatives of a function of the radial coordinate. -/
private theorem time_rates_force_good_leakSelf_ring_s_lit3_1_aux_v_coord_pd (h : ℝ → ℝ)
    (hh : ContDiff ℝ ∞ h) (i : Fin 2) (z : R2) :
    ∂[i] (fun z : R2 ↦ h (z 1)) z = if i = 1 then deriv h (z 1) else 0 := by
  obtain ⟨π₁, hπ⟩ := time_rates_force_good_leakSelf_ring_s_lit3_1_aux_v_proj1
  have hfun : (fun z : R2 ↦ h (z 1)) = h ∘ π₁ := by funext z; simp [hπ]
  have hd : HasDerivAt h (deriv h (z 1)) (π₁ z) := by
    rw [hπ]; exact ((hh.differentiable (by simp)) (z 1)).hasDerivAt
  have hF : HasFDerivAt (h ∘ π₁) (deriv h (z 1) • π₁) z := hd.comp_hasFDerivAt z π₁.hasFDerivAt
  unfold PDE.partialDeriv
  rw [hfun, hF.fderiv, smul_apply, hπ, smul_eq_mul]
  fin_cases i <;> simp

/-- Iterated partial derivatives of a function of the radial coordinate: the derivative of `χ` for
purely radial words and zero otherwise. -/
private theorem time_rates_force_good_leakSelf_ring_s_lit3_1_aux_v_coord_iter (χ : ℝ → ℝ)
    (hχ : ContDiff ℝ ∞ χ) :
    ∀ (w : List (Fin 2)), iteratedPartialDeriv w (fun z : R2 ↦ χ (z 1)) =
      fun z ↦ if (∀ i ∈ w, i = 1) then iteratedDeriv w.length χ (z 1) else 0
  | [] => by funext z; change χ (z 1) = _; simp
  | i :: w => by
      have ih := time_rates_force_good_leakSelf_ring_s_lit3_1_aux_v_coord_iter χ hχ w
      change ∂[i] (iteratedPartialDeriv w (fun z : R2 ↦ χ (z 1))) = _
      rw [ih]
      by_cases hw : ∀ i' ∈ w, i' = 1
      · have e : (fun z : R2 ↦ if (∀ i' ∈ w, i' = 1) then iteratedDeriv w.length χ (z 1) else 0) =
            fun z : R2 ↦ iteratedDeriv w.length χ (z 1) := by funext z; rw [ite_eq_left hw]
        rw [e]
        funext z
        have hg : ContDiff ℝ ∞ (iteratedDeriv w.length χ) := by
          rw [iteratedDeriv_eq_iterate]; exact hχ.iterate_deriv _
        rw [time_rates_force_good_leakSelf_ring_s_lit3_1_aux_v_coord_pd _ hg i z]
        by_cases hi : i = 1
        · subst hi
          have hall : ∀ i' ∈ (1 : Fin 2) :: w, i' = 1 := by grind
          rw [ite_eq_left rfl, ite_eq_left hall, List.length_cons, iteratedDeriv_succ]
        · have hnot : ¬ ∀ i' ∈ i :: w, i' = 1 := fun h ↦ hi (h i List.mem_cons_self)
          rw [ite_eq_right hi, ite_eq_right hnot]
      · have e : (fun z : R2 ↦ if (∀ i' ∈ w, i' = 1) then iteratedDeriv w.length χ (z 1) else 0) =
            fun _ ↦ (0 : ℝ) := by
          grind
        rw [e]
        funext z
        have hnot : ¬ (∀ i' ∈ i :: w, i' = 1) := fun h ↦ hw fun i' hi' ↦
            h i' (List.mem_cons_of_mem _ hi')
        rw [ite_eq_right hnot]
        unfold PDE.partialDeriv; simp

/-- The radial cutoff as a smooth function of the plane with bounded derivatives. -/
private theorem time_rates_force_good_leakSelf_ring_s_lit3_1_aux_v_cut2 (r₀ : ℝ) (hr₀ : 0 < r₀) :
    ∃ χ₂ : R2 → ℝ, ContDiff ℝ ∞ χ₂ ∧ (∀ z : R2, z 1 ≤ -(15 * r₀ / 16) → χ₂ z = 0) ∧
      (∀ z : R2, -(7 * r₀ / 8) ≤ z 1 → χ₂ z = 1) ∧
      ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ w : List (Fin 2), w.length ≤ k →
      ∀ z, |iteratedPartialDeriv w χ₂ z| ≤ C := by
  obtain ⟨χ, hχ, h0, h1, hb⟩ := time_rates_force_good_leakSelf_ring_s_lit3_1_aux_v_cut1 r₀ hr₀
  obtain ⟨π₁, hπ⟩ := time_rates_force_good_leakSelf_ring_s_lit3_1_aux_v_proj1
  refine ⟨fun z ↦ χ (z 1), ?_, fun z hz ↦ h0 _ hz, fun z hz ↦ h1 _ hz, fun k ↦ ?_⟩
  · have : (fun z : R2 ↦ χ (z 1)) = χ ∘ π₁ := by funext z; simp [hπ]
    rw [this]; exact hχ.comp π₁.contDiff
  choose C hC0 hC using hb
  refine ⟨∑ n ∈ Finset.range (k + 1), C n, Finset.sum_nonneg fun n _ ↦ hC0 n, fun w hw z ↦ ?_⟩
  rw [time_rates_force_good_leakSelf_ring_s_lit3_1_aux_v_coord_iter χ hχ w]
  have hle : C w.length ≤ ∑ n ∈ Finset.range (k + 1), C n :=
    Finset.single_le_sum (fun n _ ↦ hC0 n) (Finset.mem_range.mpr (by omega))
  simp only
  split_ifs
  · exact (hC w.length (z 1)).trans hle
  · rw [abs_zero]; exact (hC0 _).trans hle

/-- A function smooth on an open set agrees near each point with a globally smooth function. -/
private theorem time_rates_force_good_leakSelf_ring_s_lit3_1_aux_v_localize {S : Set R2}
    (hS : IsOpen S)
    {h : R2 → ℝ} (hh : ContDiffOn ℝ ∞ h S)
    {z : R2} (hz : z ∈ S) : ∃ h' : R2 → ℝ, ContDiff ℝ ∞ h' ∧ h' =ᶠ[𝓝 z] h := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hS z hz
  let ρ : ContDiffBump z := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hρs : tsupport (ρ : R2 → ℝ) ⊆ S := by
    rw [ρ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change ε / 2 < ε; linarith)).trans hball
  refine ⟨fun y ↦ ρ y * h y, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ S
    · exact ρ.contDiff.contDiffAt.mul (hh.contDiffAt (hS.mem_nhds hy))
    · have hy' : y ∉ tsupport (ρ : R2 → ℝ) := fun h' ↦ hy (hρs h')
      have hev : (fun y ↦ ρ y * h y) =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [(notMem_tsupport_iff_eventuallyEq.1 hy')] with y' hy'
        rw [hy']; simp
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hone : ∀ᶠ y in 𝓝 z, ρ y = 1 := by
      filter_upwards [Metric.closedBall_mem_nhds z (show (0 : ℝ) < ε / 4 by positivity)] with y hy
      exact ρ.one_of_mem_closedBall hy
    filter_upwards [hone] with y hy
    rw [hy, one_mul]

/-- Leibniz bound on an open set: `2 ^ n A Bc`. -/
private theorem time_rates_force_good_leakSelf_ring_s_lit3_1_aux_v_leibnizOn {S : Set R2}
    (hS : IsOpen S)
    (n : ℕ) {f h : R2 → ℝ} {A Bc : ℝ}
    (hf : ContDiff ℝ ∞ f) (hh : ContDiffOn ℝ ∞ h S) (hA : 0 ≤ A) (hB : 0 ≤ Bc)
    (hfb : ∀ v : List (Fin 2), v.length ≤ n → ∀ y, |iteratedPartialDeriv v f y| ≤ A)
    (hhb : ∀ v : List (Fin 2), v.length ≤ n → ∀ y ∈ S, |iteratedPartialDeriv v h y| ≤ Bc) :
    ∀ w : List (Fin 2), w.length ≤ n → ∀ z ∈ S, |iteratedPartialDeriv w (fun y ↦ f y * h y) z| ≤
      2 ^ n * A * Bc := by
  intro w hw z hz
  obtain ⟨h', hh', hev⟩ := time_rates_force_good_leakSelf_ring_s_lit3_1_aux_v_localize hS hh hz
  obtain ⟨U, hU, _, hzU⟩ : ∃ U : Set R2, (∀ y ∈ U, h' =ᶠ[𝓝 y] h) ∧ IsOpen U ∧ z ∈ U := by
    obtain ⟨U, hUsub, hUo, hzU⟩ := mem_nhds_iff.1 hev.eventually_nhds
    exact ⟨U, fun y hy ↦ hUsub hy, hUo, hzU⟩
  have hB' : ∀ v : List (Fin 2), v.length ≤ n → ∀ y ∈ U ∩ S, |iteratedPartialDeriv v h' y| ≤
      Bc * (1 : ℝ) ^ v.length := by
    intro v hv y hy
    rw [one_pow, mul_one, pjw_s_pot_6_aux10_iter_congr_pt (hU y hy.1) v]
    exact hhb v hv y hy.2
  have hA' : ∀ v : List (Fin 2), v.length ≤ n → ∀ y ∈ U ∩ S, |iteratedPartialDeriv v f y| ≤
      A * (1 : ℝ) ^ v.length :=
    fun v hv y _ ↦ by rw [one_pow, mul_one]; exact hfb v hv y
  have hp := Layer.abs_iteratedPartialDeriv_mul_le_pow_pow (U ∩ S) n f h' A Bc 1 hf hh' hA
      hB le_rfl hA' hB'
      w hw z ⟨hzU, hz⟩
  rw [one_pow, mul_one] at hp
  have hev2 : (fun y ↦ f y * h y) =ᶠ[𝓝 z] fun y ↦ f y * h' y := by
    filter_upwards [hev] with y hy; rw [hy]
  rw [pjw_s_pot_6_aux10_iter_congr_pt hev2 w]
  exact hp

/-- The core disc lies in the half-plane `r > 0`. -/
private theorem time_rates_force_good_leakSelf_ring_s_lit3_1_aux_v_ball_half (rg : RingGeom) :
    Metric.closedBall (0 : R2) rg.R₀ ⊆ Ring3D.halfPlane rg.r₀ := by
  intro y hy
  have hR : rg.R₀ < rg.r₀ := by have := rg.R₀_le; have := rg.r₀_pos; linarith
  have h1 : |y 1| ≤ ‖y‖ := by rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le y 1
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  change -rg.r₀ < y 1
  have := neg_abs_le (y 1)
  linarith

/-- A globally smooth cutoff version `W` of a velocity component, equal to it where
`x 1 ≥ -7 r₀ / 8`, with time rows `CK A Θ ^ j Λ ^ k`. -/
private theorem time_rates_force_good_leakSelf_ring_s_lit3_1_aux_v_Ktilde (rg : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts rg.r₀ Kop)
    (J Kx : ℕ) : ∃ CK : ℝ, 0 ≤ CK ∧ ∀ {a b : ℝ}, a < b → ∀ (Om : ℝ → R2 → ℝ),
      Layer.EnvSmooth (Icc a b) Om →
      (∀ t ∈ Icc a b, tsupport (Om t) ⊆ Metric.closedBall (0 : R2) rg.R₀) →
      ∀ (A Θ Λ : ℝ), 0 ≤ A → 0 ≤ Θ → 0 ≤ Λ →
      (∀ j ≤ J, ∀ k, j + k ≤ J + Kx → ∀ s ∈ Icc a b,
        Analysis.cnorm k (fun y ↦ iteratedDerivWithin j (fun s' ↦ Om s' y) (Icc a b) s) ≤
          ENNReal.ofReal (A * Θ ^ j * Λ ^ k)) →
      ∀ i : Fin 2, ∃ W : ℝ → R2 → ℝ, Layer.EnvSmooth (Icc a b) W ∧
        (∀ s ∈ Icc a b, ∀ z : R2, -(7 * rg.r₀ / 8) ≤ z 1 → W s z = Kop (Om s) z i) ∧
        (∀ j ≤ J, ∀ k, j + k ≤ J + Kx → ∀ s ∈ Icc a b,
          Analysis.cnorm k (fun z ↦ iteratedDerivWithin j (fun s' ↦ W s' z) (Icc a b) s) ≤
            ENNReal.ofReal (CK * A * Θ ^ j * Λ ^ k)) := by
  have hr₀ := rg.r₀_pos
  have hR : rg.R₀ < rg.r₀ := by have := rg.R₀_le; linarith
  obtain ⟨χ₂, hχs, hχ0, hχ1, hχb⟩ :=
    time_rates_force_good_leakSelf_ring_s_lit3_1_aux_v_cut2 rg.r₀ hr₀
  obtain ⟨Cχ, hCχ0, hCχ⟩ := hχb (J + Kx)
  choose Cb hCb using fun m ↦ hK.cbound rg.R₀ hR m
  set CKb : ℝ := ∑ m ∈ Finset.range (J + Kx + 1), (Cb m : ℝ)
  have hCbm : ∀ m ≤ J + Kx, (Cb m : ℝ) ≤ CKb := fun m hm ↦
    Finset.single_le_sum (fun m _ ↦ (Cb m).coe_nonneg) (Finset.mem_range.mpr (by omega))
  have hHo := Ring3D.s_cyl_4_aux_ce_open rg.r₀
  obtain ⟨π₁, hπ⟩ := time_rates_force_good_leakSelf_ring_s_lit3_1_aux_v_proj1
  refine ⟨2 ^ (J + Kx) * Cχ * CKb, by positivity, ?_⟩
  intro a b hab Om hOm hsupp A Θ Λ hA hΘ hΛ hrows i
  have hU := uniqueDiffOn_Icc hab
  have hKO := pjw_s_pot_6_aux2_K_closed_era rg.r₀ Kop hK a b rg.R₀ hab hR Om hOm hsupp
  have hKOi : ContDiffOn ℝ ∞ (fun p : ℝ × R2 ↦ Kop (Om p.1) p.2 i)
      (Icc a b ×ˢ Ring3D.halfPlane rg.r₀) :=
    (contDiffOn_piLp (𝕜 := ℝ) 2).mp hKO i
  set W : ℝ → R2 → ℝ := fun s z ↦ χ₂ z * Kop (Om s) z i with hWdef
  refine ⟨W, ?_, fun s _ z hz ↦ by rw [hWdef]; simp only; rw [hχ1 z hz, one_mul], ?_⟩
  · intro p hp
    by_cases hz : -rg.r₀ < p.2 1
    · have hmem : Icc a b ×ˢ Ring3D.halfPlane rg.r₀ ∈ 𝓝[Icc a b ×ˢ univ] p := by
        refine mem_nhdsWithin.mpr ⟨univ ×ˢ Ring3D.halfPlane rg.r₀, isOpen_univ.prod hHo,
            ⟨mem_univ _, hz⟩, ?_⟩
        rintro q ⟨⟨-, hq2⟩, hq1, -⟩
        exact ⟨hq1, hq2⟩
      have h1 : ContDiffWithinAt ℝ ∞ (fun q : ℝ × R2 ↦ χ₂ q.2 * Kop (Om q.1) q.2 i)
          (Icc a b ×ˢ Ring3D.halfPlane rg.r₀) p :=
        (hχs.comp contDiff_snd).contDiffAt.contDiffWithinAt.mul (hKOi p ⟨hp.1, hz⟩)
      exact h1.mono_of_mem_nhdsWithin hmem
    · have hlt : p.2 1 < -(15 * rg.r₀ / 16) := by push Not at hz; linarith
      have hopen : IsOpen {q : ℝ × R2 | π₁ q.2 < -(15 * rg.r₀ / 16)} :=
        isOpen_lt (π₁.continuous.comp continuous_snd) continuous_const
      have hev : (fun q : ℝ × R2 ↦ W q.1 q.2) =ᶠ[𝓝[Icc a b ×ˢ univ] p] fun _ ↦ 0 := by
        refine Filter.eventually_of_mem
            (mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds (by simpa [hπ] using hlt))) ?_
        intro q hq
        have hq' : q.2 1 ≤ -(15 * rg.r₀ / 16) := by
          have := hq; simp only [mem_ofPred_eq, hπ] at this; exact this.le
        change χ₂ q.2 * Kop (Om q.1) q.2 i = 0
        rw [hχ0 q.2 hq', zero_mul]
      exact contDiffWithinAt_const.congr_of_eventuallyEq hev
          (by change χ₂ p.2 * _ = (0 : ℝ); rw [hχ0 p.2 hlt.le, zero_mul])
  · intro j hj k hk s hs
    obtain ⟨⟨_, hDjs⟩, hid⟩ :=
      time_rates_force_good_leakSelf_ring_s_lit3_1_aux_v_dK rg.r₀ Kop hK a b rg.R₀ hab
          hR j Om hOm hsupp
    set Omj : R2 → ℝ := fun y ↦ iteratedDerivWithin j (fun s' ↦ Om s' y) (Icc a b) s
    have hOmjs : ContDiff ℝ ∞ Omj := Layer.timeRows_mul_fun_aux_xsmooth hab Om hOm j s hs
    have hOmjsupp : tsupport Omj ⊆ Metric.closedBall (0 : R2) rg.R₀ := hDjs s hs
    have hOmjc : HasCompactSupport Omj :=
      (isCompact_closedBall (0 : R2) rg.R₀).of_isClosed_subset (isClosed_tsupport _) hOmjsupp
    have hadm : Ring3D.AdmSrc rg.r₀ Omj :=
      ⟨hOmjs, hOmjc, hOmjsupp.trans
          (time_rates_force_good_leakSelf_ring_s_lit3_1_aux_v_ball_half rg)⟩
    set h : R2 → ℝ := fun z ↦ Kop Omj z i
    have hhs : ContDiffOn ℝ ∞ h (Ring3D.halfPlane rg.r₀) :=
      (contDiffOn_piLp (𝕜 := ℝ) 2).mp (hK.smooth Omj hadm) i
    have hslice : ∀ z ∈ Ring3D.halfPlane rg.r₀,
        ContDiffOn ℝ ∞ (fun s' ↦ Kop (Om s') z i) (Icc a b) := fun z hz ↦
      hKOi.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun s' hs' ↦ ⟨hs', hz⟩
    have efun : (fun z ↦ iteratedDerivWithin j (fun s' ↦ W s' z) (Icc a b) s) = fun z ↦
        χ₂ z * h z := by
      funext z
      by_cases hz : z ∈ Ring3D.halfPlane rg.r₀
      · change iteratedDerivWithin j (fun s' ↦ χ₂ z * Kop (Om s') z i) (Icc a b) s =
            χ₂ z * Kop Omj z i
        rw [iteratedDerivWithin_const_mul hs hU (χ₂ z)
            (((hslice z hz) s hs).of_le (by exact_mod_cast le_top)),
          hid s hs z hz i]
      · have hz' : z 1 ≤ -(15 * rg.r₀ / 16) := by
          have : ¬ (-rg.r₀ < z 1) := hz
          push Not at this; linarith
        have e0 : (fun s' ↦ W s' z) = fun _ ↦ 0 := by grind
        rw [e0, Analysis.iteratedDerivWithin_zero_fun,
            hχ0 z hz', zero_mul]
    rw [efun]
    have hBc : Analysis.cnormOn (Ring3D.halfPlane rg.r₀) k h ≤
        ENNReal.ofReal ((Cb k : ℝ) * (A * Θ ^ j * Λ ^ k)) := by
      have h2 := hCb k Omj ⟨hOmjs, hOmjc, hOmjsupp⟩ i
      rw [BoussinesqBlowup.cnorm, Analysis.cnormOn_univ] at h2
      refine h2.trans ?_
      rw [ENNReal.ofReal_mul (Cb k).coe_nonneg, ENNReal.ofReal_coe_nnreal]
      exact mul_le_mul_right (hrows j hj k hk s hs) _
    have hX0 : 0 ≤ (Cb k : ℝ) * (A * Θ ^ j * Λ ^ k) := by positivity
    have hpt : ∀ w : List (Fin 2), w.length ≤ k →
        ∀ z, |iteratedPartialDeriv w (fun z ↦ χ₂ z * h z) z| ≤
        2 ^ k * Cχ * ((Cb k : ℝ) * (A * Θ ^ j * Λ ^ k)) := by
      intro w hw z
      by_cases hz : z ∈ Ring3D.halfPlane rg.r₀
      · exact time_rates_force_good_leakSelf_ring_s_lit3_1_aux_v_leibnizOn hHo k hχs hhs hCχ0 hX0
            (fun v hv y ↦ hCχ v (by omega) y)
          (fun v hv y hy ↦ Evolution.abs_iterPartial_le_of_cnormOn hX0 hBc v hv y hy) w hw z hz
      · have hz' : z 1 < -(15 * rg.r₀ / 16) := by
          have : ¬ (-rg.r₀ < z 1) := hz
          push Not at this; linarith
        have hopen : IsOpen {y : R2 | π₁ y < -(15 * rg.r₀ / 16)} :=
          isOpen_lt π₁.continuous continuous_const
        have hev : (fun y ↦ χ₂ y * h y) =ᶠ[𝓝 z] fun _ ↦ 0 := by
          refine Filter.eventually_of_mem (hopen.mem_nhds (by simpa [hπ] using hz')) fun y hy ↦ ?_
          have hy' : y 1 ≤ -(15 * rg.r₀ / 16) := by
            have := hy; simp only [mem_ofPred_eq, hπ] at this; exact this.le
          change χ₂ y * h y = 0
          rw [hχ0 y hy', zero_mul]
        rw [pjw_s_pot_6_aux10_iter_congr_pt hev w,
            Analysis.iterPartial_zero]
        simp only [abs_zero]
        positivity
    refine (Analysis.cnorm_le_of_forall_le hpt).trans (ENNReal.ofReal_le_ofReal ?_)
    have h2k : (2 : ℝ) ^ k ≤ 2 ^ (J + Kx) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hCk := hCbm k (by omega)
    calc 2 ^ k * Cχ * ((Cb k : ℝ) * (A * Θ ^ j * Λ ^ k))
        ≤ 2 ^ (J + Kx) * Cχ * (CKb * (A * Θ ^ j * Λ ^ k)) := by gcongr
      _ = 2 ^ (J + Kx) * Cχ * CKb * A * Θ ^ j * Λ ^ k := by ring

/-- The `C^k` norm on an open set of a function equal there to another is at most the global norm of
the other. -/
private theorem time_rates_force_good_leakSelf_ring_s_lit3_1_aux_v_cnormOn_congr {U : Set R2}
    (hU : IsOpen U) (k : ℕ) {F₁ F₂ : R2 → ℝ}
    (h : ∀ x ∈ U, F₁ x = F₂ x) : Analysis.cnormOn U k F₁ ≤ Analysis.cnorm k F₂ := by
  unfold Analysis.cnormOn Analysis.cnorm
  refine iSup₂_le fun w hw ↦ iSup₂_le fun x hx ↦ ?_
  have hev : F₁ =ᶠ[𝓝 x] F₂ := Filter.eventually_of_mem (hU.mem_nhds hx) h
  rw [pjw_s_pot_6_aux10_iter_congr_pt hev w]
  exact le_iSup₂_of_le w hw (le_iSup (fun y ↦ (‖iteratedPartialDeriv w F₂ y‖₊ : ℝ≥0∞)) x)

/-- Time rows of the velocity law at a moving node: on the half-plane `x 1 > -3 r₀ / 4` the `n`-th
time derivative has `C^k` norm at most `C A ((1 + 2 ^ (J + Kx + 2) Ξc Λ) ^ J)² Θ ^ n Λ ^ k`. -/
theorem time_rates_force_good_leakSelf_ring_s_lit3_1_aux_v_KN_movingNode_cnorm_rows (rg : RingGeom)
    (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts rg.r₀ Kop) (J Kx : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a b : ℝ}, a < b → ∀ (xc : ℝ → R2), ContDiffOn ℝ ∞ xc (Icc a b) →
      (∀ s ∈ Icc a b, ‖xc s‖ ≤ rg.R₀ / 2) →
      ∀ (F : ℝ → R2 → ℝ), Layer.EnvSmooth (Icc a b) F →
      (∀ s ∈ Icc a b, tsupport (F s) ⊆ Metric.closedBall (0 : R2) (rg.R₀ / 2)) →
      ∀ (A Θ Λ Ξc : ℝ), 0 ≤ A → 0 ≤ Θ → 0 ≤ Λ → 0 ≤ Ξc →
      (∀ j ≤ J, ∀ k, j + k ≤ J + Kx → ∀ s ∈ Icc a b,
        Analysis.cnorm k (fun y ↦ iteratedDerivWithin j (fun s' ↦ F s' y) (Icc a b) s) ≤
          ENNReal.ofReal (A * Θ ^ j * Λ ^ k)) →
      (∀ i, 1 ≤ i → i ≤ J → ∀ s ∈ Icc a b, ‖iteratedDerivWithin i xc (Icc a b) s‖ ≤ Ξc * Θ ^ i) →
      ∀ n ≤ J, ∀ k, n + k ≤ J + Kx → ∀ t ∈ Icc a b, ∀ i : Fin 2,
        Analysis.cnormOn (Ring3D.halfPlane (3 * rg.r₀ / 4)) k
            (fun x ↦ iteratedDerivWithin n (fun s ↦ KN Kop (xc s) (F s) x i) (Icc a b) t) ≤
          ENNReal.ofReal (C * A * ((1 + 2 ^ (J + Kx + 2) * Ξc * Λ) ^ J) ^ 2 * Θ ^ n * Λ ^ k) := by
  obtain ⟨CK, hCK0, hCK⟩ := time_rates_force_good_leakSelf_ring_s_lit3_1_aux_v_Ktilde rg Kop hK J Kx
  refine ⟨CK, hCK0, ?_⟩
  intro a b hab xc hxc hxcN F hF hFsupp A Θ Λ Ξc hA hΘ0 hΛ0 hΞc0 hrows hpath n hn k hk t ht i
  have hR4 := rg.R₀_le
  have hpathC : ∀ (c : ℝ → R2), ContDiffOn ℝ ∞ c (Icc a b) → (c = xc ∨ c = fun s ↦ -xc s) →
      ∀ i', 1 ≤ i' → i' ≤ J → ∀ s ∈ Icc a b, ∀ m : Fin 2,
        |iteratedDerivWithin i' (fun s' ↦ c s' m) (Icc a b) s| ≤ Ξc * Θ ^ i' := by
    intro c hc hcase i' hi' hij s hs' m
    rw [BoussinesqBlowup.Layer.duhamelNodeVec_rows_aux_coord hab c hc m i' hs']
    have hnorm : ‖iteratedDerivWithin i' c (Icc a b) s‖ =
        ‖iteratedDerivWithin i' xc (Icc a b) s‖ := by
      rcases hcase with rfl | rfl
      · rfl
      · rw [show (fun s ↦ -xc s) = -xc from rfl, iteratedDerivWithin_neg, norm_neg]
    have h1 : |(iteratedDerivWithin i' c (Icc a b) s) m| ≤
        ‖iteratedDerivWithin i' c (Icc a b) s‖ := by
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ m
    rw [hnorm] at h1
    exact h1.trans (hpath i' hi' hij s hs')
  set cneg : ℝ → R2 := fun s ↦ -xc s with hcneg
  have hcnegs : ContDiffOn ℝ ∞ cneg (Icc a b) := hxc.neg
  obtain ⟨Om, hOm⟩ : ∃ Om : ℝ → R2 → ℝ, Om = fun s y ↦ F s (cneg s + y) := ⟨_, rfl⟩
  have hOmE : Layer.EnvSmooth (Icc a b) Om := by
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (z.1, cneg z.1 + z.2)) (Icc a b ×ˢ univ) :=
      contDiffOn_fst.prodMk ((hcnegs.comp contDiffOn_fst fun z hz ↦ hz.1).add contDiffOn_snd)
    rw [hOm]; exact hF.comp h1 fun z hz ↦ ⟨hz.1, mem_univ _⟩
  have hOmsupp : ∀ s ∈ Icc a b, tsupport (Om s) ⊆ Metric.closedBall (0 : R2) rg.R₀ := by
    intro s hs'
    rw [hOm]
    refine closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall
    have hy' : cneg s + y ∈ tsupport (F s) := subset_tsupport _ hy
    have h1 : ‖cneg s + y‖ ≤ rg.R₀ / 2 := by
      have := hFsupp s hs' hy'; rwa [Metric.mem_closedBall, dist_zero_right] at this
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖y‖ = ‖(cneg s + y) + xc s‖ := by rw [hcneg]; simp
      _ ≤ ‖cneg s + y‖ + ‖xc s‖ := norm_add_le _ _
      _ ≤ rg.R₀ := by linarith [hxcN s hs']
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 1 + 2 ^ (J + Kx + 2) * Ξc * Λ := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by cas
  have hrowsOm : ∀ q ≤ J, ∀ m, q + m ≤ J + Kx → ∀ s ∈ Icc a b,
      Analysis.cnorm m (fun y ↦ iteratedDerivWithin q (fun s' ↦ Om s' y) (Icc a b) s) ≤
        ENNReal.ofReal ((A * E ^ J) * Θ ^ q * Λ ^ m) := by
    intro q hq m hbm s hs'
    have h := timeRows_movingSource_ring_s_cyl_8_aux_shiftRows hab cneg hcnegs Kx Ξc Θ Λ hΞc0 hΘ0
        hΛ0 q F J A hA hF hrows
      (hpathC cneg hcnegs (Or.inr rfl)) hq m hbm s hs'
    rw [hOm]
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← hE]
    have : E ^ q ≤ E ^ J := pow_le_pow_right₀ hE1 hq
    calc A * E ^ q * Θ ^ q * Λ ^ m ≤ A * E ^ J * Θ ^ q * Λ ^ m := by gcongr
      _ = _ := by ring
  obtain ⟨W, hWE, hWeq, hWrows⟩ :=
    hCK hab Om hOmE hOmsupp (A * E ^ J) Θ Λ (by positivity) hΘ0 hΛ0 hrowsOm i
  have hrowsW : ∀ q ≤ J, ∀ m, q + m ≤ J + Kx → ∀ s ∈ Icc a b,
      Analysis.cnorm m (fun z ↦ iteratedDerivWithin q (fun s' ↦ W s' z) (Icc a b) s) ≤
        ENNReal.ofReal ((CK * (A * E ^ J)) * Θ ^ q * Λ ^ m) :=
    fun q hq m hbm s hs' ↦ (hWrows q hq m hbm s hs').trans (le_of_eq (by ring_nf))
  have hout := timeRows_movingSource_ring_s_cyl_8_aux_shiftRows hab xc hxc Kx Ξc Θ Λ hΞc0 hΘ0 hΛ0 n
      W J (CK * (A * E ^ J))
    (by positivity) hWE hrowsW (hpathC xc hxc (Or.inl rfl)) hn k hk t ht
  rw [← hE] at hout
  have hUo := Ring3D.s_cyl_4_aux_ce_open (3 * rg.r₀ / 4)
  have hagree : ∀ x ∈ Ring3D.halfPlane (3 * rg.r₀ / 4),
      iteratedDerivWithin n (fun s ↦ KN Kop (xc s) (F s) x i) (Icc a b) t =
        iteratedDerivWithin n (fun s' ↦ W s' (xc s' + x)) (Icc a b) t := by
    intro x hx
    apply iteratedDerivWithin_congr _ ht
    intro s hs'
    have hx1 : -(3 * rg.r₀ / 4) < x 1 := hx
    have hc1 : |xc s 1| ≤ rg.R₀ / 2 := by
      rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le _ 1).trans (hxcN s hs')
    have hz : -(7 * rg.r₀ / 8) ≤ (xc s + x) 1 := by
      rw [PiLp.add_apply]
      have := neg_abs_le (xc s 1)
      linarith
    change KN Kop (xc s) (F s) x i = W s (xc s + x)
    rw [hWeq s hs' (xc s + x) hz]
    have hfun : (fun y ↦ F s (y - xc s)) = Om s := by
      rw [hOm]; funext y; simp only [hcneg]; rw [neg_add_eq_sub]
    change Kop (fun y ↦ F s (y - xc s)) (xc s + x) i = Kop (Om s) (xc s + x) i
    rw [hfun]
  rw [← hE]
  refine (time_rates_force_good_leakSelf_ring_s_lit3_1_aux_v_cnormOn_congr hUo k hagree).trans
      (hout.trans (ENNReal.ofReal_le_ofReal ?_))
  have : E ^ n ≤ E ^ J := pow_le_pow_right₀ hE1 hn
  calc CK * (A * E ^ J) * E ^ n * Θ ^ n * Λ ^ k ≤
        CK * (A * E ^ J) * E ^ J * Θ ^ n * Λ ^ k := by gcongr
    _ = CK * A * (E ^ J) ^ 2 * Θ ^ n * Λ ^ k := by ring

/-- `(L + Cb Λ ^ Cb L σ) ^ j' ≤ (2 Cb) ^ n Λ ^ ((Cb + Cg) n) L ^ j'` for `σ ≤ Λ ^ Cg`. -/
private theorem time_rates_fields_ring_s_root_1_aux_absorb (L Λ σ Cb Cg : ℝ) (j' n : ℕ)
    (hL : 1 ≤ L) (hΛ : 1 ≤ Λ) (hσ0 : 0 ≤ σ) (hσ : σ ≤ Λ ^ Cg) (hCb : 1 ≤ Cb) (hCg : 0 ≤ Cg)
    (hjn : j' ≤ n) :
    (L + (Cb * Λ ^ Cb * L) * σ) ^ j' ≤ (2 * Cb) ^ n * Λ ^ ((Cb + Cg) * n) * L ^ j' := by
  have hΛ0 : 0 < Λ := by linarith
  have hpow1 : 1 ≤ Λ ^ (Cb + Cg) := Real.one_le_rpow hΛ (by linarith)
  have hD1 : 1 ≤ 2 * Cb * Λ ^ (Cb + Cg) := by nlinarith
  have hstep : L + (Cb * Λ ^ Cb * L) * σ ≤ L * (2 * Cb * Λ ^ (Cb + Cg)) := by
    have h1 : Cb * Λ ^ Cb * σ ≤ Cb * Λ ^ (Cb + Cg) := by
      rw [Real.rpow_add hΛ0]
      have : Λ ^ Cb * σ ≤ Λ ^ Cb * Λ ^ Cg := by gcongr
      nlinarith [Real.rpow_nonneg hΛ0.le Cb]
    have h2 : L + (Cb * Λ ^ Cb * L) * σ = L * (1 + Cb * Λ ^ Cb * σ) := by ring
    rw [h2]
    have hone : 1 ≤ Cb * Λ ^ (Cb + Cg) := by nlinarith
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    linarith
  have hbase0 : 0 ≤ L + (Cb * Λ ^ Cb * L) * σ := by positivity
  calc (L + (Cb * Λ ^ Cb * L) * σ) ^ j' ≤
        (L * (2 * Cb * Λ ^ (Cb + Cg))) ^ j' := pow_le_pow_left₀ hbase0 hstep j'
    _ = L ^ j' * (2 * Cb * Λ ^ (Cb + Cg)) ^ j' := mul_pow _ _ _
    _ ≤ L ^ j' * (2 * Cb * Λ ^ (Cb + Cg)) ^ n := by
        gcongr
    _ = (2 * Cb) ^ n * Λ ^ ((Cb + Cg) * n) * L ^ j' := by
        rw [mul_pow, ← Real.rpow_mul_natCast hΛ0.le]
        ring

/-- Final arithmetic of the field time rates. -/
private theorem time_rates_fields_ring_s_root_1_aux_final (A eA E X Cc Ce Λ P Q T : ℝ)
    (hΛ : 1 ≤ Λ) (hA : 0 ≤ A) (hT : 0 ≤ T) (hQ : 0 ≤ Q) (hCc : 0 ≤ Cc)
    (hP : P ≤ E * Λ ^ X * Q) (hAE : A * E ≤ Cc) (heX : eA + X ≤ Ce) :
    A * Λ ^ eA * P * T ≤ Cc * Λ ^ Ce * Q * T := by
  have hΛ0 : 0 < Λ := by linarith
  have h1 : A * Λ ^ eA * P ≤ A * Λ ^ eA * (E * Λ ^ X * Q) := by
    apply mul_le_mul_of_nonneg_left hP; positivity
  have h2 : A * Λ ^ eA * (E * Λ ^ X * Q) = (A * E) * Λ ^ (eA + X) * Q := by
    rw [Real.rpow_add hΛ0]; ring
  have h3 : (A * E) * Λ ^ (eA + X) * Q ≤ Cc * Λ ^ Ce * Q := by
    have : Λ ^ (eA + X) ≤ Λ ^ Ce := Real.rpow_le_rpow_of_exponent_le hΛ heX
    gcongr
  calc A * Λ ^ eA * P * T ≤ (A * E) * Λ ^ (eA + X) * Q * T := by nlinarith
    _ ≤ Cc * Λ ^ Ce * Q * T := mul_le_mul_of_nonneg_right h3 hT

/-- Time rates of the layer fields: past a threshold in `N`, the `j'`-th time derivatives of the
layer swirl and vorticity have `C^k` norms at most `Cf (log N) ^ Cf L ^ j' θ_park N ^ (j' + k)`,
with an extra `ν` for the vorticity, and the correction coefficient obeys the matching bound. -/
theorem time_rates_fields_ring (g : RingGeom) (Pr : Layer.Profiles) (β Cg : ℝ)
    (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ)
    (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Nthr : ℝ, ∃ Cf : ℕ → ℝ, (∀ n, 0 ≤ Cf n) ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L → Nprev ≤ L → ∀ j' ≤ j + 1, ∀ k : ℕ,
        ∀ t ∈ Icc B.tIn B.τ,
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin j' (fun s ↦
          gamLayer Pr p R Nprev s x) (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (Cf (j' + k) * Real.log p.N ^ Cf (j' + k) * L ^ j' * p.thetaPark *
            p.N ^ ((j' + k : ℕ) : ℝ)) ∧
        Analysis.cnorm k (fun x ↦ iteratedDerivWithin j' (fun s ↦
          omegaLayerR Pr p R Nprev χ₀ s x) (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (Cf (j' + k) * Real.log p.N ^ Cf (j' + k) * L ^ j' *
            B.nu κ p.N * p.thetaPark *
            p.N ^ ((j' + k : ℕ) : ℝ)) ∧
        |iteratedDerivWithin j' (corrCoeffN Pr p R Nprev) (Icc B.tIn B.τ) t| ≤
          Cf j' * Real.log p.N ^ Cf j' * L ^ j' * B.nu κ p.N * p.thetaPark * p.N ^
            ((j' : ℕ) : ℝ) := by
  classical
  obtain ⟨N8, Cf8, hCf8, h8⟩ := timeRows_layerSums_ring g Pr β Cg hCg
  obtain ⟨Cx, Cb, hC1, hCbm, Nk, hk⟩ := timeRows_kin_ring g β Cg hCg
  obtain ⟨V1, hV1⟩ : ∃ V1 : ℝ, V1 = (volume (Metric.closedBall (0 : R2) 1)).toReal := ⟨_, rfl⟩
  have hV1_0 : 0 ≤ V1 := by rw [hV1]; exact ENNReal.toReal_nonneg
  obtain ⟨Cχ, hCχ⟩ : ∃ Cχ : ℕ → ℝ, Cχ = fun k ↦ (Analysis.cnorm k χ₀).toReal := ⟨_, rfl⟩
  have hCχ0 : ∀ k, 0 ≤ Cχ k := fun k ↦ by rw [hCχ]; exact ENNReal.toReal_nonneg
  obtain ⟨CχH, hCχH⟩ : ∃ CχH : ℕ → ℝ, CχH = fun n ↦ ∑ m ∈ Finset.range (n + 1), Cχ m := ⟨_, rfl⟩
  have hCχH0 : ∀ n, 0 ≤ CχH n := fun n ↦ by rw [hCχH]; exact Finset.sum_nonneg fun m _ ↦ hCχ0 m
  have hCχ_le : ∀ k n, k ≤ n → Cχ k ≤ CχH n := by
    intro k n hkn
    have := Finset.single_le_sum (f := Cχ) (fun m _ ↦ hCχ0 m)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn))
    simpa [hCχH] using this
  obtain ⟨CfH, hCfH⟩ : ∃ CfH : ℕ → ℝ, CfH = fun n ↦ ∑ m ∈ Finset.range (n + 1), Cf8 m := ⟨_, rfl⟩
  have hCfH0 : ∀ n, 0 ≤ CfH n := fun n ↦ by rw [hCfH]; exact Finset.sum_nonneg fun m _ ↦ hCf8 m
  have hCf_le : ∀ m n, m ≤ n → Cf8 m ≤ CfH n := by
    intro m n hmn
    have := Finset.single_le_sum (f := Cf8) (fun m _ ↦ hCf8 m)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn))
    simpa [hCfH] using this
  have hCb1 : ∀ n, 1 ≤ Cb n := fun n ↦ (hC1 n).2
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℝ, E = fun n ↦ (2 * Cb n) ^ n := ⟨_, rfl⟩
  have hE1 : ∀ n, 1 ≤ E n := fun n ↦ by rw [hE]; exact one_le_pow₀ (by linarith [hCb1 n])
  obtain ⟨X, hX⟩ : ∃ X : ℕ → ℝ, X = fun n ↦ (Cb n + Cg) * n := ⟨_, rfl⟩
  have hX0 : ∀ n, 0 ≤ X n := fun n ↦ by rw [hX]; have := hCb1 n; positivity
  obtain ⟨Cf, hCfdef⟩ : ∃ Cf : ℕ → ℝ, Cf = fun n ↦ CfH n * E n * (1 + V1) * (1 + CχH n) + CfH n +
      X n + 1 := ⟨_, rfl⟩
  have hCf0 : ∀ n, 0 ≤ Cf n := fun n ↦ by
    simp only [hCfdef]; have := hCfH0 n; have := hE1 n; have := hCχH0 n; have := hX0 n; positivity
  refine ⟨max N8 Nk, Cf, hCf0, ?_⟩
  intro p hpβ hpN κ B R K Nprev hRH hA jt L hBg hNL j' hj' k t ht
  have hN8 : N8 ≤ p.N := (le_max_left _ _).trans hpN
  have hNk : Nk ≤ p.N := (le_max_right _ _).trans hpN
  set Λ : ℝ := Real.log p.N with hΛ
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hRH.gauge.N_ge
  have hN0 : 0 < p.N := by linarith
  have hΛ1 : 1 ≤ Λ := by rw [hΛ]; exact hRH.gauge.one_le_log_N
  have hΛ0' : 0 ≤ Λ := by linarith [hΛ1]
  have hP1 : 1 ≤ K.P := K.P_one
  have hL1 : 1 ≤ L := hP1.trans hBg.planar.P_le
  have hΘ0 : 0 ≤ p.thetaPark := p.thetaPark_pos.le
  have hν0 : 0 ≤ B.nu κ p.N := by unfold Layer.Background.nu; positivity
  obtain ⟨hσ0, hσ⟩ := sigma_le_gauge p R K Nprev Cg hCg hRH
  have hσ' : B.sigma κ ≤ Λ ^ Cg := by simpa [Layer.LayerParams.gauge, hΛ] using hσ
  have htI : B.tIn < B.τ := hRH.wf.tIn_lt
  set jt' : ℕ := j' - 1
  have hjt'le : jt' ≤ jt := by omega
  have hj'' : j' ≤ jt' + 1 := by omega
  have hBg' := bgTimeDataRing_mono hBg hjt'le
  obtain ⟨-, -, hkrows⟩ := hk p hpβ hNk R K Nprev hRH hA jt' L hBg'
  obtain ⟨bbar, hbbar⟩ : ∃ bbar : ℝ, bbar = Cb jt' * Λ ^ Cb jt' * L := ⟨_, rfl⟩
  have hbbar0 : 0 ≤ bbar := by rw [hbbar]; have := hCb1 jt'; positivity
  have hbrows : ∀ a ≤ jt', ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin a (fun s ↦ Layer.ampGen (R.a s) (R.b s)) (Icc B.tIn B.τ) s‖ ≤
        bbar * L ^ a := by
    intro a ha s hs
    refine (hkrows a ha s hs).trans ?_
    have h1 : Cb a ≤ Cb jt' := hCbm a jt' ha
    have h2 : Λ ^ Cb a ≤ Λ ^ Cb jt' := Real.rpow_le_rpow_of_exponent_le hΛ1 h1
    have h3 : 0 ≤ Λ ^ Cb a := by positivity
    have h4 : 0 ≤ Cb a := by linarith [hCb1 a]
    calc Cb a * Λ ^ Cb a * L ^ (a + 1) ≤ Cb jt' * Λ ^ Cb jt' * L ^ (a + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 h3 (by linarith [hCb1 jt'])) (by positivity)
      _ = bbar * L ^ a := by rw [hbbar]; ring
  obtain ⟨_, hsmO, hsupp, hrows⟩ := h8 p hpβ hN8 R K Nprev hRH hA jt' L hBg' hNL bbar hbbar0 hbrows
  have hLb0 : 0 ≤ L + bbar * B.sigma κ := add_nonneg (by linarith) (mul_nonneg hbbar0 hσ0)
  have habs : ∀ n : ℕ, j' ≤ n → (L + bbar * B.sigma κ) ^ j' ≤ E n * Λ ^ X n * L ^ j' := by
    intro n hjn
    have hjt'n : jt' ≤ n := by omega
    have h0 := time_rates_fields_ring_s_root_1_aux_absorb L Λ (B.sigma κ) (Cb n) Cg j' n hL1 hΛ1 hσ0
        hσ' (hCb1 n) hCg hjn
    rw [hE, hX]
    refine le_trans ?_ h0
    apply pow_le_pow_left₀ hLb0
    have h1 : Cb jt' ≤ Cb n := hCbm jt' n hjt'n
    have h2 : Λ ^ Cb jt' ≤ Λ ^ Cb n := Real.rpow_le_rpow_of_exponent_le hΛ1 h1
    have h3 : bbar ≤ Cb n * Λ ^ Cb n * L := by
      rw [hbbar]
      exact mul_le_mul_of_nonneg_right
          (mul_le_mul h1 h2 (by positivity) (by linarith [hCb1 n])) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right h3 hσ0]
  obtain ⟨hG, hO⟩ := hrows j' hj'' k t ht
  obtain ⟨-, hO0⟩ := hrows j' hj'' 0 t ht
  set n : ℕ := j' + k with hn
  have hj'n : j' ≤ n := Nat.le_add_right _ _
  have hkn : k ≤ n := Nat.le_add_left _ _
  have hNpow : p.N ^ ((j' : ℕ) : ℝ) ≤ p.N ^ ((j' + k : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by exact_mod_cast hj'n)
  have hCfE : ∀ m n', m ≤ n' → ∀ W : ℝ, 0 ≤ W → W ≤ (1 + V1) * (1 + CχH n') →
      Cf8 m * E n' * W ≤ Cf n' := by
    intro m n' hm W hW0 hW
    have h1 : Cf8 m ≤ CfH n' := hCf_le m n' hm
    calc Cf8 m * E n' * W ≤ CfH n' * E n' * ((1 + V1) * (1 + CχH n')) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (by linarith [hE1 n'])) hW hW0
            (mul_nonneg (hCfH0 n') (by linarith [hE1 n']))
      _ = CfH n' * E n' * (1 + V1) * (1 + CχH n') := by ring
      _ ≤ Cf n' := by simp only [hCfdef]; have := hCfH0 n'; have := hX0 n'; linarith
  have heX : ∀ m n', m ≤ n' → Cf8 m + X n' ≤ Cf n' := by
    intro m n' hm
    have h1 : Cf8 m ≤ CfH n' := hCf_le m n' hm
    simp only [hCfdef]
    have := hCfH0 n'; have := hE1 n'; have := hCχH0 n'; have := hV1_0
    have : 0 ≤ CfH n' * E n' * (1 + V1) * (1 + CχH n') := by positivity
    linarith
  have h1 : Analysis.cnorm k (fun x ↦
      iteratedDerivWithin j' (fun s ↦ gamLayer Pr p R Nprev s x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (Cf n * Λ ^ Cf n * L ^ j' * p.thetaPark * p.N ^ ((j' + k : ℕ) : ℝ)) := by
    refine hG.trans (ENNReal.ofReal_le_ofReal ?_)
    have h := time_rates_fields_ring_s_root_1_aux_final (Cf8 n) (Cf8 n) (E n) (X n) (Cf n) (Cf n) Λ
      ((L + bbar * B.sigma κ) ^ j') (L ^ j') (p.thetaPark * p.N ^ ((j' + k : ℕ) : ℝ)) hΛ1 (hCf8 n)
      (by positivity) (by positivity) (hCf0 n) (habs n hj'n)
      (by have := hCfE n n le_rfl 1 zero_le_one (by nlinarith [hV1_0, hCχH0 n]); linarith)
        (heX n n le_rfl)
    calc Cf8 (j' + k) * Λ ^ Cf8 (j' + k) * (L + bbar * B.sigma κ) ^ j' * p.thetaPark * p.N ^
          ((j' + k : ℕ) : ℝ)
        = Cf8 n * Λ ^ Cf8 n * (L + bbar * B.sigma κ) ^ j' *
          (p.thetaPark * p.N ^ ((j' + k : ℕ) : ℝ)) := by rw [hn]; ring
      _ ≤ Cf n * Λ ^ Cf n * L ^ j' * (p.thetaPark * p.N ^ ((j' + k : ℕ) : ℝ)) := h
      _ = Cf n * Λ ^ Cf n * L ^ j' * p.thetaPark * p.N ^ ((j' + k : ℕ) : ℝ) := by ring
  have hρ1 : p.gammaStar * p.ell ≤ 1 :=
    le_trans (hRH.phase t ht).ℓ'_le (by unfold ell0Ring; exact min_le_left _ _)
  obtain ⟨_, _, hcbound, hcsplit⟩ :=
    corrCoeffR_timeRows_ring htI (p.gammaStar * p.ell) (omegaPiecesR Pr p R Nprev) hsmO hsupp
  have hVle : (volume (Metric.closedBall (0 : R2) (p.gammaStar * p.ell))).toReal ≤ V1 := by
    rw [hV1]
    exact ENNReal.toReal_mono measure_closedBall_lt_top.ne
        (measure_mono (Metric.closedBall_subset_closedBall hρ1))
  obtain ⟨A0, hA0⟩ : ∃ A0 : ℝ, A0 = Cf8 (j' + 0) * Λ ^ Cf8 (j' + 0) * (L + bbar * B.sigma κ) ^ j' *
      B.nu κ p.N * p.thetaPark *
    p.N ^ ((j' + 0 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hA0_0 : 0 ≤ A0 := by
    rw [hA0]
    exact mul_nonneg (mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (hCf8 _) (Real.rpow_nonneg hΛ0' _))
      (pow_nonneg hLb0 _)) hν0) hΘ0) (Real.rpow_nonneg hN0.le _)
  have hcj : |iteratedDerivWithin j' (corrCoeffR (omegaPiecesR Pr p R Nprev)) (Icc B.tIn B.τ) t| ≤
      V1 * A0 := by
    refine (hcbound j' t ht A0 hA0_0 (by rw [hA0]; exact hO0)).trans ?_
    exact mul_le_mul_of_nonneg_right hVle hA0_0
  have hj0 : j' + 0 = j' := Nat.add_zero _
  have h3r : V1 * A0 ≤ Cf j' * Λ ^ Cf j' * L ^ j' * B.nu κ p.N * p.thetaPark * p.N ^
      ((j' : ℕ) : ℝ) := by
    have h := time_rates_fields_ring_s_root_1_aux_final (V1 * Cf8 j') (Cf8 j') (E j') (X j')
        (Cf j') (Cf j') Λ
      ((L + bbar * B.sigma κ) ^ j') (L ^ j') (B.nu κ p.N * p.thetaPark * p.N ^ ((j' : ℕ) : ℝ)) hΛ1
      (by have := hCf8 j'; positivity) (by positivity) (by positivity) (hCf0 j') (habs j' le_rfl)
      (by have := hCfE j' j' le_rfl V1 hV1_0 (by nlinarith [hV1_0, hCχH0 j']); linarith)
        (heX j' j' le_rfl)
    calc V1 * A0 = V1 * Cf8 j' * Λ ^ Cf8 j' * (L + bbar * B.sigma κ) ^ j' *
          (B.nu κ p.N * p.thetaPark * p.N ^ ((j' : ℕ) : ℝ)) := by rw [hA0, hj0]; ring
      _ ≤ Cf j' * Λ ^ Cf j' * L ^ j' * (B.nu κ p.N * p.thetaPark * p.N ^ ((j' : ℕ) : ℝ)) := h
      _ = _ := by ring
  have h3 : |iteratedDerivWithin j' (corrCoeffN Pr p R Nprev) (Icc B.tIn B.τ) t| ≤
      Cf j' * Λ ^ Cf j' * L ^ j' * B.nu κ p.N * p.thetaPark * p.N ^ ((j' : ℕ) : ℝ) := by
    have he : corrCoeffN Pr p R Nprev = corrCoeffR (omegaPiecesR Pr p R Nprev) := rfl
    rw [he]; exact hcj.trans h3r
  have hχcpt : HasCompactSupport χ₀ :=
    IsCompact.of_isClosed_subset (isCompact_closedBall (0 : R2) (g.R₀ / 2)) (isClosed_tsupport _)
      (hχ.supp.trans Metric.ball_subset_closedBall)
  have hχfin : Analysis.cnorm k χ₀ ≠ ⊤ :=
    (Analysis.cnorm_lt_top (hχ.smooth.of_le (by exact_mod_cast le_top)) hχcpt).ne
  have hχle : Analysis.cnorm k χ₀ ≤ ENNReal.ofReal (Cχ k) := by
    rw [hCχ]; exact (ENNReal.ofReal_toReal hχfin).ge
  set c' : ℝ := iteratedDerivWithin j' (corrCoeffR (omegaPiecesR Pr p R Nprev)) (Icc B.tIn B.τ) t
  have hfun :
      (fun x ↦ iteratedDerivWithin j' (fun s ↦ omegaLayerR Pr p R Nprev χ₀ s x) (Icc B.tIn B.τ) t) =
      fun x ↦ iteratedDerivWithin j' (fun s ↦ omegaPiecesR Pr p R Nprev s x) (Icc B.tIn B.τ) t +
        c' * χ₀ x := by
    funext x
    exact hcsplit χ₀ j' t ht x
  have hfsm : ContDiff ℝ k (fun x ↦
      iteratedDerivWithin j' (fun s ↦ omegaPiecesR Pr p R Nprev s x) (Icc B.tIn B.τ) t) :=
    (Layer.timeRows_mul_fun_aux_xsmooth htI _ hsmO j' t ht).of_le (by exact_mod_cast le_top)
  have hgsm : ContDiff ℝ k (fun x ↦ c' * χ₀ x) :=
    (contDiff_const.mul hχ.smooth).of_le (by exact_mod_cast le_top)
  have hterm2 : Analysis.cnorm k (fun x ↦ c' * χ₀ x) ≤ ENNReal.ofReal (|c'| * Cχ k) :=
    BoussinesqBlowup.Layer.cnorm_const_mul_le_of_le (hCχ0 k) hχle c'
  have h2 : Analysis.cnorm k (fun x ↦
      iteratedDerivWithin j' (fun s ↦ omegaLayerR Pr p R Nprev χ₀ s x) (Icc B.tIn B.τ) t) ≤
      ENNReal.ofReal (Cf n * Λ ^ Cf n * L ^ j' * B.nu κ p.N * p.thetaPark *
        p.N ^ ((j' + k : ℕ) : ℝ)) := by
    rw [hfun]
    refine (Analysis.cnorm_add_le hfsm hgsm).trans ?_
    refine (add_le_add hO hterm2).trans ?_
    rw [← ENNReal.ofReal_add (by have := hCf8 (j' + k); positivity) (by have := hCχ0 k; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = L ^ j' := ⟨_, rfl⟩
    obtain ⟨T, hT⟩ : ∃ T : ℝ, T = B.nu κ p.N * p.thetaPark * p.N ^ ((j' + k : ℕ) : ℝ) := ⟨_, rfl⟩
    have hT0 : 0 ≤ T := by rw [hT]; positivity
    have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
    have ht1 : Cf8 n * Λ ^ Cf8 n * (L + bbar * B.sigma κ) ^ j' * T ≤
        (CfH n * E n) * Λ ^ Cf n * Q * T :=
      time_rates_fields_ring_s_root_1_aux_final (Cf8 n) (Cf8 n) (E n) (X n) (CfH n * E n) (Cf n) Λ
        ((L + bbar * B.sigma κ) ^ j') Q T hΛ1
        (hCf8 n) hT0 hQ0 (mul_nonneg (hCfH0 n) (by linarith [hE1 n]))
          (by rw [hQ]; exact habs n hj'n)
        (mul_le_mul_of_nonneg_right (hCf_le n n le_rfl) (by linarith [hE1 n])) (heX n n le_rfl)
    have hB0 : 0 ≤ Cf8 j' * Λ ^ Cf8 j' * (L + bbar * B.sigma κ) ^ j' :=
      mul_nonneg (mul_nonneg (hCf8 j') (Real.rpow_nonneg hΛ0' _)) (pow_nonneg hLb0 _)
    have ht2a : |c'| * Cχ k ≤ V1 * Cf8 j' * Λ ^ Cf8 j' * (L + bbar * B.sigma κ) ^ j' *
        T * CχH n := by
      have hA0' : A0 ≤ Cf8 j' * Λ ^ Cf8 j' * (L + bbar * B.sigma κ) ^ j' * T := by
        have hnn : 0 ≤ Cf8 j' * Λ ^ Cf8 j' * (L + bbar * B.sigma κ) ^ j' *
            B.nu κ p.N * p.thetaPark :=
          mul_nonneg (mul_nonneg hB0 hν0) hΘ0
        have e1 :
            A0 = (Cf8 j' * Λ ^ Cf8 j' * (L + bbar * B.sigma κ) ^ j' * B.nu κ p.N * p.thetaPark) *
            p.N ^ ((j' : ℕ) : ℝ) := by rw [hA0, hj0]
        have e2 : Cf8 j' * Λ ^ Cf8 j' * (L + bbar * B.sigma κ) ^ j' * T =
            (Cf8 j' * Λ ^ Cf8 j' * (L + bbar * B.sigma κ) ^ j' * B.nu κ p.N * p.thetaPark) *
              p.N ^ ((j' + k : ℕ) : ℝ) := by rw [hT]; ring
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_left hNpow hnn
      have hc2 : |c'| ≤ V1 * (Cf8 j' * Λ ^ Cf8 j' * (L + bbar * B.sigma κ) ^ j' * T) :=
        hcj.trans (mul_le_mul_of_nonneg_left hA0' hV1_0)
      have e3 : V1 * Cf8 j' * Λ ^ Cf8 j' * (L + bbar * B.sigma κ) ^ j' * T * CχH n =
          (V1 * (Cf8 j' * Λ ^ Cf8 j' * (L + bbar * B.sigma κ) ^ j' * T)) * CχH n := by ring
      rw [e3]
      exact mul_le_mul hc2 (hCχ_le k n hkn) (hCχ0 k) (mul_nonneg hV1_0 (mul_nonneg hB0 hT0))
    have ht2 : |c'| * Cχ k ≤ (CfH n * E n * V1 * CχH n) * Λ ^ Cf n * Q * T := by
      refine ht2a.trans ?_
      have h := time_rates_fields_ring_s_root_1_aux_final (V1 * CχH n * Cf8 j') (Cf8 j') (E n) (X n)
        (CfH n * E n * V1 * CχH n) (Cf n) Λ ((L + bbar * B.sigma κ) ^ j') Q T hΛ1
        (mul_nonneg (mul_nonneg hV1_0 (hCχH0 n)) (hCf8 j')) hT0 hQ0
        (mul_nonneg (mul_nonneg (mul_nonneg (hCfH0 n) (by linarith [hE1 n])) hV1_0) (hCχH0 n))
          (by rw [hQ]; exact habs n hj'n)
        (by
          have hVC : 0 ≤ V1 * CχH n := mul_nonneg hV1_0 (hCχH0 n)
          calc V1 * CχH n * Cf8 j' * E n = (V1 * CχH n) * (Cf8 j' * E n) := by ring
            _ ≤ (V1 * CχH n) * (CfH n * E n) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (hCf_le j' n hj'n) (by linarith [hE1 n])) hVC
            _ = CfH n * E n * V1 * CχH n := by ring)
        (heX j' n hj'n)
      calc V1 * Cf8 j' * Λ ^ Cf8 j' * (L + bbar * B.sigma κ) ^ j' * T * CχH n
          = V1 * CχH n * Cf8 j' * Λ ^ Cf8 j' * (L + bbar * B.sigma κ) ^ j' * T := by ring
        _ ≤ CfH n * E n * V1 * CχH n * Λ ^ Cf n * Q * T := h
    have hsum : CfH n * E n + CfH n * E n * V1 * CχH n ≤ Cf n := by
      have hCE : 0 ≤ CfH n * E n := mul_nonneg (hCfH0 n) (by linarith [hE1 n])
      have hexp : (1 + V1) * (1 + CχH n) = 1 + V1 * CχH n + (V1 + CχH n) := by ring
      have hle : 1 + V1 * CχH n ≤ (1 + V1) * (1 + CχH n) := by
        rw [hexp]; linarith [hV1_0, hCχH0 n]
      have h1 : CfH n * E n + CfH n * E n * V1 * CχH n = CfH n * E n * (1 + V1 * CχH n) := by ring
      rw [h1]; simp only [hCfdef]
      have h2 := mul_le_mul_of_nonneg_left hle hCE
      linarith only [h2, hCfH0 n, hX0 n]
    calc Cf8 (j' + k) * Λ ^ Cf8 (j' + k) * (L + bbar * B.sigma κ) ^ j' * B.nu κ p.N * p.thetaPark *
          p.N ^ ((j' + k : ℕ) : ℝ) + |c'| * Cχ k
        = Cf8 n * Λ ^ Cf8 n * (L + bbar * B.sigma κ) ^ j' * T + |c'| * Cχ k := by rw [hn, hT]; ring
      _ ≤ (CfH n * E n) * Λ ^ Cf n * Q * T + (CfH n * E n * V1 * CχH n) * Λ ^ Cf n * Q * T :=
        add_le_add ht1 ht2
      _ = (CfH n * E n + CfH n * E n * V1 * CχH n) * (Λ ^ Cf n * Q * T) := by ring
      _ ≤ Cf n * (Λ ^ Cf n * Q * T) := mul_le_mul_of_nonneg_right hsum (by positivity)
      _ = Cf n * Λ ^ Cf n * L ^ j' * B.nu κ p.N * p.thetaPark * p.N ^ ((j' + k : ℕ) : ℝ) := by
        rw [hQ, hT]; ring
  exact ⟨h1, h2, h3⟩

/-- Time rates of the layer velocity: its `j'`-th time derivatives have `C^k` norm on the half-plane
`x 1 > -3 r₀ / 4` at most `Cv (log N) ^ Cv L ^ j' ν θ_park N ^ (j' + k)`. -/
theorem time_rates_vel_ring (g : RingGeom) (Kop : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (Pr : Layer.Profiles) (β Cg : ℝ) (hCg : 0 ≤ Cg) (χ₀ : R2 → ℝ) (hχ : IsCorrectorBumpN g χ₀) :
    ∃ Nthr : ℝ, ∃ Cv : ℕ → ℝ, (∀ n, 0 ≤ Cv n) ∧ ∀ (p : Layer.LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : NodeBackground g} (R : NodeRecipeKin κ p.M B) (K : Layer.S4Const) (Nprev : ℝ),
      RecipeHyp p R K Nprev Cg → AmpBound p R →
      ∀ (j : ℕ) (L : ℝ), BgTimeDataRing κ p B K j L → Nprev ≤ L → ∀ j' ≤ j + 1, ∀ k : ℕ,
        ∀ t ∈ Icc B.tIn B.τ,
        ∀ i : Fin 2,
        Analysis.cnormOn (Ring3D.halfPlane (3 * g.r₀ / 4)) k
            (fun x ↦ iteratedDerivWithin j' (fun s ↦
              vLayer Kop Pr p R Nprev χ₀ s x i) (Icc B.tIn B.τ) t) ≤
          ENNReal.ofReal (Cv (j' + k) * Real.log p.N ^ Cv (j' + k) * L ^ j' *
            B.nu κ p.N * p.thetaPark *
            p.N ^ ((j' + k : ℕ) : ℝ)) := by
  obtain ⟨N₁, hJS⟩ := layer_jointSmooth_ring g Kop hK Pr β Cg χ₀ hχ
  obtain ⟨N₂, Cf, hCf0, hF⟩ := time_rates_fields_ring g Pr β Cg hCg χ₀ hχ
  have hKt : ∀ J Kx : ℕ, ∃ CK : ℝ, 0 ≤ CK ∧ _ :=
    fun J Kx ↦ time_rates_force_good_leakSelf_ring_s_lit3_1_aux_v_Ktilde g Kop hK J Kx
  choose CK hCK0 hCK using hKt
  set Chat : ℕ → ℝ := fun n ↦ 1 + ∑ i ∈ Finset.range (n + 1), Cf i with hChat
  have hChat1 : ∀ n, 1 ≤ Chat n := fun n ↦ by
    have : 0 ≤ ∑ i ∈ Finset.range (n + 1), Cf i := Finset.sum_nonneg fun i _ ↦ hCf0 i
    simp only [hChat]; linarith
  have hCfle : ∀ n, ∀ i ≤ n, Cf i ≤ Chat n := fun n i hi ↦ by
    have : Cf i ≤ ∑ i ∈ Finset.range (n + 1), Cf i :=
      Finset.single_le_sum (fun i _ ↦ hCf0 i) (Finset.mem_range.mpr (by omega))
    simp only [hChat]; linarith
  set CKs : ℕ → ℝ := fun n ↦ 1 + ∑ a ∈ Finset.range (n + 1), CK a (n - a) with hCKs
  have hCKs0 : ∀ n, 0 ≤ CKs n := fun n ↦ by
    have : 0 ≤ ∑ a ∈ Finset.range (n + 1), CK a (n - a) := Finset.sum_nonneg fun a _ ↦ hCK0 a _
    simp only [hCKs]; linarith
  have hCKle : ∀ n, ∀ a ≤ n, CK a (n - a) ≤ CKs n := fun n a ha ↦ by
    have : CK a (n - a) ≤ ∑ a ∈ Finset.range (n + 1), CK a (n - a) :=
      Finset.single_le_sum (fun a _ ↦ hCK0 a _) (Finset.mem_range.mpr (by omega))
    simp only [hCKs]; linarith
  set Cv : ℕ → ℝ := fun n ↦ CKs n * Chat n * 2 ^ (2 * n * (n + 3)) + Chat n + 2 * Cg * n with hCv
  have hCv0 : ∀ n, 0 ≤ Cv n := fun n ↦ by
    have := hChat1 n; have := hCKs0 n; simp only [hCv]; positivity
  refine ⟨max N₁ N₂, Cv, hCv0, ?_⟩
  intro p hp hpN κ B R K Nprev hR hA j L hBT hNL j' hj' k t ht i
  have hN₁ : N₁ ≤ p.N := le_trans (le_max_left _ _) hpN
  have hN₂ : N₂ ≤ p.N := le_trans (le_max_right _ _) hpN
  have hG := hR.gauge
  have hwf := hR.wf
  have hab : B.tIn < B.τ := hwf.tIn_lt
  have hNpos : 0 < p.N := p.N_pos
  have hN1 : 1 ≤ p.N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hG.N_ge
  have hlog1 : 1 ≤ Real.log p.N := hG.one_le_log_N
  have hlog0 : 0 ≤ Real.log p.N := by linarith
  have hG1 : 1 ≤ p.gauge Cg := le_trans K.P_one hG.P
  have hP1 : 1 ≤ K.P := K.P_one
  have hPG : K.P ≤ p.gauge Cg := hG.P
  have hL1 : 1 ≤ L := hG.Nprev.1.trans hNL
  have hν0 : 0 ≤ B.nu κ p.N := by
    unfold Layer.Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  have hΘp0 : 0 ≤ p.thetaPark := p.thetaPark_pos.le
  have hR4 := g.R₀_le
  set n : ℕ := j' + k with hn
  obtain ⟨omL, homL⟩ : ∃ omL : ℝ → R2 → ℝ, omL = omegaLayerR Pr p R Nprev χ₀ := ⟨_, rfl⟩
  have homLs : Layer.EnvSmooth (Icc B.tIn B.τ) omL := by
    rw [homL]; exact (hJS p hp hN₁ R K Nprev hR hA).2.1
  have hPH := hR.phase t ht
  have hℓ : p.gammaStar * p.ell ≤ g.R₀ / 2 :=
    hPH.ℓ'_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have homLsupp : ∀ s ∈ Icc B.tIn B.τ, tsupport (omL s) ⊆
      Metric.closedBall (0 : R2) (g.R₀ / 2) := by
    intro s hs'
    rw [homL]
    refine ((tsupport_layer_subset_ring g Pr β Cg hCg p hp R K Nprev χ₀ hR s hs').2).trans
        (Set.union_subset ?_ ?_)
    · exact Metric.closedBall_subset_closedBall hℓ
    · exact hχ.supp.trans Metric.ball_subset_closedBall
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ℝ, Θ = L * p.N := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = p.N := ⟨_, rfl⟩
  obtain ⟨Ξc, hΞc⟩ : ∃ Ξc : ℝ, Ξc = K.P / (L * p.N) := ⟨_, rfl⟩
  have hΘ0 : 0 ≤ Θ := by rw [hΘ]; positivity
  have hΛ0 : 0 ≤ Λ := by rw [hΛ]; exact hNpos.le
  have hΞc0 : 0 ≤ Ξc := by rw [hΞc]; positivity
  have hΞΛ : Ξc * Λ ≤ K.P := by
    rw [hΞc, hΛ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : K.P * p.N * 1 ≤ K.P * p.N * L := mul_le_mul_of_nonneg_left hL1 (by positivity)
    nlinarith
  obtain ⟨A₀, hA₀⟩ : ∃ A₀ : ℝ, A₀ = Chat n * Real.log p.N ^ Chat n * (B.nu κ p.N * p.thetaPark) :=
    ⟨_, rfl⟩
  have hA₀0 : 0 ≤ A₀ := by rw [hA₀]; have := hChat1 n; positivity
  have hrowsω : ∀ b ≤ j', ∀ m, b + m ≤ j' + k → ∀ s ∈ Icc B.tIn B.τ,
      Analysis.cnorm m (fun y ↦ iteratedDerivWithin b (fun s' ↦ omL s' y) (Icc B.tIn B.τ) s) ≤
        ENNReal.ofReal (A₀ * Θ ^ b * Λ ^ m) := by
    intro b hb m hbm s hs'
    have h := (hF p hp hN₂ R K Nprev hR hA j L hBT hNL b (by omega) m s hs').2.1
    rw [← homL] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hpow : p.N ^ ((b + m : ℕ) : ℝ) = p.N ^ b * p.N ^ m := by
      rw [Real.rpow_natCast, pow_add]
    rw [hpow]
    have hs0 : 0 ≤ L ^ b * B.nu κ p.N * p.thetaPark * (p.N ^ b * p.N ^ m) := by positivity
    have h1 : Cf (b + m) * Real.log p.N ^ Cf (b + m) *
        (L ^ b * B.nu κ p.N * p.thetaPark * (p.N ^ b * p.N ^ m)) ≤
        Chat n * Real.log p.N ^ Chat n *
          (L ^ b * B.nu κ p.N * p.thetaPark * (p.N ^ b * p.N ^ m)) := by
      rcases le_or_gt 1 (Cf (b + m)) with hc1 | hc1
      · exact Layer.mul_rpow_mul_mono_of_one_le _ _ _ _ hc1 (hCfle n _ (by omega)) hlog1 hs0
      · refine mul_le_mul_of_nonneg_right ?_ hs0
        calc Cf (b + m) * Real.log p.N ^ Cf (b + m) ≤ 1 * Real.log p.N ^ Cf (b + m) :=
              mul_le_mul_of_nonneg_right hc1.le (Real.rpow_nonneg hlog0 _)
          _ ≤ Chat n * Real.log p.N ^ Chat n := by
              refine mul_le_mul (hChat1 n) (Real.rpow_le_rpow_of_exponent_le hlog1 ?_)
                  (Real.rpow_nonneg hlog0 _)
                (by linarith [hChat1 n])
              exact hc1.le.trans (hChat1 n)
    calc Cf (b + m) * Real.log p.N ^ Cf (b + m) * L ^ b * B.nu κ p.N * p.thetaPark *
          (p.N ^ b * p.N ^ m)
        = Cf (b + m) * Real.log p.N ^ Cf (b + m) *
          (L ^ b * B.nu κ p.N * p.thetaPark * (p.N ^ b * p.N ^ m)) := by ring
      _ ≤ Chat n * Real.log p.N ^ Chat n *
          (L ^ b * B.nu κ p.N * p.thetaPark * (p.N ^ b * p.N ^ m)) := h1
      _ = A₀ * Θ ^ b * Λ ^ m := by rw [hA₀, hΘ, hΛ, mul_pow]; ring
  have hxc : ContDiffOn ℝ ∞ B.xc (Icc B.tIn B.τ) := hBT.smoothXc
  have hxcN : ∀ s ∈ Icc B.tIn B.τ, ‖B.xc s‖ ≤ g.R₀ / 2 := fun s hs' ↦ hwf.node_ok s hs'
  have hpathN : ∀ i', 1 ≤ i' → i' ≤ j' → ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin i' B.xc (Icc B.tIn B.τ) s‖ ≤ Ξc * Θ ^ i' := by
    intro i' hi' hij s hs'
    obtain ⟨i₀, rfl⟩ : ∃ i₀, i' = i₀ + 1 := ⟨i' - 1, by omega⟩
    have h := hBT.dtXc i₀ (by omega) s hs'
    refine h.trans ?_
    rw [hΞc, hΘ, pow_succ, mul_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    have hNp : 1 ≤ p.N ^ i₀ := one_le_pow₀ hN1
    have : K.P * L ^ i₀ * (L * p.N) * 1 ≤ K.P * L ^ i₀ * (L * p.N) * p.N ^ i₀ :=
      mul_le_mul_of_nonneg_left hNp (by positivity)
    nlinarith
  have hpathC : ∀ (c : ℝ → R2), ContDiffOn ℝ ∞ c (Icc B.tIn B.τ) →
      (c = B.xc ∨ c = fun s ↦ -B.xc s) →
      ∀ i', 1 ≤ i' → i' ≤ j' → ∀ s ∈ Icc B.tIn B.τ, ∀ m : Fin 2,
        |iteratedDerivWithin i' (fun s' ↦ c s' m) (Icc B.tIn B.τ) s| ≤ Ξc * Θ ^ i' := by
    intro c hc hcase i' hi' hij s hs' m
    rw [BoussinesqBlowup.Layer.duhamelNodeVec_rows_aux_coord hab c hc m i' hs']
    have hnorm : ‖iteratedDerivWithin i' c (Icc B.tIn B.τ) s‖ =
        ‖iteratedDerivWithin i' B.xc (Icc B.tIn B.τ) s‖ := by
      rcases hcase with rfl | rfl
      · rfl
      · rw [show (fun s ↦ -B.xc s) = -B.xc from rfl, iteratedDerivWithin_neg, norm_neg]
    have h1 : |(iteratedDerivWithin i' c (Icc B.tIn B.τ) s) m| ≤
        ‖iteratedDerivWithin i' c (Icc B.tIn B.τ) s‖ := by
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ m
    rw [hnorm] at h1
    exact h1.trans (hpathN i' hi' hij s hs')
  set cneg : ℝ → R2 := fun s ↦ -B.xc s with hcneg
  have hcnegs : ContDiffOn ℝ ∞ cneg (Icc B.tIn B.τ) := hxc.neg
  obtain ⟨Om, hOm⟩ : ∃ Om : ℝ → R2 → ℝ, Om = fun s y ↦ omL s (cneg s + y) := ⟨_, rfl⟩
  have hOmE : Layer.EnvSmooth (Icc B.tIn B.τ) Om := by
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (z.1, cneg z.1 + z.2)) (Icc B.tIn B.τ ×ˢ univ) :=
      contDiffOn_fst.prodMk ((hcnegs.comp contDiffOn_fst fun z hz ↦ hz.1).add contDiffOn_snd)
    rw [hOm]; exact homLs.comp h1 fun z hz ↦ ⟨hz.1, mem_univ _⟩
  have hOmsupp : ∀ s ∈ Icc B.tIn B.τ, tsupport (Om s) ⊆ Metric.closedBall (0 : R2) g.R₀ := by
    intro s hs'
    rw [hOm]
    refine closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall
    have hy' : cneg s + y ∈ tsupport (omL s) := subset_tsupport _ hy
    have h1 : ‖cneg s + y‖ ≤ g.R₀ / 2 := by
      have := homLsupp s hs' hy'; rwa [Metric.mem_closedBall, dist_zero_right] at this
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖y‖ = ‖(cneg s + y) + B.xc s‖ := by rw [hcneg]; simp
      _ ≤ ‖cneg s + y‖ + ‖B.xc s‖ := norm_add_le _ _
      _ ≤ g.R₀ := by linarith [hxcN s hs']
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = 1 + 2 ^ (j' + k + 2) * Ξc * Λ := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := by cas
  have hE0 : 0 ≤ E := by linarith
  have hrowsOm : ∀ b ≤ j', ∀ m, b + m ≤ j' + k → ∀ s ∈ Icc B.tIn B.τ,
      Analysis.cnorm m (fun y ↦ iteratedDerivWithin b (fun s' ↦ Om s' y) (Icc B.tIn B.τ) s) ≤
        ENNReal.ofReal ((A₀ * E ^ j') * Θ ^ b * Λ ^ m) := by
    intro b hb m hbm s hs'
    have h := timeRows_movingSource_ring_s_cyl_8_aux_shiftRows hab cneg hcnegs k Ξc Θ Λ hΞc0 hΘ0 hΛ0
        b omL j' A₀ hA₀0 homLs hrowsω
      (hpathC cneg hcnegs (Or.inr rfl)) hb m hbm s hs'
    rw [hOm]
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← hE]
    have : E ^ b ≤ E ^ j' := pow_le_pow_right₀ hE1 hb
    calc A₀ * E ^ b * Θ ^ b * Λ ^ m ≤ A₀ * E ^ j' * Θ ^ b * Λ ^ m := by gcongr
      _ = _ := by ring
  obtain ⟨W, hWE, hWeq, hWrows⟩ :=
    hCK j' k hab Om hOmE hOmsupp (A₀ * E ^ j') Θ Λ (by positivity) hΘ0 hΛ0 hrowsOm i
  have hrowsW : ∀ b ≤ j', ∀ m, b + m ≤ j' + k → ∀ s ∈ Icc B.tIn B.τ,
      Analysis.cnorm m (fun z ↦ iteratedDerivWithin b (fun s' ↦ W s' z) (Icc B.tIn B.τ) s) ≤
        ENNReal.ofReal ((CK j' k * (A₀ * E ^ j')) * Θ ^ b * Λ ^ m) :=
    fun b hb m hbm s hs' ↦ (hWrows b hb m hbm s hs').trans (le_of_eq (by ring_nf))
  have hout := timeRows_movingSource_ring_s_cyl_8_aux_shiftRows hab B.xc hxc k Ξc Θ Λ hΞc0 hΘ0 hΛ0
      j' W j' (CK j' k * (A₀ * E ^ j'))
    (by have := hCK0 j' k; positivity) hWE hrowsW (hpathC B.xc hxc (Or.inl rfl))
      le_rfl k le_rfl t ht
  rw [← hE] at hout
  have hUo := Ring3D.s_cyl_4_aux_ce_open (3 * g.r₀ / 4)
  have hagree : ∀ x ∈ Ring3D.halfPlane (3 * g.r₀ / 4),
      iteratedDerivWithin j' (fun s ↦ vLayer Kop Pr p R Nprev χ₀ s x i) (Icc B.tIn B.τ) t =
        iteratedDerivWithin j' (fun s' ↦ W s' (B.xc s' + x)) (Icc B.tIn B.τ) t := by
    intro x hx
    apply iteratedDerivWithin_congr _ ht
    intro s hs'
    have hx1 : -(3 * g.r₀ / 4) < x 1 := hx
    have hc1 : |B.xc s 1| ≤ g.R₀ / 2 := by
      rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le _ 1).trans (hxcN s hs')
    have hz : -(7 * g.r₀ / 8) ≤ (B.xc s + x) 1 := by
      rw [PiLp.add_apply]
      have := neg_abs_le (B.xc s 1)
      linarith
    change vLayer Kop Pr p R Nprev χ₀ s x i = W s (B.xc s + x)
    rw [hWeq s hs' (B.xc s + x) hz]
    have hfun : (fun y ↦ omegaLayerR Pr p R Nprev χ₀ s (y - B.xc s)) = Om s := by
      rw [hOm, homL]; funext y; simp only [hcneg]; rw [neg_add_eq_sub]
    change Kop (fun y ↦ omegaLayerR Pr p R Nprev χ₀ s (y - B.xc s)) (B.xc s + x) i =
        Kop (Om s) (B.xc s + x) i
    rw [hfun]
  refine (time_rates_force_good_leakSelf_ring_s_lit3_1_aux_v_cnormOn_congr hUo k hagree).trans
      (hout.trans (ENNReal.ofReal_le_ofReal ?_))
  have hEb : E ≤ 2 ^ (n + 3) * p.gauge Cg := by
    rw [hE, hn]
    have h2 : (1 : ℝ) ≤ 2 ^ (j' + k + 2) := one_le_pow₀ (by norm_num)
    have hq : 2 ^ (j' + k + 2) * Ξc * Λ ≤ 2 ^ (j' + k + 2) * K.P := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hΞΛ (by positivity)
    have hq2 : (2 : ℝ) ^ (j' + k + 2) * K.P ≤ 2 ^ (j' + k + 2) * p.gauge Cg :=
      mul_le_mul_of_nonneg_left hPG (by positivity)
    have h3 : (2 : ℝ) ^ (j' + k + 3) = 2 * 2 ^ (j' + k + 2) := by rw [pow_succ]; ring
    rw [h3]
    nlinarith
  have hgauge : p.gauge Cg = Real.log p.N ^ Cg := rfl
  have hEpow : E ^ j' * E ^ j' ≤ 2 ^ (2 * n * (n + 3)) * Real.log p.N ^ (2 * Cg * n) := by
    calc E ^ j' * E ^ j' = E ^ (2 * j') := by rw [← pow_add]; congr 1; ring
      _ ≤ E ^ (2 * n) := pow_le_pow_right₀ hE1 (by omega)
      _ ≤ (2 ^ (n + 3) * p.gauge Cg) ^ (2 * n) := pow_le_pow_left₀ hE0 hEb _
      _ = 2 ^ (2 * n * (n + 3)) * Real.log p.N ^ (2 * Cg * n) := by
          rw [mul_pow, ← pow_mul, hgauge, ← Real.rpow_natCast (Real.log p.N ^ Cg),
              ← Real.rpow_mul hlog0]
          congr 1
          · congr 1; ring
          · congr 1; push_cast; ring
  have hΘpow : Θ ^ j' * Λ ^ k = L ^ j' * p.N ^ ((j' + k : ℕ) : ℝ) := by
    rw [hΘ, hΛ, mul_pow, Real.rpow_natCast, pow_add]; ring
  have hlogs : Real.log p.N ^ Chat n * Real.log p.N ^ (2 * Cg * n) =
      Real.log p.N ^ (Chat n + 2 * Cg * n) := by
    cas
  set S : ℝ := L ^ j' * B.nu κ p.N * p.thetaPark * p.N ^ ((j' + k : ℕ) : ℝ) with hS
  have hS0 : 0 ≤ S := by positivity
  have hCKjk : CK j' k ≤ CKs n := by
    have := hCKle n j' (by omega); rwa [show n - j' = k by omega] at this
  have hmain : CK j' k * (A₀ * E ^ j') * E ^ j' * Θ ^ j' * Λ ^ k ≤
      (CKs n * Chat n * 2 ^ (2 * n * (n + 3))) * Real.log p.N ^ (Chat n + 2 * Cg * n) * S := by
    have hCKs0' := hCKs0 n
    have hChat0 : 0 ≤ Chat n := by linarith [hChat1 n]
    calc CK j' k * (A₀ * E ^ j') * E ^ j' * Θ ^ j' * Λ ^ k
        = CK j' k * (E ^ j' * E ^ j') * (Chat n * Real.log p.N ^ Chat n) *
          (B.nu κ p.N * p.thetaPark) * (Θ ^ j' * Λ ^ k) := by
          rw [hA₀]; ring
      _ ≤ CKs n * (2 ^ (2 * n * (n + 3)) * Real.log p.N ^ (2 * Cg * n)) *
          (Chat n * Real.log p.N ^ Chat n) *
            (B.nu κ p.N * p.thetaPark) * (Θ ^ j' * Λ ^ k) := by gcongr
      _ = (CKs n * Chat n * 2 ^ (2 * n * (n + 3))) *
          (Real.log p.N ^ Chat n * Real.log p.N ^ (2 * Cg * n)) *
            (L ^ j' * B.nu κ p.N * p.thetaPark * p.N ^ ((j' + k : ℕ) : ℝ)) := by rw [hΘpow]; ring
      _ = _ := by rw [hlogs]
  refine hmain.trans ?_
  have hCg0 : (0 : ℝ) ≤ 2 * Cg * n := by positivity
  have hprod0 : 0 ≤ CKs n * Chat n * 2 ^ (2 * n * (n + 3)) := by
    have := hCKs0 n; have := hChat1 n; positivity
  have hle1 : CKs n * Chat n * 2 ^ (2 * n * (n + 3)) ≤ Cv n := by
    change _ ≤ CKs n * Chat n * 2 ^ (2 * n * (n + 3)) + Chat n + 2 * Cg * n
    linarith [hChat1 n]
  have hle2 : Chat n + 2 * Cg * n ≤ Cv n := by linarith
  have key : CKs n * Chat n * 2 ^ (2 * n * (n + 3)) * Real.log p.N ^ (Chat n + 2 * Cg * n) * S ≤
      Cv n * Real.log p.N ^ Cv n * S := by
    refine mul_le_mul_of_nonneg_right ?_ hS0
    exact mul_le_mul hle1 (Real.rpow_le_rpow_of_exponent_le hlog1 hle2)
        (Real.rpow_nonneg hlog0 _) (hCv0 n)
  refine key.trans (le_of_eq ?_)
  rw [hS, hn]; ring

/-- A cutoff supported in the ball of radius `ρ` times a field jointly smooth on the window times
that ball is jointly smooth on the plane. -/
theorem time_rates_site_crude_ring_aux_cut {a b ρ : ℝ} (ψ : R2 → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψs : tsupport ψ ⊆ Metric.ball (0 : R2) ρ) (f : ℝ → R2 → ℝ)
    (hf : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ Metric.ball (0 : R2) ρ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ ψ z.2 * f z.1 z.2) (Icc a b ×ˢ univ) := by
  intro z hz
  by_cases hin : z.2 ∈ Metric.ball (0 : R2) ρ
  · have hz' : z ∈ Icc a b ×ˢ Metric.ball (0 : R2) ρ := ⟨hz.1, hin⟩
    have hprod : ContDiffWithinAt ℝ ∞ (fun z : ℝ × R2 ↦ ψ z.2 * f z.1 z.2)
        (Icc a b ×ˢ Metric.ball (0 : R2) ρ) z :=
      ((hψ.comp contDiff_snd).contDiffAt.contDiffWithinAt).mul (hf z hz')
    refine hprod.mono_of_mem_nhdsWithin ?_
    have hB : Metric.ball (0 : R2) ρ ∈ 𝓝 z.2 := Metric.isOpen_ball.mem_nhds hin
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    exact Filter.prod_mem_prod self_mem_nhdsWithin hB
  · have hnot : z.2 ∉ tsupport ψ := fun h ↦ hin (hψs h)
    have hzero : ψ =ᶠ[𝓝 z.2] fun _ ↦ 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hzero' : (fun z : ℝ × R2 ↦ ψ z.2 * f z.1 z.2) =ᶠ[𝓝 z] fun _ ↦ 0 := by
      have h2 : ∀ᶠ w in 𝓝 z, ψ w.2 = 0 := (continuous_snd.tendsto z).eventually hzero
      exact h2.mono fun w hw ↦ by simp only [hw, zero_mul]
    exact (contDiffAt_const.congr_of_eventuallyEq hzero').contDiffWithinAt

/-- A linear map of the plane with entries at most `A` has norm at most `4 A`. -/
theorem time_rates_site_crude_ring_aux_opnorm (T : R2 →L[ℝ] R2) (A : ℝ) (hA : 0 ≤ A)
    (h : ∀ c m : Fin 2, |T (e c) m| ≤ A) : ‖T‖ ≤ 4 * A := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have hw : w = w 0 • e 0 + w 1 • e 1 := BoussinesqBlowup.eq_smul_e_add_smul_e w
  have hc : ∀ c : Fin 2, |w c| ≤ ‖w‖ := fun c ↦ by
    have := PiLp.norm_apply_le w c
    simpa [Real.norm_eq_abs] using this
  have hTe : ∀ c : Fin 2, ‖T (e c)‖ ≤ 2 * A := fun c ↦ by
    have h2 : ‖T (e c)‖ ≤ |T (e c) 0| + |T (e c) 1| :=
      (PiLp.norm_le_sum_norm _).trans_eq (Fin.sum_univ_two _)
    linarith [h c 0, h c 1]
  calc ‖T w‖ = ‖w 0 • T (e 0) + w 1 • T (e 1)‖ := by
        conv_lhs => rw [hw]
        rw [map_add, map_smul, map_smul]
    _ ≤ |w 0| * ‖T (e 0)‖ + |w 1| * ‖T (e 1)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ‖w‖ * (2 * A) + ‖w‖ * (2 * A) :=
        add_le_add (mul_le_mul (hc 0) (hTe 0) (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul (hc 1) (hTe 1) (norm_nonneg _) (norm_nonneg _))
    _ = 4 * A * ‖w‖ := by ring

end Layer
end Ring
end EulerBlowup
