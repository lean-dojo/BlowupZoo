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
import BoussinesqBlowup.Evolution.Tower.Layers
import BoussinesqBlowup.Hypotheses
import BoussinesqBlowup.Kit.MixedBounds
import BoussinesqBlowup.TowerEstimates.TheoremR.Rates.ScheduleSizes
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import PDE.FDeriv.PartialDeriv.Support.Iterated

public import BoussinesqBlowup.SolutionConstruction.TimeRegularity.BackgroundRows.Thresholds
import BoussinesqBlowup.Lit.PotentialTheory

/-!
# The junk ratio and the split of the background

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `junkRatio_eventually_aux_chain_mono`: A larger `β` has a shorter halving chain.
* `junkRatio_eventually_aux_kmax_mono`: `kmaxβ` decreases in `β`.
* `junkRatio_eventually_aux_m0_mono`: `m0β` decreases in `β`.
* `junkRatio_eventually_aux_m0_lt`: If `m0 (b / 2) < n` then `1 / (4 (n + 11)) < b`.
* `junkRatio_eventually_aux_growth`: Any finite sum `x ∑ c_i x^c_i` is eventually below `e^(x/5)`.
* `timeReg_bgTimeData_aux_unif`: Finitely many monotone properties with witnesses have a common
  witness.
* `timeReg_bgTimeData_aux_A2ii_transfer`: Derivatives within an interval of a function equal to a
  smooth one agree with the derivatives within `[0, ∞)` of the latter.
* `timeReg_bgTimeData_aux_A2ii_dsum`: The iterated derivative of a finite sum is the sum.
* `timeReg_bgTimeData_aux_A2ii_pack`: Derivatives of a function equal to a jointly smooth field are
  the field's time derivatives, which are smooth in space.
* `timeReg_bgTimeData_aux_A2ii_opnorm`: A matrix with entries at most `B` has norm at most `2 B`.
* `timeReg_bgTimeData_aux_A2ii_Jop_norm`: The rotation by a right angle has norm at most `1`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace SolutionConstruction
open Layer Tower
variable {κ : ℝ} {Pr : Profiles}
open Reg PDE

/-- A larger `β` has a shorter halving chain. -/
theorem junkRatio_eventually_aux_chain_mono {b b' : ℝ} (hb : 0 < b) (hbb : b ≤ b') :
    Layer.halvingChain b' ⊆ Layer.halvingChain b := by
  unfold Layer.halvingChain
  apply Finset.image_subset_image
  apply Finset.range_subset_range.2
  have h1 : (1 / 80 : ℝ) / b' ≤ (1 / 80) / b := div_le_div_of_nonneg_left (by norm_num) hb hbb
  have h2 : Real.logb 2 ((1 / 80) / b') ≤ Real.logb 2 ((1 / 80) / b) :=
    Real.logb_le_logb_of_le (by norm_num) (div_pos (by norm_num) (lt_of_lt_of_le hb hbb)) h1
  have := Nat.floor_le_floor h2
  omega

/-- `kmaxβ` decreases in `β`. -/
theorem junkRatio_eventually_aux_kmax_mono {b b' : ℝ} (hb : 0 < b) (hbb : b ≤ b') :
    Layer.kmaxβ b' ≤ Layer.kmaxβ b := by
  unfold Layer.kmaxβ
  have h1 : 1 / (8 * b') ≤ 1 / (8 * b) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have h2 : 1 / b' ^ 2 ≤ 1 / b ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hb.le hbb 2)
  have hf := Nat.floor_le_floor h1
  have hc := Nat.ceil_le_ceil h2
  have h3 : Nat.floor (1 / (8 * b')) - 10 ≤ Nat.floor (1 / (8 * b)) - 10 :=
    Nat.sub_le_sub_right hf 10
  have h4 : (Nat.ceil (1 / b' ^ 2) + 1) * (2 * Nat.ceil (1 / b' ^ 2) + 2) ≤
      (Nat.ceil (1 / b ^ 2) + 1) * (2 * Nat.ceil (1 / b ^ 2) + 2) :=
        Nat.mul_le_mul (by omega) (by omega)
  omega

/-- `m0β` decreases in `β`. -/
theorem junkRatio_eventually_aux_m0_mono {b b' : ℝ} (hb : 0 < b) (hbb : b ≤ b') :
    Tower.m0β b' ≤ Tower.m0β b := by
  unfold Tower.m0β
  have h1 : 1 / (8 * b') ≤ 1 / (8 * b) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  exact Nat.sub_le_sub_right (Nat.floor_le_floor h1) 10

/-- If `m0 (b / 2) < n` then `1 / (4 (n + 11)) < b`. -/
theorem junkRatio_eventually_aux_m0_lt {b : ℝ} (hb : 0 < b) {n : ℕ} (h : Tower.m0β (b / 2) < n) :
    1 / (4 * ((n : ℝ) + 11)) < b := by
  unfold Tower.m0β at h
  have h1 : Nat.floor (1 / (8 * (b / 2))) < n + 10 := by omega
  have h2 : 1 / (8 * (b / 2)) < (n : ℝ) + 11 := by
    have := Nat.lt_of_floor_lt h1
    push_cast at this; linarith
  rw [show 8 * (b / 2) = 4 * b by ring] at h2
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ (by positivity)] at h2
  linarith

/-- Any finite sum `x ∑ c_i x^c_i` is eventually below `e^(x/5)`. -/
theorem junkRatio_eventually_aux_growth {ι : Type*} (s : Finset ι) (c : ι → ℝ) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → x * ∑ i ∈ s, c i * x ^ c i ≤ Real.exp (x / 5) := by
  have hlo : (fun x : ℝ ↦ ∑ i ∈ s, c i * x ^ (c i + 1)) =o[atTop] fun x ↦ Real.exp (1 / 5 * x) := by
    apply Asymptotics.IsLittleO.fun_sum
    intro i _
    exact (isLittleO_rpow_exp_pos_mul_atTop (c i + 1) (by norm_num)).const_mul_left (c i)
  have hev := hlo.def zero_lt_one
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X₀, hX₀⟩ := hev
  refine ⟨max X₀ 1, fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have h := hX₀ x (le_trans (le_max_left _ _) hx)
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h
  have heq : x * ∑ i ∈ s, c i * x ^ c i = ∑ i ∈ s, c i * x ^ (c i + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.rpow_add_one hx0.ne']; ring
  rw [heq, show x / 5 = 1 / 5 * x by ring]
  exact (le_abs_self _).trans h

/-- Finitely many monotone properties with witnesses have a common witness. -/
theorem timeReg_bgTimeData_aux_unif (N : ℕ) (Q : ℕ → ℝ → Prop)
    (hmono : ∀ j C C', C ≤ C' → Q j C → Q j C')
    (h : ∀ j ≤ N, ∃ C : ℝ, 0 ≤ C ∧ Q j C) : ∃ C : ℝ, 0 ≤ C ∧ ∀ j ≤ N, Q j C := by
  induction N with
  | zero =>
    obtain ⟨C, hC0, hC⟩ := h 0 le_rfl
    exact ⟨C, hC0, fun j hj ↦ by rw [Nat.le_zero.1 hj]; exact hC⟩
  | succ N ih =>
    obtain ⟨C, hC0, hC⟩ := ih (fun j hj ↦ h j (by omega))
    obtain ⟨C', _, hC'⟩ := h (N + 1) le_rfl
    refine ⟨max C C', le_max_of_le_left hC0, fun j hj ↦ ?_⟩
    rcases Nat.lt_or_ge j (N + 1) with hlt | hge
    · exact hmono j C _ (le_max_left _ _) (hC j (by omega))
    · have : j = N + 1 := le_antisymm hj hge
      rw [this]; exact hmono _ C' _ (le_max_right _ _) hC'

/-- Iterated derivatives within an interior interval agree with those within `[0, ∞)`. -/
private theorem timeReg_bgTimeData_aux_set (f : ℝ → ℝ) (T₂ a b t : ℝ) (ha : 0 ≤ a)
    (hab : a < b) (hb : b < T₂)
    (hf : ContDiffOn ℝ ∞ f (Icc 0 T₂)) (ht : t ∈ Icc a b) (i : ℕ) :
    iteratedDerivWithin i f (Icc a b) t = iteratedDerivWithin i f (Ici 0) t := by
  have h1 : iteratedDerivWithin i f (Icc a b) t = iteratedDerivWithin i f (Icc 0 T₂) t := by
    unfold iteratedDerivWithin
    rw [iteratedFDerivWithin_subset (Icc_subset_Icc ha hb.le) (uniqueDiffOn_Icc hab)
      (uniqueDiffOn_Icc (by linarith)) (hf.of_le (by exact_mod_cast le_top)) ht]
  have h2 : iteratedDerivWithin i f (Icc 0 T₂) t = iteratedDerivWithin i f (Ici 0) t := by
    unfold iteratedDerivWithin
    rw [iteratedFDerivWithin_congr_set]
    have hnb : Iio T₂ ∈ 𝓝 t := Iio_mem_nhds (lt_of_le_of_lt ht.2 hb)
    filter_upwards [hnb] with s hs
    apply propext
    show s ∈ Icc 0 T₂ ↔ s ∈ Ici 0
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, le_of_lt hs⟩⟩
  rw [h1, h2]

/-- Time derivatives of a jointly smooth field are smooth in space. -/
private theorem timeReg_bgTimeData_aux_xslice (a b : ℝ) (hab : a < b) (F : ℝ × R2 → ℝ)
    (hF : ContDiffOn ℝ ∞ F (Icc a b ×ˢ univ)) (i : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
    ContDiff ℝ ∞ (fun x : R2 ↦ iteratedDerivWithin i (fun s ↦ F (s, x)) (Icc a b) t) := by
  have h := Kit.contDiffOn_iteratedDerivWithin_slice_fst a b hab F hF i
  have hmap : ContDiff ℝ ∞ (fun x : R2 ↦ ((t, x) : ℝ × R2)) := contDiff_const.prodMk contDiff_id
  have h2 := h.comp_contDiff hmap (fun x ↦ ⟨ht, mem_univ _⟩)
  exact h2

/-- Derivatives within an interval of a function equal to a smooth one agree with the derivatives
within `[0, ∞)` of the latter. -/
theorem timeReg_bgTimeData_aux_A2ii_transfer (f g : ℝ → ℝ) (T₂ a b t : ℝ) (ha : 0 ≤ a)
    (hab : a < b) (hb : b < T₂)
    (hg : ContDiffOn ℝ ∞ g (Icc 0 T₂)) (hfg : EqOn f g (Icc a b)) (ht : t ∈ Icc a b) (i : ℕ) :
    iteratedDerivWithin i f (Icc a b) t = iteratedDerivWithin i g (Ici 0) t := by
  rw [iteratedDerivWithin_congr hfg ht]
  exact timeReg_bgTimeData_aux_set g T₂ a b t ha hab hb hg ht i

/-- The iterated derivative of a finite sum is the sum. -/
theorem timeReg_bgTimeData_aux_A2ii_dsum {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {ι : Type*} (u : Finset ι)
    (f : ι → ℝ → F') {S : Set ℝ} {t : ℝ} (hS : UniqueDiffOn ℝ S) (ht : t ∈ S) {n : ℕ}
    (h : ∀ j ∈ u, ContDiffWithinAt ℝ n (f j) S t) :
    iteratedDerivWithin n (fun s ↦ ∑ j ∈ u, f j s) S t = ∑ j ∈ u,
      iteratedDerivWithin n (f j) S t := by
  unfold iteratedDerivWithin
  rw [show (fun s ↦ ∑ j ∈ u, f j s) = ∑ j ∈ u, f j from (Finset.sum_fn u f).symm,
    iteratedFDerivWithin_sum_apply hS ht h, sum_apply]

/-- Derivatives of a function equal to a jointly smooth field are the field's time derivatives,
which are smooth in space. -/
theorem timeReg_bgTimeData_aux_A2ii_pack (F G : ℝ → R2 → ℝ) (T₂ a b : ℝ) (ha : 0 ≤ a)
    (hab : a < b) (hb : b < T₂)
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ F z.1 z.2) (Icc 0 T₂ ×ˢ univ))
    (hGF : ∀ s ∈ Icc a b, ∀ x, G s x = F s x) (i : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
    (∀ x, ContDiffOn ℝ ∞ (fun s ↦ G s x) (Icc a b)) ∧
    (∀ x, iteratedDerivWithin i (fun s ↦ G s x) (Icc a b) t = Designed.dtj i F t x) ∧
    ContDiff ℝ ∞ (Designed.dtj i F t) := by
  have hT₂ : 0 < T₂ := by linarith
  have hslice : ∀ x, ContDiffOn ℝ ∞ (fun s ↦ F s x) (Icc 0 T₂) := fun x ↦
    hF.comp (contDiffOn_id.prodMk contDiffOn_const) (fun s hs ↦ ⟨hs, mem_univ _⟩)
  have htT : t < T₂ := lt_of_le_of_lt ht.2 hb
  refine ⟨fun x ↦ ((hslice x).mono (Icc_subset_Icc ha hb.le)).congr (fun s hs ↦ hGF s hs x),
      fun x ↦ ?_, ?_⟩
  · unfold Designed.dtj
    exact timeReg_bgTimeData_aux_A2ii_transfer _ _ T₂ a b t ha hab hb (hslice x)
        (fun s hs ↦ hGF s hs x) ht i
  · have h := timeReg_bgTimeData_aux_xslice 0 T₂ hT₂ (fun z ↦ F z.1 z.2) hF i t
        ⟨ha.trans ht.1, htT.le⟩
    have he : Designed.dtj i F t = fun x ↦ iteratedDerivWithin i (fun s ↦ F s x) (Icc 0 T₂) t := by
      funext x; unfold Designed.dtj;
          exact (Analysis.iteratedDerivWithin_Icc_eq_Ici _ T₂ t htT i).symm
    rw [he]; exact h

/-- A matrix with entries at most `B` has norm at most `2 B`. -/
theorem timeReg_bgTimeData_aux_A2ii_opnorm (K : R2 →L[ℝ] R2) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ j c : Fin 2, |K (e j) c| ≤ B) : ‖K‖ ≤ 2 * B := by
  refine ContinuousLinearMap.opNorm_le_bound K (by positivity) (fun v ↦ ?_)
  have hv : v = v 0 • e 0 + v 1 • e 1 := by
    ext i; fin_cases i <;> simp [e]
  have hKv : ∀ c : Fin 2, (K v) c = v 0 * K (e 0) c + v 1 * K (e 1) c := by
    intro c
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul]
  have hnK : ‖K v‖ ^ 2 = (K v) 0 ^ 2 + (K v) 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs]
  have hnv : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs,
        Real.norm_eq_abs, sq_abs, sq_abs]
  have hrow : ∀ c : Fin 2, (K v) c ^ 2 ≤ ‖v‖ ^ 2 * (2 * B ^ 2) := by
    intro c
    rw [hKv c, hnv]
    have ha := h 0 c
    have hb := h 1 c
    have ha2 : K (e 0) c ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    have hb2 : K (e 1) c ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
    nlinarith [sq_nonneg (v 0 * K (e 1) c - v 1 * K (e 0) c), sq_nonneg (v 0),
        sq_nonneg (v 1), ha2, hb2,
      mul_nonneg (sq_nonneg (v 0)) (sub_nonneg.2 hb2),
        mul_nonneg (sq_nonneg (v 1)) (sub_nonneg.2 ha2)]
  have hsq : ‖K v‖ ^ 2 ≤ (2 * B * ‖v‖) ^ 2 := by grind
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq

/-- The rotation by a right angle has norm at most `1`. -/
theorem timeReg_bgTimeData_aux_A2ii_Jop_norm : ‖(Tower.Jop : R2 →L[ℝ] R2)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v ↦ ?_)
  have hJ : Tower.Jop v = perp v := by
    unfold Tower.Jop
    ext j
    fin_cases j <;>
      simp [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        BoussinesqBlowup.inner_coord, e, (Tower.frame2D_facts_aux_perp_coord v).1,
        (Tower.frame2D_facts_aux_perp_coord v).2]
  rw [hJ, one_mul, frame2D_facts_aux_norm_perp]

end SolutionConstruction
end BoussinesqBlowup
