/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import PDE.Analysis.Normed.PiLp.CompareExp
import PDE.FDeriv.PartialDeriv.Energy

public import BoussinesqBlowup.Lit.CalderonZygmund.Bogovskii.VariableKernel.Splitting

/-!
# The `L^p` bound for the derivative of Bogovskii's operator

The localised Calderón-Zygmund part is bounded on `L^p` by `varKernel_Lp` (`eLpNorm_bogCZOp_le`),
which with the other two parts gives `|(bogOp η (∂ⱼ g))ᵢ|_{L^p} ≤ C |g|_{L^p}`
(`eLpNorm_bogOp_fderiv_right_le`). Summing over entries gives `eLpNorm_fderiv_bogOp_le`:
`|D bogOp η g|_{L^p} ≤ C |g|_{L^p}` for `g` supported in a fixed ball. Variable kernels and their
`L^p` bound are in `BoussinesqBlowup.Lit.CalderonZygmund.Bogovskii.VariableKernel.Fourier`, and the
splitting of the derivative of Bogovskii's operator is in
`BoussinesqBlowup.Lit.CalderonZygmund.Bogovskii.VariableKernel.Splitting`.

## References

* M. E. Bogovskii, *Solution of the first boundary value problem for the equation of continuity of
  an incompressible medium*, Dokl. Akad. Nauk SSSR 248 (1979), no. 5, 1037–1040 (Russian),
  [Math-Net.Ru](https://www.mathnet.ru/eng/dan43056); English translation in Sov. Math. Dokl. 20
  (1979), 1094–1098. The origin of the operator.
* E. M. Stein, *Singular Integrals and Differentiability Properties of Functions*, Princeton
  Mathematical Series 30, Princeton University Press, 1970,
  [doi:10.1515/9781400883882](https://doi.org/10.1515/9781400883882). Chapter II, Singular
  Integrals, on `L^p` estimates of Calderón-Zygmund type.
-/

public section

set_option maxSynthPendingDepth 3
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal Convolution FourierTransform RealInnerProductSpace
noncomputable section
namespace BoussinesqBlowup.Lit.CalderonZygmund
variable {n : ℕ}

/-- The localised Calderón-Zygmund part is bounded on `L^p`, uniformly in `0 < ε < 1`, by
`varKernel_Lp`. -/
private theorem eLpNorm_bogCZOp_le {η : En n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (i j : Fin n) (R₀ R₁ : ℝ) (hR : R₀ ≤ R₁) (p : ℝ) (hp : 1 < p) :
    ∃ C, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ g : En n → ℝ, SmoothCpt g →
      tsupport g ⊆ closedBall 0 R₀ →
        eLpNorm (fun x ↦ (plateau R₁ : ContDiffBump (0 : En n)) x * bogCZOp η i j ε g x)
            (ENNReal.ofReal p) volume
          ≤ ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) volume := by
  have hn : 0 < n := Fin.pos i
  obtain ⟨L, _, hVK⟩ := varKernel_bogCZloc hη hηc R₁ i j
  obtain ⟨C, hC0, hC⟩ := varKernel_Lp n hn L (|R₁| + 2) p hp
  refine ⟨C, hC0, ?_⟩
  intro ε hε hε1 g hg hgR
  set gc : En n → ℂ := fun x ↦ ((g x : ℝ) : ℂ) with hgc_def
  have hgc_cd : ContDiff ℝ ∞ gc := Complex.ofRealCLM.contDiff.comp hg.1
  have hgc_cpt : HasCompactSupport gc := hg.2.comp_left Complex.ofReal_zero
  have hgc : BoundedCompactSupport gc := BoundedCompactSupport.of_contDiff hgc_cd hgc_cpt
  have hgc_supp : tsupport gc ⊆ closedBall 0 (|R₁| + 2) := by
    refine (tsupport_comp_subset Complex.ofReal_zero g).trans (hgR.trans ?_)
    apply closedBall_subset_closedBall
    have : R₁ ≤ |R₁| := le_abs_self R₁
    linarith
  have key := hC _ hVK ε hε hε1 gc hgc hgc_supp
  have h_eq : varTrunc (bogCZloc η R₁ i j) ε gc
      = fun x ↦ (((plateau R₁ : ContDiffBump (0 : En n)) x * bogCZOp η i j ε g x : ℝ) : ℂ) := by
    funext x
    simp only [varTrunc, bogCZloc, bogCZOp, hgc_def]
    rw [← integral_const_mul, ← integral_complex_ofReal]
    congr 1
    funext z
    push_cast
    ring
  rw [h_eq] at key
  have h1 : eLpNorm (fun x ↦
      (((plateau R₁ : ContDiffBump (0 : En n)) x * bogCZOp η i j ε g x : ℝ) : ℂ))
      (ENNReal.ofReal p) volume
      = eLpNorm (fun x ↦ (plateau R₁ : ContDiffBump (0 : En n)) x * bogCZOp η i j ε g x)
        (ENNReal.ofReal p) volume := by
    have hPc : Continuous fun x ↦ (plateau R₁ : ContDiffBump (0 : En n)) x * bogCZOp η i j ε g x :=
      (plateau R₁ : ContDiffBump (0 : En n)).continuous.mul
        (continuous_bogTrunc_pieces hη hηc hg.1 hg.2 i j hε).2.2.1
    exact eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp hPc).aestronglyMeasurable
      hPc.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ Complex.norm_real _)
  have h2 : eLpNorm gc (ENNReal.ofReal p) volume = eLpNorm g (ENNReal.ofReal p) volume :=
    eLpNorm_congr_norm_ae hgc_cd.continuous.aestronglyMeasurable
      hg.1.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ Complex.norm_real _)
  rw [h1, h2] at key
  exact key

/-- `|(bogOp η (∂ⱼ g))ᵢ|_{L^p} ≤ C |g|_{L^p}` for smooth `g` supported in a fixed ball. -/
private theorem eLpNorm_bogOp_fderiv_right_le {η : En n → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (i j : Fin n) (R₀ p : ℝ) (hp : 1 < p) :
    ∃ C, 0 ≤ C ∧ ∀ g : En n → ℝ, SmoothCpt g → tsupport g ⊆ closedBall 0 R₀ →
      eLpNorm (fun x ↦ (bogOp η (fun y ↦ fderiv ℝ g y (EuclideanSpace.single j (1 : ℝ))) x) i)
          (ENNReal.ofReal p) volume
        ≤ ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) volume := by
  obtain ⟨Rη, hηR⟩ := hηc.isCompact.isBounded.subset_closedBall (0 : En n)
  set R₁ : ℝ := max R₀ Rη
  have hR : R₀ ≤ R₁ := le_max_left _ _
  obtain ⟨C₁, hC₁, h₁⟩ := eLpNorm_bogWeakOp_le hη hηc i j R₀ R₁ p hp
  obtain ⟨C₂, hC₂, h₂⟩ := eLpNorm_bogBdry_le hη hηc i j R₀ R₁ p hp
  obtain ⟨C₃, hC₃, h₃⟩ := eLpNorm_bogCZOp_le hη hηc i j R₀ R₁ hR p hp
  refine ⟨C₁ + C₃ + C₂, by positivity, ?_⟩
  intro g hg hgR
  have hp1 : 1 ≤ ENNReal.ofReal p := by cas
  obtain ⟨_, _, hhsupp⟩ := smoothCpt_fderiv_apply hg.1 hg.2 (EuclideanSpace.single j (1 : ℝ))
  set ε : ℕ → ℝ := fun k ↦ 1 / (((k + 1 : ℕ) : ℝ) + 1) with hε_def
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by rw [hε_def]; positivity
  have hε_lt : ∀ k, ε k < 1 := fun k ↦ by
    rw [hε_def]
    have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
    rw [div_lt_one (by positivity)]
    linarith
  have hε_tend : Tendsto ε atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun k ↦ hε_pos k⟩
    exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  set B : Set (En n) := closedBall (0 : En n) R₁ with hB
  have hBm : MeasurableSet B := measurableSet_closedBall
  set f : ℕ → En n → ℝ := fun k ↦ B.indicator (bogTruncD η i j (ε k) g) with hf_def
  set F : En n → ℝ := fun x ↦
      (bogOp η (fun y ↦ fderiv ℝ g y (EuclideanSpace.single j (1 : ℝ))) x) i with hF_def
  have hf_meas : ∀ k, AEStronglyMeasurable (f k) volume := fun k ↦
    ((continuous_bogTrunc_pieces hη hηc
      hg.1 hg.2 i j (hε_pos k)).1.aestronglyMeasurable).indicator hBm
  have hlim : ∀ᵐ x ∂(volume : Measure (En n)), Tendsto (fun k ↦ f k x) atTop (𝓝 (F x)) := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    by_cases hx : x ∈ B
    · have hfx : (fun k ↦ f k x) = fun k ↦ bogTruncD η i j (ε k) g x := by
        funext k; simp only [hf_def, Set.indicator_of_mem hx]
      rw [hfx]
      exact (tendsto_bogTruncD hη hηc hg.1 hg.2 i j x).comp hε_tend
    · have hfx : (fun k ↦ f k x) = fun _ ↦ 0 := by cas
      have hx' : max R₀ Rη < ‖x‖ := by
        rw [hB, mem_closedBall_zero_iff, not_le] at hx; exact hx
      have hFx : F x = 0 := by
        simp only [hF_def, bogOp_eq_zero_of_norm_gt hηR (hhsupp.trans hgR) hx', PiLp.zero_apply]
      rw [hfx, hFx]
      exact tendsto_const_nhds
  have hF_meas : AEStronglyMeasurable F volume :=
    aestronglyMeasurable_of_tendsto_ae atTop hf_meas hlim
  have fatou := MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm (p := ENNReal.ofReal p) hf_meas F
    hF_meas hlim
  refine fatou.trans ?_
  apply Filter.liminf_le_of_frequently_le'
  refine Filter.Frequently.of_forall fun k ↦ ?_
  set W : En n → ℝ := B.indicator (bogWeakOp η i j (ε k) g) with hW
  set P : En n → ℝ := fun x ↦ (plateau R₁ : ContDiffBump (0 : En n)) x * bogCZOp η i j (ε k) g x
    with hP
  set D : En n → ℝ := B.indicator (bogBdry η i j (ε k) g) with hD
  have hfk : f k = W + B.indicator P - D := by
    funext x
    simp only [hf_def, hW, hP, hD, Pi.add_apply, Pi.sub_apply]
    by_cases hx : x ∈ B
    · simp only [Set.indicator_of_mem hx]
      have hpl : (plateau R₁ : ContDiffBump (0 : En n)) x = 1 := by
        apply ContDiffBump.one_of_mem_closedBall
        rw [mem_closedBall, dist_zero_right]
        rw [hB, mem_closedBall_zero_iff] at hx
        change ‖x‖ ≤ |R₁| + 1
        linarith [le_abs_self R₁]
      rw [hpl, one_mul, bogTruncD_eq hη hηc hg.1 hg.2 i j (hε_pos k) x]
    · simp only [Set.indicator_of_notMem hx]; ring
  rw [hfk]
  calc eLpNorm (W + B.indicator P - D) (ENNReal.ofReal p) volume
      ≤ eLpNorm (W + B.indicator P) (ENNReal.ofReal p) volume +
        eLpNorm D (ENNReal.ofReal p) volume :=
        eLpNorm_sub_le hp1
    _ ≤ (eLpNorm W (ENNReal.ofReal p) volume + eLpNorm (B.indicator P) (ENNReal.ofReal p) volume)
          + eLpNorm D (ENNReal.ofReal p) volume := by
        gcongr; exact eLpNorm_add_le hp1
    _ ≤ (eLpNorm W (ENNReal.ofReal p) volume + eLpNorm P (ENNReal.ofReal p) volume)
          + eLpNorm D (ENNReal.ofReal p) volume := by
        gcongr; exact eLpNorm_indicator_le P hBm.nullMeasurableSet
    _ ≤ (ENNReal.ofReal C₁ * eLpNorm g (ENNReal.ofReal p) volume
          + ENNReal.ofReal C₃ * eLpNorm g (ENNReal.ofReal p) volume)
          + ENNReal.ofReal C₂ * eLpNorm g (ENNReal.ofReal p) volume := by
        gcongr
        · exact h₁ (ε k) (hε_pos k) (hε_lt k) g hg hgR
        · exact h₃ (ε k) (hε_pos k) (hε_lt k) g hg hgR
        · exact h₂ (ε k) (hε_pos k) (hε_lt k) g hg hgR
    _ = ENNReal.ofReal (C₁ + C₃ + C₂) * eLpNorm g (ENNReal.ofReal p) volume := by
        rw [ENNReal.ofReal_add (by positivity) hC₂, ENNReal.ofReal_add hC₁ hC₃]
        ring

/-- `|w| ≤ Σᵢ |wᵢ|`. -/
private theorem norm_clm_le_sum_entries_aux (w : En n) :
    ‖w‖ ≤ ∑ i, |w i| :=
  PiLp.norm_le_sum_norm w

/-- The operator norm of a linear map is at most the sum of the absolute values of its entries. -/
private theorem norm_clm_le_sum_entries (A : En n →L[ℝ] En n) :
    ‖A‖ ≤ ∑ j, ∑ i, |(A (EuclideanSpace.single j (1 : ℝ))) i| :=
  A.norm_le_sum_norm_apply_single.trans (Finset.sum_le_sum fun _ _ ↦ norm_clm_le_sum_entries_aux _)

/-- A coordinate of a continuous vector field is continuous. -/
private theorem eLpNorm_fderiv_bogOp_le_aux_coord (i : Fin n) {f : En n → En n}
    (hf : Continuous f) :
    Continuous (fun x ↦ (f x) i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hf

/-- The `L^p` bound on first derivatives of Bogovskii's field: `|D bogOp η g|_{L^p} ≤ C |g|_{L^p}`
for `1 < p < ∞` and smooth `g` supported in a fixed ball. -/
theorem eLpNorm_fderiv_bogOp_le {η : En n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (R₀ p : ℝ) (hp : 1 < p) :
    ∃ C, 0 ≤ C ∧ ∀ g : En n → ℝ, SmoothCpt g → tsupport g ⊆ closedBall 0 R₀ →
      eLpNorm (fun x ↦ fderiv ℝ (bogOp η g) x) (ENNReal.ofReal p) volume
        ≤ ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) volume := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by cas
  have hdη := fun j : Fin n ↦ smoothCpt_fderiv_apply hη hηc (EuclideanSpace.single j (1 : ℝ))
  choose C1 hC1 hB1 using fun j : Fin n ↦
    eLpNorm_bogOp_le (hdη j).1 (hdη j).2.1 R₀ (ENNReal.ofReal p) hp1
  choose C2 hC2 hB2 using fun i j : Fin n ↦ eLpNorm_bogOp_fderiv_right_le hη hηc i j R₀ p hp
  refine ⟨∑ j, ∑ i, (C1 j + C2 i j),
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ add_nonneg (hC1 j) (hC2 i j), ?_⟩
  intro g hg hgR
  obtain ⟨hgs, hgc⟩ := hg
  have hdg := fun j : Fin n ↦ smoothCpt_fderiv_apply hgs hgc (EuclideanSpace.single j (1 : ℝ))
  set a : Fin n → En n → En n :=
    fun j ↦ bogOp (fun y ↦ fderiv ℝ η y (EuclideanSpace.single j (1 : ℝ))) g
  set b : Fin n → En n → En n :=
    fun j ↦ bogOp η (fun y ↦ fderiv ℝ g y (EuclideanSpace.single j (1 : ℝ)))
  have hca : ∀ j, Continuous (a j) := fun j ↦
    (contDiff_bogOp (hdη j).1 (hdη j).2.1 hgs hgc).continuous
  have hcb : ∀ j, Continuous (b j) := fun j ↦
    (contDiff_bogOp hη hηc (hdg j).1 (hdg j).2.1).continuous
  have hpt : ∀ x, ‖fderiv ℝ (bogOp η g) x‖ ≤ ∑ j, ∑ i, (‖a j x‖ + ‖(b j x) i‖) := by
    intro x
    refine (norm_clm_le_sum_entries _).trans (Finset.sum_le_sum fun j _ ↦
      Finset.sum_le_sum fun i _ ↦ ?_)
    rw [fderiv_bogOp_apply hη hηc (hgs.of_le (by simp)) hgc x (EuclideanSpace.single j (1 : ℝ))]
    change |(a j x + b j x) i| ≤ ‖a j x‖ + ‖(b j x) i‖
    rw [PiLp.add_apply, Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    simpa using PiLp.norm_apply_le (a j x) i
  have hfun : (fun x ↦ ∑ j, ∑ i, (‖a j x‖ + ‖(b j x) i‖)) =
      ∑ j, ∑ i, ((fun x ↦ ‖a j x‖) + fun x ↦ ‖(b j x) i‖) := by
    funext x
    simp only [Finset.sum_apply, Pi.add_apply]
  calc eLpNorm (fun x ↦ fderiv ℝ (bogOp η g) x) (ENNReal.ofReal p) volume
      ≤ eLpNorm (fun x ↦ ∑ j, ∑ i, (‖a j x‖ + ‖(b j x) i‖)) (ENNReal.ofReal p) volume :=
        eLpNorm_mono_real ((contDiff_bogOp hη hηc hgs hgc).continuous_fderiv
          (by simp)).aestronglyMeasurable hpt
    _ = eLpNorm (∑ j, ∑ i, ((fun x ↦ ‖a j x‖) + fun x ↦ ‖(b j x) i‖))
        (ENNReal.ofReal p) volume := by
        grind
    _ ≤ ∑ j, eLpNorm (∑ i, ((fun x ↦ ‖a j x‖) + fun x ↦ ‖(b j x) i‖))
        (ENNReal.ofReal p) volume := by
        exact eLpNorm_sum_le hp1
    _ ≤ ∑ j, ∑ i, eLpNorm ((fun x ↦ ‖a j x‖) + fun x ↦ ‖(b j x) i‖) (ENNReal.ofReal p) volume := by
        exact Finset.sum_le_sum fun j _ ↦ eLpNorm_sum_le hp1
    _ ≤ ∑ j, ∑ i, (eLpNorm (a j) (ENNReal.ofReal p) volume +
          eLpNorm (fun x ↦ (b j x) i) (ENNReal.ofReal p) volume) := by
        refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
        calc eLpNorm ((fun x ↦ ‖a j x‖) + fun x ↦ ‖(b j x) i‖) (ENNReal.ofReal p) volume
            ≤ eLpNorm (fun x ↦ ‖a j x‖) (ENNReal.ofReal p) volume +
                eLpNorm (fun x ↦ ‖(b j x) i‖) (ENNReal.ofReal p) volume :=
              eLpNorm_add_le hp1
          _ = _ := by
              rw [eLpNorm_norm _ (hca j).aestronglyMeasurable,
                eLpNorm_norm _ (eLpNorm_fderiv_bogOp_le_aux_coord i (hcb j)).aestronglyMeasurable]
    _ ≤ ∑ j, ∑ i, (ENNReal.ofReal (C1 j) * eLpNorm g (ENNReal.ofReal p) volume +
          ENNReal.ofReal (C2 i j) * eLpNorm g (ENNReal.ofReal p) volume) := by
        refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ add_le_add ?_ ?_
        · exact hB1 j g ⟨hgs, hgc⟩ hgR
        · exact hB2 i j g ⟨hgs, hgc⟩ hgR
    _ = ENNReal.ofReal (∑ j, ∑ i, (C1 j + C2 i j)) * eLpNorm g (ENNReal.ofReal p) volume := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ Finset.sum_nonneg fun i _ ↦
          add_nonneg (hC1 j) (hC2 i j)), Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ add_nonneg (hC1 j) (hC2 i j)), Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ENNReal.ofReal_add (hC1 j) (hC2 i j), add_mul]

/-- The `L^p` norm of the zeroth derivative is the `L^p` norm of the function. -/
theorem bogOp_sobolev_bound_aux0 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : En n → F) (p : ℝ≥0∞) :
    eLpNorm (iteratedFDeriv ℝ 0 f) p volume = eLpNorm f p volume := by
  set e := (continuousMultilinearCurryFin0 ℝ (En n) F).symm
  rw [iteratedFDeriv_zero_eq_comp]
  by_cases hf : AEStronglyMeasurable f volume
  · exact eLpNorm_congr_norm_ae (e.continuous.comp_aestronglyMeasurable hf) hf
      (Eventually.of_forall fun x ↦ e.norm_map _)
  · have hf' : ¬AEStronglyMeasurable (fun x ↦ e (f x)) volume :=
      fun h ↦ hf (e.isometry.isEmbedding.aestronglyMeasurable_comp_iff.1 h)
    exact (eLpNorm_of_not_aestronglyMeasurable hf').trans
      (eLpNorm_of_not_aestronglyMeasurable hf).symm

/-- The `L^p` norm of the first iterated derivative is that of the derivative. -/
theorem bogOp_sobolev_bound_aux1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : En n → F) (p : ℝ≥0∞) :
    eLpNorm (iteratedFDeriv ℝ 1 f) p volume = eLpNorm (fun x ↦ fderiv ℝ f x) p volume := by
  set e := (continuousMultilinearCurryFin1 ℝ (En n) F).symm
  have he : iteratedFDeriv ℝ 1 f = fun x ↦ e (fderiv ℝ f x) := by
    funext x
    ext m
    simp [e]
  rw [he]
  by_cases hf : AEStronglyMeasurable (fun x ↦ fderiv ℝ f x) volume
  · exact eLpNorm_congr_norm_ae (e.continuous.comp_aestronglyMeasurable hf) hf
      (Eventually.of_forall fun x ↦ e.norm_map _)
  · have hf' : ¬AEStronglyMeasurable (fun x ↦ e (fderiv ℝ f x)) volume :=
      fun h ↦ hf (e.isometry.isEmbedding.aestronglyMeasurable_comp_iff.1 h)
    exact (eLpNorm_of_not_aestronglyMeasurable hf').trans
      (eLpNorm_of_not_aestronglyMeasurable hf).symm

end BoussinesqBlowup.Lit.CalderonZygmund
