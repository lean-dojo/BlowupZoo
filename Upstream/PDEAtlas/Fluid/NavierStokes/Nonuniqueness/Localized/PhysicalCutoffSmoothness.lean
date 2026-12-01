/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Fluid.NavierStokes.Nonuniqueness.PhysicalCutoffSmoothness
public import Upstream.PDEAtlas.Fluid.NavierStokes.Nonuniqueness.Localized.PhysicalTimeRegularity

/-!
# The physical cutoff field is a smooth path

## Motivation

Hou, Wang and Yang (arXiv:2509.25116v3, p. 20) conclude: "so u is smooth for t > 0".
`PhysicalTimeRegularity` reduces this, on `(0, 1) × ℝ³`, to one fact, which PDEAtlas proves for
its explicit remainder: the cutoff field `-e^{tΔ} w` is a smooth path in time in every
`W^{k,∞}` and every `W^{k,4}`. Which properties of the remainder does the proof use?

## The idea

Symbol decay of order `-1`, which the remainder of every localization has
(`Localization.hasSymbolDecay_remainder`). All derivatives of `w` are bounded. The Laplacian
`Δw` has symbol decay of order `-3`, so all its derivatives are square integrable and `Δw`
lies in every `Hᴺ`. The heat flow `s ↦ e^{sΔ} Δw` is then a smooth path in vector `Hᴺ` on
`s > 0`. For `t > 0`

`e^{tΔ} w = e^{Δ/2} w + Ψ(t)`, `Ψ(t) = ∫_{1/2}^t e^{sΔ} Δw ds`.

The first term does not depend on `t`, and all its derivatives lie in `Lʳ` for `4 ≤ r ≤ ∞`. The
increment `Ψ` is a smooth path in vector `H^{k+3}`, which embeds in `W^{k,∞}` and in `W^{k,4}`.
The remainder decays like `‖x‖⁻¹` and need not be square integrable, so the path is split.

## Main results

* `dilateField_cutoffFieldFn` (**all** localizations, all `t > 0`): the cutoff field is `-e^{tΔ} w`.
* `cutoffIncrement` (definition), `contDiffOn_cutoffIncrement`,
  `baseRepresentative_cutoffIncrement_ae` (**all** localizations, all `N`): `Ψ` in vector `Hᴺ`
  is smooth on `t > 0`, and `Ψ(t) = e^{tΔ} w - e^{Δ/2} w` almost everywhere for `t > 0`.
* `physicalCutoffSobolev_eq`, `contDiffOn_physicalCutoffSobolev` (**all** localizations, all
  `k`, all `r ≥ 4`): `u_cut(t) = -(e^{Δ/2} w + Ψ(t))` in `W^{k,r}` for
  `t > 0`, and `u_cut` is a smooth path on `(0, 1)`. The cases `r = ∞` and `r = 4` are
  `contDiffOn_physicalCutoffSobolev_top` and `contDiffOn_physicalCutoffSobolev_four`.
* `physical_time_regularity` (**all** localizations, all corrections): the physical correction
  is `Cʲ` on `(0, 1)` in vector `Hᵐ⁺¹` for all `j` and all `m` with `3 < 2m`, and the physical
  velocity is smooth at every point of `(0, 1) × ℝ³`.

## Relations

These are the general form of PDEAtlas's `UnstableProfile.contDiffOn_physicalCutoffSobolev`,
`physical_time_regularity` and the theorems before them. The proofs are those of PDEAtlas, with
its remainder replaced by the remainder of `L` and its path replaced by `U_cor`, and with
`UnstableProfile.hasSymbolDecay_localizationRemainder` replaced by
`Localization.hasSymbolDecay_remainder`. PDEAtlas's objects are the case
`UnstableProfile.explicitLocalization` and the path `ancientLift η (ancientCorrection D R s)`,
which `AncientFamily` of this folder treats. Uses PDEAtlas's `UnstableProfile.contDiffOn_heatPath`
and `physical_time_regularity_of_cutoff` of this folder. Used by `PhysicalPressure`,
`PhysicalVelocityParts`, `PhysicalMomentum`, `PhysicalEnergyClass` and `PhysicalSolution`.

## What stays open

Smoothness of the velocity is proved on the open slab `(0, 1) × ℝ³`. The time `t = 1` is not
treated in this folder: it is in `NavierStokes.Nonuniqueness.Exact.Leray.TerminalRegularity`
(`contDiffOn_physicalCutoffSobolev_Ioi`, `contDiffOn_physicalVelocity_Ioc`). The times `t > 1`
are not treated.
-/

@[expose] public noncomputable section

open PDE (iteratedPartialDeriv)
open MeasureTheory Set Filter Topology SobolevSpace SobolevSpace.GraphSpace
open HeatEquation.WholeSpace IncompressibleFlow PDE.Analysis
open scoped NNReal ENNReal Sobolev ContDiff

namespace NavierStokes.Nonuniqueness.UnstableProfile.Localization

set_option linter.missingDocs true

variable {D : UnstableProfile} (L : D.Localization)

/-! ### The remainder and its heat flow -/

/-- Every derivative of the remainder is bounded. -/
theorem exists_bound_iteratedFDeriv_remainder (m : ℕ) :
    ∃ M, ∀ x, ‖iteratedFDeriv ℝ m L.remainder x‖ ≤ M := by
  obtain ⟨C, hC0, hC⟩ := L.hasSymbolDecay_remainder.exists_bound_one_add_norm
    L.contDiff_remainder (k := m) (by omega)
  exact ⟨C, fun x ↦ (hC x).trans (div_le_self hC0 (one_le_pow₀ (by linarith [norm_nonneg x])))⟩

/-- Every derivative of the Laplacian of the remainder is square integrable. -/
theorem memLp_iteratedFDeriv_laplacian_remainder (m : ℕ) :
    MemLp (iteratedFDeriv ℝ m
      (PDE.laplacian L.remainder)) 2 volume :=
  L.hasSymbolDecay_remainder.laplacian.memLp_iteratedFDeriv
    (contDiff_laplacian_of_top L.contDiff_remainder) m (by
      simp only [finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat, Int.cast_sub,
        Int.cast_neg, Int.cast_one, Int.cast_ofNat, ENNReal.toReal_ofNat]
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith)

/-- The physical cutoff field is minus the heat flow of the remainder. -/
theorem dilateField_cutoffFieldFn {t : ℝ} (ht : 0 < t) (x : ℝ^3) :
    dilateField (physicalFactor (Real.log t)) (cutoffFieldFn L (Real.log t)) x =
      -gaussianFlow t L.remainder x := by
  have hc : cutoffFieldFn L (Real.log t) = cutoffField L (Real.log t) := by
    rw [cutoffField_eq_conv, cutoffFieldFn]
    have h := gaussianFlow_const_smul 1 (-1 : ℝ) (fun x ↦ Real.exp (Real.log t / 2) •
      L.remainder (Real.exp (Real.log t / 2) • x))
    rw [neg_one_smul] at h
    rw [← h]
    congr 1
    funext y
    simp
  rw [dilateField, hc, physicalFactor_log ht]
  exact inv_sqrt_smul_cutoffField L ht x

/-- The Laplacian of the remainder is bounded. -/
theorem exists_bound_laplacian_remainder :
    ∃ M, ∀ x, ‖PDE.laplacian L.remainder x‖ ≤ M := by
  obtain ⟨C, hC0, hC⟩ :=
    L.hasSymbolDecay_remainder.laplacian.exists_bound_one_add_norm
      (contDiff_laplacian_of_top L.contDiff_remainder) (k := 0) (by omega)
  refine ⟨C, fun x ↦ ?_⟩
  have := (hC x).trans (div_le_self hC0 (one_le_pow₀ (by linarith [norm_nonneg x])))
  simpa [norm_iteratedFDeriv_zero] using this

/-- The increment `∫_{1/2}^t e^{sΔ} Δw ds` of the heat flow of the remainder, in vector `Hᴺ`. -/
def cutoffIncrement (N : ℕ) (t : ℝ) : VectorH 3 N :=
  ∫ s in (1 / 2 : ℝ)..t, heatPath (PDE.laplacian L.remainder)
    (contDiff_laplacian_of_top L.contDiff_remainder)
    (L.memLp_iteratedFDeriv_laplacian_remainder) N s

/-- The increment is differentiable at positive times. -/
theorem hasDerivAt_cutoffIncrement (N : ℕ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (L.cutoffIncrement N)
      (heatPath (PDE.laplacian L.remainder)
        (contDiff_laplacian_of_top L.contDiff_remainder)
        (L.memLp_iteratedFDeriv_laplacian_remainder) N t) t := by
  have hc := (contDiffOn_heatPath 0 (contDiff_laplacian_of_top L.contDiff_remainder)
    (L.memLp_iteratedFDeriv_laplacian_remainder) N).continuousOn
  have _ : SecondCountableTopologyEither ℝ (VectorH 3 N) :=
    secondCountableTopologyEither_of_left ℝ _
  exact intervalIntegral.integral_hasDerivAt_right
    ((hc.mono (uIcc_half_subset_Ioi ht)).intervalIntegrable)
    (hc.stronglyMeasurableAtFilter isOpen_Ioi t ht) (hc.continuousAt (Ioi_mem_nhds ht))

/-- The increment is smooth at positive times in every vector `Hᴺ`. -/
theorem contDiffOn_cutoffIncrement (N : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (L.cutoffIncrement N) (Ioi 0) := by
  refine contDiffOn_infty.mpr fun j ↦ ?_
  rcases j with _ | j
  · exact contDiffOn_zero.mpr fun t ht ↦
      (L.hasDerivAt_cutoffIncrement N ht).continuousAt.continuousWithinAt
  · rw [show ((j + 1 : ℕ) : WithTop ℕ∞) = (j : WithTop ℕ∞) + 1 by norm_cast,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    refine ⟨fun t ht ↦ (L.hasDerivAt_cutoffIncrement N ht).differentiableAt
      |>.differentiableWithinAt, by simp, ?_⟩
    exact (contDiffOn_heatPath j _ _ N).congr fun t ht ↦
      (L.hasDerivAt_cutoffIncrement N ht).deriv

/-- The time derivative of the heat flow of a component of the remainder is the heat flow of the
component of its Laplacian. -/
theorem hasDerivAt_initialValueSolution_remainder (j : Fin 3) (x : ℝ^3) {s : ℝ}
    (hs : 0 < s) :
    HasDerivAt (fun r ↦ HeatEquation.initialValueSolution
        (fun y ↦ L.remainder y j) x r)
      (HeatEquation.initialValueSolution
        (fun y ↦ PDE.laplacian L.remainder y j) x s) s := by
  set W := L.remainder
  have hW := L.contDiff_remainder
  have hWj : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ W y j) :=
    (EuclideanSpace.proj j : ℝ^3 →L[ℝ] ℝ).contDiff.comp hW
  have hbj : ∀ m : ℕ, ∃ M, ∀ x, ‖iteratedFDeriv ℝ m (fun y ↦ W y j) x‖ ≤ M := fun m ↦ by
    obtain ⟨M, hM⟩ := L.exists_bound_iteratedFDeriv_remainder m
    exact ⟨M, fun x ↦ (PDE.norm_iteratedFDeriv_component_le hW j m x).trans (hM x)⟩
  obtain ⟨M₀, h₀⟩ := hbj 0
  have hbdd : ∃ M, ∀ y, |W y j| ≤ M :=
    ⟨M₀, fun y ↦ by simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h₀ y⟩
  have hd := HeatEquation.hasDerivAt_initialValueSolution_time (fun y ↦ W y j) x s hs
    hWj.continuous hbdd
  have hderiv := HeatEquation.deriv_initialValueSolution_time_eq_laplacian (fun y ↦ W y j) x s hs
    hWj.continuous hbdd
  have hlap : PDE.laplacian (fun x' ↦ HeatEquation.initialValueSolution (fun y ↦ W y j) x' s) x =
      HeatEquation.initialValueSolution (fun y ↦ PDE.laplacian W y j) x s := by
    have h₁ : (fun x' ↦ HeatEquation.initialValueSolution (fun y ↦ W y j) x' s) =
        gaussianFlow s (fun y ↦ W y j) :=
      funext fun x' ↦ initialValueSolution_eq_gaussianFlow _ x' s
    rw [h₁, laplacian_gaussianFlow hs hWj hbj, initialValueSolution_eq_gaussianFlow]
    congr 1
    funext y
    exact (laplacian_component hW y j).symm
  rw [← hlap, ← hderiv]
  exact hd.differentiableAt.hasDerivAt

/-- **The increment is the difference of heat flows**: `∫_{1/2}^t e^{sΔ} Δw ds` is
`e^{tΔ} w - e^{Δ/2} w`. -/
theorem baseRepresentative_cutoffIncrement_ae (N : ℕ) {t : ℝ} (ht : 0 < t)
    (j : Fin 3) :
    baseRepresentative (L.cutoffIncrement N t j) =ᵐ[volume] fun x ↦
      gaussianFlow t L.remainder x j -
        gaussianFlow (1 / 2) L.remainder x j := by
  set W := L.remainder with hWdef
  set Lw := PDE.laplacian W
  have hW := L.contDiff_remainder
  have hLc : ContDiff ℝ (⊤ : ℕ∞) Lw := contDiff_laplacian_of_top hW
  have hL2 := L.memLp_iteratedFDeriv_laplacian_remainder
  set T := baseComponentCLM N j
  set c : ℝ := min t (1 / 2)
  have hc0 : 0 < c := lt_min ht (by norm_num)
  obtain ⟨ML, hML⟩ := L.exists_bound_laplacian_remainder
  have hLj : Continuous (fun y ↦ Lw y j) :=
    (EuclideanSpace.proj j : ℝ^3 →L[ℝ] ℝ).continuous.comp hLc.continuous
  have hLb : ∃ M, ∀ y, |Lw y j| ≤ M :=
    ⟨ML, fun y ↦ (by rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le _ j).trans (hML y))⟩
  set f : ℝ → ℝ^3 → ℝ := fun r x ↦ HeatEquation.initialValueSolution (fun y ↦ Lw y j) x (max r c)
    with hfdef
  have hf : Continuous (Function.uncurry f) := by
    have hcd := HeatEquation.contDiffOn_initialValueSolution_timeSpace (fun y ↦ Lw y j) hLj hLb
    exact hcd.continuousOn.comp_continuous
      ((continuous_fst.max continuous_const).prodMk continuous_snd)
      fun p ↦ lt_of_lt_of_le hc0 (le_max_right _ _)
  have hcp := (contDiffOn_heatPath 0 hLc hL2 N).continuousOn
  have key : ∀ a b : ℝ, c ≤ a → a ≤ b →
      ((∫ r in a..b, T (heatPath Lw hLc hL2 N r) : DerivLp 3 2 univ) : ℝ^3 → ℝ)
        =ᵐ[domainMeasure 3 univ] fun x ↦ ∫ r in a..b, f r x := fun a b hca hab ↦ by
    refine coeFn_intervalIntegral_ae (by simp [domainMeasure]) hab
      (T.continuous.comp_continuousOn (hcp.mono fun r hr ↦ lt_of_lt_of_le hc0
        (hca.trans hr.1))) hf fun r hr ↦ ?_
    have hr0 : 0 < r := lt_of_lt_of_le hc0 (hca.trans hr.1)
    rw [Function.comp_apply, coeFn_baseComponentCLM]
    have h₁ := baseRepresentative_heatSobolev (n := 3) (k := N) r.toNNReal
      ((WithLp.toLp 2 (vectorWkpOfContDiff Lw hLc fun m _ ↦ hL2 m) : VectorH 3 N) j)
    have h₂ := baseRepresentative_toLp_vectorWkpOfContDiff_ae (N := N) hLc (fun m _ ↦ hL2 m) j
    rw [Real.coe_toNNReal _ hr0.le, gaussianFlow_congr_ae hr0 h₂] at h₁
    simp only [domainMeasure, Measure.restrict_univ]
    filter_upwards [h₁] with x hx
    change baseRepresentative (vectorHeat 3 N r.toNNReal _ j) x = _
    rw [vectorHeat_apply, hx, hfdef]
    simp only [max_eq_left (hca.trans hr.1)]
    rw [initialValueSolution_eq_gaussianFlow]
  have hint : IntervalIntegrable (heatPath Lw hLc hL2 N) volume (1 / 2) t :=
    (hcp.mono (uIcc_half_subset_Ioi ht)).intervalIntegrable
  have hcomm : T (L.cutoffIncrement N t) = ∫ r in (1 / 2 : ℝ)..t, T (heatPath Lw hLc hL2 N r) :=
    (T.intervalIntegral_comp_comm hint).symm
  have hgoal : ((T (L.cutoffIncrement N t) : DerivLp 3 2 univ) : ℝ^3 → ℝ)
      =ᵐ[domainMeasure 3 univ] fun x ↦ ∫ r in (1 / 2 : ℝ)..t, f r x := by
    rw [hcomm]
    rcases le_or_gt (1 / 2) t with h1 | h1
    · exact key (1 / 2) t (min_le_right _ _) h1
    · rw [intervalIntegral.integral_symm]
      filter_upwards [Lp.coeFn_neg (∫ r in t..(1 / 2 : ℝ), T (heatPath Lw hLc hL2 N r)),
        key t (1 / 2) (min_le_left _ _) h1.le] with x hx₁ hx₂
      rw [hx₁, Pi.neg_apply, hx₂, intervalIntegral.integral_symm, neg_neg]
  rw [coeFn_baseComponentCLM] at hgoal
  simp only [domainMeasure, Measure.restrict_univ] at hgoal
  filter_upwards [hgoal] with x hx
  rw [hx]
  -- the pointwise integral
  have hFTC : ∀ r ∈ uIcc (1 / 2 : ℝ) t, HasDerivAt (fun r ↦ HeatEquation.initialValueSolution
      (fun y ↦ W y j) x r) (f r x) r := fun r hr ↦ by
    have hcr : c ≤ r := by
      rcases le_total (1 / 2 : ℝ) t with h | h
      · rw [uIcc_of_le h] at hr
        exact (min_le_right _ _).trans hr.1
      · rw [uIcc_of_ge h] at hr
        exact (min_le_left _ _).trans hr.1
    rw [hfdef]
    simp only [max_eq_left hcr]
    exact L.hasDerivAt_initialValueSolution_remainder j x (lt_of_lt_of_le hc0 hcr)
  have hfi : IntervalIntegrable (fun r ↦ f r x) volume (1 / 2) t :=
    (hf.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFTC hfi,
    initialValueSolution_eq_gaussianFlow, initialValueSolution_eq_gaussianFlow,
    ← gaussianFlow_component t (by norm_num : (1 : ℝ≥0∞) ≤ 4)
      L.memLp_four_remainder,
    ← gaussianFlow_component (1 / 2) (by norm_num : (1 : ℝ≥0∞) ≤ 4)
      L.memLp_four_remainder]

/-! ### The physical cutoff field -/

/-- The heat flow of the remainder at time `1/2` is smooth. -/
theorem contDiff_gaussianFlow_half_remainder :
    ContDiff ℝ (⊤ : ℕ∞) (gaussianFlow (1 / 2) L.remainder) :=
  contDiff_gaussianFlow (by norm_num) (p := 4) (by norm_num) L.memLp_four_remainder

/-- Every derivative of the heat flow of the remainder at time `1/2` lies in `Lʳ`, `r ≥ 4`. -/
theorem memLp_iteratedFDeriv_gaussianFlow_half_remainder {r : ℝ≥0∞} (hr : 4 ≤ r) (m : ℕ) :
    MemLp (iteratedFDeriv ℝ m
      (gaussianFlow (1 / 2) L.remainder)) r volume :=
  memLp_iteratedFDeriv_gaussianFlow (by norm_num) (by norm_num) hr
    L.memLp_four_remainder m

/-- The physical cutoff field is `-(e^{Δ/2} w + ι Ψ(t))` with the smooth increment `Ψ`. -/
theorem physicalCutoffSobolev_eq {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 4 ≤ r)
    (k : ℕ) {t : ℝ} (ht : 0 < t) :
    physicalCutoffSobolev L k hr t =
      -(vectorWkpOfContDiff
          (gaussianFlow (1 / 2) L.remainder)
          L.contDiff_gaussianFlow_half_remainder
          (fun m _ ↦ L.memLp_iteratedFDeriv_gaussianFlow_half_remainder hr m) +
        vectorHilbertEmbeddingCLM k (le_trans (by norm_num) hr)
          (L.cutoffIncrement (k + 3) t)) := by
  have hq : (2 : ℝ≥0∞) ≤ r := le_trans (by norm_num) hr
  funext j
  refine WkpSpaceOn.ext_of_base_ae isOpen_univ _ _ ?_
  change baseRepresentative _ =ᵐ[domainMeasure 3 univ] baseRepresentative _
  simp only [Pi.neg_apply, Pi.add_apply]
  have h₁ := baseRepresentative_neg_ae (vectorWkpOfContDiff
    (gaussianFlow (1 / 2) L.remainder)
    L.contDiff_gaussianFlow_half_remainder
    (fun m (_ : m ≤ k) ↦ L.memLp_iteratedFDeriv_gaussianFlow_half_remainder hr m) j +
      vectorHilbertEmbeddingCLM k hq (L.cutoffIncrement (k + 3) t) j)
  have h₂ := baseRepresentative_add_ae (vectorWkpOfContDiff
    (gaussianFlow (1 / 2) L.remainder)
    L.contDiff_gaussianFlow_half_remainder
    (fun m (_ : m ≤ k) ↦ L.memLp_iteratedFDeriv_gaussianFlow_half_remainder hr m) j)
    (vectorHilbertEmbeddingCLM k hq (L.cutoffIncrement (k + 3) t) j)
  simp only [domainMeasure, Measure.restrict_univ] at h₁ h₂ ⊢
  have h₃ : baseRepresentative (vectorHilbertEmbeddingCLM k hq (L.cutoffIncrement (k + 3) t) j)
      = baseRepresentative (L.cutoffIncrement (k + 3) t j) := by
    simp only [vectorHilbertEmbeddingCLM, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.comp_apply, PiLp.proj_apply, baseRepresentative_hilbertEmbeddingCLM]
  filter_upwards [baseRepresentative_vectorWkpOfContDiff _ _
      (fun m (_ : m ≤ k) ↦ (memLp_iteratedFDeriv_dilateField (physicalFactor_pos _).ne'
        (contDiff_cutoffFieldFn L _) (memLp_iteratedFDeriv_cutoffFieldFn L hr _ m))) j,
    h₁, h₂, baseRepresentative_vectorWkpOfContDiff _ _
      (fun m (_ : m ≤ k) ↦ L.memLp_iteratedFDeriv_gaussianFlow_half_remainder hr m) j,
    L.baseRepresentative_cutoffIncrement_ae (k + 3) ht j] with x e₁ e₂ e₃ e₄ e₅
  change baseRepresentative (vectorWkpOfContDiff
    (dilateField (physicalFactor (Real.log t)) (cutoffFieldFn L (Real.log t))) _ _ j) x = _
  rw [e₁, e₂, e₃, e₄, h₃, e₅, L.dilateField_cutoffFieldFn ht x, PiLp.neg_apply]
  ring

/-- **The physical cutoff field is a smooth path** on `(0, 1)` in `W^{k,r}`, for an exponent
`r ≥ 4`. -/
theorem contDiffOn_physicalCutoffSobolev {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 4 ≤ r)
    (k : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (physicalCutoffSobolev L k hr) (Ioo 0 1) := by
  let _ : NormedSpace ℝ (Fin 3 → W^{k,r}(ℝ^3)) := Pi.normedSpace
  refine (contDiffOn_const.add
    ((vectorHilbertEmbeddingCLM k (le_trans (by norm_num) hr)).contDiff.comp_contDiffOn
      ((L.contDiffOn_cutoffIncrement (k + 3)).mono Ioo_subset_Ioi_self))).neg.congr
    fun t ht ↦ L.physicalCutoffSobolev_eq hr k ht.1

/-- The physical cutoff field is a smooth path on `(0, 1)` in every `W^{k,∞}`. -/
theorem contDiffOn_physicalCutoffSobolev_top (k : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (physicalCutoffSobolev L k le_top) (Ioo 0 1) :=
  L.contDiffOn_physicalCutoffSobolev le_top k

/-- The physical cutoff field is a smooth path on `(0, 1)` in every `W^{k,4}`. -/
theorem contDiffOn_physicalCutoffSobolev_four (k : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (physicalCutoffSobolev L k le_rfl) (Ioo 0 1) :=
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  L.contDiffOn_physicalCutoffSobolev le_rfl k


/-- **Time regularity of the constructed solutions.** For every correction, the physical correction
`u_cor(t) = t^{-1/2} U_cor(log t, ·/√t)` is `C^j` on `(0, 1)` with values in every vector `Hᵐ⁺¹`,
for every `j`, and the physical velocity is smooth at every point of `(0, 1) × ℝ³`.

Why it matters: this is "`u` is smooth for `t > 0`" of Hou, Wang and Yang (p. 20) on the open
slab; the energy equality and the local energy equality need it.
Proof idea: `physical_time_regularity_of_cutoff` reduces the claim to the smoothness in time of
the physical cutoff field in `W^{k,∞}` and in `W^{k,4}`, which holds because the remainder has
symbol decay of order `-1`. -/
theorem physical_time_regularity {D : UnstableProfile} (L : D.Localization) (Uc : ℝ → VectorH 3 3)
    (hUc : L.IsCorrection Uc) :
    (∀ (j m : ℕ) (hm : (3 : ℝ) < 2 * m),
        ContDiffOn ℝ j (physicalCorrection L Uc m hm) (Ioo 0 1)) ∧
      ∀ z ∈ IncompressibleFlow.finiteTimeDomain 3 1,
        ContDiffAt ℝ (⊤ : ℕ∞) (physicalVelocity L Uc) z := by
  exact physical_time_regularity_of_cutoff L Uc hUc
    (L.contDiffOn_physicalCutoffSobolev_top) (L.contDiffOn_physicalCutoffSobolev_four)

end NavierStokes.Nonuniqueness.UnstableProfile.Localization
