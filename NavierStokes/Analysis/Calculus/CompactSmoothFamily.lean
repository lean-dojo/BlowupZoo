/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Core.Topology.ContinuousMap

/-!
# Jointly smooth functions as smooth families on a compact set

A function `F : P × Z → E` defines, for each parameter `p`, the slice `z ↦ F (p, z)` on a compact
set `K ⊆ Z`, and hence a map `family K F : P → C(K, E)` into the sup-norm Banach space. Joint
smoothness of `F` on a neighborhood `U ×ˢ V` of `U ×ˢ K` makes `family K F` smooth on `U`, with
derivatives computed slice by slice.

The first derivative comes from a uniform mean-value remainder estimate on the compact set, and
higher orders follow by induction. The same calculus serves continuous paths (`K` an interval, in
the ODE files) and disk-valued families (`K` a closed disk, in the holomorphic files).

## Main definitions

* `family`: the slice map `P → C(K, E)`.
* `parameterDerivative`: the partial derivative of `F` in the parameter.

## Main results

* `hasFDerivAt_family`: the first derivative of the slice map.
* `contDiffOn_family_nat`, `contDiffOn_family_of_joint`: smoothness of the slice map.
* `iteratedFDeriv_family_apply`: its iterated derivatives evaluated at a point of `K`.
-/

public section

namespace NavierStokes.CompactSmoothFamily

noncomputable section

open Set Filter Function Metric Asymptotics
open scoped Topology ContDiff

universe u v

variable {P E : Type u} {Z : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The slice when continuous, with a zero fallback outside the domain
where the hypotheses guarantee continuity. -/
@[expose] noncomputable def family (K : Set Z) (F : P × Z → E) (p : P) : C(K, E) := by
  classical
  exact if h : Continuous (fun z : K ↦ F (p, z)) then ⟨_, h⟩ else 0

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedSpace ℝ Z] [NormedSpace ℝ E] in
/-- Where the slice is continuous, `family K F p` evaluates to `F (p, z)`. -/
theorem family_apply (K : Set Z) (F : P × Z → E) (p : P)
    (hp : Continuous (fun z : K ↦ F (p, z))) (z : K) :
    family K F p z = F (p, z) := by
  simp only [family, dite_eq_left hp, ContinuousMap.coe_mk]

omit [NormedSpace ℝ P] [NormedSpace ℝ Z] [NormedSpace ℝ E] in
/-- Joint continuity on `U ×ˢ K` gives continuity of each slice with `p ∈ U`. -/
theorem slice_continuous {K : Set Z} {U : Set P} {F : P × Z → E}
    (hF : ContinuousOn F (U ×ˢ K)) {p : P} (hp : p ∈ U) :
    Continuous (fun z : K ↦ F (p, z)) :=
  hF.comp_continuous (continuous_const.prodMk continuous_subtypeVal)
    (fun z ↦ ⟨hp, z.property⟩)

omit [NormedSpace ℝ P] [NormedSpace ℝ Z] [NormedSpace ℝ E] in
/-- Joint continuity on `U ×ˢ K` gives continuity of `family K F` on `U` in the compact-open
topology, which is the sup-norm topology when `K` is compact. -/
private theorem continuousOn_family {K : Set Z} {U : Set P} {F : P × Z → E}
    (hF : ContinuousOn F (U ×ˢ K)) : ContinuousOn (family K F) U := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply ContinuousMap.continuous_of_continuous_uncurry
  have hc : Continuous (fun z : U × K ↦ F (z.1, z.2)) :=
    hF.comp_continuous
      ((continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_subtypeVal.comp continuous_snd))
      (fun z ↦ ⟨z.1.property, z.2.property⟩)
  convert! hc using 1
  funext z
  exact family_apply K F z.1 (slice_continuous hF z.1.property) z.2

/-- Evaluation on a constant parameter direction exchanges the two function arguments. -/
noncomputable def flipCLM (K : Set Z) [CompactSpace K] :
    C(K, P →L[ℝ] E) →L[ℝ] P →L[ℝ] C(K, E) :=
  (((ContinuousLinearMap.id ℝ (P →L[ℝ] E)).compLeftContinuous₂ K).flip.comp
    (ContinuousLinearMap.const ℝ K)).flip

omit [NormedSpace ℝ Z] in
/-- `flipCLM K g v` is the function `z ↦ g z v`. -/
theorem flipCLM_apply (K : Set Z) [CompactSpace K]
    (g : C(K, P →L[ℝ] E)) (v : P) (z : K) :
    flipCLM (P := P) (E := E) K g v z = g z v := by rfl

omit [NormedSpace ℝ Z] in
/-- Slice derivatives and their joint continuity give the Fréchet
derivative of the compact-family map in the supremum norm. -/
theorem hasFDerivAt_family (K : Set Z) [CompactSpace K] {U : Set P} (hU : IsOpen U)
    (F : P × Z → E) (G : P × Z → P →L[ℝ] E)
    (hF : ContinuousOn F (U ×ˢ K)) (hG : ContinuousOn G (U ×ˢ K))
    (hderiv : ∀ p ∈ U, ∀ z : K, HasFDerivAt (fun q ↦ F (q, z)) (G (p, z)) p)
    {p : P} (hp : p ∈ U) :
    HasFDerivAt (family K F) (flipCLM (P := P) (E := E) K (family K G p)) p := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  apply isLittleO_iff.mpr
  intro ε hε
  have hsmall : ∀ᶠ q in 𝓝 p, ‖family K G q - family K G p‖ < ε := by
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp
      ((continuousOn_family hG).continuousAt (hU.mem_nhds hp)) ε hε
  obtain ⟨δ, hδ, hδmem⟩ := Metric.eventually_nhds_iff.mp
    ((show ∀ᶠ q in 𝓝 p, q ∈ U from hU.mem_nhds hp).and hsmall)
  filter_upwards [Metric.ball_mem_nhds (0 : P) hδ] with v hv
  have hv' : p + v ∈ ball p δ := by
    simpa only [mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero] using hv
  have hq := (hδmem hv').1
  apply (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg v))).mpr
  intro z
  simp only [sub_apply, flipCLM_apply,
    family_apply K F (p + v) (slice_continuous hF hq),
    family_apply K F p (slice_continuous hF hp),
    family_apply K G p (slice_continuous hG hp)]
  have hb : ∀ q ∈ ball p δ, ‖G (q, z) - G (p, z)‖ ≤ ε := fun q hq' ↦ by
    calc
      _ = ‖(family K G q - family K G p : C(K, P →L[ℝ] E)) z‖ := by
        simp only [sub_apply, family_apply K G q (slice_continuous hG (hδmem hq').1),
          family_apply K G p (slice_continuous hG hp)]
      _ ≤ ‖family K G q - family K G p‖ := ContinuousMap.norm_coe_le_norm _ z
      _ ≤ ε := (hδmem hq').2.le
  have hmean := (convex_ball p δ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun q ↦ F (q, z) - G (p, z) q)
    (fun q hq' ↦ ((hderiv q (hδmem hq').1 z).sub (G (p, z)).hasFDerivAt).hasFDerivWithinAt)
    hb (mem_ball_self hδ) hv'
  have heq : F (p + v, z) - F (p, z) - G (p, z) v =
      (F (p + v, z) - G (p, z) (p + v)) - (F (p, z) - G (p, z) p) := by
    rw [map_add]
    abel
  rw [heq]
  simpa only [add_sub_cancel_left] using hmean

/-- The partial derivative of `F` in the parameter variable, `D_p F (p, z) = DF(p, z) ∘ inl`. -/
noncomputable def parameterDerivative (F : P × Z → E) (z : P × Z) : P →L[ℝ] E :=
  (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ P Z)

/-- Every finite joint differentiability order lifts to the compact-family space. -/
private theorem contDiffOn_family_nat (K : Set Z) [CompactSpace K] (U : Set P) (V : Set Z)
    (hU : IsOpen U) (hV : IsOpen V) (hK : K ⊆ V) (n : ℕ) :
    ∀ {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W] (F : P × Z → W),
      ContDiffOn ℝ n F (U ×ˢ V) → ContDiffOn ℝ n (family K F) U := by
  induction n with
  | zero =>
    intro W _ _ F hF
    exact contDiffOn_zero.mpr (continuousOn_family
      (hF.continuousOn.mono (Set.prod_mono Subset.rfl hK)))
  | succ n ih =>
    intro W _ _ F hF
    have hFs : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) F (U ×ˢ V) := by fun_prop
    have hdata := (contDiffOn_succ_iff_fderiv_of_isOpen (hU.prod hV)).mp hFs
    have hD : ContDiffOn ℝ n (parameterDerivative F) (U ×ˢ V) :=
      hdata.2.2.clm_comp contDiffOn_const
    have hd (p) (hp : p ∈ U) : HasFDerivAt (family K F)
        (flipCLM (P := P) (E := W) K (family K (parameterDerivative F) p)) p :=
      hasFDerivAt_family K hU F (parameterDerivative F)
        (hF.continuousOn.mono (prod_mono Subset.rfl hK))
        (hD.continuousOn.mono (prod_mono Subset.rfl hK)) (fun q hq z ↦
          ((hdata.1 (q, (z : Z)) ⟨hq, hK z.property⟩).differentiableAt
            ((hU.prod hV).mem_nhds ⟨hq, hK z.property⟩)).hasFDerivAt.comp q
              (hasFDerivAt_prodMk_left q (z : Z))) hp
    have hL : ContDiff ℝ n (flipCLM (P := P) (E := W) K) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := n)
        (E := C(K, P →L[ℝ] W)) (F := P →L[ℝ] C(K, W)) _
    have hresult : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) (family K F) U :=
      (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hU.uniqueDiffOn).mpr
        ⟨fun hω ↦ (WithTop.coe_ne_top hω).elim, _,
          hL.comp_contDiffOn (ih (parameterDerivative F) hD),
          fun p hp ↦ (hd p hp).hasFDerivWithinAt⟩
    simpa only [Nat.cast_add, Nat.cast_one] using hresult

/-- Joint smoothness near the compact set gives smoothness in the supremum norm. -/
theorem contDiffOn_family_of_joint (K : Set Z) [CompactSpace K] (U : Set P) (V : Set Z)
    (hU : IsOpen U) (hV : IsOpen V) (hK : K ⊆ V)
    (F : P × Z → E) (hF : ContDiffOn ℝ ∞ F (U ×ˢ V)) :
    ContDiffOn ℝ ∞ (family K F) U :=
  contDiffOn_infty.mpr fun n ↦ contDiffOn_family_nat K U V hU hV hK n F
    (hF.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl n))

/-- Evaluating a compact-family jet gives the parameter jet
of the original fixed-point slice. -/
theorem iteratedFDeriv_family_apply (K : Set Z) [CompactSpace K] (U : Set P) (V : Set Z)
    (hU : IsOpen U) (hV : IsOpen V) (hK : K ⊆ V)
    (F : P × Z → E) (hF : ContDiffOn ℝ ∞ F (U ×ˢ V))
    {p : P} (hp : p ∈ U) (k : ℕ) (v : Fin k → P) (z : K) :
    (iteratedFDeriv ℝ k (family K F) p v) z =
      iteratedFDeriv ℝ k (fun q ↦ F (q, z)) p v := by
  let ev : C(K, E) →L[ℝ] E := ContinuousMap.evalCLM ℝ z
  have hfamily := contDiffOn_family_of_joint K U V hU hV hK F hF
  have hcomp := ev.iteratedFDerivWithin_comp_left (hfamily p hp) hU.uniqueDiffOn hp
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)
  have hsame : EqOn (ev ∘ family K F) (fun q ↦ F (q, z)) U := by
    intro q hq
    exact family_apply K F q
      (slice_continuous (hF.continuousOn.mono (Set.prod_mono Subset.rfl hK)) hq) z
  have heq := iteratedFDerivWithin_congr (𝕜 := ℝ) hsame hp k
  have hv := congrArg (fun L : P [×k]→L[ℝ] E ↦ L v) (hcomp.symm.trans heq)
  change (iteratedFDerivWithin ℝ k (family K F) U p v) z =
    iteratedFDerivWithin ℝ k (fun q ↦ F (q, z)) U p v at hv
  simpa only [iteratedFDerivWithin_of_isOpen k hU hp] using hv

omit [NormedSpace ℝ P] [NormedSpace ℝ Z] [NormedSpace ℝ E] in
/-- Evaluation of `family K F p` at `z ∈ K` when `F` is jointly continuous on a set containing
`U ×ˢ K`. -/
theorem family_apply_of_joint (K : Set Z) {U : Set P} {V : Set Z}
    (hK : K ⊆ V) (F : P × Z → E) (hF : ContinuousOn F (U ×ˢ V))
    {p : P} (hp : p ∈ U) (z : K) : family K F p z = F (p, z) :=
  family_apply K F p (slice_continuous (hF.mono (Set.prod_mono Subset.rfl hK)) hp) z

end

end NavierStokes.CompactSmoothFamily
