/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Analysis.Flat.Primitive.Factor
import NavierStokes.Analysis.Parametric.Heat.KernelBounds

/-!
# Joint dependence of terminal flat primitive factors

This is the parametric form of the factorization in `FlatPrimitiveFactor`, used for the flat
terminal primitives of Lemma A.9. The coefficient `b (p, u)` depends on a finite-dimensional
auxiliary parameter `p` and the edge coordinate `u`, and the factor is the transformed improper
integral over `t ∈ (0, ∞)`. The first section shows that iterated partial derivatives of a jointly
smooth function stay jointly smooth. With the kernel bounds of `ParametricKernelBounds` this
gives local domination of every parameter derivative, so the factor is jointly smooth in the
parameter and the edge coordinate.

## Main definitions

* `kernel`, `factor`, `primitive`: the parametric kernel, factor and flat primitive.

## Main results

* `contDiffAt_partial_iteratedFDeriv`: partial jets of a jointly smooth function are jointly
  smooth.
* `primitive_eq_scale_mul_factor`: the factorization of the primitive.
* `kernel_locallyDominated`: local domination of every parameter derivative.
* `factor_contDiff`: the factor is jointly smooth.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma A.9: the coefficient `B` is smooth in all parameters jointly.
-/

public section

noncomputable section

open Filter Topology Set MeasureTheory
open scoped ContDiff

namespace NavierStokes.ParametricFlatFactor

section PartialJets

variable {P Y Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Iterated partial derivatives retain local joint smoothness.
The proof uses the derivative recursion, not independently supplied jets. -/
theorem contDiffAt_partial_iteratedFDeriv (F : P → Y → Z) (n : ℕ) (p : P) (y : Y)
    (hF : ContDiffAt ℝ ∞ (Function.uncurry F) (p, y)) :
    ContDiffAt ℝ ∞ (fun z : P × Y ↦ iteratedFDeriv ℝ n (F z.1) z.2) (p, y) := by
  induction n with
  | zero =>
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
      exact hF.continuousLinearMap_comp
          ((continuousMultilinearCurryFin0 ℝ Y Z).symm : Z →L[ℝ] Y [×0]→L[ℝ] Z)
  | succ n ih =>
      have hdup : ContDiffAt ℝ ∞
          (fun q : (P × Y) × Y ↦ iteratedFDeriv ℝ n (F q.1.1) q.2)
          ((p, y), y) :=
        ih.comp ((p, y), y) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
      have hd : ContDiffAt ℝ ∞
          (fun z : P × Y ↦ fderiv ℝ (iteratedFDeriv ℝ n (F z.1)) z.2) (p, y) :=
        hdup.fderiv contDiffAt_snd (by simp)
      simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
      exact hd.continuousLinearMap_comp
          ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ Y) Z).symm :
            (Y →L[ℝ] Y [×n]→L[ℝ] Z) →L[ℝ] Y [×(n + 1)]→L[ℝ] Z)

end PartialJets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The transformed integrand `½ e^{-ct} (1 + x² t)^{(j-3)/2} b (p, x / √(1 + x² t))` at
`y = (p, x)`. -/
@[expose] def kernel (c : ℝ) (j : ℕ) (b : E × ℝ → ℝ) (y : E × ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (-c * t) *
    (FlatKernelBounds.denominator y.2 t ^ j /
      FlatKernelBounds.denominator y.2 t ^ 3) *
    b (y.1, FlatKernelBounds.coordinate y.2 t)

/-- The parametric factor, the integral of the kernel over `t > 0`. -/
@[expose] def factor (c : ℝ) (j : ℕ) (b : E × ℝ → ℝ) (y : E × ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), kernel c j b y t

/-- The flat primitive of the slice `u ↦ b (p, u)`, evaluated at `x`. -/
@[expose] def primitive (c : ℝ) (j : ℕ) (b : E × ℝ → ℝ) (y : E × ℝ) : ℝ :=
  FlatPrimitive.primitive c j (fun u ↦ b (y.1, u)) y.2

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- The parametric primitive equals the scale times the factor at every point, both sides vanishing
for `x ≤ 0`. -/
theorem primitive_eq_scale_mul_factor (c : ℝ) (j : ℕ) (b : E × ℝ → ℝ)
    (y : E × ℝ) :
    primitive c j b y = FlatPrimitive.scale c j y.2 * factor c j b y := by
  by_cases hx : y.2 ≤ 0
  · simp [primitive, FlatPrimitive.primitive_of_nonpos c j _ hx,
      FlatPrimitive.scale, FlatCutoff.edge_of_nonpos c hx]
  · exact FlatPrimitiveFactor.primitive_eq_scale_mul_factor c j _ (lt_of_not_ge hx)

/-- For `t > 0` the kernel is jointly smooth in `t` and `y`. -/
private theorem kernel_joint_contDiffAt (c : ℝ) (j : ℕ) {b : E × ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) (y : E × ℝ) {t : ℝ} (ht : 0 < t) :
    ContDiffAt ℝ ∞ (fun q : ℝ × (E × ℝ) ↦ kernel c j b q.2 q.1) (t, y) := by
  have hinner : ContDiffAt ℝ ∞
      (fun q : ℝ × (E × ℝ) ↦ 1 + q.2.2 ^ 2 * q.1) (t, y) :=
    contDiffAt_const.add ((contDiffAt_snd.snd.pow 2).mul contDiffAt_fst)
  have hd : ContDiffAt ℝ ∞
      (fun q : ℝ × (E × ℝ) ↦ FlatKernelBounds.denominator q.2.2 q.1) (t, y) :=
    hinner.sqrt (FlatKernelBounds.base_pos (x := y.2) ht.le).ne'
  have hcoord : ContDiffAt ℝ ∞
      (fun q : ℝ × (E × ℝ) ↦ FlatKernelBounds.coordinate q.2.2 q.1) (t, y) :=
    contDiffAt_snd.snd.div hd (FlatKernelBounds.denominator_pos (x := y.2) ht.le).ne'
  have hcoef : ContDiffAt ℝ ∞
      (fun q : ℝ × (E × ℝ) ↦ b (q.2.1, FlatKernelBounds.coordinate q.2.2 q.1))
      (t, y) :=
    hb.contDiffAt.comp (t, y) (contDiffAt_snd.fst.prodMk hcoord)
  have he : ContDiffAt ℝ ∞ (fun q : ℝ × (E × ℝ) ↦ Real.exp (-c * q.1)) (t, y) :=
    (contDiffAt_const.mul contDiffAt_fst).exp
  exact ((contDiffAt_const.mul he).mul
    ((hd.pow j).div (hd.pow 3)
      (pow_ne_zero 3 (FlatKernelBounds.denominator_pos (x := y.2) ht.le).ne'))).mul hcoef

/-- For almost every `t > 0` the kernel is smooth in `y`. -/
private theorem kernel_ae_contDiff (c : ℝ) (j : ℕ) {b : E × ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) :
    ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      ContDiff ℝ ∞ (fun y : E × ℝ ↦ kernel c j b y t) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact contDiff_iff_contDiffAt.2 fun y ↦
    (kernel_joint_contDiffAt c j hb y ht).comp y (contDiffAt_const.prodMk contDiffAt_id)

/-- Every derivative of the kernel in `y` is almost everywhere strongly measurable in `t`. -/
private theorem kernel_jet_measurable (c : ℝ) (j : ℕ) {b : E × ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) (n : ℕ) (y : E × ℝ) :
    AEStronglyMeasurable
      (fun t ↦ iteratedFDeriv ℝ n (fun z ↦ kernel c j b z t) y)
      (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
  exact ((contDiffAt_partial_iteratedFDeriv (fun t z ↦ kernel c j b z t) n t y
    (kernel_joint_contDiffAt c j hb y ht)).comp t
      (contDiffAt_id.prodMk contDiffAt_const)).continuousAt.continuousWithinAt

section FiniteParameters

variable [FiniteDimensional ℝ E]

/-- Finitely many coefficient derivatives have one common bound on
each bounded closed parameter-coordinate ball. -/
private theorem bounded_coefficient_jets {b : E × ℝ → ℝ} (hb : ContDiff ℝ ∞ b)
    (R : ℝ) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k ≤ n, ∀ z : E × ℝ, ‖z‖ ≤ R →
      ‖iteratedFDeriv ℝ k b z‖ ≤ B := by
  have hcont : Continuous fun z ↦ ∑ k ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ k b z‖ :=
    continuous_finsetSum _ fun k _ ↦ (hb.continuous_iteratedFDeriv (by simp)).norm
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : E × ℝ) R).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun k hk z hz ↦ ?_⟩
  calc ‖iteratedFDeriv ℝ k b z‖
      ≤ ∑ k ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ k b z‖ :=
        Finset.single_le_sum (f := fun i ↦ ‖iteratedFDeriv ℝ i b z‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    _ ≤ B := (Real.le_norm_self _).trans (hB z (mem_closedBall_zero_iff.mpr hz))
    _ ≤ max B 0 := le_max_left _ _

/-- Uniform bounds for the coefficient jets on compact parameter sets,
together with the concrete joint kernel estimate, provide the integrable
majorants required for Fréchet differentiation under the integral. -/
private theorem kernel_locallyDominated {c : ℝ} (hc : 0 < c) (j : ℕ)
    {b : E × ℝ → ℝ} (hb : ContDiff ℝ ∞ b) :
    SmoothParameterIntegral.LocallyDominated
      (kernel c j b) (volume.restrict (Ioi 0)) := by
  intro n y
  obtain ⟨B, hB, hjets⟩ := bounded_coefficient_jets hb (‖y‖ + 1) n
  have hR : 0 ≤ ‖y‖ + 1 := by positivity
  obtain ⟨C, N, _hC, hbound⟩ :=
    ParametricKernelBounds.kernel_iteratedFDeriv_bound_of_jetBounds hb c j n hR hB hjets
  refine ⟨1, by norm_num, (fun t ↦ C * (1 + t) ^ N * Real.exp (-c * t)),
    FlatPrimitiveFactor.const_polynomial_exp_integrable hc C N, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  intro z hz
  have hdist : ‖z - y‖ < 1 := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
  have hzR : ‖z‖ ≤ ‖y‖ + 1 := by linarith [norm_sub_norm_le z y]
  exact hbound z t hzR ht.le

/-- The constructed normalized factor is jointly smooth in every auxiliary
parameter and the edge coordinate. -/
theorem factor_contDiff {c : ℝ} (hc : 0 < c) (j : ℕ)
    {b : E × ℝ → ℝ} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (factor c j b) :=
  SmoothParameterIntegral.contDiff_integral (kernel_ae_contDiff c j hb)
    (kernel_jet_measurable c j hb) (kernel_locallyDominated hc j hb)

end FiniteParameters

end NavierStokes.ParametricFlatFactor
