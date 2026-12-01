/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/OffOriginPressure.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Limit.EulerAdvectionBounds
public import Euler.Torus.Limit.OffOriginLimits
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Integrals of a far kernel against an integrable source

An integral `∫ k(x, y) P(y) dμ(y)` against a bounded kernel changes by at most `C ∫ ‖P - Q‖ dμ` when
`P` is replaced by `Q`, and it is as smooth in `x` as the kernel.
`TorusEuler.contDiffOn_farKernelIntegral_of_spatial_jets` proves the smoothness, for integrable `P`,
on an open `U` where the derivatives of the kernel are bounded, by differentiating under the
integral. `Euler.Torus.Limit.OffOriginMultiplierKernel` applies both, the first being
`TorusEuler.norm_farKernelIntegral_sub_le`, to the periodic kernel of the pressure operator.

## Motivation

In the proof of Proposition 8.4 of the paper (Section 8.3) the part of the pressure that comes
from the tensor `(1 - χ) u ⊗ u`, supported at a distance from the compact set `K`, is estimated
in `C^m(K)` by the `L¹` norm of the tensor: the kernel of the operator is smooth across this
distance. The tensors `u(t) ⊗ u(t)` converge uniformly, hence in `L¹`, as `t ↑ T`. This module
proves the parts of that argument that hold for any kernel: the separation of `K` from the
source set on a neighbourhood of `K`, the `L¹` bound for an integral against a bounded kernel,
the differentiation of such an integral in the target variable, and the `L¹` convergence of the
tensors.

## The idea

If `x - y` avoids the lattice for `x` in a compact set `K` and `y` in a compact set `S`, the set
of the differences is compact and avoids the lattice, so it keeps a positive distance from it,
and the same holds with a smaller distance for `x` in a closed neighbourhood of `K`.

An integral `∫ k(x, y) P(y) dμ(y)` with `‖k(x, y)‖ ≤ C` changes by at most `C ∫ ‖P - Q‖ dμ` when
`P` is replaced by `Q`. If the kernel has derivatives in `x` of every order, each bounded on an
open set `U` uniformly in `y`, then for an integrable `P` one may differentiate under the
integral: the bound of the next derivative, times `‖P(y)‖`, is the integrable majorant. So the
integral is as smooth in `x` as the kernel, and its derivatives are the integrals of the
derivatives of the kernel.

Finally, if `v_i → w` uniformly on a compact set and `w` is continuous there, then
`v_i ⊗ v_i → w ⊗ w` uniformly, and on a set of finite measure uniform convergence gives
convergence in `L¹`.

## Main results

* **lemma** `TorusEuler.exists_periodically_separated_neighborhood`: for compact sets `K`, `S`
  with `x - y` off the lattice for all `x ∈ K`, `y ∈ S`, there is `r > 0` such that `x - y` is
  farther than `r` from every lattice point for all `x` in the closed `r`-neighbourhood of `K`
  and all `y ∈ S`.
* **definition** `TorusEuler.farKernelIntegral`: the function `x ↦ ∫ k(x, y) (P y) dμ(y)` for an
  operator-valued kernel `k` and a density `P`.
* **lemma** `TorusEuler.norm_farKernelIntegral_sub_le`: if `‖k(x, y)‖ ≤ C` for almost every `y`
  and `P`, `Q` are integrable, then the two integrals at `x` differ by at most `C ∫ ‖P - Q‖ dμ`.
* **lemma** `TorusEuler.contDiffOn_farKernelIntegral_of_spatial_jets`: let `U` be open, `P`
  integrable, and let the kernels `K k`, with values in `k`-linear maps, be measurable in `y`,
  bounded on `U` uniformly in almost every `y`, and such that `K (k + 1)` is the derivative in `x`
  of `K k` on `U`. Then for every `m` the integral of `K 0` against `P` is of class `C^m` on `U`,
  and its derivative of order `k ≤ m` is the integral of `K k` against `P`.
* **lemma** `TorusEuler.tendsto_l1_tensor_of_uniform_velocity`: for a bounded bilinear map `⊗`,
  a compact set `S` of finite measure and functions `v i → w` uniformly on `S` with `w`
  continuous on `S`: `∫_S ‖v i ⊗ v i - w ⊗ w‖ dμ → 0`.

## Relations

The module uses `TorusEuler.exists_offOrigin_compact_neighborhood`
(`Euler.Torus.Limit.OffOriginLimits`) and `TorusEuler.tendstoUniformlyOn_clm_apply_of_bounded`
(`Euler.Torus.Limit.EulerAdvectionBounds`). `Euler.Torus.Limit.OffOriginMultiplierKernel` applies
the separation, the `L¹` bound and the differentiation to the periodic kernel of the pressure
operator (`TorusEuler.exists_periodicFarMultiplierJet_bounds`,
`TorusEuler.exists_norm_iteratedFDeriv_periodicFarPressure_sub_le`).
`Euler.Torus.Limit.OffOriginPressureAssembly` uses the separation, the differentiation and the
`L¹` convergence of the tensors for the far part of the pressure of a solution.

## What stays open

The bounds for the kernel and for its derivatives are hypotheses here. They are proved for the
kernel of the pressure operator in `Euler.Torus.Limit.OffOriginMultiplierKernel`. The uniform
convergence of the velocity up to the final time comes from
`Euler.Torus.Limit.InductiveLimitAssembly`. No constant is computed.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace TorusEuler

/-- Periodic separation of the compact target and far source persists on
a common open neighborhood of the target.

Let `K` and `S` be compact sets of `ℝ³` such that `x - y` is not a lattice vector for any
`x ∈ K` and `y ∈ S`. Then there is `r > 0` such that for all `x` in the closed `r`-neighbourhood
of `K`, all `y ∈ S` and all lattice vectors `n`, the distance from `n` to `x - y` is larger than
`r`. The far kernel is evaluated at the differences `x - y`, and this lemma keeps them away from
its singularities for `x` near `K`. The proof: the set of the differences is compact and avoids
the lattice, so `exists_offOrigin_compact_neighborhood` gives it a positive distance from the
lattice, and a quarter of that distance serves as `r`. -/
theorem exists_periodically_separated_neighborhood
    {K S : Set Vec3} (hK : IsCompact K) (hS : IsCompact S)
    (hsep : ∀ x ∈ K, ∀ y ∈ S, x - y ∈ offOrigin) :
    ∃ r > (0 : ℝ), ∀ x ∈ cthickening r K, ∀ y ∈ S, ∀ n : Fin 3 → ℤ,
      r < dist (latticeVector n) (x - y) := by
  let D := (fun p : Vec3 × Vec3 => p.1 - p.2) '' (K ×ˢ S)
  have hD : IsCompact D := (hK.prod hS).image (continuous_fst.sub continuous_snd)
  have hDo : D ⊆ offOrigin := by
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact hsep x hx y hy
  obtain ⟨r, hr, _, _, _, _, hd⟩ := exists_offOrigin_compact_neighborhood hD hDo
  have hr₂ := half_pos hr
  refine ⟨r / 2 / 2, half_pos hr₂, fun x hx y hy n => ?_⟩
  obtain ⟨z, hz, hzx⟩ := mem_thickening_iff.mp
    (cthickening_subset_thickening' hr₂ (half_lt_self hr₂) K hx)
  have hzD : z - y ∈ D := ⟨(z, y), ⟨hz, hy⟩, rfl⟩
  have hdz : dist (x - y) (z - y) < r / 2 := by simpa only [dist_sub_right] using hzx
  have htriangle := dist_triangle (latticeVector n) (x - y) (z - y)
  linarith only [hr, hd (z - y) hzD n, hdz, htriangle]

section KernelIntegral

variable {X Y A B : Type*} [MeasurableSpace Y]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- A far kernel applied to a tensor density and integrated over its source measure: the
function `x ↦ ∫ K x y (P y) ∂μ(y)`, for a kernel `K x y` that is a bounded linear map from the
space of the values of `P` to the target space. The pressure produced at `x` by a tensor field
supported away from `x` has this form. -/
noncomputable def farKernelIntegral (μ : Measure Y) (K : X → Y → A →L[ℝ] B)
    (P : Y → A) (x : X) : B :=
  ∫ y, K x y (P y) ∂μ

/-- The separated kernel estimate from Proposition 8.4, applicable to an
individual spatial derivative kernel.

If `‖K x y‖ ≤ C` for almost every `y`, the densities `P` and `Q` are integrable, and the two
integrands are measurable, then
`‖farKernelIntegral μ K P x - farKernelIntegral μ K Q x‖ ≤ C * ∫ ‖P y - Q y‖ ∂μ`. This is the
bound of the far part of the pressure by the `L¹` norm of its source. The proof integrates the
pointwise bound `‖K x y (P y - Q y)‖ ≤ C ‖P y - Q y‖`. -/
theorem norm_farKernelIntegral_sub_le
    {μ : Measure Y} {K : X → Y → A →L[ℝ] B} {P Q : Y → A}
    {x : X} {C : ℝ} (hK : ∀ᵐ y ∂μ, ‖K x y‖ ≤ C)
    (hP : Integrable P μ) (hQ : Integrable Q μ)
    (hPm : AEStronglyMeasurable (fun y => K x y (P y)) μ)
    (hQm : AEStronglyMeasurable (fun y => K x y (Q y)) μ) :
    ‖farKernelIntegral μ K P x - farKernelIntegral μ K Q x‖ ≤
      C * ∫ y, ‖P y - Q y‖ ∂μ := by
  have hBound (R : Y → A) : ∀ᵐ y ∂μ, ‖K x y (R y)‖ ≤ C * ‖R y‖ :=
    hK.mono fun y hy => ((K x y).le_opNorm (R y)).trans
      (mul_le_mul_of_nonneg_right hy (norm_nonneg _))
  have hPi := (hP.norm.const_mul C).mono' hPm (hBound P)
  have hQi := (hQ.norm.const_mul C).mono' hQm (hBound Q)
  rw [farKernelIntegral, farKernelIntegral, ← integral_sub hPi hQi, ← integral_const_mul]
  simp_rw [← map_sub]
  exact norm_integral_le_of_norm_le ((hP.sub hQ).norm.const_mul C) (hBound (fun y => P y - Q y))

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

variable [CompleteSpace B]

/-- Smooth, uniformly bounded spatial kernel jets may be integrated against
an L¹ density. The result identifies each jet as an ambient spatial derivative
on the open far-field neighborhood.

Let `U` be an open set of a real normed space, `P` an integrable density, and for every `k` let
`K k x y` be a kernel with values in the `k`-linear maps. The hypotheses: for `x ∈ U` the kernel
`K k x` is measurable in `y`; for every `k` there is `M` with `‖K k x y‖ ≤ M` for almost every `y`
and all `x ∈ U`; and for almost every `y`, the kernel `K (k + 1)` is the derivative in `x` of
`K k` at every point of `U`. The conclusion: for every `m` the function
`x ↦ ∫ K 0 x y (P y) ∂μ` is of class `C^m` on `U`, and for `k ≤ m` its derivative of order `k` is
`farKernelIntegral μ (K k) P` on `U`. The far part of the pressure and all its spatial
derivatives are obtained in this way. The proof differentiates under the integral, with the
majorant `M ‖P y‖` for the next derivative, and collects the integrals into a Taylor series. -/
theorem contDiffOn_farKernelIntegral_of_spatial_jets
    {U : Set X} (hU : IsOpen U) {μ : Measure Y} {P : Y → A} (hP : Integrable P μ)
    {K : ∀ k : ℕ, X → Y → A →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin k => X) B}
    (hKm : ∀ k x, x ∈ U → AEStronglyMeasurable (K k x) μ)
    (hK : ∀ k, ∃ M : ℝ, ∀ᵐ y ∂μ, ∀ x ∈ U, ‖K k x y‖ ≤ M)
    (hDK : ∀ k, ∀ᵐ y ∂μ, ∀ x ∈ U, ∀ a : A,
      HasFDerivAt (fun z => K k z y a) ((K (k + 1) x y a).curryLeft) x)
    (m : ℕ) :
    let f x := (farKernelIntegral μ (K 0) P x).curry0
    ContDiffOn ℝ m f U ∧ ∀ k ≤ m, EqOn (iteratedFDeriv ℝ k f) (farKernelIntegral μ (K k) P) U := by
  -- the candidate Taylor series: the integrals of the kernels of each order
  let J : X → FormalMultilinearSeries ℝ X B := fun x k => farKernelIntegral μ (K k) P x
  have hKmP (k : ℕ) (x : X) (hx : x ∈ U) :
      AEStronglyMeasurable (fun y => K k x y (P y)) μ := by
    have hEval : Continuous (fun z : (A →L[ℝ]
        ContinuousMultilinearMap ℝ (fun _ : Fin k => X) B) × A => z.1 z.2) := by fun_prop
    exact hEval.comp_aestronglyMeasurable ((hKm k x hx).prodMk hP.aestronglyMeasurable)
  -- the integral of order `k` has the integral of order `k + 1` as its derivative, by
  -- differentiation under the integral with the majorant `M ‖P y‖`
  have hD (k : ℕ) (x : X) (hx : x ∈ U) :
      HasFDerivAt (fun z => J z k) ((J x (k + 1)).curryLeft) x := by
    let equiv := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => X) B
    obtain ⟨C, hC⟩ := hK k
    obtain ⟨M, hM⟩ := hK (k + 1)
    have hbound : ∀ᵐ y ∂μ, ∀ z ∈ U, ‖equiv (K (k + 1) z y (P y))‖ ≤ M * ‖P y‖ := by
      refine hM.mono fun y hy z hz => ?_
      rw [equiv.norm_map]
      exact ((K (k + 1) z y).le_opNorm (P y)).trans
        (mul_le_mul_of_nonneg_right (hy z hz) (norm_nonneg _))
    have hBase := (hP.norm.const_mul C).mono' (hKmP k x hx)
      (hC.mono fun y hy => ((K k x y).le_opNorm (P y)).trans
        (mul_le_mul_of_nonneg_right (hy x hx) (norm_nonneg _)))
    have hUn := hU.mem_nhds hx
    have h := hasFDerivAt_integral_of_dominated_of_fderiv_le hUn
      (eventually_of_mem hUn (hKmP k)) hBase
      (equiv.continuous.comp_aestronglyMeasurable (hKmP (k + 1) x hx))
      hbound (hP.norm.const_mul M) ((hDK k).mono fun y hy z hz => hy z hz (P y))
    have hcomm := LinearIsometry.integral_comp_comm (𝕜 := ℝ) (μ := μ)
      (E := X [×(k + 1)]→L[ℝ] B) (F := X →L[ℝ] (X [×k]→L[ℝ] B))
      equiv.toLinearIsometry (fun y => K (k + 1) x y (P y))
    change (∫ y, equiv (K (k + 1) x y (P y)) ∂μ) = equiv (farKernelIntegral μ (K (k + 1)) P x)
      at hcomm
    rw [hcomm] at h
    exact h
  have hJ : HasFTaylorSeriesUpToOn m (fun x => (J x 0).curry0) J U :=
    ⟨fun _ _ => rfl, fun k _ x hx => (hD k x hx).hasFDerivWithinAt,
      fun k _ x hx => (hD k x hx).continuousAt.continuousWithinAt⟩
  refine ⟨hJ.contDiffOn, fun k hk x hx => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen k hU hx]
  exact (hJ.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hk) hU.uniqueDiffOn hx).symm

end KernelIntegral

/-- The tensor of uniformly convergent velocities on a compact source set
converges in L¹ there. A cutoff can be included in the far kernel.

Let `S` be a compact set of finite measure, `tensor` a bounded bilinear map, and let `v i → w`
uniformly on `S` along a filter, with `w` continuous on `S`. Then
`∫ y in S, ‖tensor (v i y) (v i y) - tensor (w y) (w y)‖ ∂μ → 0`. With the velocities `u(t)` as
`t ↑ T` this is the `L¹` convergence of `u ⊗ u` in the proof of Proposition 8.4. The proof: the
products converge uniformly on `S` by `tendstoUniformlyOn_clm_apply_of_bounded`, since `w` is
bounded on `S`, and the integral of a uniformly small function over a set of finite measure is
small. -/
theorem tendsto_l1_tensor_of_uniform_velocity
    {ι Y V A : Type*} {l : Filter ι} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup A] [NormedSpace ℝ A]
    {μ : Measure Y} {S : Set Y} (hS : IsCompact S) (hμ : μ S < ⊤)
    (tensor : V →L[ℝ] V →L[ℝ] A)
    {v : ι → Y → V} {w : Y → V}
    (hv : TendstoUniformlyOn v w l S) (hw : ContinuousOn w S) :
    Tendsto (fun i => ∫ y in S, ‖tensor (v i y) (v i y) - tensor (w y) (w y)‖ ∂μ)
      l (𝓝 0) := by
  obtain ⟨M, hM⟩ := hS.exists_bound_of_continuousOn hw
  have hA := tensor.uniformContinuous.comp_tendstoUniformlyOn hv
  have hb : TendstoUniformlyOn (fun i y => tensor (v i y) (v i y))
      (fun y => tensor (w y) (w y)) l S :=
    tendstoUniformlyOn_clm_apply_of_bounded hA hv
      (mul_nonneg (norm_nonneg tensor) (le_max_right M 0)) (le_max_right M 0)
      (fun y hy => (tensor.le_opNorm (w y)).trans
        (mul_le_mul_of_nonneg_left ((hM y hy).trans (le_max_left _ _)) (norm_nonneg _)))
      (fun y hy => (hM y hy).trans (le_max_left _ _))
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  let C := μ.real S
  have hC : 0 < C + 1 := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  have hδ : 0 < ε / (C + 1) := div_pos hε hC
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hb _ hδ] with i hi
  rw [Real.dist_eq, sub_zero]
  calc
    |∫ y in S, ‖tensor (v i y) (v i y) - tensor (w y) (w y)‖ ∂μ|
        ≤ (ε / (C + 1)) * C := norm_setIntegral_le_of_norm_le_const
      (f := fun y => ‖tensor (v i y) (v i y) - tensor (w y) (w y)‖) hμ fun y hy => by
      rw [norm_norm, ← dist_eq_norm, dist_comm]
      exact (hi y hy).le
    _ < (ε / (C + 1)) * (C + 1) := mul_lt_mul_of_pos_left (lt_add_one C) hδ
    _ = ε := div_mul_cancel₀ _ hC.ne'

end TorusEuler
