/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Analysis.Calculus.Holomorphic.CauchyRestriction
public import NavierStokes.Analysis.Calculus.CompactSmoothFamily
import Core.Calculus.IntervalPath

/-!
# Joint real smoothness of smooth families of holomorphic disk functions

Let `V : ℝ → C(closedBall c σ, E)` be a smooth curve in the sup-norm space. Suppose each `V r` is
the restriction of a function `F r` holomorphic on the open disk. Then `(r, z) ↦ F r z` is jointly
smooth on `S ×ˢ ball c σ`. The Cauchy formula on the fixed circle of radius `σ` writes `F r z` as
the angle integral of the kernel curve `kernelPath c σ z` paired with the circle samples of `V r`.
The kernel is a smooth curve in `C(Angles, ℂ)` for `z` in the open disk, the pairing and the angle
integral are bounded (bi)linear maps, and so the Cauchy expression `cauchyValue` is jointly smooth.
Moreover, a map into `C(K, E)` that is real differentiable and pointwise complex differentiable is
complex differentiable. This gives holomorphy of path-valued families. Both facts serve the analytic
axis profiles of Appendix B.2 and B.3.

## Main definitions

* `kernelPath`: the Cauchy kernel as a curve in `C(Angles, ℂ)`.
* `cauchyValue`: the Cauchy expression on the fixed circle.

## Main results

* `contDiffOn_of_disk_family`: a smooth family of holomorphic slices is jointly smooth.
* `differentiableAt_of_evaluations`: real differentiability into `C(K, E)` with complex
  differentiable evaluations gives complex differentiability.
* `differentiableOn_family_of_joint`: holomorphy of path-valued families.
-/

public section

namespace NavierStokes.HolomorphicFamily

noncomputable section

open Set Filter Metric Complex MeasureTheory
open scoped Topology ContDiff Interval

open CauchyRestriction Core.IntervalPath

/-- The angle interval `[0, 2π]`, as a compact type. -/
abbrev Angles := ↥(Icc (0 : ℝ) (2 * Real.pi))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Sampling the outer circle as a continuous map into the closed disk. -/
noncomputable def circleInput (c : ℂ) {σ : ℝ} (hσ : 0 < σ) : C(Angles, Disk c σ) where
  toFun θ := ⟨circleMap c σ θ, sphere_subset_closedBall (circleMap_mem_sphere c hσ.le θ)⟩
  continuous_toFun := ((continuous_circleMap c σ).comp continuous_subtypeVal).subtype_mk _

/-- Circle sampling is continuous-map precomposition, with operator norm at most one. -/
noncomputable def sampleCircle (c : ℂ) {σ : ℝ} (hσ : 0 < σ) :
    C(Disk c σ, E) →L[ℝ] C(Angles, E) :=
  ContinuousMap.compCLM ℝ E (circleInput c hσ)

/-- The bounded bilinear contour pairing is pointwise complex scalar multiplication. -/
noncomputable def pathAction :
    C(Angles, ℂ) →L[ℝ] C(Angles, E) →L[ℝ] C(Angles, E) :=
  (ContinuousLinearMap.lsmul ℝ ℂ).compLeftContinuous₂ Angles

/-- The fixed-circle Cauchy kernel, including the circle's tangent factor. -/
noncomputable def kernel (c : ℂ) (σ : ℝ) (p : ℂ × ℝ) : ℂ :=
  (circleMap 0 σ p.2 * I) * (circleMap c σ p.2 - p.1)⁻¹

/-- The Cauchy kernel `(z, θ) ↦ i σ e^{iθ} / (c + σ e^{iθ} - z)` is smooth for `z` in the open
disk. -/
private theorem contDiffOn_kernel (c : ℂ) (σ : ℝ) :
    ContDiffOn ℝ ∞ (kernel c σ) (ball c σ ×ˢ (univ : Set ℝ)) := by
  have hc : ContDiff ℝ ∞ (fun p : ℂ × ℝ ↦ circleMap c σ p.2) :=
    (contDiff_circleMap c σ).comp contDiff_snd
  have ht : ContDiff ℝ ∞ (fun p : ℂ × ℝ ↦ circleMap 0 σ p.2 * I) :=
    ((contDiff_circleMap 0 σ).comp contDiff_snd).mul contDiff_const
  exact ht.contDiffOn.mul ((hc.sub contDiff_fst).contDiffOn.inv
    (fun p hp ↦ sub_ne_zero.mpr (circleMap_ne_mem_ball hp.1 p.2)))

/-- The Cauchy kernel is smooth as a supremum-norm continuous path. -/
noncomputable def kernelPath (c : ℂ) (σ : ℝ) : ℂ → C(Angles, ℂ) :=
  CompactSmoothFamily.family (Icc (0 : ℝ) (2 * Real.pi)) (kernel c σ)

/-- Pointwise value of the kernel curve on the open disk. -/
private theorem kernelPath_apply (c : ℂ) (σ : ℝ) {z : ℂ} (hz : z ∈ ball c σ) (θ : Angles) :
    kernelPath c σ z θ = (circleMap 0 σ θ * I) * (circleMap c σ θ - z)⁻¹ :=
  CompactSmoothFamily.family_apply_of_joint (Icc (0 : ℝ) (2 * Real.pi)) (subset_univ _)
    (kernel c σ) (contDiffOn_kernel c σ).continuousOn hz θ

/-- Fixed-contour evaluation, defined for every continuous outer-disk input. -/
noncomputable def cauchyValue (c : ℂ) {σ : ℝ} (hσ : 0 < σ)
    (V : ℝ → C(Disk c σ, E)) (p : ℝ × ℂ) : E :=
  (2 * Real.pi * I : ℂ)⁻¹ • integralOperator Real.two_pi_pos.le 0 (2 * Real.pi)
    (pathAction (E := E) (kernelPath c σ p.2) (sampleCircle c hσ (V p.1)))

/-- Joint smoothness of the Cauchy integral follows from bounded
bilinearity and supremum-norm smoothness of its two contour inputs. -/
private theorem contDiffOn_cauchyValue (c : ℂ) {σ : ℝ} (hσ : 0 < σ)
    {S : Set ℝ} (V : ℝ → C(Disk c σ, E)) (hV : ContDiffOn ℝ ∞ V S) :
    ContDiffOn ℝ ∞ (cauchyValue c hσ V) (S ×ˢ ball c σ) := by
  have hk : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ kernelPath c σ p.2) (S ×ˢ ball c σ) :=
    (CompactSmoothFamily.contDiffOn_family_of_joint _ _ univ isOpen_ball isOpen_univ
      (subset_univ _) _ (contDiffOn_kernel c σ)).comp contDiffOn_snd fun p hp ↦ hp.2
  have hv : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ V p.1) (S ×ˢ ball c σ) :=
    hV.comp contDiffOn_fst (fun p hp ↦ hp.1)
  have hs : ContDiffOn ℝ ∞
      (fun p : ℝ × ℂ ↦ sampleCircle c hσ (V p.1)) (S ×ˢ ball c σ) :=
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
      (E := C(Disk c σ, E)) (F := C(Angles, E)) (sampleCircle c hσ)).comp_contDiffOn hv
  have hpa : ContDiff ℝ ∞ (pathAction (E := E)) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := C(Angles, ℂ))
      (F := C(Angles, E) →L[ℝ] C(Angles, E)) (pathAction (E := E))
  have hp : ContDiffOn ℝ ∞
      (fun p : ℝ × ℂ ↦ pathAction (E := E) (kernelPath c σ p.2) (sampleCircle c hσ (V p.1)))
      (S ×ˢ ball c σ) :=
    (hpa.comp_contDiffOn hk).clm_apply hs
  exact ((ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := C(Angles, E)) (F := E)
    (integralOperator (E := E) Real.two_pi_pos.le 0 (2 * Real.pi))).comp_contDiffOn hp).const_smul _

variable [CompleteSpace E]

/-- The jointly smooth Cauchy expression agrees with every holomorphic slice
represented by the given continuous disk input. -/
private theorem cauchyValue_eq (c : ℂ) {σ : ℝ} (hσ : 0 < σ)
    (V : ℝ → C(Disk c σ, E)) (F : ℝ → ℂ → E) {r : ℝ}
    (hF : DifferentiableOn ℂ (F r) (ball c σ))
    (hvalues : ∀ z : Disk c σ, V r z = F r z) {z : ℂ} (hz : z ∈ ball c σ) :
    cauchyValue c hσ V (r, z) = F r z := by
  have hC : DiffContOnCl ℂ (F r) (ball c σ) := by
    refine DiffContOnCl.mk_ball hF (continuousOn_iff_continuous_domRestrict.mpr ?_)
    convert! (V r).continuous using 1
    exact funext fun z ↦ (hvalues z).symm
  rw [← hC.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz]
  apply congrArg (fun v : E ↦ (2 * Real.pi * I : ℂ)⁻¹ • v)
  change (∫ θ in (0 : ℝ)..(2 * Real.pi), IccExtend Real.two_pi_pos.le
      (pathAction (E := E) (kernelPath c σ z) (sampleCircle c hσ (V r))) θ) =
    ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (circleMap c σ) θ •
      ((circleMap c σ θ - z)⁻¹ • F r (circleMap c σ θ))
  apply intervalIntegral.integral_congr
  intro θ hθ
  rw [uIcc_of_le Real.two_pi_pos.le] at hθ
  have he : IccExtend Real.two_pi_pos.le
      (pathAction (E := E) (kernelPath c σ z) (sampleCircle c hσ (V r))) θ =
      kernelPath c σ z ⟨θ, hθ⟩ • V r (circleInput c hσ ⟨θ, hθ⟩) := by
    rw [IccExtend_of_mem _ _ hθ]
    rfl
  rw [he, kernelPath_apply c σ hz, hvalues]
  dsimp only
  rw [deriv_circleMap, mul_smul]
  rfl

/-- A smooth Banach-valued disk family of holomorphic slices is jointly
real smooth throughout the open disk. -/
theorem contDiffOn_of_disk_family (c : ℂ) {σ : ℝ} (hσ : 0 < σ)
    {S : Set ℝ} (V : ℝ → C(Disk c σ, E)) (F : ℝ → ℂ → E)
    (hV : ContDiffOn ℝ ∞ V S)
    (hF : ∀ r ∈ S, DifferentiableOn ℂ (F r) (ball c σ))
    (hvalues : ∀ r ∈ S, ∀ z : Disk c σ, V r z = F r z) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ ↦ F p.1 p.2) (S ×ˢ ball c σ) :=
  (contDiffOn_cauchyValue c hσ V hV).congr fun p hp ↦
    (cauchyValue_eq c hσ V F (hF p.1 hp.1) (hvalues p.1 hp.1) hp.2).symm

omit [CompleteSpace E] in
/-- Real differentiability into a compact-function Banach space upgrades to
complex differentiability when every evaluation has a complex derivative.
The complex linearity is proved by the separating evaluation maps. -/
theorem differentiableAt_of_evaluations {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (G : ℂ → C(K, E)) {z : ℂ} (hG : DifferentiableAt ℝ G z)
    (heval : ∀ x : K, DifferentiableAt ℂ (fun w ↦ G w x) z) :
    DifferentiableAt ℂ G z := by
  let L := fderiv ℝ G z
  let Lc : ℂ →L[ℂ] C(K, E) := (1 : ℂ →L[ℂ] ℂ).smulRight (L 1)
  have hL : Lc.restrictScalars ℝ = L := by
    ext v x
    let T := fderiv ℂ (fun w ↦ G w x) z
    have hreal : HasFDerivAt (fun w ↦ G w x) ((ContinuousMap.evalCLM ℝ x).comp L) z :=
      (ContinuousMap.evalCLM ℝ x : C(K, E) →L[ℝ] E).hasFDerivAt.comp z hG.hasFDerivAt
    have heq := hreal.unique ((heval x).hasFDerivAt.restrictScalars ℝ)
    have h1 := congrArg (fun D : ℂ →L[ℝ] E ↦ D 1) heq
    have hv := congrArg (fun D : ℂ →L[ℝ] E ↦ D v) heq
    change L 1 x = T 1 at h1
    change L v x = T v at hv
    change v • L 1 x = L v x
    rw [h1, hv]
    simpa only [smul_eq_mul, mul_one] using (T.map_smul v 1).symm
  exact (hasFDerivAt_of_restrictScalars ℝ (f' := Lc) hG.hasFDerivAt hL).differentiableAt

/-- Joint real smoothness near a compact radial set and holomorphic parameter
slices give complex differentiability of the compact-valued family.
This is the input bridge for compact-family Volterra operators. -/
theorem differentiableOn_family_of_joint {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (K : Set ℝ) [CompactSpace K]
    (U : Set ℂ) (V : Set ℝ) (hU : IsOpen U) (hV : IsOpen V) (hKV : K ⊆ V)
    (G : ℂ × ℝ → B) (hG : ContDiffOn ℝ ∞ G (U ×ˢ V))
    (hhol : ∀ r ∈ K, DifferentiableOn ℂ (fun z ↦ G (z, r)) U) :
    DifferentiableOn ℂ (CompactSmoothFamily.family (P := ℂ) (Z := ℝ) (E := B) K G) U := by
  have hreal := CompactSmoothFamily.contDiffOn_family_of_joint
    (P := ℂ) (Z := ℝ) (E := B) K U V hU hV hKV G hG
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_of_evaluations (CompactSmoothFamily.family (P := ℂ) (Z := ℝ) (E := B) K G)
    (((hreal z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
  intro x
  have hc := (hhol x x.property).differentiableAt (hU.mem_nhds hz)
  apply hc.congr_of_eventuallyEq
  filter_upwards [hU.mem_nhds hz] with w hw
  exact CompactSmoothFamily.family_apply_of_joint K hKV G hG.continuousOn hw x

end

end NavierStokes.HolomorphicFamily
