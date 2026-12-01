/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.OriginContinuity
public import PDE.Analysis.Calculus.Radial.AngularLipschitz
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Local Lipschitz regularity of the exact finite reconstruction

Each angular Cartesian kernel is polynomial on the closed unit ball. Each
physical radial sine expansion is smooth and vanishes at zero. The radial
normalization estimate therefore gives a Lipschitz bound on every finite radius
ball, including its origin, without asserting differentiability there.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open Polynomial Metric NormedSpace PDE.FDeriv.Spherical
open scoped NNReal Topology BigOperators

/-- The radial part of a Cartesian angular polynomial mode. -/
def radialAngularKernel (P : ℝ[X]) (z : ℝ^3) : ℝ^3 := P.eval (z 2) • z

/-- The polar part of a Cartesian angular polynomial mode. -/
def polarAngularKernel (P : ℝ[X]) (z : ℝ^3) : ℝ^3 :=
  (P.derivative.eval (z 2) * z 2) • z -
    P.derivative.eval (z 2) • EuclideanSpace.single (2 : Fin 3) 1

/-- The swirl angular kernel in Cartesian coordinates. -/
def swirlAngularKernel (P : ℝ[X]) (z : ℝ^3) : ℝ^3 :=
  WithLp.toLp 2 ![-(P.eval (z 2) * z 1), P.eval (z 2) * z 0, 0]

/-- A meridional field with polynomial angular dependence splits into radial factors and the
kernels of the normalized point. -/
theorem meridionalField_split (F G : ℝ → ℝ) (P : ℝ[X]) (x : ℝ^3) :
    meridionalField F G (fun c ↦ P.eval c) (fun c ↦ P.derivative.eval c) x =
      F ‖x‖ • radialAngularKernel P (normalize x) +
        G ‖x‖ • polarAngularKernel P (normalize x) := by
  have hc : (NormedSpace.normalize x) 2 = polarCosine x := by
    simp [NormedSpace.normalize, polarCosine, div_eq_mul_inv, mul_comm]
  unfold radialAngularKernel polarAngularKernel
  rw [hc]
  exact PDE.CoordinateSystems.Spherical.meridionalField_split F G
    (fun c ↦ P.eval c) (fun c ↦ P.derivative.eval c) x

/-- An azimuthal field with polynomial angular dependence is its radial factor times the
swirl kernel of the normalized point. Totalized normalization makes this valid at the origin
without a vanishing assumption on the radial factor. -/
theorem azimuthalField_split (H : ℝ → ℝ) (P : ℝ[X]) (x : ℝ^3) :
    azimuthalField H (fun c ↦ P.eval c) x =
      H ‖x‖ • swirlAngularKernel P (normalize x) := by
  have hc : (NormedSpace.normalize x) 2 = polarCosine x := by
    simp [NormedSpace.normalize, polarCosine, div_eq_mul_inv, mul_comm]
  rw [PDE.CoordinateSystems.Spherical.azimuthalField_split]
  congr 1
  unfold swirlAngularKernel
  rw [hc]
  ext i
  fin_cases i <;> simp [NormedSpace.normalize]

/-- The compactified radial expansion `β ↦ cos β · ∑ₘ cₘ sin((2m+1)β)` is smooth. -/
theorem contDiff_compactifiedRadialMode {M : ℕ} (c : Fin M → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun β ↦ Real.cos β * oddSineEvaluation M β c) := by
  apply contDiff_id.cos.mul
  change ContDiff ℝ (⊤ : ℕ∞) (fun β ↦ ∑ m : Fin M, c m * Real.sin ((2 * (m : ℝ) + 1) * β))
  exact ContDiff.sum fun m _ ↦ contDiff_const.mul (contDiff_const.mul contDiff_id).sin

/-- The physical radial sine expansion is smooth to every finite order. -/
theorem contDiff_physicalRadialMode_infty {M : ℕ} (scale : ℝ) (c : Fin M → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (physicalRadialMode scale c) := by
  have hβ : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ ↦ Real.arctan (r / scale)) :=
    (contDiff_id.div_const scale).arctan
  change ContDiff ℝ (⊤ : ℕ∞) (fun r ↦ Real.cos (Real.arctan (r / scale)) *
    oddSineEvaluation M (Real.arctan (r / scale)) c)
  simpa only [Function.comp_def] using (contDiff_compactifiedRadialMode c).comp hβ

/-- The physical finite radial evaluator is continuously differentiable. -/
theorem contDiff_physicalRadialMode {M : ℕ} (scale : ℝ) (c : Fin M → ℝ) :
    ContDiff ℝ 1 (physicalRadialMode scale c) :=
  (contDiff_physicalRadialMode_infty scale c).of_le (by simp)

/-- The Cartesian radial angular kernel is smooth to every finite order. -/
theorem contDiff_radialAngularKernel_infty (P : ℝ[X]) :
    ContDiff ℝ (⊤ : ℕ∞) (radialAngularKernel P) := by
  have hP : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ P.eval t) := by
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using
      P.contDiff_aeval (𝕜 := ℝ) (⊤ : ℕ∞)
  exact (hP.comp (EuclideanSpace.proj (2 : Fin 3)).contDiff).smul contDiff_id

/-- The Cartesian polar angular kernel is smooth to every finite order. -/
theorem contDiff_polarAngularKernel_infty (P : ℝ[X]) :
    ContDiff ℝ (⊤ : ℕ∞) (polarAngularKernel P) := by
  have hP : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ P.derivative.eval t) := by
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using
      P.derivative.contDiff_aeval (𝕜 := ℝ) (⊤ : ℕ∞)
  have he := hP.comp (EuclideanSpace.proj (2 : Fin 3)).contDiff
  exact (he.mul (EuclideanSpace.proj (2 : Fin 3)).contDiff |>.smul contDiff_id).sub
    (he.smul contDiff_const)

/-- The Cartesian swirl angular kernel is smooth to every finite order. -/
theorem contDiff_swirlAngularKernel_infty (P : ℝ[X]) :
    ContDiff ℝ (⊤ : ℕ∞) (swirlAngularKernel P) := by
  have hP : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ P.eval t) := by
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using
      P.contDiff_aeval (𝕜 := ℝ) (⊤ : ℕ∞)
  have he := hP.comp (EuclideanSpace.proj (2 : Fin 3)).contDiff
  apply (contDiff_piLp (p := (2 : ENNReal))).mpr
  intro i
  fin_cases i
  · exact (he.mul (EuclideanSpace.proj (1 : Fin 3)).contDiff).neg
  · exact he.mul (EuclideanSpace.proj (0 : Fin 3) : ℝ^3 →L[ℝ] ℝ).contDiff
  · exact contDiff_const

/-- The radial angular kernel is continuously differentiable on Cartesian space. -/
theorem contDiff_radialAngularKernel (P : ℝ[X]) :
    ContDiff ℝ 1 (radialAngularKernel P) :=
  (contDiff_radialAngularKernel_infty P).of_le (by simp)

/-- The polar angular kernel is continuously differentiable on Cartesian space. -/
theorem contDiff_polarAngularKernel (P : ℝ[X]) :
    ContDiff ℝ 1 (polarAngularKernel P) :=
  (contDiff_polarAngularKernel_infty P).of_le (by simp)

/-- The swirl angular kernel is continuously differentiable on Cartesian space. -/
theorem contDiff_swirlAngularKernel (P : ℝ[X]) :
    ContDiff ℝ 1 (swirlAngularKernel P) :=
  (contDiff_swirlAngularKernel_infty P).of_le (by simp)

/-- The meridional mode splits into physical radial factors and normalized angular kernels. -/
theorem cartesianMeridionalMode_split {M L : ℕ} (B : CandidateCoefficients M L)
    (l : Fin L) (x : ℝ^3) :
    B.cartesianMeridionalMode l x =
      physicalRadialMode B.scale (fun m ↦ B.radial m l) ‖x‖ •
        radialAngularKernel (angularPolynomial L l) (NormedSpace.normalize x) +
      physicalPolarMode B.scale (fun m ↦ B.radial m l) l ‖x‖ •
        polarAngularKernel (angularPolynomial L l) (NormedSpace.normalize x) := by
  exact NavierStokes.SpectralProfile.meridionalField_split _ _ _ x

/-- The swirl mode is its physical radial factor times a normalized angular kernel. -/
theorem cartesianAzimuthalMode_split {M L : ℕ} (B : CandidateCoefficients M L)
    (l : Fin L) (x : ℝ^3) :
    B.cartesianAzimuthalMode l x =
      physicalRadialMode B.scale (fun m ↦ B.swirl m l) ‖x‖ •
        swirlAngularKernel (Chebyshev.U ℝ (2 * (l.val : ℤ))) (NormedSpace.normalize x) := by
  exact NavierStokes.SpectralProfile.azimuthalField_split _ _ x

/-- A continuously differentiable radial factor vanishing at zero times a continuously
differentiable field of the normalized point is Lipschitz on every radius ball. -/
theorem exists_lipschitzOnWith_radialAngular {R : ℝ} (hR : 0 ≤ R)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hf0 : f 0 = 0)
    {H : ℝ^3 → ℝ^3} (hH : ContDiff ℝ 1 H) :
    ∃ K, LipschitzOnWith K (fun x ↦ f ‖x‖ • H (NormedSpace.normalize x)) (closedBall 0 R) := by
  obtain ⟨A, hA⟩ := hf.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_Icc 0 R) isCompact_Icc
  obtain ⟨K, hK⟩ := hH.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall (0 : ℝ^3) 1) (isCompact_closedBall (0 : ℝ^3) 1)
  exact ⟨_, PDE.Analysis.Radial.lipschitzOnWith_radial_smul_normalize hR hA hf0 hK⟩

/-- A finite sum of mode pairs that are Lipschitz on a set is Lipschitz on that set. -/
theorem exists_lipschitzOnWith_sum_add {L : ℕ} {s : Set (ℝ^3)} {U V : Fin L → ℝ^3 → ℝ^3}
    (hU : ∀ l, ∃ K, LipschitzOnWith K (U l) s) (hV : ∀ l, ∃ K, LipschitzOnWith K (V l) s) :
    ∃ K, LipschitzOnWith K (fun x ↦ ∑ l, (U l x + V l x)) s := by
  have hmodes (l : Fin L) : ∃ K, LipschitzOnWith K (fun x ↦ U l x + V l x) s := by
    obtain ⟨A, hA⟩ := hU l
    obtain ⟨K, hK⟩ := hV l
    exact ⟨A + K, hA.add hK⟩
  choose K hK using hmodes
  refine ⟨∑ l, K l, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  simp only [dist_eq_norm, ← Finset.sum_sub_distrib, NNReal.coe_sum]
  calc
    _ ≤ ∑ l : Fin L, ‖(U l x + V l x) - (U l y + V l y)‖ := norm_sum_le _ _
    _ ≤ ∑ l : Fin L, (K l : ℝ) * ‖x - y‖ := by
      apply Finset.sum_le_sum
      intro l _
      simpa only [dist_eq_norm] using (hK l).dist_le_mul x hx y hy
    _ = _ := (Finset.sum_mul ..).symm

/-- A field that is Lipschitz on every closed ball around zero is locally Lipschitz. -/
theorem locallyLipschitz_of_lipschitzOnWith_closedBall {U : ℝ^3 → ℝ^3}
    (hU : ∀ R : ℝ, 0 ≤ R → ∃ K, LipschitzOnWith K U (closedBall 0 R)) :
    LocallyLipschitz U := by
  intro x
  obtain ⟨K, hK⟩ := hU (‖x‖ + 1) (by positivity)
  refine ⟨K, closedBall 0 (‖x‖ + 1), closedBall_mem_nhds_of_mem ?_, hK⟩
  simp only [mem_ball, dist_zero_right]
  linarith

/-- A field that is Lipschitz on every closed ball around zero has a bounded totalized
derivative on each such ball, without differentiability at any point. -/
theorem exists_bound_fderiv_of_lipschitzOnWith_closedBall {U : ℝ^3 → ℝ^3}
    (hU : ∀ R : ℝ, 0 ≤ R → ∃ K, LipschitzOnWith K U (closedBall 0 R)) (R : ℝ) :
    ∃ K : ℝ≥0, ∀ x : ℝ^3, ‖x‖ ≤ R → ‖fderiv ℝ U x‖ ≤ K := by
  obtain ⟨K, hK⟩ := hU (max R 0 + 1) (by positivity)
  refine ⟨K, fun x hx ↦ norm_fderiv_le_of_lipschitzOn ℝ
    (closedBall_mem_nhds_of_mem ?_) hK⟩
  simp only [mem_ball, dist_zero_right]
  linarith [le_max_left R 0]

/-- Each exact meridional mode is Lipschitz on every finite radius ball. -/
theorem CandidateCoefficients.exists_lipschitzOnWith_cartesianMeridionalMode {M L : ℕ}
    (B : CandidateCoefficients M L) (l : Fin L) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K, LipschitzOnWith K (B.cartesianMeridionalMode l) (closedBall 0 R) := by
  obtain ⟨A, hA⟩ := exists_lipschitzOnWith_radialAngular hR
    (contDiff_physicalRadialMode B.scale (fun m ↦ B.radial m l))
    (physicalRadialMode_zero _ _) (contDiff_radialAngularKernel (angularPolynomial L l))
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_radialAngular hR
    (contDiff_physicalRadialMode B.scale (polarCoefficients (fun m ↦ B.radial m l) l))
    (physicalRadialMode_zero _ _) (contDiff_polarAngularKernel (angularPolynomial L l))
  refine ⟨A + K, ?_⟩
  convert hA.add hK using 1
  funext x
  exact cartesianMeridionalMode_split B l x

/-- Each exact swirl mode is Lipschitz on every finite radius ball. -/
theorem CandidateCoefficients.exists_lipschitzOnWith_cartesianAzimuthalMode {M L : ℕ}
    (B : CandidateCoefficients M L) (l : Fin L) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K, LipschitzOnWith K (B.cartesianAzimuthalMode l) (closedBall 0 R) := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_radialAngular hR
    (contDiff_physicalRadialMode B.scale (fun m ↦ B.swirl m l))
    (physicalRadialMode_zero _ _)
    (contDiff_swirlAngularKernel (Chebyshev.U ℝ (2 * (l.val : ℤ))))
  refine ⟨K, ?_⟩
  convert hK using 1
  funext x
  exact cartesianAzimuthalMode_split B l x

/-- The full finite Cartesian reconstruction is Lipschitz on every finite radius ball. -/
theorem CandidateCoefficients.exists_lipschitzOnWith_cartesianVelocity {M L : ℕ}
    (B : CandidateCoefficients M L) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K, LipschitzOnWith K B.cartesianVelocity (closedBall 0 R) :=
  exists_lipschitzOnWith_sum_add (fun l ↦ B.exists_lipschitzOnWith_cartesianMeridionalMode l hR)
    (fun l ↦ B.exists_lipschitzOnWith_cartesianAzimuthalMode l hR)

/-- The exact Cartesian candidate is locally Lipschitz, including at the origin. -/
theorem CandidateCoefficients.locallyLipschitz_cartesianVelocity {M L : ℕ}
    (B : CandidateCoefficients M L) : LocallyLipschitz B.cartesianVelocity :=
  locallyLipschitz_of_lipschitzOnWith_closedBall fun _ hR ↦
    B.exists_lipschitzOnWith_cartesianVelocity hR

/-- On each finite radius ball the classical derivative is bounded, including
its totalized value at the origin; no differentiability there is asserted. -/
theorem CandidateCoefficients.exists_bound_fderiv_cartesianVelocity {M L : ℕ}
    (B : CandidateCoefficients M L) (R : ℝ) :
    ∃ K : ℝ≥0, ∀ x : ℝ^3, ‖x‖ ≤ R → ‖fderiv ℝ B.cartesianVelocity x‖ ≤ K :=
  exists_bound_fderiv_of_lipschitzOnWith_closedBall
    (fun _ hR ↦ B.exists_lipschitzOnWith_cartesianVelocity hR) R

end NavierStokes.SpectralProfile
