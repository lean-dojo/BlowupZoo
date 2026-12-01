/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactProfile
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.SupNorms
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.CombinedFields

/-!
# Pointwise gradient bounds of a coordinate map

For fields `φⱼ` and capture vectors `qⱼ` with `‖∑ⱼ aⱼ qⱼ‖² ≤ |Zᵀ a|²`, a bound
`∑ₖ (∑ⱼ Zⱼₖ ∑_{a,b} ∂_b φⱼ,ₐ(x) U_{ab})² ≤ γ² ∑_{a,b} U_{ab}²` for every matrix `U` off the
symmetry axis gives `gradientNorm (∑ⱼ ⟪qⱼ, g⟫ φⱼ) x ≤ γ ‖g‖` almost everywhere
(`ae_gradientNorm_sum_inner_smul_le`). Off the axis the Cartesian velocity of a combination of
decaying fields of one scale is the combination of their velocities
(`DecayingCoefficients.cartesianVelocity_combine_eq`), hence so is the derivative
(`DecayingCoefficients.fderiv_cartesianVelocity_combine`), and the sum of the squared entries of a
linear map is the same in the standard basis and in the spherical frame
(`sum_sq_apply_single_eq_sum_sq_inner_frame`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace Finset
open NavierStokes.Nonuniqueness.Ball NavierStokes.SpectralProfile PDE.Analysis
open PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open scoped RealInnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert Topology

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))
local notation "M" => PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 univ)

/-! ### Gradient representatives of combinations -/

/-- Each component of the chosen weak-gradient representative is additive almost everywhere. -/
theorem gradientRepresentative_add_ae (v w : H) (i j : Fin 3) :
    (fun x ↦ Stationary.gradientRepresentative (v + w) x i j) =ᵐ[volume]
      fun x ↦ Stationary.gradientRepresentative v x i j +
        Stationary.gradientRepresentative w x i j := by
  have h := Lp.coeFn_add (Stationary.gradientCLM v i j) (Stationary.gradientCLM w i j)
  simp only [Measure.restrict_univ] at h
  simp only [Stationary.gradientRepresentative, map_add, PiLp.add_apply]
  exact h

/-- Each component of the chosen weak-gradient representative commutes with real scalar
multiplication almost everywhere. -/
theorem gradientRepresentative_smul_ae (c : ℝ) (w : H) (i j : Fin 3) :
    (fun x ↦ Stationary.gradientRepresentative (c • w) x i j) =ᵐ[volume]
      fun x ↦ c * Stationary.gradientRepresentative w x i j := by
  have h := Lp.coeFn_smul c (Stationary.gradientCLM w i j)
  simp only [Measure.restrict_univ] at h
  simp only [Stationary.gradientRepresentative, map_smul, PiLp.smul_apply]
  exact h

/-- Each component of the chosen representative of the zero weak gradient vanishes almost
everywhere. -/
theorem gradientRepresentative_zero_ae (i j : Fin 3) :
    (fun x ↦ Stationary.gradientRepresentative (0 : H) x i j) =ᵐ[volume] fun _ ↦ 0 := by
  have h := Lp.coeFn_zero ℝ 2 (volume.restrict (univ : Set ℝ^3))
  simp only [Measure.restrict_univ] at h
  simp only [Stationary.gradientRepresentative, map_zero, PiLp.zero_apply]
  exact h

/-- The gradient representative of a finite combination is the combination of the gradient
representatives, almost everywhere. -/
theorem gradientRepresentative_sum_smul_ae {ι : Type*} (s : Finset ι) (c : ι → ℝ) (w : ι → H)
    (i j : Fin 3) :
    (fun x ↦ Stationary.gradientRepresentative (∑ l ∈ s, c l • w l) x i j) =ᵐ[volume]
      fun x ↦ ∑ l ∈ s, c l * Stationary.gradientRepresentative (w l) x i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using gradientRepresentative_zero_ae i j
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [gradientRepresentative_add_ae (c a • w a) (∑ l ∈ s, c l • w l) i j,
      gradientRepresentative_smul_ae (c a) (w a) i j, ih] with x h1 h2 h3
    rw [h1, h2, h3]

/-- **Pointwise gradient bound of a coordinate map.** -/
theorem ae_gradientNorm_sum_inner_smul_le {N K : ℕ} (F : Fin 19 → DecayingCoefficients N K)
    (hF : ∀ j, 0 < (F j).scale) (Z : Fin 19 → Fin 19 → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (hq : ∀ a : Fin 19 → ℝ, ∑ i, ∑ j, evenCaptureGramIntegral i j /
      (evenCaptureEigenvalue i * evenCaptureEigenvalue j) * a i * a j ≤
        ∑ k, (∑ j, Z j k * a j) ^ 2)
    (hpt : ∀ x ∉ symmetryAxis, ∀ U : Fin 3 → Fin 3 → ℝ,
      ∑ k, (∑ j, Z j k * ∑ a, ∑ b,
        PDE.partialDeriv b (fun y ↦ (F j).cartesianVelocity y a) x * U a b) ^ 2 ≤
          γ ^ 2 * ∑ a, ∑ b, U a b ^ 2) (g : M) :
    ∀ᵐ x ∂volume, gradientNorm (∑ j, ⟪evenCaptureCoordinates j, g⟫ •
      (F j).velocityH1 (hF j)) x ≤ γ * ‖g‖ := by
  have hg : ∀ᵐ x ∂volume, ∀ a b : Fin 3, Stationary.gradientRepresentative
      (∑ j, ⟪evenCaptureCoordinates j, g⟫ • (F j).velocityH1 (hF j)) x a b =
        ∑ j, ⟪evenCaptureCoordinates j, g⟫ *
          Stationary.gradientRepresentative ((F j).velocityH1 (hF j)) x a b :=
    ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦
      gradientRepresentative_sum_smul_ae univ _ (fun j ↦ (F j).velocityH1 (hF j)) a b
  have hv : ∀ᵐ x ∂volume, ∀ j a b, Stationary.gradientRepresentative ((F j).velocityH1 (hF j))
      x a b = PDE.partialDeriv b (fun y ↦ (F j).cartesianVelocity y a) x :=
    ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun b ↦
      (F j).gradientRepresentative_velocityH1_ae (hF j) a b
  have haxis : ∀ᵐ x ∂volume, x ∉ symmetryAxis :=
    measure_eq_zero_iff_ae_notMem.mp volume_symmetryAxis
  filter_upwards [hg, hv, haxis] with x h1 h2 hx
  unfold gradientNorm
  simp only [h1, h2]
  set P : Fin 19 → Fin 3 → Fin 3 → ℝ := fun j a b ↦
    PDE.partialDeriv b (fun y ↦ (F j).cartesianVelocity y a) x
  set c : Fin 19 → ℝ := fun j ↦ ⟪evenCaptureCoordinates j, g⟫
  set W : Fin 3 → Fin 3 → ℝ := fun a b ↦ ∑ j, c j * P j a b
  set S := ∑ a, ∑ b, W a b ^ 2
  set e : Fin 19 → ℝ := fun j ↦ ∑ a, ∑ b, P j a b * W a b
  have hS0 : 0 ≤ S := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSc : S = ∑ j, e j * c j := by
    calc S = ∑ a, ∑ b, ∑ j, c j * P j a b * W a b := by
          simp only [S, sq, W, Finset.sum_mul]
      _ = ∑ a, ∑ j, ∑ b, c j * P j a b * W a b :=
          sum_congr rfl fun a _ ↦ Finset.sum_comm
      _ = ∑ j, ∑ a, ∑ b, c j * P j a b * W a b := Finset.sum_comm
      _ = ∑ j, e j * c j := by
          simp only [e, Finset.sum_mul]
          exact sum_congr rfl fun j _ ↦ sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring
  have hSe : S = ⟪∑ j, e j • evenCaptureCoordinates j, g⟫ := by
    rw [hSc, sum_inner]
    simp only [real_inner_smul_left, c]
  have hb : ‖∑ j, e j • evenCaptureCoordinates j‖ ^ 2 ≤ (γ * √S) ^ 2 := by
    have h := hq e
    rw [← norm_sum_smul_evenCaptureCoordinates_sq] at h
    refine h.trans ((hpt x hx W).trans_eq ?_)
    rw [mul_pow, Real.sq_sqrt hS0]
  have hb' : ‖∑ j, e j • evenCaptureCoordinates j‖ ≤ γ * √S :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hb
  have hcs : S ≤ γ * √S * ‖g‖ :=
    hSe.le.trans ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hb' (norm_nonneg _)))
  rcases (Real.sqrt_nonneg S).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · have hsq : √S * √S = S := Real.mul_self_sqrt hS0
    nlinarith

/-! ### Combinations of decaying fields off the axis -/

namespace DecayingCoefficients

variable {n N₁ L₁ : ℕ}

/-- Off the symmetry axis the Cartesian velocity of a combination of decaying fields of scale
`s` is the combination of their Cartesian velocities. -/
theorem cartesianVelocity_combine_eq (F : Fin n → DecayingCoefficients N₁ L₁) (c : Fin n → ℝ)
    {s : ℝ} (hs : 0 < s) (hF : ∀ j, (F j).scale = s) {y : ℝ^3} (hy : y ∉ symmetryAxis) :
    (combine F c s).cartesianVelocity y = ∑ j, c j • (F j).cartesianVelocity y := by
  refine ext_frame (θ := polarAngle y) (φ := azimuthalAngle y) fun i ↦ ?_
  rw [(combine F c s).inner_frame_cartesianVelocity hs hy i, inner_sum]
  simp only [real_inner_smul_right]
  have hj : ∀ j, ⟪frame (polarAngle y) (azimuthalAngle y) i, (F j).cartesianVelocity y⟫ =
      Real.cos (Real.arctan (‖y‖ / s)) *
        ((F j).velocityTrig i).eval (Real.arctan (‖y‖ / s)) (polarAngle y) := by
    intro j
    rw [(F j).inner_frame_cartesianVelocity (by rw [hF j]; exact hs) hy i, hF j]
  simp only [hj]
  change Real.cos (Real.arctan (‖y‖ / s)) * ((combine F c s).velocityTrig i).eval
    (Real.arctan (‖y‖ / s)) (polarAngle y) = _
  rw [eval_velocityTrig_combine, Finset.mul_sum]
  exact sum_congr rfl fun j _ ↦ by ring

/-- Off the symmetry axis the derivative of the velocity of a combination of decaying fields of
scale `s` is the combination of their derivatives. -/
theorem fderiv_cartesianVelocity_combine (F : Fin n → DecayingCoefficients N₁ L₁) (c : Fin n → ℝ)
    {s : ℝ} (hs : 0 < s) (hF : ∀ j, (F j).scale = s) {x : ℝ^3} (hx : x ∉ symmetryAxis) :
    fderiv ℝ (combine F c s).cartesianVelocity x =
      ∑ j, c j • fderiv ℝ (F j).cartesianVelocity x := by
  have hev : (combine F c s).cartesianVelocity =ᶠ[𝓝 x]
      fun y ↦ ∑ j, c j • (F j).cartesianVelocity y := by
    filter_upwards [isClosed_symmetryAxis.isOpen_compl.mem_nhds hx] with y hy
    exact cartesianVelocity_combine_eq F c hs hF hy
  have hd : ∀ j, DifferentiableAt ℝ (F j).cartesianVelocity x := fun j ↦
    ((F j).contDiffAt_cartesianVelocity (ne_zero_of_notMem_symmetryAxis hx)).differentiableAt
      (by simp)
  rw [hev.fderiv_eq, fderiv_fun_sum (u := univ) (A := fun j y ↦ c j • (F j).cartesianVelocity y)
    fun j _ ↦ (hd j).const_smul (c j)]
  exact sum_congr rfl fun j _ ↦ fderiv_const_smul (hd j) (c j)

end DecayingCoefficients

/-! ### The squared entries in the spherical frame -/

/-- The sum of the squared entries of a linear map of `ℝ³` is the same in the standard basis and
in the spherical frame. -/
theorem sum_sq_apply_single_eq_sum_sq_inner_frame (T : ℝ^3 →L[ℝ] ℝ^3) (θ φ : ℝ) :
    ∑ a : Fin 3, ∑ b : Fin 3, T (EuclideanSpace.single b 1) a ^ 2 =
      ∑ p, ∑ q, ⟪frame θ φ p, T (frame θ φ q)⟫ ^ 2 := by
  have hs : ∀ v : ℝ^3, ∑ a : Fin 3, v a ^ 2 = ‖v‖ ^ 2 := fun v ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
  have hf : ∀ v : ℝ^3, ∑ p, ⟪frame θ φ p, v⟫ ^ 2 = ‖v‖ ^ 2 := fun v ↦ by
    rw [← (frameBasis θ φ).sum_sq_inner_left v]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [frameBasis_apply, real_inner_comm]
  have he : ∀ v : ℝ^3, ∑ b : Fin 3, ⟪v, EuclideanSpace.single b 1⟫ ^ 2 = ‖v‖ ^ 2 := fun v ↦ by
    rw [← hs v]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [EuclideanSpace.inner_single_right]
    simp
  rw [Finset.sum_comm]
  calc ∑ b : Fin 3, ∑ a : Fin 3, T (EuclideanSpace.single b 1) a ^ 2
      = ∑ b : Fin 3, ∑ p, ⟪frame θ φ p, T (EuclideanSpace.single b 1)⟫ ^ 2 :=
        sum_congr rfl fun b _ ↦ by rw [hs, hf]
    _ = ∑ p, ∑ b : Fin 3, ⟪(ContinuousLinearMap.adjoint T) (frame θ φ p),
          EuclideanSpace.single b 1⟫ ^ 2 := by
        rw [Finset.sum_comm]
        refine sum_congr rfl fun p _ ↦ sum_congr rfl fun b _ ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_left]
    _ = ∑ p, ∑ q, ⟪frame θ φ q, (ContinuousLinearMap.adjoint T) (frame θ φ p)⟫ ^ 2 :=
        sum_congr rfl fun p _ ↦ by rw [he, hf]
    _ = ∑ p, ∑ q, ⟪frame θ φ p, T (frame θ φ q)⟫ ^ 2 := by
        refine sum_congr rfl fun p _ ↦ sum_congr rfl fun q _ ↦ ?_
        rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

end NavierStokes.Nonuniqueness.FiniteRank
