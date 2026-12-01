/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Operator.FiniteRankDeterminant

/-!
# Locating the kernel of the finite-rank determinant criterion

The finite-rank determinant criterion `PDE.Analysis.Operator.exists_kernel_of_det_neg` finds a
nonzero kernel vector of `L⋆ + μ J` for some `μ ∈ (0, c_F)`: the determinant
`D(μ) = det (1 - ℓ A_μ⁻¹ ℓ†)`, `A_μ = L⋆ + ℓ† ℓ + μ J`, is negative at `μ = 0` and positive beyond
`c_F`. Here the sign of `D` is read at any shift `c ≥ 0`. The operator `L + c J` keeps the capture
estimate of `L`, because `J` is positive, and `L⋆ + c J = (L + c J) + C`. So a reconstruction `Φ`
for `L + c J`, with residual `‖(L + c J) Φ ℓ - ℓ† ℓ‖ ≤ δ`, amplification `‖1 + Φ ℓ‖ ≤ t` and
margin `1 - θ - δ - ε t > 0`, gives `D(c) det (1 + ℓ Φ) > 0`
(`det_one_sub_compressionMatrix_mul_det_pos`): the homotopy of the criterion, run at the shift.

With two such reconstructions at shifts `0 ≤ a ≤ b` whose determinants `det (1 + Λ)` have opposite
signs, `D` changes sign on `[a, b]`, and since it is continuous in the shift its zero is a nonzero
kernel vector of `L⋆ + μ J` with `a < μ < b` (`exists_kernel_mem_Ioo_of_det_mul_neg`). The
theorem gives at least one such `μ`; it says nothing about how many there are, or which endpoint
carries which sign.
-/

@[expose] public noncomputable section

namespace PDE.Analysis.Operator

open Set
open scoped Matrix RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

set_option linter.missingDocs true

section Sign

variable {D : Submodule ℝ E}

/-- A bounded form `C` with `‖C‖ ≤ ε` takes values at least `-ε ‖x‖²` on the diagonal. -/
theorem neg_mul_sq_le_apply_self (C : E →L[ℝ] StrongDual ℝ E) {ε : ℝ} (hCnorm : ‖C‖ ≤ ε)
    (x : E) : -(ε * ‖x‖ ^ 2) ≤ C x x := by
  have h1 := C.le_opNorm₂ x x
  rw [Real.norm_eq_abs] at h1
  have h2 : ‖C‖ * ‖x‖ * ‖x‖ ≤ ε * ‖x‖ ^ 2 := by
    rw [mul_assoc, ← pow_two]
    exact mul_le_mul_of_nonneg_right hCnorm (sq_nonneg _)
  linarith [neg_abs_le (C x x)]

/-- **The sign of the compression determinant at a shift.** Let `L + ℓ† ℓ` be coercive on `D` with
constant `1 - θ`, `L⋆ = L + C` with `‖C‖ ≤ ε`, `J` positive and `c ≥ 0`. If `S` inverts
`L⋆ + ℓ† ℓ + c J` on `D` and the reconstruction `Φ` satisfies
`‖(L + c J) Φ ℓ - ℓ† ℓ‖ ≤ δ`, `‖1 + Φ ℓ‖ ≤ t` with `1 - θ - ε > 0` and `1 - θ - δ - ε t > 0`, then
`det (1 - ℓ S ℓ†)` has the sign of `det (1 + Λ)`, `Λ = ℓ Φ`. -/
theorem det_one_sub_compressionMatrix_mul_det_pos (L Lstar : D →ₗ[ℝ] StrongDual ℝ E)
    (J : E →L[ℝ] StrongDual ℝ E) (ℓ : E →L[ℝ] EuclideanSpace ℝ (Fin m))
    (Φ : EuclideanSpace ℝ (Fin m) →L[ℝ] E) (hΦ : ∀ q, Φ q ∈ D) {θ δ ε t c : ℝ} (hc : 0 ≤ c)
    (hcapture : ∀ h : D, (1 - θ) * ‖(h : E)‖ ^ 2 ≤ L h h + ‖ℓ h‖ ^ 2)
    (hres : ∀ h, ‖L ⟨Φ (ℓ h), hΦ (ℓ h)⟩ + c • J (Φ (ℓ h)) - coordTranspose ℓ (ℓ h)‖ ≤ δ * ‖h‖)
    (htG : ∀ h, ‖h + Φ (ℓ h)‖ ≤ t * ‖h‖)
    (C : E →L[ℝ] StrongDual ℝ E) (hC : ∀ h : D, Lstar h = L h + C h) (hCnorm : ‖C‖ ≤ ε)
    (hJ : ∀ h, 0 ≤ J h h) (hκ : 0 < 1 - θ - ε) (hβ : 0 < 1 - θ - δ - ε * t)
    (S : StrongDual ℝ E →L[ℝ] E) (hSmem : ∀ f, S f ∈ D)
    (hS : ∀ f, Lstar ⟨S f, hSmem f⟩ + coordTranspose ℓ (ℓ (S f)) + c • J (S f) = f)
    {Λ : Matrix (Fin m) (Fin m) ℝ} (hΛ : ∀ i j, Λ i j = ℓ (Φ (EuclideanSpace.single j 1)) i) :
    0 < (1 - compressionMatrix ℓ S).det * (1 + Λ).det := by
  set Lc : D →ₗ[ℝ] StrongDual ℝ E := L + (c • J).toLinearMap ∘ₗ D.subtype with hLcdef
  set Lsc : D →ₗ[ℝ] StrongDual ℝ E := Lstar + (c • J).toLinearMap ∘ₗ D.subtype with hLscdef
  have hLc : ∀ h : D, Lc h = L h + c • J h := fun h ↦ by simp [hLcdef]
  have hLsc : ∀ h : D, Lsc h = Lstar h + c • J h := fun h ↦ by simp [hLscdef]
  have hcap : ∀ h : D, (1 - θ) * ‖(h : E)‖ ^ 2 ≤ Lc h h + ‖ℓ h‖ ^ 2 := fun h ↦ by
    rw [hLc, add_apply, smul_apply, smul_eq_mul]
    nlinarith [hcapture h, mul_nonneg hc (hJ h)]
  have hres' : ∀ h, ‖Lc ⟨Φ (ℓ h), hΦ (ℓ h)⟩ - coordTranspose ℓ (ℓ h)‖ ≤ δ * ‖h‖ := fun h ↦ by
    rw [hLc]
    exact hres h
  have hC' : ∀ h : D, Lsc h = Lc h + C h := fun h ↦ by
    rw [hLsc, hLc, hC]
    abel
  have hT := coercive_comp_reconstruction Lc Lsc ℓ Φ hΦ hcap hres' htG C hC' hCnorm
  have hA : ∀ x : D, (1 - θ - ε) * ‖(x : E)‖ ^ 2 ≤ (Lsc x + coordTranspose ℓ (ℓ x)) x := by
    intro x
    rw [add_apply, coordTranspose_apply_self, hC', add_apply]
    have := hcap x
    have := neg_mul_sq_le_apply_self C hCnorm x
    linarith
  have hS' : ∀ f, Lsc ⟨S f, hSmem f⟩ + coordTranspose ℓ (ℓ (S f)) = f := fun f ↦
    calc Lsc ⟨S f, hSmem f⟩ + coordTranspose ℓ (ℓ (S f)) =
          Lstar ⟨S f, hSmem f⟩ + coordTranspose ℓ (ℓ (S f)) + c • J (S f) := by
          rw [hLsc]
          abel
      _ = f := hS f
  have hpos := det_mul_pos_of_coercive_homotopy Lsc ℓ Φ hΦ S hSmem hS' hκ hβ hA hT hΛ
  rwa [Matrix.det_mul] at hpos

end Sign

section Bracket

/-- **The finite-rank determinant criterion on an interval.** Let `L` and `L⋆ = L + C` with
`‖C‖ ≤ ε` act from a subspace `D` into the dual space, with `L + ℓ† ℓ` coercive on `D` with
constant `1 - θ`, `1 - θ - ε > 0`, `J` a positive form and `L + ℓ† ℓ + μ J` onto for every `μ ≥ 0`.
Let `0 ≤ a ≤ b` and let `Φa`, `Φb` be reconstructions for `L + a J` and `L + b J` with residuals
`δa`, `δb`, amplifications `ta`, `tb` and margins `1 - θ - δ - ε t > 0`. If the determinants
`det (1 + ℓ Φa)` and `det (1 + ℓ Φb)` have opposite signs, then `L⋆ + μ J` has a nonzero kernel
vector in `D` for some `μ` with `a < μ < b`. -/
theorem exists_kernel_mem_Ioo_of_det_mul_neg (D : Submodule ℝ E)
    (L Lstar : D →ₗ[ℝ] StrongDual ℝ E) (J : E →L[ℝ] StrongDual ℝ E)
    (ℓ : E →L[ℝ] EuclideanSpace ℝ (Fin m)) {θ ε : ℝ}
    (hcapture : ∀ h : D, (1 - θ) * ‖(h : E)‖ ^ 2 ≤ L h h + ‖ℓ h‖ ^ 2)
    (C : E →L[ℝ] StrongDual ℝ E) (hC : ∀ h : D, Lstar h = L h + C h) (hCnorm : ‖C‖ ≤ ε)
    (hJ : ∀ h, 0 ≤ J h h)
    (hsolveL : ∀ μ : ℝ, 0 ≤ μ → ∀ f, ∃ h : D, L h + coordTranspose ℓ (ℓ h) + μ • J h = f)
    (hκ : 0 < 1 - θ - ε) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (Φa Φb : EuclideanSpace ℝ (Fin m) →L[ℝ] E) (hΦa : ∀ q, Φa q ∈ D) (hΦb : ∀ q, Φb q ∈ D)
    {δa δb ta tb : ℝ}
    (hresa : ∀ h, ‖L ⟨Φa (ℓ h), hΦa (ℓ h)⟩ + a • J (Φa (ℓ h)) - coordTranspose ℓ (ℓ h)‖ ≤
      δa * ‖h‖)
    (hresb : ∀ h, ‖L ⟨Φb (ℓ h), hΦb (ℓ h)⟩ + b • J (Φb (ℓ h)) - coordTranspose ℓ (ℓ h)‖ ≤
      δb * ‖h‖)
    (htGa : ∀ h, ‖h + Φa (ℓ h)‖ ≤ ta * ‖h‖) (htGb : ∀ h, ‖h + Φb (ℓ h)‖ ≤ tb * ‖h‖)
    (hβa : 0 < 1 - θ - δa - ε * ta) (hβb : 0 < 1 - θ - δb - ε * tb)
    {Λa Λb : Matrix (Fin m) (Fin m) ℝ}
    (hΛa : ∀ i j, Λa i j = ℓ (Φa (EuclideanSpace.single j 1)) i)
    (hΛb : ∀ i j, Λb i j = ℓ (Φb (EuclideanSpace.single j 1)) i)
    (hdet : (1 + Λa).det * (1 + Λb).det < 0) :
    ∃ μ ∈ Ioo a b, ∃ h : D, (h : E) ≠ 0 ∧ Lstar h + μ • J h = 0 := by
  classical
  have hε : 0 ≤ ε := (norm_nonneg C).trans hCnorm
  set κ := 1 - θ - ε with hκdef
  set A := shiftedOperator Lstar ℓ J with hAdef
  have hcaptureStar : ∀ x : D, κ * ‖(x : E)‖ ^ 2 ≤ Lstar x x + ‖ℓ x‖ ^ 2 := by
    intro x
    rw [hC, add_apply]
    have := hcapture x
    have := neg_mul_sq_le_apply_self C hCnorm x
    linarith
  have hAcoer : ∀ μ, 0 ≤ μ → ∀ x : D, κ * ‖(x : E)‖ ^ 2 ≤ A μ x x := fun μ hμ ↦
    coercive_shiftedOperator Lstar ℓ J hμ hcaptureStar hJ
  have hAsurj : ∀ μ, 0 ≤ μ → Function.Surjective (A μ) := fun μ hμ ↦
    surjective_shiftedOperator_of_perturbation L Lstar ℓ J (by linarith) hμ hcapture hJ
      (fun f ↦ by
        obtain ⟨h, hh⟩ := hsolveL μ hμ f
        exact ⟨h, by rw [shiftedOperator_apply]; exact hh⟩) C hC (by linarith)
  -- The solution operators, extended to negative parameters by their value at zero.
  let S : ℝ → StrongDual ℝ E →L[ℝ] E := fun μ ↦
    coerciveInverse (A (max μ 0)) hκ (hAcoer _ (le_max_right μ 0)) (hAsurj _ (le_max_right μ 0))
  have hSmem : ∀ μ f, S μ f ∈ D := fun μ f ↦ coerciveInverse_mem _ _ _ _ f
  have hSeq : ∀ μ f, A (max μ 0) ⟨S μ f, hSmem μ f⟩ = f := fun μ f ↦
    apply_coerciveInverse _ _ _ _ f
  have hSeq' : ∀ μ, 0 ≤ μ → ∀ f, A μ ⟨S μ f, hSmem μ f⟩ = f := fun μ hμ f ↦ by
    simpa only [max_eq_left hμ] using hSeq μ f
  have hSnorm : ∀ μ f, ‖S μ f‖ ≤ κ⁻¹ * ‖f‖ := fun μ f ↦
    (ContinuousLinearMap.le_opNorm _ f).trans
      (mul_le_mul_of_nonneg_right (norm_coerciveInverse_le _ _ _ _) (norm_nonneg f))
  -- The resolvent estimate: the solutions depend Lipschitz continuously on the parameter.
  have hSlip : ∀ μ ν f, ‖S μ f - S ν f‖ ≤ κ⁻¹ * (‖J‖ * (κ⁻¹ * ‖f‖)) * |μ - ν| := by
    intro μ ν f
    set x : D := ⟨S μ f, hSmem μ f⟩
    set y : D := ⟨S ν f, hSmem ν f⟩
    have hy := hSeq ν f
    have hdiff : A (max μ 0) (x - y) = (max ν 0 - max μ 0) • J y := by
      rw [map_sub, hSeq μ f, hAdef, shiftedOperator_apply]
      rw [hAdef, shiftedOperator_apply] at hy
      rw [← hy]
      module
    have hb := norm_le_inv_mul_of_coercive (A (max μ 0)) hκ (hAcoer _ (le_max_right μ 0))
      (x - y)
    rw [hdiff, norm_smul, Real.norm_eq_abs] at hb
    have hJy : ‖J y‖ ≤ ‖J‖ * (κ⁻¹ * ‖f‖) :=
      (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hSnorm ν f) (norm_nonneg J))
    have hmax : |max ν 0 - max μ 0| ≤ |μ - ν| := by
      rw [abs_sub_comm]
      exact abs_max_sub_max_le_abs μ ν 0
    calc ‖S μ f - S ν f‖ = ‖((x - y : D) : E)‖ := rfl
      _ ≤ κ⁻¹ * (|max ν 0 - max μ 0| * ‖J y‖) := hb
      _ ≤ κ⁻¹ * (|μ - ν| * (‖J‖ * (κ⁻¹ * ‖f‖))) := by
        gcongr
      _ = κ⁻¹ * (‖J‖ * (κ⁻¹ * ‖f‖)) * |μ - ν| := by ring
  have hScont : ∀ f, Continuous fun μ ↦ S μ f := fun f ↦
    (LipschitzWith.of_dist_le' fun μ ν ↦ by
      rw [dist_eq_norm, Real.dist_eq]
      exact hSlip μ ν f).continuous
  have hMcont : Continuous fun μ ↦ compressionMatrix ℓ (S μ) := continuous_matrix fun i j ↦
    ((EuclideanSpace.proj i).comp ℓ).continuous.comp (hScont _)
  have hDcont : Continuous fun μ ↦ (1 - compressionMatrix ℓ (S μ)).det :=
    (continuous_const.sub hMcont).matrix_det
  -- The signs at the two shifts.
  have hb0 : 0 ≤ b := ha.trans hab
  have hsign : ∀ c, 0 ≤ c → ∀ (Φ : EuclideanSpace ℝ (Fin m) →L[ℝ] E) (hΦ : ∀ q, Φ q ∈ D)
      {δ t : ℝ} {Λ : Matrix (Fin m) (Fin m) ℝ},
      (∀ h, ‖L ⟨Φ (ℓ h), hΦ (ℓ h)⟩ + c • J (Φ (ℓ h)) - coordTranspose ℓ (ℓ h)‖ ≤ δ * ‖h‖) →
      (∀ h, ‖h + Φ (ℓ h)‖ ≤ t * ‖h‖) → 0 < 1 - θ - δ - ε * t →
      (∀ i j, Λ i j = ℓ (Φ (EuclideanSpace.single j 1)) i) →
      0 < (1 - compressionMatrix ℓ (S c)).det * (1 + Λ).det := by
    intro c hc Φ hΦ δ t Λ hres htG hβ hΛ
    refine det_one_sub_compressionMatrix_mul_det_pos L Lstar J ℓ Φ hΦ hc hcapture hres htG C hC
      hCnorm hJ hκ hβ (S c) (hSmem c) (fun f ↦ ?_) hΛ
    have h := hSeq' c hc f
    rw [hAdef, shiftedOperator_apply] at h
    exact h
  have hDa := hsign a ha Φa hΦa hresa htGa hβa hΛa
  have hDb := hsign b hb0 Φb hΦb hresb htGb hβb hΛb
  set Da := (1 - compressionMatrix ℓ (S a)).det with hDadef
  set Db := (1 - compressionMatrix ℓ (S b)).det with hDbdef
  have hprod : Da * Db < 0 := by
    have h1 : 0 < (Da * (1 + Λa).det) * (Db * (1 + Λb).det) := mul_pos hDa hDb
    have h2 : (Da * (1 + Λa).det) * (Db * (1 + Λb).det) =
        (Da * Db) * ((1 + Λa).det * (1 + Λb).det) := by
      ring
    rw [h2] at h1
    by_contra hge
    push Not at hge
    have := mul_nonpos_of_nonneg_of_nonpos hge hdet.le
    linarith
  -- The intermediate value theorem gives a zero strictly inside.
  obtain ⟨μs, hμs, hDμs⟩ : ∃ μs ∈ Icc a b, (1 - compressionMatrix ℓ (S μs)).det = 0 := by
    have hDa0 : Da ≠ 0 := by
      rintro h
      rw [h, zero_mul] at hprod
      exact lt_irrefl _ hprod
    rcases lt_or_gt_of_ne hDa0 with hneg | hpos
    · have hDbpos : 0 < Db := by
        by_contra hle
        push Not at hle
        nlinarith
      exact intermediate_value_Icc hab hDcont.continuousOn ⟨hneg.le, hDbpos.le⟩
    · have hDbneg : Db < 0 := by
        by_contra hle
        push Not at hle
        nlinarith
      exact intermediate_value_Icc' hab hDcont.continuousOn ⟨hDbneg.le, hpos.le⟩
  have hμa : a ≠ μs := by
    rintro rfl
    rw [← hDadef] at hDμs
    rw [hDμs, zero_mul] at hprod
    exact lt_irrefl _ hprod
  have hμb : μs ≠ b := by
    rintro rfl
    rw [← hDbdef] at hDμs
    rw [hDμs, mul_zero] at hprod
    exact lt_irrefl _ hprod
  have hμspos : 0 ≤ μs := ha.trans hμs.1
  obtain ⟨x, hx0, hx⟩ := exists_ne_zero_of_det_one_sub_compressionMatrix_eq_zero ℓ (S μs)
    (hSmem μs) (Lstar + (μs • J).toLinearMap ∘ₗ D.subtype)
    (fun f ↦ by
      convert hSeq' μs hμspos f using 1
      rw [hAdef, shiftedOperator_apply]
      simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.subtype_apply,
        ContinuousLinearMap.coe_coe, smul_apply]
      abel) hDμs
  have hx' : Lstar x + μs • J x = 0 := by simpa using hx
  exact ⟨μs, ⟨lt_of_le_of_ne hμs.1 hμa, lt_of_le_of_ne hμs.2 hμb⟩, x, hx0, hx'⟩

end Bracket

end PDE.Analysis.Operator
