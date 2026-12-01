/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Core.Geometry.PositiveInterval
public import NavierStokes.Mean

/-!
# Separated bump corrections on a positive interval

These are the bump families of Lemmas A.1 and A.2 in Appendix A.1. For any number of cells, the
same separated mesh gives smooth, compactly supported corrections. Disjointness makes the square
moments diagonal, which is the quadratic term of Lemma A.2, and distinct power weights make the
linear moment map invertible by Lemma A.1.

The spatial and parameter derivative estimates are shared by the two- and three-bump systems used
in profile repair.

## Main definitions

* `bump`: the bump on one cell of the separated mesh.
* `correction`: the weighted sum of the bumps.
* `momentMatrix`: the linear moment matrix of the bumps.
* `matrixEquiv`: the moment matrix as a linear equivalence.
* `correctionCLM`: the correction as a continuous linear map of the coefficients.

## Main results

* `bumps_disjoint`: bumps on distinct cells have disjoint supports.
* `correction_moment`, `correction_square_moment`: the linear and square moments.
* `momentMatrix_det_ne_zero`: the moment matrix is nonsingular.
* `correction_derivative_bound`: derivative bounds linear in the coefficients.
* `correction_joint_contDiff`: joint smoothness in the coefficients and the point.
* `correction_family_contDiffOn`: smoothness in the parameters.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma A.1; Lemma A.2 and the bump derivative estimate after its proof.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory
open Core (PositiveInterval)
open scoped BigOperators ContDiff Topology

namespace NavierStokes.SeparatedBumps

variable {n : ℕ}

/-- The left end of the `j`-th cell of the separated mesh. -/
@[expose] noncomputable def lower (P : PositiveInterval) (j : Fin n) : ℝ :=
    FiveRowRank.cellLower P.left P.right j
/-- The right end of the `j`-th cell of the separated mesh. -/
@[expose] noncomputable def upper (P : PositiveInterval) (j : Fin n) : ℝ :=
    FiveRowRank.cellUpper P.left P.right j
/-- The smooth bump in the middle half of the `j`-th cell. -/
@[expose] noncomputable def bump (P : PositiveInterval) (j : Fin n) : ℝ → ℝ :=
  LocalizedMomentRepair.bump (lower P j) (upper P j)

/-- Every cell starts to the right of the interval's left end. -/
theorem lower_gt_left (P : PositiveInterval) (j : Fin n) : P.left < lower P j :=
  FiveRowRank.cellLower_gt _ _ P.ordered j

/-- Every cell has positive length. -/
private theorem lower_lt_upper (P : PositiveInterval) (j : Fin n) : lower P j < upper P j :=
  FiveRowRank.cell_lower_lt_upper _ _ P.ordered j

/-- Every cell ends to the left of the interval's right end. -/
theorem upper_lt_right (P : PositiveInterval) (j : Fin n) : upper P j < P.right :=
  FiveRowRank.cellUpper_lt _ _ P.ordered j

/-- Earlier cells end before later cells begin. -/
private theorem intervals_separated (P : PositiveInterval) (i j : Fin n) (hij : i < j) :
    upper P i ≤ lower P j :=
  FiveRowRank.cell_separated _ _ P.ordered i j hij

/-- Each bump is smooth. -/
theorem bump_contDiff (P : PositiveInterval) (j : Fin n) : ContDiff ℝ ∞ (bump P j) :=
  LocalizedMomentRepair.bump_contDiff _ _

/-- Each bump has closed support inside its open cell. -/
private theorem bump_tsupport (P : PositiveInterval) (j : Fin n) :
    tsupport (bump P j) ⊆ Ioo (lower P j) (upper P j) :=
  LocalizedMomentRepair.bump_tsupport_subset_open _ _ (lower_lt_upper P j)

/-- Each bump is supported in the patch. -/
private theorem bump_support_patch (P : PositiveInterval) (j : Fin n) : support (bump P j) ⊆
    Icc P.left P.right :=
  (subset_tsupport _).trans <| (bump_tsupport P j).trans <|
    Ioo_subset_Icc_self.trans (Icc_subset_Icc (lower_gt_left P j).le (upper_lt_right P j).le)

/-- Distinct bumps have disjoint supports. -/
private theorem bumps_disjoint (P : PositiveInterval) (i j : Fin n) (hij : i ≠ j) (x : ℝ) :
    bump P i x * bump P j x = 0 := by
  by_cases hi : bump P i x = 0
  · simp [hi]
  by_cases hj : bump P j x = 0
  · simp [hj]
  have hix := bump_tsupport P i (subset_tsupport _ hi)
  have hjx := bump_tsupport P j (subset_tsupport _ hj)
  rcases lt_or_gt_of_ne hij with h | h
  · linarith [intervals_separated P i j h, hix.2, hjx.1]
  · linarith [intervals_separated P j i h, hjx.2, hix.1]

/-- The correction with coefficient vector `c`. -/
@[expose] noncomputable def correction (P : PositiveInterval) (c : Fin n → ℝ) (x : ℝ) : ℝ := ∑ j,
    c j * bump P j x

/-- The correction is smooth. -/
theorem correction_contDiff (P : PositiveInterval) (c : Fin n → ℝ) : ContDiff ℝ ∞
    (correction P c) :=
  ContDiff.sum (fun j _ ↦ contDiff_const.mul (bump_contDiff P j))

/-- The correction is jointly smooth in the coefficient vector and the point. -/
theorem correction_joint_contDiff (P : PositiveInterval) :
    ContDiff ℝ ∞ (fun z : (Fin n → ℝ) × ℝ ↦ correction P z.1 z.2) := by
  apply ContDiff.sum
  intro j _
  exact ((contDiff_apply ℝ (fun _ ↦ ℝ) j).comp contDiff_fst).mul
    ((bump_contDiff P j).comp contDiff_snd)

/-- The correction is supported in the patch. -/
theorem correction_support (P : PositiveInterval) (c : Fin n → ℝ) :
    support (correction P c) ⊆ Icc P.left P.right :=
  (Finset.support_sum _ _).trans <| iUnion₂_subset fun j _ ↦
    (support_mul_subset_right _ _).trans (bump_support_patch P j)

/-- The closed support of the correction lies in the open patch. -/
theorem correction_tsupport (P : PositiveInterval) (c : Fin n → ℝ) :
    tsupport (correction P c) ⊆ Ioo P.left P.right := by
  have hs : support (correction P c) ⊆ LocalizedMomentRepair.repairRegion
      (lower (n := n) P) (upper P) :=
    (Finset.support_sum _ _).trans <| iUnion₂_subset fun j _ ↦ (support_mul_subset_right _ _).trans
      fun _ hx ↦ mem_iUnion.mpr ⟨j, LocalizedMomentRepair.bump_support_subset _ _
          (lower_lt_upper P j) hx⟩
  have ht := closure_minimal hs
      (LocalizedMomentRepair.repairRegion_isCompact (lower (n := n) P) (upper P)).isClosed
  intro x hx
  have hm := LocalizedMomentRepair.repairRegion_subset_open (lower (n := n) P) (upper P)
      (lower_lt_upper P) (ht hx)
  obtain ⟨j, hj⟩ := mem_iUnion.mp hm
  exact ⟨(lower_gt_left P j).trans hj.1, hj.2.trans (upper_lt_right P j)⟩

/-- A power weight times a continuous function supported in the patch is integrable. -/
theorem weighted_integrable (P : PositiveInterval) (s : ℝ) (g : ℝ → ℝ)
    (hg : Continuous g) (hs : support g ⊆ Icc P.left P.right) :
    Integrable (fun x ↦ x ^ s * g x) := by
  apply (integrableOn_iff_integrable_of_support_subset ((support_mul_subset_right _ _).trans hs)).mp
  apply ContinuousOn.integrableOn_Icc
  apply ContinuousOn.mul _ hg.continuousOn
  apply continuousOn_id.rpow_const
  intro x hx
  exact Or.inl (ne_of_gt (P.left_pos.trans_le hx.1))

/-- The square of the correction is the sum of the squared bumps, by disjointness. -/
private theorem correction_square (P : PositiveInterval) (c : Fin n → ℝ) (x : ℝ) :
    (correction P c x) ^ 2 = ∑ j, (c j) ^ 2 * (bump P j x) ^ 2 := by
  change (∑ j, c j * bump P j x) ^ 2 = _
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · ring
  · intro j _ hji
    calc
      _ = (c i * c j) * (bump P i x * bump P j x) := by ring
      _ = 0 := by rw [bumps_disjoint P i j hji.symm x, mul_zero]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

/-- The power moment of the `j`-th bump. -/
noncomputable def bumpMoment (P : PositiveInterval) (s : ℝ) (j : Fin n) : ℝ := ∫ x,
    x ^ s * bump P j x
/-- The power moment of the square of the `j`-th bump. -/
noncomputable def squareMoment (P : PositiveInterval) (s : ℝ) (j : Fin n) : ℝ := ∫ x, x ^ s *
    (bump P j x) ^ 2

/-- Power moments of the correction are integrable. -/
theorem weighted_correction_integrable (P : PositiveInterval) (s : ℝ) (c : Fin n → ℝ) :
    Integrable (fun x ↦ x ^ s * correction P c x) :=
  weighted_integrable P s _ (correction_contDiff P c).continuous (correction_support P c)

/-- Power moments of the squared correction are integrable. -/
theorem weighted_square_integrable (P : PositiveInterval) (s : ℝ) (c : Fin n → ℝ) :
    Integrable (fun x ↦ x ^ s * (correction P c x) ^ 2) := by
  exact weighted_integrable P s _ ((correction_contDiff P c).continuous.pow 2)
    fun x hx ↦ correction_support P c (by simpa using hx)

/-- The moment of the correction is linear in the coefficients. -/
theorem correction_moment (P : PositiveInterval) (s : ℝ) (c : Fin n → ℝ) :
    (∫ x, x ^ s * correction P c x) = ∑ j, c j * bumpMoment P s j := by
  have hf : (fun x ↦ x ^ s * correction P c x) =
      fun x ↦ ∑ j, c j * (x ^ s * bump P j x) := by
    funext x
    simp only [correction, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hf, MeasureTheory.integral_finsetSum]
  · simp only [integral_const_mul, bumpMoment]
  · intro j _
    exact (weighted_integrable P s _ (bump_contDiff P j).continuous
        (bump_support_patch P j)).const_mul _

/-- The moment of the squared correction is diagonal in the coefficients. -/
theorem correction_square_moment (P : PositiveInterval) (s : ℝ) (c : Fin n → ℝ) :
    (∫ x, x ^ s * (correction P c x) ^ 2) = ∑ j, (c j) ^ 2 * squareMoment P s j := by
  have hf : (fun x ↦ x ^ s * (correction P c x) ^ 2) =
      fun x ↦ ∑ j, (c j) ^ 2 * (x ^ s * (bump P j x) ^ 2) := by
    funext x
    rw [correction_square, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hf, MeasureTheory.integral_finsetSum]
  · simp only [integral_const_mul, squareMoment]
  · exact fun j _ ↦ (weighted_integrable P s _ ((bump_contDiff P j).continuous.pow 2)
      fun x hx ↦ bump_support_patch P j (by simpa using hx)).const_mul _

/-- The generalized-power moment matrix of the bumps. -/
noncomputable def momentMatrix (P : PositiveInterval) (a : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  LocalizedMomentRepair.matrix a (lower P) (upper P)

/-- For distinct exponents the moment matrix is invertible (Lemma A.1). -/
theorem momentMatrix_det_ne_zero (P : PositiveInterval) (a : Fin n → ℝ) (ha : Injective a) :
    (momentMatrix P a).det ≠ 0 :=
  LocalizedMomentRepair.matrix_det_ne_zero a _ _ ha
    (fun j ↦ P.left_pos.trans (lower_gt_left P j)) (lower_lt_upper P) (intervals_separated P)

/-- The moment matrix as a linear isomorphism. -/
@[expose] noncomputable def matrixEquiv (P : PositiveInterval) (a : Fin n → ℝ) (ha : Injective a) :
    (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := (momentMatrix P a).mulVec
      invFun := (momentMatrix P a)⁻¹.mulVec
      map_add' := Matrix.mulVec_add _
      map_smul' := fun r c ↦ Matrix.mulVec_smul _ r c
      left_inv := fun c ↦ by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
          (isUnit_iff_ne_zero.mpr (momentMatrix_det_ne_zero P a ha)), Matrix.one_mulVec]
      right_inv := fun c ↦ by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
          (isUnit_iff_ne_zero.mpr (momentMatrix_det_ne_zero P a ha)), Matrix.one_mulVec] }

/-- The isomorphism sends coefficients to the moments of the correction. -/
theorem matrixEquiv_apply (P : PositiveInterval) (a : Fin n → ℝ) (ha : Injective a) (c : Fin n → ℝ)
    (i : Fin n) :
    matrixEquiv P a ha c i = ∫ x, x ^ a i * correction P c x := by
  rw [correction_moment]
  change ∑ j, (momentMatrix P a) i j * c j = _
  apply Finset.sum_congr rfl
  intro j _
  change bumpMoment P (a i) j * c j = _
  ring

/-- Derivatives of the correction are the same combination of bump derivatives. -/
theorem correction_iteratedDeriv (P : PositiveInterval) (c : Fin n → ℝ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (correction P c) x = ∑ j, c j * iteratedDeriv k (bump P j) x := by
  change iteratedDeriv k (fun y ↦ ∑ j, c j * bump P j y) x = _
  rw [LocalizedMomentRepair.iteratedDeriv_finite_sum Finset.univ
    (fun j x ↦ c j * bump P j x) (fun j ↦ contDiff_const.mul (bump_contDiff P j)) k x]
  apply Finset.sum_congr rfl
  intro j _
  exact iteratedDeriv_const_mul (c j) ((bump_contDiff P j).of_le
    (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))).contDiffAt

/-- Each derivative of the correction is bounded linearly by the coefficients. -/
theorem correction_derivative_bound (P : PositiveInterval) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c : Fin n → ℝ) (x : ℝ), |iteratedDeriv k (correction P c) x| ≤ C * ‖c‖ := by
  have hb : ∀ j : Fin n, ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |iteratedDeriv k (bump P j) x| ≤ C := fun j ↦
    LocalizedMomentRepair.smooth_compact_derivative_bound _ (bump_contDiff P j)
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc (bump_support_patch P j)) k
  choose C hC hbound using hb
  refine ⟨∑ j, C j, Finset.sum_nonneg (fun j _ ↦ hC j), fun c x ↦ ?_⟩
  rw [correction_iteratedDeriv]
  calc
    _ ≤ ∑ j, |c j * iteratedDeriv k (bump P j) x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, ‖c‖ * C j := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      apply mul_le_mul _ (hbound j x) (abs_nonneg _) (norm_nonneg _)
      simpa only [Real.norm_eq_abs] using norm_le_pi_norm c j
    _ = _ := by rw [← Finset.mul_sum, mul_comm]

/-- Evaluation of the finite bump combination is a bounded linear map. -/
@[expose] noncomputable def correctionCLM (P : PositiveInterval) (x : ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c ↦ correction P c x
      map_add' := fun c d ↦ by
        simp only [correction, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by
        simp only [correction, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum,
          RingHom.id_apply] }

/-- A smooth family of coefficients gives a jointly smooth family of corrections. -/
theorem correction_family_contDiffOn (P : PositiveInterval) {S : Set ℝ} {c : ℝ → Fin n → ℝ}
    (hc : ContDiffOn ℝ ∞ c S) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ ↦ correction P (c z.1) z.2) (S ×ˢ univ) :=
  (correction_joint_contDiff P).comp_contDiffOn
    ((hc.comp contDiffOn_fst fun _ ↦ And.left).prodMk contDiffOn_snd)

end NavierStokes.SeparatedBumps
