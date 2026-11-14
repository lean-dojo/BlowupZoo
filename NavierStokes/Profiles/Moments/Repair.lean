/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Analysis.Smooth.Cutoffs
public import NavierStokes.Analysis.Moments.PowerMomentMatrix
public import NavierStokes.Analysis.Moments.Repair

/-!
# Constructed smooth moment repairs

We construct the moment correction of Lemma A.2 in the linear case `Q = 0`. The correction
profiles are explicit affine rescalings of the constructed smooth cutoff, and their supports lie
strictly inside the supplied positive intervals. The generalized-power determinant result of
Lemma A.1 makes the moment matrix invertible, which gives an exact finite-moment repair by a
compactly supported smooth function.

The repair is linear in the moment debt, and each of its derivatives is bounded uniformly by the
size of the debt.

## Main definitions

* `bump`: the smooth bump in the middle half of one interval.
* `repairRegion`: the fixed compact set carrying every repair.
* `matrix`: the moment matrix of the bumps.
* `repair`: the smooth correction with prescribed moments.
* `repairLinearMap`: the repair as a linear map of the debt.

## Main results

* `matrix_det_ne_zero`: the moment matrix is nonsingular.
* `repair_exact`: the repair has exactly the prescribed moments.
* `repair_tsupport_subset_open`: the repair is supported inside the open intervals.
* `smooth_compact_derivative_bound`: every derivative of a smooth compactly supported function is
  bounded.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma A.1; Lemma A.2 in the linear case `Q = 0`.
-/

public section

noncomputable section

open scoped BigOperators ContDiff
open Set Function MeasureTheory

namespace NavierStokes.LocalizedMomentRepair

/-- The lower end of the middle half of `(l, u)`. -/
@[expose] def innerLower (l u : ℝ) : ℝ := (3 * l + u) / 4
/-- The upper end of the middle half of `(l, u)`. -/
@[expose] def innerUpper (l u : ℝ) : ℝ := (l + 3 * u) / 4

/-- A concrete smooth bump in the middle half of `(l,u)`. -/
@[expose] def bump (l u : ℝ) (t : ℝ) : ℝ :=
  SmoothCutoffs.cutoff ((t - (l + u) / 2) / ((u - l) / 4))

/-- The bump is smooth. -/
theorem bump_contDiff (l u : ℝ) : ContDiff ℝ ∞ (bump l u) :=
  SmoothCutoffs.cutoff_contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

/-- The bump is nonnegative. -/
theorem bump_nonneg (l u t : ℝ) : 0 ≤ bump l u t :=
  (SmoothCutoffs.cutoff_mem_Icc _).1

/-- The bump is at most one. -/
theorem bump_le_one (l u t : ℝ) : bump l u t ≤ 1 :=
  (SmoothCutoffs.cutoff_mem_Icc _).2

/-- The bump equals one at the midpoint. -/
theorem bump_at_center (l u : ℝ) : bump l u ((l + u) / 2) = 1 := by
  apply SmoothCutoffs.cutoff_one_of_abs_le
  simp

/-- The bump is supported in the middle half of `(l, u)`. -/
theorem bump_support_subset (l u : ℝ) (hlu : l < u) :
    support (bump l u) ⊆ Icc (innerLower l u) (innerUpper l u) := by
  intro t ht
  have hs : (t - (l + u) / 2) / ((u - l) / 4) ∈ Ioo (-1 : ℝ) 1 := by
    rw [← SmoothCutoffs.cutoff_support]
    exact ht
  have hr : 0 < (u - l) / 4 := by linarith
  have hlo := (lt_div_iff₀ hr).mp hs.1
  have hup := (div_lt_iff₀ hr).mp hs.2
  constructor <;> dsimp [innerLower, innerUpper] <;> linarith

/-- The bump has compact support. -/
theorem bump_hasCompactSupport (l u : ℝ) (hlu : l < u) :
    HasCompactSupport (bump l u) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc (bump_support_subset l u hlu)

/-- The middle half of `(l, u)` lies in the open interval. -/
private theorem innerInterval_subset_open (l u : ℝ) (hlu : l < u) :
    Icc (innerLower l u) (innerUpper l u) ⊆ Ioo l u := by
  intro t ht
  dsimp [innerLower, innerUpper] at ht
  constructor <;> linarith [ht.1, ht.2]

/-- The closed support of the bump lies in the open interval `(l, u)`. -/
theorem bump_tsupport_subset_open (l u : ℝ) (hlu : l < u) :
    tsupport (bump l u) ⊆ Ioo l u :=
  (closure_minimal (bump_support_subset l u hlu) isClosed_Icc).trans
    (innerInterval_subset_open l u hlu)

section Family

variable {n : ℕ}

/-- The union of the inner closed intervals, a compact set independent of the moment debt. -/
@[expose] def repairRegion (l u : Fin n → ℝ) : Set ℝ :=
  ⋃ j, Icc (innerLower (l j) (u j)) (innerUpper (l j) (u j))

/-- The repair region is compact. -/
theorem repairRegion_isCompact (l u : Fin n → ℝ) : IsCompact (repairRegion l u) :=
  isCompact_iUnion fun _ ↦ isCompact_Icc

/-- The repair region lies in the union of the open intervals. -/
theorem repairRegion_subset_open (l u : Fin n → ℝ) (hlu : ∀ j, l j < u j) :
    repairRegion l u ⊆ ⋃ j, Ioo (l j) (u j) :=
  iUnion_mono fun j ↦ innerInterval_subset_open _ _ (hlu j)

/-- The generalized-power moment matrix of the constructed profiles. -/
@[expose] def matrix (a l u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  PowerMomentMatrix.bumpMomentMatrix a (fun j ↦ bump (l j) (u j))

/-- For distinct exponents and separated positive intervals, the moment matrix is invertible (Lemma
A.1). -/
theorem matrix_det_ne_zero (a l u : Fin n → ℝ) (ha : Injective a)
    (hl : ∀ j, 0 < l j) (hlu : ∀ j, l j < u j)
    (hsep : ∀ i j, i < j → u i ≤ l j) : (matrix a l u).det ≠ 0 := by
  apply PowerMomentMatrix.bumpMomentMatrix_det_ne_zero a
    (fun j ↦ innerLower (l j) (u j)) (fun j ↦ innerUpper (l j) (u j))
    (fun j ↦ bump (l j) (u j)) ha
  · intro j
    dsimp [innerLower]
    linarith [hl j, hlu j]
  · intro i j hij
    dsimp [innerLower, innerUpper]
    linarith [hlu i, hlu j, hsep i j hij]
  · intro j
    exact (bump_contDiff _ _).continuous
  · exact fun j t ↦ bump_nonneg _ _ t
  · intro j
    exact ⟨(l j + u j) / 2, by rw [bump_at_center]; norm_num⟩
  · exact fun j ↦ bump_support_subset _ _ (hlu j)

/-- The bump coefficients of the repair: the inverse moment matrix applied to the debt. -/
@[expose] def coefficients (a l u d : Fin n → ℝ) : Fin n → ℝ := (matrix a l u)⁻¹.mulVec d

/-- The constructed smooth correction for the prescribed finite vector of debts. -/
@[expose] def repair (a l u d : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ j, coefficients a l u d j * bump (l j) (u j) t

/-- The repair is smooth. -/
theorem repair_contDiff (a l u d : Fin n → ℝ) : ContDiff ℝ ∞ (repair a l u d) := by
  exact ContDiff.sum fun j _ ↦ contDiff_const.mul (bump_contDiff _ _)

/-- The closed support of the repair lies in the repair region, hence in the union of the open
intervals. -/
theorem repair_tsupport_subset_open (a l u d : Fin n → ℝ) (hlu : ∀ j, l j < u j) :
    tsupport (repair a l u d) ⊆ ⋃ j, Ioo (l j) (u j) := by
  have hs : support (repair a l u d) ⊆ repairRegion l u :=
    (Finset.support_sum _ _).trans <| iUnion₂_subset fun j _ ↦ (support_mul_subset_right _ _).trans
      fun _ ht ↦ mem_iUnion.mpr ⟨j, bump_support_subset _ _ (hlu j) ht⟩
  exact (closure_minimal hs (repairRegion_isCompact l u).isClosed).trans
    (repairRegion_subset_open l u hlu)

/-- A power weight times a bump on a positive interval is integrable. -/
theorem integrable_power_mul_bump (p l u : ℝ) (hl : 0 < l) (hlu : l < u) :
    Integrable (fun t ↦ t ^ p * bump l u t) := by
  apply (integrableOn_iff_integrable_of_support_subset
    ((support_mul_subset_right _ _).trans (bump_support_subset l u hlu))).mp
  apply ContinuousOn.integrableOn_Icc
  apply ContinuousOn.mul _ (bump_contDiff l u).continuous.continuousOn
  apply continuousOn_id.rpow_const
  intro t ht
  apply Or.inl
  have hlo : 0 < innerLower l u := by dsimp [innerLower]; linarith
  exact ne_of_gt (lt_of_lt_of_le hlo ht.1)

/-- The prescribed moments hold as exact ordinary Lebesgue integral identities. -/
theorem repair_exact (a l u d : Fin n → ℝ) (ha : Injective a)
    (hl : ∀ j, 0 < l j) (hlu : ∀ j, l j < u j)
    (hsep : ∀ i j, i < j → u i ≤ l j) (i : Fin n) :
    (∫ t, t ^ a i * repair a l u d t) = d i := by
  have hfun : (fun t ↦ t ^ a i * repair a l u d t) =
      (fun t ↦ ∑ j, coefficients a l u d j * (t ^ a i * bump (l j) (u j) t)) := by
    ext t
    simp only [repair, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hfun, integral_finsetSum]
  · simp only [integral_const_mul]
    have h := MomentRepair.matrix_mul_coefficients (matrix a l u)
      (matrix_det_ne_zero a l u ha hl hlu hsep) d
    have hi := congrFun h i
    simpa only [matrix, PowerMomentMatrix.bumpMomentMatrix, MomentRepair.coefficients,
      coefficients, Matrix.mulVec, dotProduct, mul_comm] using hi
  · intro j _
    exact (integrable_power_mul_bump (a i) (l j) (u j) (hl j) (hlu j)).const_mul _

/-- The repair is additive in the debt. -/
theorem repair_add (a l u d e : Fin n → ℝ) :
    repair a l u (d + e) = repair a l u d + repair a l u e := by
  ext t
  simp only [repair, coefficients, Matrix.mulVec_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- The repair is homogeneous in the debt. -/
theorem repair_smul (a l u d : Fin n → ℝ) (r : ℝ) :
    repair a l u (r • d) = r • repair a l u d := by
  ext t
  simp only [repair, coefficients, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

/-- The fixed-interval, fixed-exponent repair depends linearly on the moment debt. -/
@[expose] def repairLinearMap (a l u : Fin n → ℝ) : (Fin n → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun := repair a l u
  map_add' := repair_add a l u
  map_smul' r d := repair_smul a l u d r

/-- Decomposition into the finite family of repairs of coordinate debts. -/
theorem repair_eq_sum_coordinate (a l u d : Fin n → ℝ) :
    repair a l u d = fun t ↦ ∑ j, d j * repair a l u (Pi.single j 1) t := by
  have hdecomp : (∑ j, d j • (Pi.single j (1 : ℝ) : Fin n → ℝ)) = d := by
    ext k
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
  have h := congrArg (repairLinearMap a l u) hdecomp
  rw [map_sum] at h
  simp only [map_smul] at h
  symm
  convert! h using 1
  ext t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, repairLinearMap, LinearMap.coe_mk,
    AddHom.coe_mk]

end Family

section Jets

/-- Iterated differentiation commutes with finite sums of smooth real functions. -/
theorem iteratedDeriv_finite_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun x ↦ ∑ i ∈ s, f i x) t = ∑ i ∈ s, iteratedDeriv k (f i) t :=
  iteratedDeriv_fun_sum fun i _ ↦ ((hf i).of_le (mod_cast le_top)).contDiffAt

/-- Every derivative of a smooth compactly supported function has a global finite bound. -/
theorem smooth_compact_derivative_bound (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |iteratedDeriv k f t| ≤ C := by
  have hk : HasCompactSupport (iteratedDeriv k f) := by
    induction k with
    | zero => simpa using hc
    | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv
  obtain ⟨C, hC⟩ := hk.exists_bound_of_continuous
    (hf.continuous_iteratedDeriv k (mod_cast le_top))
  exact ⟨max C 0, le_max_right _ _, fun t ↦ (hC t).trans (le_max_left _ _)⟩

end Jets

end NavierStokes.LocalizedMomentRepair
