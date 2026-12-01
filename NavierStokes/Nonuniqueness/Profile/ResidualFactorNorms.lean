/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.ResidualFactorModes
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Support

/-!
# Coefficient norms of the factor tables of the residual

The radial modes `sin ((2m+1) β)`, `cos ((2m+1) β)` are supported in the frequency `2m + 1`, the
scalar and polar angular tables in `2(l + 1)`, the swirl and pressure modes in `2l + 1` and `2l`
(`supportedBetaLE_radialSineMode`, `supportedThetaLE_scalarAngularTable` and their variants),
and the derivatives and quotients by the sines multiply the `ℓ¹` norm of a table by at most its
frequency bound (`TrigPoly2Support`). Each of the 26 factor tables of the residual therefore has
`ℓ¹` norm at most `Σ_m Σ_l |a m l| W_β(m) W_θ(l)`, a power of `2m + 1` times a power of the
angular frequency bound times the norm of the angular table (`radialAngularNorm`,
`polarAngularNorm`, `1` for the single modes): `l1Norm_radial_le` and its 25 companions, for
coefficient arrays of any size. These bound the replacement error
`abs_eval_sub_approxEval_le` at every node by data-dependent sums.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile.CompactifiedTrig

open PDE.Analysis PDE.Analysis.TrigPoly2 Finset

variable {M L : ℕ}

/-- The `ℓ¹` bound `Σ_j conversionNumerator / 2^(4L)` of the scalar angular table `l`. -/
noncomputable def radialAngularNorm (L l : ℕ) : ℝ :=
  ∑ j : Fin (L + 1), (conversionNumerator L l j : ℝ) / 2 ^ (4 * L)

/-- The `ℓ¹` bound `Σ_j 2j conversionNumerator / 2^(4L)` of the polar angular table `l`. -/
noncomputable def polarAngularNorm (L l : ℕ) : ℝ :=
  ∑ j : Fin (L + 1), 2 * (j : ℝ) * ((conversionNumerator L l j : ℝ) / 2 ^ (4 * L))


/-- A finite sum of tables supported through θ frequency `K` retains that support. -/
theorem supportedThetaLE_sum {Mβ Mθ : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → TrigPoly2 Mβ Mθ ℚ) {K : ℕ} (h : ∀ x ∈ s, SupportedThetaLE K (f x)) :
    SupportedThetaLE K (∑ x ∈ s, f x) := by
  intro i j k l hl
  rw [coeff_sum]
  exact sum_eq_zero fun x hx ↦ h x hx i j k l hl

/-- A trigonometric monomial is supported through θ frequency `K` if its frequency is in range or
its coefficient vanishes. -/
theorem supportedThetaLE_monomial_of_le {Mβ Mθ : ℕ} (i j : Fin 2) (k : Fin (Mβ + 1))
    (l : Fin (Mθ + 1)) (c : ℚ) {K : ℕ} (h : (l : ℕ) ≤ K ∨ c = 0) :
    SupportedThetaLE K (monomial i j k l c) := by
  intro i' j' k' l' hl'
  rcases h with h | h
  · exact supportedThetaLE_monomial i j k l c i' j' k' l' (by omega)
  · simp [monomial, h]

/-- The scalar angular table of index `l` is supported through θ frequency `2(l+1)`. -/
theorem supportedThetaLE_scalarAngularTable (l : Fin L) :
    SupportedThetaLE (2 * ((l : ℕ) + 1)) (scalarAngularTable (R := ℚ) l) := by
  refine supportedThetaLE_sum _ _ fun j _ ↦ supportedThetaLE_monomial_of_le _ _ _ _ _ ?_
  by_cases hj : (j : ℕ) ≤ l + 1
  · exact Or.inl (by simp; omega)
  · refine Or.inr ?_
    rw [evenAngularConversion_eq_conversionNumerator, conversionNumerator,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
    simp

/-- The polar angular table of index `l` is supported through θ frequency `2(l+1)`. -/
theorem supportedThetaLE_polarAngularTable (l : Fin L) :
    SupportedThetaLE (2 * ((l : ℕ) + 1)) (polarAngularTable (R := ℚ) l) := by
  refine supportedThetaLE_sum _ _ fun j _ ↦ supportedThetaLE_monomial_of_le _ _ _ _ _ ?_
  by_cases hj : (j : ℕ) ≤ l + 1
  · exact Or.inl (by simp; omega)
  · refine Or.inr ?_
    rw [evenAngularConversion_eq_conversionNumerator, conversionNumerator,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
    simp

/-- The swirl angular mode is supported through θ frequency `2l+1`. -/
theorem supportedThetaLE_swirlAngularMode (l : Fin L) :
    SupportedThetaLE (2 * (l : ℕ) + 1) (swirlAngularMode (R := ℚ) l) := by
  exact supportedThetaLE_monomial (R := ℚ) (Mβ := 0) 0 1 0 ⟨2 * l + 1, by omega⟩ 1

/-- The pressure angular mode is supported through θ frequency `2l`. -/
theorem supportedThetaLE_pressureAngularMode (l : Fin L) :
    SupportedThetaLE (2 * (l : ℕ)) (pressureAngularMode (R := ℚ) l) := by
  exact supportedThetaLE_monomial (R := ℚ) (Mβ := 0) 0 0 0 ⟨2 * l, by omega⟩ 1

/-- The radial sine mode of index `m` is supported through β frequency `2m+1`. -/
theorem supportedBetaLE_radialSineMode (m : ℕ) (hm : m < M + 1) :
    SupportedBetaLE (2 * m + 1) (radialSineMode (M := M) (R := ℚ) m hm) := by
  exact supportedBetaLE_monomial (R := ℚ) (Mθ := 0) 1 0 ⟨2 * m + 1, by omega⟩ 0 1

/-- The radial cosine mode of index `m` is supported through β frequency `2m+1`. -/
theorem supportedBetaLE_radialCosineMode (m : ℕ) (hm : m < M + 1) :
    SupportedBetaLE (2 * m + 1) (radialCosineMode (M := M) (R := ℚ) m hm) := by
  exact supportedBetaLE_monomial (R := ℚ) (Mθ := 0) 0 0 ⟨2 * m + 1, by omega⟩ 0 1

/-- A unit radial sine mode has coefficient ℓ¹ norm one. -/
theorem l1Norm_radialSineMode (m : ℕ) (hm : m < M + 1) :
    (radialSineMode (M := M) (R := ℚ) m hm).l1Norm = 1 := by
  simp [radialSineMode, l1Norm_monomial]

/-- A unit radial cosine mode has coefficient ℓ¹ norm one. -/
theorem l1Norm_radialCosineMode (m : ℕ) (hm : m < M + 1) :
    (radialCosineMode (M := M) (R := ℚ) m hm).l1Norm = 1 := by
  simp [radialCosineMode, l1Norm_monomial]

/-- A unit swirl angular mode has coefficient ℓ¹ norm one. -/
theorem l1Norm_swirlAngularMode (l : Fin L) : (swirlAngularMode (R := ℚ) l).l1Norm = 1 := by
  simp [swirlAngularMode, l1Norm_monomial]

/-- A unit pressure angular mode has coefficient ℓ¹ norm one. -/
theorem l1Norm_pressureAngularMode (l : Fin L) :
    (pressureAngularMode (R := ℚ) l).l1Norm = 1 := by
  simp [pressureAngularMode, l1Norm_monomial]

/-- The scalar angular table has coefficient ℓ¹ norm at most its conversion-weight sum
`radialAngularNorm`. -/
theorem l1Norm_scalarAngularTable_le (l : Fin L) :
    (scalarAngularTable (R := ℚ) l).l1Norm ≤ radialAngularNorm L l := by
  rw [radialAngularNorm]
  refine (l1Norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
  rw [l1Norm_monomial, evenAngularConversion_eq_conversionNumerator]
  simp only [eq_ratCast]
  push_cast
  rw [abs_of_nonneg (by positivity)]

/-- The polar angular table has coefficient ℓ¹ norm at most its frequency-weighted conversion sum
`polarAngularNorm`. -/
theorem l1Norm_polarAngularTable_le (l : Fin L) :
    (polarAngularTable (R := ℚ) l).l1Norm ≤ polarAngularNorm L l := by
  rw [polarAngularNorm]
  refine (l1Norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
  rw [l1Norm_monomial, evenAngularConversion_eq_conversionNumerator]
  simp only [eq_ratCast]
  push_cast
  rw [abs_of_nonneg (by positivity)]

/-- The `ℓ¹` norm of the radial table. -/
theorem l1Norm_radial_le (a : Fin M → Fin L → ℚ) :
    (radialTable a).l1Norm ≤
      ∑ m : Fin M, ∑ l : Fin L, |(a m l : ℝ)| *
      (1 *
        radialAngularNorm L l) := by
  rw [radialTable_eq_sum_outer]
  refine (l1Norm_sum_sum_smul_outer_le _ _ _ _ _).trans
    (sum_le_sum fun m _ ↦ sum_le_sum fun l _ ↦ ?_)
  rw [eq_ratCast]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (l1Norm_nonneg _) (by positivity))
    (abs_nonneg _)
  · exact (l1Norm_radialSineMode _ _).le
  · exact l1Norm_scalarAngularTable_le l

/-- The `ℓ¹` norm of `∂_β` of the radial table. -/
theorem l1Norm_dβ_radial_le (a : Fin M → Fin L → ℚ) :
    ((radialTable a).dβ).l1Norm ≤
      ∑ m : Fin M, ∑ l : Fin L, |(a m l : ℝ)| *
      (((2 * (m : ℕ) + 1 : ℕ) : ℝ) *
        radialAngularNorm L l) := by
  rw [radialTable_eq_sum_outer]
  simp only [dβ_sum, dβ_smul, dβ_outer]
  refine (l1Norm_sum_sum_smul_outer_le _ _ _ _ _).trans
    (sum_le_sum fun m _ ↦ sum_le_sum fun l _ ↦ ?_)
  rw [eq_ratCast]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (l1Norm_nonneg _) (by positivity))
    (abs_nonneg _)
  · have hb0 := supportedBetaLE_radialSineMode (M := M) m.val (by omega)
    have bc0 := l1Norm_dβ_le_of_supported hb0
    refine bc0.trans (le_of_eq ?_)
    rw [l1Norm_radialSineMode]
    push_cast
    ring
  · exact l1Norm_scalarAngularTable_le l

/-- The `ℓ¹` norm of `∂_β²` of the radial table. -/
theorem l1Norm_dβ_dβ_radial_le (a : Fin M → Fin L → ℚ) :
    ((radialTable a).dβ.dβ).l1Norm ≤
      ∑ m : Fin M, ∑ l : Fin L, |(a m l : ℝ)| *
      ((((2 * (m : ℕ) + 1 : ℕ) : ℝ) * ((2 * (m : ℕ) + 1 : ℕ) : ℝ)) *
        radialAngularNorm L l) := by
  rw [radialTable_eq_sum_outer]
  simp only [dβ_sum, dβ_smul, dβ_outer]
  refine (l1Norm_sum_sum_smul_outer_le _ _ _ _ _).trans
    (sum_le_sum fun m _ ↦ sum_le_sum fun l _ ↦ ?_)
  rw [eq_ratCast]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (l1Norm_nonneg _) (by positivity))
    (abs_nonneg _)
  · have hb0 := supportedBetaLE_radialSineMode (M := M) m.val (by omega)
    have hb1 := hb0.dβ
    have bc0 := l1Norm_dβ_le_of_supported hb0
    have bc1 := (l1Norm_dβ_le_of_supported hb1).trans
      (mul_le_mul_of_nonneg_left bc0 (Nat.cast_nonneg _))
    refine bc1.trans (le_of_eq ?_)
    rw [l1Norm_radialSineMode]
    push_cast
    ring
  · exact l1Norm_scalarAngularTable_le l

/-- The `ℓ¹` norm of `∂_θ` of the radial table. -/
theorem l1Norm_dθ_radial_le (a : Fin M → Fin L → ℚ) :
    ((radialTable a).dθ).l1Norm ≤
      ∑ m : Fin M, ∑ l : Fin L, |(a m l : ℝ)| *
      (1 *
        (((2 * ((l : ℕ) + 1) : ℕ) : ℝ) *
          radialAngularNorm L l)) := by
  rw [radialTable_eq_sum_outer]
  simp only [dθ_sum, dθ_smul, dθ_outer]
  refine (l1Norm_sum_sum_smul_outer_le _ _ _ _ _).trans
    (sum_le_sum fun m _ ↦ sum_le_sum fun l _ ↦ ?_)
  rw [eq_ratCast]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (l1Norm_nonneg _) (by positivity))
    (abs_nonneg _)
  · exact (l1Norm_radialSineMode _ _).le
  · have ht0 := supportedThetaLE_scalarAngularTable l
    have tc0 := l1Norm_dθ_le_of_supported ht0
    refine tc0.trans ?_
    gcongr
    exact l1Norm_scalarAngularTable_le l

/-- The `ℓ¹` norm of the radial table over `sin β`. -/
theorem l1Norm_divSinβ_radial_le (a : Fin M → Fin L → ℚ) :
    (divSinβ (radialTable a)).l1Norm ≤
      ∑ m : Fin M, ∑ l : Fin L, |(a m l : ℝ)| *
      (((2 * (m : ℕ) + 1 : ℕ) : ℝ) *
        radialAngularNorm L l) := by
  rw [radialTable_eq_sum_outer]
  simp only [divSinβ_sum, divSinβ_smul, divSinβ_outer]
  refine (l1Norm_sum_sum_smul_outer_le _ _ _ _ _).trans
    (sum_le_sum fun m _ ↦ sum_le_sum fun l _ ↦ ?_)
  rw [eq_ratCast]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (l1Norm_nonneg _) (by positivity))
    (abs_nonneg _)
  · have hb0 := supportedBetaLE_radialSineMode (M := M) m.val (by omega)
    have bc0 := l1Norm_divSinβ_le_of_supported hb0
    refine bc0.trans (le_of_eq ?_)
    rw [l1Norm_radialSineMode]
    push_cast
    ring
  · exact l1Norm_scalarAngularTable_le l

/-- The `ℓ¹` norm of `∂_θ` of the radial table over `sin β`. -/
theorem l1Norm_dθ_divSinβ_radial_le (a : Fin M → Fin L → ℚ) :
    ((divSinβ (radialTable a)).dθ).l1Norm ≤
      ∑ m : Fin M, ∑ l : Fin L, |(a m l : ℝ)| *
      (((2 * (m : ℕ) + 1 : ℕ) : ℝ) *
        (((2 * ((l : ℕ) + 1) : ℕ) : ℝ) *
          radialAngularNorm L l)) := by
  rw [radialTable_eq_sum_outer]
  simp only [divSinβ_sum, divSinβ_smul, divSinβ_outer, dθ_sum, dθ_smul, dθ_outer]
  refine (l1Norm_sum_sum_smul_outer_le _ _ _ _ _).trans
    (sum_le_sum fun m _ ↦ sum_le_sum fun l _ ↦ ?_)
  rw [eq_ratCast]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (l1Norm_nonneg _) (by positivity))
    (abs_nonneg _)
  · have hb0 := supportedBetaLE_radialSineMode (M := M) m.val (by omega)
    have bc0 := l1Norm_divSinβ_le_of_supported hb0
    refine bc0.trans (le_of_eq ?_)
    rw [l1Norm_radialSineMode]
    push_cast
    ring
  · have ht0 := supportedThetaLE_scalarAngularTable l
    have tc0 := l1Norm_dθ_le_of_supported ht0
    refine tc0.trans ?_
    gcongr
    exact l1Norm_scalarAngularTable_le l

/-- The `ℓ¹` norm of `∂_θ` of the radial table over `sin β sin θ`. -/
theorem l1Norm_radialDθDivSinβθ_le (a : Fin M → Fin L → ℚ) :
    (divSinθ (divSinβ (radialTable a)).dθ).l1Norm ≤
      ∑ m : Fin M, ∑ l : Fin L, |(a m l : ℝ)| *
      (((2 * (m : ℕ) + 1 : ℕ) : ℝ) *
        (((2 * ((l : ℕ) + 1) : ℕ) : ℝ) *
          (((2 * ((l : ℕ) + 1) : ℕ) : ℝ) *
          radialAngularNorm L l))) := by
  rw [radialTable_eq_sum_outer]
  simp only [divSinβ_sum, divSinβ_smul, divSinβ_outer, dθ_sum, dθ_smul, dθ_outer, divSinθ_sum,
    divSinθ_smul, divSinθ_outer]
  refine (l1Norm_sum_sum_smul_outer_le _ _ _ _ _).trans
    (sum_le_sum fun m _ ↦ sum_le_sum fun l _ ↦ ?_)
  rw [eq_ratCast]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (l1Norm_nonneg _) (by positivity))
    (abs_nonneg _)
  · have hb0 := supportedBetaLE_radialSineMode (M := M) m.val (by omega)
    have bc0 := l1Norm_divSinβ_le_of_supported hb0
    refine bc0.trans (le_of_eq ?_)
    rw [l1Norm_radialSineMode]
    push_cast
    ring
  · have ht0 := supportedThetaLE_scalarAngularTable l
    have ht1 := ht0.dθ
    have tc0 := l1Norm_dθ_le_of_supported ht0
    have tc1 := (l1Norm_divSinθ_le_of_supported ht1).trans
      (mul_le_mul_of_nonneg_left tc0 (Nat.cast_nonneg _))
    refine tc1.trans ?_
    gcongr
    exact l1Norm_scalarAngularTable_le l

/-- The `ℓ¹` norm of `∂_θ` of `∂_θ` of the radial table over `sin β sin θ`. -/
theorem l1Norm_dθ_radialDθDivSinβθ_le (a : Fin M → Fin L → ℚ) :
    ((divSinθ (divSinβ (radialTable a)).dθ).dθ).l1Norm ≤
      ∑ m : Fin M, ∑ l : Fin L, |(a m l : ℝ)| *
      (((2 * (m : ℕ) + 1 : ℕ) : ℝ) *
        (((2 * ((l : ℕ) + 1) : ℕ) : ℝ) *
          (((2 * ((l : ℕ) + 1) : ℕ) : ℝ) *
          (((2 * ((l : ℕ) + 1) : ℕ) : ℝ) *
          radialAngularNorm L l)))) := by
  rw [radialTable_eq_sum_outer]
  simp only [divSinβ_sum, divSinβ_smul, divSinβ_outer, dθ_sum, dθ_smul, dθ_outer, divSinθ_sum,
    divSinθ_smul, divSinθ_outer]
  refine (l1Norm_sum_sum_smul_outer_le _ _ _ _ _).trans
    (sum_le_sum fun m _ ↦ sum_le_sum fun l _ ↦ ?_)
  rw [eq_ratCast]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (l1Norm_nonneg _) (by positivity))
    (abs_nonneg _)
  · have hb0 := supportedBetaLE_radialSineMode (M := M) m.val (by omega)
    have bc0 := l1Norm_divSinβ_le_of_supported hb0
    refine bc0.trans (le_of_eq ?_)
    rw [l1Norm_radialSineMode]
    push_cast
    ring
  · have ht0 := supportedThetaLE_scalarAngularTable l
    have ht1 := ht0.dθ
    have ht2 := ht1.divSinθ
    have tc0 := l1Norm_dθ_le_of_supported ht0
    have tc1 := (l1Norm_divSinθ_le_of_supported ht1).trans
      (mul_le_mul_of_nonneg_left tc0 (Nat.cast_nonneg _))
    have tc2 := (l1Norm_dθ_le_of_supported ht2).trans
      (mul_le_mul_of_nonneg_left tc1 (Nat.cast_nonneg _))
    refine tc2.trans ?_
    gcongr
    exact l1Norm_scalarAngularTable_le l

/-- The `ℓ¹` norm of the polar table. -/
theorem l1Norm_polar_le (b : Fin (M + 1) → Fin L → ℚ) :
    (polarTable b).l1Norm ≤
      ∑ m : Fin (M + 1), ∑ l : Fin L, |(b m l : ℝ)| *
      (1 *
        polarAngularNorm L l) := by
  rw [polarTable_eq_sum_outer]
  refine (l1Norm_sum_sum_smul_outer_le _ _ _ _ _).trans
    (sum_le_sum fun m _ ↦ sum_le_sum fun l _ ↦ ?_)
  rw [eq_ratCast]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (l1Norm_nonneg _) (by positivity))
    (abs_nonneg _)
  · exact (l1Norm_radialSineMode _ _).le
  · exact l1Norm_polarAngularTable_le l

/-- The `ℓ¹` norm of `∂_β` of the polar table. -/
theorem l1Norm_dβ_polar_le (b : Fin (M + 1) → Fin L → ℚ) :
    ((polarTable b).dβ).l1Norm ≤
      ∑ m : Fin (M + 1), ∑ l : Fin L, |(b m l : ℝ)| *
      (((2 * (m : ℕ) + 1 : ℕ) : ℝ) *
        polarAngularNorm L l) := by
  rw [polarTable_eq_sum_outer]
  simp only [dβ_sum, dβ_smul, dβ_outer]
  refine (l1Norm_sum_sum_smul_outer_le _ _ _ _ _).trans
    (sum_le_sum fun m _ ↦ sum_le_sum fun l _ ↦ ?_)
  rw [eq_ratCast]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (l1Norm_nonneg _) (by positivity))
    (abs_nonneg _)
  · have hb0 := supportedBetaLE_radialSineMode (M := M) m.val (by omega)
    have bc0 := l1Norm_dβ_le_of_supported hb0
    refine bc0.trans (le_of_eq ?_)
    rw [l1Norm_radialSineMode]
    push_cast
    ring
  · exact l1Norm_polarAngularTable_le l

/-- The `ℓ¹` norm of `∂_β²` of the polar table. -/
theorem l1Norm_dβ_dβ_polar_le (b : Fin (M + 1) → Fin L → ℚ) :
    ((polarTable b).dβ.dβ).l1Norm ≤
      ∑ m : Fin (M + 1), ∑ l : Fin L, |(b m l : ℝ)| *
      ((((2 * (m : ℕ) + 1 : ℕ) : ℝ) * ((2 * (m : ℕ) + 1 : ℕ) : ℝ)) *
        polarAngularNorm L l) := by
  rw [polarTable_eq_sum_outer]
  simp only [dβ_sum, dβ_smul, dβ_outer]
  refine (l1Norm_sum_sum_smul_outer_le _ _ _ _ _).trans
    (sum_le_sum fun m _ ↦ sum_le_sum fun l _ ↦ ?_)
  rw [eq_ratCast]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (l1Norm_nonneg _) (by positivity))
    (abs_nonneg _)
  · have hb0 := supportedBetaLE_radialSineMode (M := M) m.val (by omega)
    have hb1 := hb0.dβ
    have bc0 := l1Norm_dβ_le_of_supported hb0
    have bc1 := (l1Norm_dβ_le_of_supported hb1).trans
      (mul_le_mul_of_nonneg_left bc0 (Nat.cast_nonneg _))
    refine bc1.trans (le_of_eq ?_)
    rw [l1Norm_radialSineMode]
    push_cast
    ring
  · exact l1Norm_polarAngularTable_le l

/-- The `ℓ¹` norm of `∂_θ` of the polar table. -/
theorem l1Norm_dθ_polar_le (b : Fin (M + 1) → Fin L → ℚ) :
    ((polarTable b).dθ).l1Norm ≤
      ∑ m : Fin (M + 1), ∑ l : Fin L, |(b m l : ℝ)| *
      (1 *
        (((2 * ((l : ℕ) + 1) : ℕ) : ℝ) *
          polarAngularNorm L l)) := by
  rw [polarTable_eq_sum_outer]
  simp only [dθ_sum, dθ_smul, dθ_outer]
  refine (l1Norm_sum_sum_smul_outer_le _ _ _ _ _).trans
    (sum_le_sum fun m _ ↦ sum_le_sum fun l _ ↦ ?_)
  rw [eq_ratCast]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (l1Norm_nonneg _) (by positivity))
    (abs_nonneg _)
  · exact (l1Norm_radialSineMode _ _).le
  · have ht0 := supportedThetaLE_polarAngularTable l
    have tc0 := l1Norm_dθ_le_of_supported ht0
    refine tc0.trans ?_
    gcongr
    exact l1Norm_polarAngularTable_le l

/-- The `ℓ¹` norm of the polar table over `sin β sin θ`. -/
theorem l1Norm_polarDivSinβθ_le (b : Fin (M + 1) → Fin L → ℚ) :
    (divSinθ (divSinβ (polarTable b))).l1Norm ≤
      ∑ m : Fin (M + 1), ∑ l : Fin L, |(b m l : ℝ)| *
      (((2 * (m : ℕ) + 1 : ℕ) : ℝ) *
        (((2 * ((l : ℕ) + 1) : ℕ) : ℝ) *
          polarAngularNorm L l)) := by
  rw [polarTable_eq_sum_outer]
  simp only [divSinβ_sum, divSinβ_smul, divSinβ_outer, divSinθ_sum, divSinθ_smul, divSinθ_outer]
  refine (l1Norm_sum_sum_smul_outer_le _ _ _ _ _).trans
    (sum_le_sum fun m _ ↦ sum_le_sum fun l _ ↦ ?_)
  rw [eq_ratCast]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (l1Norm_nonneg _) (by positivity))
    (abs_nonneg _)
  · have hb0 := supportedBetaLE_radialSineMode (M := M) m.val (by omega)
    have bc0 := l1Norm_divSinβ_le_of_supported hb0
    refine bc0.trans (le_of_eq ?_)
    rw [l1Norm_radialSineMode]
    push_cast
    ring
  · have ht0 := supportedThetaLE_polarAngularTable l
    have tc0 := l1Norm_divSinθ_le_of_supported ht0
    refine tc0.trans ?_
    gcongr
    exact l1Norm_polarAngularTable_le l

/-- The `ℓ¹` norm of `∂_θ` of the polar table over `sin β sin θ`. -/
theorem l1Norm_dθ_polarDivSinβθ_le (b : Fin (M + 1) → Fin L → ℚ) :
    ((divSinθ (divSinβ (polarTable b))).dθ).l1Norm ≤
      ∑ m : Fin (M + 1), ∑ l : Fin L, |(b m l : ℝ)| *
      (((2 * (m : ℕ) + 1 : ℕ) : ℝ) *
        (((2 * ((l : ℕ) + 1) : ℕ) : ℝ) *
          (((2 * ((l : ℕ) + 1) : ℕ) : ℝ) *
          polarAngularNorm L l))) := by
  rw [polarTable_eq_sum_outer]
  simp only [divSinβ_sum, divSinβ_smul, divSinβ_outer, divSinθ_sum, divSinθ_smul, divSinθ_outer,
    dθ_sum, dθ_smul, dθ_outer]
  refine (l1Norm_sum_sum_smul_outer_le _ _ _ _ _).trans
    (sum_le_sum fun m _ ↦ sum_le_sum fun l _ ↦ ?_)
  rw [eq_ratCast]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (l1Norm_nonneg _) (by positivity))
    (abs_nonneg _)
  · have hb0 := supportedBetaLE_radialSineMode (M := M) m.val (by omega)
    have bc0 := l1Norm_divSinβ_le_of_supported hb0
    refine bc0.trans (le_of_eq ?_)
    rw [l1Norm_radialSineMode]
    push_cast
    ring
  · have ht0 := supportedThetaLE_polarAngularTable l
    have ht1 := ht0.divSinθ
    have tc0 := l1Norm_divSinθ_le_of_supported ht0
    have tc1 := (l1Norm_dθ_le_of_supported ht1).trans
      (mul_le_mul_of_nonneg_left tc0 (Nat.cast_nonneg _))
    refine tc1.trans ?_
    gcongr
    exact l1Norm_polarAngularTable_le l

/-- The `ℓ¹` norm of `∂_θ²` of the polar table over `sin β sin θ`. -/
theorem l1Norm_dθ_dθ_polarDivSinβθ_le (b : Fin (M + 1) → Fin L → ℚ) :
    ((divSinθ (divSinβ (polarTable b))).dθ.dθ).l1Norm ≤
      ∑ m : Fin (M + 1), ∑ l : Fin L, |(b m l : ℝ)| *
      (((2 * (m : ℕ) + 1 : ℕ) : ℝ) *
        (((2 * ((l : ℕ) + 1) : ℕ) : ℝ) *
          (((2 * ((l : ℕ) + 1) : ℕ) : ℝ) *
          (((2 * ((l : ℕ) + 1) : ℕ) : ℝ) *
          polarAngularNorm L l)))) := by
  rw [polarTable_eq_sum_outer]
  simp only [divSinβ_sum, divSinβ_smul, divSinβ_outer, divSinθ_sum, divSinθ_smul, divSinθ_outer,
    dθ_sum, dθ_smul, dθ_outer]
  refine (l1Norm_sum_sum_smul_outer_le _ _ _ _ _).trans
    (sum_le_sum fun m _ ↦ sum_le_sum fun l _ ↦ ?_)
  rw [eq_ratCast]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (l1Norm_nonneg _) (by positivity))
    (abs_nonneg _)
  · have hb0 := supportedBetaLE_radialSineMode (M := M) m.val (by omega)
    have bc0 := l1Norm_divSinβ_le_of_supported hb0
    refine bc0.trans (le_of_eq ?_)
    rw [l1Norm_radialSineMode]
    push_cast
    ring
  · have ht0 := supportedThetaLE_polarAngularTable l
    have ht1 := ht0.divSinθ
    have ht2 := ht1.dθ
    have tc0 := l1Norm_divSinθ_le_of_supported ht0
    have tc1 := (l1Norm_dθ_le_of_supported ht1).trans
      (mul_le_mul_of_nonneg_left tc0 (Nat.cast_nonneg _))
    have tc2 := (l1Norm_dθ_le_of_supported ht2).trans
      (mul_le_mul_of_nonneg_left tc1 (Nat.cast_nonneg _))
    refine tc2.trans ?_
    gcongr
    exact l1Norm_polarAngularTable_le l

/-- The `ℓ¹` norm of the swirl table. -/
theorem l1Norm_swirl_le (a : Fin M → Fin L → ℚ) :
    (swirlTable a).l1Norm ≤
      ∑ m : Fin M, ∑ l : Fin L, |(a m l : ℝ)| *
      (1 *
        1) := by
  rw [swirlTable_eq_sum_outer]
  refine (l1Norm_sum_sum_smul_outer_le _ _ _ _ _).trans
    (sum_le_sum fun m _ ↦ sum_le_sum fun l _ ↦ ?_)
  rw [eq_ratCast]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (l1Norm_nonneg _) (by positivity))
    (abs_nonneg _)
  · exact (l1Norm_radialSineMode _ _).le
  · exact (l1Norm_swirlAngularMode l).le

/-- The `ℓ¹` norm of `∂_β` of the swirl table. -/
theorem l1Norm_dβ_swirl_le (a : Fin M → Fin L → ℚ) :
    ((swirlTable a).dβ).l1Norm ≤
      ∑ m : Fin M, ∑ l : Fin L, |(a m l : ℝ)| *
      (((2 * (m : ℕ) + 1 : ℕ) : ℝ) *
        1) := by
  rw [swirlTable_eq_sum_outer]
  simp only [dβ_sum, dβ_smul, dβ_outer]
  refine (l1Norm_sum_sum_smul_outer_le _ _ _ _ _).trans
    (sum_le_sum fun m _ ↦ sum_le_sum fun l _ ↦ ?_)
  rw [eq_ratCast]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (l1Norm_nonneg _) (by positivity))
    (abs_nonneg _)
  · have hb0 := supportedBetaLE_radialSineMode (M := M) m.val (by omega)
    have bc0 := l1Norm_dβ_le_of_supported hb0
    refine bc0.trans (le_of_eq ?_)
    rw [l1Norm_radialSineMode]
    push_cast
    ring
  · exact (l1Norm_swirlAngularMode l).le

/-- The `ℓ¹` norm of `∂_β²` of the swirl table. -/
theorem l1Norm_dβ_dβ_swirl_le (a : Fin M → Fin L → ℚ) :
    ((swirlTable a).dβ.dβ).l1Norm ≤
      ∑ m : Fin M, ∑ l : Fin L, |(a m l : ℝ)| *
      ((((2 * (m : ℕ) + 1 : ℕ) : ℝ) * ((2 * (m : ℕ) + 1 : ℕ) : ℝ)) *
        1) := by
  rw [swirlTable_eq_sum_outer]
  simp only [dβ_sum, dβ_smul, dβ_outer]
  refine (l1Norm_sum_sum_smul_outer_le _ _ _ _ _).trans
    (sum_le_sum fun m _ ↦ sum_le_sum fun l _ ↦ ?_)
  rw [eq_ratCast]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (l1Norm_nonneg _) (by positivity))
    (abs_nonneg _)
  · have hb0 := supportedBetaLE_radialSineMode (M := M) m.val (by omega)
    have hb1 := hb0.dβ
    have bc0 := l1Norm_dβ_le_of_supported hb0
    have bc1 := (l1Norm_dβ_le_of_supported hb1).trans
      (mul_le_mul_of_nonneg_left bc0 (Nat.cast_nonneg _))
    refine bc1.trans (le_of_eq ?_)
    rw [l1Norm_radialSineMode]
    push_cast
    ring
  · exact (l1Norm_swirlAngularMode l).le

/-- The `ℓ¹` norm of `∂_θ` of the swirl table. -/
theorem l1Norm_dθ_swirl_le (a : Fin M → Fin L → ℚ) :
    ((swirlTable a).dθ).l1Norm ≤
      ∑ m : Fin M, ∑ l : Fin L, |(a m l : ℝ)| *
      (1 *
        (((2 * (l : ℕ) + 1 : ℕ) : ℝ) *
          1)) := by
  rw [swirlTable_eq_sum_outer]
  simp only [dθ_sum, dθ_smul, dθ_outer]
  refine (l1Norm_sum_sum_smul_outer_le _ _ _ _ _).trans
    (sum_le_sum fun m _ ↦ sum_le_sum fun l _ ↦ ?_)
  rw [eq_ratCast]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (l1Norm_nonneg _) (by positivity))
    (abs_nonneg _)
  · exact (l1Norm_radialSineMode _ _).le
  · have ht0 := supportedThetaLE_swirlAngularMode l
    have tc0 := l1Norm_dθ_le_of_supported ht0
    refine tc0.trans ?_
    gcongr
    exact (l1Norm_swirlAngularMode l).le

/-- The `ℓ¹` norm of the swirl table over `sin θ`. -/
theorem l1Norm_swirlDivSinθ_le (a : Fin M → Fin L → ℚ) :
    (divSinθ (swirlTable a)).l1Norm ≤
      ∑ m : Fin M, ∑ l : Fin L, |(a m l : ℝ)| *
      (1 *
        (((2 * (l : ℕ) + 1 : ℕ) : ℝ) *
          1)) := by
  rw [swirlTable_eq_sum_outer]
  simp only [divSinθ_sum, divSinθ_smul, divSinθ_outer]
  refine (l1Norm_sum_sum_smul_outer_le _ _ _ _ _).trans
    (sum_le_sum fun m _ ↦ sum_le_sum fun l _ ↦ ?_)
  rw [eq_ratCast]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (l1Norm_nonneg _) (by positivity))
    (abs_nonneg _)
  · exact (l1Norm_radialSineMode _ _).le
  · have ht0 := supportedThetaLE_swirlAngularMode l
    have tc0 := l1Norm_divSinθ_le_of_supported ht0
    refine tc0.trans ?_
    gcongr
    exact (l1Norm_swirlAngularMode l).le

/-- The `ℓ¹` norm of the swirl table over `sin β sin θ`. -/
theorem l1Norm_swirlDivSinβθ_le (a : Fin M → Fin L → ℚ) :
    (divSinθ (divSinβ (swirlTable a))).l1Norm ≤
      ∑ m : Fin M, ∑ l : Fin L, |(a m l : ℝ)| *
      (((2 * (m : ℕ) + 1 : ℕ) : ℝ) *
        (((2 * (l : ℕ) + 1 : ℕ) : ℝ) *
          1)) := by
  rw [swirlTable_eq_sum_outer]
  simp only [divSinβ_sum, divSinβ_smul, divSinβ_outer, divSinθ_sum, divSinθ_smul, divSinθ_outer]
  refine (l1Norm_sum_sum_smul_outer_le _ _ _ _ _).trans
    (sum_le_sum fun m _ ↦ sum_le_sum fun l _ ↦ ?_)
  rw [eq_ratCast]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (l1Norm_nonneg _) (by positivity))
    (abs_nonneg _)
  · have hb0 := supportedBetaLE_radialSineMode (M := M) m.val (by omega)
    have bc0 := l1Norm_divSinβ_le_of_supported hb0
    refine bc0.trans (le_of_eq ?_)
    rw [l1Norm_radialSineMode]
    push_cast
    ring
  · have ht0 := supportedThetaLE_swirlAngularMode l
    have tc0 := l1Norm_divSinθ_le_of_supported ht0
    refine tc0.trans ?_
    gcongr
    exact (l1Norm_swirlAngularMode l).le

/-- The `ℓ¹` norm of `∂_θ` of the swirl table over `sin β sin θ`. -/
theorem l1Norm_dθ_swirlDivSinβθ_le (a : Fin M → Fin L → ℚ) :
    ((divSinθ (divSinβ (swirlTable a))).dθ).l1Norm ≤
      ∑ m : Fin M, ∑ l : Fin L, |(a m l : ℝ)| *
      (((2 * (m : ℕ) + 1 : ℕ) : ℝ) *
        (((2 * (l : ℕ) + 1 : ℕ) : ℝ) *
          (((2 * (l : ℕ) + 1 : ℕ) : ℝ) *
          1))) := by
  rw [swirlTable_eq_sum_outer]
  simp only [divSinβ_sum, divSinβ_smul, divSinβ_outer, divSinθ_sum, divSinθ_smul, divSinθ_outer,
    dθ_sum, dθ_smul, dθ_outer]
  refine (l1Norm_sum_sum_smul_outer_le _ _ _ _ _).trans
    (sum_le_sum fun m _ ↦ sum_le_sum fun l _ ↦ ?_)
  rw [eq_ratCast]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (l1Norm_nonneg _) (by positivity))
    (abs_nonneg _)
  · have hb0 := supportedBetaLE_radialSineMode (M := M) m.val (by omega)
    have bc0 := l1Norm_divSinβ_le_of_supported hb0
    refine bc0.trans (le_of_eq ?_)
    rw [l1Norm_radialSineMode]
    push_cast
    ring
  · have ht0 := supportedThetaLE_swirlAngularMode l
    have ht1 := ht0.divSinθ
    have tc0 := l1Norm_divSinθ_le_of_supported ht0
    have tc1 := (l1Norm_dθ_le_of_supported ht1).trans
      (mul_le_mul_of_nonneg_left tc0 (Nat.cast_nonneg _))
    refine tc1.trans ?_
    gcongr
    exact (l1Norm_swirlAngularMode l).le

/-- The `ℓ¹` norm of `∂_θ²` of the swirl table over `sin β sin θ`. -/
theorem l1Norm_dθ_dθ_swirlDivSinβθ_le (a : Fin M → Fin L → ℚ) :
    ((divSinθ (divSinβ (swirlTable a))).dθ.dθ).l1Norm ≤
      ∑ m : Fin M, ∑ l : Fin L, |(a m l : ℝ)| *
      (((2 * (m : ℕ) + 1 : ℕ) : ℝ) *
        (((2 * (l : ℕ) + 1 : ℕ) : ℝ) *
          (((2 * (l : ℕ) + 1 : ℕ) : ℝ) *
          (((2 * (l : ℕ) + 1 : ℕ) : ℝ) *
          1)))) := by
  rw [swirlTable_eq_sum_outer]
  simp only [divSinβ_sum, divSinβ_smul, divSinβ_outer, divSinθ_sum, divSinθ_smul, divSinθ_outer,
    dθ_sum, dθ_smul, dθ_outer]
  refine (l1Norm_sum_sum_smul_outer_le _ _ _ _ _).trans
    (sum_le_sum fun m _ ↦ sum_le_sum fun l _ ↦ ?_)
  rw [eq_ratCast]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (l1Norm_nonneg _) (by positivity))
    (abs_nonneg _)
  · have hb0 := supportedBetaLE_radialSineMode (M := M) m.val (by omega)
    have bc0 := l1Norm_divSinβ_le_of_supported hb0
    refine bc0.trans (le_of_eq ?_)
    rw [l1Norm_radialSineMode]
    push_cast
    ring
  · have ht0 := supportedThetaLE_swirlAngularMode l
    have ht1 := ht0.divSinθ
    have ht2 := ht1.dθ
    have tc0 := l1Norm_divSinθ_le_of_supported ht0
    have tc1 := (l1Norm_dθ_le_of_supported ht1).trans
      (mul_le_mul_of_nonneg_left tc0 (Nat.cast_nonneg _))
    have tc2 := (l1Norm_dθ_le_of_supported ht2).trans
      (mul_le_mul_of_nonneg_left tc1 (Nat.cast_nonneg _))
    refine tc2.trans ?_
    gcongr
    exact (l1Norm_swirlAngularMode l).le

/-- The `ℓ¹` norm of the pressure table. -/
theorem l1Norm_pressure_le (a : Fin M → Fin L → ℚ) :
    (pressureTable a).l1Norm ≤
      ∑ m : Fin M, ∑ l : Fin L, |(a m l : ℝ)| *
      (1 *
        1) := by
  rw [pressureTable_eq_sum_outer]
  refine (l1Norm_sum_sum_smul_outer_le _ _ _ _ _).trans
    (sum_le_sum fun m _ ↦ sum_le_sum fun l _ ↦ ?_)
  rw [eq_ratCast]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (l1Norm_nonneg _) (by positivity))
    (abs_nonneg _)
  · exact (l1Norm_radialCosineMode _ _).le
  · exact (l1Norm_pressureAngularMode l).le

/-- The `ℓ¹` norm of `∂_β` of the pressure table. -/
theorem l1Norm_dβ_pressure_le (a : Fin M → Fin L → ℚ) :
    ((pressureTable a).dβ).l1Norm ≤
      ∑ m : Fin M, ∑ l : Fin L, |(a m l : ℝ)| *
      (((2 * (m : ℕ) + 1 : ℕ) : ℝ) *
        1) := by
  rw [pressureTable_eq_sum_outer]
  simp only [dβ_sum, dβ_smul, dβ_outer]
  refine (l1Norm_sum_sum_smul_outer_le _ _ _ _ _).trans
    (sum_le_sum fun m _ ↦ sum_le_sum fun l _ ↦ ?_)
  rw [eq_ratCast]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (l1Norm_nonneg _) (by positivity))
    (abs_nonneg _)
  · have hb0 := supportedBetaLE_radialCosineMode (M := M) m.val (by omega)
    have bc0 := l1Norm_dβ_le_of_supported hb0
    refine bc0.trans (le_of_eq ?_)
    rw [l1Norm_radialCosineMode]
    push_cast
    ring
  · exact (l1Norm_pressureAngularMode l).le

/-- The `ℓ¹` norm of `∂_θ` of the pressure table. -/
theorem l1Norm_dθ_pressure_le (a : Fin M → Fin L → ℚ) :
    ((pressureTable a).dθ).l1Norm ≤
      ∑ m : Fin M, ∑ l : Fin L, |(a m l : ℝ)| *
      (1 *
        (((2 * (l : ℕ) : ℕ) : ℝ) *
          1)) := by
  rw [pressureTable_eq_sum_outer]
  simp only [dθ_sum, dθ_smul, dθ_outer]
  refine (l1Norm_sum_sum_smul_outer_le _ _ _ _ _).trans
    (sum_le_sum fun m _ ↦ sum_le_sum fun l _ ↦ ?_)
  rw [eq_ratCast]
  refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (l1Norm_nonneg _) (by positivity))
    (abs_nonneg _)
  · exact (l1Norm_radialCosineMode _ _).le
  · have ht0 := supportedThetaLE_pressureAngularMode l
    have tc0 := l1Norm_dθ_le_of_supported ht0
    refine tc0.trans ?_
    gcongr
    exact (l1Norm_pressureAngularMode l).le

end NavierStokes.SpectralProfile.CompactifiedTrig
