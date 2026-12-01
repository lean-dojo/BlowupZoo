/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualExactProfile
public import NavierStokes.Nonuniqueness.Determinant.ResidualProductBounds
public import NavierStokes.Nonuniqueness.Determinant.ResidualNodeSums
public import NavierStokes.Nonuniqueness.Determinant.ResidualNodeTheta

/-!
# Compact convolutions and the exact profile combinations

In compact slots a convolution is the Laurent product of the rows it represents
(`rconv_eq_laurentConv`, from `rconv_eq_sum` and `sum_range_parity`); the Laurent product and shift
are linear (`laurentConv_add_right`, `laurentConv_smul_left`, `laurentShift_sub` and their
companions), and a product of a field series with a profile series is the convolution with the
widened profile series (`prodRow_eq_conv`). The exact profile combinations `resGEx` sit in compact
slots at the offsets `xOff` (`resGEx_eq`). The exact residual rows of a family are
`NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualExactProducts`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open PDE.Analysis Finset FiniteRank NavierStokes.SpectralProfile ResidualRows

/-! ### Compact convolutions -/

/-- A compact convolution as a sum over the slots of its first row. -/
private theorem rconv_eq_sum (X G : ℕ → ℝ) (q : ℕ) :
    rconv 301 302 X G q =
      ∑ i ∈ range 301, X i * (if i ≤ q ∧ q - i < 302 then G (q - i) else 0) := by
  unfold rconv
  refine sum_congr rfl fun i _ ↦ ?_
  by_cases h : i ≤ q ∧ q - i < 302
  · rw [ite_eq_left h, sum_eq_single (q - i)]
    · rw [ite_eq_left (by omega)]
    · intro j _ hj
      rw [ite_eq_right (by omega)]
    · intro hj
      exact absurd (mem_range.mpr h.2) hj
  · rw [ite_eq_right h, mul_zero]
    refine sum_eq_zero fun j hj ↦ ?_
    have := mem_range.mp hj
    rw [ite_eq_right (by omega)]

/-- A sum over the Laurent slots of one parity as a sum over the compact slots `i`, the Laurent
slot of `i` being `2i + e - 1`. -/
private theorem sum_range_parity {φ : ℕ → ℝ} {r e : ℕ} (he : e ≤ 2) (hr : (e + 1) % 2 = r)
    (hφ : ∀ a, φ a ≠ 0 → a % 2 = r) :
    ∑ a ∈ range 601, φ a =
      ∑ i ∈ range 301, if 1 ≤ 2 * i + e ∧ 2 * i + e ≤ 601 then φ (2 * i + e - 1) else 0 := by
  set S := (range 301).filter fun i ↦ 1 ≤ 2 * i + e ∧ 2 * i + e ≤ 601
  have h1 : ∑ a ∈ range 601, φ a = ∑ a ∈ S.image (fun i ↦ 2 * i + e - 1), φ a := by
    refine (sum_subset (fun a ha ↦ ?_) (fun a ha hna ↦ ?_)).symm
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
      have := (mem_filter.mp hi).2
      exact mem_range.mpr (by omega)
    · by_contra h0
      have hpar := hφ a h0
      have ha' := mem_range.mp ha
      refine hna (mem_image.mpr ⟨(a + 1 - e) / 2, mem_filter.mpr ⟨mem_range.mpr (by omega),
        by omega⟩, by omega⟩)
  rw [h1, sum_image fun i hi j hj h ↦ by
    have := (mem_filter.mp hi).2; have := (mem_filter.mp hj).2; omega,
    sum_filter]

/-- **Compact convolutions.** A convolution of two rows in compact slots is the Laurent
convolution of the rows they represent: the field row `X` holds the row `f` of parity `rf` on the
window `300` at the Laurent slots `2i + eX - 1`, the combination `G` the row `g` on the window
`301` at the slots `2j + eG`, and their convolution at `q` is the Laurent slot
`2q + eX + eG - 1` of the product. -/
theorem rconv_eq_laurentConv {f g X G : ℕ → ℝ} {rf eX eG q n : ℕ}
    (hf : HasLaurentParity rf f) (heX : eX ≤ 2) (heG : eG < 2)
    (hrf : (eX + 1) % 2 = rf) (hn : n + 1 = 2 * q + eX + eG)
    (hX : ∀ i < 301, X i = if 1 ≤ 2 * i + eX ∧ 2 * i + eX ≤ 601 then f (2 * i + eX - 1) else 0)
    (hG : ∀ j < 302, G j = if 2 * j + eG ≤ 602 then g (2 * j + eG) else 0) :
    rconv 301 302 X G q = laurentConv 300 301 f g n := by
  rw [rconv_eq_sum, laurentConv, show 2 * 300 + 1 = 601 from rfl,
    sum_range_parity heX hrf (φ := fun a ↦ f a * (if a ≤ n ∧ n - a < 2 * 301 + 1 then g (n - a)
      else 0)) fun a ha ↦ hf a (left_ne_zero_of_mul ha)]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' := mem_range.mp hi
  rw [hX i hi']
  by_cases hc : 1 ≤ 2 * i + eX ∧ 2 * i + eX ≤ 601
  · rw [ite_eq_left hc, ite_eq_left hc]
    congr 1
    by_cases h1 : i ≤ q ∧ q - i < 302
    · rw [ite_eq_left h1, hG _ h1.2, show n - (2 * i + eX - 1) = 2 * (q - i) + eG by omega]
      by_cases h2 : 2 * (q - i) + eG ≤ 602
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]
    · rw [ite_eq_right h1, ite_eq_right (by omega)]
  · rw [ite_eq_right hc, ite_eq_right hc, zero_mul]

/-! ### Linearity of the Laurent operations -/

/-- The Laurent product is additive in its second row. -/
theorem laurentConv_add_right (T S : ℕ) (f g h : ℕ → ℝ) :
    laurentConv T S f (g + h) = laurentConv T S f g + laurentConv T S f h := by
  funext n
  simp only [laurentConv, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

/-- The Laurent product commutes with scaling the second row. -/
theorem laurentConv_smul_right (T S : ℕ) (f : ℕ → ℝ) (c : ℝ) (g : ℕ → ℝ) :
    laurentConv T S f (c • g) = c • laurentConv T S f g := by
  funext n
  simp only [laurentConv, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> ring

/-- The Laurent product commutes with scaling the first row. -/
theorem laurentConv_smul_left (T S : ℕ) (c : ℝ) (f g : ℕ → ℝ) :
    laurentConv T S (c • f) g = c • laurentConv T S f g := by
  funext n
  simp only [laurentConv, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  ring

/-- The Laurent shift is additive. -/
theorem laurentShift_add (T d : ℕ) (f g : ℕ → ℝ) :
    laurentShift T d (f + g) = laurentShift T d f + laurentShift T d g := by
  funext i
  simp only [laurentShift, Pi.add_apply]
  split_ifs <;> simp

/-- The Laurent shift of a difference is the difference of the shifts. -/
theorem laurentShift_sub (T d : ℕ) (f g : ℕ → ℝ) :
    laurentShift T d (f - g) = laurentShift T d f - laurentShift T d g := by
  funext i
  simp only [laurentShift, Pi.sub_apply]
  split_ifs <;> simp

/-- The Laurent shift commutes with scaling. -/
theorem laurentShift_smul (T d : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    laurentShift T d (c • f) = c • laurentShift T d f := by
  funext i
  simp only [laurentShift, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- A product of a field series and a profile series is the convolution with the widened profile
series. -/
theorem prodRow_eq_conv (L K : ℕ) (f p : ℕ → ℝ) :
    prodRow L K f p = laurentConv (2 * L) (2 * K + 1) f (laurentShift (2 * K) 1 p) := by
  funext n
  simp only [prodRow, laurentShift, laurentConv]
  by_cases h : 1 ≤ n ∧ n - 1 < 2 * (2 * L + 2 * K) + 1
  · rw [ite_eq_left h]
    refine sum_congr rfl fun i _ ↦ ?_
    congr 1
    by_cases h1 : i ≤ n - 1 ∧ n - 1 - i < 2 * (2 * K) + 1
    · rw [ite_eq_left h1, ite_eq_left (by omega), ite_eq_left (by omega),
        show n - i - 1 = n - 1 - i by omega]
    · rw [ite_eq_right h1]
      split_ifs <;> first | rfl | (exfalso; omega)
  · rw [ite_eq_right h]
    refine (sum_eq_zero fun i hi ↦ ?_).symm
    have := mem_range.mp hi
    split_ifs <;> first | (exfalso; omega) | simp

/-! ### Parities of the field series -/

/-- The difference of two rows of the parity `r` has the parity `r`. -/
theorem hasLaurentParity_sub_of {r : ℕ} {f g : ℕ → ℝ} (hf : HasLaurentParity r f)
    (hg : HasLaurentParity r g) : HasLaurentParity r (f - g) := by
  intro i hi
  by_cases h : f i = 0
  · exact hg i fun h' ↦ hi (by simp [h, h'])
  · exact hf i h

/-! ### The exact rows of the products -/

/-- The exact profile combinations `G` (the kernel combinations are within their errors of
`2^55 · 2^5` times them). -/
def resGEx (β : ℝ) (g t : ℕ) : ℝ :=
  comboEx (fun v l ↦ 2 ^ 4 * resProfStage v l β) (fun n ↦ resNodeConst n β) g t / 2 ^ 5

/-- The Laurent offset of the padded field row `p` in the products of the component `k`: its
compact slot `i` is the Laurent slot `2i + xOff k p - 1`. -/
def xOff (k p : ℕ) : ℕ := if fLen p = 301 then 1 else if Nat.beq k 2 then 2 else 0

/-- The field series of length `301` have the parity `0` and those of length `300` the
parity `1`. -/
theorem fLen_fieldSeriesPar (p : ℕ) :
    (fLen p = 301 ∧ fieldSeriesPar p = 0) ∨ (fLen p = 300 ∧ fieldSeriesPar p = 1) := by
  unfold fLen fieldSeriesPar
  by_cases h : 8 ≤ p ∧ p ≤ 12
  · left
    have : (Nat.ble 8 p && Nat.ble p 12) = true := by simp [Nat.ble_eq, h.1, h.2]
    rw [this, ite_eq_left h]
    exact ⟨rfl, rfl⟩
  · right
    have : (Nat.ble 8 p && Nat.ble p 12) = false := by
      rw [Bool.eq_false_iff]
      intro e
      simp only [Bool.and_eq_true, Nat.ble_eq] at e
      exact h e
    rw [this, ite_eq_right h]
    exact ⟨rfl, rfl⟩

/-- The Laurent offsets are at most `2`. -/
theorem xOff_le (k p : ℕ) : xOff k p ≤ 2 := by
  unfold xOff; split_ifs <;> omega

/-- The Laurent offset of a padded field row has the parity of its field series. -/
theorem xOff_par (k p : ℕ) : (xOff k p + 1) % 2 = fieldSeriesPar p := by
  unfold xOff
  rcases fLen_fieldSeriesPar p with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ite_eq_left h1, h2]
  · rw [ite_eq_right (by omega), h2]
    split_ifs <;> rfl

/-- The parities of the profile combinations are `0` or `1`. -/
theorem comboPar_lt (g : ℕ) : comboPar g < 2 := by
  unfold comboPar; split_ifs <;> omega

/-- The exact combinations in compact slots. -/
theorem resGEx_eq (β : ℝ) {g : ℕ} (hg : g < 14) (j : ℕ) :
    resGEx β g j = if 2 * j + comboPar g ≤ 602 then comboRowEx β g (2 * j + comboPar g)
      else 0 := by
  rw [resGEx, comboEx_scaled_eq β hg j]
  split_ifs with h
  · rfl
  · exact comboRowEx_eq_zero_of_lt β hg (by omega)

/-! ### The analytic residual rows as the products of the kernel -/

/-- Widening a difference of rows widens each. -/
theorem widenRow_sub (L K : ℕ) (f g : ℕ → ℝ) :
    widenRow L K (f - g) = widenRow L K f - widenRow L K g :=
  laurentShift_sub _ _ f g

/-- Widening a sum of rows widens each. -/
theorem widenRow_add (L K : ℕ) (f g : ℕ → ℝ) :
    widenRow L K (f + g) = widenRow L K f + widenRow L K g :=
  laurentShift_add _ _ f g

end NavierStokes.Nonuniqueness.Determinant
