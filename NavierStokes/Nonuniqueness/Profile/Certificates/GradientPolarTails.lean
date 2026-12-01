/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.GradientConversion
public import NavierStokes.Nonuniqueness.Profile.Certificates.AngularConversionRows
public import CAS.Numerics.Tactic

-- Runtime producers for cega [fast] when cega.nativeCertificates is enabled.
meta import NavierStokes.Nonuniqueness.Profile.GradientConversion -- shake: keep

/-!
# The angular coefficients of the gradient certificate

The kernel checks that every `polarDivisor l` divides `polarScale` (`polarScaleCheck_eq`) and the
recurrence and bounds of the stored polar tails (`polarTailCheck_all`). Then the stored tails are
the sums `polarTail` (`polarTailStored_eq`), the numerators are bounded
(`radialCoef_lt`, `polarCoef_lt`, `polarSuffixCoef_lt`), `radialCoef` is the conversion numerator
(`radialCoef_eq`), and `polarSuffixCoef` is the weighted tail sum of the entry `(2, 2)`
(`polarSuffixCoef_eq`).
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open CAS.Numerics Finset

/-- Every `2(2l+2)(2l+3)`, `l < 150`, divides the common natural denominator
`polarScale`; the checked remainders modulo all these divisors vanish. -/
theorem polarScaleCheck_eq : polarScaleCheck = true := by
  decide +kernel

/-- For each tail index `u ≤ 150` and mode `l < 150`, stored `1040`-bit tails vanish at
`u=150` and otherwise satisfy `T(l,u)=T(l,u+1)+2(u+1) polarCoef l (u+1)`.
The same checks bound `radialCoef`, `polarCoef` and `polarSuffixCoef` strictly by
`2^600`, `2^1029` and `2^1030`, respectively. -/
theorem polarTailCheck_all (u : Fin 151) : polarTailCheck u = true := by
  revert u
  cega [fast, batch := 16]

/-- The integer polar multiplier clears its mode denominator exactly:
`2(2l+2)(2l+3) * polarWeight l = polarScale` for `l < 150`. -/
theorem polarDivisor_mul_polarWeight {l : ℕ} (hl : l < 150) :
    polarDivisor l * polarWeight l = polarScale := by
  have h := Nat.eq_of_beq_eq_true (natAll_spec polarScaleCheck_eq hl)
  exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)

private theorem polarTailCheck_spec {l u : ℕ} (hl : l < 150) (hu : u ≤ 150) :
    (cond (Nat.beq u 150) (Nat.beq (polarTailStored l u) 0)
        (Nat.beq (polarTailStored l u) (Nat.add (polarTailStored l (u + 1))
          (Nat.mul (Nat.mul 2 (u + 1)) (polarCoef l (u + 1)))))) = true ∧
      radialCoef l u < 2 ^ 600 ∧ polarCoef l u < 2 ^ 1029 ∧ polarSuffixCoef l u < 2 ^ 1030 := by
  have h0 := polarTailCheck_all ⟨u, by omega⟩
  simp only [polarTailCheck] at h0
  have h := natAll_spec h0 hl
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, Nat.blt_eq.mp h2, Nat.blt_eq.mp h3, Nat.blt_eq.mp h4⟩

/-- At modes `l < 150` and output indices `u ≤ 150`, the natural radial conversion
numerator over `2^600` is strictly below `2^600`. -/
theorem radialCoef_lt {l u : ℕ} (hl : l < 150) (hu : u ≤ 150) : radialCoef l u < 2 ^ 600 :=
  (polarTailCheck_spec hl hu).2.1

/-- At modes `l < 150` and output indices `u ≤ 150`, the natural polar conversion
numerator, with common denominator `polarScale * 2^600`, is strictly below `2^1029`. -/
theorem polarCoef_lt {l u : ℕ} (hl : l < 150) (hu : u ≤ 150) : polarCoef l u < 2 ^ 1029 :=
  (polarTailCheck_spec hl hu).2.2.1

/-- The natural polar-tail weight for angular frequency `2u` in gradient entry `(2,2)`
is strictly below `2^1030`, for `l < 150` and `u ≤ 150`. -/
theorem polarSuffixCoef_lt {l u : ℕ} (hl : l < 150) (hu : u ≤ 150) :
    polarSuffixCoef l u < 2 ^ 1030 :=
  (polarTailCheck_spec hl hu).2.2.2

/-- For `l < 150` and `u ≤ 150`, the stored tail is the exact integer sum
`∑ (u < j ≤ 150), 2j * polarCoef l j`; in particular the terminal tail `u=150` is zero. -/
theorem polarTailStored_eq {l u : ℕ} (hl : l < 150) (hu : u ≤ 150) :
    polarTailStored l u = polarTail l u := by
  obtain ⟨t, rfl⟩ : ∃ t, u = 150 - t := ⟨150 - u, by omega⟩
  induction t with
  | zero =>
    have h := (polarTailCheck_spec hl hu).1
    simp only [Nat.sub_zero, show Nat.beq 150 150 = true from rfl, Bool.cond_true] at h
    rw [Nat.sub_zero, Nat.eq_of_beq_eq_true h, polarTail, Ioc_self, sum_empty]
  | succ t ih =>
    by_cases ht : t < 150
    · have h := (polarTailCheck_spec hl hu).1
      have hne : Nat.beq (150 - (t + 1)) 150 = false :=
        Bool.eq_false_iff.mpr fun e ↦ by have := Nat.eq_of_beq_eq_true e; omega
      rw [hne, Bool.cond_false] at h
      have h' := Nat.eq_of_beq_eq_true h
      have hs : 150 - (t + 1) + 1 = 150 - t := by omega
      rw [hs, ih (by omega)] at h'
      rw [h', polarTail, polarTail, Nat.add_eq, Nat.mul_eq, Nat.mul_eq]
      rw [← Finset.insert_Ioc_add_one_left_eq_Ioc (by omega : 150 - (t + 1) < 150), hs,
        sum_insert (by simp)]
      ring
    · have : 150 - (t + 1) = 150 - t := by omega
      rw [this] at hu ⊢
      exact ih hu

/-- For `l < 150` and every natural output index `j`, the fast radial conversion coefficient
is the exact numerator of the `cos(2jθ)` coefficient of `P_(2l+2)(cos θ)` over `2^600`.
Both numerators vanish beyond the mode's last frequency, `j > l + 1`. -/
theorem radialCoef_eq {l j : ℕ} (hl : l < 150) :
    radialCoef l j = conversionNumerator 150 l j := by
  by_cases hj : j ≤ l + 1
  · exact conversionNumeratorFast_eq (fun n hn ↦ centralBinomLiteral_check ⟨n, hn⟩) (by omega)
  · unfold radialCoef conversionNumeratorFast conversionNumerator
    rw [show Nat.ble j (l + 1) = false from
      Bool.eq_false_iff.mpr fun e ↦ hj (Nat.ble_eq.mp e), Bool.cond_false]
    simp [hj]

/-- The polar weight of the entry `(2, 2)`: `∑_j c'(u, j) 2 j polarCoef l j` with
`c'(u, j) = [1 ≤ u ≤ j] + [u < j]`. -/
theorem polarSuffixCoef_eq {l u : ℕ} (hl : l < 150) (hu : u ≤ 150) :
    polarSuffixCoef l u = ∑ j ∈ range 151,
      ((if 1 ≤ u ∧ u ≤ j then 1 else 0) + (if u < j then 1 else 0)) * (2 * j * polarCoef l j) := by
  have htail : ∀ v ≤ 150,
      polarTail l v = ∑ j ∈ range 151, (if v < j then 1 else 0) * (2 * j * polarCoef l j) := by
    intro v hv
    simp only [ite_mul, one_mul, zero_mul]
    rw [polarTail, ← sum_filter, range_eq_Ico]
    refine sum_congr ?_ fun j _ ↦ rfl
    ext j
    simp only [mem_Ioc, mem_filter, mem_Ico]
    omega
  simp only [add_mul, sum_add_distrib]
  rw [← htail u hu]
  change polarSuffixCoefOf (polarTailRow u) l u = _
  unfold polarSuffixCoefOf
  rw [show slot 1040 l (polarTailRow u) = polarTail l u from polarTailStored_eq hl hu]
  by_cases h0 : u = 0
  · subst h0
    simp
  · rw [show Nat.beq u 0 = false from Bool.eq_false_iff.mpr fun e ↦ h0 (Nat.eq_of_beq_eq_true e),
      Bool.cond_false, Nat.add_eq, Nat.mul_eq, Nat.mul_eq, Nat.mul_eq]
    rw [← Finset.sum_erase_add _ _ (mem_range.mpr (by omega : u < 151)),
      ite_eq_left (show 1 ≤ u ∧ u ≤ u from ⟨by omega, le_refl u⟩), one_mul]
    rw [sum_congr rfl fun j hj ↦ show (if 1 ≤ u ∧ u ≤ j then 1 else 0) * (2 * j * polarCoef l j)
        = (if u < j then 1 else 0) * (2 * j * polarCoef l j) by
      have hju : j ≠ u := ne_of_mem_erase hj
      by_cases h : u < j
      · rw [ite_eq_left (show 1 ≤ u ∧ u ≤ j from ⟨by omega, h.le⟩), ite_eq_left h]
      · rw [ite_eq_right (by omega), ite_eq_right h]]
    have he : ∑ j ∈ (range 151).erase u, (if u < j then 1 else 0) * (2 * j * polarCoef l j) =
        polarTail l u := by
      rw [htail u hu, ← Finset.sum_erase_add _ _ (mem_range.mpr (by omega : u < 151)),
        ite_eq_right (lt_irrefl u), zero_mul, add_zero]
    rw [he]
    ring

end NavierStokes.SpectralProfile
