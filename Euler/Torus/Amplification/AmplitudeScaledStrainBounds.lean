/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/AmplitudeScaledStrainBounds.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Amplification.AmplitudeReferenceRows

/-!
# The scaled entries of the gradient are bounded and close to their reference values

Each scaled entry of the older gradient `B` is within `δ` of its reference value, and each scaled
entry of `B + S σratio E₂ ⊗ E₁`, the gradient of the new wave without its error term, within `3Tδ`.
`TorusEuler.MovingAmplitude.scaledStrainEntries_sub_ref_le` is the second bound, for an orthonormal
frame, `‖B‖ ≤ δ`, `|2S B₁₂ - 1| ≤ δ`, `|2S B₃₂ - ε| ≤ δ`, `|σratio - 1| ≤ 2Tδ` and `S, T ≥ 1`.
`Euler.Torus.Amplification.AmplitudePolynomialBounds` and
`Euler.Torus.Amplification.GrowingCouplingComparison` use it, the second for the couplings of the
new frame.

## Motivation

The proof of Lemma 2.3 of the paper (Section 2.2) writes the older gradient `B` and the gradient
seen by the new wave in the frame of the preceding wave, in normalized time, and compares their
entries with reference values: constant couplings and no other entry. How far are the scaled
entries from the reference ones, in terms of the error `δ` of (2.4)? This module gives these
bounds for the gradient without its error term `E`. They feed the polynomial estimate of the
amplitude matrix, which enters the comparison of every later wave with the reference solution in
the proof of Theorem 1.1.

## The idea

In normalized time the error `δ` bounds the norm of `B`, the deviation of `2S B₁₂` from one and
the deviation of `2S B₃₂` from `ε`. An entry of an operator in an orthonormal frame is at most its
norm. So seven of the nine scaled entries of `B` are at most `δ`, and the scaled couplings
`S B₁₂` and `S B₃₂` are within `δ` of `1/2` and `ε/2`. The gradient without `E` is `B` plus the
shear `S σratio E₂ ⊗ E₁`, where `σratio` is the strength of the preceding wave divided by its
value at activation. It differs from `B` in one entry, whose scaled value is `σratio` plus an
entry of `B` divided by `S`. Since `|σratio - 1| ≤ 2Tδ`, this entry is within `3Tδ` of one. The
reference entries are at most one in absolute value, so all scaled entries are at most two as
soon as `3Tδ ≤ 1`. Lean numbers the vectors of the frame from zero: the entry `B₁₂` of the paper
is `entry e B 0 1` and `B₃₂` is `entry e B 2 1`.

## Main results

* **lemma** `TorusEuler.MovingAmplitude.scaledOlderEntries_sub_ref_le`: for real entries `b` and
  numbers with `δ ≥ 0`, `S ≥ 1`, `|b i j| ≤ δ` for all `i, j`, `|2S b₁₂ - 1| ≤ δ` and
  `|2S b₃₂ - ε| ≤ δ`: every scaled entry of `b` is within `δ` of its reference value.
* **lemma** `TorusEuler.MovingAmplitude.scaledOlderStrainEntries_sub_ref_le`: the same for the
  entries, in any orthonormal frame, of an operator `B` with `‖B‖ ≤ δ`.
* **lemma** `TorusEuler.MovingAmplitude.scaledStrainEntries_sub_ref_le`: if moreover `T ≥ 1` and
  `|σratio - 1| ≤ 2Tδ`, every scaled entry of `B + S σratio E₂ ⊗ E₁` is within `3Tδ` of the
  reference value for the full gradient.
* **lemma** `TorusEuler.MovingAmplitude.referenceScaledEntries_abs_le_one`: for `0 ≤ ε ≤ 1` all
  reference entries are at most one in absolute value.
* **lemma** `TorusEuler.MovingAmplitude.scaledEntries_abs_le_two`: under the hypotheses of the
  third lemma, with `0 ≤ ε ≤ 1` and `3Tδ ≤ 1`, all scaled entries of `B` and of
  `B + S σratio E₂ ⊗ E₁` are at most two in absolute value.

## Relations

The scaling `TorusEuler.MovingAmplitude.scaledEntries` and the reference entries
`TorusEuler.MovingAmplitude.referenceScaledOlderEntries` and
`TorusEuler.MovingAmplitude.referenceScaledStrainEntries` are defined in
`Euler.Torus.Amplification.AmplitudeReferenceRows`. The entries `TorusEuler.MovingWaveVector.entry`
of an operator in a frame, the gradient `TorusEuler.MovingWaveVector.strain`, its entries
`TorusEuler.MovingWaveVector.entry_strain` and the bound
`TorusEuler.MovingWaveVector.coefficient_abs_le_norm` are from
`Euler.Torus.Amplification.MovingCoordinateWaveVector`.

`TorusEuler.MovingAmplitude.errorOperator_le_on_normalized_window`
(`Euler.Torus.Amplification.AmplitudePolynomialBounds`) uses the last four lemmas for the
eighteen entry inputs of the amplitude matrix.
`TorusEuler.GrowingCoupling.normalized_couplings_sub_reference_le`
(`Euler.Torus.Amplification.GrowingCouplingComparison`) uses `scaledStrainEntries_sub_ref_le` for
the couplings of the new frame.

## What stays open

The error term `E` of the gradient is zero in these statements. Its contribution is bounded in
`Euler.Torus.Amplification.AmplitudeStrainError` for the amplitude matrix and by
`TorusEuler.GrowingCoupling.normalized_couplings_strain_error` for the couplings. The bounds on
`B` and on the two couplings are hypotheses here; they are the fields `older_bound`,
`first_coupling` and `third_coupling` of `TorusEuler.MovingWaveVector.AmplificationWindow`. The
bound on `σratio` is `TorusEuler.MovingWaveVector.strengthRatio_bound`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace TorusEuler.MovingAmplitude

open MovingWaveVector

private theorem entry_strain_zero {e : Fin 3 → Space} (he : Orthonormal ℝ e)
    (B : Space →L[ℝ] Space) (S σratio : ℝ) (i j : Fin 3) :
    entry e (strain e B 0 S σratio) i j =
      entry e B i j + (if i = 1 ∧ j = 0 then S * σratio else 0) := by
  simpa only [entry, zero_apply, inner_zero_right, add_zero] using entry_strain he B 0 S σratio i j

private theorem scaledEntries_strain_zero {e : Fin 3 → Space} (he : Orthonormal ℝ e)
    (B : Space →L[ℝ] Space) {S σratio : ℝ} (hS : S ≠ 0) (i j : Fin 3) :
    scaledEntries (entry e (strain e B 0 S σratio)) S i j =
      scaledEntries (entry e B) S i j + (if i = 1 ∧ j = 0 then σratio else 0) := by
  fin_cases i <;> fin_cases j <;>
    simp [scaledEntries, entry_strain_zero he, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  field_simp

private theorem referenceScaledStrainEntries_eq (ε : ℝ) (i j : Fin 3) :
    referenceScaledStrainEntries ε i j =
      referenceScaledOlderEntries ε i j + (if i = 1 ∧ j = 0 then 1 else 0) := by
  fin_cases i <;> fin_cases j <;>
    simp [referenceScaledStrainEntries, referenceScaledOlderEntries, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]

/-- The normalized bounds on the older gradient and its two selected
couplings control every scaled older entry.

Let `b` be real entries and let `δ ≥ 0`, `S ≥ 1`. If `|b i j| ≤ δ` for all `i` and `j`,
`|2 S b 0 1 - 1| ≤ δ` and `|2 S b 2 1 - ε| ≤ δ`, then each entry of `scaledEntries b S` is within
`δ` of the corresponding entry of `referenceScaledOlderEntries ε`.
`scaledOlderStrainEntries_sub_ref_le` applies this to the entries of an operator. The proof goes
through the nine entries: seven are bounded by `δ` directly, and the two scaled couplings are
within `δ/2` of `1/2` and `ε/2`. -/
theorem scaledOlderEntries_sub_ref_le {b : Entries} {ε δ S : ℝ}
    (hδ : 0 ≤ δ) (hS : 1 ≤ S) (hb : ∀ i j, |b i j| ≤ δ)
    (h12 : |2 * S * b 0 1 - 1| ≤ δ) (h32 : |2 * S * b 2 1 - ε| ≤ δ) (i j : Fin 3) :
    |scaledEntries b S i j - referenceScaledOlderEntries ε i j| ≤ δ := by
  have h01 : |S * b 0 1 - (2 : ℝ)⁻¹| ≤ δ := by
    rw [← one_div, abs_le]
    rw [abs_le] at h12
    constructor <;> linarith [h12.1, h12.2]
  have h21 : |S * b 2 1 - ε / 2| ≤ δ := by
    rw [abs_le] at h32 ⊢
    constructor <;> linarith [h32.1, h32.2]
  have h10 : |b 1 0 / S| ≤ δ := by
    rw [abs_div, abs_of_nonneg (zero_le_one.trans hS)]
    exact (div_le_self (abs_nonneg _) hS).trans (hb 1 0)
  fin_cases i <;> fin_cases j <;>
    simp only [scaledEntries, referenceScaledOlderEntries, Matrix.of_apply, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_div, sub_zero] <;>
    first | exact hb _ _ | assumption

/-- The bounds on the older gradient supply its scaled coefficient errors.

Let `e` be an orthonormal frame and `B` an operator with `‖B‖ ≤ δ`, and let `S ≥ 1`. If the two
couplings satisfy `|2 S B₁₂ - 1| ≤ δ` and `|2 S B₃₂ - ε| ≤ δ` (the entries `entry e B 0 1` and
`entry e B 2 1`), then each scaled entry of `B` in the frame is within `δ` of the corresponding
entry of `referenceScaledOlderEntries ε`. The hypotheses are the bounds that the error `δ` of
(2.4) gives in normalized time. `errorOperator_le_on_normalized_window` uses the lemma for the
nine entry inputs of the older gradient. The proof is `scaledOlderEntries_sub_ref_le`, since every
entry of `B` is at most `‖B‖` in absolute value. -/
theorem scaledOlderStrainEntries_sub_ref_le {e : Fin 3 → Space} (he : Orthonormal ℝ e)
    (B : Space →L[ℝ] Space) {ε δ S : ℝ} (hδ : 0 ≤ δ) (hS : 1 ≤ S) (hB : ‖B‖ ≤ δ)
    (h12 : |2 * S * entry e B 0 1 - 1| ≤ δ) (h32 : |2 * S * entry e B 2 1 - ε| ≤ δ)
    (i j : Fin 3) : |scaledEntries (entry e B) S i j - referenceScaledOlderEntries ε i j| ≤ δ :=
  scaledOlderEntries_sub_ref_le hδ hS (fun i j => (coefficient_abs_le_norm he B i j).trans hB)
    h12 h32 i j

/-- The full scaled strain with the additional error omitted differs from the
older strain in one entry. Thus the reference error is at most `3*T*δ`.

Under the hypotheses of `scaledOlderStrainEntries_sub_ref_le`, let `T ≥ 1` and
`|σratio - 1| ≤ 2 T δ`. Then each scaled entry of the gradient `strain e B 0 S σratio`, which is
`B + S σratio E₂ ⊗ E₁`, is within `3 T δ` of the corresponding entry of
`referenceScaledStrainEntries ε`. The bound on `σratio` is the variation of the strength of the
preceding wave on the window (`MovingWaveVector.strengthRatio_bound`).
`errorOperator_le_on_normalized_window` and
`GrowingCoupling.normalized_couplings_sub_reference_le` use the lemma. The proof: the scaled
shear entry is `σratio` plus a scaled entry of `B`, and all other entries are those of `B`. -/
theorem scaledStrainEntries_sub_ref_le {e : Fin 3 → Space} (he : Orthonormal ℝ e)
    (B : Space →L[ℝ] Space) {ε T δ S σratio : ℝ}
    (hδ : 0 ≤ δ) (hT : 1 ≤ T) (hS : 1 ≤ S) (hB : ‖B‖ ≤ δ)
    (h12 : |2 * S * entry e B 0 1 - 1| ≤ δ) (h32 : |2 * S * entry e B 2 1 - ε| ≤ δ)
    (hσ : |σratio - 1| ≤ 2 * T * δ) (i j : Fin 3) :
    |scaledEntries (entry e (strain e B 0 S σratio)) S i j -
      referenceScaledStrainEntries ε i j| ≤ 3 * T * δ := by
  have hS₀ : 0 < S := zero_lt_one.trans_le hS
  have h := scaledOlderStrainEntries_sub_ref_le he B hδ hS hB h12 h32 i j
  have hTδ : δ ≤ T * δ := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hT hδ
  rw [scaledEntries_strain_zero he B hS₀.ne', referenceScaledStrainEntries_eq]
  by_cases h₀ : i = 1 ∧ j = 0
  · simp only [ite_eq_left h₀]
    rw [show ∀ a b : ℝ, a + σratio - (b + 1) = (a - b) + (σratio - 1) by intros; ring]
    exact (abs_add_le _ _).trans ((add_le_add h hσ).trans (by linarith))
  · simp only [ite_eq_right h₀, add_zero]
    exact h.trans (by linarith)

/-- Each of the two reference strains has every scaled entry in the unit box: for `0 ≤ ε ≤ 1`,
all entries of `referenceScaledOlderEntries ε` and of `referenceScaledStrainEntries ε` are at most
one in absolute value. The entries are `0`, `1/2`, `ε/2` and `1`. -/
theorem referenceScaledEntries_abs_le_one {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (i j : Fin 3) :
    |referenceScaledOlderEntries ε i j| ≤ 1 ∧ |referenceScaledStrainEntries ε i j| ≤ 1 := by
  have h : |ε / 2| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; linarith
  fin_cases i <;> fin_cases j <;>
    norm_num [referenceScaledOlderEntries, referenceScaledStrainEntries, Fin.zero_eta,
      Fin.mk_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, h]

/-- Under the manuscript's coefficient smallness, both input strains belong
to a box of radius two in scaled entries.

Under the hypotheses of `scaledStrainEntries_sub_ref_le`, with `0 ≤ ε ≤ 1` and `3 T δ ≤ 1`, every
scaled entry of `B` and every scaled entry of `strain e B 0 S σratio` is at most two in absolute
value. `errorOperator_le_on_normalized_window` uses this for the size of the entry inputs of the
amplitude matrix. The proof adds the distance to the reference entries, at most one, to their
size, at most one (`referenceScaledEntries_abs_le_one`). -/
theorem scaledEntries_abs_le_two {e : Fin 3 → Space} (he : Orthonormal ℝ e)
    (B : Space →L[ℝ] Space) {ε T δ S σratio : ℝ}
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (hδ : 0 ≤ δ) (hT : 1 ≤ T) (hS : 1 ≤ S)
    (hB : ‖B‖ ≤ δ) (h12 : |2 * S * entry e B 0 1 - 1| ≤ δ)
    (h32 : |2 * S * entry e B 2 1 - ε| ≤ δ) (hσ : |σratio - 1| ≤ 2 * T * δ)
    (hsmall : 3 * T * δ ≤ 1) (i j : Fin 3) :
    |scaledEntries (entry e B) S i j| ≤ 2 ∧
      |scaledEntries (entry e (strain e B 0 S σratio)) S i j| ≤ 2 := by
  obtain ⟨hb, hA⟩ := referenceScaledEntries_abs_le_one hε₀ hε₁ i j
  have ho := scaledOlderStrainEntries_sub_ref_le he B hδ hS hB h12 h32 i j
  have hs := scaledStrainEntries_sub_ref_le he B hδ hT hS hB h12 h32 hσ i j
  have hδ₁ : δ ≤ 1 := by
    have hTδ : δ ≤ T * δ := by simpa using mul_le_mul_of_nonneg_right hT hδ
    linarith
  have habs {a b : ℝ} (hd : |a - b| ≤ 1) (hb : |b| ≤ 1) : |a| ≤ 2 := by
    simpa only [sub_add_cancel, one_add_one_eq_two] using
      (abs_add_le (a - b) b).trans (add_le_add hd hb)
  exact ⟨habs (ho.trans hδ₁) hb, habs (hs.trans hsmall) hA⟩

end TorusEuler.MovingAmplitude
