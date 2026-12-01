/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualLaurent

/-!
# Symmetry and parity of the residual rows

The rows of the velocity residual at a node have the shape of their kind (symmetric for the
radial cosine series, antisymmetric for the polar and azimuthal sine series) and frequencies of
one parity on the window `2L + 2K + 1` (`residualRow0_shape`, `residualRow1_shape`,
`residualRow2_shape`): the hypotheses of the quarter sine rule that pairs two of them by the
convolution of their coefficients.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open PDE.Analysis Finset NavierStokes.SpectralProfile FiniteRank FiniteRank.OddCoefficients

variable {M L N K : ℕ} (B : OddCoefficients M L) (A : CandidateCoefficients N K)

private theorem hasLaurentParity_cosRow : HasLaurentParity 0 cosRow :=
  hasLaurentParity_cosLaurent_of (by omega) _

/-! ### Field series -/

/-- The radial drift/Laplacian row is symmetric about `2*L` and supported at odd positions, so its
compact coefficients have a single parity. -/
theorem fieldF_zero_shape (β : ℝ) :
    IsLaurentSymm (2 * L) (fieldF B 0 β) ∧ HasLaurentParity 1 (fieldF B 0 β) := by
  rw [fieldF_zero]
  exact ⟨IsLaurentSymm.rowCombination (fun l ↦ isLaurentSymm_scalarLaurent l) _,
    HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_scalarLaurent l) _⟩

/-- The polar drift/Laplacian row is antisymmetric about `2*L` and supported at odd positions. -/
theorem fieldF_one_shape (β : ℝ) :
    IsLaurentAnti (2 * L) (fieldF B 1 β) ∧ HasLaurentParity 1 (fieldF B 1 β) := by
  rw [fieldF_one]
  exact ⟨IsLaurentAnti.rowCombination (fun l ↦ isLaurentAnti_polarLaurent l) _,
    HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_polarLaurent l) _⟩

/-- The azimuthal drift/Laplacian row, including its swirl-Laplacian term, is antisymmetric about
`2*L` and supported at even positions. -/
theorem fieldF_two_shape (β : ℝ) :
    IsLaurentAnti (2 * L) (fieldF B 2 β) ∧ HasLaurentParity 0 (fieldF B 2 β) := by
  rw [fieldF_two]
  exact ⟨(IsLaurentAnti.rowCombination (fun l ↦ isLaurentAnti_swirlLaurent l) _).add
      (IsLaurentAnti.smul (IsLaurentAnti.rowCombination
      (fun l ↦ isLaurentAnti_swirlLapLaurent l) _) _),
    (HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_swirlLaurent l) _).add
      (HasLaurentParity.smul (HasLaurentParity.rowCombination
        (fun l ↦ hasLaurentParity_swirlLapLaurent l) _) _)⟩

/-- The radial odd field velocity row has only odd coefficient positions about the even center
`2*L`, independently of β. -/
theorem fieldU_zero_par (β : ℝ) : HasLaurentParity 1 (fieldU B 0 β) :=
  HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_scalarLaurent l) _
/-- The polar odd field velocity row has only odd coefficient positions about the even center `2*L`,
independently of β. -/
theorem fieldU_one_par (β : ℝ) : HasLaurentParity 1 (fieldU B 1 β) :=
  HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_polarLaurent l) _
/-- The azimuthal odd field velocity row has only even coefficient positions about the even center
`2*L`, independently of β. -/
theorem fieldU_two_par (β : ℝ) : HasLaurentParity 0 (fieldU B 2 β) :=
  HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_swirlLaurent l) _
/-- The radial odd field weighted β derivative row has only odd coefficient positions about the even
center `2*L`, independently of β. -/
theorem fieldW_zero_par (β : ℝ) : HasLaurentParity 1 (fieldW B 0 β) :=
  HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_scalarLaurent l) _
/-- The polar odd field weighted β derivative row has only odd coefficient positions about the even
center `2*L`, independently of β. -/
theorem fieldW_one_par (β : ℝ) : HasLaurentParity 1 (fieldW B 1 β) :=
  HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_polarLaurent l) _
/-- The azimuthal odd field weighted β derivative row has only even coefficient positions about the
even center `2*L`, independently of β. -/
theorem fieldW_two_par (β : ℝ) : HasLaurentParity 0 (fieldW B 2 β) :=
  HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_swirlLaurent l) _
/-- The radial odd field angular derivative row has only odd coefficient positions about the even
center `2*L`, independently of β. -/
theorem fieldDθ_zero_par (β : ℝ) : HasLaurentParity 1 (fieldDθ B 0 β) :=
  HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_polarLaurent l) _
/-- The polar odd field angular derivative row has only odd coefficient positions about the even
center `2*L`, independently of β. -/
theorem fieldDθ_one_par (β : ℝ) : HasLaurentParity 1 (fieldDθ B 1 β) :=
  HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_polarDerivLaurent l) _
/-- The azimuthal odd field angular derivative row has only even coefficient positions about the
even center `2*L`, independently of β. -/
theorem fieldDθ_two_par (β : ℝ) : HasLaurentParity 0 (fieldDθ B 2 β) :=
  HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_swirlDerivLaurent l) _
/-- The odd field's regularized swirl quotient has only odd angular frequencies, hence odd positions
about the even center `2*L`. -/
theorem fieldQ_par (β : ℝ) : HasLaurentParity 1 (fieldQ B β) :=
  HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_swirlDivLaurent l) _

/-! ### Profile series -/

/-- The radial candidate velocity row has only even coefficient positions about the even center
`2*K`, independently of β. -/
theorem profU_zero_par (β : ℝ) : HasLaurentParity 0 (profU A 0 β) :=
  HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_profScalarLaurent l) _
/-- The polar candidate velocity row has only even coefficient positions about the even center
`2*K`, independently of β. -/
theorem profU_one_par (β : ℝ) : HasLaurentParity 0 (profU A 1 β) :=
  HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_profPolarLaurent l) _
/-- The azimuthal candidate velocity row has only odd coefficient positions about the even center
`2*K`, independently of β. -/
theorem profU_two_par (β : ℝ) : HasLaurentParity 1 (profU A 2 β) :=
  HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_profSwirlLaurent l) _
/-- The radial candidate weighted β derivative row has only even coefficient positions about the
even center `2*K`, independently of β. -/
theorem profW_zero_par (β : ℝ) : HasLaurentParity 0 (profW A 0 β) :=
  HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_profScalarLaurent l) _
/-- The polar candidate weighted β derivative row has only even coefficient positions about the even
center `2*K`, independently of β. -/
theorem profW_one_par (β : ℝ) : HasLaurentParity 0 (profW A 1 β) :=
  HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_profPolarLaurent l) _
/-- The azimuthal candidate weighted β derivative row has only odd coefficient positions about the
even center `2*K`, independently of β. -/
theorem profW_two_par (β : ℝ) : HasLaurentParity 1 (profW A 2 β) :=
  HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_profSwirlLaurent l) _
/-- The radial candidate angular derivative row has only even coefficient positions about the even
center `2*K`, independently of β. -/
theorem profDθ_zero_par (β : ℝ) : HasLaurentParity 0 (profDθ A 0 β) :=
  HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_profScalarDerivLaurent l) _
/-- The polar candidate angular derivative row has only even coefficient positions about the even
center `2*K`, independently of β. -/
theorem profDθ_one_par (β : ℝ) : HasLaurentParity 0 (profDθ A 1 β) :=
  HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_profPolarDerivLaurent l) _
/-- The azimuthal candidate angular derivative row has only odd coefficient positions about the even
center `2*K`, independently of β. -/
theorem profDθ_two_par (β : ℝ) : HasLaurentParity 1 (profDθ A 2 β) :=
  HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_profSwirlDerivLaurent l) _
/-- Multiplying the candidate polar velocity row by `cos θ` leaves its coefficient positions even on
the widened odd-centered window; the two input position parities add under convolution. -/
theorem profCos_one_par (β : ℝ) : HasLaurentParity 0 (profCos A 1 β) :=
  (profU_one_par A β).conv hasLaurentParity_cosRow
/-- Multiplying the candidate swirl row by `cos θ` gives odd coefficient positions on the widened
window, from odd swirl and even cosine input positions. -/
theorem profCos_two_par (β : ℝ) : HasLaurentParity 1 (profCos A 2 β) :=
  (profU_two_par A β).conv hasLaurentParity_cosRow
/-- The candidate's regularized swirl quotient multiplied by `cos θ` has even coefficient positions
on its widened window. -/
theorem profCosQ_par (β : ℝ) : HasLaurentParity 0 (profCosQ A β) :=
  (HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_profSwirlQuotLaurent l) _).conv
    hasLaurentParity_cosRow

/-! ### Field shapes -/

/-- The radial velocity row is symmetric about `2*L`, as required by its cosine synthesis. -/
theorem fieldU_zero_symm (β : ℝ) : IsLaurentSymm (2 * L) (fieldU B 0 β) :=
  IsLaurentSymm.rowCombination (fun l ↦ isLaurentSymm_scalarLaurent l) _
/-- The polar velocity row is antisymmetric about `2*L`, as required by its sine synthesis. -/
theorem fieldU_one_anti (β : ℝ) : IsLaurentAnti (2 * L) (fieldU B 1 β) :=
  IsLaurentAnti.rowCombination (fun l ↦ isLaurentAnti_polarLaurent l) _
/-- The azimuthal velocity row is antisymmetric about `2*L`, as required by its sine synthesis. -/
theorem fieldU_two_anti (β : ℝ) : IsLaurentAnti (2 * L) (fieldU B 2 β) :=
  IsLaurentAnti.rowCombination (fun l ↦ isLaurentAnti_swirlLaurent l) _
/-- The radial weighted β-derivative row is symmetric about `2*L`, as required by its cosine
synthesis. -/
theorem fieldW_zero_symm (β : ℝ) : IsLaurentSymm (2 * L) (fieldW B 0 β) :=
  IsLaurentSymm.rowCombination (fun l ↦ isLaurentSymm_scalarLaurent l) _
/-- The polar weighted β-derivative row is antisymmetric about `2*L`, as required by its sine
synthesis. -/
theorem fieldW_one_anti (β : ℝ) : IsLaurentAnti (2 * L) (fieldW B 1 β) :=
  IsLaurentAnti.rowCombination (fun l ↦ isLaurentAnti_polarLaurent l) _
/-- The azimuthal weighted β-derivative row is antisymmetric about `2*L`, as required by its sine
synthesis. -/
theorem fieldW_two_anti (β : ℝ) : IsLaurentAnti (2 * L) (fieldW B 2 β) :=
  IsLaurentAnti.rowCombination (fun l ↦ isLaurentAnti_swirlLaurent l) _
/-- The radial angular-derivative row is antisymmetric about `2*L`, as required by its sine
synthesis. -/
theorem fieldDθ_zero_anti (β : ℝ) : IsLaurentAnti (2 * L) (fieldDθ B 0 β) :=
  IsLaurentAnti.rowCombination (fun l ↦ isLaurentAnti_polarLaurent l) _
/-- The polar angular-derivative row is symmetric about `2*L`, as required by its cosine synthesis.
-/
theorem fieldDθ_one_symm (β : ℝ) : IsLaurentSymm (2 * L) (fieldDθ B 1 β) :=
  IsLaurentSymm.rowCombination (fun l ↦ isLaurentSymm_polarDerivLaurent l) _
/-- The azimuthal angular-derivative row is symmetric about `2*L`, as required by its cosine
synthesis. -/
theorem fieldDθ_two_symm (β : ℝ) : IsLaurentSymm (2 * L) (fieldDθ B 2 β) :=
  IsLaurentSymm.rowCombination (fun l ↦ isLaurentSymm_swirlDerivLaurent l) _
/-- The odd field's regularized swirl quotient is a cosine row symmetric about `2*L`. -/
theorem fieldQ_symm (β : ℝ) : IsLaurentSymm (2 * L) (fieldQ B β) :=
  IsLaurentSymm.rowCombination (fun l ↦ isLaurentSymm_swirlDivLaurent l) _

/-! ### The residual rows -/

/-- A row symmetric on the window `2L` is symmetric on the window of the residual rows when
widened. -/
theorem isLaurentSymm_widenRow {f : ℕ → ℝ} (h : IsLaurentSymm (2 * L) f) :
    IsLaurentSymm (2 * L + 2 * K + 1) (widenRow L K f) := by
  have := h.shift (2 * K + 1); rwa [← add_assoc] at this

/-- A row antisymmetric on the window `2L` is antisymmetric on the window of the residual rows
when widened. -/
theorem isLaurentAnti_widenRow {f : ℕ → ℝ} (h : IsLaurentAnti (2 * L) f) :
    IsLaurentAnti (2 * L + 2 * K + 1) (widenRow L K f) := by
  have := h.shift (2 * K + 1); rwa [← add_assoc] at this

/-- Widening shifts the slots by `2K + 1`, which moves the parity of the slots accordingly. -/
theorem hasLaurentParity_widenRow {f : ℕ → ℝ} {r s : ℕ} (h : HasLaurentParity r f)
    (e : (r + (2 * K + 1)) % 2 = s) : HasLaurentParity s (widenRow L K f) := e ▸ h.shift _

/-- The parity of the slots of a product row from the parities of its two factors. -/
theorem hasLaurentParity_prodRow {f p : ℕ → ℝ} {r t s : ℕ} (hf : HasLaurentParity r f)
    (hp : HasLaurentParity t p) (e : ((r + t) % 2 + 1) % 2 = s) :
    HasLaurentParity s (prodRow L K f p) := e ▸ (hf.conv hp).shift _

/-- The parity of the slots of a cosine product row from the parities of its two factors. -/
theorem hasLaurentParity_prodCosRow {f p : ℕ → ℝ} {r t s : ℕ} (hf : HasLaurentParity r f)
    (hp : HasLaurentParity t p) (e : (r + t) % 2 = s) :
    HasLaurentParity s (prodCosRow L K f p) := e ▸ hf.conv hp

/-- The complete radial residual row is symmetric about `2*L+2*K+1` and has only even positions.
Every widened field term and field/profile product has this common shape. -/
theorem residualRow0_shape (β : ℝ) :
    IsLaurentSymm (2 * L + 2 * K + 1) (residualRow0 B A β) ∧
      HasLaurentParity 0 (residualRow0 B A β) := by
  have hp : ∀ {f p : ℕ → ℝ} {r t : ℕ}, HasLaurentParity r f → HasLaurentParity t p →
      (r + t) % 2 = 1 → HasLaurentParity 0 (prodRow L K f p) :=
    fun hf hp e ↦ hasLaurentParity_prodRow hf hp (by omega)
  refine ⟨?_, ?_⟩
  · unfold residualRow0
    refine ((((((isLaurentSymm_widenRow (fieldF_zero_shape B β).1).add
      (IsLaurentSymm.smul ?_ _)).add
      (IsLaurentSymm.smul ?_ _)).add (IsLaurentSymm.smul ?_ _)).add (IsLaurentSymm.smul ?_ _)).add
      (IsLaurentSymm.smul ?_ _)).add
      (IsLaurentSymm.smul ?_ _)
    all_goals
      first
      | exact ((IsLaurentSymm.conv (fieldW_zero_symm B β) (isLaurentSymm_profU_zero A β)).shift 1)
      | exact ((IsLaurentAnti.conv (fieldDθ_zero_anti B β) (isLaurentAnti_profU_one A β)).shift 1)
      | exact ((IsLaurentAnti.conv (fieldU_one_anti B β) (isLaurentAnti_profU_one A β)).shift 1)
      | exact ((IsLaurentAnti.conv (fieldU_two_anti B β) (isLaurentAnti_profU_two A β)).shift 1)
      | exact ((IsLaurentSymm.conv (fieldU_zero_symm B β) (isLaurentSymm_profW_zero A β)).shift 1)
      | exact ((IsLaurentAnti.conv (fieldU_one_anti B β) (isLaurentAnti_profDθ_zero A β)).shift 1)
  · unfold residualRow0
    refine ((((((hasLaurentParity_widenRow (fieldF_zero_shape B β).2 (by omega)).add
      (HasLaurentParity.smul ?_ _)).add
      (HasLaurentParity.smul ?_ _)).add (HasLaurentParity.smul ?_ _)).add
      (HasLaurentParity.smul ?_ _)).add (HasLaurentParity.smul ?_ _)).add
      (HasLaurentParity.smul ?_ _)
    · exact hp (fieldW_zero_par B β) (profU_zero_par A β) rfl
    · exact hp (fieldDθ_zero_par B β) (profU_one_par A β) rfl
    · exact hp (fieldU_one_par B β) (profU_one_par A β) rfl
    · exact hp (fieldU_two_par B β) (profU_two_par A β) rfl
    · exact hp (fieldU_zero_par B β) (profW_zero_par A β) rfl
    · exact hp (fieldU_one_par B β) (profDθ_zero_par A β) rfl

/-- The complete polar residual row is antisymmetric about `2*L+2*K+1` and has only even positions,
including the cosine-weighted quotient products. -/
theorem residualRow1_shape (β : ℝ) :
    IsLaurentAnti (2 * L + 2 * K + 1) (residualRow1 B A β) ∧
      HasLaurentParity 0 (residualRow1 B A β) := by
  have hp : ∀ {f p : ℕ → ℝ} {r t : ℕ}, HasLaurentParity r f → HasLaurentParity t p →
      (r + t) % 2 = 1 → HasLaurentParity 0 (prodRow L K f p) :=
    fun hf hp e ↦ hasLaurentParity_prodRow hf hp (by omega)
  have hc : ∀ {f p : ℕ → ℝ} {r t : ℕ}, HasLaurentParity r f → HasLaurentParity t p →
      (r + t) % 2 = 0 → HasLaurentParity 0 (prodCosRow L K f p) :=
    fun hf hp e ↦ hasLaurentParity_prodCosRow hf hp e
  refine ⟨?_, ?_⟩
  · unfold residualRow1
    refine (((((((isLaurentAnti_widenRow (fieldF_one_shape B β).1).add
      (IsLaurentAnti.smul ?_ _)).add
      (IsLaurentAnti.smul ?_ _)).add (IsLaurentAnti.smul ?_ _)).add (IsLaurentAnti.smul ?_ _)).add
      (IsLaurentAnti.smul ?_ _)).add
      (IsLaurentAnti.smul ?_ _)).add (IsLaurentAnti.smul ?_ _) |>.add (IsLaurentAnti.smul ?_ _)
    · exact (IsLaurentAnti.conv_symm (fieldW_one_anti B β) (isLaurentSymm_profU_zero A β)).shift 1
    · exact (IsLaurentSymm.conv_anti (fieldDθ_one_symm B β) (isLaurentAnti_profU_one A β)).shift 1
    · exact (IsLaurentSymm.conv_anti (fieldU_zero_symm B β) (isLaurentAnti_profU_one A β)).shift 1
    · have := IsLaurentSymm.conv_anti (fieldQ_symm B β) (isLaurentAnti_profCos_two A β)
      rwa [← add_assoc] at this
    · exact (IsLaurentSymm.conv_anti (fieldU_zero_symm B β) (isLaurentAnti_profW_one A β)).shift 1
    · exact (IsLaurentAnti.conv_symm (fieldU_one_anti B β) (isLaurentSymm_profDθ_one A β)).shift 1
    · exact (IsLaurentAnti.conv_symm (fieldU_one_anti B β) (isLaurentSymm_profU_zero A β)).shift 1
    · have := IsLaurentAnti.conv_symm (fieldU_two_anti B β) (isLaurentSymm_profCosQ A β)
      rwa [← add_assoc] at this
  · unfold residualRow1
    refine (((((((hasLaurentParity_widenRow (fieldF_one_shape B β).2 (by omega)).add
      (HasLaurentParity.smul ?_ _)).add
      (HasLaurentParity.smul ?_ _)).add (HasLaurentParity.smul ?_ _)).add
      (HasLaurentParity.smul ?_ _)).add (HasLaurentParity.smul ?_ _)).add
      (HasLaurentParity.smul ?_ _)).add (HasLaurentParity.smul ?_ _) |>.add
      (HasLaurentParity.smul ?_ _)
    · exact hp (fieldW_one_par B β) (profU_zero_par A β) rfl
    · exact hp (fieldDθ_one_par B β) (profU_one_par A β) rfl
    · exact hp (fieldU_zero_par B β) (profU_one_par A β) rfl
    · exact hc (fieldQ_par B β) (profCos_two_par A β) rfl
    · exact hp (fieldU_zero_par B β) (profW_one_par A β) rfl
    · exact hp (fieldU_one_par B β) (profDθ_one_par A β) rfl
    · exact hp (fieldU_one_par B β) (profU_zero_par A β) rfl
    · exact hc (fieldU_two_par B β) (profCosQ_par A β) rfl

/-- The complete azimuthal residual row is antisymmetric about `2*L+2*K+1` and has only odd
positions, allowing parity compaction before the sine-rule pairing. -/
theorem residualRow2_shape (β : ℝ) :
    IsLaurentAnti (2 * L + 2 * K + 1) (residualRow2 B A β) ∧
      HasLaurentParity 1 (residualRow2 B A β) := by
  have hp : ∀ {f p : ℕ → ℝ} {r t : ℕ}, HasLaurentParity r f → HasLaurentParity t p →
      (r + t) % 2 = 0 → HasLaurentParity 1 (prodRow L K f p) :=
    fun hf hp e ↦ hasLaurentParity_prodRow hf hp (by omega)
  have hc : ∀ {f p : ℕ → ℝ} {r t : ℕ}, HasLaurentParity r f → HasLaurentParity t p →
      (r + t) % 2 = 1 → HasLaurentParity 1 (prodCosRow L K f p) :=
    fun hf hp e ↦ hasLaurentParity_prodCosRow hf hp e
  refine ⟨?_, ?_⟩
  · unfold residualRow2
    refine (((((((isLaurentAnti_widenRow (fieldF_two_shape B β).1).add
      (IsLaurentAnti.smul ?_ _)).add
      (IsLaurentAnti.smul ?_ _)).add (IsLaurentAnti.smul ?_ _)).add (IsLaurentAnti.smul ?_ _)).add
      (IsLaurentAnti.smul ?_ _)).add
      (IsLaurentAnti.smul ?_ _)).add (IsLaurentAnti.smul ?_ _) |>.add (IsLaurentAnti.smul ?_ _)
    · exact (IsLaurentAnti.conv_symm (fieldW_two_anti B β) (isLaurentSymm_profU_zero A β)).shift 1
    · exact (IsLaurentSymm.conv_anti (fieldDθ_two_symm B β) (isLaurentAnti_profU_one A β)).shift 1
    · exact (IsLaurentSymm.conv_anti (fieldU_zero_symm B β) (isLaurentAnti_profU_two A β)).shift 1
    · have := IsLaurentAnti.conv_symm (fieldU_one_anti B β) (isLaurentSymm_profCosQ A β)
      rwa [← add_assoc] at this
    · exact (IsLaurentSymm.conv_anti (fieldU_zero_symm B β) (isLaurentAnti_profW_two A β)).shift 1
    · exact (IsLaurentAnti.conv_symm (fieldU_one_anti B β) (isLaurentSymm_profDθ_two A β)).shift 1
    · exact (IsLaurentAnti.conv_symm (fieldU_two_anti B β) (isLaurentSymm_profU_zero A β)).shift 1
    · have := IsLaurentSymm.conv_anti (fieldQ_symm B β) (isLaurentAnti_profCos_one A β)
      rwa [← add_assoc] at this
  · unfold residualRow2
    refine (((((((hasLaurentParity_widenRow (fieldF_two_shape B β).2 (by omega)).add
      (HasLaurentParity.smul ?_ _)).add
      (HasLaurentParity.smul ?_ _)).add (HasLaurentParity.smul ?_ _)).add
      (HasLaurentParity.smul ?_ _)).add (HasLaurentParity.smul ?_ _)).add
      (HasLaurentParity.smul ?_ _)).add (HasLaurentParity.smul ?_ _) |>.add
      (HasLaurentParity.smul ?_ _)
    · exact hp (fieldW_two_par B β) (profU_zero_par A β) rfl
    · exact hp (fieldDθ_two_par B β) (profU_one_par A β) rfl
    · exact hp (fieldU_zero_par B β) (profU_two_par A β) rfl
    · exact hc (fieldU_one_par B β) (profCosQ_par A β) rfl
    · exact hp (fieldU_zero_par B β) (profW_two_par A β) rfl
    · exact hp (fieldU_one_par B β) (profDθ_two_par A β) rfl
    · exact hp (fieldU_two_par B β) (profU_zero_par A β) rfl
    · exact hc (fieldQ_par B β) (profCos_one_par A β) rfl

end NavierStokes.Nonuniqueness.Determinant
