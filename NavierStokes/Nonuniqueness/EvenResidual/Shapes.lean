/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.ResidualLaurent
public import NavierStokes.Nonuniqueness.EvenResidual.PressureLaurent
public import NavierStokes.Nonuniqueness.Determinant.ResidualShapes

/-!
# Symmetry and parity of the rows of an even field

The rows of the velocity tables of the operator of an even field at a node have the shape of
their kind (symmetric for the radial cosine series, antisymmetric for the polar and azimuthal sine
series) and frequencies of one parity on the window `2L + 2K + 1`: the parities of the odd fields
exchanged, odd indices (even frequencies) for the radial and polar rows, even indices for the
azimuthal one (`evResidualRow0_shape`, `evResidualRow1_shape`, `evResidualRow2_shape`). The reduced
pressure rows are symmetric and antisymmetric of even indices on the window `2L`
(`evPressRow0_shape`, `evPressRow1_shape`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.EvenResidual

open PDE.Analysis Finset NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.FiniteRank (DecayingCoefficients rowCombination)
open NavierStokes.Nonuniqueness.Determinant (profScalarLaurent profScalarDerivLaurent
  profPolarLaurent profPolarDerivLaurent profSwirlLaurent profSwirlDerivLaurent
  profSwirlQuotLaurent profU profW profDθ profCos profCosQ prodRow widenRow prodCosRow
  isLaurentSymm_profScalarLaurent hasLaurentParity_profScalarLaurent
  isLaurentAnti_profPolarLaurent hasLaurentParity_profPolarLaurent isLaurentAnti_profSwirlLaurent
  hasLaurentParity_profSwirlLaurent isLaurentAnti_profScalarDerivLaurent
  hasLaurentParity_profScalarDerivLaurent isLaurentSymm_profPolarDerivLaurent
  hasLaurentParity_profPolarDerivLaurent isLaurentSymm_profSwirlDerivLaurent
  hasLaurentParity_profSwirlDerivLaurent isLaurentSymm_profSwirlQuotLaurent
  hasLaurentParity_profSwirlQuotLaurent isLaurentSymm_profU_zero isLaurentAnti_profU_one
  isLaurentAnti_profU_two isLaurentSymm_profW_zero isLaurentAnti_profW_one isLaurentAnti_profW_two
  isLaurentAnti_profDθ_zero isLaurentSymm_profDθ_one isLaurentSymm_profDθ_two
  isLaurentAnti_profCos_one isLaurentAnti_profCos_two isLaurentSymm_profCosQ profU_zero_par
  profU_one_par profU_two_par profW_zero_par profW_one_par profW_two_par profDθ_zero_par
  profDθ_one_par profDθ_two_par profCos_one_par profCos_two_par profCosQ_par
  isLaurentSymm_widenRow isLaurentAnti_widenRow hasLaurentParity_widenRow hasLaurentParity_prodRow
  hasLaurentParity_prodCosRow)
open NavierStokes.SpectralProfile (CandidateCoefficients)

variable {M L N K : ℕ} (B : DecayingCoefficients M L) (A : CandidateCoefficients N K)

/-- The even-field swirl angular-Laplacian row is antisymmetric about `2*L`, as required for sine
synthesis. -/
theorem isLaurentAnti_evenSwirlLapLaurent (l : Fin L) :
    IsLaurentAnti (2 * L) (evenSwirlLapLaurent L l) :=
  (isLaurentAnti_sum _ fun _ _ ↦ isLaurentAnti_sinLaurent _ _ _).add
    (isLaurentAnti_sinLaurent _ _ _)

/-- Only odd coefficient indices occur in the even-field swirl angular-Laplacian row; its center is
even, so these are the odd angular frequencies. -/
theorem hasLaurentParity_evenSwirlLapLaurent (l : Fin L) :
    HasLaurentParity 1 (evenSwirlLapLaurent L l) :=
  (hasLaurentParity_sum _ fun _ _ ↦ hasLaurentParity_sinLaurent_of (by omega) _).add
    (hasLaurentParity_sinLaurent_of (by omega) _)

/-! ### Field series -/

/-- The radial field-only residual is a symmetric cosine row on center `2*L`, supported on even
coefficient indices. -/
theorem evFieldF_zero_shape (β : ℝ) :
    IsLaurentSymm (2 * L) (evFieldF B 0 β) ∧ HasLaurentParity 0 (evFieldF B 0 β) := by
  rw [evFieldF_zero]
  exact ⟨FiniteRank.IsLaurentSymm.rowCombination (fun l ↦ isLaurentSymm_profScalarLaurent l) _,
    FiniteRank.HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_profScalarLaurent l) _⟩

/-- The polar field-only residual is an antisymmetric sine row on center `2*L`, supported on even
coefficient indices. -/
theorem evFieldF_one_shape (β : ℝ) :
    IsLaurentAnti (2 * L) (evFieldF B 1 β) ∧ HasLaurentParity 0 (evFieldF B 1 β) := by
  rw [evFieldF_one]
  exact ⟨FiniteRank.IsLaurentAnti.rowCombination (fun l ↦ isLaurentAnti_profPolarLaurent l) _,
    FiniteRank.HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_profPolarLaurent l) _⟩

/-- The swirl field-only residual is an antisymmetric sine row on center `2*L`, supported on odd
coefficient indices, including its separate angular-Laplacian correction. -/
theorem evFieldF_two_shape (β : ℝ) :
    IsLaurentAnti (2 * L) (evFieldF B 2 β) ∧ HasLaurentParity 1 (evFieldF B 2 β) := by
  rw [evFieldF_two]
  exact ⟨(FiniteRank.IsLaurentAnti.rowCombination (fun l ↦ isLaurentAnti_profSwirlLaurent l) _).add
      (IsLaurentAnti.smul (FiniteRank.IsLaurentAnti.rowCombination
        (fun l ↦ isLaurentAnti_evenSwirlLapLaurent l) _) _),
    (FiniteRank.HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_profSwirlLaurent l) _).add
      (HasLaurentParity.smul (FiniteRank.HasLaurentParity.rowCombination
        (fun l ↦ hasLaurentParity_evenSwirlLapLaurent l) _) _)⟩

/-- The even-field radial velocity row is supported on even coefficient indices on its even-centered
angular window. -/
theorem evFieldU_zero_par (β : ℝ) : HasLaurentParity 0 (evFieldU B 0 β) :=
  FiniteRank.HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_profScalarLaurent l) _
/-- The even-field polar velocity row is supported on even coefficient indices on its even-centered
angular window. -/
theorem evFieldU_one_par (β : ℝ) : HasLaurentParity 0 (evFieldU B 1 β) :=
  FiniteRank.HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_profPolarLaurent l) _
/-- The even-field swirl velocity row is supported on odd coefficient indices on its even-centered
angular window. -/
theorem evFieldU_two_par (β : ℝ) : HasLaurentParity 1 (evFieldU B 2 β) :=
  FiniteRank.HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_profSwirlLaurent l) _
/-- The even-field radial weighted β derivative row is supported on even coefficient indices on its
even-centered angular window. -/
theorem evFieldW_zero_par (β : ℝ) : HasLaurentParity 0 (evFieldW B 0 β) :=
  FiniteRank.HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_profScalarLaurent l) _
/-- The even-field polar weighted β derivative row is supported on even coefficient indices on its
even-centered angular window. -/
theorem evFieldW_one_par (β : ℝ) : HasLaurentParity 0 (evFieldW B 1 β) :=
  FiniteRank.HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_profPolarLaurent l) _
/-- The even-field swirl weighted β derivative row is supported on odd coefficient indices on its
even-centered angular window. -/
theorem evFieldW_two_par (β : ℝ) : HasLaurentParity 1 (evFieldW B 2 β) :=
  FiniteRank.HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_profSwirlLaurent l) _
/-- The even-field radial angular derivative row is supported on even coefficient indices on its
even-centered angular window. -/
theorem evFieldDθ_zero_par (β : ℝ) : HasLaurentParity 0 (evFieldDθ B 0 β) :=
  FiniteRank.HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_profScalarDerivLaurent l) _
/-- The even-field polar angular derivative row is supported on even coefficient indices on its
even-centered angular window. -/
theorem evFieldDθ_one_par (β : ℝ) : HasLaurentParity 0 (evFieldDθ B 1 β) :=
  FiniteRank.HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_profPolarDerivLaurent l) _
/-- The even-field swirl angular derivative row is supported on odd coefficient indices on its
even-centered angular window. -/
theorem evFieldDθ_two_par (β : ℝ) : HasLaurentParity 1 (evFieldDθ B 2 β) :=
  FiniteRank.HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_profSwirlDerivLaurent l) _
/-- The regularized even-field swirl quotient has only even coefficient indices, since division by
`sin θ` changes the odd-frequency swirl row to an even-frequency cosine row. -/
theorem evFieldQ_par (β : ℝ) : HasLaurentParity 0 (evFieldQ B β) :=
  FiniteRank.HasLaurentParity.rowCombination (fun l ↦ hasLaurentParity_profSwirlQuotLaurent l) _

/-- The even-field radial velocity row is symmetric about `2*L`, matching its cosine synthesis. -/
theorem evFieldU_zero_symm (β : ℝ) : IsLaurentSymm (2 * L) (evFieldU B 0 β) :=
  FiniteRank.IsLaurentSymm.rowCombination (fun l ↦ isLaurentSymm_profScalarLaurent l) _
/-- The even-field polar velocity row is antisymmetric about `2*L`, matching its sine synthesis. -/
theorem evFieldU_one_anti (β : ℝ) : IsLaurentAnti (2 * L) (evFieldU B 1 β) :=
  FiniteRank.IsLaurentAnti.rowCombination (fun l ↦ isLaurentAnti_profPolarLaurent l) _
/-- The even-field swirl velocity row is antisymmetric about `2*L`, matching its sine synthesis. -/
theorem evFieldU_two_anti (β : ℝ) : IsLaurentAnti (2 * L) (evFieldU B 2 β) :=
  FiniteRank.IsLaurentAnti.rowCombination (fun l ↦ isLaurentAnti_profSwirlLaurent l) _
/-- The even-field radial weighted β derivative row is symmetric about `2*L`, matching its cosine
synthesis. -/
theorem evFieldW_zero_symm (β : ℝ) : IsLaurentSymm (2 * L) (evFieldW B 0 β) :=
  FiniteRank.IsLaurentSymm.rowCombination (fun l ↦ isLaurentSymm_profScalarLaurent l) _
/-- The even-field polar weighted β derivative row is antisymmetric about `2*L`, matching its sine
synthesis. -/
theorem evFieldW_one_anti (β : ℝ) : IsLaurentAnti (2 * L) (evFieldW B 1 β) :=
  FiniteRank.IsLaurentAnti.rowCombination (fun l ↦ isLaurentAnti_profPolarLaurent l) _
/-- The even-field swirl weighted β derivative row is antisymmetric about `2*L`, matching its sine
synthesis. -/
theorem evFieldW_two_anti (β : ℝ) : IsLaurentAnti (2 * L) (evFieldW B 2 β) :=
  FiniteRank.IsLaurentAnti.rowCombination (fun l ↦ isLaurentAnti_profSwirlLaurent l) _
/-- The even-field radial angular derivative row is antisymmetric about `2*L`, matching its sine
synthesis. -/
theorem evFieldDθ_zero_anti (β : ℝ) : IsLaurentAnti (2 * L) (evFieldDθ B 0 β) :=
  FiniteRank.IsLaurentAnti.rowCombination (fun l ↦ isLaurentAnti_profScalarDerivLaurent l) _
/-- The even-field polar angular derivative row is symmetric about `2*L`, matching its cosine
synthesis. -/
theorem evFieldDθ_one_symm (β : ℝ) : IsLaurentSymm (2 * L) (evFieldDθ B 1 β) :=
  FiniteRank.IsLaurentSymm.rowCombination (fun l ↦ isLaurentSymm_profPolarDerivLaurent l) _
/-- The even-field swirl angular derivative row is symmetric about `2*L`, matching its cosine
synthesis. -/
theorem evFieldDθ_two_symm (β : ℝ) : IsLaurentSymm (2 * L) (evFieldDθ B 2 β) :=
  FiniteRank.IsLaurentSymm.rowCombination (fun l ↦ isLaurentSymm_profSwirlDerivLaurent l) _
/-- The regularized even-field swirl quotient is symmetric about `2*L`, so it can be used as a
cosine factor in the residual convolutions. -/
theorem evFieldQ_symm (β : ℝ) : IsLaurentSymm (2 * L) (evFieldQ B β) :=
  FiniteRank.IsLaurentSymm.rowCombination (fun l ↦ isLaurentSymm_profSwirlQuotLaurent l) _

/-! ### The residual rows -/

/-- The complete even-field radial residual is symmetric on center `2*L+2*K+1` and supported on odd
indices, hence has even cosine frequencies. -/
theorem evResidualRow0_shape (β : ℝ) :
    IsLaurentSymm (2 * L + 2 * K + 1) (evResidualRow0 B A β) ∧
      HasLaurentParity 1 (evResidualRow0 B A β) := by
  have hp : ∀ {f p : ℕ → ℝ} {r t : ℕ}, HasLaurentParity r f → HasLaurentParity t p →
      (r + t) % 2 = 0 → HasLaurentParity 1 (prodRow L K f p) :=
    fun hf hp e ↦ hasLaurentParity_prodRow hf hp (by omega)
  refine ⟨?_, ?_⟩
  · unfold evResidualRow0
    refine ((((((isLaurentSymm_widenRow (evFieldF_zero_shape B β).1).add
      (IsLaurentSymm.smul ?_ _)).add
      (IsLaurentSymm.smul ?_ _)).add (IsLaurentSymm.smul ?_ _)).add (IsLaurentSymm.smul ?_ _)).add
      (IsLaurentSymm.smul ?_ _)).add
      (IsLaurentSymm.smul ?_ _)
    all_goals
      first
      | exact ((IsLaurentSymm.conv (evFieldW_zero_symm B β) (isLaurentSymm_profU_zero A β)).shift 1)
      | exact ((IsLaurentAnti.conv (evFieldDθ_zero_anti B β) (isLaurentAnti_profU_one A β)).shift 1)
      | exact ((IsLaurentAnti.conv (evFieldU_one_anti B β) (isLaurentAnti_profU_one A β)).shift 1)
      | exact ((IsLaurentAnti.conv (evFieldU_two_anti B β) (isLaurentAnti_profU_two A β)).shift 1)
      | exact ((IsLaurentSymm.conv (evFieldU_zero_symm B β) (isLaurentSymm_profW_zero A β)).shift 1)
      | exact ((IsLaurentAnti.conv (evFieldU_one_anti B β)
          (isLaurentAnti_profDθ_zero A β)).shift 1)
  · unfold evResidualRow0
    refine ((((((hasLaurentParity_widenRow (evFieldF_zero_shape B β).2 (by omega)).add
      (HasLaurentParity.smul ?_ _)).add (HasLaurentParity.smul ?_ _)).add
      (HasLaurentParity.smul ?_ _)).add (HasLaurentParity.smul ?_ _)).add
      (HasLaurentParity.smul ?_ _)).add (HasLaurentParity.smul ?_ _)
    · exact hp (evFieldW_zero_par B β) (profU_zero_par A β) rfl
    · exact hp (evFieldDθ_zero_par B β) (profU_one_par A β) rfl
    · exact hp (evFieldU_one_par B β) (profU_one_par A β) rfl
    · exact hp (evFieldU_two_par B β) (profU_two_par A β) rfl
    · exact hp (evFieldU_zero_par B β) (profW_zero_par A β) rfl
    · exact hp (evFieldU_one_par B β) (profDθ_zero_par A β) rfl

/-- The complete even-field polar residual is antisymmetric on center `2*L+2*K+1` and supported on
odd indices, hence has even sine frequencies. -/
theorem evResidualRow1_shape (β : ℝ) :
    IsLaurentAnti (2 * L + 2 * K + 1) (evResidualRow1 B A β) ∧
      HasLaurentParity 1 (evResidualRow1 B A β) := by
  have hp : ∀ {f p : ℕ → ℝ} {r t : ℕ}, HasLaurentParity r f → HasLaurentParity t p →
      (r + t) % 2 = 0 → HasLaurentParity 1 (prodRow L K f p) :=
    fun hf hp e ↦ hasLaurentParity_prodRow hf hp (by omega)
  have hc : ∀ {f p : ℕ → ℝ} {r t : ℕ}, HasLaurentParity r f → HasLaurentParity t p →
      (r + t) % 2 = 1 → HasLaurentParity 1 (prodCosRow L K f p) :=
    fun hf hp e ↦ hasLaurentParity_prodCosRow hf hp e
  refine ⟨?_, ?_⟩
  · unfold evResidualRow1
    refine (((((((isLaurentAnti_widenRow (evFieldF_one_shape B β).1).add
      (IsLaurentAnti.smul ?_ _)).add
      (IsLaurentAnti.smul ?_ _)).add (IsLaurentAnti.smul ?_ _)).add (IsLaurentAnti.smul ?_ _)).add
      (IsLaurentAnti.smul ?_ _)).add
      (IsLaurentAnti.smul ?_ _)).add (IsLaurentAnti.smul ?_ _) |>.add (IsLaurentAnti.smul ?_ _)
    · exact (IsLaurentAnti.conv_symm (evFieldW_one_anti B β) (isLaurentSymm_profU_zero A β)).shift 1
    · exact (IsLaurentSymm.conv_anti (evFieldDθ_one_symm B β) (isLaurentAnti_profU_one A β)).shift 1
    · exact (IsLaurentSymm.conv_anti (evFieldU_zero_symm B β) (isLaurentAnti_profU_one A β)).shift 1
    · have := IsLaurentSymm.conv_anti (evFieldQ_symm B β) (isLaurentAnti_profCos_two A β)
      rwa [← add_assoc] at this
    · exact (IsLaurentSymm.conv_anti (evFieldU_zero_symm B β) (isLaurentAnti_profW_one A β)).shift 1
    · exact (IsLaurentAnti.conv_symm (evFieldU_one_anti B β) (isLaurentSymm_profDθ_one A β)).shift 1
    · exact (IsLaurentAnti.conv_symm (evFieldU_one_anti B β) (isLaurentSymm_profU_zero A β)).shift 1
    · have := IsLaurentAnti.conv_symm (evFieldU_two_anti B β) (isLaurentSymm_profCosQ A β)
      rwa [← add_assoc] at this
  · unfold evResidualRow1
    refine (((((((hasLaurentParity_widenRow (evFieldF_one_shape B β).2 (by omega)).add
      (HasLaurentParity.smul ?_ _)).add (HasLaurentParity.smul ?_ _)).add
      (HasLaurentParity.smul ?_ _)).add (HasLaurentParity.smul ?_ _)).add
      (HasLaurentParity.smul ?_ _)).add (HasLaurentParity.smul ?_ _)).add
      (HasLaurentParity.smul ?_ _) |>.add (HasLaurentParity.smul ?_ _)
    · exact hp (evFieldW_one_par B β) (profU_zero_par A β) rfl
    · exact hp (evFieldDθ_one_par B β) (profU_one_par A β) rfl
    · exact hp (evFieldU_zero_par B β) (profU_one_par A β) rfl
    · exact hc (evFieldQ_par B β) (profCos_two_par A β) rfl
    · exact hp (evFieldU_zero_par B β) (profW_one_par A β) rfl
    · exact hp (evFieldU_one_par B β) (profDθ_one_par A β) rfl
    · exact hp (evFieldU_one_par B β) (profU_zero_par A β) rfl
    · exact hc (evFieldU_two_par B β) (profCosQ_par A β) rfl

/-- The complete even-field swirl residual is antisymmetric on center `2*L+2*K+1` and supported on
even indices, hence has odd sine frequencies. -/
theorem evResidualRow2_shape (β : ℝ) :
    IsLaurentAnti (2 * L + 2 * K + 1) (evResidualRow2 B A β) ∧
      HasLaurentParity 0 (evResidualRow2 B A β) := by
  have hp : ∀ {f p : ℕ → ℝ} {r t : ℕ}, HasLaurentParity r f → HasLaurentParity t p →
      (r + t) % 2 = 1 → HasLaurentParity 0 (prodRow L K f p) :=
    fun hf hp e ↦ hasLaurentParity_prodRow hf hp (by omega)
  have hc : ∀ {f p : ℕ → ℝ} {r t : ℕ}, HasLaurentParity r f → HasLaurentParity t p →
      (r + t) % 2 = 0 → HasLaurentParity 0 (prodCosRow L K f p) :=
    fun hf hp e ↦ hasLaurentParity_prodCosRow hf hp e
  refine ⟨?_, ?_⟩
  · unfold evResidualRow2
    refine (((((((isLaurentAnti_widenRow (evFieldF_two_shape B β).1).add
      (IsLaurentAnti.smul ?_ _)).add
      (IsLaurentAnti.smul ?_ _)).add (IsLaurentAnti.smul ?_ _)).add (IsLaurentAnti.smul ?_ _)).add
      (IsLaurentAnti.smul ?_ _)).add
      (IsLaurentAnti.smul ?_ _)).add (IsLaurentAnti.smul ?_ _) |>.add (IsLaurentAnti.smul ?_ _)
    · exact (IsLaurentAnti.conv_symm (evFieldW_two_anti B β) (isLaurentSymm_profU_zero A β)).shift 1
    · exact (IsLaurentSymm.conv_anti (evFieldDθ_two_symm B β) (isLaurentAnti_profU_one A β)).shift 1
    · exact (IsLaurentSymm.conv_anti (evFieldU_zero_symm B β) (isLaurentAnti_profU_two A β)).shift 1
    · have := IsLaurentAnti.conv_symm (evFieldU_one_anti B β) (isLaurentSymm_profCosQ A β)
      rwa [← add_assoc] at this
    · exact (IsLaurentSymm.conv_anti (evFieldU_zero_symm B β) (isLaurentAnti_profW_two A β)).shift 1
    · exact (IsLaurentAnti.conv_symm (evFieldU_one_anti B β) (isLaurentSymm_profDθ_two A β)).shift 1
    · exact (IsLaurentAnti.conv_symm (evFieldU_two_anti B β) (isLaurentSymm_profU_zero A β)).shift 1
    · have := IsLaurentSymm.conv_anti (evFieldQ_symm B β) (isLaurentAnti_profCos_one A β)
      rwa [← add_assoc] at this
  · unfold evResidualRow2
    refine (((((((hasLaurentParity_widenRow (evFieldF_two_shape B β).2 (by omega)).add
      (HasLaurentParity.smul ?_ _)).add (HasLaurentParity.smul ?_ _)).add
      (HasLaurentParity.smul ?_ _)).add (HasLaurentParity.smul ?_ _)).add
      (HasLaurentParity.smul ?_ _)).add (HasLaurentParity.smul ?_ _)).add
      (HasLaurentParity.smul ?_ _) |>.add (HasLaurentParity.smul ?_ _)
    · exact hp (evFieldW_two_par B β) (profU_zero_par A β) rfl
    · exact hp (evFieldDθ_two_par B β) (profU_one_par A β) rfl
    · exact hp (evFieldU_zero_par B β) (profU_two_par A β) rfl
    · exact hc (evFieldU_one_par B β) (profCosQ_par A β) rfl
    · exact hp (evFieldU_zero_par B β) (profW_two_par A β) rfl
    · exact hp (evFieldU_one_par B β) (profDθ_two_par A β) rfl
    · exact hp (evFieldU_two_par B β) (profU_zero_par A β) rfl
    · exact hc (evFieldQ_par B β) (profCos_one_par A β) rfl

/-! ### The reduced pressure rows -/

/-- The reduced radial pressure row is symmetric on center `2*L`, with only even coefficient indices
and therefore only even cosine frequencies. -/
theorem evPressRow0_shape (β : ℝ) :
    IsLaurentSymm (2 * L) (evPressRow0 B β) ∧ HasLaurentParity 0 (evPressRow0 B β) :=
  ⟨FiniteRank.IsLaurentSymm.rowCombination (fun _ ↦ isLaurentSymm_cosLaurent _ _ _) _,
    FiniteRank.HasLaurentParity.rowCombination
      (fun _ ↦ hasLaurentParity_cosLaurent_of (by omega) _) _⟩

/-- The reduced polar pressure row is antisymmetric on center `2*L`, with only even coefficient
indices and therefore only even sine frequencies. -/
theorem evPressRow1_shape (β : ℝ) :
    IsLaurentAnti (2 * L) (evPressRow1 B β) ∧ HasLaurentParity 0 (evPressRow1 B β) :=
  ⟨FiniteRank.IsLaurentAnti.rowCombination (fun _ ↦ isLaurentAnti_sinLaurent _ _ _) _,
    FiniteRank.HasLaurentParity.rowCombination
      (fun _ ↦ hasLaurentParity_sinLaurent_of (by omega) _) _⟩

end NavierStokes.Nonuniqueness.EvenResidual
