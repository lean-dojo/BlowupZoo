/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualStageBounds
public import NavierStokes.Nonuniqueness.Profile.FluidCompensationValues
public import NavierStokes.Nonuniqueness.Profile.Certificates.FluidRadialRows0
public import NavierStokes.Nonuniqueness.Profile.Certificates.FluidRadialRows1
public import NavierStokes.Nonuniqueness.Profile.Certificates.FluidRadialRows2
public import NavierStokes.Nonuniqueness.Profile.Certificates.FluidSwirlRows0
public import NavierStokes.Nonuniqueness.Profile.Certificates.FluidSwirlRows1
public import NavierStokes.Nonuniqueness.Profile.Certificates.FluidSwirlRows2
import Mathlib.Data.List.GetD

/-!
# The profile first-stage vectors of the residual kernel against their real values

The profile mode values at the node `β_j` are within `pmodeErr tr m` (`1`, `2m + 1`) of `2^62`
times the odd sines `sin ((2m+1)β)` and their derivatives (`abs_pmode_sub_le`). The profile data
rows hold `2^136` times the coefficients `resProfCoeff src l m` of the refined candidate
(`signedSlot_pdataRow`): its radial coefficients, `-2 (2l+2)(2l+3)` times its overwritten polar
coefficients (the divergence stencil of the radial ones) and its swirl coefficients. The profile
first-stage value of the vector `v = 2 src + tr` is within `2^136 ∑_m |d_m| pmodeErr` of `2^198`
times the real value `resProfStage v l β = ∑_m d_m κ_m(β)` (`abs_pstageVal_sub_le`), which is a
row `profRow refinedCandidate src` of the sines or their derivatives (`resProfStage_rows`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics Finset NavierStokes.SpectralProfile ResidualKernel

/-! ### The profile transforms -/

/-- The profile transforms at `2^62`: the odd sines (`tr = 0`) and their derivatives. -/
def resProfTransform (tr m : ℕ) (β : ℝ) : ℝ := if tr = 0 then sinMode m β else sinModeDeriv m β

/-- The bound of the error of a profile mode value, and of the transform itself. -/
def pmodeErr (tr m : ℕ) : ℝ := if tr = 0 then 1 else 2 * m + 1

/-- The odd profile sine transform is bounded by one, and its derivative by the odd frequency
`2*m+1`, at every β. -/
theorem abs_resProfTransform_le (tr m : ℕ) (β : ℝ) : |resProfTransform tr m β| ≤ pmodeErr tr m := by
  unfold resProfTransform pmodeErr
  split_ifs
  · exact Real.abs_sin_le_one _
  · rw [sinModeDeriv, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * m + 1)]
    nlinarith [Real.abs_cos_le_one ((2 * (m : ℝ) + 1) * β)]

/-- **The profile mode values.** For `m ≤ 1200` and every node `j`. -/
theorem abs_pmode_sub_le {tr m : ℕ} (htr : tr < 2) (hm : m ≤ 1200) (j : ℕ) :
    |(residualKernel.pmode tr j m : ℝ) - 2 ^ 62 * resProfTransform tr m (resBeta j)| ≤
      pmodeErr tr m := by
  have hα : residualKernel.αA = 2 ^ 76 := rfl
  set β := resBeta j
  interval_cases tr
  · rw [residualKernel.pmode_zero (by rw [hα]; norm_num)]
    have := abs_trigWord_sin_sub_le (2 * m + 1) j
    push_cast at this
    exact this
  · have hα1 : (2 * m + 1) * 2 ^ 63 ≤ residualKernel.αA := by
      rw [hα]
      calc (2 * m + 1) * 2 ^ 63 ≤ 2401 * 2 ^ 63 := Nat.mul_le_mul_right _ (by omega)
        _ ≤ 2 ^ 76 := by norm_num
    have h := abs_trigWord_cos_sub_le (2 * m + 1) j
    push_cast at h
    calc _ = |(2 * (m : ℝ) + 1) * ((residualKernel.trigWord 0 (2 * m + 1) j : ℝ) -
          2 ^ 62 * Real.cos ((2 * (m : ℝ) + 1) * β))| := by
          rw [residualKernel.pmode_one hα1]; congr 1
          simp only [resProfTransform, sinModeDeriv, one_ne_zero, ↓reduceIte]; push_cast; ring
      _ = (2 * (m : ℝ) + 1) * |(residualKernel.trigWord 0 (2 * m + 1) j : ℝ) -
          2 ^ 62 * Real.cos ((2 * (m : ℝ) + 1) * β)| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * m + 1)]
      _ ≤ (2 * (m : ℝ) + 1) * 1 := by gcongr
      _ = pmodeErr 1 m := by simp only [pmodeErr, one_ne_zero, ↓reduceIte]; ring

/-! ### The profile data rows -/

/-- The coefficients of the profile sources in the profile data rows: the radial coefficients of
the refined candidate (`src = 0`), `-2 (2l+2)(2l+3)` times its overwritten polar coefficients
(`src = 1`) and its swirl coefficients (`src = 2`). -/
def resProfCoeff (src l m : ℕ) : ℝ :=
  if hl : l < 150 then
    if src = 0 then (if hm : m < 1200 then refinedCandidate.radial ⟨m, hm⟩ ⟨l, hl⟩ else 0)
    else if src = 1 then
      (if hm : m < 1201 then -(2 * ((2 * (l : ℝ) + 2) * (2 * (l : ℝ) + 3))) *
        refinedCandidate.overwrittenPolar ⟨m, hm⟩ ⟨l, hl⟩ else 0)
    else (if hm : m < 1200 then refinedCandidate.swirl ⟨m, hm⟩ ⟨l, hl⟩ else 0)
  else 0

/-- All 1200 compensated radial rows pass the stored-word comparison, combining the three certified
blocks of 400 rows. -/
theorem fluidRadialRows_check :
    ∀ m < 1200, fluidDataRowCheck (fluidRadialRowAt m) (refinedRadialWordRows.getNat m) = true :=
  fun m hm ↦ by
    rcases (show m < 400 ∨ (400 ≤ m ∧ m < 800) ∨ 800 ≤ m by omega) with h | ⟨h1, h2⟩ | h
    · have := fluidRadialRowCheck_range0 ⟨m, h⟩
      rwa [show 400 * 0 + m = m by omega] at this
    · have := fluidRadialRowCheck_range1 ⟨m - 400, by omega⟩
      rwa [show 400 * 1 + (m - 400) = m by omega] at this
    · have := fluidRadialRowCheck_range2 ⟨m - 800, by omega⟩
      rwa [show 400 * 2 + (m - 800) = m by omega] at this

/-- All 1200 compensated swirl rows pass the stored-word comparison, combining the three certified
blocks of 400 rows. -/
theorem fluidSwirlRows_check :
    ∀ m < 1200, fluidDataRowCheck (fluidSwirlRowAt m) (refinedSwirlWordRows.getNat m) = true :=
  fun m hm ↦ by
    rcases (show m < 400 ∨ (400 ≤ m ∧ m < 800) ∨ 800 ≤ m by omega) with h | ⟨h1, h2⟩ | h
    · have := fluidSwirlRowCheck_range0 ⟨m, h⟩
      rwa [show 400 * 0 + m = m by omega] at this
    · have := fluidSwirlRowCheck_range1 ⟨m - 400, by omega⟩
      rwa [show 400 * 1 + (m - 400) = m by omega] at this
    · have := fluidSwirlRowCheck_range2 ⟨m - 800, by omega⟩
      rwa [show 400 * 2 + (m - 800) = m by omega] at this

private theorem pdataRow_eq_getD {src m : ℕ} (hs : src < 3) (hm : m < residualKernel.pnrows src) :
    residualKernel.pdataRow src m = (residualKernel.pdata src).reverse.getD m 0 := by
  have hlen := (residualKernel_pdataSpec hs).length
  unfold ResidualKernel.pdataRow
  rw [← hlen] at hm ⊢
  exact (congrFun (List.getD_reverse _ hm) 0).symm

/-- The overwritten polar coefficients of the refined candidate from the divergence stencil of
its radial coefficients. -/
theorem refinedCandidate_overwrittenPolar (m : Fin 1201) (l : Fin 150) :
    -(2 * ((2 * (l : ℝ) + 2) * (2 * (l : ℝ) + 3))) * refinedCandidate.overwrittenPolar m l =
      fluidDivergenceValue fluidRadialArray m l := by
  have h1 : refinedCandidate.overwrittenPolar m l =
      ((CompactifiedTrig.polarOverwrite fluidRadialArray m l : ℚ) : ℝ) := by
    rw [CandidateCoefficients.overwrittenPolar_eq]
    exact (CompactifiedTrig.map_polarOverwrite (Rat.castHom ℝ) fluidRadialArray m l).symm
  rw [h1, polarOverwrite_eq_divergenceValue fluidRadialArray m l]
  have hx : (2 * ((2 * (l : ℝ) + 2) * (2 * (l : ℝ) + 3))) ≠ 0 := by positivity
  field_simp

/-- **The profile data rows.** Slot `l` of the profile data row `m` of the source `src` is
`2^136` times the coefficient `resProfCoeff src l m`. -/
theorem signedSlot_pdataRow {src l m : ℕ} (hs : src < 3) (hl : l < 150)
    (hm : m < residualKernel.pnrows src) :
    (signedSlot 232 l (residualKernel.pdataRow src m) : ℝ) = 2 ^ 136 * resProfCoeff src l m := by
  rw [pdataRow_eq_getD hs hm]
  interval_cases src
  · have hm' : m < 1200 := hm
    rw [show (residualKernel.pdata 0).reverse.getD m 0 = fluidRadialRowAt m from
      (resPData0_getD hm').1, resProfCoeff, dite_eq_left hl, ite_eq_left rfl, dite_eq_left hm',
      show refinedCandidate.radial ⟨m, hm'⟩ ⟨l, hl⟩ =
        (publishedCoefficient refinedRadialWords ⟨m, hm'⟩ ⟨l, hl⟩ : ℝ) from rfl,
      refinedRadial_eq_slot fluidRadialRows_check ⟨m, hm'⟩ ⟨l, hl⟩]
    field_simp
  · have hm' : m < 1201 := hm
    rw [show (residualKernel.pdata 1).reverse.getD m 0 = fluidDivergenceRow m from
      (resPData1_getD hm').1, resProfCoeff, dite_eq_left hl, ite_eq_right (by norm_num),
      ite_eq_left rfl, dite_eq_left hm', refinedCandidate_overwrittenPolar ⟨m, hm'⟩ ⟨l, hl⟩,
      signedSlot_fluidDivergenceRow fluidRadialRows_check (by omega) hl]
    push_cast
    simp only [fluidRadialNumerator_eq hl fluidRadialRows_check, fluidDivergenceValue]
    ring
  · have hm' : m < 1200 := hm
    rw [show (residualKernel.pdata 2).reverse.getD m 0 = fluidSwirlRowAt m from
      (resPData2_getD hm').1, resProfCoeff, dite_eq_left hl, ite_eq_right (by norm_num),
      ite_eq_right (by norm_num), dite_eq_left hm',
      show refinedCandidate.swirl ⟨m, hm'⟩ ⟨l, hl⟩ =
        (publishedCoefficient refinedSwirlWords ⟨m, hm'⟩ ⟨l, hl⟩ : ℝ) from rfl,
      refinedSwirl_eq_slot fluidSwirlRows_check ⟨m, hm'⟩ ⟨l, hl⟩]
    field_simp

/-! ### The profile first-stage values -/

/-- The real profile first-stage value of the vector `v` (source `v / 2`, transform `v % 2`) at
the column `l`. -/
def resProfStage (v l : ℕ) (β : ℝ) : ℝ :=
  ∑ m ∈ range (residualKernel.pnrows (v / 2)), resProfCoeff (v / 2) l m *
    resProfTransform (v % 2) m β

/-- The bound `∑_m |d_m| max |κ_m|` of a real profile first-stage value at every `β`. -/
def profStageAbs (v l : ℕ) : ℝ :=
  ∑ m ∈ range (residualKernel.pnrows (v / 2)), |resProfCoeff (v / 2) l m| * pmodeErr (v % 2) m

/-- Every exact profile-stage row is bounded uniformly in β by the weighted absolute coefficient
sum, using the sine or derivative frequency bound. -/
theorem abs_resProfStage_le (v l : ℕ) (β : ℝ) : |resProfStage v l β| ≤ profStageAbs v l := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_resProfTransform_le _ m β) (abs_nonneg _)

/-- **The profile first-stage values.** At every node `j` the profile first-stage value of the
vector `v < 6` at the column `l < 150` is within `2^136 ∑_m |d_m| pmodeErr` of `2^198` times its
real value at `β_j`. -/
theorem abs_pstageVal_sub_le (j : ℕ) {v l : ℕ} (hv : v < 6) (hl : l < 150) :
    |(residualKernel.pstageVal (fun v ↦ residualKernel.profStage1 v j) v l : ℝ) -
        2 ^ 198 * resProfStage v l (resBeta j)| ≤
      2 ^ 136 * ∑ m ∈ range (residualKernel.pnrows (v / 2)),
        |resProfCoeff (v / 2) l m| * pmodeErr (v % 2) m := by
  rw [residualKernel.pstageVal_profStage1 residualKernel_pparamSpec residualKernel_pSpec hv j hl,
    resProfStage, mul_sum, mul_sum]
  push_cast
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm ↦ ?_)
  have hm' := mem_range.mp hm
  have hd := signedSlot_pdataRow (src := v / 2) (by omega) hl hm'
  have hk := abs_pmode_sub_le (tr := v % 2) (m := m) (Nat.mod_lt _ (by norm_num))
    (by have := residualKernel_pnrows_le (src := v / 2); omega) j
  simp only [show residualKernel.wA = 232 from rfl, hd]
  rw [show (residualKernel.pmode (v % 2) j m : ℝ) * (2 ^ 136 * resProfCoeff (v / 2) l m) -
      2 ^ 198 * (resProfCoeff (v / 2) l m * resProfTransform (v % 2) m (resBeta j)) =
      2 ^ 136 * resProfCoeff (v / 2) l m * ((residualKernel.pmode (v % 2) j m : ℝ) -
        2 ^ 62 * resProfTransform (v % 2) m (resBeta j)) by ring, abs_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 136), mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk (abs_nonneg _)) (by positivity)

/-! ### The real profile first-stage values as rows of the refined candidate -/

/-- The first two exact profile vectors are the refined-candidate radial rows with the odd sine
transform and its first derivative. -/
theorem resProfStage_radial {t : ℕ} (ht : t < 2) (l : Fin 150) (β : ℝ) :
    resProfStage t l β = profRow refinedCandidate 0 (resProfTransform t) l β := by
  rw [resProfStage, show t / 2 = 0 by omega, show t % 2 = t by omega,
    show residualKernel.pnrows 0 = 1200 from rfl, profRow,
    ← Fin.sum_univ_eq_sum_range (fun m ↦ resProfCoeff 0 l m * resProfTransform t m β) 1200]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [resProfCoeff, dite_eq_left l.isLt, ite_eq_left rfl, dite_eq_left m.isLt]

/-- Exact profile vectors 2 and 3 are the overwritten polar rows multiplied by `-2*(2*l+2)*(2*l+3)`,
with sine or first-derivative transforms. -/
theorem resProfStage_polar {t : ℕ} (ht : t < 2) (l : Fin 150) (β : ℝ) :
    resProfStage (2 + t) l β = -(2 * ((2 * (l : ℝ) + 2) * (2 * (l : ℝ) + 3))) *
      profRow refinedCandidate 1 (resProfTransform t) l β := by
  rw [resProfStage, show (2 + t) / 2 = 1 by omega, show (2 + t) % 2 = t by omega,
    show residualKernel.pnrows 1 = 1201 from rfl, profRow, mul_sum,
    ← Fin.sum_univ_eq_sum_range (fun m ↦ resProfCoeff 1 l m * resProfTransform t m β) 1201]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [resProfCoeff, dite_eq_left l.isLt, ite_eq_right (by norm_num), ite_eq_left rfl,
    dite_eq_left m.isLt, mul_assoc]

/-- Exact profile vectors 4 and 5 are the refined-candidate swirl rows with the odd sine transform
and its derivative. -/
theorem resProfStage_swirl {t : ℕ} (ht : t < 2) (l : Fin 150) (β : ℝ) :
    resProfStage (4 + t) l β = profRow refinedCandidate 2 (resProfTransform t) l β := by
  rw [resProfStage, show (4 + t) / 2 = 2 by omega, show (4 + t) % 2 = t by omega,
    show residualKernel.pnrows 2 = 1200 from rfl,
    show profRow refinedCandidate 2 (resProfTransform t) l β =
      ∑ m : Fin 1200, refinedCandidate.swirl m l * resProfTransform t m β from rfl,
    ← Fin.sum_univ_eq_sum_range (fun m ↦ resProfCoeff 2 l m * resProfTransform t m β) 1200]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [resProfCoeff, dite_eq_left l.isLt, ite_eq_right (by norm_num : (2 : ℕ) ≠ 0),
    ite_eq_right (by norm_num : (2 : ℕ) ≠ 1), dite_eq_left m.isLt]

/-- **The profile vectors.** The six profile vectors are the radial, `-2 (2l+2)(2l+3)` times
the overwritten polar and the swirl rows of the refined candidate in the odd sines and their
derivatives. -/
theorem resProfStage_rows (l : Fin 150) (β : ℝ) :
    let c : ℝ := -(2 * ((2 * (l : ℝ) + 2) * (2 * (l : ℝ) + 3)))
    resProfStage 0 l β = profRow refinedCandidate 0 sinMode l β ∧
    resProfStage 1 l β = profRow refinedCandidate 0 sinModeDeriv l β ∧
    resProfStage 2 l β = c * profRow refinedCandidate 1 sinMode l β ∧
    resProfStage 3 l β = c * profRow refinedCandidate 1 sinModeDeriv l β ∧
    resProfStage 4 l β = profRow refinedCandidate 2 sinMode l β ∧
    resProfStage 5 l β = profRow refinedCandidate 2 sinModeDeriv l β :=
  ⟨resProfStage_radial (t := 0) (by norm_num) l β, resProfStage_radial (t := 1) (by norm_num) l β,
    resProfStage_polar (t := 0) (by norm_num) l β, resProfStage_polar (t := 1) (by norm_num) l β,
    resProfStage_swirl (t := 0) (by norm_num) l β, resProfStage_swirl (t := 1) (by norm_num) l β⟩

end NavierStokes.Nonuniqueness.Determinant
