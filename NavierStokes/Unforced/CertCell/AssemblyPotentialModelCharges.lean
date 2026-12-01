/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.AssemblyPotentialModelAlgebra
public import NavierStokes.Unforced.CertCell.StatementDefsLemmas.Assembly
import PDE.Analysis.Scalar.Inequalities

/-!
# Charges of a mode and their means over time and angle

At each time and angle the model stage bounds error terms by a charge of the field there, and then
it takes the mean. The main result is
`Breakdown.CertCell.Assembly.Internal.ModelPart.torusMean_chargeForm_wave`: given `TorusFacts` and
`m ≥ 1`, the mean of `chargeForm c₁ c₂ c₃ (waveSum m S X)` is `∑ ι ∈ S, chargeForm c₁ c₂ c₃ (X ι)`.
`NavierStokes.Unforced.CertCell.AssemblyPotentialModelTorus` and
`NavierStokes.Unforced.CertCell.AssemblyPotentialModelTorusLong` use it for the inequalities on the
torus.

## Motivation

The model stage bounds error terms at each time and each angle and then takes the mean. The
bounds are charges of the field at that time and angle, and the mean of such a charge must
again be a sum of charges of the single modes. This module proves that, and the rules for
the Fourier coefficients of the stretch matrix. It serves the cell layer (question
`unforced`), in the model stage of the potential stage.

## The idea

A charge is `chargeForm c₁ c₂ c₃ U = c₁ |curl g|² + c₂ |g|² + c₃ |a|²` for a mode vector `U`
with gradient part `g` and velocity part `a`. The field at time `τ` and angle `φ` built from
the modes `X_ι` is `waveSum = ∑ phase_ι(τ, φ) X_ι`. The curl, the gradient part and the
velocity part of the wave sum are the wave sums of the corresponding parts of the modes, and
the phases of distinct labels are orthonormal for the mean. So the mean of the charge of the
wave sum is the sum of the charges of the modes. The Fourier coefficient at a label `α` of
the matrix `tripleMatrix (S(τ, φ)) (Gω(τ, φ))` is the matrix `tripleMatrix` of the
coefficients of `S` and `Gω`, because `tripleMatrix` is linear in the pair.

## Main results

* **definition** `Breakdown.CertCell.Assembly.Internal.ModelPart.chargeForm`: the charge
  `c₁ |curl g|² + c₂ |g|² + c₃ |a|²` of a mode vector.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.ModelPart.torusMean_chargeForm_wave`:
  given `TorusFacts` and `m ≥ 1`, the mean of `chargeForm c₁ c₂ c₃ (waveSum m S X)` is
  `∑ ι ∈ S, chargeForm c₁ c₂ c₃ (X ι)`.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.ModelPart.torusMean_cnormSq_wave`: the
  same for the square of the norm of a finite family of wave sums.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.ModelPart.torusCoef_tripleMatrix`: given
  `TorusFacts`, for integrable `S`, `Gω`, `torusCoef m (tripleMatrix S Gω) α` is
  `tripleMatrix` of the means of `conj(labelPhase m α) S` and `conj(labelPhase m α) Gω`.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.ModelPart.torusCoef_sub`,
  `Breakdown.CertCell.Assembly.Internal.ModelPart.tripleMatrix_sub`: the coefficient of a
  difference of integrable matrix functions, given `TorusFacts`, and the matrix of a
  difference of pairs, are the differences.
* **all** `Breakdown.CertCell.Assembly.Internal.ModelPart.highOwnCharge_eq`,
  `Breakdown.CertCell.Assembly.Internal.ModelPart.highPartnerCharge_eq`: the two charges of
  the high part of the potential data are `chargeForm` with the stated coefficients.
* **general lemma** `Breakdown.CertCell.Assembly.Internal.ModelPart.pairSesq_wave_integrable`: for a
  matrix with integrable entries on the torus, the sesquilinear form at two wave sums is
  integrable.

There are 13 further lemmas: conjugation rules for the norm and the curl, continuity and
bounds of a wave sum, the mean of a difference, and identities between the squares used in
the leaves and the charges.

* **general lemma** `Breakdown.CertCell.Assembly.Internal.ModelPart.young_pointwise`, in the last
  section of the file: basic facts that several modules use. Each has its own docstring.

## Relations

The module builds on `NavierStokes.Unforced.CertCell.AssemblyPotentialModelAlgebra`. Its
results are used by `NavierStokes.Unforced.CertCell.AssemblyPotentialModelTorus` and
`NavierStokes.Unforced.CertCell.AssemblyPotentialModelTorusLong` for the inequalities on the
torus, and by `NavierStokes.Unforced.CertCell.AssemblyPotentialModelPoint` and
`NavierStokes.Unforced.CertCell.AssemblyPotentialModel` for the charges.

The module uses the shared lemmas `PDE.Analysis.two_sqrt_mul_le` of
`PDE.Analysis.Scalar.Inequalities`.

## What stays open

Nothing: the lemmas are proved as stated, with `TorusFacts` as a hypothesis where means are
exchanged with sums.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CertCell

namespace Assembly

namespace Internal

namespace ModelPart

open Bridge




section Base

open Bridge.Internal.MeanStretch Coercive.Internal.ModeRotation

theorem torusIntegrable_bdd_mul {f : ℝ → ℝ → ℂ} (hf : IsTorusIntegrable f) {g : ℝ → ℝ → ℂ}
    (hg : Continuous (fun z : ℝ × ℝ => g z.1 z.2)) (c : ℝ) (hc : ∀ τ φ, ‖g τ φ‖ ≤ c) :
    IsTorusIntegrable (fun τ φ => g τ φ * f τ φ) :=
  Integrable.bdd_mul (c := c) hf hg.aestronglyMeasurable (Filter.Eventually.of_forall fun z => hc z.1 z.2)

theorem waveSum_continuous (m : ℕ) (S : Finset (ℤ × ℤ)) (X : ℤ × ℤ → Fin 12 → ℂ) (j : Fin 12) :
    Continuous (fun z : ℝ × ℝ => waveSum m S X z.1 z.2 j) := by
  unfold waveSum
  exact continuous_finsetSum _ fun ι _ => (labelPhase_continuous m ι).mul continuous_const

theorem waveSum_norm_le (m : ℕ) (S : Finset (ℤ × ℤ)) (X : ℤ × ℤ → Fin 12 → ℂ) (τ φ : ℝ) (j : Fin 12) :
    ‖waveSum m S X τ φ j‖ ≤ ∑ ι ∈ S, ‖X ι j‖ := by
  unfold waveSum
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ι _ => ?_)
  rw [norm_mul, norm_labelPhase, one_mul]

/-- For a matrix function `M` with integrable entries on the torus,
`matrixSesq (M τ φ) (waveSum m S X τ φ) (waveSum m T Y τ φ)` is integrable in `(τ, φ)`. Here
`waveSum m S X τ φ` is `∑ ι ∈ S, labelPhase m ι τ φ * X ι`. -/
theorem pairSesq_wave_integrable (m : ℕ) {M : ℝ → ℝ → Matrix (Fin 12) (Fin 12) ℂ}
    (hM : ∀ i j, IsTorusIntegrable (fun τ φ => M τ φ i j)) (S T : Finset (ℤ × ℤ)) (X Y : ℤ × ℤ → Fin 12 → ℂ) :
    IsTorusIntegrable (fun τ φ => CellCert.CellEnergy.matrixSesq (M τ φ) (waveSum m S X τ φ) (waveSum m T Y τ φ)) := by
  unfold CellCert.CellEnergy.matrixSesq
  refine isTorusIntegrable_sum _ _ fun i _ => isTorusIntegrable_sum _ _ fun j _ => ?_
  have h := torusIntegrable_bdd_mul (hM i j)
    (g := fun τ φ => (starRingEnd ℂ) (waveSum m S X τ φ i) * waveSum m T Y τ φ j)
    ((Complex.continuous_conj.comp (waveSum_continuous m S X i)).mul (waveSum_continuous m T Y j))
    ((∑ ι ∈ S, ‖X ι i‖) * ∑ ι ∈ T, ‖Y ι j‖) fun τ φ => by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (waveSum_norm_le m S X τ φ i) (waveSum_norm_le m T Y τ φ j) (norm_nonneg _)
        (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  refine (h : Integrable _ _).congr (Filter.Eventually.of_forall fun z => ?_)
  simp only
  ring

theorem torusMean_sub (hT : TorusFacts) {f g : ℝ → ℝ → ℂ} (hf : IsTorusIntegrable f) (hg : IsTorusIntegrable g) :
    torusMean (fun τ φ => f τ φ - g τ φ) = torusMean f - torusMean g := by
  have hg' : IsTorusIntegrable (fun τ φ => (-1 : ℂ) * g τ φ) := by
    unfold IsTorusIntegrable at *
    exact hg.const_mul (-1)
  have h := hT.add f (fun τ φ => (-1 : ℂ) * g τ φ) hf hg'
  rw [torusMean_const_mul] at h
  have e : (fun τ φ => f τ φ - g τ φ) = (fun τ φ => f τ φ + (-1 : ℂ) * g τ φ) := by
    funext τ φ
    ring
  rw [e, h]
  ring

theorem torusCoef_sub (hT : TorusFacts) (m : ℕ) {M M' : ℝ → ℝ → Matrix (Fin 12) (Fin 12) ℂ}
    (hM : ∀ i j, IsTorusIntegrable (fun τ φ => M τ φ i j)) (hM' : ∀ i j, IsTorusIntegrable (fun τ φ => M' τ φ i j))
    (α : ℤ × ℤ) :
    torusCoef m (fun τ φ => M τ φ - M' τ φ) α = torusCoef m M α - torusCoef m M' α := by
  ext i j
  simp only [torusCoef, Matrix.sub_apply, mul_sub]
  have h1 := torusIntegrable_bdd_mul (hM i j) (g := fun τ φ => (starRingEnd ℂ) (labelPhase m α τ φ)) (Complex.continuous_conj.comp (labelPhase_continuous m α)) 1
    fun τ φ => by rw [Complex.norm_conj, norm_labelPhase]
  have h2 := torusIntegrable_bdd_mul (hM' i j) (g := fun τ φ => (starRingEnd ℂ) (labelPhase m α τ φ)) (Complex.continuous_conj.comp (labelPhase_continuous m α)) 1
    fun τ φ => by rw [Complex.norm_conj, norm_labelPhase]
  exact torusMean_sub hT h1 h2

theorem tripleMatrix_sub (S S' Gω Gω' : Fin 3 → Fin 3 → ℂ) :
    tripleMatrix (S - S') (Gω - Gω') = tripleMatrix S Gω - tripleMatrix S' Gω' := by
  ext i j
  simp only [tripleMatrix, Matrix.sub_apply, modelTriple_eq_coef, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

/-- If `TorusFacts` holds, the coefficient `torusCoef m (tripleMatrix S Gω) α` is `tripleMatrix` of
the coefficients of `S` and `Gω` at `α`. Here `S`, `Gω` have integrable entries on the torus, their
coefficients at `α` are the means of `conj(labelPhase m α) S` and `conj(labelPhase m α) Gω`, and
`TorusFacts` collects the rules for the mean `torusMean`. -/
theorem torusCoef_tripleMatrix (hT : TorusFacts) (m : ℕ) (S Gω : ℝ → ℝ → Fin 3 → Fin 3 → ℂ)
    (hS : ∀ a b, IsTorusIntegrable (fun τ φ => S τ φ a b)) (hG : ∀ a b, IsTorusIntegrable (fun τ φ => Gω τ φ a b))
    (α : ℤ × ℤ) :
    torusCoef m (fun τ φ => tripleMatrix (S τ φ) (Gω τ φ)) α
      = tripleMatrix (fun a b => torusMean (fun τ φ => (starRingEnd ℂ) (labelPhase m α τ φ) * S τ φ a b))
          (fun a b => torusMean (fun τ φ => (starRingEnd ℂ) (labelPhase m α τ φ) * Gω τ φ a b)) := by
  have hcS : ∀ a b, IsTorusIntegrable (fun τ φ => (starRingEnd ℂ) (labelPhase m α τ φ) * S τ φ a b) := fun a b =>
    torusIntegrable_bdd_mul (hS a b) (g := fun τ φ => (starRingEnd ℂ) (labelPhase m α τ φ)) (Complex.continuous_conj.comp (labelPhase_continuous m α)) 1
      fun τ φ => by rw [Complex.norm_conj, norm_labelPhase]
  have hcG : ∀ a b, IsTorusIntegrable (fun τ φ => (starRingEnd ℂ) (labelPhase m α τ φ) * Gω τ φ a b) := fun a b =>
    torusIntegrable_bdd_mul (hG a b) (g := fun τ φ => (starRingEnd ℂ) (labelPhase m α τ φ)) (Complex.continuous_conj.comp (labelPhase_continuous m α)) 1
      fun τ φ => by rw [Complex.norm_conj, norm_labelPhase]
  ext i j
  simp only [torusCoef, tripleMatrix, modelTriple_eq_coef, mul_add, Finset.mul_sum]
  set e : ℝ → ℝ → ℂ := fun τ φ => (starRingEnd ℂ) (labelPhase m α τ φ)
  have hA : ∀ a b, IsTorusIntegrable (fun τ φ => e τ φ * (S τ φ a b * coefS (velOf (Pi.single j 1))
      (gradOf (Pi.single j 1)) (star (velOf (Pi.single i 1))) (star (gradOf (Pi.single i 1))) a b)) := by
    intro a b
    have := (hcS a b).mul_const (coefS (velOf (Pi.single j 1))
      (gradOf (Pi.single j 1)) (star (velOf (Pi.single i 1))) (star (gradOf (Pi.single i 1))) a b)
    refine this.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [e]
    ring
  have hB : ∀ a b, IsTorusIntegrable (fun τ φ => e τ φ * (Gω τ φ a b * coefG (velOf (Pi.single j 1))
      (gradOf (Pi.single j 1)) (star (velOf (Pi.single i 1))) (star (gradOf (Pi.single i 1))) a b)) := by
    intro a b
    have := (hcG a b).mul_const (coefG (velOf (Pi.single j 1))
      (gradOf (Pi.single j 1)) (star (velOf (Pi.single i 1))) (star (gradOf (Pi.single i 1))) a b)
    refine this.congr (Filter.Eventually.of_forall fun z => ?_)
    simp only [e]
    ring
  rw [hT.add _ _ (isTorusIntegrable_sum _ _ fun a _ => isTorusIntegrable_sum _ _ fun b _ => hA a b)
    (isTorusIntegrable_sum _ _ fun a _ => isTorusIntegrable_sum _ _ fun b _ => hB a b)]
  rw [torusMean_finsum hT _ _ fun a _ => isTorusIntegrable_sum _ _ fun b _ => hA a b,
    torusMean_finsum hT _ _ fun a _ => isTorusIntegrable_sum _ _ fun b _ => hB a b]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [torusMean_finsum hT _ _ fun b _ => hA a b]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e1 : (fun τ φ => e τ φ * (S τ φ a b * coefS (velOf (Pi.single j 1)) (gradOf (Pi.single j 1))
        (star (velOf (Pi.single i 1))) (star (gradOf (Pi.single i 1))) a b))
        = fun τ φ => coefS (velOf (Pi.single j 1)) (gradOf (Pi.single j 1))
          (star (velOf (Pi.single i 1))) (star (gradOf (Pi.single i 1))) a b * (e τ φ * S τ φ a b) := by
      funext τ φ
      ring
    rw [e1, torusMean_const_mul]
    ring
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [torusMean_finsum hT _ _ fun b _ => hB a b]
    refine Finset.sum_congr rfl fun b _ => ?_
    have e1 : (fun τ φ => e τ φ * (Gω τ φ a b * coefG (velOf (Pi.single j 1)) (gradOf (Pi.single j 1))
        (star (velOf (Pi.single i 1))) (star (gradOf (Pi.single i 1))) a b))
        = fun τ φ => coefG (velOf (Pi.single j 1)) (gradOf (Pi.single j 1))
          (star (velOf (Pi.single i 1))) (star (gradOf (Pi.single i 1))) a b * (e τ φ * Gω τ φ a b) := by
      funext τ φ
      ring
    rw [e1, torusMean_const_mul]
    ring

end Base


section Charges

open Bridge.Internal.MeanStretch Coercive.Internal.ModeRotation CellCert.CellAnalysis

/-- The charge `c₁ |curl g|² + c₂ |g|² + c₃ |a|²` of a mode vector `U` with gradient part
`g = gradOf U` and velocity part `a = velOf U`. -/
def chargeForm (c₁ c₂ c₃ : ℝ) (U : Fin 12 → ℂ) : ℝ :=
  c₁ * cnormSq (curlOfGrad (gradOf U)) + c₂ * cnormSq (gradOf U) + c₃ * cnormSq (velOf U)

theorem highOwnCharge_eq {V : Type} (P : PotentialData V) (U : Fin 12 → ℂ) :
    highOwnCharge P U = chargeForm (P.youngCurl * P.highStrain) (3 / (2 * Real.sqrt 2) * P.highGrad * P.youngStrain)
      (3 / (2 * Real.sqrt 2) * P.highGrad * P.youngVel) U := by
  unfold highOwnCharge chargeForm
  rw [curlSq_strainOfVec, sumSq_strainOfVec, vecSq_velOf]
  ring

theorem highPartnerCharge_eq {V : Type} (P : PotentialData V) (U : Fin 12 → ℂ) :
    highPartnerCharge P U = chargeForm (P.highStrain / P.youngCurl) (3 / (2 * Real.sqrt 2) * P.highGrad / P.youngVel)
      (3 / (2 * Real.sqrt 2) * P.highGrad / P.youngStrain) U := by
  unfold highPartnerCharge chargeForm
  rw [curlSq_strainOfVec, sumSq_strainOfVec, vecSq_velOf]
  ring

theorem curlOfGrad_wave (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → ℂ) (g : ℤ × ℤ → Fin 3 × Fin 3 → ℂ) (i : Fin 3) :
    curlOfGrad (fun ab => ∑ ι ∈ S, c ι * g ι ab) i = ∑ ι ∈ S, c ι * curlOfGrad (g ι) i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [curlOfGrad]
  | insert a S ha ih =>
    have e : (fun ab => ∑ ι ∈ insert a S, c ι * g ι ab) = c a • g a + (fun ab => ∑ ι ∈ S, c ι * g ι ab) := by
      funext ab
      simp [Finset.sum_insert ha]
    rw [e, curlOfGrad_add, curlOfGrad_smul, ih, Finset.sum_insert ha]

/-- If `TorusFacts` holds and `m ≥ 1`, the mean over the torus of
`cnormSq (fun k => ∑ ι ∈ S, labelPhase m ι τ φ * c ι k)` is `∑ ι ∈ S, cnormSq (c ι)`. So the mean of
the squared norm of a finite family of wave sums is the sum of the squared norms of the
coefficients. -/
theorem torusMean_cnormSq_wave (hT : TorusFacts) {m : ℕ} (hm : 1 ≤ m) {κ : Type*} [Fintype κ]
    (S : Finset (ℤ × ℤ)) (c : ℤ × ℤ → κ → ℂ) :
    torusMean (fun τ φ => ((cnormSq (fun k => ∑ ι ∈ S, labelPhase m ι τ φ * c ι k) : ℝ) : ℂ))
      = ∑ ι ∈ S, ((cnormSq (c ι) : ℝ) : ℂ) := by
  have hint : ∀ k, IsTorusIntegrable (fun τ φ => (((‖∑ ι ∈ S, labelPhase m ι τ φ * c ι k‖ ^ 2 : ℝ)) : ℂ)) := by
    intro k
    refine torusIntegrable_of_continuous hT ?_ ((∑ ι ∈ S, ‖c ι k‖) ^ 2) fun τ φ => ?_
    · have h1 : Continuous (fun z : ℝ × ℝ => ∑ ι ∈ S, labelPhase m ι z.1 z.2 * c ι k) :=
        continuous_finsetSum _ fun ι _ => (labelPhase_continuous m ι).mul continuous_const
      exact Complex.continuous_ofReal.comp (h1.norm.pow 2)
    · rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      have h2 : ‖∑ ι ∈ S, labelPhase m ι τ φ * c ι k‖ ≤ ∑ ι ∈ S, ‖c ι k‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ι _ => ?_)
        rw [norm_mul, norm_labelPhase, one_mul]
      exact pow_le_pow_left₀ (norm_nonneg _) h2 2
  have e : (fun τ φ => ((cnormSq (fun k => ∑ ι ∈ S, labelPhase m ι τ φ * c ι k) : ℝ) : ℂ))
      = fun τ φ => ∑ k : κ, (((‖∑ ι ∈ S, labelPhase m ι τ φ * c ι k‖ ^ 2 : ℝ)) : ℂ) := by
    funext τ φ
    simp only [cnormSq, Complex.ofReal_sum]
  rw [e, torusMean_finsum hT _ _ fun k _ => hint k]
  simp only [torusMean_wave_normSq hT hm, cnormSq, Complex.ofReal_sum]
  exact Finset.sum_comm

theorem chargeForm_wave (c₁ c₂ c₃ : ℝ) (m : ℕ) (S : Finset (ℤ × ℤ)) (X : ℤ × ℤ → Fin 12 → ℂ) (τ φ : ℝ) :
    chargeForm c₁ c₂ c₃ (waveSum m S X τ φ)
      = c₁ * cnormSq (fun i => ∑ ι ∈ S, labelPhase m ι τ φ * curlOfGrad (gradOf (X ι)) i)
        + c₂ * cnormSq (fun ab => ∑ ι ∈ S, labelPhase m ι τ φ * gradOf (X ι) ab)
        + c₃ * cnormSq (fun a => ∑ ι ∈ S, labelPhase m ι τ φ * velOf (X ι) a) := by
  unfold chargeForm
  have e : (fun i => curlOfGrad (gradOf (waveSum m S X τ φ)) i)
      = fun i => ∑ ι ∈ S, labelPhase m ι τ φ * curlOfGrad (gradOf (X ι)) i := by
    funext i
    exact curlOfGrad_wave S (fun ι => labelPhase m ι τ φ) (fun ι => gradOf (X ι)) i
  have e' : curlOfGrad (gradOf (waveSum m S X τ φ)) = fun i => curlOfGrad (gradOf (waveSum m S X τ φ)) i := rfl
  rw [e', e]
  rfl

theorem chargeForm_wave_continuous (c₁ c₂ c₃ : ℝ) (m : ℕ) (S : Finset (ℤ × ℤ)) (X : ℤ × ℤ → Fin 12 → ℂ) :
    Continuous (fun z : ℝ × ℝ => chargeForm c₁ c₂ c₃ (waveSum m S X z.1 z.2)) := by
  unfold chargeForm cnormSq
  have hw : ∀ j, Continuous (fun z : ℝ × ℝ => waveSum m S X z.1 z.2 j) := waveSum_continuous m S X
  have hg : ∀ ab : Fin 3 × Fin 3, Continuous (fun z : ℝ × ℝ => gradOf (waveSum m S X z.1 z.2) ab) := fun ab => hw _
  have hv : ∀ a : Fin 3, Continuous (fun z : ℝ × ℝ => velOf (waveSum m S X z.1 z.2) a) := fun a => hw _
  have hc : ∀ i : Fin 3, Continuous (fun z : ℝ × ℝ => curlOfGrad (gradOf (waveSum m S X z.1 z.2)) i) := by
    intro i
    unfold curlOfGrad
    exact continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun l _ => continuous_const.mul (hg (l, j))
  refine ((continuous_const.mul (continuous_finsetSum _ fun i _ => (hc i).norm.pow 2)).add
    (continuous_const.mul (continuous_finsetSum _ fun i _ => (hg i).norm.pow 2))).add
    (continuous_const.mul (continuous_finsetSum _ fun i _ => (hv i).norm.pow 2))

/-- If `TorusFacts` holds and `m ≥ 1`, the mean over the torus of
`chargeForm c₁ c₂ c₃ (waveSum m S X)` is `∑ ι ∈ S, chargeForm c₁ c₂ c₃ (X ι)`. Here
`waveSum m S X τ φ` is `∑ ι ∈ S, labelPhase m ι τ φ * X ι`, and `TorusFacts` collects the rules for
the mean `torusMean`. -/
theorem torusMean_chargeForm_wave (hT : TorusFacts) {m : ℕ} (hm : 1 ≤ m) (c₁ c₂ c₃ : ℝ) (S : Finset (ℤ × ℤ))
    (X : ℤ × ℤ → Fin 12 → ℂ) :
    torusMean (fun τ φ => ((chargeForm c₁ c₂ c₃ (waveSum m S X τ φ) : ℝ) : ℂ))
      = ∑ ι ∈ S, ((chargeForm c₁ c₂ c₃ (X ι) : ℝ) : ℂ) := by
  simp only [chargeForm_wave]
  have i1 : IsTorusIntegrable (fun τ φ => ((cnormSq (fun i => ∑ ι ∈ S, labelPhase m ι τ φ *
      curlOfGrad (gradOf (X ι)) i) : ℝ) : ℂ)) := by
    have h := chargeForm_wave_continuous 1 0 0 m S X
    refine torusIntegrable_of_continuous hT ?_ (∑ i : Fin 3, (∑ ι ∈ S, ‖curlOfGrad (gradOf (X ι)) i‖) ^ 2)
      fun τ φ => ?_
    · have e : (fun z : ℝ × ℝ => ((cnormSq (fun i => ∑ ι ∈ S, labelPhase m ι z.1 z.2 *
          curlOfGrad (gradOf (X ι)) i) : ℝ) : ℂ))
          = fun z => ((chargeForm 1 0 0 (waveSum m S X z.1 z.2) : ℝ) : ℂ) := by
        funext z
        rw [chargeForm_wave]
        ring_nf
      rw [e]
      exact Complex.continuous_ofReal.comp h
    · rw [Complex.norm_real]
      simp only [cnormSq]
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ι _ => ?_)
      rw [norm_mul, norm_labelPhase, one_mul]
  have i2 : IsTorusIntegrable (fun τ φ => ((cnormSq (fun ab => ∑ ι ∈ S, labelPhase m ι τ φ *
      gradOf (X ι) ab) : ℝ) : ℂ)) := by
    have h := chargeForm_wave_continuous 0 1 0 m S X
    refine torusIntegrable_of_continuous hT ?_ (∑ ab : Fin 3 × Fin 3, (∑ ι ∈ S, ‖gradOf (X ι) ab‖) ^ 2)
      fun τ φ => ?_
    · have e : (fun z : ℝ × ℝ => ((cnormSq (fun ab => ∑ ι ∈ S, labelPhase m ι z.1 z.2 *
          gradOf (X ι) ab) : ℝ) : ℂ))
          = fun z => ((chargeForm 0 1 0 (waveSum m S X z.1 z.2) : ℝ) : ℂ) := by
        funext z
        rw [chargeForm_wave]
        ring_nf
      rw [e]
      exact Complex.continuous_ofReal.comp h
    · rw [Complex.norm_real]
      simp only [cnormSq]
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ι _ => ?_)
      rw [norm_mul, norm_labelPhase, one_mul]
  have i3 : IsTorusIntegrable (fun τ φ => ((cnormSq (fun a => ∑ ι ∈ S, labelPhase m ι τ φ *
      velOf (X ι) a) : ℝ) : ℂ)) := by
    have h := chargeForm_wave_continuous 0 0 1 m S X
    refine torusIntegrable_of_continuous hT ?_ (∑ a : Fin 3, (∑ ι ∈ S, ‖velOf (X ι) a‖) ^ 2)
      fun τ φ => ?_
    · have e : (fun z : ℝ × ℝ => ((cnormSq (fun a => ∑ ι ∈ S, labelPhase m ι z.1 z.2 *
          velOf (X ι) a) : ℝ) : ℂ))
          = fun z => ((chargeForm 0 0 1 (waveSum m S X z.1 z.2) : ℝ) : ℂ) := by
        funext z
        rw [chargeForm_wave]
        ring_nf
      rw [e]
      exact Complex.continuous_ofReal.comp h
    · rw [Complex.norm_real]
      simp only [cnormSq]
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ι _ => ?_)
      rw [norm_mul, norm_labelPhase, one_mul]
  have e : (fun τ φ => ((c₁ * cnormSq (fun i => ∑ ι ∈ S, labelPhase m ι τ φ * curlOfGrad (gradOf (X ι)) i)
        + c₂ * cnormSq (fun ab => ∑ ι ∈ S, labelPhase m ι τ φ * gradOf (X ι) ab)
        + c₃ * cnormSq (fun a => ∑ ι ∈ S, labelPhase m ι τ φ * velOf (X ι) a) : ℝ) : ℂ))
      = fun τ φ => ((c₁ : ℂ) * ((cnormSq (fun i => ∑ ι ∈ S, labelPhase m ι τ φ * curlOfGrad (gradOf (X ι)) i) : ℝ) : ℂ)
        + (c₂ : ℂ) * ((cnormSq (fun ab => ∑ ι ∈ S, labelPhase m ι τ φ * gradOf (X ι) ab) : ℝ) : ℂ))
        + (c₃ : ℂ) * ((cnormSq (fun a => ∑ ι ∈ S, labelPhase m ι τ φ * velOf (X ι) a) : ℝ) : ℂ) := by
    funext τ φ
    push_cast
    ring
  rw [e]
  have j1 : IsTorusIntegrable (fun τ φ => (c₁ : ℂ) * ((cnormSq (fun i => ∑ ι ∈ S, labelPhase m ι τ φ *
      curlOfGrad (gradOf (X ι)) i) : ℝ) : ℂ)) := Integrable.const_mul i1 _
  have j2 : IsTorusIntegrable (fun τ φ => (c₂ : ℂ) * ((cnormSq (fun ab => ∑ ι ∈ S, labelPhase m ι τ φ *
      gradOf (X ι) ab) : ℝ) : ℂ)) := Integrable.const_mul i2 _
  have j3 : IsTorusIntegrable (fun τ φ => (c₃ : ℂ) * ((cnormSq (fun a => ∑ ι ∈ S, labelPhase m ι τ φ *
      velOf (X ι) a) : ℝ) : ℂ)) := Integrable.const_mul i3 _
  rw [hT.add _ _ (torusIntegrable_add j1 j2) j3, hT.add _ _ j1 j2, torusMean_const_mul, torusMean_const_mul,
    torusMean_const_mul, torusMean_cnormSq_wave hT hm, torusMean_cnormSq_wave hT hm, torusMean_cnormSq_wave hT hm]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ι _ => ?_
  simp only [chargeForm]
  push_cast
  rfl

end Charges

end ModelPart

end Internal

end Assembly

end CertCell

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CertCell.Assembly.Internal.ModelPart

open MeasureTheory in
/-- Let `hs, hg ≥ 0`, `yc, ys, yv > 0`, `a = 3 / (2 * √2) * hg`, and for all `u : Fin 3 → ℂ` assume
`cnormSq (((S + Sᵀ) / 2) *ᵥ u) ≤ hs ^ 2 * cnormSq u`, `cnormSq (Gω *ᵥ u) ≤ hg ^ 2 * cnormSq u`.
Then `-(chargeForm (yc * hs) (a * ys) (a * yv) U + chargeForm (hs / yc) (a / yv) (a / ys) V)`
is at most `2 * (pairSesq (tripleMatrix S Gω) U V).re` for all `U`, `V`. By Young's inequality. -/
theorem young_pointwise (S Gω : Fin 3 → Fin 3 → ℂ) (hs hg yc ys yv : ℝ) (hhs : 0 ≤ hs) (hhg : 0 ≤ hg)
    (hyc : 0 < yc) (hys : 0 < ys) (hyv : 0 < yv)
    (hS : ∀ u : Fin 3 → ℂ, Breakdown.cnormSq (fun i => ∑ j : Fin 3, ((S i j + S j i) / 2) * u j) ≤ hs ^ 2 * Breakdown.cnormSq u)
    (hG : ∀ u : Fin 3 → ℂ, Breakdown.cnormSq (fun j => ∑ l : Fin 3, Gω j l * u l) ≤ hg ^ 2 * Breakdown.cnormSq u)
    (U V : Fin 12 → ℂ) :
    -(chargeForm (yc * hs) (3 / (2 * Real.sqrt 2) * hg * ys) (3 / (2 * Real.sqrt 2) * hg * yv) U
        + chargeForm (hs / yc) (3 / (2 * Real.sqrt 2) * hg / yv) (3 / (2 * Real.sqrt 2) * hg / ys) V)
      ≤ 2 * (CellCert.CellEnergy.matrixSesq (tripleMatrix S Gω) U V).re := by
  have hc : ∀ j l, Breakdown.curlGradOfSecondDeriv (ModelPart.curlGradPreimage Gω) (j, l) = Gω j l := curlGradOfSecondDeriv_preimage Gω
  rw [sesq_tripleMatrix, modelTriple_eq_stretchTriple]
  have hB := Bridge.stretchTripleBound (fun ij => S ij.1 ij.2) (ModelPart.curlGradPreimage Gω) hs hg hhs hhg (fun u => hS u)
    (fun u => by simpa only [hc] using hG u) (velOf V) (gradOf V) (star (velOf U)) (star (gradOf U))
  rw [curlOfGrad_star, cnormSq_star, cnormSq_star, cnormSq_star] at hB
  set cU := Breakdown.cnormSq (curlOfGrad (gradOf U))
  set cV := Breakdown.cnormSq (curlOfGrad (gradOf V))
  set gU := Breakdown.cnormSq (gradOf U)
  set gV := Breakdown.cnormSq (gradOf V)
  set aU := Breakdown.cnormSq (velOf U)
  set aV := Breakdown.cnormSq (velOf V)
  have n0 : ∀ x : Fin 3 → ℂ, 0 ≤ Breakdown.cnormSq x := fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have n1 : ∀ x : Fin 3 × Fin 3 → ℂ, 0 ≤ Breakdown.cnormSq x := fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have y1 := two_sqrt_mul_le cU cV yc (n0 _) (n0 _) hyc
  have y2 := two_sqrt_mul_le gU aV ys (n1 _) (n0 _) hys
  have y3 := two_sqrt_mul_le aU gV yv (n0 _) (n1 _) hyv
  have hk : 0 ≤ 3 / (2 * Real.sqrt 2) * hg := by positivity
  have m1 := mul_le_mul_of_nonneg_left y1 hhs
  have m2 := mul_le_mul_of_nonneg_left y2 hk
  have m3 := mul_le_mul_of_nonneg_left y3 hk
  have e := Complex.abs_re_le_norm (Bridge.stretchTriple (fun ij => S ij.1 ij.2) (ModelPart.curlGradPreimage Gω) (velOf V) (gradOf V)
    (star (velOf U)) (star (gradOf U)))
  have := neg_abs_le (Bridge.stretchTriple (fun ij => S ij.1 ij.2) (ModelPart.curlGradPreimage Gω) (velOf V) (gradOf V)
    (star (velOf U)) (star (gradOf U))).re
  have f1 : hs * (yc * cU + cV / yc) = yc * hs * cU + hs / yc * cV := by field_simp
  have f2 : 3 / (2 * Real.sqrt 2) * hg * (ys * gU + aV / ys)
      = 3 / (2 * Real.sqrt 2) * hg * ys * gU + 3 / (2 * Real.sqrt 2) * hg / ys * aV := by field_simp
  have f3 : 3 / (2 * Real.sqrt 2) * hg * (yv * aU + gV / yv)
      = 3 / (2 * Real.sqrt 2) * hg * yv * aU + 3 / (2 * Real.sqrt 2) * hg / yv * gV := by field_simp
  have s1 : Real.sqrt cV * Real.sqrt cU = Real.sqrt cU * Real.sqrt cV := mul_comm _ _
  have s2 : Real.sqrt aV * Real.sqrt gU = Real.sqrt gU * Real.sqrt aV := mul_comm _ _
  unfold chargeForm
  nlinarith [hB, m1, m2, m3, f1, f2, f3, s1, s2]

end Breakdown.CertCell.Assembly.Internal.ModelPart
