/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCell.EnergyPair
public import NavierStokes.Unforced.FracCell.ModeGradSquare
public import NavierStokes.Unforced.FracCell.ModelFormParts

/-!
# The entries of the pair matrix of a cell are integrable

Each entry of the pair matrix of a cell is an integral over the rectangle of a product of modes of
the model fields, entries of the local matrix and basis polynomials, all bounded there.
`Breakdown.CellCert.CellEnergy.pairIntegrable_holds` proves `PairIntegrableStatement`: in an energy
setting, the weight `r` times the pair expression at two basis elements is integrable on the
rectangle. The proof works with functions that are measurable and bounded on the rectangle, and
`Breakdown.FracInternal.EnergyPairIntegrable.bdd_mode` puts the modes of a bounded measurable field
of matrices in this class. `NavierStokes.Unforced.FracCell.CellAnalysisAssembly` uses the result.

## Motivation

Each entry of the pair matrix of a cell is an integral over the rectangle of a product of
modes of the model fields, of entries of the local matrix and of basis polynomials. Do these
integrals exist? This module proves it. It serves the analogue with fractional dissipation,
in the bound of one cell; the cell layer of the unforced equations also reaches it
(question `unforced`).

## The idea

Call a function on the half plane bounded on the cell if it is measurable up to a null set
on the rectangle and bounded there. Such functions are integrable on the rectangle, and the
class is closed under sums, products, conjugates and finite sums; continuous functions
belong to it. The model strain and the model curl gradient are bounded on `ℝ³`: inside the
cell region by a clause of the form data, outside because they continue the centre field,
which decays. So their angular modes are bounded on the cell. The entries of the local
matrix are measurable and bounded by a clause of the cell scalars. The integrand of an entry
is a polynomial expression in such functions.

## Main results

* **all** `Breakdown.CellCert.CellEnergy.pairIntegrable_holds`: the proposition
  `PairIntegrableStatement`: in an energy setting, for resolved modes `n`, `n'` and slots
  `τ`, `τ'`, the weight `r` times the pair expression at the basis elements of `τ`, `τ'` is
  integrable on the rectangle.
* **general lemma** `Breakdown.FracInternal.EnergyPairIntegrable.Bdd.integrableOn`: such a function
  is integrable on the rectangle.
* **general lemma** `Breakdown.FracInternal.EnergyPairIntegrable.bdd_mode`: the angular modes of a
  measurable field of matrices that is bounded on `ℝ³` are in the class.
* **general lemma** `Breakdown.FracInternal.EnergyPairIntegrable.bdd_wave`,
  `Breakdown.FracInternal.EnergyPairIntegrable.bdd_msesq`: the wave form and the matrix form
  of functions of the class are in the class.

The module has 12 further public lemmas of the same kind.

## Relations

`Breakdown.CellCert.CellEnergy.PairIntegrableStatement` is defined in
`NavierStokes.Unforced.FracCell.EnergyPair`. The bounds of the model fields outside the cell
region use lemmas of `NavierStokes.Unforced.FracCell.ModelFormParts`. The result is used by
`NavierStokes.Unforced.FracCell.CellAnalysisAssembly`; the class is used by
`NavierStokes.Unforced.FracCell.SharpModeExpansionRegular` and
`NavierStokes.Unforced.CertCell.LowSlotFormValue`.

The module uses the shared lemmas `Breakdown.CellCert.CellAnalysis.BoundedOnRect` of
`NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis`.

The module uses the shared lemmas `Breakdown.CellCert.CellAnalysis.BoundedOnRect.mul`,
`Breakdown.CellCert.CellAnalysis.BoundedOnRect.sum` and
`Breakdown.CellCert.CellAnalysis.BoundedOnRect.of_continuous` of
`NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis`.

## What stays open

Nothing: the proposition is proved as stated. The bounds on the model fields and on the local
matrix are clauses of the form data and of the cell scalars.
-/

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace Breakdown.FracInternal.EnergyPairIntegrable

open SteadyCert CellCert CellCert.CellAnalysis CellCert.CellEnergy Assembly
open CellCert.CellAnalysis.LowEntry.Internal CellCert.CellAnalysis.ModeGradSquare.Internal CellCert.ModelFormInternal

/-- A function `f` that is almost everywhere strongly measurable and bounded on the rectangle of a
cell box `K` is integrable there. The hypothesis is
`Breakdown.CellCert.CellAnalysis.BoundedOnRect K f`. -/
theorem Bdd.integrableOn {K : CellBox} {f : ℝ × ℝ → ℂ} (hf : CellCert.CellAnalysis.BoundedOnRect K f) : IntegrableOn f K.rect := by
  obtain ⟨hm, C, hC⟩ := hf
  refine ⟨hm, HasFiniteIntegral.restrict_of_bounded (C := C) (CellCert.CellAnalysis.rect_compact K).measure_lt_top ?_⟩
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp
  exact hC p hp

theorem bdd_basis (K : CellBox) (B : CellBases) (j l : ℕ) : CellCert.CellAnalysis.BoundedOnRect K (fun p => ((basisFn B j l p : ℝ) : ℂ)) := by
  refine CellCert.CellAnalysis.BoundedOnRect.of_continuous (K := K) ?_
  simp only [basisFn, CellBases.radialPoly, CellBases.heightPoly]
  fun_prop

theorem bdd_slot_fst (K : CellBox) (B : CellBases) {Q : ℕ} (τ : LowSlot Q) (a b : Fin 3) :
    CellCert.CellAnalysis.BoundedOnRect K (fun p => (slotValue B τ p).1 a b) := by
  cases τ with
  | strain a' b' j l =>
    by_cases h : a = a' ∧ b = b'
    · simp only [slotValue, ite_eq_left h]
      exact bdd_basis K B j l
    · simp only [slotValue, ite_eq_right h]
      exact CellCert.CellAnalysis.BoundedOnRect.const (K := K) 0
  | velocity a' j l =>
    simp only [slotValue]
    exact CellCert.CellAnalysis.BoundedOnRect.const (K := K) 0

theorem bdd_slot_snd (K : CellBox) (B : CellBases) {Q : ℕ} (τ : LowSlot Q) (a : Fin 3) :
    CellCert.CellAnalysis.BoundedOnRect K (fun p => (slotValue B τ p).2 a) := by
  cases τ with
  | strain a' b' j l =>
    simp only [slotValue]
    exact CellCert.CellAnalysis.BoundedOnRect.const (K := K) 0
  | velocity a' j l =>
    by_cases h : a = a'
    · simp only [slotValue, ite_eq_left h]
      exact bdd_basis K B j l
    · simp only [slotValue, ite_eq_right h]
      exact CellCert.CellAnalysis.BoundedOnRect.const (K := K) 0

theorem bdd_mode {K : CellBox} (hK : IsCellBox K) (m : ℕ) (n : ℤ) {G : Space → (Space →L[ℝ] Space)}
    (hG : AEStronglyMeasurable G volume) (C : ℝ) (hC : ∀ y, ‖G y‖ ≤ C) (a b : Fin 3) :
    CellCert.CellAnalysis.BoundedOnRect K (fun p => modeMat m n G p.1 p.2 a b) := by
  refine ⟨gm_meas K hK m n hG a b, C, fun p _ => ?_⟩
  have e := gradMode_eq m n G a b p
  unfold gradMode at e
  show ‖modeMat m n G p.1 p.2 a b‖ ≤ C
  rw [e, norm_mul]
  have hi : ‖∫ θ in Ioo (-Real.pi) Real.pi, gradKernel m n a b θ (G (cylPoint p.1 θ p.2))‖ ≤
      C * volume.real (Ioo (-Real.pi) Real.pi) :=
    norm_setIntegral_le_of_norm_le_const measure_Ioo_lt_top
      (fun θ _ => (gradKernel_bound m n a b θ _).trans (hC _))
  rw [Real.volume_real_Ioo] at hi
  have hp := Real.pi_pos
  have hn : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hn]
  rw [max_eq_left (by linarith)] at hi
  calc 1 / (2 * Real.pi) * ‖∫ θ in Ioo (-Real.pi) Real.pi, gradKernel m n a b θ (G (cylPoint p.1 θ p.2))‖
      ≤ 1 / (2 * Real.pi) * (C * (Real.pi - -Real.pi)) := by gcongr
    _ = C := by field_simp; ring

theorem bdd_curl {K : CellBox} {s : ℝ × ℝ → Fin 3 → Fin 3 → ℂ} (hs : ∀ a b, CellCert.CellAnalysis.BoundedOnRect K (fun p => s p a b))
    (i : Fin 3) : CellCert.CellAnalysis.BoundedOnRect K (fun p => curlComp (s p) i) := by
  simp only [curlComp]
  exact CellCert.CellAnalysis.BoundedOnRect.sum _ fun j _ => CellCert.CellAnalysis.BoundedOnRect.sum _ fun l _ => CellCert.CellAnalysis.BoundedOnRect.mul (CellCert.CellAnalysis.BoundedOnRect.const _) (hs l j)

theorem bdd_coupling {K : CellBox} {M : ℝ × ℝ → Fin 3 → Fin 3 → ℂ} {v : ℝ × ℝ → Fin 3 → ℂ}
    (hM : ∀ a b, CellCert.CellAnalysis.BoundedOnRect K (fun p => M p a b)) (hv : ∀ a, CellCert.CellAnalysis.BoundedOnRect K (fun p => v p a)) (i l : Fin 3) :
    CellCert.CellAnalysis.BoundedOnRect K (fun p => couplingMap (M p) (v p) i l) := by
  simp only [couplingMap, bracketMat]
  exact CellCert.CellAnalysis.BoundedOnRect.add (CellCert.CellAnalysis.BoundedOnRect.neg (CellCert.CellAnalysis.BoundedOnRect.sum _ fun j _ => CellCert.CellAnalysis.BoundedOnRect.mul (CellCert.CellAnalysis.BoundedOnRect.const _)
      (CellCert.CellAnalysis.BoundedOnRect.sum _ fun b _ => CellCert.CellAnalysis.BoundedOnRect.mul (hM j b) (hv b))))
    (CellCert.CellAnalysis.BoundedOnRect.mul (CellCert.CellAnalysis.BoundedOnRect.const _) (CellCert.CellAnalysis.BoundedOnRect.sum _ fun q _ => CellCert.CellAnalysis.BoundedOnRect.mul
      (CellCert.CellAnalysis.BoundedOnRect.sum _ fun j _ => CellCert.CellAnalysis.BoundedOnRect.mul (CellCert.CellAnalysis.BoundedOnRect.const _) (hv j)) (hM l q)))

theorem bdd_wave {K : CellBox} {Sm Gm Gm' s s' : ℝ × ℝ → Fin 3 → Fin 3 → ℂ} {v v' : ℝ × ℝ → Fin 3 → ℂ}
    (hSm : ∀ a b, CellCert.CellAnalysis.BoundedOnRect K (fun p => Sm p a b)) (hGm : ∀ a b, CellCert.CellAnalysis.BoundedOnRect K (fun p => Gm p a b))
    (hGm' : ∀ a b, CellCert.CellAnalysis.BoundedOnRect K (fun p => Gm' p a b)) (hs : ∀ a b, CellCert.CellAnalysis.BoundedOnRect K (fun p => s p a b))
    (hs' : ∀ a b, CellCert.CellAnalysis.BoundedOnRect K (fun p => s' p a b)) (hv : ∀ a, CellCert.CellAnalysis.BoundedOnRect K (fun p => v p a))
    (hv' : ∀ a, CellCert.CellAnalysis.BoundedOnRect K (fun p => v' p a)) :
    CellCert.CellAnalysis.BoundedOnRect K (fun p => waveForm (Sm p) (Gm p) (Gm' p) (s p) (v p) (s' p) (v' p)) := by
  have hc := bdd_curl hs
  have hc' := bdd_curl hs'
  have hk := bdd_coupling hGm hv'
  have hk' := bdd_coupling hGm' hv
  simp only [waveForm, entryPairing]
  exact CellCert.CellAnalysis.BoundedOnRect.add (CellCert.CellAnalysis.BoundedOnRect.add (CellCert.CellAnalysis.BoundedOnRect.neg (CellCert.CellAnalysis.BoundedOnRect.sum _ fun a _ => CellCert.CellAnalysis.BoundedOnRect.mul (CellCert.CellAnalysis.BoundedOnRect.conj (hc a))
      (CellCert.CellAnalysis.BoundedOnRect.sum _ fun b _ => CellCert.CellAnalysis.BoundedOnRect.mul (hSm a b) (hc' b))))
    (CellCert.CellAnalysis.BoundedOnRect.mul (CellCert.CellAnalysis.BoundedOnRect.const _) (CellCert.CellAnalysis.BoundedOnRect.sum _ fun a _ => CellCert.CellAnalysis.BoundedOnRect.sum _ fun b _ => CellCert.CellAnalysis.BoundedOnRect.mul (hk a b) (CellCert.CellAnalysis.BoundedOnRect.conj (hs a b)))))
    (CellCert.CellAnalysis.BoundedOnRect.mul (CellCert.CellAnalysis.BoundedOnRect.const _) (CellCert.CellAnalysis.BoundedOnRect.sum _ fun a _ => CellCert.CellAnalysis.BoundedOnRect.sum _ fun b _ => CellCert.CellAnalysis.BoundedOnRect.mul (hs' a b) (CellCert.CellAnalysis.BoundedOnRect.conj (hk' a b))))

theorem bdd_msesq {K : CellBox} {A : ℝ × ℝ → Matrix (Fin 12) (Fin 12) ℂ} {U U' : ℝ × ℝ → Fin 12 → ℂ}
    (hA : ∀ i j, CellCert.CellAnalysis.BoundedOnRect K (fun p => A p i j)) (hU : ∀ i, CellCert.CellAnalysis.BoundedOnRect K (fun p => U p i)) (hU' : ∀ i, CellCert.CellAnalysis.BoundedOnRect K (fun p => U' p i)) :
    CellCert.CellAnalysis.BoundedOnRect K (fun p => matrixSesq (A p) (U p) (U' p)) := by
  simp only [matrixSesq]
  exact CellCert.CellAnalysis.BoundedOnRect.sum _ fun i _ => CellCert.CellAnalysis.BoundedOnRect.sum _ fun j _ => CellCert.CellAnalysis.BoundedOnRect.mul (CellCert.CellAnalysis.BoundedOnRect.mul (CellCert.CellAnalysis.BoundedOnRect.conj (hU i)) (hA i j)) (hU' j)

end Breakdown.FracInternal.EnergyPairIntegrable

namespace Breakdown.CellCert.CellEnergy

open CellAnalysis CellFormula SteadyCert Assembly
open Breakdown.FracInternal.EnergyPairIntegrable CellCert.ModelFormInternal

theorem pairIntegrable_holds : PairIntegrableStatement := by
  intro α D _ _ k N c K B S modes Q q I v G H u h n n' τ τ'
  obtain ⟨hm, -, -, hK, -, hsc, -, -, hf⟩ := h
  subst hm
  obtain ⟨C, hC⟩ := hf.model_bounded
  obtain ⟨Cc, hCc⟩ := hf.centre_bounds
  have hCc0 := centre_nonneg hCc
  have hSb : ∀ y, ‖c.modelStrain y‖ ≤ max C Cc := by
    intro y
    by_cases hy : y ∈ c.cellRegion
    · exact (hC y hy).2.2.1.trans (le_max_left _ _)
    · rw [(hf.model_outside y hy).1]
      exact ((symPart_le _).trans ((hCc y).2.1.trans
        (mul_le_of_le_one_right hCc0 (rpow_neg_le_one y 2 (by norm_num))))).trans (le_max_right _ _)
  have hGb : ∀ y, ‖c.modelCurlGrad y‖ ≤ max C (81 * Cc) := by
    intro y
    by_cases hy : y ∈ c.cellRegion
    · exact (hC y hy).2.2.2.trans (le_max_left _ _)
    · rw [(hf.model_outside y hy).2]
      refine ((curlGrad_norm _).trans ?_).trans (le_max_right _ _)
      have := (hCc y).2.2.trans (mul_le_of_le_one_right hCc0 (rpow_neg_le_one y 3 (by norm_num)))
      linarith
  have hSm : ∀ (β : ℤ) (a b : Fin 3), CellAnalysis.BoundedOnRect K (fun p => CellScalars.strainMode c β p a b) :=
    fun β a b => bdd_mode hK c.order β hf.model_measurable.2.2.1 _ hSb a b
  have hGm : ∀ (β : ℤ) (a b : Fin 3), CellAnalysis.BoundedOnRect K (fun p => CellScalars.curlGradMode c β p a b) :=
    fun β a b => bdd_mode hK c.order β hf.model_measurable.2.2.2 _ hGb a b
  have hw : CellAnalysis.BoundedOnRect K (fun p => ((K.lineWeight p.1 * CellScalars.rHat K p : ℝ) : ℂ)) := by
    have e : (fun p : ℝ × ℝ => ((K.lineWeight p.1 * CellScalars.rHat K p : ℝ) : ℂ)) = fun p => ((p.1 : ℝ) : ℂ) :=
      funext fun p => by rw [CellAnalysis.lw_rHat]
    rw [e]
    exact CellAnalysis.BoundedOnRect.of_continuous (K := K) (by fun_prop)
  refine Bdd.integrableOn (CellAnalysis.BoundedOnRect.mul hw ?_)
  simp only [pairSesq]
  refine CellAnalysis.BoundedOnRect.add (bdd_wave (hSm _) (hGm _) (hGm _) (bdd_slot_fst K B τ) (bdd_slot_fst K B τ')
    (bdd_slot_snd K B τ) (bdd_slot_snd K B τ')) ?_
  by_cases hnn : (n : ℤ) = n'
  · simp only [ite_eq_left hnn]
    obtain ⟨hlm, CL, hCL⟩ := hsc.data_regular.1 n n.2
    refine bdd_msesq (fun i j => ⟨(hlm i j).aestronglyMeasurable, CL, fun p hp => hCL p hp i j⟩)
      (CellAnalysis.BoundedOnRect.pairVec (bdd_slot_fst K B τ) (bdd_slot_snd K B τ))
      (CellAnalysis.BoundedOnRect.pairVec (bdd_slot_fst K B τ') (bdd_slot_snd K B τ'))
  · simp only [ite_eq_right hnn]
    exact CellAnalysis.BoundedOnRect.const (K := K) 0

end Breakdown.CellCert.CellEnergy
