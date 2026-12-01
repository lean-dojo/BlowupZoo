/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.RowProfileDefs
public import NavierStokes.Unforced.FracCell.EnergyPairIntegrable
public import NavierStokes.Unforced.FracCell.EnergyRadialForm

/-!
# The form of a cell built from a matrix field, evaluated on the data of the cell

Some parts of the bound for one cell are integrals over the cell of a pointwise sesquilinear form in
the nine entries of the strain mode and the three of the velocity mode. By
`Breakdown.CertCell.CellCalculus.lowSlotFormValue_holds`, the matrix `lowSlotForm L A` applied to a
data vector `u` gives this integral for the polynomials `lowStrainOf L u n` and
`lowVelocityOf L u n` that `u` defines. The matrix field `A` must be measurable and bounded on the
rectangle, and `NavierStokes.Unforced.CertCell.CellLayerPartProofs` uses the theorem.

## Motivation

Some parts of the bound for one cell are integrals over the cell of a pointwise sesquilinear
form in twelve numbers (nine entries of the strain mode, three of the velocity mode). In
the finite problem this integral must be a matrix applied to the data of the cell. This module
proves that the matrix `lowSlotForm L A` does this for the polynomial part that the data
store. It serves the cell calculus of the cell layer (question `unforced`).

## The idea

The low slots of a layout are the coefficients of the strain modes (degree at most `Q` in `r`
and `z`) and of the velocity modes (degree below `Q`) in the polynomial basis of the cell. A
data vector `u` therefore defines, for each resolved mode `n`, polynomial functions
`lowStrainOf L u n` and `lowVelocityOf L u n` on the cell. The pair of them at a point is a
linear combination of the unit slots with the coefficients `u`. Insert this into the
sesquilinear form `matrixSesq (A p)` and integrate with the weight `r`: the result is a double
sum over slots of `conj (u σ) · Gm σ σ' · u σ'`, where `Gm` is the Gram matrix of the unit
slots for the weight `A`. This double sum is the value of the form built from the slot rows.
The matrix field `A` must be measurable and bounded on the rectangle so that the integrals
exist.

## Main results

* **all** `Breakdown.CertCell.CellCalculus.lowSlotFormValue_holds`: the proposition
  `LowSlotFormValueStatement`. For every cell layout `L` with a valid box, every matrix field
  `A` on the plane with measurable entries that are bounded on the rectangle, and every data
  vector `u`, `quadFormValue (lowSlotForm L A) u` is the sum over the resolved modes of the
  real part of the integral over the box of `lineWeight · rHat` (which is `r`) times
  `matrixSesq (A p)` at the pair vector of `lowStrainOf L u n` and `lowVelocityOf L u n`.
* **all** `Breakdown.CertCell.CellCalculus.LowSlotForm.Internal.pair_expand`: the pair vector
  of the low strain and the low velocity of `u` at a point is the sum over the slots of
  `u (slotIndex (layoutIndex L) n s)` times the pair vector of the unit slot `s`.
* **all** `Breakdown.CertCell.CellCalculus.LowSlotForm.Internal.value_slot`: the value of
  `formOfRows (slotRow I) Gm` at `u` is the real part of
  `∑ σ, conj (u σ) * ∑ σ', Gm σ σ' * u σ'` over the slots.
* **general lemma** `Breakdown.CertCell.CellCalculus.LowSlotForm.Internal.sesq_sum_left` and
  `Breakdown.CertCell.CellCalculus.LowSlotForm.Internal.sesq_sum_right`: `matrixSesq` is
  conjugate linear in its first argument and linear in its second, for finite sums.
* **construction** `Breakdown.CertCell.CellCalculus.LowSlotForm.Internal.slotSplit`: the
  bijection between the type of low slots and the sum of the strain and velocity index types.

There are 3 further lemmas on sums over slots.

## Relations

The statement is defined in `NavierStokes.Unforced.CertCell.CellCalculusStatements` and the
form `lowSlotForm` in `NavierStokes.Unforced.CertCell.StatementDefs`. The module imports
`NavierStokes.Unforced.CertCell.RowProfileDefs`,
`NavierStokes.Unforced.FracCell.EnergyPairIntegrable` and
`NavierStokes.Unforced.FracCell.EnergyRadialForm`. The result is used in
`NavierStokes.Unforced.CertCell.CellLayerPartProofs`.

## What stays open

Nothing: the identity is proved for every layout with a valid box and every bounded measurable
matrix field. It concerns the polynomial part only; the relation between the data and an
actual field is the subject of other modules.
-/

@[expose] public section

open MeasureTheory Matrix

noncomputable section

namespace Breakdown

namespace CertCell

namespace CellCalculus

open SteadyCert CellCert CellCert.CellAnalysis CellCert.CellFormula CellCert.Assembly CellCert.CellEnergy LocalField

namespace LowSlotForm.Internal

open Breakdown.FracInternal.EnergyPairIntegrable

/-- The bijection between the type of low slots and the sum of the strain and velocity index types.
-/
def slotSplit (Q : ℕ) : (Fin 3 × Fin 3 × Fin (Q + 1) × Fin (Q + 1)) ⊕ (Fin 3 × Fin Q × Fin Q) ≃ LowSlot Q where
  toFun x := Sum.elim (fun y => LowSlot.strain y.1 y.2.1 y.2.2.1 y.2.2.2) (fun y => LowSlot.velocity y.1 y.2.1 y.2.2) x
  invFun
    | .strain a b j l => Sum.inl (a, b, j, l)
    | .velocity a j l => Sum.inr (a, j, l)
  left_inv := by rintro (⟨a, b, j, l⟩ | ⟨a, j, l⟩) <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

theorem sum_slot {Q : ℕ} (F : LowSlot Q → ℂ) :
    ∑ s, F s = (∑ a : Fin 3, ∑ b : Fin 3, ∑ j : Fin (Q + 1), ∑ l : Fin (Q + 1), F (.strain a b j l))
      + ∑ a : Fin 3, ∑ j : Fin Q, ∑ l : Fin Q, F (.velocity a j l) := by
  rw [← Fintype.sum_equiv (slotSplit Q) (fun y => F (slotSplit Q y)) F (fun _ => rfl), Fintype.sum_sum_type]
  simp only [Fintype.sum_prod_type]
  rfl

theorem strain_sum (B : CellBases) {Q : ℕ} (x : LowSlot Q → ℂ) (p : ℝ × ℝ) (a b : Fin 3) :
    ∑ s, x s * (slotValue B s p).1 a b
      = ∑ j : Fin (Q + 1), ∑ l : Fin (Q + 1), x (.strain a b j l) * ((basisFn B j l p : ℝ) : ℂ) := by
  rw [sum_slot]
  simp [slotValue, ite_and]

theorem velocity_sum (B : CellBases) {Q : ℕ} (x : LowSlot Q → ℂ) (p : ℝ × ℝ) (a : Fin 3) :
    ∑ s, x s * (slotValue B s p).2 a
      = ∑ j : Fin Q, ∑ l : Fin Q, x (.velocity a j l) * ((basisFn B j l p : ℝ) : ℂ) := by
  rw [sum_slot]
  simp [slotValue]

theorem sesq_sum_left {ι : Type} [Fintype ι] (A : Matrix (Fin 12) (Fin 12) ℂ) (c : ι → ℂ) (U : ι → Fin 12 → ℂ)
    (W : Fin 12 → ℂ) :
    matrixSesq A (∑ s, c s • U s) W = ∑ s, (starRingEnd ℂ) (c s) * matrixSesq A (U s) W := by
  simp only [matrixSesq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Finset.sum_mul,
    Finset.mul_sum]
  refine (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans (Finset.sum_comm.trans
    (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring))

theorem sesq_sum_right {ι : Type} [Fintype ι] (A : Matrix (Fin 12) (Fin 12) ℂ) (c : ι → ℂ) (U : ι → Fin 12 → ℂ)
    (W : Fin 12 → ℂ) :
    matrixSesq A W (∑ s, c s • U s) = ∑ s, c s * matrixSesq A W (U s) := by
  simp only [matrixSesq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans (Finset.sum_comm.trans
    (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring))

/-- The pair vector of `lowStrainOf L u n` and `lowVelocityOf L u n` at a point `p` is a combination
of the pair vectors of the unit slots. The coefficient of the slot `s` is
`u (slotIndex (layoutIndex L) n s)`, and its pair vector is that of the two components of
`slotValue L.bases s p`. -/
theorem pair_expand (L : CellLayout) (u : L.Datum → ℂ) (n : L.modes) (p : ℝ × ℝ) :
    pairVec (lowStrainOf L u n · · p) (lowVelocityOf L u n · p)
      = ∑ s, u (slotIndex (layoutIndex L) n s) • pairVec (slotValue L.bases s p).1 (slotValue L.bases s p).2 := by
  funext i
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases h : i.val < 9
  · simp only [pairVec, dite_eq_left h]
    rw [strain_sum]
    rfl
  · simp only [pairVec, dite_eq_right h]
    rw [velocity_sum]
    rfl

/-- The value of `formOfRows (slotRow I) Gm` at `u` is the real part of
`∑ σ, conj (u σ) * ∑ σ', Gm σ σ' * u σ'`. The sums run over the pairs `σ` of a mode and a low slot,
and `u σ` stands for `u (slotIndex I σ.1 σ.2)`. -/
theorem value_slot {D : Type} [Fintype D] [DecidableEq D] {modes : Finset ℤ} {Q q : ℕ}
    (I : LowIndex D modes Q q) (Gm : Matrix (modes × LowSlot Q) (modes × LowSlot Q) ℂ) (u : D → ℂ) :
    quadFormValue (formOfRows (slotRow I) Gm) u =
      (∑ σ, (starRingEnd ℂ) (u (slotIndex I σ.1 σ.2)) * ∑ σ', Gm σ σ' * u (slotIndex I σ'.1 σ'.2)).re := by
  rw [RadialForm.value_formOfRows]
  have hr : ∀ σ : modes × LowSlot Q, CellCert.CellFormula.linForm (slotRow I σ) u = u (slotIndex I σ.1 σ.2) := by
    intro σ
    simp [CellCert.CellFormula.linForm, slotRow]
  simp only [hr, dotProduct, mulVec, Pi.star_apply, RCLike.star_def]

end LowSlotForm.Internal

open LowSlotForm.Internal Breakdown.FracInternal.EnergyPairIntegrable

/-- The value of `lowSlotForm L A` at a data vector `u` is an integral over the cell of
`matrixSesq (A p)` at the polynomials that `u` defines. It is the sum over the modes `n` of the real
part of the integral, with the weight `lineWeight · rHat`, of `matrixSesq (A p)` at the pair vector
of `lowStrainOf L u n` and `lowVelocityOf L u n`, for a valid box and `A` with measurable entries
bounded on the rectangle. The proof expands the pair vector in the unit slots by `pair_expand`, gets
a double sum of slot integrals from `sesq_sum_left` and `sesq_sum_right`, and matches it with
`value_slot`. -/
theorem lowSlotFormValue_holds : LowSlotFormValueStatement := by
  intro L A u hmeas hbd _
  obtain ⟨C, hC⟩ := hbd
  set K := L.box
  set B := L.bases
  set w : ℝ × ℝ → ℂ := fun p => ((K.lineWeight p.1 * CellScalars.rHat K p : ℝ) : ℂ) with hwdef
  set V : LowSlot L.degCoef → ℝ × ℝ → Fin 12 → ℂ := fun s p => pairVec (slotValue B s p).1 (slotValue B s p).2
    with hVdef
  set x : L.modes → LowSlot L.degCoef → ℂ := fun n s => u (slotIndex (layoutIndex L) n s) with hxdef
  have hA : ∀ i j, CellCert.CellAnalysis.BoundedOnRect K (fun p => A p i j) :=
    fun i j => ⟨(hmeas i j).aestronglyMeasurable, C, fun p hp => hC p hp i j⟩
  have hw : CellCert.CellAnalysis.BoundedOnRect K w := by
    have e : w = fun p => ((p.1 : ℝ) : ℂ) := funext fun p => by rw [hwdef]; simp only [CellCert.CellAnalysis.lw_rHat]
    rw [e]
    exact CellCert.CellAnalysis.BoundedOnRect.of_continuous (K := K) (by fun_prop)
  have hint : ∀ s s' : LowSlot L.degCoef,
      IntegrableOn (fun p => w p * matrixSesq (A p) (V s p) (V s' p)) K.rect := by
    intro s s'
    exact Bdd.integrableOn (CellCert.CellAnalysis.BoundedOnRect.mul hw (bdd_msesq hA (CellCert.CellAnalysis.BoundedOnRect.pairVec (bdd_slot_fst K B s) (bdd_slot_snd K B s))
      (CellCert.CellAnalysis.BoundedOnRect.pairVec (bdd_slot_fst K B s') (bdd_slot_snd K B s'))))
  have key : ∀ n : L.modes,
      ∑ s, (starRingEnd ℂ) (x n s) * ∑ s', (∫ p in K.rect, w p * matrixSesq (A p) (V s p) (V s' p)) * x n s'
        = ∫ p in K.rect, w p * matrixSesq (A p) (pairVec (lowStrainOf L u n · · p) (lowVelocityOf L u n · p))
            (pairVec (lowStrainOf L u n · · p) (lowVelocityOf L u n · p)) := by
    intro n
    have hpt : ∀ p, w p * matrixSesq (A p) (pairVec (lowStrainOf L u n · · p) (lowVelocityOf L u n · p))
            (pairVec (lowStrainOf L u n · · p) (lowVelocityOf L u n · p))
          = ∑ s, ∑ s', ((starRingEnd ℂ) (x n s) * x n s') * (w p * matrixSesq (A p) (V s p) (V s' p)) := by
      intro p
      rw [pair_expand, sesq_sum_left, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [sesq_sum_right, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s' _ => ?_
      ring
    simp_rw [hpt]
    rw [integral_finsetSum _ (fun s _ => integrable_finsetSum _ (fun s' _ => (hint s s').const_mul _))]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_finsetSum _ (fun s' _ => (hint s s').const_mul _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [integral_const_mul]
    ring
  unfold lowSlotForm
  refine (value_slot (layoutIndex L) _ u).trans ?_
  rw [← Complex.re_sum]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun n _ => Eq.trans ?_ (key n)
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ => ?_
  dsimp only
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  rfl

end CellCalculus

end CertCell

end Breakdown
