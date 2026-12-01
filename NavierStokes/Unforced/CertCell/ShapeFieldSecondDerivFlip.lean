/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.ShapeKeyFlip

/-!
# The second derivative of a shape field commutes with the flip

If `f(F x) = V(g x)` for linear isomorphisms `F` of space and `V` of the values, then
`D²f(F y)(F a, F b) = V(D²g(y)(a, b))`. With the flip rule for key vectors,
`Breakdown.CertCell.GivenShape.fieldSecondDerivFlip_holds` deduces `FieldHessFlip`: `shapeHess P D σ
(flipPoint y) (flipPoint a) (flipPoint b) = flipPoint (shapeHess P D σ y a b)` for valid shape data.
`Breakdown.CertCell.GivenShape.shapeParts_closed` in
`NavierStokes.Unforced.CertCell.CellLayerJunctions` uses it, and
`NavierStokes.Unforced.CertCell.ShapeFieldExpansion` uses the general rule
`Breakdown.CertCell.GivenShape.Internal.SecondDerivFlip.secondDeriv_of_equiv_conj`.

## Motivation

The model of the cell layer must be invariant under the flip together with its second
derivative (`Bridge.IsFlipInvariantModel`). For a field defined from shape data the
invariance of the field is proved elsewhere. This module proves it for the second
derivative `shapeHess` (`FieldHessFlip`). It serves the given field of the cell layer
(question `unforced`).

## The idea

If `f(F x) = V(g x)` for a linear isomorphism `F` of space and a linear isomorphism `V` of
the space of values, then differentiating twice gives
`D²f(F y)(F a, F b) = V(D²g(y)(a, b))`. The flip rule for key vectors has this form, with
`F` the flip of points, `V` the flip of vectors, `f` the key vector of a key and `g` that
of the flipped key. So the second derivative of a key vector at flipped arguments is the
flipped second derivative of the key vector of the flipped key. `shapeHess` is the sum
over the keys of the real parts; the real part commutes with the flip, and the flip
permutes the keys, so the sum is unchanged.

## Main results

* **all** `Breakdown.CertCell.GivenShape.fieldSecondDerivFlip_holds`: the proposition
  `FieldHessFlip`. For valid shape parameters `P` and valid time field data `D`,
  `shapeHess P D σ (flipPoint y) (flipPoint a) (flipPoint b)` equals
  `flipPoint (shapeHess P D σ y a b)` for all `σ`, `y`, `a`, `b`.
* **all** `Breakdown.CertCell.GivenShape.fieldSecondDerivFlip_of_keyFlip`: the same from
  `KeyFlip`.
* **general lemma**
  `Breakdown.CertCell.GivenShape.Internal.SecondDerivFlip.secondDeriv_of_equiv_conj`: for linear
  isomorphisms `F` of `ℝ³` and `V` of a normed space `W`, and `f`, `g` with `f (F x) = V (g x)` for
  all `x`, the second derivative of `f` at `F y` applied to `F a`, `F b` is `V` applied to the
  second derivative of `g` at `y` applied to `a`, `b`.
* **all** `Breakdown.CertCell.GivenShape.Internal.SecondDerivFlip.keySecondDeriv_flip`:
  under `KeyFlip`, for a key `κ` of valid data, `keyHess` of `κ` at flipped arguments is
  `flipVec` of `keyHess` of `κ.flipKey` at the original arguments.

There are 5 further public declarations: the flip of points and the flip of complex
vectors as linear isomorphisms, and the real part of a flipped vector.

## Relations

The module uses `Breakdown.CertCell.GivenShape.keyFlip_holds` of
`NavierStokes.Unforced.CertCell.ShapeKeyFlip`. `fieldSecondDerivFlip_holds` is used by
`NavierStokes.Unforced.CertCell.CellLayerJunctions`, and `secondDeriv_of_equiv_conj` by
`NavierStokes.Unforced.CertCell.ShapeFieldExpansion`.

## What stays open

Nothing: the statement holds for all valid shape data.
-/

@[expose] public section

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

namespace Internal

namespace SecondDerivFlip

def flipPointEquiv : Space ≃L[ℝ] Space :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := flipPoint
      invFun := flipPoint
      map_add' := fun x z => by
        ext i
        fin_cases i <;> simp [(flipPoint_coord _).1, (flipPoint_coord _).2.1, (flipPoint_coord _).2.2] <;> ring
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp [(flipPoint_coord _).1, (flipPoint_coord _).2.1, (flipPoint_coord _).2.2]
      left_inv := fun x => by
        ext i
        fin_cases i <;> simp [(flipPoint_coord _).1, (flipPoint_coord _).2.1, (flipPoint_coord _).2.2]
      right_inv := fun x => by
        ext i
        fin_cases i <;> simp [(flipPoint_coord _).1, (flipPoint_coord _).2.1, (flipPoint_coord _).2.2] }

theorem flipPointEquiv_apply (y : Space) : flipPointEquiv y = flipPoint y := rfl

def flipVecEquiv : (Fin 3 → ℂ) ≃L[ℝ] (Fin 3 → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := flipVec
      invFun := flipVec
      map_add' := fun x z => by
        ext i
        fin_cases i <;> simp [flipVec] <;> ring
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp [flipVec]
      left_inv := fun x => by
        ext i
        fin_cases i <;> simp [flipVec]
      right_inv := fun x => by
        ext i
        fin_cases i <;> simp [flipVec] }

/-- If `f (F x) = V (g x)` for all `x`, then `fderiv ℝ (fderiv ℝ f) (F y) (F a) (F b) = V (fderiv ℝ
(fderiv ℝ g) y a b)`. That is, the second derivative of `f` at `F y` applied to `F a`, `F b` is `V`
of the second derivative of `g` at `y` applied to `a`, `b`. Here `F` is a continuous linear
isomorphism of `ℝ³`, `V` one of a normed space `W`, and `f`, `g` map `ℝ³` to `W`. -/
theorem secondDeriv_of_equiv_conj {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : Space ≃L[ℝ] Space) (V : W ≃L[ℝ] W) (f g : Space → W) (h : ∀ x, f (F x) = V (g x))
    (y a b : Space) : fderiv ℝ (fderiv ℝ f) (F y) (F a) (F b) = V (fderiv ℝ (fderiv ℝ g) y a b) := by
  have hf : f = ((V : W → W) ∘ g) ∘ (F.symm : Space → Space) := by
    funext z
    simpa using h (F.symm z)
  have hd : fderiv ℝ f = (F.arrowCongr V : (Space →L[ℝ] W) → (Space →L[ℝ] W)) ∘ fderiv ℝ g ∘
      (F.symm : Space → Space) := by
    funext z
    rw [hf, F.symm.comp_right_fderiv, V.comp_fderiv]
    ext v
    simp
  rw [hd, ← Function.comp_assoc, F.symm.comp_right_fderiv, (F.arrowCongr V).comp_fderiv]
  simp

/-- If `KeyFlip` holds, `keyHess` of a key `κ` at flipped arguments is `flipVec` of `keyHess` of
`κ.flipKey` at the original arguments. In symbols, for a key `κ` of valid time field data `D`,
`keyHess P κ (D.amp κ) σ (flipPoint y) (flipPoint a) (flipPoint b) = flipVec (keyHess P κ.flipKey
(D.amp κ.flipKey) σ y a b)`. `KeyFlip` is the rule `keyVector P κ.flipKey (D.amp κ.flipKey) σ
(flipPoint y) = flipVec (keyVector P κ (D.amp κ) σ y)` for the key vectors. -/
theorem keySecondDeriv_flip (hK : KeyFlip) (P : ShapeParams) (D : TimeFieldData) (hD : IsTimeFieldData D)
    {κ : FieldKey} (hκ : κ ∈ D.keys) (σ : ℝ) (y a b : Space) :
    keyHess P κ (D.amp κ) σ (flipPoint y) (flipPoint a) (flipPoint b) =
      flipVec (keyHess P κ.flipKey (D.amp κ.flipKey) σ y a b) := by
  have hκ' : κ.flipKey ∈ D.keys := (hD.keys_flip κ).1 hκ
  have hkk : κ.flipKey.flipKey = κ := by
    obtain ⟨l, p⟩ := κ
    simp [FieldKey.flipKey, labelFlip]
  have h : ∀ x, keyVector P κ (D.amp κ) σ (flipPointEquiv x) =
      flipVecEquiv (keyVector P κ.flipKey (D.amp κ.flipKey) σ x) := by
    intro x
    have := hK P D κ.flipKey σ x hD hκ'
    rw [hkk] at this
    exact this
  exact secondDeriv_of_equiv_conj flipPointEquiv flipVecEquiv _ _ h y a b

end SecondDerivFlip

end Internal

open Internal Internal.SecondDerivFlip in
/-- `KeyFlip` implies `FieldHessFlip`. `KeyFlip` says that for a key `κ` of valid time field data
`D`, `keyVector P κ.flipKey (D.amp κ.flipKey) σ (flipPoint y) = flipVec (keyVector P κ (D.amp κ) σ
y)`. `FieldHessFlip` says that for valid shape parameters `P` and valid `D`, `shapeHess P D σ
(flipPoint y) (flipPoint a) (flipPoint b) = flipPoint (shapeHess P D σ y a b)` for all `σ`, `y`,
`a`, `b`. -/
theorem fieldSecondDerivFlip_of_keyFlip (hK : KeyFlip) : FieldHessFlip := by
  intro P D _ hD σ y a b
  have hkk : ∀ κ : FieldKey, κ.flipKey.flipKey = κ := by
    intro κ
    obtain ⟨l, p⟩ := κ
    simp [FieldKey.flipKey, labelFlip]
  unfold shapeHess
  simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply]
  rw [Finset.sum_congr rfl (fun κ hκ => by rw [keySecondDeriv_flip hK P D hD hκ σ y a b, realPartVec_flipVec])]
  rw [← flipPointEquiv_apply, map_sum]
  simp only [flipPointEquiv_apply]
  exact Finset.sum_nbij' FieldKey.flipKey FieldKey.flipKey (fun κ hκ => (hD.keys_flip κ).1 hκ)
    (fun κ hκ => (hD.keys_flip κ).1 hκ) (fun κ _ => hkk κ) (fun κ _ => hkk κ) (fun κ _ => rfl)

/-- The proposition `FieldHessFlip`. For valid shape parameters `P` and valid time field data `D`,
`shapeHess P D σ (flipPoint y) (flipPoint a) (flipPoint b)` equals
`flipPoint (shapeHess P D σ y a b)` for all `σ`, `y`, `a`, `b`. -/
theorem fieldSecondDerivFlip_holds : FieldHessFlip :=
  fieldSecondDerivFlip_of_keyFlip keyFlip_holds

end GivenShape

end CertCell

end Breakdown
