/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Lp.Smooth.Field.Jets

/-!
# Algebra of smooth square-integrable spatial fields

All jets remain Fréchet derivatives. The operations preserve
their L² classes and continuity in an external parameter.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace EulerLpTranslation.SmoothL2Field

open MeasureTheory ContinuousLinearMap Filter
open scoped ContDiff

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Postcomposition of `n`-linear maps with a fixed linear map. -/
@[expose] def jetPostcompose (L : V →L[ℝ] W) (n : ℕ) :
    (ℝ^3 [×n]→L[ℝ] V) →L[ℝ] (ℝ^3 [×n]→L[ℝ] W) :=
  compContinuousMultilinearMapL ℝ (fun _ : Fin n ↦ ℝ^3) V W L

/-- The smooth L² field `L ∘ A`. -/
@[expose] def mapField (L : V →L[ℝ] W) (A : SmoothL2Field V) : SmoothL2Field W where
  field := L ∘ A.field
  smooth := L.contDiff.comp A.smooth
  integrable n := (jetPostcompose L n).comp_memLp' (A.integrable n) |>.ae_eq
    (Eventually.of_forall
        (fun x ↦ (L.iteratedFDeriv_comp_left A.smooth.contDiffAt (by simp)).symm))

/-- The field `L ∘ A` at `x` is `L (A x)`. -/
@[simp] theorem mapField_field (L : V →L[ℝ] W) (A : SmoothL2Field V) (x : ℝ^3) :
    (mapField L A).field x = L (A.field x) := by rfl

/-- The L² class of `L ∘ A`. -/
theorem toLp_mapField (L : V →L[ℝ] W) (A : SmoothL2Field V) :
    (mapField L A).toLp = L.compLpL 2 volume A.toLp := by rfl

/-- The jets of `L ∘ A` are the postcomposed jets. -/
theorem jetLp_mapField (L : V →L[ℝ] W) (A : SmoothL2Field V) (n : ℕ) :
    (mapField L A).jetLp n = (jetPostcompose L n).compLpL 2 volume (A.jetLp n) := by
  apply Lp.ext
  filter_upwards [(mapField L A).jetLp_ae n, (jetPostcompose L n).coeFn_compLpL (A.jetLp n),
    A.jetLp_ae n] with x h₁ h₂ h₃
  exact h₁.trans ((L.iteratedFDeriv_comp_left (x := x) A.smooth.contDiffAt (by simp)).trans
    ((congrArg (jetPostcompose L n) h₃).symm.trans h₂.symm))

/-- The sum of two smooth L² fields. -/
@[expose] def addField (A B : SmoothL2Field V) : SmoothL2Field V where
  field := A.field + B.field
  smooth := A.smooth.add B.smooth
  integrable n := ((A.integrable n).add (B.integrable n)).ae_eq
    (Eventually.of_forall (fun x ↦ (iteratedFDeriv_add_apply (i := n) (x := x)
      (A.smooth.contDiffAt.of_le (by simp)) (B.smooth.contDiffAt.of_le (by simp))).symm))

/-- The sum field at `x` is `A x + B x`. -/
@[simp] theorem addField_field (A B : SmoothL2Field V) (x : ℝ^3) :
    (addField A B).field x = A.field x + B.field x := by rfl

/-- The L² class of a sum. -/
theorem toLp_addField (A B : SmoothL2Field V) : (addField A B).toLp = A.toLp + B.toLp := by rfl

/-- The jets of a sum. -/
theorem jetLp_addField (A B : SmoothL2Field V) (n : ℕ) :
    (addField A B).jetLp n = A.jetLp n + B.jetLp n := by
  apply Lp.ext
  filter_upwards [(addField A B).jetLp_ae n, A.jetLp_ae n, B.jetLp_ae n,
    Lp.coeFn_add (A.jetLp n) (B.jetLp n)] with x h₁ h₂ h₃ h₄
  have hd := iteratedFDeriv_add_apply (i := n) (x := x)
    (A.smooth.contDiffAt.of_le (by simp)) (B.smooth.contDiffAt.of_le (by simp))
  exact h₁.trans
      (hd.trans ((congrArg₂ (fun u v : ℝ^3 [×n]→L[ℝ] V ↦ u + v) h₂ h₃).symm.trans h₄.symm))

/-- The zero smooth L² field. -/
@[expose] def zeroField : SmoothL2Field V where
  field := 0
  smooth := contDiff_const
  integrable n := by norm_num

/-- The L² class of the zero field is zero. -/
theorem toLp_zeroField : (zeroField : SmoothL2Field V).toLp = 0 := by rfl

/-- The jets of the derivative field are the curried higher jets. -/
private theorem jetLp_derivative (A : SmoothL2Field V) (n : ℕ) :
    A.derivative.jetLp n =
      (continuousMultilinearCurryRightEquiv' ℝ n ℝ^3
          V).toContinuousLinearEquiv.toContinuousLinearMap.compLpL
        2 volume (A.jetLp (n + 1)) := by
  let L : (ℝ^3 [×(n + 1)]→L[ℝ] V) →L[ℝ] (ℝ^3 [×n]→L[ℝ] (ℝ^3 →L[ℝ] V)) :=
    (continuousMultilinearCurryRightEquiv' ℝ n ℝ^3
        V).toContinuousLinearEquiv.toContinuousLinearMap
  apply Lp.ext
  filter_upwards [A.derivative.jetLp_ae n,
    ContinuousLinearMap.coeFn_compLpL (𝕜 := ℝ) (𝕜' := ℝ)
      (E := ℝ^3 [×(n + 1)]→L[ℝ] V) (F := ℝ^3 [×n]→L[ℝ] (ℝ^3 →L[ℝ] V))
      (σ := RingHom.id ℝ) L (A.jetLp (n + 1)),
    A.jetLp_ae (n + 1)] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, iteratedFDeriv_succ_eq_comp_right]
  exact ((continuousMultilinearCurryRightEquiv' ℝ n ℝ^3 V).apply_symm_apply _).symm

/-- The directional derivative field `x ↦ DA(x) v`. -/
@[expose] def directionalField (A : SmoothL2Field V) (v : ℝ^3) : SmoothL2Field V :=
  mapField (ContinuousLinearMap.apply ℝ V v) A.derivative

/-- The directional derivative field at `x` is `DA(x) v`. -/
@[simp] theorem directionalField_field (A : SmoothL2Field V) (v x : ℝ^3) :
    (directionalField A v).field x = fderiv ℝ A.field x v := by rfl

/-- The L² class is the order-zero jet. -/
private theorem toLp_eq_jet_zero (A : SmoothL2Field V) :
    A.toLp =
      (continuousMultilinearCurryFin0 ℝ ℝ^3
      V).toContinuousLinearEquiv.toContinuousLinearMap.compLpL
      2 volume (A.jetLp 0) := by rfl

variable {K : Type*} [TopologicalSpace K]

/-- A path with continuous order-zero jet has continuous L² class. -/
theorem continuous_toLp (A : K → SmoothL2Field V)
    (hA : Continuous (fun t ↦ (A t).jetLp 0)) : Continuous (fun t ↦ (A t).toLp) := by
  have he : (fun t ↦ (A t).toLp) =
      fun t ↦
          (continuousMultilinearCurryFin0 ℝ ℝ^3
          V).toContinuousLinearEquiv.toContinuousLinearMap.compLpL
        2 volume ((A t).jetLp 0) := funext (fun t ↦ toLp_eq_jet_zero (A t))
  rw [he]
  exact ContinuousLinearMap.continuous _ |>.comp hA

/-- Continuity of the jets of `L ∘ A` along a path. -/
theorem continuous_jetLp_mapField (L : V →L[ℝ] W) (A : K → SmoothL2Field V)
    (hA : ∀ n, Continuous (fun t ↦ (A t).jetLp n)) (n : ℕ) :
    Continuous (fun t ↦ (mapField L (A t)).jetLp n) := by
  have he : (fun t ↦ (mapField L (A t)).jetLp n) =
      fun t ↦ (jetPostcompose L n).compLpL 2 volume ((A t).jetLp n) :=
    funext (fun t ↦ jetLp_mapField L (A t) n)
  rw [he]
  exact ContinuousLinearMap.continuous _ |>.comp (hA n)

/-- Continuity of the jets of a sum along a path. -/
theorem continuous_jetLp_addField (A B : K → SmoothL2Field V)
    (hA : ∀ n, Continuous (fun t ↦ (A t).jetLp n))
    (hB : ∀ n, Continuous (fun t ↦ (B t).jetLp n)) (n : ℕ) :
    Continuous (fun t ↦ (addField (A t) (B t)).jetLp n) := by
  have he : (fun t ↦ (addField (A t) (B t)).jetLp n) =
      (fun t ↦ (A t).jetLp n) + (fun t ↦ (B t).jetLp n) :=
    funext (fun t ↦ jetLp_addField (A t) (B t) n)
  rw [he]
  exact (hA n).add (hB n)

/-- Continuity of the jets of the derivative field along a path. -/
theorem continuous_jetLp_derivative (A : K → SmoothL2Field V)
    (hA : ∀ n, Continuous (fun t ↦ (A t).jetLp n)) (n : ℕ) :
    Continuous (fun t ↦ (A t).derivative.jetLp n) := by
  have he : (fun t ↦ (A t).derivative.jetLp n) =
      fun t ↦
          (continuousMultilinearCurryRightEquiv' ℝ n ℝ^3
          V).toContinuousLinearEquiv.toContinuousLinearMap.compLpL
        2 volume ((A t).jetLp (n + 1)) := funext (fun t ↦ jetLp_derivative (A t) n)
  rw [he]
  exact ContinuousLinearMap.continuous _ |>.comp (hA (n + 1))

end EulerLpTranslation.SmoothL2Field
