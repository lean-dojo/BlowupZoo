/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Sobolev.Products.L2
public import Euler.Analysis.Sobolev.Compatibility.Restriction

/-!
# Strong derivatives of Sobolev products

If `u ∈ H^{q+3}` and `v ∈ H^q`, the product `L(u) v` is differentiable along translations
in `L²` by the product rule, with one derivative falling on `u` and the other on `v`.
Iterating this builds a strong derivative jet of order `q` for the product, and hence an
element `productHighLow u v` of `H^q`. The three spare derivatives on `u` let the
Sobolev embedding bound it pointwise at every step.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.SobolevL2Product

open MeasureTheory Euler.LiftedGradientSpace Euler.PressureSpatialRegularity Euler.CylinderSobolev
  Euler.CylinderSobolevSpace Euler.SpatialSobolevInverse
open scoped Topology ENNReal

variable (period : ℝ) [Fact (0 < period)]

/-- L² differentiation of a pointwise product, with one Sobolev derivative on its coefficient. -/
private theorem scalarProduct_hasDerivAt (L : ℝ^3 →L[ℝ] ℝ) (i : Fin 4)
    (u : SobolevSpace period 4) (v v' : LiftL2 period)
    (hv :
      HasDerivAt (fun t ↦ translation period (translationPath period (standardDirection i) t) v) v'
      0) :
    HasDerivAt (fun t ↦ translation period (translationPath period (standardDirection i) t)
      (scalarProduct period (le_refl 3) L (truncateOperator period 3 u) v))
      (scalarProduct period (le_refl 3) L (truncateOperator period 3 u) v' +
        scalarProduct period (le_refl 3) L (derivativeOperator period 3 i u) v) 0 := by
  let B := scalarProductBilinear period (le_refl 3) L
  have hU := sobolevTranslation_hasDerivAt period i u
  have h := B.hasDerivAt_of_bilinear (fun _ ↦ hU) (fun _ ↦ hv)
  have hzero : sobolevTranslation period 3 (translationPath period (standardDirection i) 0)
      (truncateOperator period 3 u) = truncateOperator period 3 u := by
    apply value_injective period
    change translation period (translationPath period (standardDirection i) 0) (value period u) =
        value period u
    rw [translationPath_zero, translation_zero]
  have he :
      (fun t ↦ B (sobolevTranslation period 3 (translationPath period (standardDirection i) t)
      (truncateOperator period 3 u))
            (translation period (translationPath period (standardDirection i) t) v)) =
      fun t ↦ translation period (translationPath period (standardDirection i) t)
        (scalarProduct period (le_refl 3) L (truncateOperator period 3 u) v) := by
    funext t
    exact scalarProduct_translation period (le_refl 3) L _ _ _
  change HasDerivAt
      (fun t ↦ B (sobolevTranslation period 3 (translationPath period (standardDirection i) t)
      (truncateOperator period 3 u))
          (translation period (translationPath period (standardDirection i) t) v))
      (B
            (sobolevTranslation period 3 (translationPath period (standardDirection i) 0)
              (truncateOperator period 3 u)) v' +
        B (derivativeOperator period 3 i u)
              (translation period (translationPath period (standardDirection i) 0) v)) 0 at h
  convert h using 1
  · exact he.symm
  · simp only [hzero]
    simp only [translationPath_zero, translation_zero]
    rfl

/-- Pointwise multiplication with q+3 coefficient derivatives produces a q-jet. -/
def productJet (L : ℝ^3 →L[ℝ] ℝ) {q : ℕ} (u : SobolevSpace period (q + 3))
    {v : LiftL2 period} (J : SpatialJet period standardDirection q v) :
    SpatialJet period standardDirection q
      (scalarProduct period (le_refl 3) L (restrictOperator period (by omega : 3 ≤ q+3) u) v) := by
  induction q generalizing v with
  | zero => exact .zero _
  | succ q ih =>
    cases J with
    | succ dv lower hd =>
      let u0 : SobolevSpace period (q+3) := truncateOperator period (q+3) u
      let du : Fin 4 → SobolevSpace period (q+3) := fun i ↦ derivativeOperator period (q+3) i u
      let u3 : SobolevSpace period 3 := restrictOperator period (by omega : 3 ≤ q+1+3) u
      let d : Fin 4 → LiftL2 period := fun i ↦
        scalarProduct period (le_refl 3) L (restrictOperator period (by omega : 3 ≤ q + 3) u0)
            (dv i) +
        scalarProduct period (le_refl 3) L (restrictOperator period (by omega : 3 ≤ q+3) (du i)) v
      have hbase : restrictOperator period (by omega : 3 ≤ q+3) u0 = u3 := by
        apply value_injective period
        rfl
      have hlower (i : Fin 4) : SpatialJet period standardDirection q (d i) :=
        (ih u0 (lower i)).add (ih (du i) (SpatialJet.succ dv lower hd).truncate)
      refine .succ d hlower ?_
      intro i
      let u4 : SobolevSpace period 4 := restrictOperator period (by omega : 4 ≤ q+1+3) u
      have h0 : truncateOperator period 3 u4 = u3 := by rfl
      have h1 : derivativeOperator period 3 i u4 =
          restrictOperator period (by omega : 3 ≤ q+3) (du i) := by rfl
      have h := scalarProduct_hasDerivAt period L i u4 v (dv i) (hd i)
      rw [h0, h1, ← hbase] at h
      exact h

/-- The output Sobolev array of a pointwise scalar-vector product. -/
@[expose] def productHighLow (L : ℝ^3 →L[ℝ] ℝ) {q : ℕ}
    (u : SobolevSpace period (q + 3)) (v : SobolevSpace period q) : SobolevSpace period q :=
  ofJet period (productJet period L u (toJet period v))

/-- The `L²` value of `productHighLow` is the scalar-vector product. -/
@[simp] theorem productHighLow_value (L : ℝ^3 →L[ℝ] ℝ) {q : ℕ}
    (u : SobolevSpace period (q + 3)) (v : SobolevSpace period q) :
    value period (productHighLow period L u v) =
      scalarProduct period (le_refl 3) L (restrictOperator period (by omega : 3 ≤ q + 3) u)
        (value period v) :=
  value_ofJet period _

end Euler.SobolevL2Product
