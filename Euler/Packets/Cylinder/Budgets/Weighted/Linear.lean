/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Cylinder.Field.Weight
public import Euler.Packets.Cylinder.Field.Algebra.Average

/-!
# Linear operations on normalized fields

Division by a time profile commutes with sums, differences, negation, coefficient multiplication,
finite sums, spatial derivatives and the angular mean, so the plain word bounds of `Field/Bounds`
pass to normalized fields.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.1.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField.Field

open Set Finset ContinuousLinearMap Euler.LiftedGradientSpace Euler.CylinderSobolev
  Euler.LpCylinderTranslation Euler.CylinderAngleAverage Euler.ContinuousTimeWeight
  Euler.CylinderPotential Euler.ParameterWordGevrey Euler.Gevrey Euler.PacketProfileRecursion
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)] {raw raw' : VectorField}
  {G : Field P T raw} {H : Field P T raw'}

/-- Word bounds pass along an equality of paths. -/
theorem WordBound.of_path_eq {q d : ℕ} {R A : ℝ} (hG : G.WordBound q R A d)
    (H : Field P T raw') (he : H.path = G.path) : H.WordBound q R A d := by
  unfold WordBound at *
  rw [he]
  exact hG

variable (G H) (hT : 0 ≤ T) (g : C(Icc (0 : ℝ) T, ℝ)) (hg : ∀ t, 0 < g t)

/-- Normalization commutes with differences. -/
private theorem normalized_sub_path : ((G.sub H).normalized hT g hg).path =
    ((G.normalized hT g hg).sub (H.normalized hT g hg)).path := by
  change normalize g hg (G.path + -H.path) = normalize g hg G.path + -normalize g hg H.path
  rw [map_add, map_neg]

/-- Normalization commutes with coefficient multiplication. -/
private theorem normalized_multiply_path
    {coef : Euler.PacketPointJets.Domain → ℝ^3 →L[ℝ] ℝ^3} (K : Coefficient T coef) :
    ((K.multiply G).normalized hT g hg).path = (K.multiply (G.normalized hT g hg)).path :=
  (fullMultiplier_weight P (reciprocal g hg) G.path K.path).symm

/-- Normalization commutes with finite sums. -/
theorem normalized_finsetSum_path {ι : Type*} (s : Finset ι) (f : ι → VectorField)
    (W : ∀ i, Field P T (f i)) :
    ((Field.finsetSum s f W).normalized hT g hg).path =
      (Field.finsetSum s (fun i z ↦ (g (projIcc 0 T hT z.1))⁻¹ • f i z)
        (fun i ↦ (W i).normalized hT g hg)).path :=
  map_sum (normalize g hg) (fun i ↦ (W i).path) s

variable {G H g hg}

/-- Normalized word bound of a sum. -/
theorem WordBound.normalized_add {q d : ℕ} {R A B : ℝ}
    (hG : (G.normalized hT g hg).WordBound q R A d)
    (hH : (H.normalized hT g hg).WordBound q R B d) :
    ((G.add H).normalized hT g hg).WordBound q R (A+B) d :=
  (hG.add hH).of_path_eq _ ((normalize g hg).map_add G.path H.path)

/-- Normalized word bound of a difference. -/
theorem WordBound.normalized_sub {q d : ℕ} {R A B : ℝ}
    (hG : (G.normalized hT g hg).WordBound q R A d)
    (hH : (H.normalized hT g hg).WordBound q R B d) :
    ((G.sub H).normalized hT g hg).WordBound q R (A+B) d :=
  (hG.sub hH).of_path_eq _ (G.normalized_sub_path H hT g hg)

/-- Normalized word bound of a negation. -/
theorem WordBound.normalized_neg {q d : ℕ} {R A : ℝ}
    (hG : (G.normalized hT g hg).WordBound q R A d) :
    (G.neg.normalized hT g hg).WordBound q R A d :=
  hG.neg.of_path_eq _ ((normalize g hg).map_neg G.path)

/-- A derivative of a normalized field costs one shift. -/
theorem WordBound.normalized_derivative {q d : ℕ} {R A : ℝ}
    (hG : (G.normalized hT g hg).WordBound q R A d) (i : Fin 4) :
    ((G.derivative i).normalized hT g hg).WordBound q R A (d+1) :=
  (hG.derivative i).of_path_eq _ (G.derivative_normalized_path hT g hg i).symm

/-- Normalized word bound after coefficient multiplication. -/
theorem WordBound.normalized_multiply {q d : ℕ} {R A : ℝ}
    (hG : (G.normalized hT g hg).WordBound q R A d)
    {coef : Euler.PacketPointJets.Domain → ℝ^3 →L[ℝ] ℝ^3} (K : Coefficient T coef)
    (Rc C : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hR : sobolevCoefficientRadius (Fin 4) Rc ≤ R)
    (hK : ∀ n a, ‖iteratedFDeriv ℝ n (Euler.MeanCoefficients.translateCoefficientPath K.path) a‖ ≤
      C * majorant Rc 0 n) :
    ((K.multiply G).normalized hT g hg).WordBound q R
      (3*sobolevCoefficientAmplitude (Fin 4) q Rc C*A) d :=
  (hG.multiply K Rc C hRc hC hA hR hK).of_path_eq _ (G.normalized_multiply_path hT g hg K)

/-- The angular mean keeps word bounds. -/
private theorem WordBound.angleMean {q d : ℕ} {R A : ℝ} (hG : G.WordBound q R A d) :
    G.angleMean.WordBound q R A d := by
  intro n
  have he : (fun a : LiftTangent ↦ pathTranslate P a G.angleMean.path) =
      (pathAverage P) ∘ (fun a : LiftTangent ↦ pathTranslate P a G.path) :=
    funext (fun a ↦ (pathAverage_translation P a G.path).symm)
  rw [he]
  exact (block_comp_clm_le_of_norm_le_one standardDirection q
    (pathAverage P : C(Icc (0 : ℝ) T, LiftL2 P) →L[ℝ] C(Icc (0 : ℝ) T, LiftL2 P))
    (pathAverage_norm P) (fun a : LiftTangent ↦ pathTranslate P a G.path) G.orbit n 0).trans
      (hG n)

variable (G g hg)

/-- Normalization commutes with the angular mean. -/
private theorem normalized_angleMean_path : (G.angleMean.normalized hT g hg).path =
    (G.normalized hT g hg).angleMean.path := by
  apply ContinuousMap.ext
  intro t
  exact ((average P).map_smul ((g t)⁻¹) (G.path t)).symm

variable {G g hg}

/-- The angular mean keeps normalized word bounds. -/
theorem WordBound.normalized_angleMean {q d : ℕ} {R A : ℝ}
    (hG : (G.normalized hT g hg).WordBound q R A d) :
    (G.angleMean.normalized hT g hg).WordBound q R A d :=
  hG.angleMean.of_path_eq _ (G.normalized_angleMean_path hT g hg)

end Euler.PacketCylinderField.Field
