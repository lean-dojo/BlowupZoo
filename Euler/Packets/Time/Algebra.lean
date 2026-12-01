/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Cylinder.Field.Algebra.Basic

/-!
# Time derivatives of cylinder fields

A cylinder field has time derivative `G'` when its L² path has derivative
`G'` within the closed time interval. Such derivatives commute with the
finite algebra of cylinder fields (sums, scalar multiples and finite sums)
and depend only on the paths.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.1.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField.TimeDerivative

open Set Finset Euler.PacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)] {hT : 0 ≤ T}
  {raw raw' next next' : VectorField}
  {G : Field P T raw} {G' : Field P T raw'}
  {H : Field P T next} {H' : Field P T next'}

/-- Time derivatives add. -/
theorem add (hG : TimeDerivative hT G G') (hH : TimeDerivative hT H H') :
    TimeDerivative hT (G.add H) (G'.add H') := by
  intro t
  exact (hG t).add (hH t)

/-- Time derivatives commute with scalar multiples. -/
theorem smul (hG : TimeDerivative hT G G') (c : ℝ) :
    TimeDerivative hT (G.smul c) (G'.smul c) := by
  intro t
  exact (hG t).const_smul c

/-- Time derivatives commute with finite sums. -/
theorem finsetSum {ι : Type*} (s : Finset ι) (f f' : ι → VectorField)
    (G : ∀ i, Field P T (f i)) (G' : ∀ i, Field P T (f' i))
    (hG : ∀ i ∈ s, TimeDerivative hT (G i) (G' i)) :
    TimeDerivative hT (Field.finsetSum s f G) (Field.finsetSum s f' G') := by
  intro t
  have h := HasDerivWithinAt.fun_sum (u := s) (fun i hi ↦ hG i hi t)
  change HasDerivWithinAt (fun r ↦ (∑ i ∈ s, (G i).path) (projIcc 0 T hT r))
    ((∑ i ∈ s, (G' i).path) t) (Icc (0 : ℝ) T) t
  simp only [ContinuousMap.sum_apply]
  exact h

end Euler.PacketCylinderField.TimeDerivative
