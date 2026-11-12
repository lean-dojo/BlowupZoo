/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Cylinder.Parity.Time

public import Euler.Packets.Residual.Tail.Fields
public import Euler.Packets.Profile.Parity

/-!
# Parity of the finite packet velocity and residual tail

Under `(y, θ) ↦ (-y, -θ)` the frame, strain and inverse frame of an odd
parent flow are even, and §3.5 of the paper shows inductively that the
coefficients `A_p, B_p, C_p` are odd. Here that parity is carried through
the finite constructions. `JointOdd` is closed under scalar multiples,
finite sums, even matrix fields, truncation and grade assembly, and hence
under the finite sum `∑ κ^i V_i` of (3.34). The linear part, the slow
pressure and the nonlinear grades of odd profiles are again odd, so the
assembled velocity, every recursive grade above `N` and the residual tail
are odd.

## Main results

* `JointOdd.fieldSum`: the finite sum `∑ κ^i f_i` of odd grades is odd.
* `Field.linearPart_odd`, `slowPressure_odd`, `PrefixFields.nonlinearGrade_odd`: the linear part,
  the slow pressure and the nonlinear grades of odd data are odd.
* `ProfileParity.velocity_odd`: the finite packet velocity of odd profiles is odd.
* `ProfileRegularity.residualTail_odd`: the residual tail of odd profiles is odd.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set Finset ContinuousLinearMap Euler.PacketPointJets Euler.PacketProfileRecursion
  Euler.FiniteGrades

namespace JointOdd

variable {T : ℝ} {f : VectorField}

/-- Scalar multiples of jointly odd fields are jointly odd. -/
theorem smul (hf : JointOdd T f) (c : ℝ) : JointOdd T (c • f) := by
  intro t x θ
  change c • f (t, (-x, -θ)) = -(c • f (t, (x, θ)))
  rw [hf, smul_neg]

/-- Finite sums of jointly odd fields are jointly odd. -/
private theorem sum {ι : Type*} (s : Finset ι) (f : ι → VectorField)
    (hf : ∀ i ∈ s, JointOdd T (f i)) : JointOdd T (fun z ↦ ∑ i ∈ s, f i z) := by
  intro t x θ
  rw [← sum_neg_distrib]
  exact sum_congr rfl (fun i hi ↦ hf i hi t x θ)

/-- An even matrix field applied to a jointly odd field gives a jointly odd
field. -/
theorem matrix_apply (hf : JointOdd T f) (A : Domain → ℝ^3 →L[ℝ] ℝ^3)
    (hA : ∀ (t : Icc (0 : ℝ) T) x θ, A (t, (-x, -θ)) = A (t, (x, θ))) :
    JointOdd T (fun z ↦ A z (f z)) := by
  intro t x θ
  change A (t, (-x, -θ)) (f (t, (-x, -θ))) = -(A (t, (x, θ)) (f (t, (x, θ))))
  rw [hA, hf, map_neg]

/-- Truncating a family of odd grades at `N` keeps every grade odd. -/
private theorem truncate (N : ℕ) (f : ℕ → VectorField)
    (hf : ∀ i, i ≤ N → JointOdd T (f i)) (i : ℕ) :
    JointOdd T (Euler.FiniteGrades.truncate N f i) := by
  by_cases hi : i ≤ N
  · rw [truncate_of_le N i f hi]
    exact hf i hi
  · rw [truncate_of_gt N i f (by omega)]
    exact JointOdd.zero T

/-- The assembled grades, a truncated family plus a shifted truncated
family, are odd. -/
private theorem assemble (N : ℕ) (f c : ℕ → VectorField)
    (hf : ∀ i, i ≤ N → JointOdd T (f i)) (hc : ∀ i, i ≤ N → JointOdd T (c i))
    (i : ℕ) : JointOdd T (Euler.FiniteGrades.assemble N f c i) := by
  cases i with
  | zero =>
    simpa only [Euler.FiniteGrades.assemble, shiftUp, add_zero] using JointOdd.truncate N f hf 0
  | succ i =>
    exact (JointOdd.truncate N f hf (i+1)).add (JointOdd.truncate N c hc i)

/-- The finite sum `∑_{i ≤ N} κ^i f_i` of odd grades is odd. -/
theorem fieldSum (N : ℕ) (κ : ℝ) (f : ℕ → VectorField)
    (hf : ∀ i, i ≤ N → JointOdd T (f i)) : JointOdd T (Euler.PacketPointJets.fieldSum N κ f) :=
  JointOdd.sum (range (N+1)) (fun i ↦ κ^i • f i)
    (fun i hi ↦ (hf i (by have := mem_range.mp hi; omega)).smul (κ^i))

end JointOdd

variable {P T : ℝ} [Fact (0 < P)]

/-- The linear part `∂_t f + M f` of an odd field with an even matrix field
is odd. -/
private theorem Field.linearPart_odd {f ft : VectorField} (G : Field P T f)
    (Gt : Field P T ft) (hT : 0 < T) (hdt : TimeDerivative hT.le G Gt)
    (hf : JointOdd T f) (M : Domain → ℝ^3 →L[ℝ] ℝ^3)
    (hM : ∀ (t : Icc (0 : ℝ) T) x θ, M (t, (-x, -θ)) = M (t, (x, θ))) :
    JointOdd T (fun z ↦ Euler.PacketPointJets.linearPart (M z) (slicedJet (Icc (0 : ℝ) T) f z)) :=
        by
  have ht := G.timeDerivative_odd Gt hT hdt hf
  intro t x θ
  change (slicedJet (Icc (0 : ℝ) T) f (t, (-x, -θ))).2 timeDirection +
      M (t, (-x, -θ)) (f (t, (-x, -θ))) =
    -((slicedJet (Icc (0 : ℝ) T) f (t, (x, θ))).2 timeDirection + M (t, (x, θ)) (f (t, (x, θ))))
  simp only [G.slicedJet_temporal hT Gt hdt, ht t x θ, hM t x θ, hf t x θ, map_neg, neg_add]

/-- The slow pressure term, the adjoint of an even inverse frame applied to
an odd pressure gradient, is odd. -/
private theorem slowPressure_odd (f : ScalarField) (I : Domain → ℝ^3 →L[ℝ] ℝ^3)
    (hf : JointOdd T (pressureGradient f))
    (hI : ∀ (t : Icc (0 : ℝ) T) x θ, I (t, (-x, -θ)) = I (t, (x, θ))) :
    JointOdd T (fun z ↦ slowPressure (I z) (pressureJet f z)) := by
  intro t x θ
  change (I (t, (-x, -θ))).adjoint (pressureGradient f (t, (-x, -θ))) =
    -((I (t, (x, θ))).adjoint (pressureGradient f (t, (x, θ))))
  rw [hI, hf, map_neg]

variable {O : Operators} {p : ℕ} {a : ℕ → Profile}

/-- Every nonlinear grade of the known jets of an odd prefix is odd, when
the coefficients are even. -/
private theorem PrefixFields.nonlinearGrade_odd (F : PrefixFields P T p a) (H : PrefixOdd T p a)
    (hp : 1 ≤ p) (E : CoefficientEven T O) (M n : ℕ) :
    JointOdd T (fun z ↦ nonlinearGrade M n (O.inverseFrame z) (O.normal z) (knownJets O p a z)) :=
        by
  have hs (i j : ℕ) := (F.knownJet O hp j).slowAdvection_odd O.inverseFrame E.inverse
    (H.knownJet_value_odd (O := O) hp i) (H.knownJet_value_odd (O := O) hp j)
  have ha (i j : ℕ) := (F.knownJet O hp j).fastAdvection_odd O.normal E.normal
    (H.knownJet_value_odd (O := O) hp i) (H.knownJet_value_odd (O := O) hp j)
  exact (JointOdd.convolution M n _ hs).add (JointOdd.convolution M (n+1) _ ha)

namespace ProfileParity

variable {N : ℕ} (H : ∀ i, i ≤ N → ProfileParity T (a i))

include H

/-- Every assembled velocity grade `A_i + B_i + C_{i-1}` of odd profiles is
odd. -/
private theorem assembledVelocity_odd (i : ℕ) : JointOdd T (assembledVelocity N a i) :=
  JointOdd.assemble N _ _ (fun j hj ↦ (H j hj).high.add (H j hj).mean)
    (fun j hj ↦ (H j hj).corrector) i

/-- The finite packet velocity of odd profiles is odd. -/
theorem velocity_odd (κ : ℝ) : JointOdd T (fieldSum (N+1) κ (assembledVelocity N a)) :=
  JointOdd.fieldSum (N+1) κ _ (fun i _ ↦ assembledVelocity_odd H i)

end ProfileParity

namespace ProfileRegularity

variable {N : ℕ} {S : Set ℝ^3} (hT : 0 < T)
  (G : ∀ i, i ≤ N → ProfileRegularity P T hT.le S (a i))
  (H : ∀ i, i ≤ N → ProfileParity T (a i)) (C : CoefficientData P T O)
  (E : CoefficientEven T O) (ha : a 0 = 0)

include hT G H C E ha

/-- Each recursive grade above `N` is odd for odd, regular profiles and even
coefficients. -/
private theorem recursiveTail_odd (n : ℕ) (hn : N + 1 ≤ n) :
    JointOdd T (fun z ↦ recursiveGrade O N a z n) := by
  let F := prefixThrough hT G
  let Hpre : PrefixOdd T (N+1) a :=
    ProfileParity.prefixOdd (fun i (hi : i < N+1) ↦ H i (by omega))
  have hL : JointOdd T (fun z ↦
      linearPart (O.strain z) (slicedJet O.interval (a N).corrector z)) := by
    rw [C.interval_eq]
    exact (G N le_rfl).corrector.linearPart_odd (G N le_rfl).correctorDerivative hT
      (G N le_rfl).corrector_time (H N le_rfl).corrector O.strain E.strain
  have hQ := slowPressure_odd (a N).highPressure O.inverseFrame (H N le_rfl).pressure E.inverse
  have hlinear : JointOdd T (fun z ↦ if n=N+1 then
      linearPart (O.strain z) (slicedJet O.interval (a N).corrector z) +
      slowPressure (O.inverseFrame z) (pressureJet (a N).highPressure z) else 0) := by
    intro t x θ
    by_cases he : n=N+1
    · simp only [he, ite_true]
      exact (hL.add hQ) t x θ
    · simp only [he, ite_false, neg_zero]
  have hnonlinear := F.nonlinearGrade_odd Hpre (by omega) E (N+1) n
  exact (hlinear.add hnonlinear).congr
    (fun t x θ ↦ recursiveGrade_tail O N n hn a ha (t, (x, θ)))

/-- The residual tail `∑_{N < n < 2N+3} κ^n` times the recursive grades is
odd. -/
theorem residualTail_odd (κ : ℝ) :
    JointOdd T (fun z ↦ ∑ n ∈ Ico (N+1) (2*N+3), κ^n • recursiveGrade O N a z n) :=
  JointOdd.sum (Ico (N+1) (2*N+3)) (fun n ↦ κ^n • (fun z ↦ recursiveGrade O N a z n))
    (fun n hn ↦ (recursiveTail_odd hT G H C E ha n (mem_Ico.mp hn).1).smul (κ^n))

end ProfileRegularity
end Euler.PacketCylinderField
