/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Cylinder.Jets.AngularRegularity

public import Euler.Packets.Known.Term.Fields

/-!
# Known forcing as a sum of term fields

The known forcing `f_p^known` of (3.36) is a finite sum of products of earlier profiles, indexed
by `knownTermIndices p`. The known, mean and high forcing are minus the sums of the matching term
parts. The mean force `f̄_p = ⟨f_p^known⟩_θ` drops the periodic `BA` and `BC` products, and the
high force drops the angle-constant `BB` product. The high force also carries the fast advection
of the new mean by `A_1`, the term of (3.36) that is still undetermined when the forcing is
formed.

## Main results

* `PrefixFields.knownForce_decomposition`: the known force as a sum of raw terms.
* `PrefixFields.meanForce_decomposition`: the mean force as a sum of mean parts.
* `PrefixFields.highForce_decomposition`: the high force as a sum of high parts, minus the fast
  advection of the new mean by `A_1`.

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

open Set MeasureTheory Finset Euler.PacketPointJets Euler.PacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)]

/-- The angle mean at `(t, x)` depends only on the values of the field on
the circle over `(t, x)`. -/
private theorem angleMean_congr_at (P : ℝ) (f g : VectorField) (t : ℝ) (x : ℝ^3)
    (h : ∀ θ : ℝ, f (t, (x, θ)) = g (t, (x, θ))) (θ : ℝ) :
    angleMean P f (t, (x, θ)) = angleMean P g (t, (x, θ)) := by
  unfold angleMean
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  exact h s

/-- The angle mean of a negated finite sum of cylinder fields is the negated
sum of the angle means. -/
private theorem angleMean_neg_finsetSum {ι : Type*} (s : Finset ι) (raw : ι → VectorField)
    (G : ∀ i, Field P T (raw i)) (t : Icc (0 : ℝ) T) (x : ℝ^3) (θ : ℝ) :
    angleMean P (fun z ↦ -(∑ i ∈ s, raw i z)) (t, (x, θ)) =
      -(∑ i ∈ s, angleMean P (raw i) (t, (x, θ))) := by
  unfold angleMean
  rw [intervalIntegral.integral_neg,
    intervalIntegral.integral_finsetSum
        (fun i _ ↦ ((G i).raw_angle_continuous t x).intervalIntegrable 0 P)]
  simp only [smul_neg, Finset.smul_sum]

variable {O : Operators} {p : ℕ} {a : ℕ → Profile}

/-- The known forcing (3.36) is minus the sum of the fifteen kinds of known
products over `knownTermIndices p`. -/
private theorem PrefixFields.knownForce_decomposition (F : PrefixFields P T p a)
    (hp : 2 ≤ p) (hc : (a 0).corrector = 0) (hB₁ : (a 1).mean = 0)
    (hA : ∀ i, i < p → ∀ (t : Icc (0 : ℝ) T) x θ,
      inner ℝ (O.normal (t, (x, θ))) ((a i).high (t, (x, θ))) = 0)
    (hB : ∀ i, i < p → ∀ (t : Icc (0 : ℝ) T) x θ,
      (a i).mean (t, (x, θ)) = (a i).mean (t, (x, 0)))
    (t : Icc (0 : ℝ) T) (x : ℝ^3) (θ : ℝ) :
    Euler.PacketProfileRecursion.knownForce O p a (t, (x, θ)) =
      -(∑ q ∈ knownTermIndices p, q.1.raw O p a q.2.1 q.2.2 (t, (x, θ))) :=
  knownForce_eq_term_sum O p hp a hc hB₁ (t, (x, θ))
    (fun i ↦ KnownPiece.high_tangent hA i t x θ)
    (fun i ↦ (F.meanPiece_angleIndependent hB i t x).angular θ)

variable (F : PrefixFields P T p a) (C : CoefficientData P T O)
    (hp : 2 ≤ p) (hT : 0 < T) {corrector_t : VectorField}
    (Ct : Field P T corrector_t)
    (hCt : TimeDerivative hT.le
      (F.corrector (p - 1)
        (Nat.sub_lt (lt_of_lt_of_le (Nat.zero_lt_succ 1) hp) (Nat.zero_lt_succ 0))) Ct)
    (pressure : Field P T (pressureGradient (a (p - 1)).highPressure))
    (hc : (a 0).corrector = 0) (hB₁ : (a 1).mean = 0)
    (hA : ∀ i, i < p → ∀ (t : Icc (0 : ℝ) T) x θ,
      inner ℝ (O.normal (t, (x, θ))) ((a i).high (t, (x, θ))) = 0)
    (hB : ∀ i, i < p → ∀ (t : Icc (0 : ℝ) T) x θ,
      (a i).mean (t, (x, θ)) = (a i).mean (t, (x, 0)))

include C hp hT Ct hCt pressure hc hB₁ hA hB in
/-- The mean forcing `f̄_p` is minus the sum of the mean parts of the known
products. -/
theorem PrefixFields.meanForce_decomposition (t : Icc (0 : ℝ) T) (x : ℝ^3) (θ : ℝ) :
    Euler.PacketProfileRecursion.meanForce O p a (t, (x, θ)) =
      -(∑ q ∈ knownTermIndices p, q.1.meanRaw O p a q.2.1 q.2.2 (t, (x, θ))) := by
  calc
    _ = angleMean P (fun z ↦ -(∑ q ∈ knownTermIndices p,
        q.1.raw O p a q.2.1 q.2.2 z)) (t, (x, θ)) := by
      unfold Euler.PacketProfileRecursion.meanForce
      rw [C.period_eq]
      exact angleMean_congr_at P _ _ t x (F.knownForce_decomposition hp hc hB₁ hA hB t x) θ
    _ = -(∑ q ∈ knownTermIndices p, angleMean P (q.1.raw O p a q.2.1 q.2.2) (t, (x, θ))) :=
      angleMean_neg_finsetSum (knownTermIndices p)
        (fun q ↦ q.1.raw O p a q.2.1 q.2.2)
        (fun q ↦ F.termField C (by omega) hT Ct hCt pressure q.1 q.2.1 q.2.2) t x θ
    _ = _ := by
      congr 1
      apply sum_congr rfl
      intro q _
      rw [KnownTerm.meanRaw_eq F C hB, C.period_eq]

include C hp hT Ct hCt pressure hc hB₁ hA hB in
/-- The oscillating forcing is minus the sum of the high parts of the known
products, minus the fast advection of the new mean by `A_1`. -/
theorem PrefixFields.highForce_decomposition (t : Icc (0 : ℝ) T) (x : ℝ^3) (θ : ℝ) :
    Euler.PacketProfileRecursion.highForce O p a (t, (x, θ)) =
      -(∑ q ∈ knownTermIndices p, q.1.highRaw O p a q.2.1 q.2.2 (t, (x, θ))) -
        fastAdvection (O.normal (t, (x, θ)))
          (slicedJet O.interval (meanResult O p a).1 (t, (x, θ)))
          (slicedJet O.interval (a 1).high (t, (x, θ))) := by
  have he : (∑ q ∈ knownTermIndices p, q.1.highRaw O p a q.2.1 q.2.2 (t, (x, θ))) =
      (∑ q ∈ knownTermIndices p, q.1.raw O p a q.2.1 q.2.2 (t, (x, θ))) -
      (∑ q ∈ knownTermIndices p, q.1.meanRaw O p a q.2.1 q.2.2 (t, (x, θ))) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro q _
    rw [KnownTerm.highRaw_eq F C hB, KnownTerm.meanRaw_eq F C hB]
  unfold Euler.PacketProfileRecursion.highForce
  rw [F.knownForce_decomposition hp hc hB₁ hA hB,
    F.meanForce_decomposition C hp hT Ct hCt pressure hc hB₁ hA hB, he]
  abel

end Euler.PacketCylinderField
