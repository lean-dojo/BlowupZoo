/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Parameters.Sobolev.Gevrey.Basic
public import Euler.Analysis.Parameters.Sobolev.Algebra.Coefficient
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# One-time coefficient absorption for a fixed-Sobolev inverse

Only the given operator coefficients use tensor bounds. Forcing and solved
fields retain their fixed-base ordered-word blocks at the same radius.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.ParameterWordGevrey

open ContinuousLinearMap Euler.Gevrey
open scoped ContDiff

/-- For fixed q this is an explicit polynomial in the original inverse,
coefficient, and forcing constants. It has no grade dependence. -/
@[expose] def inverseBlockCost (ι : Type*) [Fintype ι] (q : ℕ) (I Rc C D : ℝ) : ℝ :=
  1 + sobolevInverseCost I (sobolevCoefficientAmplitude ι q Rc C) q *
    (sobolevCoefficientAmplitude ι q Rc C + D)

variable {P E ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

/-- The source radius is chosen once from coefficient data; each inverse
application increases the grade by one without changing that radius. -/
theorem inverse_block_gevrey_of_tensor (directions : ι → P)
    (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (A : P → E →L[ℝ] E) (u f : P → E)
    (hA : ContDiff ℝ ∞ A) (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f)
    (heq : ∀ y, A y (u y) = f y)
    (inverse : P → E →L[ℝ] E) (hleft : ∀ x v, inverse x (A x v) = v)
    (I Rc C D R : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hinv : ∀ x, ‖inverse x‖ ≤ I)
    (hcoeff : ∀ n x, ‖iteratedFDeriv ℝ n A x‖ ≤ C * majorant Rc 0 n)
    (hR : 2 * inverseBlockCost ι q I Rc C D * (sobolevCoefficientRadius ι Rc + 1) ≤ R)
    (d : ℕ) (hforce : ∀ n x, block directions q f n x ≤ D * majorant R d n)
    (n : ℕ) (x : P) : block directions q u n x ≤ majorant R (d + 1) n := by
  have hI : 0 ≤ I := (norm_nonneg (inverse x)).trans (hinv x)
  have hB : 0 ≤ sobolevCoefficientAmplitude ι q Rc C :=
    sobolevCoefficientAmplitude_nonneg q Rc C hRc hC
  have hcost := sobolevInverseCost_nonneg I _ hI hB q
  have hM : 1 ≤ inverseBlockCost ι q I Rc C D := by cas
  have hMC : sobolevInverseCost I (sobolevCoefficientAmplitude ι q Rc C) q *
      sobolevCoefficientAmplitude ι q Rc C ≤ inverseBlockCost ι q I Rc C D := by cas
  have hMD : sobolevInverseCost I (sobolevCoefficientAmplitude ι q Rc C) q * D ≤
      inverseBlockCost ι q I Rc C D := by cas
  apply block_inverse_gevrey directions q A u f hA hu hf heq inverse hleft
    I (sobolevCoefficientAmplitude ι q Rc C) (sobolevCoefficientAmplitude ι q Rc C) D
    (inverseBlockCost ι q I Rc C D) (sobolevCoefficientRadius ι Rc) R
    hM hMC hMD (sobolevCoefficientRadius_nonneg Rc hRc) hR hinv
    (baseSize_of_tensor_bound directions hd q A hA Rc C hRc hC hcoeff) _ d hforce n x
  intro j y
  simpa only [majorant, Nat.add_zero] using
    coefficientBlock_of_tensor_bound directions hd q A hA Rc C hRc hC hcoeff (j + 1) y

end Euler.ParameterWordGevrey
