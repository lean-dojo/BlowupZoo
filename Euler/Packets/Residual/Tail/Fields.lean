/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Cylinder.Convolution

public import Euler.Packets.Residual.Tail.Decomposition
public import Euler.Packets.Profile.Regularity

/-!
# Cylinder fields for the tail grades

Each tail grade `N+1 ≤ n ≤ 2N+2` of the residual is realized as a continuous cylinder `L²`
field, and so is their weighted sum `∑ κⁿ · grade n`. These fields carry the weighted norm of
(3.43), so the bound (3.45) on the normalized residual follows from the coefficient bounds.
The nonlinear part comes from the known jets and the linear part from the last curl remainder and
its time derivative.

## Main definitions

* `PrefixFields.tailGradeField`: a tail grade as a cylinder field.
* `PrefixFields.tailSumField`: the weighted tail sum as a cylinder field.
* `ProfileRegularity.tailGradeField`, `ProfileRegularity.tailSumField`: the same fields built from
  the regularity data of the profiles.

## Main results

* `PrefixFields.tailGradeField_path`: the path of a tail grade field is the tail grade.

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

open Set Finset Euler.PacketPointJets Euler.PacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)] {O : Operators} {N : ℕ} {a : ℕ → Profile}

/-- The nonlinear part of tail grade `n` as a cylinder field. -/
def PrefixFields.tailNonlinearField (F : PrefixFields P T (N + 1) a)
    (C : CoefficientData P T O) (n : ℕ) :
    Field P T (fun z ↦ nonlinearGrade (N+1) n (O.inverseFrame z) (O.normal z)
      (knownJets O (N+1) a z)) := by
  let J := F.knownJet O (by omega)
  let S := Field.convolution (N+1) n
    (fun i j z ↦ slowAdvection (O.inverseFrame z) (knownJets O (N+1) a z i)
      (knownJets O (N+1) a z j))
    (fun i j ↦ SpatialJetField.slowAdvection C.inverse (J i) (J j))
  let H := Field.convolution (N+1) (n+1)
    (fun i j z ↦ fastAdvection (O.normal z) (knownJets O (N+1) a z i) (knownJets O (N+1) a z j))
    (fun i j ↦ SpatialJetField.fastAdvection C.normal (J i) (J j))
  exact (S.add H).congr (fun _ _ _ ↦ rfl)

/-- The linear part of tail grade `n`, present only when `n = N+1`, as a cylinder field. -/
def PrefixFields.tailLinearField (F : PrefixFields P T (N + 1) a)
    (C : CoefficientData P T O) (hT : 0 < T) {corrector_t : VectorField}
    (Ct : Field P T corrector_t)
    (hCt : TimeDerivative hT.le (F.corrector N (by omega)) Ct)
    (pressure : Field P T (pressureGradient (a N).highPressure)) (n : ℕ) :
    Field P T (fun z ↦ if n=N+1 then
      linearPart (O.strain z) (slicedJet O.interval (a N).corrector z)+
      slowPressure (O.inverseFrame z) (pressureJet (a N).highPressure z) else 0) := by
  by_cases hn : n=N+1
  · let L := Field.linearPart C.strain (F.corrector N (by omega)) Ct hT hCt O.interval C.interval_eq
    let Q := Field.slowPressure C.inverse (a N).highPressure pressure
    exact (L.add Q).congr (fun _ _ _ ↦ by simp [hn])
  · exact (Field.zero P T).congr (fun _ _ _ ↦ by simp [hn])

/-- Tail grade `n` as a cylinder field, from its linear and nonlinear parts. -/
def PrefixFields.tailGradeField (F : PrefixFields P T (N + 1) a)
    (C : CoefficientData P T O) (hT : 0 < T) {corrector_t : VectorField}
    (Ct : Field P T corrector_t)
    (hCt : TimeDerivative hT.le (F.corrector N (by omega)) Ct)
    (pressure : Field P T (pressureGradient (a N).highPressure))
    (ha : a 0 = 0) (n : ℕ) (hn : N + 1 ≤ n) :
    Field P T (fun z ↦ recursiveGrade O N a z n) :=
  ((F.tailLinearField C hT Ct hCt pressure n).add (F.tailNonlinearField C n)).congr
    (fun _ _ _ ↦ recursiveGrade_tail O N n hn a ha _)

/-- The path of `tailGradeField` is the tail grade `recursiveGrade O N a · n`. -/
theorem PrefixFields.tailGradeField_path (F : PrefixFields P T (N + 1) a)
    (C : CoefficientData P T O) (hT : 0 < T) {corrector_t : VectorField}
    (Ct : Field P T corrector_t)
    (hCt : TimeDerivative hT.le (F.corrector N (by omega)) Ct)
    (pressure : Field P T (pressureGradient (a N).highPressure))
    (ha : a 0 = 0) (n : ℕ) (hn : N + 1 ≤ n) :
    (F.tailGradeField C hT Ct hCt pressure ha n hn).path =
      (F.tailLinearField C hT Ct hCt pressure n).path + (F.tailNonlinearField C n).path := by rfl

/-- The tail indices `N+1 ≤ n ≤ 2N+2`. -/
@[expose] def tailGrades (N : ℕ) : Finset ℕ := Ico (N+1) (2*N+3)

/-- The weighted tail sum `∑ₙ κⁿ · grade n` as a cylinder field. -/
@[expose] def PrefixFields.tailSumField (F : PrefixFields P T (N + 1) a)
    (C : CoefficientData P T O) (hT : 0 < T) {corrector_t : VectorField}
    (Ct : Field P T corrector_t)
    (hCt : TimeDerivative hT.le (F.corrector N (by omega)) Ct)
    (pressure : Field P T (pressureGradient (a N).highPressure)) (ha : a 0 = 0) (κ : ℝ) :
    Field P T (fun z ↦ ∑ n ∈ tailGrades N, κ^n • recursiveGrade O N a z n) := by
  let term := fun q : {n // n ∈ tailGrades N} ↦
    (F.tailGradeField C hT Ct hCt pressure ha q.val (Finset.mem_Ico.mp q.property).1).smul (κ^q.val)
  let G := Field.finsetSum (tailGrades N).attach _ term
  refine G.congr ?_
  intro t x θ
  change (∑ n ∈ tailGrades N, κ^n • recursiveGrade O N a (t, (x, θ)) n) =
    (∑ q ∈ (tailGrades N).attach,
      (κ^q.val • (fun z ↦ recursiveGrade O N a z q.val) : VectorField)) (t, (x, θ))
  rw [Finset.sum_apply]
  simpa only [Pi.smul_apply] using (Finset.sum_attach (tailGrades N)
    (fun n ↦ κ^n • recursiveGrade O N a (t, (x, θ)) n)).symm

namespace ProfileRegularity

variable {S : Set ℝ^3}

/-- The prefix fields of the first `N+1` profiles, from their regularity data. -/
@[expose] def prefixThrough (hT : 0 < T)
    (G : ∀ i, i ≤ N → ProfileRegularity P T hT.le S (a i)) : PrefixFields P T (N+1) a :=
  prefixFields (fun i hi ↦ G i (by omega))

/-- Tail grade `n` as a cylinder field, from the regularity data of the profiles. -/
@[expose] def tailGradeField (hT : 0 < T)
    (G : ∀ i, i ≤ N → ProfileRegularity P T hT.le S (a i))
    (C : CoefficientData P T O) (ha : a 0 = 0) (n : ℕ) (hn : N + 1 ≤ n) :
    Field P T (fun z ↦ recursiveGrade O N a z n) :=
  (prefixThrough hT G).tailGradeField C hT (G N le_rfl).correctorDerivative
    (G N le_rfl).corrector_time (G N le_rfl).pressure ha n hn

/-- The weighted tail sum as a cylinder field, from the regularity data of the profiles. -/
@[expose] def tailSumField (hT : 0 < T)
    (G : ∀ i, i ≤ N → ProfileRegularity P T hT.le S (a i))
    (C : CoefficientData P T O) (ha : a 0 = 0) (κ : ℝ) :
    Field P T (fun z ↦ ∑ n ∈ tailGrades N, κ^n • recursiveGrade O N a z n) :=
  (prefixThrough hT G).tailSumField C hT (G N le_rfl).correctorDerivative
    (G N le_rfl).corrector_time (G N le_rfl).pressure ha κ

end ProfileRegularity
end Euler.PacketCylinderField
