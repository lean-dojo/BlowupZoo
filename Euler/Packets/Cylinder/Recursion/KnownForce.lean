/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Cylinder.Jets.Known
public import Euler.Packets.Cylinder.Jets.Operations
import Euler.Packets.Cylinder.Convolution
import Euler.Packets.Cylinder.Field.Algebra.Average

/-!
# The recursive forcing as a field witness

The nonlinear convolution of the known jets, the known forcing `f_p^known` of (3.36), the mean
forcing `⟨f_p^known⟩θ` and, once the new mean is given, the high forcing are field witnesses.
Only the prefix fields, the time derivative of the previous corrector, its pressure gradient and
the coefficient paths enter.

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

open Set Euler.PacketPointJets Euler.PacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)] {O : Operators} {p : ℕ} {a : ℕ → Profile}

/-- The nonlinear grade of the known jets as a field witness. -/
def PrefixFields.nonlinear (F : PrefixFields P T p a) (C : CoefficientData P T O) (hp : 1 ≤ p) :
    Field P T
        (fun z ↦ nonlinearGrade (p+1) p (O.inverseFrame z) (O.normal z) (knownJets O p a z)) := by
  let J := F.knownJet O hp
  let S := Field.convolution (p+1) p
    (fun i j z ↦ slowAdvection (O.inverseFrame z) (knownJets O p a z i) (knownJets O p a z j))
    (fun i j ↦ SpatialJetField.slowAdvection C.inverse (J i) (J j))
  let A := Field.convolution (p+1) (p+1)
    (fun i j z ↦ fastAdvection (O.normal z) (knownJets O p a z i) (knownJets O p a z j))
    (fun i j ↦ SpatialJetField.fastAdvection C.normal (J i) (J j))
  exact (S.add A).congr (fun _ _ _ ↦ rfl)

/-- The known forcing `f_p^known` of (3.36) as a field witness. -/
def PrefixFields.knownForce (F : PrefixFields P T p a) (C : CoefficientData P T O)
    (hp : 1 ≤ p) (hT : 0 < T) {corrector_t : VectorField}
    (Ct : Field P T corrector_t)
    (hCt : TimeDerivative hT.le
      (F.corrector (p - 1)
        (Nat.sub_lt (Nat.lt_of_succ_le hp) (Nat.zero_lt_succ 0))) Ct)
    (pressure : Field P T (pressureGradient (a (p - 1)).highPressure)) :
    Field P T (Euler.PacketProfileRecursion.knownForce O p a) := by
  let L :=
      Field.linearPart C.strain (F.corrector (p-1) (by omega)) Ct hT hCt O.interval C.interval_eq
  let Q := Field.slowPressure C.inverse (a (p-1)).highPressure pressure
  exact (((L.add Q).add (F.nonlinear C hp)).neg).congr (fun _ _ _ ↦ rfl)

/-- The mean forcing `⟨f_p^known⟩θ` as a field witness. -/
def PrefixFields.meanForce (F : PrefixFields P T p a) (C : CoefficientData P T O)
    (hp : 1 ≤ p) (hT : 0 < T) {corrector_t : VectorField}
    (Ct : Field P T corrector_t)
    (hCt : TimeDerivative hT.le
      (F.corrector (p - 1)
        (Nat.sub_lt (Nat.lt_of_succ_le hp) (Nat.zero_lt_succ 0))) Ct)
    (pressure : Field P T (pressureGradient (a (p - 1)).highPressure)) :
    Field P T (Euler.PacketProfileRecursion.meanForce O p a) :=
  ((F.knownForce C hp hT Ct hCt pressure).angleMean).congr (fun _ _ _ ↦ by
    rw [Euler.PacketProfileRecursion.meanForce, C.period_eq])

/-- The high forcing of (3.38), given the new mean, as a field witness. -/
def PrefixFields.highForce (F : PrefixFields P T p a) (C : CoefficientData P T O)
    (hp : 2 ≤ p) (hT : 0 < T) {corrector_t : VectorField}
    (Ct : Field P T corrector_t)
    (hCt : TimeDerivative hT.le
      (F.corrector (p - 1)
        (Nat.sub_lt (lt_of_lt_of_le (Nat.zero_lt_succ 1) hp) (Nat.zero_lt_succ 0))) Ct)
    (pressure : Field P T (pressureGradient (a (p - 1)).highPressure))
    (newMean : Field P T (meanResult O p a).1) :
    Field P T (Euler.PacketProfileRecursion.highForce O p a) := by
  let K := F.knownForce C (by omega) hT Ct hCt pressure
  let M := F.meanForce C (by omega) hT Ct hCt pressure
  let A := SpatialJetField.fastAdvection C.normal
    (SpatialJetField.ofField O.interval newMean)
    (SpatialJetField.ofField O.interval (F.high 1 (by omega)))
  exact ((K.sub M).sub A).congr (fun _ _ _ ↦ rfl)

end Euler.PacketCylinderField
