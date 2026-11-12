/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Sobolev.Composition.VolumePath

/-!
# Sobolev paths after a volume-preserving change of variables

Let `Y(t)` be a continuous family of smooth volume-preserving maps of `ℝ³` whose derivatives
satisfy `‖∇ⁱ Y(t)‖ ≤ Dⁱ` for `1 ≤ i ≤ n`. Composing the physical field of a field tower (the
graph restriction at frequency `k` and phase normal `m`) with `Y(t)` gives a field whose `n`-th
derivative tensor is a continuous path in `L²(ℝ³)`. The general construction for paths of `L²`
tensor fields is `Euler.VolumeSobolevPath.tensorPath`.

## Main definitions

* `Euler.AllOrderCorrectionData.FieldTower.volumePointField`
* `Euler.AllOrderCorrectionData.FieldTower.volumeTensorPath`

## Main results

* `Euler.AllOrderCorrectionData.FieldTower.volumeTensorPath_ae`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.AllOrderCorrectionData.FieldTower

open Set MeasureTheory
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)] (A : Euler.AllOrderCorrectionData.FieldTower P T)
  (k : ℝ) (m : ℝ^3)
  (Y : C(Icc (0 : ℝ) T, C(ℝ^3, ℝ^3)))
  (hmp : ∀ t, MeasurePreserving (Y t) volume volume)
  (n : ℕ) (D : ℝ) (hD : 0 ≤ D)
  (hJ : ∀ i, 1 ≤ i → i ≤ n →
    Continuous (fun z : Icc (0 : ℝ) T × ℝ^3 ↦ iteratedFDeriv ℝ i (Y z.1) z.2))
  (hB : ∀ i, 1 ≤ i → i ≤ n → ∀ t x, ‖iteratedFDeriv ℝ i (Y t) x‖ ≤ D ^ i)

/-- The physical field of the tower at time `t`, composed with the volume-preserving map `Y(t)`. -/
@[expose] def volumePointField (t : Icc (0 : ℝ) T) : ℝ^3 → ℝ^3 :=
  A.physicalPointField k m t ∘ Y t

/-- The continuous `L²` path of `n`-th derivative tensors of `volumePointField`. -/
@[expose] def volumeTensorPath : C(Icc (0 : ℝ) T,
    Lp (ℝ^3 [×n]→L[ℝ] ℝ^3) 2 (volume : Measure (ℝ^3))) :=
  Euler.VolumeSobolevPath.tensorPath Y hmp (fun i ↦ A.physicalTensorPath k m i) D hD hJ hB

/-- The tensor path is a.e. the `n`-th derivative of the composed field. -/
theorem volumeTensorPath_ae (hY : ∀ t, ContDiff ℝ ∞ (Y t)) (t : Icc (0 : ℝ) T) :
    (A.volumeTensorPath k m Y hmp n D hD hJ hB t : ℝ^3 → (ℝ^3 [×n]→L[ℝ] ℝ^3)) =ᵐ[volume]
      iteratedFDeriv ℝ n (A.volumePointField k m Y t) :=
  Euler.VolumeSobolevPath.tensorPath_ae Y hmp (fun i ↦ A.physicalTensorPath k m i) D hD hJ hB
    (A.physicalPointField k m) (A.physicalPointField_smooth k m) hY
    (A.physicalTensorPath_ae k m) t

end Euler.AllOrderCorrectionData.FieldTower
