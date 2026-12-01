/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Packets.Primary.Homogeneity
import Euler.Analysis.Parameters.Sobolev.Algebra.Scaling

/-!
# Initial estimates for arbitrary terminal amplitudes

The history problem of §4.2 is linear in the terminal velocity, so bounds proved for unit terminal
data extend to any amplitude. `initial_amplitude_bound` states this for the normalized solution
map `S`. If unit data with word bounds `majorant R d` give a solution bounded by
`C · majorant R e`, then data bounded by `A · majorant R d` give `(CA) · majorant R e`, at the
same radius.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 4.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 6.
-/

public section

noncomputable section

namespace Euler.TransversePacketProvider

open Set ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.ContinuousTimeWeight Euler.ParameterWordGevrey Euler.Gevrey
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)]
  {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {D : Data U} {ι : Type*} [Fintype ι]

/-- A homogeneous solution map with a unit-data word bound `C · majorant R e` satisfies the bound
`(CA) · majorant R e` for data of size `A`. -/
theorem initial_amplitude_bound
    (S : InitialData P D → C(Icc (0 : ℝ) D.T, CylinderL2 P V))
    (hs : ∀ Y, ContDiff ℝ ∞ (fun a ↦ pathTranslate P a (S Y)))
    (hm : ∀ Y Z (a : ℝ), Z.value = a • Y.value → S Z = a • S Y)
    (g : C(Icc (0 : ℝ) D.T, ℝ)) (hg : ∀ t, 0 < g t)
    (directions : ι → LiftTangent) (q : ℕ) (R C : ℝ) (d e : ℕ)
    (hunit : ∀ Y : InitialData P D,
      (∀ n, block directions q (fun a ↦ translate P a (Y.value : CylinderL2 P U)) n 0 ≤
        majorant R d n) →
      ∀ n, block directions q (fun a ↦ pathTranslate P a (normalize g hg (S Y))) n 0 ≤
          C*majorant R e n)
    (Y : InitialData P D) (A : ℝ) (hA : 0 ≤ A)
    (hb : ∀ n, block directions q (fun a ↦ translate P a (Y.value : CylinderL2 P U)) n 0 ≤
      A*majorant R d n)
    (n : ℕ) :
    block directions q (fun a ↦ pathTranslate P a (normalize g hg (S Y))) n 0 ≤
      (C*A)*majorant R e n := by
  by_cases hz : A = 0
  · have hv := value_zero_of_block_zero_bound directions q
      (fun a ↦ translate P a (Y.value : CylinderL2 P U)) 0
      (by simpa only [hz, zero_mul] using hb 0)
    rw [translate_zero] at hv
    have hy : Y.value = 0 := Subtype.ext hv
    have hS : S Y = 0 := by
      have he := hm Y Y 0 (hy.trans (zero_smul ℝ Y.value).symm)
      simpa only [zero_smul] using he
    simp only [hS, map_zero, block_zero_function, hz, mul_zero, zero_mul, le_refl]
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hz)
    let Z := Y.smul A⁻¹
    have hZ (j : ℕ) : block directions q
        (fun a ↦ translate P a (Z.value : CylinderL2 P U)) j 0 ≤ majorant R d j := by
      have he : (fun a ↦ translate P a (Z.value : CylinderL2 P U)) =
          fun a ↦ A⁻¹ • translate P a (Y.value : CylinderL2 P U) := by
        funext a
        exact (translate P a).map_smul A⁻¹ (Y.value : CylinderL2 P U)
      rw [he]
      simpa only [one_mul] using block_normalize_bound directions q
        (fun a ↦ translate P a (Y.value : CylinderL2 P U)) Y.orbit
        A hApos R 1 d j 0 (by simpa only [one_mul] using hb j)
    have hrestore : S Y = A • S Z := by
      rw [hm Y Z A⁻¹ rfl, smul_smul, mul_inv_cancel₀ hz, one_smul]
    have hsZ : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a (normalize g hg (S Z))) := by
      have he : (fun a : LiftTangent ↦ pathTranslate P a (normalize g hg (S Z))) =
          fun a ↦ normalize g hg (pathTranslate P a (S Z)) := by
        funext a
        apply ContinuousMap.ext
        intro t
        exact (translate P a).map_smul (g t)⁻¹ (S Z t)
      rw [he]
      exact (normalize (E := CylinderL2 P V) g hg).contDiff.comp (hs Z)
    have hr := block_restore_bound directions q
      (fun a ↦ pathTranslate P a (normalize g hg (S Z)))
      (fun a ↦ pathTranslate P a (normalize g hg (S Y)))
      hsZ A hA
      (fun a ↦ by rw [hrestore, map_smul, map_smul]) R C e n 0 (hunit Z hZ n)
    exact hr.trans_eq (by ring)

end Euler.TransversePacketProvider
