/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Lp.Smooth.Field.Algebra
import Euler.Analysis.Parameters.Sobolev.Algebra.Coefficient
public import Euler.Packets.Parent.Label.Budgets

/-!
# Gevrey bounds for smooth L² fields

`HasJetBound C R` says that the L² jets satisfy `‖Dⁿ A‖_{L²} ≤ C Rⁿ (n!)²`. These bounds imply the
classical label Sobolev word bounds, with a fixed polynomial amplitude and one enlargement of the
radius from the finite Sobolev order.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace EulerLpTranslation.SmoothL2Field

open MeasureTheory EulerSmoothLimit Euler.MeanClassicalWordBounds
  Euler.ParameterWordGevrey Euler.Gevrey
open scoped ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The Gevrey-2 L² jet bound `‖Dⁿ A‖_{L²} ≤ C Rⁿ (n!)²` for all `n`. -/
@[expose] def HasJetBound (A : SmoothL2Field V) (C R : ℝ) : Prop :=
  ∀ n, ‖A.jetLp n‖ ≤ C * R ^ n * (n.factorial : ℝ) ^ 2

/-- The norm of the `n`-th jet is the L² norm of the `n`-th derivative. -/
theorem norm_jetLp (A : SmoothL2Field V) (n : ℕ) :
    ‖A.jetLp n‖ = (eLpNorm (iteratedFDeriv ℝ n A.field) 2 volume).toReal :=
  Lp.norm_toLp _ _

/-- The jet bound in terms of L² norms of derivatives. -/
theorem hasJetBound_iff (A : SmoothL2Field V) (C R : ℝ) :
    A.HasJetBound C R ↔ ∀ n,
      (eLpNorm (iteratedFDeriv ℝ n A.field) 2 volume).toReal ≤
        C * R ^ n * (n.factorial : ℝ) ^ 2 := by
  simp only [HasJetBound, norm_jetLp]

/-- Jet bounds are monotone in the amplitude and radius. -/
theorem HasJetBound.mono {A : SmoothL2Field V} {C R D S : ℝ}
    (h : A.HasJetBound C R) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hCD : C ≤ D) (hRS : R ≤ S) : A.HasJetBound D S := by
  intro n
  exact (h n).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hCD (pow_le_pow_left₀ hR hRS n) (pow_nonneg hR n) (hC.trans hCD))
    (sq_nonneg _))

/-- Jet bounds add for a common radius. -/
theorem HasJetBound.add {A B : SmoothL2Field V} {C D R : ℝ}
    (hA : A.HasJetBound C R) (hB : B.HasJetBound D R) :
    (addField A B).HasJetBound (C + D) R := by
  intro n
  rw [jetLp_addField]
  exact (norm_add_le _ _).trans ((add_le_add (hA n) (hB n)).trans_eq (by ring))

/-- Jet bounds control the classical Sobolev word blocks. -/
theorem classicalBlockSize_of_jet_bound {ι : Type*} [Fintype ι]
    (directions : ι → ℝ^3) (hd : ∀ i, ‖directions i‖ ≤ 1)
    (q : ℕ) (A : SmoothL2Field ℝ^3) (C R : ℝ) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hb : A.HasJetBound C R) (n : ℕ) :
    classicalBlockSize directions q A.toLp A.translation_contDiff n ≤
      sobolevCoefficientAmplitude ι q R C *
        (sobolevCoefficientRadius ι R) ^ n * (n.factorial : ℝ) ^ 2 := by
  apply (classicalBlockSize_eq directions q A.toLp A.translation_contDiff n).trans_le
  have hc := coefficientBlock_of_tensor_bound directions hd q
    (fun a : ℝ^3 ↦ translation a A.toLp) A.translation_contDiff R C hR hC
    (fun j a ↦ (A.norm_iteratedFDeriv_translation_le j a).trans
      (by simpa only [majorant, Nat.add_zero, mul_assoc] using hb j)) n 0
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ q := one_le_pow₀ (by norm_num)
  have hle : block directions q (fun a : ℝ^3 ↦ translation a A.toLp) n 0 ≤
      coefficientBlock directions q (fun a : ℝ^3 ↦ translation a A.toLp) n 0 := by
    exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hp
      (block_nonneg directions q (fun a : ℝ^3 ↦ translation a A.toLp) n 0))
  exact hle.trans (by simpa only [majorant, Nat.add_zero, mul_assoc] using hc)

/-- Jet bounds give a label bound once the amplitude and radius are dominated. -/
theorem hasLabelBound_of_jet_bound (A : SmoothL2Field ℝ^3) (C R K : ℝ)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (hb : A.HasJetBound C R)
    (hamp : sobolevCoefficientAmplitude (Fin 3) 6 R C ≤ K)
    (hrad : sobolevCoefficientRadius (Fin 3) R ≤ K) :
    Euler.PacketParentLabelBounds.HasLabelBound K A := by
  have hr := sobolevCoefficientRadius_nonneg (ι := Fin 3) R hR
  have ha := sobolevCoefficientAmplitude_nonneg (ι := Fin 3) 6 R C hR hC
  intro n
  have h := classicalBlockSize_of_jet_bound EulerSmoothLimit.basisVector
    (by intro i; simp [EulerSmoothLimit.basisVector]) 6 A C R hC hR hb n
  apply h.trans
  have hpow := pow_le_pow_left₀ hr hrad n
  have hm := mul_le_mul hamp hpow (pow_nonneg hr n) (ha.trans hamp)
  simpa only [pow_succ, mul_comm K] using
    mul_le_mul_of_nonneg_right hm (sq_nonneg (n.factorial : ℝ))

end EulerLpTranslation.SmoothL2Field
