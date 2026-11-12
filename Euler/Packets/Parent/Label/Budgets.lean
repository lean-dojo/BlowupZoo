/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Parent.Label.Coefficients
public import Euler.Packets.Parent.NormalBudget
public import Euler.Packets.Parent.Mean.Budget

/-!
# Source budgets from label bounds

The budgets `Euler.PacketParentLabelBudgets.normalBudget` and
`Euler.PacketParentLabelBudgets.meanBudget` are stated with the classical physical-label `H⁶` word
norms of the displacement, velocity and acceleration, as in (3.15). No multiplier bound or
inverse-solver estimate is an input.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.PacketParentLabelBounds

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLpTranslation
  Euler.MeanClassicalWordBounds Euler.PacketCofactor Euler.PacketPiola Euler.Gevrey
open scoped ContDiff BoundedContinuousFunction

/-- One component of the three-field bound (3.15). -/
@[expose] def HasLabelBound (K : ℝ) (A : SmoothL2Field ℝ^3) : Prop :=
  ∀ n, classicalBlockSize basisVector 6 A.toLp A.translation_contDiff n ≤
    K^(n+1)*(n.factorial : ℝ)^2

variable {J : Type*} [TopologicalSpace J] [CompactSpace J]

/-- A label bound on a velocity field bounds its spatial gradient as a coefficient path. -/
theorem coefficient_gradient_bound (F : SmoothTimeField J ℝ^3 EndSpace)
    (A : J → SmoothL2Field ℝ^3) (L : ℝ^3 →L[ℝ] ℝ^3) (hL : ‖L‖ ≤ 1)
    (heq : ∀ t x, F.field t x = fderiv ℝ (A t).field (L x))
    (K : ℝ) (hK : 0 ≤ K) (hb : ∀ t, HasLabelBound K (A t))
    (n : ℕ) (t : J) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (F.field t : ℝ^3 → EndSpace) x‖ ≤
      gradientAmplitude K*majorant (coefficientRadius K) 0 n := by
  have he : (F.field t : ℝ^3 → EndSpace) = fun y ↦ fderiv ℝ (A t).field (L y) := funext (heq t)
  rw [he]
  exact source_gradient_bound (A t).toLp (A t).translation_contDiff (A t).field (A t).smooth
    (A t).toLp_ae K hK (hb t) L hL n x

/-- A label bound on the displacement bounds the deformation as a coefficient path. -/
theorem coefficient_deformation_bound (F : SmoothTimeField J ℝ^3 EndSpace)
    (A : J → SmoothL2Field ℝ^3) (L : ℝ^3 →L[ℝ] ℝ^3) (hL : ‖L‖ ≤ 1)
    (heq : ∀ t x, F.field t x = ContinuousLinearMap.id ℝ ℝ^3 + fderiv ℝ (A t).field (L x))
    (K : ℝ) (hK : 0 ≤ K) (hb : ∀ t, HasLabelBound K (A t))
    (n : ℕ) (t : J) (x : ℝ^3) :
    ‖iteratedFDeriv ℝ n (F.field t : ℝ^3 → EndSpace) x‖ ≤
      frameAmplitude K*majorant (coefficientRadius K) 0 n := by
  have he : (F.field t : ℝ^3 → EndSpace) =
      fun y ↦ ContinuousLinearMap.id ℝ ℝ^3+fderiv ℝ (A t).field (L y) := funext (heq t)
  rw [he]
  exact source_deformation_bound (A t).toLp (A t).translation_contDiff (A t).field (A t).smooth
    (A t).toLp_ae K hK (hb t) L hL n x

end Euler.PacketParentLabelBounds

namespace Euler.PacketParentLabelBudgets

open Set ContinuousLinearMap EulerSmoothLimit EulerLpTranslation Euler.PacketCofactor
  Euler.PacketPiola Euler.PacketParentLabelBounds
open scoped ContDiff BoundedContinuousFunction

/-- The normal, pressure and corrector budget from the parent displacement and velocity in physical
labels. -/
@[expose] def normalBudget {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (D : Euler.TransversePacketProvider.Data U) (q : ℕ)
    (A V : Icc (0 : ℝ) D.T → SmoothL2Field ℝ^3)
    (ℓ K : ℝ) (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (hK : 0 ≤ K)
    (hA : ∀ t, HasLabelBound K (A t)) (hV : ∀ t, HasLabelBound K (V t))
    (hF : ∀ t x, D.F.field t x = ContinuousLinearMap.id ℝ ℝ^3 + fderiv ℝ (A t).field (ℓ • x))
    (hF₁ : ∀ t x, D.F₁.field t x = fderiv ℝ (V t).field (ℓ • x))
    (hdet : ∀ t x, (operatorMatrix (D.F.field t x)).det = 1) :
    Euler.TransversePacketJoin.NormalBudget D q
      (Euler.PacketParentNormalBudget.radius (coefficientRadius K) (frameAmplitude K)
        (gradientAmplitude K)) :=
  Euler.PacketParentNormalBudget.sourceNormalBudget D (coefficientRadius K) (frameAmplitude K)
      (gradientAmplitude K)
    (coefficientRadius_nonneg K) (frameAmplitude_nonneg K) (gradientAmplitude_nonneg K) hdet
    (coefficient_deformation_bound D.F A (ℓ • ContinuousLinearMap.id ℝ ℝ^3)
      (labelScaling_norm_le ℓ hℓ hℓ1) hF K hK hA)
    (coefficient_gradient_bound D.F₁ V (ℓ • ContinuousLinearMap.id ℝ ℝ^3)
      (labelScaling_norm_le ℓ hℓ hℓ1) hF₁ K hK hV) q

/-- The mean variational inverse budget from the parent displacement and velocity of (3.15),
`det F = 1`, and the inverse time length. The acceleration of (3.15) is not used. -/
@[expose] def meanBudget (D : Euler.MeanPacketProvider.Data) (q : ℕ)
    (A V : Icc (0 : ℝ) D.T → SmoothL2Field ℝ^3)
    (Ti K : ℝ) (hT : D.T ≤ 1) (hTi : D.T⁻¹ ≤ Ti) (hK : 0 ≤ K)
    (hA : ∀ t, HasLabelBound K (A t)) (hV : ∀ t, HasLabelBound K (V t))
    (hF : ∀ t x, D.F.field t x = ContinuousLinearMap.id ℝ ℝ^3 + fderiv ℝ (A t).field (D.ℓ • x))
    (hF₁ : ∀ t x, D.F₁.field t x = fderiv ℝ (V t).field (D.ℓ • x))
    (hdet : ∀ t x, (operatorMatrix (D.F.field t x)).det = 1) :
    Euler.MeanPacketProvider.Budget D q
      (Euler.PacketParentMeanBudget.radius q D.T Ti (coefficientRadius K)
        (frameAmplitude K) (gradientAmplitude K) D.L) :=
  Euler.PacketParentMeanBudget.sourceMeanBudget D q Ti (coefficientRadius K)
    (frameAmplitude K) (gradientAmplitude K)
    hT hTi (coefficientRadius_lower K) (frameAmplitude_nonneg K) (gradientAmplitude_nonneg K)
    hdet
    (coefficient_deformation_bound D.F A (D.ℓ • ContinuousLinearMap.id ℝ ℝ^3)
      (labelScaling_norm_le D.ℓ D.ℓ_pos.le D.ℓ_le_one) hF K hK hA)
    (coefficient_gradient_bound D.F₁ V (D.ℓ • ContinuousLinearMap.id ℝ ℝ^3)
      (labelScaling_norm_le D.ℓ D.ℓ_pos.le D.ℓ_le_one) hF₁ K hK hV)

end Euler.PacketParentLabelBudgets
