/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Parameters.PolynomialCostMajorant

public import Euler.Construction.Parent.Budgets.Packet.History.Polynomial
public import Euler.Construction.Stage.Geometry.LowBounds
import Euler.Construction.Stage.Geometry.Forward.LowBounds
import Euler.Construction.Stage.Geometry.ProfileEnvelope

/-!
# The bad size ratio is polynomial

The early-time size ratio of a packet splits into a good part and a history part. The good part has
the absolute prefactor `earlyPrefactor = 8232 e⁹`, the constant of `earlyRatio`. The history part is
the history size cost divided by the ray scale, and `historySizeRatio_envelope` bounds it by an
explicit `envelope` in the label bound `K`, the reciprocal history time `Ti`, the reciprocal shear
and the constants `CM`, `CH`. That envelope is dominated by `constant * (1 + K + Ti + ...)^degree`
for a fixed polynomial. The combined bound is the relative size estimate (4.12) in Claim 3 of
Proposition 4.1, with the polynomial prefactor playing the role of `K_h^c Θ^c ε^(-c)`.

## Main definitions

* `Euler.ParentBadRatio.envelope`, `Euler.ParentBadRatio.polynomial`: the history size envelope and
  the one-variable polynomial that dominates it.
* `Euler.ParentBadRatio.badConstant`: the constant of the combined bound.

## Main results

* `Euler.ParentPacketFrames.LabelData.historySizeRatio_envelope`: the history size cost over the
  ray scale is at most the envelope.
* `Euler.ParentPacketFrames.LabelData.badRatio_polynomial`:
  `badRatio ≤ badConstant (1 + K + Ti + shear⁻¹ + CM + CH)^degree H⁵ exp(-1/(4σ))`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 4.1: Proposition 4.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2 to 6.
-/

public section

noncomputable section

namespace Euler.TransverseHistoryBounds

open Euler.TimeH1GeneratorBounds Euler.TransverseEndpointBounds Euler.TransverseGeneratorDifference
  Euler.TransverseEndpointDifference

/-- The history cost is at most the history difference cost when all its arguments are
nonnegative. -/
private theorem historyCost_le_differenceCost (T c q q1 d a r x y z : ℝ)
    (hT : 0 ≤ T) (hc : 0 ≤ c) (hq : 0 ≤ q) (hq1 : 0 ≤ q1)
    (hd : 0 ≤ d) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hx : q ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    historyCost T c q q1 d a r ≤ historyDifferenceCost T c q q1 d a r x y z := by
  have hx0 := hq.trans hx
  have ht : 0 ≤ traceCost T (2*c⁻¹*q*q1) := by unfold traceCost; positivity
  have hs : 0 ≤ slopeCost T d a r := by unfold slopeCost affineCost; positivity
  have hg : 0 ≤ generatorDifferenceCost c q q1 x y := by unfold generatorDifferenceCost; positivity
  have hsd : 0 ≤ slopeDifferenceCost T d a r (T*y+x) (T^2*z) := by
    unfold slopeDifferenceCost endpointDifferenceCost affineCost
    positivity
  unfold historyCost historyDifferenceCost
  apply le_trans _ (le_add_of_nonneg_right (by positivity))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx ht) hs

end Euler.TransverseHistoryBounds

namespace Euler.ParentPacketFrames.LabelData

open Set Euler.PacketParentLabelBounds Euler.TimeIntervalRestriction Euler.TransversePacketProvider
  Euler.PacketActivationHistory Euler.TransverseHistoryBounds Euler.ParentHistoryCost

variable {G : Parent} (L : LabelData G)
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (m : ℝ^3) (hm : ‖m‖ = 1) (R : U ≃ₗᵢ[ℝ] Euler.TransverseFrameCoordinates.referencePlane m)
  (S : Set ℝ^3) (hS : IsCompact S) (H : LowBounds G)
  (τ : ℝ) (hτ : 0 < τ) (hτT : τ < G.T)

omit [CompleteSpace U] in
/-- The label size cost of the initial history is at most its scaled difference cost. -/
private theorem initial_history_size_le_difference :
    historyLabelSizeCost (G.historyOn H m hm R S hS τ hτ hτT) ≤
      L.initialHistoryDifferenceScaleCost m hm R S hS H τ hτ hτT := by
  let D := (G.transverseData m hm R S hS).initial τ hτ hτT.le
  have hF : ∀ t x, ‖D.F.field t x‖ ≤ frameAmplitude L.K := by
    intro t x
    change ‖G.frame.field (initialInclusion G.T τ hτT.le t) x‖ ≤ frameAmplitude L.K
    exact L.frame_norm_bound (initialInclusion G.T τ hτT.le t) x
  have hq := D.frame_norm_le (frameAmplitude L.K) (frameAmplitude_nonneg L.K) hF
  have hR : 1 ≤ coefficientRadius L.K :=
    (by norm_num : (1 : ℝ) ≤ 1024).trans (le_max_left _ _)
  have hx : ‖D.frame.field‖ ≤ L.frameDifferenceCost := by
    apply hq.trans
    unfold frameDifferenceCost
    nlinarith only [mul_le_mul_of_nonneg_left hR (frameAmplitude_nonneg L.K)]
  apply historyCost_le_differenceCost τ D.frameLower _ _ _ _ _ _ _ _ hτ.le D.frameLower_pos.le
    (norm_nonneg _) (norm_nonneg _) (add_nonneg (mul_nonneg hτ.le (norm_nonneg _)) (norm_nonneg _))
    (by positivity)
    (historyTransportCost_nonneg (D := D)) hx
  · unfold firstDifferenceCost
    positivity [gradientAmplitude_nonneg L.K,coefficientRadius_nonneg L.K]
  · unfold strainDifferenceCost
    positivity [gradientAmplitude_nonneg L.K,coefficientRadius_nonneg L.K]

omit [CompleteSpace U] in
/-- The label size cost of the initial history is at most
`labelHistoryConstant (1 + K + Ti)^labelHistoryPower`. -/
private theorem initial_history_size_polynomial (Ti : ℝ) (hτ1 : τ ≤ 1) (hTi : τ⁻¹ ≤ Ti) :
    historyLabelSizeCost (G.historyOn H m hm R S hS τ hτ hτT) ≤
      labelHistoryConstant*(1+L.K+Ti)^labelHistoryPower :=
  (L.initial_history_size_le_difference m hm R S hS H τ hτ hτT).trans
    ((L.initialHistoryDifferenceScaleCost_bound m hm R S hS H τ hτ hτT Ti hτ1 hTi).trans
      (labelHistoryEnvelope_power L.K Ti (zero_le_one.trans L.K_one)
          ((inv_pos.mpr hτ).le.trans hTi)))

end Euler.ParentPacketFrames.LabelData

namespace Euler.ParentBadRatio

open Euler.PacketParentLabelBounds Euler.ParentHistoryCost Euler.PolynomialCost
  Euler.PacketGeometryLowBounds
  Euler.PacketMovingFrame

/-- The history size ratio formula `8 (5 + 64 CM² + 2 CH) (1 + 3F²)² (1 + F) Hist Hi`. -/
def formula (F Hist Hi CM CH : ℝ) : ℝ :=
  8*(5+64*CM^2+2*CH)*(1+3*F^2)^2*(1+F)*Hist*Hi

/-- The history size ratio formula at the frame amplitude of `K` and the label history bound. -/
def envelope (K Ti Hi CM CH : ℝ) : ℝ :=
  formula (frameAmplitude K) (labelHistoryConstant*(1+K+Ti)^labelHistoryPower) Hi CM CH

/-- The one-variable polynomial obtained by setting every argument of `formula` to `X`. -/
@[expose] def polynomial : Polynomial ℝ :=
  let X : Polynomial ℝ := Polynomial.X
  let F := 1+Polynomial.C embeddingCost*X^2
  8*(5+64*X^2+2*X)*(1+3*F^2)^2*(1+F)*(Polynomial.C labelHistoryConstant*X^labelHistoryPower)*X

/-- The coefficient cost of the bad-ratio polynomial. -/
def constant : ℝ := coefficientCost polynomial
/-- The degree of the bad-ratio polynomial. -/
@[expose] def degree : ℕ := polynomial.natDegree

/-- The bad-ratio constant is positive. -/
theorem constant_pos : 0 < constant := coefficientCost_pos _

/-- The bad-ratio polynomial evaluates to `formula` with every argument equal to `X`. -/
theorem polynomial_eval (X : ℝ) :
    polynomial.eval X=formula (frameAmplitude X)
    (labelHistoryConstant*X^labelHistoryPower) X X X := by
  simp only [polynomial, formula, frameAmplitude, gradientAmplitude, Polynomial.eval_add,
    Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_C,
        Polynomial.eval_X]

/-- The envelope is at most `constant (1 + K + Ti + Hi + CM + CH)^degree`. -/
private theorem envelope_power (K Ti Hi CM CH : ℝ) (hK : 0 ≤ K) (hTi : 0 ≤ Ti)
    (hHi : 0 ≤ Hi) (hCM : 0 ≤ CM) (hCH : 0 ≤ CH) :
    envelope K Ti Hi CM CH ≤ constant*(1+K+Ti+Hi+CM+CH)^degree := by
  let X := 1+K+Ti+Hi+CM+CH
  have hX : 1 ≤ X := by dsimp [X]; linarith
  have hKX : K ≤ X := by dsimp [X]; linarith
  have hbase : 1+K+Ti ≤ X := by dsimp [X]; linarith
  have hHiX : Hi ≤ X := by dsimp [X]; linarith
  have hCMX : CM ≤ X := by dsimp [X]; linarith
  have hCHX : CH ≤ X := by dsimp [X]; linarith
  have hemb := embeddingCost_nonneg
  have hhistory := labelHistoryConstant_pos
  have hF : frameAmplitude K ≤ frameAmplitude X := by
    unfold frameAmplitude gradientAmplitude
    gcongr
  have hf0 := frameAmplitude_nonneg K
  have hHist : labelHistoryConstant*(1+K+Ti)^labelHistoryPower ≤
      labelHistoryConstant*X^labelHistoryPower := by gcongr
  have hpoly : envelope K Ti Hi CM CH ≤ polynomial.eval X := by
    rw [polynomial_eval]
    unfold envelope formula
    gcongr
    all_goals positivity [frameAmplitude_nonneg X]
  exact hpoly.trans ((le_abs_self _).trans (eval_bound polynomial X hX))


/-- The constant `cutoffBound (earlyPrefactor + 4 constant)` of the bad-ratio bound. -/
def badConstant : ℝ := cutoffBound*(earlyPrefactor+4*constant)

/-- The bad-ratio constant is positive. -/
theorem badConstant_pos : 0 < badConstant := by
  unfold badConstant earlyPrefactor
  positivity [cutoffBound_pos,constant_pos]

/-- For `X, Θ ≥ 1` the combined prefactor is at most `badConstant X^degree Θ⁵`. -/
theorem prefactor_bound (X Θ : ℝ) (hX : 1 ≤ X) (hΘ : 1 ≤ Θ) :
    cutoffBound*(earlyPrefactor*Θ^5+4*Θ*(constant*X^degree)) ≤ badConstant*X^degree*Θ^5 := by
  have hp : 1 ≤ X^degree := one_le_pow₀ hX
  have hθ : Θ ≤ Θ^5 := by simpa only [pow_one] using pow_le_pow_right₀ hΘ (by decide : 1 ≤ 5)
  have hfirst : earlyPrefactor*Θ^5 ≤ earlyPrefactor*(X^degree*Θ^5) := by
    calc
      _ = earlyPrefactor*(1*Θ^5) := by ring
      _ ≤ _ := by unfold earlyPrefactor; gcongr
  have hsecond : 4*Θ*(constant*X^degree) ≤ 4*constant*(X^degree*Θ^5) := by
    calc
      _ ≤ 4*Θ^5*(constant*X^degree) := by gcongr; positivity [constant_pos]
      _ = _ := by ring
  calc
    _ ≤ cutoffBound*(earlyPrefactor*(X^degree*Θ^5)+4*constant*(X^degree*Θ^5)) :=
      mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) cutoffBound_pos.le
    _ = _ := by unfold badConstant; ring

end Euler.ParentBadRatio

namespace Euler.ParentPacketFrames.LabelData

open Set Euler.PacketParentLabelBounds Euler.ParentHistoryCost Euler.PacketActivationHistory
  Euler.PacketSourceGeometry Euler.ParentBadRatio Euler.PacketMovingFrame

variable {G : Parent} (L : LabelData G)
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (m : ℝ^3) (hm : ‖m‖ = 1) (R : U ≃ₗᵢ[ℝ] Euler.TransverseFrameCoordinates.referencePlane m)
  (S : Set ℝ^3) (hS : IsCompact S) (H : LowBounds G)
  (τ : ℝ) (hτ : 0 < τ) (hτT : τ < G.T)
  (P : ParentFrame (G.transverseData m hm R S hS) τ)
  (A : Guards hτ hτT P (G.historyOn H m hm R S hS τ hτ hτT))
  (Ti : ℝ) (hτ1 : τ ≤ 1) (hTi : τ⁻¹ ≤ Ti)

include hτ1 hTi

/-- The history size cost over the ray scale is at most the envelope. -/
private theorem historySizeRatio_envelope :
    A.historySizeCost/(P.rayScale hτ hτT) ≤ envelope L.K Ti P.shear⁻¹ A.CM A.CH := by
  let D := G.transverseData m hm R S hS
  let B := G.historyOn H m hm R S hS τ hτ hτT
  have hF : ∀ t x, ‖D.F.field t x‖ ≤ frameAmplitude L.K := by
    intro t x
    change ‖G.frame.field t x‖ ≤ frameAmplitude L.K
    exact L.frame_norm_bound t x
  have hf0 := frameAmplitude_nonneg L.K
  have hInv0 := D.inverseBound_pos.le
  have hInv := D.inverseBound_le_of_frame (frameAmplitude L.K) G.frame_det hF
  have hRay := (P.rayScale_inv_le_frameBound hτ hτT).trans
    (D.frameBound_le_of_frame (frameAmplitude L.K) hf0 hF)
  have hRay0 := (inv_pos.mpr (Guards.rayScale_pos hτ hτT P)).le
  have hHi := (inv_pos.mpr A.shear_pos).le
  have hHist := L.initial_history_size_polynomial m hm R S hS H τ hτ hτT Ti hτ1 hTi
  have hHist0 : 0 ≤ historyLabelSizeCost B :=
      (norm_nonneg (B.coefficients.labelVelocity 0)).trans (labelVelocity_norm B 0)
  have hEq : A.historySizeCost/(P.rayScale hτ hτT) =
      8*(5+64*A.CM^2+2*A.CH)*D.inverseBound^2*(P.rayScale hτ hτT)⁻¹*
        historyLabelSizeCost B*P.shear⁻¹ := by
    unfold Guards.historySizeCost ParentFrame.terminalBound
        Euler.TransverseActivationSelection.activationConstant
    simp only [div_eq_mul_inv]
    ring
  rw [hEq]
  unfold envelope formula
  gcongr
  all_goals positivity [A.CH_nonneg]

/-- The history size cost over the ray scale is at most
`constant (1 + K + Ti + shear⁻¹ + CM + CH)^degree`. -/
private theorem historySizeRatio_polynomial :
    A.historySizeCost/(P.rayScale hτ hτT) ≤
      constant*(1+L.K+Ti+P.shear⁻¹+A.CM+A.CH)^degree :=
  (L.historySizeRatio_envelope m hm R S hS H τ hτ hτT P A Ti hτ1 hTi).trans
    (envelope_power L.K Ti P.shear⁻¹ A.CM A.CH (zero_le_one.trans L.K_one)
      ((inv_pos.mpr hτ).le.trans hTi) (inv_pos.mpr A.shear_pos).le A.CM_nonneg A.CH_nonneg)

/-- The bad ratio is at most
`badConstant (1 + K + Ti + shear⁻¹ + CM + CH)^degree H⁵ exp(-1/(4σ))`. -/
theorem badRatio_polynomial :
    A.badRatio ≤ badConstant*(1+L.K+Ti+P.shear⁻¹+A.CM+A.CH)^degree*
      P.horizon^5*Real.exp (-(1/(4*P.sigma))) := by
  have hX : 1 ≤ 1+L.K+Ti+P.shear⁻¹+A.CM+A.CH := by
    have ht := (inv_pos.mpr hτ).le.trans hTi
    have hi := (inv_pos.mpr A.shear_pos).le
    nlinarith only [L.K_one,ht,hi,A.CM_nonneg,A.CH_nonneg]
  have hh := L.historySizeRatio_polynomial m hm R S hS H τ hτ hτT P A Ti hτ1 hTi
  rw [A.badRatio_formula]
  calc
    _ = Euler.PacketGeometryLowBounds.cutoffBound*(earlyPrefactor*P.horizon^5+
        4*P.horizon*(A.historySizeCost/(P.rayScale hτ hτT)))*Real.exp (-(1/(4*P.sigma))) := by ring
    _ ≤ Euler.PacketGeometryLowBounds.cutoffBound*(earlyPrefactor*P.horizon^5+
        4*P.horizon*(constant*(1+L.K+Ti+P.shear⁻¹+A.CM+A.CH)^degree))*Real.exp
            (-(1/(4*P.sigma))) := by
      gcongr
      · exact Euler.PacketGeometryLowBounds.cutoffBound_pos.le
      · positivity [A.horizon_lower]
    _ ≤ _ :=
        mul_le_mul_of_nonneg_right (prefactor_bound _ P.horizon hX A.horizon_lower)
            (Real.exp_pos _).le

end Euler.ParentPacketFrames.LabelData
