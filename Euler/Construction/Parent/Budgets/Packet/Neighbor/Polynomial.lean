/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Parent.Budgets.Packet.History.Polynomial
import Euler.Construction.Stage.Activation.SourceData
public import Euler.Analysis.Parameters.PolynomialCostMajorant

/-!
# A polynomial for the neighbouring-label cost

The neighbouring-label cost of a parent frame combines the coefficient differences, the normal
normalization and the terminal datum of the selected history. It is the variation across the new
packet support in the geometric stability step of §5.5 of the paper. `formula` writes this
combination in eight nonnegative variables, and `envelope` specializes it to the amplitudes of a
label bound `K`. Replacing every variable by one indeterminate gives the fixed real polynomial
`polynomial`, whose coefficient cost and degree are `constant` and `degree`. Monotonicity of
`formula` then bounds the cost by `constant*(1+K+Ti+ε⁻¹+H⁻¹+CM+CH)^degree`. With the activation
scales `1/2 ≤ a` and `1 ≤ H` the reciprocal `ε⁻¹` is at most `2H`, and only the shear remains as a
polynomial variable. The small label scale `ℓ` is kept outside this polynomial.

## Main definitions

* `Euler.ParentNeighborCost.formula`, `Euler.ParentNeighborCost.envelope`: the cost as a function of
  eight variables and at label bound `K`.
* `Euler.ParentNeighborCost.polynomial`: the one-variable polynomial that dominates `formula`.

## Main results

* `Euler.ParentNeighborCost.envelope_power`: the envelope is at most
  `constant*(1+K+Ti+Ei+Hi+CM+CH)^degree`.
* `Euler.PacketSourceGeometry.ParentFrame.epsilon_inv_le_twice_shear`: `ε⁻¹ ≤ 2H` under the
  activation scales.
* `Euler.ParentPacketFrames.LabelData.neighborScaleCost_polynomial`,
  `Euler.ParentPacketFrames.LabelData.neighborScaleCost_low_polynomial`: the neighbouring-label cost
  is below the fixed polynomial.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 15.2 to 15.5.
-/

public section

noncomputable section

namespace Euler.ParentNeighborCost

open Euler.PacketParentLabelBounds Euler.ParentHistoryCost Euler.PolynomialCost
  Euler.TransverseActivationSelection

/-- The neighbouring-label cost as a function of the frame, gradient and radius amplitudes, the
history constant, the reciprocal scales and the low constants. -/
@[expose] def formula (F V R Hist Ei Hi CM CH : ℝ) : ℝ :=
  27*F^2*V*R+27*F^2*R*(1+F)*Ei+
    16*Hist*(5+64*CM^2+2*CH)*(1+3*F^2)*Hi*Ei

/-- `formula` evaluated at the amplitudes of the label bound `K` and the history constant at time
bound `Ti`. -/
@[expose] def envelope (K Ti Ei Hi CM CH : ℝ) : ℝ :=
  formula (frameAmplitude K) (gradientAmplitude K) (coefficientRadius K)
    (labelHistoryConstant*(1+K+Ti)^labelHistoryPower) Ei Hi CM CH

/-- The one-variable polynomial obtained from `formula` by bounding every variable by `X`. -/
@[expose] def polynomial : Polynomial ℝ :=
  let X : Polynomial ℝ := Polynomial.X
  let V := Polynomial.C embeddingCost*X^2
  let F := 1+V
  let R := 1024+4*X
  let Hist := Polynomial.C labelHistoryConstant*X^labelHistoryPower
  27*F^2*V*R+27*F^2*R*(1+F)*X+
    16*Hist*(5+64*X^2+2*X)*(1+3*F^2)*X*X

/-- The coefficient cost of `polynomial`. -/
@[expose] def constant : ℝ := coefficientCost polynomial
/-- The degree of `polynomial`. -/
@[expose] def degree : ℕ := polynomial.natDegree

/-- The polynomial constant is positive. -/
theorem constant_pos : 0 < constant := coefficientCost_pos _

/-- Evaluating `polynomial` at `P` is `formula` with every variable set by `P`. -/
private theorem polynomial_eval (P : ℝ) :
    polynomial.eval P = formula (frameAmplitude P) (gradientAmplitude P) (1024+4*P)
      (labelHistoryConstant*P^labelHistoryPower) P P P P := by
  simp [polynomial,formula,frameAmplitude,gradientAmplitude]

/-- `formula` is monotone in each of its nonnegative variables. -/
private theorem formula_mono {F V R Hist Ei Hi CM CH F' V' R' Hist' Ei' Hi' CM' CH' : ℝ}
    (hF : 0 ≤ F) (hV : 0 ≤ V) (hR : 0 ≤ R) (hHist : 0 ≤ Hist)
    (hEi : 0 ≤ Ei) (hHi : 0 ≤ Hi) (hCM : 0 ≤ CM) (hCH : 0 ≤ CH)
    (hFF : F ≤ F') (hVV : V ≤ V') (hRR : R ≤ R') (hHH : Hist ≤ Hist')
    (hEE : Ei ≤ Ei') (hII : Hi ≤ Hi') (hMM : CM ≤ CM') (hCC : CH ≤ CH') :
    formula F V R Hist Ei Hi CM CH ≤ formula F' V' R' Hist' Ei' Hi' CM' CH' := by
  have hF0 := hF.trans hFF
  have hV0 := hV.trans hVV
  have hR0 := hR.trans hRR
  have hH0 := hHist.trans hHH
  have hI0 := hHi.trans hII
  have hC0 := hCH.trans hCC
  unfold formula
  gcongr

/-- The envelope is at most `constant*(1+K+Ti+Ei+Hi+CM+CH)^degree`. -/
theorem envelope_power (K Ti Ei Hi CM CH : ℝ)
    (hK : 0 ≤ K) (hTi : 0 ≤ Ti) (hEi : 0 ≤ Ei) (hHi : 0 ≤ Hi)
    (hCM : 0 ≤ CM) (hCH : 0 ≤ CH) :
    envelope K Ti Ei Hi CM CH ≤ constant*(1+K+Ti+Ei+Hi+CM+CH)^degree := by
  let P := 1+K+Ti+Ei+Hi+CM+CH
  have hP : 1 ≤ P := by dsimp [P]; linarith
  have hKP : K ≤ P := by dsimp [P]; linarith
  have hbase : 1+K+Ti ≤ P := by dsimp [P]; linarith
  have hEP : Ei ≤ P := by dsimp [P]; linarith
  have hIP : Hi ≤ P := by dsimp [P]; linarith
  have hMP : CM ≤ P := by dsimp [P]; linarith
  have hHP : CH ≤ P := by dsimp [P]; linarith
  have hEmbedding := embeddingCost_nonneg
  have hHistory := labelHistoryConstant_pos
  have hV : gradientAmplitude K ≤ gradientAmplitude P := by
    unfold gradientAmplitude
    gcongr
  have hF : frameAmplitude K ≤ frameAmplitude P := add_le_add (le_refl (1 : ℝ)) hV
  have hR : coefficientRadius K ≤ 1024+4*P := by
    unfold coefficientRadius
    apply max_le <;> linarith
  have hHist : labelHistoryConstant*(1+K+Ti)^labelHistoryPower ≤
      labelHistoryConstant*P^labelHistoryPower := by gcongr
  have he : envelope K Ti Ei Hi CM CH ≤ polynomial.eval P := by
    rw [polynomial_eval]
    exact formula_mono (frameAmplitude_nonneg K) (gradientAmplitude_nonneg K)
      (coefficientRadius_nonneg K) (by positivity) hEi hHi hCM hCH
      hF hV hR hHist hEP hIP hMP hHP
  exact he.trans ((le_abs_self _).trans (eval_bound polynomial P hP))

end Euler.ParentNeighborCost

namespace Euler.PacketSourceGeometry.ParentFrame

open Euler.TransversePacketProvider

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Data U} {τ : ℝ} (P : ParentFrame D τ)

/-- Under the activation scales `1/2 ≤ a` and `1 ≤ H`, the reciprocal `ε⁻¹` is at most `2H`. -/
theorem epsilon_inv_le_twice_shear (ha : 1 / 2 ≤ P.a) (hH : 1 ≤ P.shear) :
    P.epsilon⁻¹ ≤ 2*P.shear := by
  have ha0 : 0 < P.a := by linarith only [ha]
  have hH0 : 0 ≤ P.shear := zero_le_one.trans hH
  rw [epsilon,← Real.sqrt_inv,inv_div]
  calc
    _ ≤ Real.sqrt (2*P.shear) := Real.sqrt_le_sqrt ((div_le_iff₀ ha0).2
      (by nlinarith only [mul_le_mul_of_nonneg_left ha hH0]))
    _ ≤ 2*P.shear := Real.sqrt_le_iff.mpr ⟨by positivity,
      by nlinarith only [hH,sq_nonneg (P.shear-1)]⟩

end Euler.PacketSourceGeometry.ParentFrame

namespace Euler.ParentPacketFrames.LabelData

open Set InnerProductSpace ContinuousLinearMap Euler.PacketParentLabelBounds
  Euler.TransverseFrameCoordinates Euler.TransversePacketProvider Euler.PacketNormalizedPrimary
  Euler.PacketSourceGeometry Euler.PacketMovingFrame Euler.PacketCrossProduct
  Euler.TransverseActivationSelection Euler.ParentHistoryCost Euler.ParentNeighborCost

variable {G : Parent} (L : LabelData G)
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  (m : ℝ^3) (hm : ‖m‖ = 1) (R : U ≃ₗᵢ[ℝ] referencePlane m)
  (S : Set ℝ^3) (hS : IsCompact S) (H : LowBounds G)
  (τ : ℝ) (hτ : 0 < τ) (hτT : τ < G.T)
  (P : ParentFrame (G.transverseData m hm R S hS) τ)
  (Ti CM CH : ℝ) (hτ1 : τ ≤ 1) (hTi : τ⁻¹ ≤ Ti)
  (hCM : 0 ≤ CM) (hCH : 0 ≤ CH) (hshear : 0 < P.shear) (heps : 0 < P.epsilon)

include hτ1 hTi hCH hshear heps in
/-- The neighbouring-label cost of a parent frame is at most its envelope. -/
private theorem neighborScaleCost_envelope :
    L.neighborScaleCost m hm R S hS H τ hτ hτT P CM CH ≤
      envelope L.K Ti P.epsilon⁻¹ P.shear⁻¹ CM CH := by
  let D := G.transverseData m hm R S hS
  have hK : 0 ≤ L.K := zero_le_one.trans L.K_one
  have hTi0 : 0 ≤ Ti := (inv_pos.mpr hτ).le.trans hTi
  have hF : ∀ t x, ‖D.F.field t x‖ ≤ frameAmplitude L.K := by
    intro t x
    change ‖G.frame.field t x‖ ≤ frameAmplitude L.K
    exact L.frame_norm_bound t x
  have hFn := frameAmplitude_nonneg L.K
  have hFnorm := D.frameBound_le_of_frame (frameAmplitude L.K) hFn hF
  have hInv0 := D.inverseBound_pos
  have hInv := D.inverseBound_le_of_frame (frameAmplitude L.K) G.frame_det hF
  have hn : ‖cross (unit (P.m τ)) (unit (P.v τ))‖=1 := by
    exact (frame_orthonormal (unit (P.m τ)) (unit (P.v τ))
      (unit_inner_self (P.ray_nonzero τ ⟨le_rfl,hτT.le⟩))
      (unit_inner_self (P.velocity_nonzero τ ⟨le_rfl,hτT.le⟩))
      (unit_inner_zero (P.tangent τ ⟨le_rfl,hτT.le⟩))).norm_eq_one 2
  have hray : (P.rayScale hτ hτT)⁻¹ ≤ 1+frameAmplitude L.K :=
    ((D.activationRayScale_bounds ⟨τ,hτ.le,hτT.le⟩ _ hn).2.2).trans hFnorm
  have hHistory := (L.initialHistoryDifferenceScaleCost_bound m hm R S hS H τ hτ hτT
    Ti hτ1 hTi).trans (labelHistoryEnvelope_power L.K Ti hK hTi0)
  have hR := coefficientRadius_nonneg L.K
  have hHistConst := labelHistoryConstant_pos
  have heq : L.neighborScaleCost m hm R S hS H τ hτ hτT P CM CH =
      L.strainDifferenceCost+3*L.normalDifferenceCost*(P.rayScale hτ hτT)⁻¹*P.epsilon⁻¹+
      16*(L.initialHistoryDifferenceScaleCost m hm R S hS H τ hτ hτT)*
        (5+64*CM^2+2*CH)*D.inverseBound*P.shear⁻¹*P.epsilon⁻¹ := by
    unfold neighborScaleCost ParentFrame.terminalBound activationConstant
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [heq]
  unfold envelope formula strainDifferenceCost normalDifferenceCost
  calc
    _ ≤ 27*(frameAmplitude L.K)^2*gradientAmplitude L.K*coefficientRadius L.K+
        3*(9*(frameAmplitude L.K)^2*coefficientRadius L.K)*(1+frameAmplitude L.K)*P.epsilon⁻¹+
        16*(labelHistoryConstant*(1+L.K+Ti)^labelHistoryPower)*
          (5+64*CM^2+2*CH)*(1+3*(frameAmplitude L.K)^2)*P.shear⁻¹*P.epsilon⁻¹ := by
      gcongr
    _ = _ := by ring

include hτ1 hTi hCM hCH hshear heps in
/-- The neighbouring-label cost is at most the fixed polynomial in `1+K+Ti+ε⁻¹+H⁻¹+CM+CH`. -/
private theorem neighborScaleCost_polynomial :
    L.neighborScaleCost m hm R S hS H τ hτ hτT P CM CH ≤
      Euler.ParentNeighborCost.constant*
        (1+L.K+Ti+P.epsilon⁻¹+P.shear⁻¹+CM+CH)^Euler.ParentNeighborCost.degree :=
  (L.neighborScaleCost_envelope m hm R S hS H τ hτ hτT P Ti CM CH hτ1 hTi hCH hshear heps).trans
    (envelope_power L.K Ti P.epsilon⁻¹ P.shear⁻¹ CM CH (zero_le_one.trans L.K_one)
      ((inv_pos.mpr hτ).le.trans hTi) (inv_nonneg.mpr heps.le) (inv_nonneg.mpr hshear.le) hCM hCH)

include hτ1 hTi hCM hCH in
/-- Under the activation scales, only the shear itself is needed as a polynomial variable; `CM`
and `CH` stay fixed low constants. -/
theorem neighborScaleCost_low_polynomial (ha : 1 / 2 ≤ P.a) (hH : 1 ≤ P.shear) :
    L.neighborScaleCost m hm R S hS H τ hτ hτT P CM CH ≤
      (Euler.ParentNeighborCost.constant*(2*(1+CM+CH))^Euler.ParentNeighborCost.degree)*
        (1+L.K+Ti+P.shear)^Euler.ParentNeighborCost.degree := by
  have hK : 0 ≤ L.K := zero_le_one.trans L.K_one
  have hTi0 : 0 ≤ Ti := (inv_pos.mpr hτ).le.trans hTi
  have hHp : 0 < P.shear := zero_lt_one.trans_le hH
  have ha0 : 0 < P.a := by linarith only [ha]
  have hEp : 0 < P.epsilon := Real.sqrt_pos.mpr (div_pos ha0 hHp)
  have hEi := P.epsilon_inv_le_twice_shear ha hH
  have hHi : P.shear⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hH
  have hbase : 1 ≤ 1+L.K+Ti+P.shear := by linarith only [hK,hTi0,hH]
  have hab : 1+L.K+Ti+P.epsilon⁻¹+P.shear⁻¹+CM+CH ≤
      2*(1+CM+CH)*(1+L.K+Ti+P.shear) := by nlinarith
  have hC := Euler.ParentNeighborCost.constant_pos
  calc
    _ ≤ Euler.ParentNeighborCost.constant*
        (1+L.K+Ti+P.epsilon⁻¹+P.shear⁻¹+CM+CH)^Euler.ParentNeighborCost.degree :=
      L.neighborScaleCost_polynomial m hm R S hS H τ hτ hτT P Ti CM CH hτ1 hTi hCM hCH hHp hEp
    _ ≤ Euler.ParentNeighborCost.constant*
        (2*(1+CM+CH)*(1+L.K+Ti+P.shear))^Euler.ParentNeighborCost.degree := by gcongr
    _ = _ := by rw [mul_pow]; ring

end Euler.ParentPacketFrames.LabelData
