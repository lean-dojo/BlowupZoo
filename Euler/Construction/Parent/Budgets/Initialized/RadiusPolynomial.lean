/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Parameters.PolynomialCostMajorant

public import Euler.Packets.Correction.Primitive.Bounds
public import Euler.Packets.Source.Scales.Bounds.RadiusPolynomial
public import Euler.Packets.Parent.Data.JoinedInput
public import Euler.Packets.Source.Coefficients.Budget

/-!
# The initialized radius as a polynomial in the parent size

Every cost of the initialized packet is bounded by a fixed polynomial in one parameter size. This
is the packet smallness step of §5.5 of the paper, where the packet constant `P` is a fixed
multiple of the scalar inputs of the stage. The first namespace composes the coefficient leaf
envelope with the primitive envelope of the correction budget. `Euler.ParentInitializedRadius` then
builds `inputEnvelope X`, which dominates the leaves, the parent envelope and the physical cost for
`K ≤ X`, and composes it with the source radius envelope. `parameterSize` is the sum
`1 + K + Ti + TiTotal + Cp + B + δ⁻¹ + N` of all scalar inputs, which dominates each of them. The
boundary coefficient `H.L` stays an explicit input bounded by `X`.

## Main definitions

* `Euler.ParentCorrectionCost.parentEnvelope`, `Euler.ParentCorrectionCost.parentPolynomial`: the
  envelope of the correction costs and a polynomial that evaluates to it.
* `Euler.ParentInitializedRadius.inputEnvelope`, `Euler.ParentInitializedRadius.sourceEnvelope`: the
  envelopes in the single size `X`.
* `Euler.ParentInitializedRadius.parameterSize`: the sum of all scalar inputs.

## Main results

* `Euler.ParentCorrectionCost.parentEnvelope_power`: the parent envelope is below a constant times
  a power of `K`.
* `Euler.ParentInitializedRadius.inputEnvelope_bounds`: the input envelope dominates every leaf.
* `Euler.ParentPacketFrames.LabelData.joined_radius_primitives`: if `X` dominates all scalar inputs,
  the radius primitives of the joined packet hold with envelope
  `sourceRadiusEnvelope (inputEnvelope X)`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 15.2 to 15.5.
-/

public section

noncomputable section

namespace Euler.ParentCorrectionCost

open Euler.ParentCoefficientPolynomial Euler.PacketCorrectionPrimitive Euler.PolynomialCost

variable (P : ℝ) [Fact (0 < P)]

/-- The envelope `1 + leafEnvelope K + primitiveEnvelope P (leafEnvelope K)` of the correction
costs. -/
def parentEnvelope (K : ℝ) : ℝ :=
  1+leafEnvelope K+primitiveEnvelope P (leafEnvelope K)

/-- The polynomial that evaluates to `parentEnvelope P`. -/
def parentPolynomial : Polynomial ℝ :=
  1+leafPolynomial+(primitivePolynomial P).comp leafPolynomial

/-- The coefficient cost of `parentPolynomial P`. -/
def parentConstant : ℝ := coefficientCost (parentPolynomial P)
/-- The degree of `parentPolynomial P`. -/
def parentPower : ℕ := (parentPolynomial P).natDegree

/-- The parent constant is positive. -/
private theorem parentConstant_pos : 0 < parentConstant P := coefficientCost_pos _

/-- `parentPolynomial P` evaluates to `parentEnvelope P`. -/
private theorem parentPolynomial_eval (K : ℝ) : (parentPolynomial P).eval K=parentEnvelope P K := by
  simp only [parentPolynomial,parentEnvelope,Polynomial.eval_add,Polynomial.eval_one,
    Polynomial.eval_comp,leafPolynomial_eval,primitivePolynomial_eval]

/-- For `K ≥ 1`, `parentEnvelope P K ≤ parentConstant P * K^parentPower P`. -/
private theorem parentEnvelope_power (K : ℝ) (hK : 1 ≤ K) :
    parentEnvelope P K ≤ parentConstant P*K^parentPower P := by
  rw [← parentPolynomial_eval]
  exact (le_abs_self _).trans (eval_bound (parentPolynomial P) K hK)

/-- The parent envelope is at least one and dominates the leaf and primitive envelopes. -/
private theorem parentEnvelope_bounds (K : ℝ) (hK : 0 ≤ K) :
    1 ≤ parentEnvelope P K ∧ leafEnvelope K ≤ parentEnvelope P K ∧
    primitiveEnvelope P (leafEnvelope K) ≤ parentEnvelope P K := by
  have hl := (leaf_bounds K hK).1
  have hp := (primitive_components P (leafEnvelope K) (zero_le_one.trans hl)).1
  unfold parentEnvelope
  exact ⟨by linarith,by linarith,by linarith⟩

end Euler.ParentCorrectionCost

namespace Euler.PacketCylinderField.CoefficientBudget

open Euler.ParentCorrectionCost Euler.ParentCoefficientPolynomial

variable {P T : ℝ} [Fact (0 < P)] {O : Euler.PacketProfileRecursion.Operators}
  {C : CoefficientData P T O} (B : CoefficientBudget C)

/-- A coefficient budget whose radius and amplitude are below the leaf envelope has multiplier
and term costs below the parent envelope. -/
theorem parent_primitive_bound (K : ℝ) (hK : 0 ≤ K)
    (hR : B.Rc ≤ leafEnvelope K) (hC : B.amplitude ≤ leafEnvelope K) :
    B.multiplierCost ≤ parentEnvelope P K ∧ B.termCost ≤ parentEnvelope P K := by
  have h := B.primitive_bound (leafEnvelope K) (zero_le_one.trans (leaf_bounds K hK).1) hR hC
  have he := (parentEnvelope_bounds P K hK).2.2
  exact ⟨h.1.trans he,h.2.trans he⟩

end Euler.PacketCylinderField.CoefficientBudget

namespace Euler.ParentInitializedRadius

open Euler.PacketRadiusPolynomial Euler.PacketSourceRadius Euler.ParentCorrectionCost
  Euler.ParentCoefficientPolynomial Euler.PolynomialCost Euler.PacketParentPhysicalBudgets
      Euler.PacketTerminalDatum

/-- The envelope `1 + X + a + 3 a³ X` with `a = parentConstant * X^parentPower`. -/
def inputEnvelope (X : ℝ) : ℝ :=
  let a := parentConstant period*X^parentPower period
  1+X+a+3*a^3*X

/-- The polynomial that evaluates to `inputEnvelope`. -/
def inputPolynomial : Polynomial ℝ :=
  let X : Polynomial ℝ := Polynomial.X
  let a := Polynomial.C (parentConstant period)*X^parentPower period
  1+X+a+3*a^3*X

/-- `inputPolynomial` evaluates to `inputEnvelope`. -/
private theorem inputPolynomial_eval (X : ℝ) : inputPolynomial.eval X=inputEnvelope X := by
  simp only [inputPolynomial,inputEnvelope,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_ofNat]

/-- For `1 ≤ K ≤ X`, the input envelope dominates `1`, `X`, the leaf and parent envelopes, and
the physical cost of every `Cp ∈ [0, X]`. -/
theorem inputEnvelope_bounds (K X : ℝ) (hK : 1 ≤ K) (hKX : K ≤ X) :
    1 ≤ inputEnvelope X ∧ X ≤ inputEnvelope X ∧
    leafEnvelope K ≤ inputEnvelope X ∧ parentEnvelope period K ≤ inputEnvelope X ∧
    ∀ Cp : ℝ, 0 ≤ Cp → Cp ≤ X → physicalCost K Cp ≤ inputEnvelope X := by
  have hK0 := zero_le_one.trans hK
  have hX0 := hK0.trans hKX
  let a := parentConstant period*X^parentPower period
  have ha0 : 0 ≤ a := mul_nonneg (parentConstant_pos period).le (pow_nonneg hX0 _)
  have hp : parentEnvelope period K ≤ a :=
    (parentEnvelope_power period K hK).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK0 hKX _) (parentConstant_pos period).le)
  have hl : leafEnvelope K ≤ a := (parentEnvelope_bounds period K hK0).2.1.trans hp
  have hf : Euler.PacketParentLabelBounds.frameAmplitude K ≤ a :=
      (leaf_bounds K hK0).2.2.2.1.trans hl
  have ha : a ≤ inputEnvelope X := by
    change a ≤ 1+X+a+3*a^3*X
    nlinarith only [hX0,mul_nonneg (pow_nonneg ha0 3) hX0]
  refine ⟨?_,?_,hl.trans ha,hp.trans ha,?_⟩
  · change 1 ≤ 1+X+a+3*a^3*X
    nlinarith only [hX0,ha0,mul_nonneg (pow_nonneg ha0 3) hX0]
  · change X ≤ 1+X+a+3*a^3*X
    nlinarith only [ha0,mul_nonneg (pow_nonneg ha0 3) hX0]
  · intro Cp hCp hCpX
    have hprod : physicalCost K Cp ≤ 3*a^3*X := by
      unfold physicalCost
      gcongr
      exact Euler.PacketParentLabelBounds.frameAmplitude_nonneg K
    apply hprod.trans
    change 3*a^3*X ≤ 1+X+a+3*a^3*X
    linarith only [hX0,ha0]

/-- The source radius envelope of the input envelope. -/
@[expose] def sourceEnvelope (X : ℝ) : ℝ := sourceRadiusEnvelope (inputEnvelope X)

/-- The polynomial that evaluates to `sourceEnvelope`. -/
@[expose] def sourcePolynomial : Polynomial ℝ := sourceRadiusPolynomial.comp inputPolynomial

/-- `sourcePolynomial` evaluates to `sourceEnvelope`. -/
theorem sourcePolynomial_eval (X : ℝ) : sourcePolynomial.eval X=sourceEnvelope X := by
  simp only [sourcePolynomial,sourceEnvelope,Polynomial.eval_comp,
    sourceRadiusPolynomial_eval,inputPolynomial_eval]

/-- The parameter size `1 + K + Ti + TiTotal + Cp + B + δ⁻¹ + N`. -/
@[expose] def parameterSize (K Ti TiTotal Cp B δ N : ℝ) : ℝ := 1+K+Ti+TiTotal+Cp+B+δ⁻¹+N

/-- The parameter size dominates `1` and each of its nonnegative summands. -/
theorem parameterSize_bounds (K Ti TiTotal Cp B δ N : ℝ)
    (hK : 0 ≤ K) (hTi : 0 ≤ Ti) (hTiTotal : 0 ≤ TiTotal) (hCp : 0 ≤ Cp)
    (hB : 0 ≤ B) (hδ : 0 < δ) (hN : 0 ≤ N) :
    1 ≤ parameterSize K Ti TiTotal Cp B δ N ∧ K ≤ parameterSize K Ti TiTotal Cp B δ N ∧
    Ti ≤ parameterSize K Ti TiTotal Cp B δ N ∧ TiTotal ≤ parameterSize K Ti TiTotal Cp B δ N ∧
    Cp ≤ parameterSize K Ti TiTotal Cp B δ N ∧ B ≤ parameterSize K Ti TiTotal Cp B δ N ∧
    δ⁻¹ ≤ parameterSize K Ti TiTotal Cp B δ N ∧ N ≤ parameterSize K Ti TiTotal Cp B δ N := by
  have hi := (inv_pos.mpr hδ).le
  unfold parameterSize
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,
    by linarith⟩

end Euler.ParentInitializedRadius

namespace Euler.ParentPacketFrames.LabelData

open Set Euler.Gevrey EulerMeanHarmonic Euler.PacketParentLabelBounds
  Euler.ParentCoefficientPolynomial Euler.ParentCorrectionCost Euler.PacketSourceRadius
  Euler.ParentInitializedRadius Euler.PacketRadiusPolynomial Euler.PacketTerminalDatum
  Euler.PacketCylinderField Euler.PacketSourcePropagator Euler.TransversePacketProvider
  Euler.TimeIntervalRestriction

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {G : Parent} (L : LabelData G) (H : LowBounds G)
  (m : ℝ^3) (hm : ‖m‖ = 1) (R : U ≃ₗᵢ[ℝ] Euler.TransverseFrameCoordinates.referencePlane m)
  (S : Set ℝ^3) (hS : IsCompact S) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < G.T)
  (Ti Cp : ℝ) (hτ1 : τ ≤ 1) (hTi : τ⁻¹ ≤ Ti) (hCp : 0 ≤ Cp)
  (g : C(Icc (0 : ℝ) (G.T - τ), ℝ)) (hg : ∀ t, 0 < g t)
  (hg0 : g ⟨0, le_rfl, (sub_pos.mpr hτT).le⟩ = 1)
  (Ω : Set ℝ^3) (hΩ : MeasurableSet Ω) (hΩo : IsOpen Ω)
  (hsub : S ⊆ Ω) (hΩball : ∀ x ∈ Ω, ‖x‖ ≤ (1 / 2 : ℝ))
  (hphysical : PhysicalGrowth ((G.transverseData m hm R S hS).tail τ hτ.le hτT)
    Euler.PacketParentPhysicalBudgets.halfBall g Cp)
  (TiTotal : ℝ) (hT1 : G.T ≤ 1) (hTiTotal : G.T⁻¹ ≤ TiTotal)

local notation "J" => L.joinedInputs H m hm R S hS τ hτ hτT Ti Cp hτ1 hTi hCp
  g hg hg0 Ω hΩ hΩo hsub hΩball hphysical TiTotal hT1 hTiTotal
local notation "BC" => sourceCoefficientBudget (G.meanData H)
  (Solver.joined (P := period) τ hτ hτT (G.historyOn H m hm R S hS τ hτ hτT)) rfl
    (JoinedInputs.normal J)

/-- If `X` dominates all scalar inputs, the radius primitives of the joined packet hold with
envelope `sourceRadiusEnvelope (inputEnvelope X)`. -/
theorem joined_radius_primitives (δ : ℝ) (ξ : U) (X : ℝ)
    (hKX : L.K ≤ X) (hTiX : Ti ≤ X) (hTiTotalX : TiTotal ≤ X)
    (hCpX : Cp ≤ X) (hLX : H.L ≤ X) (hδX : δ⁻¹ ≤ X) (hξX : ‖ξ‖ ≤ X) :
    RadiusPrimitives (J).mean (J).linear (J).normal BC δ ξ
    (sourceRadiusEnvelope (inputEnvelope X)) := by
  let W := inputEnvelope X
  let V := sourceRadiusEnvelope W
  have hK0 := zero_le_one.trans L.K_one
  have hb := inputEnvelope_bounds L.K X L.K_one hKX
  have hW : 1 ≤ W := hb.1
  have hW0 := zero_le_one.trans hW
  have hXV : X ≤ V := hb.2.1.trans (le_sourceRadiusEnvelope W hW0)
  have hWV : W ≤ V := le_sourceRadiusEnvelope W hW0
  have hLV : leafEnvelope L.K ≤ V := hb.2.2.1.trans hWV
  have hPW : Euler.PacketParentPhysicalBudgets.physicalCost L.K Cp ≤ W := hb.2.2.2.2 Cp hCp hCpX
  have hPV := hPW.trans hWV
  obtain ⟨_,hr,hgK,hf,_,hn,hni,hnr,hgram,hri,hi⟩ := leaf_bounds L.K hK0
  have hLW : leafEnvelope L.K ≤ W := hb.2.2.1
  have hTi0 : 0 ≤ Ti := (inv_nonneg.mpr hτ.le).trans hTi
  have hTiTotal0 : 0 ≤ TiTotal := (inv_nonneg.mpr G.T_pos.le).trans hTiTotal
  have hL0 : 0 ≤ H.L := (mul_nonneg boundaryLocalizationC1_nonneg H.Bc_nonneg).trans H.L_lower
  have hjoin : Euler.PacketParentTransverseCosts.radius 6 τ (G.T-τ) Ti
      (coefficientRadius L.K) (frameAmplitude L.K) (gradientAmplitude L.K)
      (Euler.PacketParentPhysicalBudgets.physicalCost L.K Cp) ≤ V :=
    joined_radius_le τ (G.T-τ) Ti (coefficientRadius L.K) (frameAmplitude L.K)
      (gradientAmplitude L.K)
      (Euler.PacketParentPhysicalBudgets.physicalCost L.K Cp) W hW hτ.le hτ1
      (sub_pos.mpr hτT).le (by linarith) hTi0 (hTiX.trans hb.2.1)
      (coefficientRadius_nonneg L.K) (hr.trans hLW) (frameAmplitude_nonneg L.K) (hf.trans hLW)
      (gradientAmplitude_nonneg L.K) (hgK.trans hLW)
      (Euler.PacketParentPhysicalBudgets.physicalCost_nonneg L.K Cp hCp) hPW
      (hi.trans hLW) (hgram.trans hLW) (hri.trans hLW)
  have hmean : Euler.PacketParentMeanBudget.radius 6 G.T TiTotal (coefficientRadius L.K)
      (frameAmplitude L.K) (gradientAmplitude L.K) H.L ≤ V :=
    mean_radius_le G.T TiTotal (coefficientRadius L.K) (frameAmplitude L.K)
      (gradientAmplitude L.K) H.L W hW G.T_pos.le hT1 hTiTotal0
      (hTiTotalX.trans hb.2.1) (coefficientRadius_nonneg L.K) (hr.trans hLW)
      (frameAmplitude_nonneg L.K) (hf.trans hLW) (gradientAmplitude_nonneg L.K) (hgK.trans hLW)
      hL0 (hLX.trans hb.2.1) (hi.trans hLW) (hgram.trans hLW)
  have hJR : (J).linear.R ≤ V := by
    change max _ (max _ _) ≤ V
    exact max_le hjoin (max_le (hnr.trans hLV) hmean)
  have hci : ((G.transverseData m hm R S hS).initial τ hτ hτT.le).frameLower⁻¹ ≤ V := by
    apply (frameLower_inv_le _ L.K hK0 ?_ ?_).trans hLV
    · intro t x
      exact G.frame_det (initialInclusion G.T τ hτT.le t) x
    · intro t x
      have hf0 := (J).linear.frame_bound 0 (initialInclusion G.T τ hτT.le t) x
      have he : (J).linear.C₀=frameAmplitude L.K := rfl
      change ‖(G.transverseData m hm R S hS).F.field (initialInclusion G.T τ hτT.le t) x‖ ≤
          frameAmplitude L.K
      simpa only [norm_iteratedFDeriv_zero,majorant,Nat.zero_add,Nat.factorial_zero,
        Nat.cast_one,pow_zero,mul_one,one_pow,he] using hf0
  have hBC := (BC).parent_primitive_bound L.K hK0 hr hn
  change RadiusPrimitives (J).mean (J).linear (J).normal BC δ ξ V
  exact {
    one := hW.trans hWV
    total_time := hT1
    mean_time := hT1
    history_inverse_time := hTi.trans (hTiX.trans hXV)
    mean_inverse_time := hTiTotal.trans (hTiTotalX.trans hXV)
    history_gram := hci
    original_joined := hJR
    original_mean := hJR
    joined_radius := hr.trans hLV
    joined_frame := hf.trans hLV
    joined_first := hgK.trans hLV
    joined_propagator := hPV
    joined_inverse := hri.trans hLV
    normal_radius := hr.trans hLV
    normal_amplitude := hn.trans hLV
    normal_inverse := hni.trans hLV
    mean_radius := hr.trans hLV
    mean_frame := hf.trans hLV
    mean_first := hgK.trans hLV
    mean_forcing := hW.trans hWV
    coefficient_radius := hr.trans hLV
    coefficient_cost := hBC.2.trans (hb.2.2.2.1.trans hWV)
    delta_inverse := hδX.trans hXV
    terminal := hξX.trans hXV }

end Euler.ParentPacketFrames.LabelData
