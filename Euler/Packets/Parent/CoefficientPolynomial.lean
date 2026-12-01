/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Parent.Label.Coefficients
public import Euler.Packets.Parent.NormalBudget
public import Euler.Packets.Parent.TransverseCosts

/-!
# One polynomial for the coefficient leaves

The coefficient budgets of the normal, joined and mean packets have finitely many leaves, each an
explicit function of the parent label bound `K`: the coefficient radius, the gradient and frame
amplitudes, the curvature ceiling, and the amplitudes and inverse radii of the normal and transverse
budgets. One polynomial in `K` bounds all of them, which is the polynomial form of the packet
constant `P` in the packet smallness step of §5.5 of the paper.

## Main definitions

* `leafEnvelope K`: the sum of all leaves plus one.
* `leafPolynomial`: a polynomial with real coefficients that evaluates to `leafEnvelope`.

## Main results

* `leafPolynomial_eval`: `leafPolynomial` evaluates to `leafEnvelope`.
* `leaf_bounds`: the envelope dominates every leaf.
* `frameLower_inv_le`: the reciprocal lower frame bound of transverse data with unit Jacobian is
  also below the envelope.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 15.2 to 15.5.
-/

public section

noncomputable section

namespace Euler.ParentCoefficientPolynomial

open Euler.PacketParentLabelBounds Euler.PacketParentMeanCoercivity

/-- The ceiling `1024 + 4K` of the coefficient radius `max 1024 (4K)`. -/
def radiusCeiling (K : ℝ) : ℝ := 1024+4*K
/-- The curvature ceiling `27 frameAmplitude(K)² gradientAmplitude(K)`. -/
@[expose] def curvatureCeiling (K : ℝ) : ℝ := 27*(frameAmplitude K)^2*gradientAmplitude K
/-- The amplitude of the normal budget at label bound `K`. -/
@[expose] def normalAmplitude (K : ℝ) : ℝ :=
  Euler.PacketParentNormalBudget.amplitude (frameAmplitude K) (gradientAmplitude K)
/-- The inverse radius of the normal budget, computed with the radius ceiling. -/
def normalInverse (K : ℝ) : ℝ :=
  Euler.PacketParentNormalBudget.inverseRadius (radiusCeiling K) (frameAmplitude K)
      (gradientAmplitude K)
/-- The radius of the normal budget, computed with the radius ceiling. -/
def normalRadius (K : ℝ) : ℝ :=
  Euler.PacketParentNormalBudget.radius (radiusCeiling K) (frameAmplitude K) (gradientAmplitude K)
/-- The inverse radius of the transverse costs, computed with the radius ceiling. -/
def transverseInverse (K : ℝ) : ℝ :=
  Euler.PacketParentTransverseCosts.inverseRadius (radiusCeiling K) (frameAmplitude K)
/-- One plus the sum of all coefficient leaves at label bound `K`. -/
def leafEnvelope (K : ℝ) : ℝ :=
  1+radiusCeiling K+gradientAmplitude K+frameAmplitude K+curvatureCeiling K+
    normalAmplitude K+normalInverse K+normalRadius K+
    gramInverseEnvelope (frameAmplitude K)+transverseInverse K+
    inverseEnvelope (frameAmplitude K) (gradientAmplitude K)

/-- The polynomial whose value at `K` is `leafEnvelope K`, written with the same intermediate
terms. -/
@[expose] def leafPolynomial : Polynomial ℝ :=
  let X : Polynomial ℝ := Polynomial.X
  let R := 1024+4*X
  let G := Polynomial.C embeddingCost*X^2
  let F := 1+G
  let H := 27*F^2*G
  let A := 9*F^2+H
  let I := 2*(1+(1+F)^2*(3*A^2+2))*(R+1)
  let N := 16*(R+4*I+1)
  let C := (3*F^2+1)^2
  let J := 2*(1+C*(3*F^2+2))*(R+1)
  let V := 1+(2*C^2*F^2*G+C*G)+C*F
  1+R+G+F+H+A+I+N+C+J+2*V^2

/-- `leafPolynomial` evaluates to `leafEnvelope`. -/
theorem leafPolynomial_eval (K : ℝ) : leafPolynomial.eval K=leafEnvelope K := by
  simp only [leafPolynomial,leafEnvelope,radiusCeiling,gradientAmplitude,frameAmplitude,
    curvatureCeiling,normalAmplitude,normalInverse,normalRadius,transverseInverse,
    Euler.PacketParentNormalBudget.amplitude,Euler.PacketParentNormalBudget.inverseRadius,
    Euler.PacketParentNormalBudget.radius,Euler.PacketParentTransverseCosts.inverseRadius,
    gramInverseEnvelope,inverseEnvelope,transportEnvelope,
    Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat,
    Polynomial.eval_one,Polynomial.eval_X,Polynomial.eval_C]

/-- The coefficient radius is at most the radius ceiling for `K ≥ 0`. -/
private theorem radiusCeiling_le (K : ℝ) (hK : 0 ≤ K) : coefficientRadius K ≤ radiusCeiling K := by
  unfold coefficientRadius radiusCeiling
  exact max_le (by linarith) (by linarith)

/-- For `K ≥ 0` the leaf envelope is at least one and dominates every coefficient leaf. -/
theorem leaf_bounds (K : ℝ) (hK : 0 ≤ K) :
    1 ≤ leafEnvelope K ∧ coefficientRadius K ≤ leafEnvelope K ∧
    gradientAmplitude K ≤ leafEnvelope K ∧ frameAmplitude K ≤ leafEnvelope K ∧
    curvatureCeiling K ≤ leafEnvelope K ∧ normalAmplitude K ≤ leafEnvelope K ∧
    Euler.PacketParentNormalBudget.inverseRadius (coefficientRadius K) (frameAmplitude K)
      (gradientAmplitude K) ≤ leafEnvelope K ∧
    Euler.PacketParentNormalBudget.radius (coefficientRadius K) (frameAmplitude K)
      (gradientAmplitude K) ≤ leafEnvelope K ∧
    gramInverseEnvelope (frameAmplitude K) ≤ leafEnvelope K ∧
    Euler.PacketParentTransverseCosts.inverseRadius (coefficientRadius K) (frameAmplitude K) ≤
      leafEnvelope K ∧
    inverseEnvelope (frameAmplitude K) (gradientAmplitude K) ≤ leafEnvelope K := by
  have hG := gradientAmplitude_nonneg K
  have hF := frameAmplitude_nonneg K
  have hR : 0 ≤ radiusCeiling K := by unfold radiusCeiling; positivity
  have hH : 0 ≤ curvatureCeiling K := by unfold curvatureCeiling; positivity
  have hA : 0 ≤ normalAmplitude K := Euler.PacketParentNormalBudget.amplitude_nonneg _ _ hG
  have hI : 0 ≤ normalInverse K := Euler.PacketParentNormalBudget.inverseRadius_nonneg _ _ _ hR
  have hN : 0 ≤ normalRadius K := Euler.PacketParentNormalBudget.radius_nonneg _ _ _ hR
  have hC : 0 ≤ gramInverseEnvelope (frameAmplitude K) := by unfold gramInverseEnvelope; positivity
  have hJ : 0 ≤ transverseInverse K := Euler.PacketParentTransverseCosts.inverseRadius_nonneg _ _ hR
  have hV := inverseEnvelope_nonneg (frameAmplitude K) (gradientAmplitude K)
  have hr := radiusCeiling_le K hK
  have hi : Euler.PacketParentNormalBudget.inverseRadius (coefficientRadius K)
      (frameAmplitude K) (gradientAmplitude K) ≤ normalInverse K := by
    unfold normalInverse Euler.PacketParentNormalBudget.inverseRadius
    gcongr
  have hn : Euler.PacketParentNormalBudget.radius (coefficientRadius K)
      (frameAmplitude K) (gradientAmplitude K) ≤ normalRadius K := by
    unfold normalRadius Euler.PacketParentNormalBudget.radius
    change 16*(coefficientRadius K+4*Euler.PacketParentNormalBudget.inverseRadius
      (coefficientRadius K) (frameAmplitude K) (gradientAmplitude K)+1) ≤
      16*(radiusCeiling K+4*normalInverse K+1)
    linarith
  have hj : Euler.PacketParentTransverseCosts.inverseRadius (coefficientRadius K)
      (frameAmplitude K) ≤ transverseInverse K := by
    unfold transverseInverse Euler.PacketParentTransverseCosts.inverseRadius
    gcongr
  unfold leafEnvelope
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> linarith

open Euler.PacketPiola

/-- The reciprocal lower frame bound of transverse data with unit Jacobian and frame bounded by
`frameAmplitude K` is at most the leaf envelope. -/
theorem frameLower_inv_le {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (D : Euler.TransversePacketProvider.Data U) (K : ℝ) (hK : 0 ≤ K)
    (hdet : ∀ t x, (operatorMatrix (D.F.field t x)).det = 1)
    (hF : ∀ t x, ‖D.F.field t x‖ ≤ frameAmplitude K) :
    D.frameLower⁻¹ ≤ leafEnvelope K := by
  have hi : D.frameLower⁻¹ ≤ gramInverseEnvelope (frameAmplitude K) := by
    simpa only [gramInverseEnvelope,add_comm] using
      D.frameLower_inv_le_of_frame (frameAmplitude K) hdet hF
  exact hi.trans (leaf_bounds K hK).2.2.2.2.2.2.2.2.1

end Euler.ParentCoefficientPolynomial
