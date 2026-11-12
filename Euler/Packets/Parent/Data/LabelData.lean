/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Parent.Data.SourceData
public import Euler.Packets.Child.Physical.Parent

/-!
# Label bounds of a parent

`LabelData` holds the physical-label bounds of a parent: its displacement, velocity and acceleration
as smooth L² fields that agree with the parent fields and satisfy the label bound `HasLabelBound K`.
These bounds feed the source coefficient factory through `normalBudget` and `meanBudget`, since the
frame and its derivatives are Jacobians of these fields at `ℓ x`. A child parent gets its label data
from a three-field block estimate on the child displacement, velocity and acceleration. The field
identifications of the child are proved, not assumed.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.ParentPacketFrames

open Set ContinuousLinearMap EulerSmoothLimit EulerLpTranslation Euler.PacketParentLabelBounds
  Euler.MeanClassicalWordBounds Euler.GraphInvariantFlow

/-- The physical-label bounds of a parent: its three fields as smooth L² fields with label bound
`K`. -/
structure LabelData (G : Parent) where
  /-- The label constant, `K_h` in (3.15) of the paper. -/
  K : ℝ
  /-- The physical-label constant K is at least one. -/
  K_one : 1 ≤ K
  /-- The displacement at each time as a smooth L² field. -/
  displacement : Icc (0 : ℝ) G.T → SmoothL2Field ℝ^3
  /-- The Lagrangian velocity at each time as a smooth L² field. -/
  velocity : Icc (0 : ℝ) G.T → SmoothL2Field ℝ^3
  /-- The Lagrangian acceleration at each time as a smooth L² field. -/
  acceleration : Icc (0 : ℝ) G.T → SmoothL2Field ℝ^3
  /-- The stored smooth L² displacement agrees pointwise with the parent displacement at each
  time. -/
  displacement_match : ∀ t x, (displacement t).field x=G.displacement.field t x
  /-- The stored smooth L² velocity agrees pointwise with the parent Lagrangian velocity at each
  time. -/
  velocity_match : ∀ t x, (velocity t).field x=G.velocity.field t x
  /-- The stored smooth L² acceleration agrees pointwise with the parent Lagrangian acceleration
  at each time. -/
  acceleration_match : ∀ t x, (acceleration t).field x=G.acceleration.field t x
  /-- At every time and order n, the displacement classical block with Sobolev base six is at
  most K^(n+1)(n!)². -/
  displacement_bound : ∀ t, HasLabelBound K (displacement t)
  /-- At every time and order n, the velocity classical block with Sobolev base six is at most
  K^(n+1)(n!)². -/
  velocity_bound : ∀ t, HasLabelBound K (velocity t)
  /-- At every time and order n, the acceleration classical block with Sobolev base six is at
  most K^(n+1)(n!)². -/
  acceleration_bound : ∀ t, HasLabelBound K (acceleration t)

namespace LabelData

variable {G : Parent} (L : LabelData G)

/-- The frame is the identity plus the Jacobian of the label displacement at `ℓ x`. -/
theorem frame_match (t : Icc (0 : ℝ) G.T) (x : ℝ^3) :
    G.frame.field t x=ContinuousLinearMap.id ℝ ℝ^3+fderiv ℝ (L.displacement t).field
    (G.ell • x) := by
  rw [G.frame_apply,← funext (L.displacement_match t)]

/-- The first frame derivative is the Jacobian of the label velocity at `ℓ x`. -/
theorem first_match (t : Icc (0 : ℝ) G.T) (x : ℝ^3) :
    G.first.field t x=fderiv ℝ (L.velocity t).field (G.ell • x) := by
  rw [G.first_apply,← funext (L.velocity_match t)]

/-- The second frame derivative is the Jacobian of the label acceleration at `ℓ x`. -/
theorem second_match (t : Icc (0 : ℝ) G.T) (x : ℝ^3) :
    G.second.field t x=fderiv ℝ (L.acceleration t).field (G.ell • x) := by
  rw [G.second_apply,← funext (L.acceleration_match t)]

/-- The normal budget of the transverse data built from the label bounds. -/
@[expose] def normalBudget {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (m : ℝ^3) (hm : ‖m‖ = 1) (R : U ≃ₗᵢ[ℝ] Euler.TransverseFrameCoordinates.referencePlane m)
    (S : Set ℝ^3) (hS : IsCompact S) (q : ℕ) :
    Euler.TransversePacketJoin.NormalBudget (G.transverseData m hm R S hS) q
      (Euler.PacketParentNormalBudget.radius (coefficientRadius L.K)
        (frameAmplitude L.K) (gradientAmplitude L.K)) :=
  Euler.PacketParentLabelBudgets.normalBudget (G.transverseData m hm R S hS) q
    L.displacement L.velocity G.ell L.K G.ell_pos.le G.ell_le_one (zero_le_one.trans L.K_one)
    L.displacement_bound L.velocity_bound L.frame_match L.first_match G.frame_det

/-- The mean budget of the mean data built from the label bounds. -/
@[expose] def meanBudget (H : LowBounds G) (q : ℕ) (Ti : ℝ) (hT : G.T ≤ 1) (hTi : G.T⁻¹ ≤ Ti) :
    Euler.MeanPacketProvider.Budget (G.meanData H) q
      (Euler.PacketParentMeanBudget.radius q G.T Ti (coefficientRadius L.K)
        (frameAmplitude L.K) (gradientAmplitude L.K) H.L) :=
  Euler.PacketParentLabelBudgets.meanBudget (G.meanData H) q
    L.displacement L.velocity Ti L.K hT hTi (zero_le_one.trans L.K_one)
    L.displacement_bound L.velocity_bound
    L.frame_match L.first_match G.frame_det

/-- Classical block sizes are nonnegative. -/
private theorem block_nonneg (A : SmoothL2Field ℝ^3) (n : ℕ) :
    0 ≤ classicalBlockSize EulerSmoothLimit.basisVector 6 A.toLp A.translation_contDiff n := by
  unfold classicalBlockSize classicalBaseSize
  positivity

variable {P : ℝ} [Fact (0 < P)] (B : Euler.PhysicalGraphFlowBounds.Data P G.T)
  (k : ℝ) (m : ℝ^3) (hgraph : ∀ t z, graphConstraint k m (B.A.field t z) = 0)
  (nextEll : ℝ) (hnext : 0 < nextEll) (hnext1 : nextEll ≤ 1)
  (E : Icc (0 : ℝ) G.T → Euler.ChildParticleFieldBounds.Data)
  (hD : ∀ t, (E t).parentDisplacement = L.displacement t)
  (hV : ∀ t, (E t).parentVelocity = L.velocity t)
  (hW : ∀ t, (E t).parentAcceleration = L.acceleration t)
  (hd : ∀ t, (E t).displacement = B.displacementField k m G.ell G.ell_pos t)
  (hv : ∀ t, (E t).velocity = B.velocityField k m G.ell G.ell_pos t)
  (hw : ∀ t, (E t).acceleration = B.accelerationFieldL2 k m G.ell G.ell_pos t)

/-- Label data for a child parent from a joint block estimate on its three fields. -/
@[expose] def child (K : ℝ) (hK : 1 ≤ K)
    (hb : ∀ t n,
      classicalBlockSize basisVector 6 (E t).childDisplacement.toLp
      (E t).childDisplacement.translation_contDiff n +
      classicalBlockSize basisVector 6 (E t).childVelocity.toLp
      (E t).childVelocity.translation_contDiff n +
      classicalBlockSize basisVector 6 (E t).childAcceleration.toLp
      (E t).childAcceleration.translation_contDiff n ≤
        K ^ (n + 1) * (n.factorial : ℝ) ^ 2) :
    LabelData (G.child B k m hgraph nextEll hnext hnext1) := by
  have hmatch := G.child_fields_match B k m hgraph nextEll hnext hnext1 E
    (fun t x ↦ by rw [hD]; exact L.displacement_match t x)
    (fun t x ↦ by rw [hV]; exact L.velocity_match t x)
    (fun t x ↦ by rw [hW]; exact L.acceleration_match t x) hd hv hw
  exact {
    K := K
    K_one := hK
    displacement := fun t ↦ (E t).childDisplacement
    velocity := fun t ↦ (E t).childVelocity
    acceleration := fun t ↦ (E t).childAcceleration
    displacement_match := fun t x ↦ (hmatch t x).1
    velocity_match := fun t x ↦ (hmatch t x).2.1
    acceleration_match := fun t x ↦ (hmatch t x).2.2
    displacement_bound := fun t n ↦ by
      have h1 := block_nonneg (E t).childVelocity n
      have h2 := block_nonneg (E t).childAcceleration n
      linarith [hb t n]
    velocity_bound := fun t n ↦ by
      have h1 := block_nonneg (E t).childDisplacement n
      have h2 := block_nonneg (E t).childAcceleration n
      linarith [hb t n]
    acceleration_bound := fun t n ↦ by
      have h1 := block_nonneg (E t).childDisplacement n
      have h2 := block_nonneg (E t).childVelocity n
      linarith [hb t n] }

end LabelData
end Euler.ParentPacketFrames
