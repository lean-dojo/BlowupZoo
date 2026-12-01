/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Source.Fields.Piola
public import Euler.Packets.Cylinder.Recursion.MeanSolenoidal
import Euler.Packets.Field.Jet.Assembly

/-!
# The finite source packet satisfies the divergence constraint

The truncated velocity `Wᵃ` of (3.34) sums `κᵖVₚ` with `Vₚ = Aₚ + Bₚ + Cₚ₋₁` as in (3.33). This
file pulls the finite sum back by `F⁻¹` as in (3.42) and shows that the pullback lies in the
closed divergence-free space of (3.8) at every time. The terminal corrector stays in the finite
assembly. Each high and corrector pair is a Piola pair and each mean pulls back into the same
space, so the finite sum does too.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.2 and 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1 to 1.4, 9 and 13.1.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set MeasureTheory Finset Euler.LiftedGradientSpace Euler.PacketPointJets
  Euler.PacketProfileRecursion Euler.FiniteGrades
open scoped ContDiff

variable {P : ℝ} [Fact (0 < P)] (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Euler.TransversePacketProvider.Data U} (hT : M.T = D.T)
  (S : Euler.TransversePacketProvider.Solver P D)
  (A : Euler.TransversePacketProvider.Solution P D 0)

/-- The pullback by `F⁻¹` of the assembled source velocity through grade `N`, written as a field. It
is the finite sum of the Piola pair fields and the `κ`-weighted mean pullbacks. -/
@[expose] def sourcePacketPullbackField (N : ℕ) (κ : ℝ) :
    Field P M.T (fun z ↦ (sourceOperators M S).inverseFrame z
      (fieldSum (N+1) κ (assembledVelocity N (sourceProfiles M S A)) z)) := by
  let a := sourceProfiles M S A
  let term := fun i : ℕ ↦
    (sourcePairField M hT S A κ (i+1)).add
      ((sourceMeanPullbackField M hT S A (i+1)).smul (κ^(i+1)))
  let total := Field.finsetSum (range N) _ term
  exact total.congr (by
    intro t x θ
    have ha0 : a 0 = 0 := profiles_zero _ _
    have hu0 : (a 0).high+(a 0).mean = (0 : VectorField) := by rw [ha0]; simp
    have hc0 : (a 0).corrector = (0 : VectorField) := by rw [ha0]; rfl
    have he := fieldSum_assemble_from_one N κ (fun i ↦ (a i).high+(a i).mean)
      (fun i ↦ (a i).corrector) hu0 hc0 (t, (x, θ))
    change (sourceOperators M S).inverseFrame (t, (x, θ))
      (fieldSum (N+1) κ (assemble N (fun i ↦ (a i).high+(a i).mean)
        (fun i ↦ (a i).corrector)) (t, (x, θ))) = _
    rw [he, map_sum, Finset.sum_apply]
    apply sum_congr rfl
    intro i _
    change (sourceOperators M S).inverseFrame (t, (x, θ))
        (κ^(i+1) • ((a (i+1)).high (t, (x, θ))+(a (i+1)).mean (t, (x, θ))) +
          κ^(i+2) • (a (i+1)).corrector (t, (x, θ))) =
      (sourceOperators M S).inverseFrame (t, (x, θ))
        (κ^(i+1) • (a (i+1)).high (t, (x, θ)) + κ^(i+2) • (a (i+1)).corrector (t, (x, θ))) +
        κ^(i+1) • (sourceOperators M S).inverseFrame (t, (x, θ)) ((a (i+1)).mean (t, (x, θ)))
    simp only [map_add, map_smul, smul_add]
    abel)

/-- The path of `sourcePacketPullbackField` is the finite sum of its Piola pair and mean pullback
paths. -/
private theorem sourcePacketPullbackField_path (N : ℕ) (κ : ℝ) :
    (sourcePacketPullbackField M hT S A N κ).path =
      ∑ i ∈ range N, ((sourcePairField M hT S A κ (i+1)).path +
        κ^(i+1) • (sourceMeanPullbackField M hT S A (i+1)).path) := rfl

/-- When `Ξ` is a smooth volume-preserving map with derivative `F`, the pullback of the assembled
source velocity lies in the divergence-free space at every time. -/
theorem sourcePacketPullbackField_mem (Ag : SourceCoefficientAgreement M D)
    (N : ℕ) (κ : ℝ) (t : Icc (0 : ℝ) M.T)
    (Ξ : ℝ^3 → ℝ^3) (hΞ : ContDiff ℝ ∞ Ξ)
    (hF : ∀ x, fderiv ℝ Ξ x = D.F.field (sourceTime M hT t) x)
    (hdet : ∀ x, (Euler.PacketPiola.operatorMatrix (D.F.field (sourceTime M hT t) x)).det = 1) :
    (sourcePacketPullbackField M hT S A N κ).path t ∈ divergenceFreeSpace P κ D.m₀ := by
  rw [sourcePacketPullbackField_path]
  have he : (∑ i ∈ range N, ((sourcePairField M hT S A κ (i+1)).path +
        κ^(i+1) • (sourceMeanPullbackField M hT S A (i+1)).path)) t =
      ∑ i ∈ range N, ((sourcePairField M hT S A κ (i+1)).path t +
        κ^(i+1) • (sourceMeanPullbackField M hT S A (i+1)).path t) :=
    map_sum (ContinuousMap.evalCLM ℝ t) _ (range N)
  rw [he]
  apply (divergenceFreeSpace P κ D.m₀).sum_mem
  intro i _
  apply (divergenceFreeSpace P κ D.m₀).add_mem
  · exact sourcePairField_mem M hT S A κ (i+1) (by omega) t Ξ hΞ hF hdet
  · exact (divergenceFreeSpace P κ D.m₀).smul_mem (κ^(i+1))
      (sourceMeanPullbackField_mem M hT S A Ag κ D.m₀ (i+1) t)

end Euler.PacketCylinderField
