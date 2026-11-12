/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Cylinder.Sobolev.Classical.Solenoidal

import Euler.Mean.Solenoidal.Cylinder
public import Euler.Packets.Source.Fields.Equations

/-!
# The mean profiles are divergence free

An angle-independent field whose spatial divergence vanishes lies in the lifted divergence-free
space for every frequency. The means of the source profiles, pulled back by the inverse frame,
have this property, which is the constraint of the mean solve (3.37).

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set MeasureTheory EulerSmoothLimit Euler.LiftedGradientSpace Euler.CylinderSmoothOrbit
  Euler.CylinderClassicalSolenoidal Euler.MeanCylinderSolenoidal Euler.PacketProfileRecursion
open scoped ContDiff

/-- An angle-independent divergence-free field lies in the lifted divergence-free space. -/
private theorem Field.mem_divergenceFree_of_angleIndependent {P T : ℝ} [Fact (0 < P)]
    {raw : VectorField} (G : Field P T raw) (κ : ℝ) (m : ℝ^3)
    (t : Icc (0 : ℝ) T)
    (ha : ∀ x θ, raw (t, (x, θ)) = raw (t, (x, 0)))
    (hd : ∀ x, divergence (fun y : ℝ^3 ↦ raw (t, (y, 0))) x = 0) :
    G.path t ∈ divergenceFreeSpace P κ m := by
  let f : ℝ^3 → ℝ^3 := fun y ↦ raw (t, (y, 0))
  have hf : ContDiff ℝ ∞ f := (G.raw_smooth t).comp (contDiff_id.prodMk contDiff_const)
  have hr : (G.path t : LiftDomain P → ℝ^3) =ᵐ[liftMeasure P] fun z ↦ f z.1 := by
    filter_upwards [pointField_ae P G.path G.orbit t] with z hz
    obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective z.2
    have he := (G.raw_eq t z.1 θ).symm.trans (ha z.1 θ)
    rw [hθ] at he
    exact hz.trans he
  apply mem_of_classical P κ m (G.path t) (fun z : LiftDomain P ↦ f z.1) hr
  · intro z
    exact hf.comp (contDiff_const.add contDiff_fst)
  · exact lift_classical_divergence P κ m f hf hd

variable {P : ℝ} [Fact (0 < P)] (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Euler.TransversePacketProvider.Data U} (hT : M.T = D.T)
  (S : Euler.TransversePacketProvider.Solver P D)
  (A : Euler.TransversePacketProvider.Solution P D 0)

/-- The pulled-back mean of grade `p` as a field witness. -/
def sourceMeanPullbackField (p : ℕ) :
    Field P M.T (fun z ↦ (sourceOperators M S).inverseFrame z
      ((sourceProfiles M S A p).mean z)) :=
  (sourceCoefficientData M S hT).inverse.multiply
    (sourceProfileWitness M hT S A p).mean

include hT in
/-- The pulled-back mean has zero spatial divergence. -/
private theorem sourceMeanPullback_divergence (Ag : SourceCoefficientAgreement M D)
    (p : ℕ) (t : Icc (0 : ℝ) M.T) (x : ℝ^3) :
    divergence (fun y : ℝ^3 ↦ (sourceOperators M S).inverseFrame (t, (y, 0))
      ((sourceProfiles M S A p).mean (t, (y, 0)))) x = 0 := by
  obtain rfl | rfl | hp : p = 0 ∨ p = 1 ∨ 2 ≤ p := by omega
  · simp only [sourceProfiles, profiles_zero]
    change divergence (fun y : ℝ^3 ↦ (sourceOperators M S).inverseFrame (t, (y, 0)) 0) x = 0
    simp [divergence]
  · simp only [sourceProfiles, profiles_one, primaryProfile]
    simp [divergence]
  have hf : (fun y : ℝ^3 ↦ (sourceOperators M S).inverseFrame (t, (y, 0))
      ((sourceProfiles M S A p).mean (t, (y, 0)))) =
      fun y ↦ M.inverseFrame (t, (y, 0))
        ((Euler.MeanPacketProvider.meanSolve M
          (meanForce (sourceOperators M S) p (sourceProfiles M S A))).1 (t, (y, 0))) := by
    funext y
    rw [sourceInverse_eq_mean M S Ag t y 0,
      show sourceProfiles M S A p = step _ p (sourceProfiles M S A) from profiles_eq_step _ _ p hp]
    rfl
  rw [hf]
  exact Euler.MeanPacketProvider.meanSolve_divergence M _ ⟨sourceMeanForcing M hT S A p hp⟩ t x 0

/-- The pulled-back mean lies in the lifted divergence-free space. -/
theorem sourceMeanPullbackField_mem (Ag : SourceCoefficientAgreement M D) (κ : ℝ) (m : ℝ^3)
    (p : ℕ) (t : Icc (0 : ℝ) M.T) :
    (sourceMeanPullbackField M hT S A p).path t ∈ divergenceFreeSpace P κ m := by
  apply Field.mem_divergenceFree_of_angleIndependent _ κ m t
  · intro x θ
    change D.FInv.field (D.clamp t) x ((sourceProfiles M S A p).mean (t, (x, θ))) =
      D.FInv.field (D.clamp t) x ((sourceProfiles M S A p).mean (t, (x, 0)))
    rw [(sourceProfileWitness M hT S A p).mean_angle t x θ]
  · exact sourceMeanPullback_divergence M hT S A Ag p t

end Euler.PacketCylinderField
