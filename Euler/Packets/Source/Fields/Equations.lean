/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Source.Profiles

/-!
# Defining equations of the source profiles

The mean fields `Bₚ` solve the linear system (3.37) with the slow pressure, and the transverse
fields `Aₚ` solve (3.29) with the fast pressure `m ∂_θ π`. These jet equations hold for every grade
`p ≥ 2` of the forward source recursion, with right-hand sides the mean and high forcings of (3.35)
and (3.36). The mean equation uses the inverse deformation and strain of the mean packet, so it
needs the two packet providers to agree on these coefficients (`SourceCoefficientAgreement`).

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.4 and 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4, 6.2, 7 and 9.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set Euler.PacketPointJets Euler.PacketProfileRecursion

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- The two source inverses use the same prescribed inverse deformation and strain. -/
structure SourceCoefficientAgreement (M : Euler.MeanPacketProvider.Data)
    (D : Euler.TransversePacketProvider.Data U) : Prop where
  /-- The mean packet's inverse deformation is the transverse packet's `F⁻¹` at the clamped time. -/
  inverse : ∀ (t : Icc (0 : ℝ) M.T) x, M.FInv t x = D.FInv.field (D.clamp t) x
  /-- The mean packet's strain is the transverse packet's `M` at the clamped time. -/
  strain : ∀ (t : Icc (0 : ℝ) M.T) x, M.M.field t x = D.M.field (D.clamp t) x

variable {P : ℝ} [Fact (0 < P)] (M : Euler.MeanPacketProvider.Data)
  {D : Euler.TransversePacketProvider.Data U} (hT : M.T = D.T)
  (S : Euler.TransversePacketProvider.Solver P D)
  (A : Euler.TransversePacketProvider.Solution P D 0)

/-- Under coefficient agreement, the inverse frame of the source operators equals that of the mean
packet. -/
theorem sourceInverse_eq_mean (Ag : SourceCoefficientAgreement M D)
    (t : Icc (0 : ℝ) M.T) (x : ℝ^3) (θ : ℝ) :
    (sourceOperators M S).inverseFrame (t, (x, θ)) = M.inverseFrame (t, (x, θ)) := by
  change D.FInv.field (D.clamp t) x = M.FInv (M.clamp t) x
  rw [Euler.MeanPacketProvider.Data.clamp_coe]
  exact (Ag.inverse t x).symm

/-- Under coefficient agreement, the strain of the source operators equals that of the mean
packet. -/
private theorem sourceStrain_eq_mean (Ag : SourceCoefficientAgreement M D)
    (t : Icc (0 : ℝ) M.T) (x : ℝ^3) (θ : ℝ) :
    (sourceOperators M S).strain (t, (x, θ)) = M.strain (t, (x, θ)) := by
  change D.M.field (D.clamp t) x = M.M.field (M.clamp t) x
  rw [Euler.MeanPacketProvider.Data.clamp_coe]
  exact (Ag.strain t x).symm

include hT in
/-- A transverse solution solves its jet equation on the mean packet's time interval. -/
theorem source_solution_equation {raw : VectorField}
    (B : Euler.TransversePacketProvider.Solution P D raw) (t : Icc (0 : ℝ) M.T) (x : ℝ^3)
    (θ : ℝ) :
    linearPart (D.strain (t, (x, θ))) (slicedJet (Icc (0 : ℝ) M.T) B.vector (t, (x, θ))) +
      fastPressure (D.normalField (t, (x, θ))) (pressureJet B.scalar (t, (x, θ))) =
          raw (t, (x, θ)) := by
  rw [congrArg (fun s ↦ slicedJet s B.vector ((t : ℝ), (x, θ)))
    (show Icc (0 : ℝ) M.T = Icc 0 D.T by rw [hT])]
  exact B.jet_equation ⟨t, by rw [← hT]; exact t.property⟩ x θ

include hT in
/-- At each grade `p ≥ 2`, the source mean profile and its pressure solve the mean jet equation with
the mean forcing as right-hand side. -/
theorem source_mean_equation (Ag : SourceCoefficientAgreement M D) (p : ℕ) (hp : 2 ≤ p)
    (t : Icc (0 : ℝ) M.T) (x : ℝ^3) (θ : ℝ) :
    linearPart ((sourceOperators M S).strain (t, (x, θ)))
        (slicedJet (Icc (0 : ℝ) M.T) (sourceProfiles M S A p).mean (t, (x, θ))) +
      slowPressure ((sourceOperators M S).inverseFrame (t, (x, θ)))
        (pressureJet (sourceProfiles M S A p).meanPressure (t, (x, θ))) =
      meanForce (sourceOperators M S) p (sourceProfiles M S A) (t, (x, θ)) := by
  rw [sourceStrain_eq_mean M S Ag t x θ, sourceInverse_eq_mean M S Ag t x θ,
    show sourceProfiles M S A p = step _ p (sourceProfiles M S A) from profiles_eq_step _ _ p hp]
  exact Euler.MeanPacketProvider.meanSolve_jet_equation M _
    ⟨sourceMeanForcing M hT S A p hp⟩ t x θ

include hT in
/-- At each grade `p ≥ 2`, the source high profile and its pressure solve the transverse jet
equation with the high forcing as right-hand side. -/
theorem source_high_equation (p : ℕ) (hp : 2 ≤ p) (t : Icc (0 : ℝ) M.T) (x : ℝ^3) (θ : ℝ) :
    linearPart ((sourceOperators M S).strain (t, (x, θ)))
        (slicedJet (Icc (0 : ℝ) M.T) (sourceProfiles M S A p).high (t, (x, θ))) +
      fastPressure ((sourceOperators M S).normal (t, (x, θ)))
        (pressureJet (sourceProfiles M S A p).highPressure (t, (x, θ))) =
      highForce (sourceOperators M S) p (sourceProfiles M S A) (t, (x, θ)) := by
  obtain ⟨h1, h2⟩ := sourceProfiles_high_eq M hT S A p hp
  rw [h1, h2]
  exact source_solution_equation M hT _ t x θ

end Euler.PacketCylinderField
