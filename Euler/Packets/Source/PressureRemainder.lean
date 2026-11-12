/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Cylinder.Budgets.BoundTransfer
import Euler.Packets.Profile.CoarseBounds

public import Euler.Packets.Pressure.Remainder
public import Euler.Packets.Pressure.Fast.Hessian
public import Euler.Packets.Source.ResidualEquation
import CAS.CEGA

/-!
# Leading force and remainder of the source pressure

The finite source pressure is the fast force of the angular primary pressure `∂θ π₁` plus a
covector remainder. At grade one the high pressure is the primary pressure and the mean pressure
vanishes. Given pressure budgets at every grade, the angular pressure has a fixed word bound and
the remainder has size `k⁻²`.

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

open Set InnerProductSpace ContinuousLinearMap Euler.TransversePacketProvider
  Euler.PacketProfileRecursion Euler.PacketPointJets Euler.PacketTimeProfile
  Euler.PacketCoarseMajorant Euler.PacketPressure Euler.PacketGraphHessian Euler.GraphPullback
open scoped ContDiff Gradient

variable {P : ℝ} [Fact (0 < P)] (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Data U} (hTime : M.T = D.T) (S : Solver P D) (A : Solution P D 0)

/-- At grade one the high source pressure is the primary pressure. -/
private theorem sourceProfiles_one_highPressure :
    (sourceProfiles M S A 1).highPressure = A.scalar := by
  rw [sourceProfiles, profiles_one]
  rfl

/-- At grade one the mean source pressure vanishes. -/
theorem sourceProfiles_one_meanPressure : (sourceProfiles M S A 1).meanPressure = 0 := by
  rw [sourceProfiles, profiles_one]
  rfl

/-- The angular pressure, the angle derivative of the primary pressure jet. -/
@[expose]
def sourceAngularPressure : ScalarField := fun z ↦ (pressureJet A.scalar z).2 angleDirection

/-- The covector remainder of the finite source pressure. -/
@[expose] def sourceCovectorRemainder (N : ℕ) (κ : ℝ) : VectorField :=
  covectorRemainder (N := N) (a := sourceProfiles M S A) D.m₀ κ

include hTime in
/-- The pressure gradient is the fast force of the angular pressure plus the covector remainder. -/
theorem sourcePressure_gradient_decomposition (N : ℕ) (k : ℝ) (hk : k ≠ 0)
    (t : Icc (0 : ℝ) D.T) (Y : ℝ^3 → ℝ^3) (x : ℝ^3)
    (hY : HasFDerivAt Y (D.FInv.field t (Y x)) x) :
    ∇ (fun y ↦ sourcePressure M S A N k⁻¹ (t, (Y y, k*⟪D.m₀, Y y⟫_ℝ))) x =
      fastForce (fun z ↦ sourceAngularPressure A (t, z)) k D.m₀ Y (fun y ↦ D.FInv.field t (Y y)) x
        +
      (D.FInv.field t (Y x)).adjoint
        (sourceCovectorRemainder M S A N k⁻¹ (t, (Y x, k*⟪D.m₀, Y x⟫_ℝ))) := by
  let tm : Icc (0 : ℝ) M.T := ⟨t.val, by simpa only [hTime] using t.property⟩
  let a := sourceProfiles M S A
  have hp : DifferentiableAt ℝ (fun z ↦ sourcePressure M S A N k⁻¹ (t, z))
      (graphMap k D.m₀ (Y x)) :=
    ((sourcePressureWitness M hTime S A k⁻¹ D.m₀ N k⁻¹).smooth tm).differentiable (by simp) _
  rw [gradient_physical_covector k D.m₀ _ t Y _ x hY hp]
  have he := covector_finite N k⁻¹ (inv_ne_zero hk) D.m₀ a (t, (Y x, k*⟪D.m₀, Y x⟫_ℝ))
    (fun i _ ↦ (source_meanPressure_smooth M hTime S A i t).differentiable (by simp) _)
    (fun i _ ↦ (source_highPressure_smooth M hTime S A i t).differentiable (by simp) _)
    (fun i _ ↦ source_meanPressure_angle M hTime S A i t _ _)
  rw [inv_inv] at he
  change covector k D.m₀ (sourcePressure M S A N k⁻¹) (t, (Y x, k*⟪D.m₀, Y x⟫_ℝ)) = _ at he
  rw [he]
  have hv : fieldSum (N+1) k⁻¹ (covectorGrades N D.m₀ a) (t, (Y x, k*⟪D.m₀, Y x⟫_ℝ)) =
      k⁻¹ • angularPressure D.m₀ (a 1).highPressure (t, (Y x, k*⟪D.m₀, Y x⟫_ℝ)) +
      sourceCovectorRemainder M S A N k⁻¹ (t, (Y x, k*⟪D.m₀, Y x⟫_ℝ)) := by
    dsimp only [sourceCovectorRemainder, covectorRemainder, Pi.sub_apply, Pi.smul_apply]
    abel
  rw [hv, map_add, map_smul]
  simp only [fastForce, transportedNormal, graphMap_apply, angularPressure, sourceAngularPressure,
    map_smul, a, sourceProfiles_one_highPressure]

variable {K : Scales (Icc (0 : ℝ) M.T)} {R : ℝ}
  (PB : ∀ p, PressureBudget P M.T M.T_pos.le D.m₀ (sourceProfiles M S A p) K R p)

/-- The angular pressure as a field. -/
def sourceAngularPressureField : Field P D.T (fun z ↦ sourceAngularPressure A z • D.m₀) :=
  ((PB 1).angular.changeTime hTime).congr
    (fun _ _ _ ↦ by rw [sourceProfiles_one_highPressure]; rfl)

/-- Word bound for the angular pressure field. -/
theorem sourceAngularPressure_bound (hR : 1 ≤ R) :
    (sourceAngularPressureField M hTime S A PB).WordBound
      6 (4*R) (fixedVelocityGradeCost R K.H0 1) 0 := by
  have hb := (PB 1).angular_bound.remove_profile M.T_pos.le (K.high 1) (K.high_pos 1)
    (K.H0^(2*1)) (K.high_le_coarse 1 le_rfl)
  simp only [mul_one] at hb
  have ha : K.H0^2 ≤ 3*K.H0^(2*1) := by cas
  have hc := (hb.mono_amplitude (zero_le_one.trans hR) ha).fixed_velocity_grade
    (n := 1) (zero_le_one.trans hR) K.H0_pos.le
  exact (hc.changeTime hTime).of_raw_eq _
    (fun _ _ _ ↦ by rw [sourceProfiles_one_highPressure]; rfl)

/-- The covector remainder as a field. -/
def sourceCovectorRemainderField (N : ℕ) (hN : 1 ≤ N) (κ : ℝ) :
    Field P D.T (sourceCovectorRemainder M S A N κ) :=
  (covectorRemainderField M.T_pos D.m₀
    (fun i (_ : i ≤ N) ↦ sourceProfileWitness M hTime S A i) (fun i (_ : i ≤ N) ↦ PB i)
    (profiles_zero _ _) hN (sourceProfiles_one_meanPressure M S A) κ).changeTime hTime

/-- The covector remainder is of size `k⁻²`. -/
theorem sourceCovectorRemainder_bound
    (hG : ∀ i, 1 ≤ i → ProfileBudget (sourceProfileWitness M hTime S A i) K R i) (hR : 1 ≤ R)
    {O : Operators} {C : CoefficientData P M.T O} (BC : CoefficientBudget C)
    (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)
    (hbase : tailBase R K.H0 BC.termCost N ≤ k ^ (1 / 100 : ℝ)) :
    (sourceCovectorRemainderField M hTime S A PB N hN k⁻¹).WordBound
      6 (4*R) ((fixedVelocityGradeCost R K.H0 2+2)/k^2) 0 :=
  (covectorRemainder_bound M.T_pos D.m₀
    (fun i (_ : i ≤ N) ↦ sourceProfileWitness M hTime S A i) (fun i (_ : i ≤ N) ↦ PB i)
    (fun i _ hi ↦ hG i hi) hR (profiles_zero _ _) hN (sourceProfiles_one_meanPressure M S A)
    BC k hk hbase).changeTime hTime

end Euler.PacketCylinderField
