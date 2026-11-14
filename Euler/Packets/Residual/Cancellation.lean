/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Grades.Finite.Diagonal

public import Euler.Packets.Residual.Forcing
public import Euler.Packets.Field.Sliced.Assembly

/-!
# Grade coefficients of the packet residual

The approximation (3.34) is a finite sum in powers of `κ = k⁻¹`, so its momentum residual is a
polynomial in `κ`. Its coefficient of `κᵖ` collects a linear part, the slow and fast pressures,
the label-derivative products `∑_{i+j=p} Vᵢ·dVⱼ` and the phase-derivative products
`∑_{i+j=p+1} (Vᵢ·m)∂_θVⱼ`, as in (3.35). The first section gives this coefficient for a generic
bilinear expansion. The second writes it for the assembled fields `Vₚ = Aₚ + Bₚ + Cₚ₋₁` and
`q̄ₚ + πₚ₋₁`, which isolates the force of (3.35). The third evaluates it on the recursively
constructed profiles and shows that each grade `2 ≤ p ≤ N` vanishes once the mean equation
(3.37) and the oscillatory equation (3.38) are solved (`recursiveGrade_eq_zero`).

## Main definitions

* `Euler.PacketProfileRecursion.assembledVelocity`: the velocity coefficients `Vₚ = Aₚ + Bₚ + Cₚ₋₁`.
* `Euler.PacketProfileRecursion.assembledPressure`: the pressure coefficients `q̄ₚ + πₚ₋₁`.
* `Euler.PacketProfileRecursion.recursiveGrade`: the coefficient of `κᵖ` in the residual of the
  assembled profiles.

## Main results

* `Euler.PacketResidual.coefficient_eq_diagonal`: the grade coefficient of a generic expansion.
* `Euler.PacketResidual.coefficient_assembled`: the grade coefficient of the assembled expansion.
* `Euler.PacketProfileRecursion.recursiveGrade_eq`: `recursiveGrade` is the grade coefficient of the
  sliced momentum residual.
* `Euler.PacketProfileRecursion.recursiveGrade_eq_zero`: the grades `2 ≤ p ≤ N` vanish.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

section

/-! Grade coefficients of a generic bilinear expansion. -/

noncomputable section

namespace Euler.PacketResidual

open Finset Euler.FiniteGrades

variable {V Q W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup Q] [Module ℝ Q] [AddCommGroup W] [Module ℝ W]

/-- The `n`th grade coefficient, written out: the linear term, the slow and fast pressures, and the
two convolution sums of (3.35). -/
private theorem coefficient_eq_diagonal (M n : ℕ) (hn : n + 1 ≤ M)
    (L : V →ₗ[ℝ] W) (G H : Q →ₗ[ℝ] W) (B C : V →ₗ[ℝ] V →ₗ[ℝ] W)
    (u : ℕ → V) (p : ℕ → Q) :
    coefficient M L G H B C u p n =
      L (u n) + G (p n) + H (p (n+1)) +
      (∑ i ∈ range (n+1), B (u i) (u (n-i))) +
      (∑ i ∈ range (n+2), C (u i) (u (n+1-i))) := by
  unfold coefficient shiftDown
  rw [truncate_of_le M n _ (by omega), truncate_of_le M n _ (by omega),
    truncate_of_le M (n+1) _ hn, truncate_of_le (2*M) (n+1) _ (by omega),
    convolution_eq_range M n (by omega), convolution_eq_range M (n+1) hn]

end Euler.PacketResidual

end

end

section

/-! The coefficient equations of the assembled packet give the force in (3.35). -/

noncomputable section

namespace Euler.PacketResidual

open Finset Euler.FiniteGrades

variable {V Q W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup Q] [Module ℝ Q] [AddCommGroup W] [Module ℝ W]

/-- When the fast pressure kills every mean pressure `q̄ᵢ`, it sees only the oscillatory pressure
`πₚ` in grade `p+1`. -/
theorem assembled_fast_pressure (N p : ℕ) (hp : p ≤ N)
    (H : Q →ₗ[ℝ] W) (q π : ℕ → Q) (hq : ∀ i ≤ N, H (q i) = 0) :
    H (assemble N q π (p+1)) = H (π p) := by
  by_cases h : p+1 ≤ N
  · rw [assemble_interior N (p+1) (by omega) h, Nat.add_sub_cancel, map_add,
      hq (p+1) h, zero_add]
  · have hpN : p=N := by omega
    rw [hpN, assemble_last]

/-- The grade `p` coefficient of the assembled expansion splits into the oscillatory, mean and
curl-remainder linear parts plus the two convolution sums. -/
theorem coefficient_assembled (N p : ℕ) (hp : 1 ≤ p) (hpN : p ≤ N)
    (L : V →ₗ[ℝ] W) (G H : Q →ₗ[ℝ] W) (B C : V →ₗ[ℝ] V →ₗ[ℝ] W)
    (a b c : ℕ → V) (q π : ℕ → Q) (hq : ∀ i ≤ N, H (q i) = 0) :
    coefficient (N+1) L G H B C (assemble N (fun i ↦ a i+b i) c) (assemble N q π) p =
      (L (a p)+H (π p)) + (L (b p)+G (q p)) + (L (c (p-1))+G (π (p-1))) +
      convolution (N+1) B (assemble N (fun i ↦ a i+b i) c)
        (assemble N (fun i ↦ a i+b i) c) p +
      convolution (N+1) C (assemble N (fun i ↦ a i+b i) c)
        (assemble N (fun i ↦ a i+b i) c) (p+1) := by
  unfold coefficient shiftDown
  rw [truncate_of_le (N+1) p _ (by omega), truncate_of_le (N+1) p _ (by omega),
    truncate_of_le (N+1) (p+1) _ (by omega),
    truncate_of_le (2*(N+1)) (p+1) _ (by omega),
    assemble_interior N p hp hpN, assemble_interior N p hp hpN,
    assembled_fast_pressure N p hpN H q π hq]
  simp only [map_add]
  abel

/-- The grade zero coefficient vanishes when the zeroth velocity and the relevant pressures
vanish. -/
theorem coefficient_zero_grade (N : ℕ) (L : V →ₗ[ℝ] W) (G H : Q →ₗ[ℝ] W)
    (B C : V →ₗ[ℝ] V →ₗ[ℝ] W) (u : ℕ → V) (q : ℕ → Q)
    (hu0 : u 0 = 0) (hq0 : G (q 0) = 0) (hq1 : H (q 1) = 0) :
    coefficient (N+1) L G H B C u q 0=0 := by
  rw [coefficient_eq_diagonal (N+1) 0 (by omega)]
  simp [hu0, hq0, hq1, sum_range_succ]

end Euler.PacketResidual

end

end

section

/-! Coefficient equations of the recursively constructed packet fields. -/

noncomputable section

namespace Euler.PacketProfileRecursion

open Euler.PacketPointJets Euler.FiniteGrades Euler.PacketResidual
  InnerProductSpace

/-- The velocity coefficients `Vₚ = Aₚ + Bₚ + Cₚ₋₁` of (3.33). -/
@[expose] def assembledVelocity (N : ℕ) (a : ℕ → Profile) : ℕ → VectorField :=
  assemble N (fun i ↦ (a i).high+(a i).mean) (fun i ↦ (a i).corrector)

/-- The pressure coefficients `q̄ₚ + πₚ₋₁` of (3.34). -/
@[expose] def assembledPressure (N : ℕ) (a : ℕ → Profile) : ℕ → ScalarField :=
  assemble N (fun i ↦ (a i).meanPressure) (fun i ↦ (a i).highPressure)

/-- The pointwise pressure jets of the assembled pressure coefficients. -/
@[expose] def pressureJets (N : ℕ) (a : ℕ → Profile) (z : Domain) : ℕ → ScalarJet :=
  assemble N (fun i ↦ pressureJet (a i).meanPressure z) (fun i ↦ pressureJet (a i).highPressure z)

/-- The coefficient of `κᵖ` in the momentum residual of the assembled profiles at the point `z`. -/
@[expose] def recursiveGrade (O : Operators) (N : ℕ) (a : ℕ → Profile) (z : Domain) (p : ℕ) : ℝ^3 :=
  coefficient (N+1) (linearPart (O.strain z)) (slowPressure (O.inverseFrame z))
    (fastPressure (O.normal z)) (slowAdvection (O.inverseFrame z)) (fastAdvection (O.normal z))
    (assembledJets O N a z) (pressureJets N a z) p

/-- The time-sliced jet of an assembled velocity coefficient is the assembled jet. -/
theorem slicedJet_assembledVelocity (O : Operators) (N : ℕ) (a : ℕ → Profile) (z : Domain)
    (hA : ∀ i, SliceDifferentiable O.interval (a i).high z)
    (hB : ∀ i, SliceDifferentiable O.interval (a i).mean z)
    (hC : ∀ i, SliceDifferentiable O.interval (a i).corrector z) (i : ℕ) :
    slicedJet O.interval (assembledVelocity N a i) z=assembledJets O N a z i := by
  unfold assembledVelocity
  rw [slicedJet_assemble O.interval N i _ _ z (fun j _ ↦ (hA j).add (hB j)) (fun j _ ↦ hC j)]
  have h : (fun j ↦ slicedJet O.interval ((a j).high+(a j).mean) z)=
      (fun j ↦ slicedJet O.interval (a j).high z+slicedJet O.interval (a j).mean z) :=
    funext fun j ↦ slicedJet_add (hA j) (hB j)
  rw [h]
  rfl

/-- The pressure jet of an assembled pressure coefficient is the assembled pressure jet. -/
theorem pressureJet_assembledPressure (N : ℕ) (a : ℕ → Profile) (z : Domain)
    (hq : ∀ i, DifferentiableAt ℝ (fun y ↦ (a i).meanPressure (z.1, y)) z.2)
    (hπ : ∀ i, DifferentiableAt ℝ (fun y ↦ (a i).highPressure (z.1, y)) z.2) (i : ℕ) :
    pressureJet (assembledPressure N a i) z=pressureJets N a z i :=
  pressureJet_assemble N i _ _ z (fun j _ ↦ hq j) (fun j _ ↦ hπ j)

/-- `recursiveGrade` is the grade coefficient of the sliced momentum residual of the assembled
finite sum, with interval time derivatives. -/
theorem recursiveGrade_eq (O : Operators) (N : ℕ) (a : ℕ → Profile) (z : Domain)
    (hA : ∀ i, SliceDifferentiable O.interval (a i).high z)
    (hB : ∀ i, SliceDifferentiable O.interval (a i).mean z)
    (hC : ∀ i, SliceDifferentiable O.interval (a i).corrector z)
    (hq : ∀ i, DifferentiableAt ℝ (fun y ↦ (a i).meanPressure (z.1, y)) z.2)
    (hπ : ∀ i, DifferentiableAt ℝ (fun y ↦ (a i).highPressure (z.1, y)) z.2) (p : ℕ) :
    slicedMomentumGrade O.interval (N+1) (O.inverseFrame z) (O.strain z) (O.normal z)
      (assembledVelocity N a) (assembledPressure N a) z p=recursiveGrade O N a z p := by
  have hv := funext (slicedJet_assembledVelocity O N a z hA hB hC)
  have hp := funext (pressureJet_assembledPressure N a z hq hπ)
  unfold slicedMomentumGrade
  rw [hv, hp]
  rfl

/-- For `2 ≤ p ≤ N`, solving the mean equation (3.37) and the oscillatory equation (3.38) makes the
grade `p` coefficient vanish. -/
theorem recursiveGrade_eq_zero (O : Operators) (primary : Profile) (hm : primary.mean = 0)
    (N p : ℕ) (hp : 2 ≤ p) (hpN : p ≤ N) (z : Domain)
    (hprimary : ⟪O.normal z, primary.high z⟫_ℝ = 0)
    (hhigh : ⟪O.normal z, (profiles O primary p).high z⟫_ℝ = 0)
    (hqθ : ∀ i ≤ N, fastPressure (O.normal z) (pressureJet (profiles O primary i).meanPressure z) =
      0)
    (hmeanEquation : linearPart (O.strain z) (slicedJet O.interval (profiles O primary p).mean z) +
      slowPressure (O.inverseFrame z) (pressureJet (profiles O primary p).meanPressure z) =
        meanForce O p (profiles O primary) z)
    (hhighEquation : linearPart (O.strain z) (slicedJet O.interval (profiles O primary p).high z) +
      fastPressure (O.normal z) (pressureJet (profiles O primary p).highPressure z) =
        highForce O p (profiles O primary) z) :
    recursiveGrade O N (profiles O primary) z p=0 := by
  have he :
      (linearPart (O.strain z) (slicedJet O.interval (profiles O primary p).high z)+
        fastPressure (O.normal z) (pressureJet (profiles O primary p).highPressure z))+
      (linearPart (O.strain z) (slicedJet O.interval (profiles O primary p).mean z)+
        slowPressure (O.inverseFrame z) (pressureJet (profiles O primary p).meanPressure z))=
      fullForce O N p (profiles O primary) z := by
    rw [hhighEquation, hmeanEquation, add_comm]
    exact recursive_forces_sum O primary hm N p hp hpN z hprimary hhigh
  unfold recursiveGrade assembledJets pressureJets
  rw [coefficient_assembled N p (by omega) hpN _ _ _ _ _ _ _ _ _ _ hqθ, he]
  unfold fullForce nonlinearGrade assembledJets
  abel

end Euler.PacketProfileRecursion

end

end
