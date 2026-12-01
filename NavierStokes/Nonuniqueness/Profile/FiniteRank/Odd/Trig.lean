/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.Pressure
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.CartesianReconstruction
public import NavierStokes.Nonuniqueness.Profile.CompactifiedTrigFrame
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Parity
public import Std.Tactic.BVDecide.Normalize.Prop

/-!
# The odd finite-rank fields as trigonometric tables in `(β, θ)`

The four compactified components of an odd finite-rank field are trigonometric polynomials in
`β` and `θ`. Over any field of coefficients the tables are built from the arrays, every radial
column being first written in the odd cosines `cos((2k+1)β)` (`radialCosineCoefficients`):

* `radialTable a`: modes `cos((2k+1)β) cos((2j+1)θ)`, the radial column times the cosine series
  of the odd Legendre polynomials (`Eigenpair.angularConversion`);
* `polarTable a`: modes `cos((2k+1)β) sin((2j+1)θ)`, applied to the overwrite
  `oddPolarOverwrite`;
* `swirlTable a`: modes `cos((2k+1)β) sin((2l+2)θ)`;
* `pressureTable a`: modes `sin((2m+2)β) cos((2l+1)θ)`.

For a field `B` the real tables take the values of the compactified components at every `(β, θ)`
(`eval_radialTrig` and its variants), so off the symmetry axis the Cartesian velocity and pressure
agree, near each point, with `CompactifiedTrig.field` and `CompactifiedTrig.pressureField` of the
tables. The drift, the transport terms with a profile of the same scale and the pressure gradient
therefore have the frame components of the operator tables of `CompactifiedTrig`, which need no
quotient by `sin β`. Each table is even or odd about `0` and about `π/2` in each variable.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open NavierStokes.SpectralProfile (lowerRadialIndex)
open NavierStokes.SpectralProfile.CompactifiedTrig (profile pressureProfile field pressureField)
open NavierStokes.SpectralProfile.Eigenpair (angularConversion scalarAngularBasis
  polarAngularBasis evenSineMode oddCosineMode radialEvaluation radialMode angularEigenvalue
  divergenceCoefficients divergenceColumn upperCoefficient lowerCoefficient physicalRadialMode
  evenSineBranch)
open scoped BigOperators Topology

variable {M L : ℕ}

namespace OddTrig

/-! ### Tables of coefficient arrays -/

section Tables

variable {R : Type} [Field R]

/-- The table of `∑_{l, k, j} d k l · conv l j · cos((2k+1)β) cos((2j+1)θ)`, with `d` the cosine
coefficients of the radial columns. -/
def radialTable (a : Fin M → Fin L → R) : TrigPoly2 (2 * M + 3) (2 * L) R :=
  ∑ l : Fin L, ∑ k : Fin (M + 1), ∑ j : Fin L,
    monomial 0 0 ⟨2 * k + 1, by omega⟩ ⟨2 * j + 1, by omega⟩
      (radialCosineCoefficients l (fun m ↦ a m l) k * (angularConversion L l j : R))

/-- The table of `∑_{l, k, j} d k l · (2j+1) conv l j · cos((2k+1)β) sin((2j+1)θ)`. -/
def polarTable (a : Fin (M + 1) → Fin L → R) : TrigPoly2 (2 * M + 3) (2 * L) R :=
  ∑ l : Fin L, ∑ k : Fin (M + 2), ∑ j : Fin L,
    monomial 0 1 ⟨2 * k + 1, by omega⟩ ⟨2 * j + 1, by omega⟩
      (radialCosineCoefficients l (fun m ↦ a m l) k *
        ((2 * (j : R) + 1) * (angularConversion L l j : R)))

/-- The table of `∑_{l, k} d k l · cos((2k+1)β) sin((2l+2)θ)`, every swirl column being in the
vanishing family. -/
def swirlTable (a : Fin M → Fin L → R) : TrigPoly2 (2 * M + 3) (2 * L) R :=
  ∑ l : Fin L, ∑ k : Fin (M + 1),
    monomial 0 1 ⟨2 * k + 1, by omega⟩ ⟨2 * l + 2, by omega⟩
      (radialCosineCoefficients vanishingCosineBranch (fun m ↦ a m l) k)

/-- The table of `∑_{m, l} a m l · sin((2m+2)β) cos((2l+1)θ)`. -/
def pressureTable (a : Fin M → Fin L → R) : TrigPoly2 (2 * M + 3) (2 * L) R :=
  ∑ m : Fin M, ∑ l : Fin L, monomial 1 0 ⟨2 * m + 2, by omega⟩ ⟨2 * l + 1, by omega⟩ (a m l)

/-- One column of the divergence stencils over any field: `10` on the first column and `1d`
on later ones. -/
def oddDivergenceColumnOf (l : ℕ) (m : Fin M) : Fin (M + 1) → R :=
  (if l = 0 then (3 / 2 : R) else 2) • Pi.single m.castSucc 1 +
    (if l = 0 then ((m : R) + 1) / 2 else ((m : R) + 2) / 2) • Pi.single m.succ 1 -
      ((m : R) / 2) • Pi.single (lowerRadialIndex m) 1

/-- The polar overwrite `-((2l+1)(2l+2))⁻¹ D_l a(·, l)` over any field. -/
def oddPolarOverwrite (a : Fin M → Fin L → R) (m : Fin (M + 1)) (l : Fin L) : R :=
  -((2 * ((l : ℕ) : R) + 1) * (2 * ((l : ℕ) : R) + 2))⁻¹ *
    (∑ k, a k l • oddDivergenceColumnOf (l : ℕ) k) m

end Tables

end OddTrig

open OddTrig

namespace OddCoefficients

variable (B : OddCoefficients M L)

/-! ### The tables of a field -/

/-- The compactified radial component as a table. -/
def radialTrig : TrigPoly2 (2 * M + 3) (2 * L) ℝ := radialTable B.radial

/-- The compactified polar component as a table, after the polar overwrite. -/
def polarTrig : TrigPoly2 (2 * M + 3) (2 * L) ℝ := polarTable B.polar

/-- The compactified swirl component as a table. -/
def swirlTrig : TrigPoly2 (2 * M + 3) (2 * L) ℝ := swirlTable B.swirl

/-- The stored compactified pressure as a table. -/
def pressureTrig : TrigPoly2 (2 * M + 3) (2 * L) ℝ := pressureTable B.pressure

/-- The velocity tables in frame order: radial, polar, azimuthal. -/
def velocityTrig : Fin 3 → TrigPoly2 (2 * M + 3) (2 * L) ℝ :=
  ![B.radialTrig, B.polarTrig, B.swirlTrig]

/-- The polar coefficients are the field-generic overwrite of the radial array. -/
theorem polar_eq : B.polar = oddPolarOverwrite B.radial := by
  funext m l
  simp only [polar, oddPolarCoefficients, oddDivergenceCoefficients, oddPolarOverwrite,
    angularEigenvalue, Pi.smul_apply, smul_eq_mul, neg_mul]
  congr 2
  by_cases hl : (l : ℕ) = 0
  · simp only [hl, ite_true, divergenceCoefficients, divergenceColumn, upperCoefficient,
      lowerCoefficient, oddDivergenceColumnOf]
    refine congrFun (Finset.sum_congr rfl fun k _ ↦ ?_) m
    by_cases hk : (k : ℕ) = 0
    · simp [hk]
    · simp [hk]
  · simp only [hl, ite_false, vanishingDivergenceColumn, oddDivergenceColumnOf]

/-- The radial table evaluates to the compactified radial component. -/
theorem eval_radialTrig (β θ : ℝ) : B.radialTrig.eval β θ = B.radialComponent β θ := by
  simp only [radialTrig, radialTable, eval_sum, eval_monomial, radialComponent,
    oddRadialEvaluation_eq, radialEvaluation, radialMode, ite_true, oddCosineMode,
    scalarAngularBasis, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul_sum, trigMode_zero,
    Algebra.algebraMap_self, RingHom.id_apply]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  ring

/-- The polar table evaluates to the compactified polar component. -/
theorem eval_polarTrig (β θ : ℝ) : B.polarTrig.eval β θ = B.polarComponent β θ := by
  simp only [polarTrig, polarTable, eval_sum, eval_monomial, polarComponent,
    oddRadialEvaluation_eq, radialEvaluation, radialMode, ite_true, oddCosineMode,
    polarAngularBasis, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul_sum, trigMode_zero,
    trigMode_one, Algebra.algebraMap_self, RingHom.id_apply]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  ring

/-- The swirl table evaluates to the compactified swirl component. -/
theorem eval_swirlTrig (β θ : ℝ) : B.swirlTrig.eval β θ = B.swirlComponent β θ := by
  have hcol (l : Fin L) (β : ℝ) : ∑ m : Fin M, B.swirl m l * vanishingCosineMode m β =
      ∑ k : Fin (M + 1), radialCosineCoefficients vanishingCosineBranch (fun m ↦ B.swirl m l) k *
        oddCosineMode k β := by
    have h := oddRadialEvaluation_eq vanishingCosineBranch (fun m ↦ B.swirl m l) β
    simpa only [oddRadialEvaluation, oddRadialMode_of_ne_zero vanishingCosineBranch_ne_zero,
      radialEvaluation, radialMode, ite_true, LinearMap.coe_mk, AddHom.coe_mk] using h
  simp only [swirlTrig, swirlTable, eval_sum, eval_monomial, swirlComponent, trigMode_zero,
    trigMode_one, Algebra.algebraMap_self, RingHom.id_apply]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have h : (∑ m : Fin M, B.swirl m l * vanishingCosineMode m β) * evenSineMode l θ =
      (∑ k : Fin (M + 1), radialCosineCoefficients vanishingCosineBranch
        (fun m ↦ B.swirl m l) k * oddCosineMode k β) * evenSineMode l θ := by
    rw [hcol l β]
  simp only [Finset.sum_mul] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [oddCosineMode, evenSineMode]
  push_cast
  ring

/-- The pressure table evaluates to the stored compactified pressure. -/
theorem eval_pressureTrig (β θ : ℝ) : B.pressureTrig.eval β θ = B.compactifiedPressure β θ := by
  simp only [pressureTrig, pressureTable, eval_sum, eval_monomial, compactifiedPressure,
    evenSineMode, trigMode_zero, trigMode_one, Algebra.algebraMap_self, RingHom.id_apply]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  push_cast
  ring

/-! ### The field of the tables -/

/-- The spherical velocity is the compactified profile of the velocity tables. -/
theorem sphericalVelocity_eq_compactifiedProfile :
    B.sphericalVelocity = compactifiedProfile B.scale (profile B.velocityTrig) := by
  funext r θ k
  fin_cases k <;>
    simp [sphericalVelocity, compactifiedProfile, profile, velocityTrig,
      eval_radialTrig, eval_polarTrig, eval_swirlTrig]

/-- The stored physical pressure is the compactified profile of the pressure table. -/
theorem physicalPressure_eq_compactifiedProfile :
    B.physicalPressure = compactifiedProfile B.scale (pressureProfile B.pressureTrig) := by
  funext r θ
  simp [physicalPressure, compactifiedProfile, pressureProfile, eval_pressureTrig]

/-- At a point of positive radius the Cartesian velocity has the frame components of the
compactified profile. -/
theorem cartesianVelocity_point_eq_frameVector {r : ℝ} (hr : 0 < r) (θ φ : ℝ) :
    B.cartesianVelocity (point r θ φ) =
      frameVector θ φ (compactifiedProfile B.scale (profile B.velocityTrig) r θ) := by
  rw [B.cartesianVelocity_point hr, frameVector_apply, ← sphericalVelocity_eq_compactifiedProfile]

/-- Off the symmetry axis the Cartesian field agrees, near the point, with the axisymmetric
field of its velocity tables. -/
theorem cartesianVelocity_eventuallyEq {x : ℝ^3} (hx : x ∉ symmetryAxis) :
    B.cartesianVelocity =ᶠ[𝓝 x] field B.scale B.velocityTrig :=
  eventuallyEq_axisymmetricField (fun _ θ φ hr _ ↦ B.cartesianVelocity_point_eq_frameVector hr θ φ)
    hx

/-- Off the symmetry axis the stored Cartesian pressure agrees, near the point, with the
axisymmetric function of its pressure table. -/
theorem cartesianPressure_eventuallyEq {x : ℝ^3} (hx : x ∉ symmetryAxis) :
    B.cartesianPressure =ᶠ[𝓝 x] pressureField B.scale B.pressureTrig :=
  eventuallyEq_axisymmetricFunction (fun _ θ _ hr _ ↦ by
    rw [B.cartesianPressure_point hr, physicalPressure_eq_compactifiedProfile]) hx

/-! ### Supports and parities -/

/-- The velocity tables have no sines in `β`. -/
theorem velocityTrig_coeff_sin_β (c : Fin 3) (j : Fin 2) (k : Fin (2 * M + 3 + 1))
    (l : Fin (2 * L + 1)) : (B.velocityTrig c).coeff 1 j k l = 0 := by
  fin_cases c <;>
    simp [velocityTrig, radialTrig, polarTrig, swirlTrig, radialTable, polarTable, swirlTable,
      coeff_sum, monomial]

/-- The radial table has no sines in `θ`. -/
theorem radialTrig_coeff_sin_θ (i : Fin 2) (k : Fin (2 * M + 3 + 1)) (l : Fin (2 * L + 1)) :
    B.radialTrig.coeff i 1 k l = 0 := by
  simp [radialTrig, radialTable, coeff_sum, monomial]

/-- The polar table has no cosines in `θ`. -/
theorem polarTrig_coeff_cos_θ (i : Fin 2) (k : Fin (2 * M + 3 + 1)) (l : Fin (2 * L + 1)) :
    B.polarTrig.coeff i 0 k l = 0 := by
  simp [polarTrig, polarTable, coeff_sum, monomial]

/-- The swirl table has no cosines in `θ`. -/
theorem swirlTrig_coeff_cos_θ (i : Fin 2) (k : Fin (2 * M + 3 + 1)) (l : Fin (2 * L + 1)) :
    B.swirlTrig.coeff i 0 k l = 0 := by
  simp [swirlTrig, swirlTable, coeff_sum, monomial]

/-- The radial table is even in `β` about `0`. -/
theorem radialTrig_isEvenAtβ_zero : B.radialTrig.IsEvenAtβ 0 :=
  IsEvenAtβ.sum _ fun _ _ ↦ IsEvenAtβ.sum _ fun _ _ ↦ IsEvenAtβ.sum _ fun _ _ ↦
    isEvenAtβ_zero_monomial _ rfl

/-- The radial table is odd in `β` about `π/2`. -/
theorem radialTrig_isOddAtβ_pi_div_two : B.radialTrig.IsOddAtβ (Real.pi / 2) :=
  IsOddAtβ.sum _ fun _ _ ↦ IsOddAtβ.sum _ fun _ _ ↦ IsOddAtβ.sum _ fun _ _ ↦
    isOddAtβ_pi_div_two_monomial _ (Nat.odd_iff.mpr (by simp))

/-- The radial table is even in `θ` about `0`. -/
theorem radialTrig_isEvenAtθ_zero : B.radialTrig.IsEvenAtθ 0 :=
  IsEvenAtθ.sum _ fun _ _ ↦ IsEvenAtθ.sum _ fun _ _ ↦ IsEvenAtθ.sum _ fun _ _ ↦
    isEvenAtθ_zero_monomial _ rfl

/-- The radial table is odd in `θ` about `π/2`. -/
theorem radialTrig_isOddAtθ_pi_div_two : B.radialTrig.IsOddAtθ (Real.pi / 2) :=
  IsOddAtθ.sum _ fun _ _ ↦ IsOddAtθ.sum _ fun _ _ ↦ IsOddAtθ.sum _ fun _ _ ↦
    isOddAtθ_pi_div_two_monomial _ (Nat.odd_iff.mpr (by simp))

/-- The polar table is even in `β` about `0`. -/
theorem polarTrig_isEvenAtβ_zero : B.polarTrig.IsEvenAtβ 0 :=
  IsEvenAtβ.sum _ fun _ _ ↦ IsEvenAtβ.sum _ fun _ _ ↦ IsEvenAtβ.sum _ fun _ _ ↦
    isEvenAtβ_zero_monomial _ rfl

/-- The polar table is odd in `β` about `π/2`. -/
theorem polarTrig_isOddAtβ_pi_div_two : B.polarTrig.IsOddAtβ (Real.pi / 2) :=
  IsOddAtβ.sum _ fun _ _ ↦ IsOddAtβ.sum _ fun _ _ ↦ IsOddAtβ.sum _ fun _ _ ↦
    isOddAtβ_pi_div_two_monomial _ (Nat.odd_iff.mpr (by simp))

/-- The polar table is odd in `θ` about `0`. -/
theorem polarTrig_isOddAtθ_zero : B.polarTrig.IsOddAtθ 0 :=
  IsOddAtθ.sum _ fun _ _ ↦ IsOddAtθ.sum _ fun _ _ ↦ IsOddAtθ.sum _ fun _ _ ↦
    isOddAtθ_zero_monomial _ rfl

/-- The polar table is even in `θ` about `π/2`. -/
theorem polarTrig_isEvenAtθ_pi_div_two : B.polarTrig.IsEvenAtθ (Real.pi / 2) :=
  IsEvenAtθ.sum _ fun _ _ ↦ IsEvenAtθ.sum _ fun _ _ ↦ IsEvenAtθ.sum _ fun _ _ ↦
    isEvenAtθ_pi_div_two_monomial _ (Nat.even_iff.mpr (by simp; omega))

/-- The swirl table is even in `β` about `0`. -/
theorem swirlTrig_isEvenAtβ_zero : B.swirlTrig.IsEvenAtβ 0 :=
  IsEvenAtβ.sum _ fun _ _ ↦ IsEvenAtβ.sum _ fun _ _ ↦ isEvenAtβ_zero_monomial _ rfl

/-- The swirl table is odd in `β` about `π/2`. -/
theorem swirlTrig_isOddAtβ_pi_div_two : B.swirlTrig.IsOddAtβ (Real.pi / 2) :=
  IsOddAtβ.sum _ fun _ _ ↦ IsOddAtβ.sum _ fun _ _ ↦
    isOddAtβ_pi_div_two_monomial _ (Nat.odd_iff.mpr (by simp))

/-- The swirl table is odd in `θ` about `0`. -/
theorem swirlTrig_isOddAtθ_zero : B.swirlTrig.IsOddAtθ 0 :=
  IsOddAtθ.sum _ fun _ _ ↦ IsOddAtθ.sum _ fun _ _ ↦ isOddAtθ_zero_monomial _ rfl

/-- The swirl table is odd in `θ` about `π/2`. -/
theorem swirlTrig_isOddAtθ_pi_div_two : B.swirlTrig.IsOddAtθ (Real.pi / 2) :=
  IsOddAtθ.sum _ fun _ _ ↦ IsOddAtθ.sum _ fun _ _ ↦
    isOddAtθ_pi_div_two_monomial _ (Nat.odd_iff.mpr (by simp; omega))

/-- The pressure table is odd in `β` about `0`. -/
theorem pressureTrig_isOddAtβ_zero : B.pressureTrig.IsOddAtβ 0 :=
  IsOddAtβ.sum _ fun _ _ ↦ IsOddAtβ.sum _ fun _ _ ↦ isOddAtβ_zero_monomial _ rfl

/-- The pressure table is odd in `β` about `π/2`. -/
theorem pressureTrig_isOddAtβ_pi_div_two : B.pressureTrig.IsOddAtβ (Real.pi / 2) :=
  IsOddAtβ.sum _ fun _ _ ↦ IsOddAtβ.sum _ fun _ _ ↦
    isOddAtβ_pi_div_two_monomial _ (Nat.odd_iff.mpr (by simp; omega))

/-- The pressure table is even in `θ` about `0`. -/
theorem pressureTrig_isEvenAtθ_zero : B.pressureTrig.IsEvenAtθ 0 :=
  IsEvenAtθ.sum _ fun _ _ ↦ IsEvenAtθ.sum _ fun _ _ ↦ isEvenAtθ_zero_monomial _ rfl

/-- The pressure table is odd in `θ` about `π/2`. -/
theorem pressureTrig_isOddAtθ_pi_div_two : B.pressureTrig.IsOddAtθ (Real.pi / 2) :=
  IsOddAtθ.sum _ fun _ _ ↦ IsOddAtθ.sum _ fun _ _ ↦
    isOddAtθ_pi_div_two_monomial _ (Nat.odd_iff.mpr (by simp))

end OddCoefficients

/-! ### Rational arrays -/

/-- The field of rational arrays with a rational scale. -/
def OddCoefficients.ofRational (scale : ℚ) (radial swirl pressure : Fin M → Fin L → ℚ) :
    OddCoefficients M L where
  scale := scale
  radial m l := radial m l
  swirl m l := swirl m l
  pressure m l := pressure m l

end NavierStokes.Nonuniqueness.FiniteRank
