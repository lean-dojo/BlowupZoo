/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CompactifiedTrig
public import NavierStokes.Nonuniqueness.Profile.Candidate

/-!
# The finite candidate as trigonometric tables in `(β, θ)`

The four compactified components of a finite candidate are trigonometric polynomials in the
compactified radius `β` and the polar angle `θ`. The tables are built from coefficient arrays
over any field (`radialTable`, `polarTable`, `swirlTable`, `pressureTable`):

* `radialTable a`: modes `sin ((2m+1) β) cos (2jθ)`, the radial sines times the cosine series of
  the even Legendre polynomials (`evenAngularConversion`);
* `polarTable a`: modes `sin ((2m+1) β) sin (2jθ)`, applied to the overwrite `polarOverwrite`;
* `swirlTable a`: modes `sin ((2m+1) β) sin ((2l+1) θ)`;
* `pressureTable a`: modes `cos ((2m+1) β) cos (2lθ)`.

They commute with ring homomorphisms of the coefficients (`map_radialTable` and its variants),
so the tables of rational arrays map to the real tables of their casts. For a candidate `B` the
real tables `radialTrig`, `polarTrig`, `swirlTrig`, `pressureTrig` take the values
`radialComponent`, `polarComponent`, `swirlComponent` and `compactifiedPressure` at every
`(β, θ)` (`eval_radialTrig` and its variants). The velocity tables `velocityTrig` avoid the modes
of the quotients by `sin β` and `sin θ` (`velocityTrig_supported`), and each table is even or odd
about `0` and about `π/2` in each variable, read off its modes.
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile

open PDE.Analysis PDE.Analysis.TrigPoly2
open scoped BigOperators

variable {M L : ℕ}

namespace CompactifiedTrig

/-! ### Tables of coefficient arrays -/

section Tables

variable {R : Type} [Field R]

/-- The table of `∑_{m, l, j} a m l · conv l j · sin ((2m+1) β) cos (2jθ)`. -/
def radialTable (a : Fin M → Fin L → R) : TrigPoly2 (2 * M + 1) (2 * L) R :=
  ∑ l : Fin L, ∑ m : Fin M, ∑ j : Fin (L + 1),
    monomial 1 0 ⟨2 * m + 1, by omega⟩ ⟨2 * j, by omega⟩
      (a m l * (evenAngularConversion L l j : R))

/-- The table of `∑_{m, l, j} a m l · 2j conv l j · sin ((2m+1) β) sin (2jθ)`. -/
def polarTable (a : Fin (M + 1) → Fin L → R) : TrigPoly2 (2 * M + 1) (2 * L) R :=
  ∑ l : Fin L, ∑ m : Fin (M + 1), ∑ j : Fin (L + 1),
    monomial 1 1 ⟨2 * m + 1, by omega⟩ ⟨2 * j, by omega⟩
      (a m l * (2 * (j : R) * (evenAngularConversion L l j : R)))

/-- The table of `∑_{m, l} a m l · sin ((2m+1) β) sin ((2l+1) θ)`. -/
def swirlTable (a : Fin M → Fin L → R) : TrigPoly2 (2 * M + 1) (2 * L) R :=
  ∑ m : Fin M, ∑ l : Fin L, monomial 1 1 ⟨2 * m + 1, by omega⟩ ⟨2 * l + 1, by omega⟩ (a m l)

/-- The table of `∑_{m, l} a m l · cos ((2m+1) β) cos (2lθ)`. -/
def pressureTable (a : Fin M → Fin L → R) : TrigPoly2 (2 * M + 1) (2 * L) R :=
  ∑ m : Fin M, ∑ l : Fin L, monomial 0 0 ⟨2 * m + 1, by omega⟩ ⟨2 * l, by omega⟩ (a m l)

/-- The rectangular radial divergence matrix of `div_mat(M, "01")` applied to `c`, over any
field. -/
def divergenceCoefficientsOf (c : Fin M → R) : Fin (M + 1) → R :=
  ∑ m, c m • ((3 / 2 : R) • Pi.single m.castSucc 1 +
    (((m : R) + 1) / 2) • Pi.single m.succ 1 - ((m : R) / 2) • Pi.single (lowerRadialIndex m) 1)

/-- The polar overwrite `-(μ_l)⁻¹ div_mat(M, "01") a(·, l)`, over any field. -/
def polarOverwrite (a : Fin M → Fin L → R) (m : Fin (M + 1)) (l : Fin L) : R :=
  -((2 * ((l : ℕ) : R) + 2) * (2 * ((l : ℕ) : R) + 3))⁻¹ *
    divergenceCoefficientsOf (fun k ↦ a k l) m

variable {S : Type} [Field S] (f : R →+* S)

/-- Mapping coefficients commutes with construction of the radial trigonometric table. -/
theorem map_radialTable (a : Fin M → Fin L → R) :
    (radialTable a).map f = radialTable fun m l ↦ f (a m l) := by
  simp [radialTable, TrigPoly2.map_sum]

/-- Mapping coefficients commutes with construction of the polar trigonometric table. -/
theorem map_polarTable (a : Fin (M + 1) → Fin L → R) :
    (polarTable a).map f = polarTable fun m l ↦ f (a m l) := by
  simp [polarTable, TrigPoly2.map_sum, map_ofNat]

/-- Mapping coefficients commutes with construction of the swirl trigonometric table. -/
theorem map_swirlTable (a : Fin M → Fin L → R) :
    (swirlTable a).map f = swirlTable fun m l ↦ f (a m l) := by
  simp [swirlTable, TrigPoly2.map_sum]

/-- Mapping coefficients commutes with construction of the pressure trigonometric table. -/
theorem map_pressureTable (a : Fin M → Fin L → R) :
    (pressureTable a).map f = pressureTable fun m l ↦ f (a m l) := by
  simp [pressureTable, TrigPoly2.map_sum]

/-- The polar overwrite stencil commutes with the coefficient homomorphism. -/
theorem map_polarOverwrite (a : Fin M → Fin L → R) (m : Fin (M + 1)) (l : Fin L) :
    f (polarOverwrite a m l) = polarOverwrite (fun m l ↦ f (a m l)) m l := by
  unfold polarOverwrite divergenceCoefficientsOf
  simp only [Finset.sum_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    _root_.map_mul, _root_.map_neg, map_inv₀, _root_.map_add, _root_.map_sub, map_natCast,
    map_ofNat, _root_.map_sum, map_div₀, Pi.single_apply, apply_ite, _root_.map_one,
    _root_.map_zero]

end Tables

end CompactifiedTrig

open CompactifiedTrig

namespace CandidateCoefficients

variable (B : CandidateCoefficients M L)

/-! ### The tables of a candidate -/

/-- The compactified radial component as a table. -/
def radialTrig : TrigPoly2 (2 * M + 1) (2 * L) ℝ := radialTable B.radial

/-- The compactified polar component as a table, after the polar overwrite. -/
def polarTrig : TrigPoly2 (2 * M + 1) (2 * L) ℝ := polarTable B.overwrittenPolar

/-- The compactified swirl component as a table. -/
def swirlTrig : TrigPoly2 (2 * M + 1) (2 * L) ℝ := swirlTable B.swirl

/-- The stored compactified pressure as a table. -/
def pressureTrig : TrigPoly2 (2 * M + 1) (2 * L) ℝ := pressureTable B.pressure

/-- The velocity tables in frame order: radial, polar, azimuthal. -/
def velocityTrig : Fin 3 → TrigPoly2 (2 * M + 1) (2 * L) ℝ :=
  ![B.radialTrig, B.polarTrig, B.swirlTrig]

/-- The overwritten polar coefficients are the field-generic overwrite of the radial array. -/
theorem overwrittenPolar_eq : B.overwrittenPolar = polarOverwrite B.radial := by
  funext m l
  simp only [overwrittenPolar, polarCoefficients, divergenceCoefficients, divergenceColumn,
    polarOverwrite, divergenceCoefficientsOf, evenAngularEigenvalue, Pi.smul_apply, smul_eq_mul,
    neg_mul]

/-- The radial table evaluates to the compactified radial component. -/
theorem eval_radialTrig (β θ : ℝ) : B.radialTrig.eval β θ = B.radialComponent β θ := by
  simp only [radialTrig, radialTable, eval_sum, eval_monomial, radialComponent,
    oddSineEvaluation, scalarAngularBasis, oddSineMode, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.sum_mul_sum, trigMode_one, trigMode_zero, Algebra.algebraMap_self, RingHom.id_apply]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  ring

/-- The polar table evaluates to the compactified polar component. -/
theorem eval_polarTrig (β θ : ℝ) : B.polarTrig.eval β θ = B.polarComponent β θ := by
  simp only [polarTrig, polarTable, eval_sum, eval_monomial, polarComponent, oddSineEvaluation,
    polarAngularBasis, oddSineMode, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul_sum,
    trigMode_one, Algebra.algebraMap_self, RingHom.id_apply]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  ring

/-- The swirl table evaluates to the compactified swirl component. -/
theorem eval_swirlTrig (β θ : ℝ) : B.swirlTrig.eval β θ = B.swirlComponent β θ := by
  simp only [swirlTrig, swirlTable, eval_sum, eval_monomial, swirlComponent, oddSineMode,
    trigMode_one, Algebra.algebraMap_self, RingHom.id_apply]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  push_cast
  ring

/-- The pressure table evaluates to the stored compactified pressure. -/
theorem eval_pressureTrig (β θ : ℝ) : B.pressureTrig.eval β θ = B.compactifiedPressure β θ := by
  simp only [pressureTrig, pressureTable, eval_sum, eval_monomial, compactifiedPressure,
    trigMode_zero, Algebra.algebraMap_self, RingHom.id_apply]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  push_cast
  ring

/-! ### Supports -/

/-- The radial table has no cosines in `β`. -/
theorem radialTrig_coeff_cos_β (j : Fin 2) (k : Fin (2 * M + 1 + 1)) (l : Fin (2 * L + 1)) :
    B.radialTrig.coeff 0 j k l = 0 := by
  simp [radialTrig, radialTable, coeff_sum, monomial]

/-- The radial table has no sines in `θ`. -/
theorem radialTrig_coeff_sin_θ (i : Fin 2) (k : Fin (2 * M + 1 + 1)) (l : Fin (2 * L + 1)) :
    B.radialTrig.coeff i 1 k l = 0 := by
  simp [radialTrig, radialTable, coeff_sum, monomial]

/-- The polar table has no cosines in `β`. -/
theorem polarTrig_coeff_cos_β (j : Fin 2) (k : Fin (2 * M + 1 + 1)) (l : Fin (2 * L + 1)) :
    B.polarTrig.coeff 0 j k l = 0 := by
  simp [polarTrig, polarTable, coeff_sum, monomial]

/-- The polar table has no cosines in `θ`. -/
theorem polarTrig_coeff_cos_θ (i : Fin 2) (k : Fin (2 * M + 1 + 1)) (l : Fin (2 * L + 1)) :
    B.polarTrig.coeff i 0 k l = 0 := by
  simp [polarTrig, polarTable, coeff_sum, monomial]

/-- The swirl table has no cosines in `β`. -/
theorem swirlTrig_coeff_cos_β (j : Fin 2) (k : Fin (2 * M + 1 + 1)) (l : Fin (2 * L + 1)) :
    B.swirlTrig.coeff 0 j k l = 0 := by
  simp [swirlTrig, swirlTable, coeff_sum, monomial]

/-- The swirl table has no cosines in `θ`. -/
theorem swirlTrig_coeff_cos_θ (i : Fin 2) (k : Fin (2 * M + 1 + 1)) (l : Fin (2 * L + 1)) :
    B.swirlTrig.coeff i 0 k l = 0 := by
  simp [swirlTrig, swirlTable, coeff_sum, monomial]

/-- The velocity tables admit the quotients by `sin β` and `sin θ` of the operator tables. -/
theorem velocityTrig_supported : Supported B.velocityTrig where
  coeff_cos_β c j k l := by
    fin_cases c
    exacts [B.radialTrig_coeff_cos_β j k l, B.polarTrig_coeff_cos_β j k l,
      B.swirlTrig_coeff_cos_β j k l]
  radial_coeff_sin_θ := B.radialTrig_coeff_sin_θ
  polar_coeff_cos_θ := B.polarTrig_coeff_cos_θ
  swirl_coeff_cos_θ := B.swirlTrig_coeff_cos_θ

/-! ### Parities of the base tables -/

/-- The radial table is odd in `β` about `0`. -/
theorem radialTrig_isOddAtβ_zero : B.radialTrig.IsOddAtβ 0 :=
  IsOddAtβ.sum _ fun _ _ ↦ IsOddAtβ.sum _ fun _ _ ↦ IsOddAtβ.sum _ fun _ _ ↦
    isOddAtβ_zero_monomial _ rfl

/-- The radial table is even in `β` about `π/2`. -/
theorem radialTrig_isEvenAtβ_pi_div_two : B.radialTrig.IsEvenAtβ (Real.pi / 2) :=
  IsEvenAtβ.sum _ fun _ _ ↦ IsEvenAtβ.sum _ fun m _ ↦ IsEvenAtβ.sum _ fun _ _ ↦
    isEvenAtβ_pi_div_two_monomial _ (Nat.even_iff.mpr (by simp; omega))

/-- The radial table is even in `θ` about `0`. -/
theorem radialTrig_isEvenAtθ_zero : B.radialTrig.IsEvenAtθ 0 :=
  IsEvenAtθ.sum _ fun _ _ ↦ IsEvenAtθ.sum _ fun _ _ ↦ IsEvenAtθ.sum _ fun _ _ ↦
    isEvenAtθ_zero_monomial _ rfl

/-- The radial table is even in `θ` about `π/2`. -/
theorem radialTrig_isEvenAtθ_pi_div_two : B.radialTrig.IsEvenAtθ (Real.pi / 2) :=
  IsEvenAtθ.sum _ fun _ _ ↦ IsEvenAtθ.sum _ fun _ _ ↦ IsEvenAtθ.sum _ fun j _ ↦
    isEvenAtθ_pi_div_two_monomial _ (Nat.even_iff.mpr (by simp))

/-- The polar table is odd in `β` about `0`. -/
theorem polarTrig_isOddAtβ_zero : B.polarTrig.IsOddAtβ 0 :=
  IsOddAtβ.sum _ fun _ _ ↦ IsOddAtβ.sum _ fun _ _ ↦ IsOddAtβ.sum _ fun _ _ ↦
    isOddAtβ_zero_monomial _ rfl

/-- The polar table is even in `β` about `π/2`. -/
theorem polarTrig_isEvenAtβ_pi_div_two : B.polarTrig.IsEvenAtβ (Real.pi / 2) :=
  IsEvenAtβ.sum _ fun _ _ ↦ IsEvenAtβ.sum _ fun m _ ↦ IsEvenAtβ.sum _ fun _ _ ↦
    isEvenAtβ_pi_div_two_monomial _ (Nat.even_iff.mpr (by simp; omega))

/-- The polar table is odd in `θ` about `0`. -/
theorem polarTrig_isOddAtθ_zero : B.polarTrig.IsOddAtθ 0 :=
  IsOddAtθ.sum _ fun _ _ ↦ IsOddAtθ.sum _ fun _ _ ↦ IsOddAtθ.sum _ fun _ _ ↦
    isOddAtθ_zero_monomial _ rfl

/-- The polar table is odd in `θ` about `π/2`. -/
theorem polarTrig_isOddAtθ_pi_div_two : B.polarTrig.IsOddAtθ (Real.pi / 2) :=
  IsOddAtθ.sum _ fun _ _ ↦ IsOddAtθ.sum _ fun _ _ ↦ IsOddAtθ.sum _ fun j _ ↦
    isOddAtθ_pi_div_two_monomial _ (Nat.odd_iff.mpr (by simp))

/-- The swirl table is odd in `β` about `0`. -/
theorem swirlTrig_isOddAtβ_zero : B.swirlTrig.IsOddAtβ 0 :=
  IsOddAtβ.sum _ fun _ _ ↦ IsOddAtβ.sum _ fun _ _ ↦ isOddAtβ_zero_monomial _ rfl

/-- The swirl table is even in `β` about `π/2`. -/
theorem swirlTrig_isEvenAtβ_pi_div_two : B.swirlTrig.IsEvenAtβ (Real.pi / 2) :=
  IsEvenAtβ.sum _ fun m _ ↦ IsEvenAtβ.sum _ fun _ _ ↦
    isEvenAtβ_pi_div_two_monomial _ (Nat.even_iff.mpr (by simp; omega))

/-- The swirl table is odd in `θ` about `0`. -/
theorem swirlTrig_isOddAtθ_zero : B.swirlTrig.IsOddAtθ 0 :=
  IsOddAtθ.sum _ fun _ _ ↦ IsOddAtθ.sum _ fun _ _ ↦ isOddAtθ_zero_monomial _ rfl

/-- The swirl table is even in `θ` about `π/2`. -/
theorem swirlTrig_isEvenAtθ_pi_div_two : B.swirlTrig.IsEvenAtθ (Real.pi / 2) :=
  IsEvenAtθ.sum _ fun _ _ ↦ IsEvenAtθ.sum _ fun l _ ↦
    isEvenAtθ_pi_div_two_monomial _ (Nat.even_iff.mpr (by simp; omega))

/-- The pressure table is even in `β` about `0`. -/
theorem pressureTrig_isEvenAtβ_zero : B.pressureTrig.IsEvenAtβ 0 :=
  IsEvenAtβ.sum _ fun _ _ ↦ IsEvenAtβ.sum _ fun _ _ ↦ isEvenAtβ_zero_monomial _ rfl

/-- The pressure table is odd in `β` about `π/2`. -/
theorem pressureTrig_isOddAtβ_pi_div_two : B.pressureTrig.IsOddAtβ (Real.pi / 2) :=
  IsOddAtβ.sum _ fun m _ ↦ IsOddAtβ.sum _ fun _ _ ↦
    isOddAtβ_pi_div_two_monomial _ (Nat.odd_iff.mpr (by simp))

/-- The pressure table is even in `θ` about `0`. -/
theorem pressureTrig_isEvenAtθ_zero : B.pressureTrig.IsEvenAtθ 0 :=
  IsEvenAtθ.sum _ fun _ _ ↦ IsEvenAtθ.sum _ fun _ _ ↦ isEvenAtθ_zero_monomial _ rfl

/-- The pressure table is even in `θ` about `π/2`. -/
theorem pressureTrig_isEvenAtθ_pi_div_two : B.pressureTrig.IsEvenAtθ (Real.pi / 2) :=
  IsEvenAtθ.sum _ fun _ _ ↦ IsEvenAtθ.sum _ fun l _ ↦
    isEvenAtθ_pi_div_two_monomial _ (Nat.even_iff.mpr (by simp))

end CandidateCoefficients

end NavierStokes.SpectralProfile
