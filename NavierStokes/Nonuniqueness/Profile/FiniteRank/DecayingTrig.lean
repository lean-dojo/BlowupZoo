/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.CandidateTrig
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Candidate

/-!
# Decaying finite-rank fields as trigonometric tables in `(β, θ)`

The three compactified velocity components of a decaying finite-rank field are trigonometric
polynomials in the compactified radius `β` and the polar angle `θ`, with the radial family
`sin ((2m+2) β)` of every velocity component in place of the profile's `sin ((2m+1) β)`:

* `radialTable a`: modes `sin ((2m+2) β) cos (2jθ)`, the even sines times the cosine series of
  the even Legendre polynomials (`evenAngularConversion`);
* `polarTable a`: modes `sin ((2m+2) β) sin (2jθ)`, applied to the overwritten polar array;
* `swirlTable a`: modes `sin ((2m+2) β) sin ((2l+1) θ)`.

The tables are defined over any field. For a field `B` the real tables `radialTrig`,
`polarTrig`, `swirlTrig` take the values `radialComponent`, `polarComponent` and `swirlComponent`
at every `(β, θ)`. The velocity tables `velocityTrig` avoid the modes divided by in the operator
tables (`velocityTrig_supported`); every table is odd in `β` about `0` and about `π/2`, and has
the angular parities of the profile. The pressure has the profile's layout and is read through
`DecayingCoefficients.pressureCoefficients`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank

open PDE.Analysis PDE.Analysis.TrigPoly2
open NavierStokes.SpectralProfile (evenAngularConversion scalarAngularBasis polarAngularBasis
  oddSineMode)
open NavierStokes.SpectralProfile.Eigenpair (radialEvaluation evenSineMode evenSineBranch
  radialMode_evenSineBranch)
open scoped BigOperators

variable {M L : ℕ}

namespace DecayingTrig

variable {R : Type} [Field R]

/-- The table of `∑_{m, l, j} a m l · conv l j · sin ((2m+2) β) cos (2jθ)`. -/
def radialTable (a : Fin M → Fin L → R) : TrigPoly2 (2 * M + 2) (2 * L) R :=
  ∑ l : Fin L, ∑ m : Fin M, ∑ j : Fin (L + 1),
    monomial 1 0 ⟨2 * m + 2, by omega⟩ ⟨2 * j, by omega⟩
      (a m l * (evenAngularConversion L l j : R))

/-- The table of `∑_{m, l, j} a m l · 2j conv l j · sin ((2m+2) β) sin (2jθ)`. -/
def polarTable (a : Fin (M + 1) → Fin L → R) : TrigPoly2 (2 * M + 2) (2 * L) R :=
  ∑ l : Fin L, ∑ m : Fin (M + 1), ∑ j : Fin (L + 1),
    monomial 1 1 ⟨2 * m + 2, by omega⟩ ⟨2 * j, by omega⟩
      (a m l * (2 * (j : R) * (evenAngularConversion L l j : R)))

/-- The table of `∑_{m, l} a m l · sin ((2m+2) β) sin ((2l+1) θ)`. -/
def swirlTable (a : Fin M → Fin L → R) : TrigPoly2 (2 * M + 2) (2 * L) R :=
  ∑ m : Fin M, ∑ l : Fin L, monomial 1 1 ⟨2 * m + 2, by omega⟩ ⟨2 * l + 1, by omega⟩ (a m l)

end DecayingTrig

open DecayingTrig
open SpectralProfile.CompactifiedTrig (Supported)

namespace DecayingCoefficients

variable (B : DecayingCoefficients M L)

/-! ### The tables of a decaying field -/

/-- The compactified radial component as a table. -/
def radialTrig : TrigPoly2 (2 * M + 2) (2 * L) ℝ := radialTable B.radial

/-- The compactified polar component as a table, after the polar overwrite. -/
def polarTrig : TrigPoly2 (2 * M + 2) (2 * L) ℝ := polarTable B.overwrittenPolar

/-- The compactified swirl component as a table. -/
def swirlTrig : TrigPoly2 (2 * M + 2) (2 * L) ℝ := swirlTable B.swirl

/-- The velocity tables in frame order: radial, polar, azimuthal. -/
def velocityTrig : Fin 3 → TrigPoly2 (2 * M + 2) (2 * L) ℝ :=
  ![B.radialTrig, B.polarTrig, B.swirlTrig]

private theorem radialEvaluation_evenSine {K : ℕ} (β : ℝ) (c : Fin K → ℝ) :
    radialEvaluation K evenSineBranch β c = ∑ m, c m * Real.sin ((2 * (m : ℝ) + 2) * β) := by
  simp only [radialEvaluation, radialMode_evenSineBranch, evenSineMode, LinearMap.coe_mk,
    AddHom.coe_mk]

/-- The radial table evaluates to the compactified radial component. -/
theorem eval_radialTrig (β θ : ℝ) : B.radialTrig.eval β θ = B.radialComponent β θ := by
  simp only [radialTrig, radialTable, eval_sum, eval_monomial, radialComponent,
    radialEvaluation_evenSine, scalarAngularBasis, Finset.sum_mul_sum, trigMode_one,
    trigMode_zero, Algebra.algebraMap_self, RingHom.id_apply]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  ring

/-- The polar table evaluates to the compactified polar component. -/
theorem eval_polarTrig (β θ : ℝ) : B.polarTrig.eval β θ = B.polarComponent β θ := by
  simp only [polarTrig, polarTable, eval_sum, eval_monomial, polarComponent,
    radialEvaluation_evenSine, polarAngularBasis, Finset.sum_mul_sum, trigMode_one,
    Algebra.algebraMap_self, RingHom.id_apply]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  ring

/-- The swirl table evaluates to the compactified swirl component. -/
theorem eval_swirlTrig (β θ : ℝ) : B.swirlTrig.eval β θ = B.swirlComponent β θ := by
  simp only [swirlTrig, swirlTable, eval_sum, eval_monomial, swirlComponent, evenSineMode,
    oddSineMode, trigMode_one, Algebra.algebraMap_self, RingHom.id_apply]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  push_cast
  ring

/-! ### Supports -/

/-- The radial table has no cosines in `β`. -/
theorem radialTrig_coeff_cos_β (j : Fin 2) (k : Fin (2 * M + 2 + 1)) (l : Fin (2 * L + 1)) :
    B.radialTrig.coeff 0 j k l = 0 := by
  simp [radialTrig, radialTable, coeff_sum, monomial]

/-- The radial table has no sines in `θ`. -/
theorem radialTrig_coeff_sin_θ (i : Fin 2) (k : Fin (2 * M + 2 + 1)) (l : Fin (2 * L + 1)) :
    B.radialTrig.coeff i 1 k l = 0 := by
  simp [radialTrig, radialTable, coeff_sum, monomial]

/-- The polar table has no cosines in `β`. -/
theorem polarTrig_coeff_cos_β (j : Fin 2) (k : Fin (2 * M + 2 + 1)) (l : Fin (2 * L + 1)) :
    B.polarTrig.coeff 0 j k l = 0 := by
  simp [polarTrig, polarTable, coeff_sum, monomial]

/-- The polar table has no cosines in `θ`. -/
theorem polarTrig_coeff_cos_θ (i : Fin 2) (k : Fin (2 * M + 2 + 1)) (l : Fin (2 * L + 1)) :
    B.polarTrig.coeff i 0 k l = 0 := by
  simp [polarTrig, polarTable, coeff_sum, monomial]

/-- The swirl table has no cosines in `β`. -/
theorem swirlTrig_coeff_cos_β (j : Fin 2) (k : Fin (2 * M + 2 + 1)) (l : Fin (2 * L + 1)) :
    B.swirlTrig.coeff 0 j k l = 0 := by
  simp [swirlTrig, swirlTable, coeff_sum, monomial]

/-- The swirl table has no cosines in `θ`. -/
theorem swirlTrig_coeff_cos_θ (i : Fin 2) (k : Fin (2 * M + 2 + 1)) (l : Fin (2 * L + 1)) :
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

/-- The radial table is odd in `β` about `π/2`. -/
theorem radialTrig_isOddAtβ_pi_div_two : B.radialTrig.IsOddAtβ (Real.pi / 2) :=
  IsOddAtβ.sum _ fun _ _ ↦ IsOddAtβ.sum _ fun m _ ↦ IsOddAtβ.sum _ fun _ _ ↦
    isOddAtβ_pi_div_two_monomial _ (Nat.odd_iff.mpr (by simp; omega))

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

/-- The polar table is odd in `β` about `π/2`. -/
theorem polarTrig_isOddAtβ_pi_div_two : B.polarTrig.IsOddAtβ (Real.pi / 2) :=
  IsOddAtβ.sum _ fun _ _ ↦ IsOddAtβ.sum _ fun m _ ↦ IsOddAtβ.sum _ fun _ _ ↦
    isOddAtβ_pi_div_two_monomial _ (Nat.odd_iff.mpr (by simp; omega))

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

/-- The swirl table is odd in `β` about `π/2`. -/
theorem swirlTrig_isOddAtβ_pi_div_two : B.swirlTrig.IsOddAtβ (Real.pi / 2) :=
  IsOddAtβ.sum _ fun m _ ↦ IsOddAtβ.sum _ fun _ _ ↦
    isOddAtβ_pi_div_two_monomial _ (Nat.odd_iff.mpr (by simp; omega))

/-- The swirl table is odd in `θ` about `0`. -/
theorem swirlTrig_isOddAtθ_zero : B.swirlTrig.IsOddAtθ 0 :=
  IsOddAtθ.sum _ fun _ _ ↦ IsOddAtθ.sum _ fun _ _ ↦ isOddAtθ_zero_monomial _ rfl

/-- The swirl table is even in `θ` about `π/2`. -/
theorem swirlTrig_isEvenAtθ_pi_div_two : B.swirlTrig.IsEvenAtθ (Real.pi / 2) :=
  IsEvenAtθ.sum _ fun _ _ ↦ IsEvenAtθ.sum _ fun l _ ↦
    isEvenAtθ_pi_div_two_monomial _ (Nat.even_iff.mpr (by simp; omega))

end DecayingCoefficients

end NavierStokes.Nonuniqueness.FiniteRank
