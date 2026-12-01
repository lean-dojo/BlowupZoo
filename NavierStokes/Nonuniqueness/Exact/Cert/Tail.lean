/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.TrialTail
public import NavierStokes.Nonuniqueness.Exact.Constants.Inputs

/-!
# The spectral tail (4.73) of Hou, Wang and Yang, for both sectors

## Motivation

The constant `K₅` of (4.17) measures what the spectral space `V_N` on the ball `Ω = B(0, 32)`
misses, and (4.73) of arXiv:2509.25116v3 (p. 43) bounds it: for `i = U, v`,
`sup ‖u‖²_{L²(Ω)} / ‖u‖²_{H¹(Ω),η₂} ≤ 0.1024` over the fields `u` that are `L²`-orthogonal to
`V_N^i`. Is this proved, and for which fields?

## The idea

It is, for every divergence-free field of `H¹(Ω)³` in the symmetry class of the sector. `V_N^i`
is spanned by the Stokes modes of the ball with roots below `100`: 1257 even ones, and 1260 odd
ones of which the first is `e_z`. Level 8 proves that these are all the modes below `100` and
that a field orthogonal to them in the energy `⟨∇u, ∇v⟩ + η ⟨u, v⟩` satisfies
`‖u‖² ≤ (η + (100/32)²)⁻¹ ‖u‖²_{H¹(Ω),η}`. Two things are added here. The paper asks for
`L²`-orthogonality; on a divergence-free field the energy against a mode of root `α` is
`((α/32)² + η)` times the `L²` pairing, so the two orthogonalities agree, which is the paper's
remark that the `L²`-projection onto `V_N` is also an `H¹`-projection (p. 31). And at
`η = η₂ = 0.005` the constant is `1 / 9.770625 = 0.10234…`, below `0.1024`.

The proof of the first point uses one identity for all weights `η` at once: if the energy
against a field `b` is `c (a² + η) I` for every `η`, then comparing `η = 0` and `η = 1` gives
the `L²` pairing `c I`.

## Main results

Scope: all divergence-free fields of `H¹(B(0, 32))³` in the sector; the trial families are the
fixed ones of the paper.

* `sectorEnergyForm_evenBasisField_eq`, `sectorEnergyForm_oddBasisField_eq`: the energy of a
  sector field against a trial function is `((α/32)² + η)` times their `L²` pairing.
* `spectralTail_le_of_energy`: (4.73) for either sector, from a tail bound in the energy.
* `spectralTail_le_even`, `spectralTail_le_odd`: (4.73) for `i = U` and `i = v`, its two instances.

## Relations

The tail bounds are `Ball.even_tail_bound` and `Ball.odd_tail_bound` of level 8, from
`PDE.Fluid.Stokes.Ball.tail_bound` and the completeness of the roots below `100`
(`Ball.exists_evenRoot_eq`, `Ball.exists_oddRoot_eq`). The energy against a mode is
`PDE.Fluid.Stokes.Ball.energyPairing_mode`. With (4.72), `FamilyInputs.Certified.K5_le` of
`Constants/Inputs.lean` gives `K₅ ≤ 4.47 · 0.1024`, the first term of (4.88) and (4.104).
Nothing here depends on the November data: the trial families are those of March.

## What stays open

(4.73) is printed with a supremum over `V`. We state it on the divergence-free fields in the
symmetry class of the sector, where the finite-rank approximation uses it. Without the symmetry
class it fails for `i = U`: the constant field `e_z` has no gradient and is `L²`-orthogonal to
every even trial function, so its ratio is `1 / η₂ = 200`. That `V_N^i` of the paper, in its
Bessel notation, is the span of these trial functions belongs to Section 6.2.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact

open MeasureTheory PDE.Fluid.Stokes.Ball NavierStokes.Nonuniqueness.Ball
  SobolevSpace.GraphSpace
open scoped RealInnerProductSpace Sobolev

/-- If the energy `⟨∇f, ∇b⟩ + η ⟨f, b⟩` of two sector fields is `c (a² + η) I` for every weight
`η`, then it is `(a² + η)` times their `L²` pairing: the cases `η = 0` and `η = 1` give
`⟨f, b⟩ = c I`. -/
theorem sectorEnergyForm_eq_of_forall {odd : Bool} (f b : sectorSubmodule 32 odd) {c a I : ℝ}
    (h : ∀ η : ℝ, sectorEnergyForm 32 η odd f b = c * ((a ^ 2 + η) * I)) (η : ℝ) :
    sectorEnergyForm 32 η odd f b = (a ^ 2 + η) * ⟪ballValueCLM 32 f, ballValueCLM 32 b⟫ := by
  have h0 := h 0
  have h1 := h 1
  rw [sectorEnergyForm_apply] at h0 h1 ⊢
  linear_combination (1 + a ^ 2) * h0 - a ^ 2 * h1

/-- The energy of an even sector field against the even trial function of root `α` is
`((α/32)² + η)` times their `L²` pairing on the ball. -/
theorem sectorEnergyForm_evenBasisField_eq (η : ℝ) (f : sectorSubmodule 32 false)
    (i : Fin 1257) :
    sectorEnergyForm 32 η false f (evenBasisField i) = ((evenRoot i / 32) ^ 2 + η) *
      ⟪ballValueCLM 32 f, ballValueCLM 32 (evenBasisField i)⟫ :=
  sectorEnergyForm_eq_of_forall f (evenBasisField i) (fun η ↦ by
    rw [sectorEnergyForm_evenBasisField, energyPairing_mode (by norm_num) (evenRoot_spec i).2 _
      (mem_sectorSubmodule_iff.mp f.2).1]) η

/-- The energy of an odd sector field against the odd trial function of root `α` is
`((α/32)² + η)` times their `L²` pairing on the ball; the first one is `e_z`, with `α = 0`. -/
theorem sectorEnergyForm_oddBasisField_eq (η : ℝ) (f : sectorSubmodule 32 true)
    (i : Fin 1260) :
    sectorEnergyForm 32 η true f (oddBasisField i) = ((oddRoot i / 32) ^ 2 + η) *
      ⟪ballValueCLM 32 f, ballValueCLM 32 (oddBasisField i)⟫ := by
  by_cases hi : i = 0
  · subst hi
    rw [oddRoot_zero]
    exact sectorEnergyForm_eq_of_forall (c := 1) f (oddBasisField 0) (fun η ↦ by
      rw [sectorEnergyForm_oddBasisField_zero, energyPairing_zeroMode]
      ring) η
  · exact sectorEnergyForm_eq_of_forall f (oddBasisField i) (fun η ↦ by
      rw [sectorEnergyForm_oddBasisField f hi, energyPairing_mode (by norm_num)
        (oddRoot_spec hi).2 _ (mem_sectorSubmodule_iff.mp f.2).1]) η

/-- `(η₂ + (100/32)²)⁻¹ = 1 / 9.770625 ≤ 0.1024`. -/
theorem tail_constant_le : (eta2 + (100 / 32) ^ 2)⁻¹ ≤ (1024 / 10000 : ℝ) := by
  norm_num [eta2]

/-- **(4.73) from a tail bound in the energy**, for either sector and any family `b` of sector
fields: if the energy against each `b i` is a multiple of the `L²` pairing, and energy-orthogonality
to the family gives `‖f‖² ≤ (η₂ + (100/32)²)⁻¹ ‖f‖²_{H¹(Ω),η₂}`, then `L²`-orthogonality to the
family gives `‖f‖²_{L²(Ω)} ≤ 0.1024 ‖f‖²_{H¹(Ω),η₂}`. -/
theorem spectralTail_le_of_energy {odd : Bool} {ι : Type*} (b : ι → sectorSubmodule 32 odd)
    (a : ι → ℝ)
    (hE : ∀ (f : sectorSubmodule 32 odd) (i : ι), sectorEnergyForm 32 eta2 odd f (b i) =
      (a i ^ 2 + eta2) * ⟪ballValueCLM 32 f, ballValueCLM 32 (b i)⟫)
    (htail : ∀ f : sectorSubmodule 32 odd, (∀ i, sectorEnergyForm 32 eta2 odd f (b i) = 0) →
      ‖ballValueCLM 32 f‖ ^ 2 ≤ (eta2 + (100 / 32) ^ 2)⁻¹ * sectorEnergyForm 32 eta2 odd f f)
    (f : sectorSubmodule 32 odd)
    (horth : ∀ i, ⟪ballValueCLM 32 f, ballValueCLM 32 (b i)⟫ = 0) :
    ‖ballValueCLM 32 f‖ ^ 2 ≤
      1024 / 10000 * (‖ballGradientCLM 32 f‖ ^ 2 + eta2 * ‖ballValueCLM 32 f‖ ^ 2) := by
  have h := htail f fun i ↦ by rw [hE, horth, mul_zero]
  rw [sectorEnergyForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact h.trans (mul_le_mul_of_nonneg_right tail_constant_le
    (add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num [eta2]) (sq_nonneg _))))

/-- **(4.73), p. 43, for `i = U`**: a divergence-free even axisymmetric field `f` of
`H¹(B(0, 32))³` that is `L²`-orthogonal to the 1257 even trial functions satisfies
`‖f‖²_{L²(Ω)} ≤ 0.1024 ‖f‖²_{H¹(Ω),η₂}`, with `‖f‖²_{H¹(Ω),η₂} = ‖∇f‖² + η₂ ‖f‖²` as in (1.19)
and `η₂ = 0.005`. -/
theorem spectralTail_le_even (f : sectorSubmodule 32 false)
    (horth : ∀ i, ⟪ballValueCLM 32 f, ballValueCLM 32 (evenBasisField i)⟫ = 0) :
    ‖ballValueCLM 32 f‖ ^ 2 ≤
      1024 / 10000 * (‖ballGradientCLM 32 f‖ ^ 2 + eta2 * ‖ballValueCLM 32 f‖ ^ 2) :=
  spectralTail_le_of_energy evenBasisField (fun i ↦ evenRoot i / 32)
    (sectorEnergyForm_evenBasisField_eq eta2) (even_tail_bound (by norm_num [eta2])) f horth

/-- **(4.73), p. 43, for `i = v`**: a divergence-free odd axisymmetric field `f` of
`H¹(B(0, 32))³` that is `L²`-orthogonal to the 1260 odd trial functions, `e_z` and the 1259
modes below `100`, satisfies `‖f‖²_{L²(Ω)} ≤ 0.1024 ‖f‖²_{H¹(Ω),η₂}`. -/
theorem spectralTail_le_odd (f : sectorSubmodule 32 true)
    (horth : ∀ i, ⟪ballValueCLM 32 f, ballValueCLM 32 (oddBasisField i)⟫ = 0) :
    ‖ballValueCLM 32 f‖ ^ 2 ≤
      1024 / 10000 * (‖ballGradientCLM 32 f‖ ^ 2 + eta2 * ‖ballValueCLM 32 f‖ ^ 2) :=
  spectralTail_le_of_energy oddBasisField (fun i ↦ oddRoot i / 32)
    (sectorEnergyForm_oddBasisField_eq eta2) (odd_tail_bound (by norm_num [eta2])) f horth

end NavierStokes.Nonuniqueness.Exact
