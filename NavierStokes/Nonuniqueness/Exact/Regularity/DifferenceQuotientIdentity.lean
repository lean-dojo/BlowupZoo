/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Regularity.FarFieldAsymptotics
public import PDE.Spaces.Sobolev.Calculus.DifferenceQuotient.Pointwise
import Mathlib.MeasureTheory.Function.L2Space
import PDE.Analysis.MeasureTheory.Integral.CollarEstimate
import PDE.Analysis.MeasureTheory.Lp.SymbolDecay
import PDE.FDeriv.Calculus
import PDE.FDeriv.PartialDeriv.Regularity
import PDE.FDeriv.PartialDeriv.Smooth
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates
import PDE.Analysis.Integration.CompactByPartsCoordinates
import PDE.Analysis.Integration.EnergyIdentity
import PDE.FDeriv.ForwardDifference
import Upstream.PDEAtlas.Spaces.Sobolev.Calculus.DifferenceQuotient.ForwardDifference

/-!
# Equation (2.14) in classical form, for the smooth near field

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, pp. 11-12:

> We can therefore send `R → ∞` and obtain
>
> `‖∇V‖² + ¼ ‖V‖² = ½ ⟨τ_h ∂_ℓ u, V⟩ + ⟨D_h F, V⟩ - ⟨(τ_h W·∇)B_h, V⟩ - ⟨((V + B_h)·∇)W, V⟩`. (2.14)

Here `u = U_near`, `b = U_far`, `W = Ũ = u + b`, `τ_h f(ξ) = f(ξ + h e_ℓ)`,
`D_h f = h⁻¹ (τ_h f - f)`, `V = D_h u` and `B_h = D_h b`.

## Motivation

The identity (2.14) is proved for `u ∈ H¹` in the module `DifferenceQuotient`
(`energy_differenceQuotient_eq`), with weak derivatives and in components. After Proposition 3 the
near field is smooth. Is (2.14) then the identity between the classical derivatives, the norms and
the pairings of the smooth fields? And can it be read off the equation (2.17), which holds at every
point?

## The idea

Two proofs.

The first is the link to `energy_differenceQuotient_eq`. The smooth near field is a member of the
class in `H¹` to which `energy_differenceQuotient_eq` applies. So its components are the
representatives almost everywhere, and its partial derivatives are the weak derivatives almost
everywhere; the same holds after a translation and for difference quotients. Each of the six terms
of the classical form, written in components, is then the term of `energy_differenceQuotient_eq`.

The second works at every point, for any smooth solution of (2.17). Take the difference
quotient of (2.17). The discrete product rule gives `D_h(ξ·∇u) = ξ·∇V + τ_h ∂_ℓ u` and
`D_h(W·∇W) = (τ_h W·∇)(V + B_h) + ((V + B_h)·∇)W`, so `V` solves the self-similar equation with
the drift `τ_h W`, the pressure `D_h P` and the right side
`½ τ_h ∂_ℓ u + D_h F - (τ_h W·∇)B_h - ((V + B_h)·∇)W`. Pair it with `χ_R V` and let `R → ∞`:
the transport by `τ_h W` and the pressure drop out because `V` and `τ_h W` are divergence free,
and `⟨-½ V - ½ ξ·∇V, χ_R V⟩ → ¼ ‖V‖²`. At a fixed `h` every term on the right is the pairing of
two square-integrable fields.

## Main results

* `energy_differenceQuotient_nearField` (scope: all `Ū` with the profile clauses of Assumption 1,
  all divergence-free `U ∈ H¹` such that `Ū + U` is a weak solution, all `ℓ`, all `h ≠ 0`): (2.14)
  for the smooth near field of the paper, with its classical derivatives. It is a corollary of
  `energy_differenceQuotient_eq`.
* `NearFieldEquation.differenceQuotient_equation`,
  `NearFieldEquation.similarityPairing_differenceQuotient` (all triples with
  `NearFieldEquation`, all vectors `a`, all scalars `c`, all points): the equation of
  `V = c (u(· + a) - u)`, with the two discrete product rules of p. 11 at every point, and its
  pairing with `V`.
* `NearFieldEquation.integral_energy_differenceQuotient` (the same triples, vectors and
  scalars): the energy identity of `V`, from the equation at every point.
* `NearFieldEquation.energy_differenceQuotient_eq` (all such triples, all directions `ℓ`, all
  `h ≠ 0`): (2.14) with classical derivatives, for such a triple.

## Readings

This module comes after Proposition 3 and is not used in its proof. The paper derives (2.14)
for `u ∈ H¹`, before `U_near` is known to be smooth, and that is `energy_differenceQuotient_eq` in
the module `DifferenceQuotient`. `energy_differenceQuotient_nearField` states it for the smooth near
field: `‖∇V‖²` is `∫ Σᵢ |∂ᵢV|²` with the Euclidean norm of the vector `∂ᵢV`, the pairings are
integrals of inner products, and `W` is written `u + b`. The theorems of `NearFieldEquation` obtain
the same four terms and coefficients a second time, by the computation at every point that the paper
describes, for every triple `(u, b, P)` in the setting of the proof of Proposition 4, every
step vector and every scalar; no other theorem uses them. The identity holds for every `h ≠ 0`;
the paper takes `0 < h < 1`.

## Relations

`energy_differenceQuotient_nearField` uses `energy_differenceQuotient_eq`,
`integrable_energy_differenceQuotient`, `exists_nearField`, `smoothProfile_ae_eq`,
`NavierStokes.Stationary.gradientRepresentative_ae_eq_partialDeriv`,
`NavierStokes.Stationary.gradientRepresentative_differenceQuotient_ae`,
`NavierStokes.Stationary.representative_differenceQuotient_ae` and
`PDE.Analysis.fderiv_apply_component`. The theorems of `NearFieldEquation` use
`nearField_strong_pressure`, `PDE.hasFDerivAt_smul_comp_add_sub`, `PDE.laplacian_smul_comp_add_sub`,
`PDE.divergence_smul_comp_add_sub`, `PDE.Analysis.integral_energy_eq_of_similarityPairing` and
`MeasureTheory.integrable_inner_of_memLp_two`. `NearFieldEquation.energy_differenceQuotient_eq` is
`NearFieldEquation.integral_energy_differenceQuotient` for the step `a = h e_ℓ` and the scalar
`c = h⁻¹`; with `exists_nearFieldEquation` it gives the statement of
`energy_differenceQuotient_nearField` a second time.

## What stays open

Nothing here.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open PDE.Analysis
open SobolevSpace.GraphSpace.DifferenceQuotient (coordinateStep forwardDifference)
open scoped ContDiff Topology InnerProductSpace Gradient Sobolev SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

/-- Difference quotients `y ↦ c (f(y + a) - f(y))` of a square-integrable map are square
integrable. -/
private theorem memLp_two_smul_comp_add_sub {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ^3 → F} (hf : MemLp f 2 volume) (a : ℝ^3) (c : ℝ) :
    MemLp (fun y ↦ c • (f (y + a) - f y)) 2 volume :=
  ((hf.comp_measurePreserving (measurePreserving_add_right volume a)).sub hf).const_smul c

/-- The pairing of `½ g₁ + g₂ - g₃ - g₄` with `V` is integrable when the five fields are square
integrable, and its integral is the same combination of the four pairings. -/
private theorem integral_inner_combination {g₁ g₂ g₃ g₄ V : ℝ^3 → ℝ^3}
    (h₁ : MemLp g₁ 2 volume) (h₂ : MemLp g₂ 2 volume) (h₃ : MemLp g₃ 2 volume)
    (h₄ : MemLp g₄ 2 volume) (hV : MemLp V 2 volume) :
    Integrable (fun x ↦ ⟪(1 / 2 : ℝ) • g₁ x + g₂ x - g₃ x - g₄ x, V x⟫_ℝ) ∧
      (∫ x, ⟪(1 / 2 : ℝ) • g₁ x + g₂ x - g₃ x - g₄ x, V x⟫_ℝ) =
        (1 / 2 : ℝ) * (∫ x, ⟪g₁ x, V x⟫_ℝ) + (∫ x, ⟪g₂ x, V x⟫_ℝ) - (∫ x, ⟪g₃ x, V x⟫_ℝ) -
          ∫ x, ⟪g₄ x, V x⟫_ℝ := by
  have i₁ := integrable_inner_of_memLp_two h₁ hV
  have i₂ := integrable_inner_of_memLp_two h₂ hV
  have i₃ := integrable_inner_of_memLp_two h₃ hV
  have i₄ := integrable_inner_of_memLp_two h₄ hV
  have e : ∀ x, ⟪(1 / 2 : ℝ) • g₁ x + g₂ x - g₃ x - g₄ x, V x⟫_ℝ =
      (1 / 2 : ℝ) * ⟪g₁ x, V x⟫_ℝ + ⟪g₂ x, V x⟫_ℝ - ⟪g₃ x, V x⟫_ℝ - ⟪g₄ x, V x⟫_ℝ := fun x ↦ by
    rw [inner_sub_left, inner_sub_left, inner_add_left, real_inner_smul_left]
  have i₁₂ : Integrable fun x ↦ (1 / 2 : ℝ) * ⟪g₁ x, V x⟫_ℝ + ⟪g₂ x, V x⟫_ℝ :=
    (i₁.const_mul _).add i₂
  have i₁₂₃ : Integrable fun x ↦
      (1 / 2 : ℝ) * ⟪g₁ x, V x⟫_ℝ + ⟪g₂ x, V x⟫_ℝ - ⟪g₃ x, V x⟫_ℝ := i₁₂.sub i₃
  have i : Integrable fun x ↦
      (1 / 2 : ℝ) * ⟪g₁ x, V x⟫_ℝ + ⟪g₂ x, V x⟫_ℝ - ⟪g₃ x, V x⟫_ℝ - ⟪g₄ x, V x⟫_ℝ :=
    i₁₂₃.sub i₄
  refine ⟨i.congr (.of_forall fun x ↦ (e x).symm), ?_⟩
  rw [integral_congr_ae (.of_forall e), integral_sub i₁₂₃ i₄, integral_sub i₁₂ i₃,
    integral_add (i₁.const_mul _) i₂, integral_const_mul]

namespace NearFieldEquation

variable {u b : ℝ^3 → ℝ^3} {P : ℝ^3 → ℝ} {M : ℝ} (D : NearFieldEquation u b P M)
include D

/-- **The difference quotient of (2.17)** (p. 11, "the discrete product rule gives the
identities `D_h(ξ·∇u) = ξ·∇V + τ_h ∂_ℓ u` and
`D_h(W·∇W) = (τ_h W·∇)(V + B_h) + ((V + B_h)·∇)W`"). For a vector `a` and a scalar `c`, the
field `V = c (u(· + a) - u)` satisfies at every point

`-½ V - ½ ξ·∇V + (τW·∇)V - ΔV = ½ c (a·∇u)(· + a) + D F - (τW·∇)B - ((V + B)·∇)W - ∇(D P)`,

with `τW = W(· + a)`, `B = c (b(· + a) - b)`, `D F = c (F(· + a) - F)` and
`∇(D P) = c (∇P(· + a) - ∇P)`. It is (2.17) at `ξ + a` minus (2.17) at `ξ`, times `c`: every
derivative commutes with the translation, and the drift `ξ·∇` leaves the term
`c (a·∇u)(ξ + a)`. -/
theorem differenceQuotient_equation (a : ℝ^3) (c : ℝ) (x : ℝ^3) :
    (-(1 / 2) : ℝ) • (c • (u (x + a) - u x)) -
        (1 / 2 : ℝ) • fderiv ℝ (fun y ↦ c • (u (y + a) - u y)) x x +
        fderiv ℝ (fun y ↦ c • (u (y + a) - u y)) x (u (x + a) + b (x + a)) -
        PDE.laplacian (fun y ↦ c • (u (y + a) - u y)) x =
      (1 / 2 : ℝ) • (c • fderiv ℝ u (x + a) a) + c • (forcing b (x + a) - forcing b x) -
        fderiv ℝ (fun y ↦ c • (b (y + a) - b y)) x (u (x + a) + b (x + a)) -
        fderiv ℝ (fun y ↦ u y + b y) x (c • (u (x + a) - u x) + c • (b (x + a) - b x)) -
        c • (gradient P (x + a) - gradient P x) := by
  have hu1 : Differentiable ℝ u := D.contDiff_u.differentiable (by simp)
  have hb1 : Differentiable ℝ b := D.contDiff_b.differentiable (by simp)
  have hu2 : ContDiff ℝ 2 u := D.contDiff_u.of_le (by simp)
  have hb2 : ContDiff ℝ 2 b := D.contDiff_b.of_le (by simp)
  have hD : ∀ y, fderiv ℝ (fun z ↦ u z + b z) y = fderiv ℝ u y + fderiv ℝ b y := fun y ↦
    fderiv_fun_add (hu1 y) (hb1 y)
  have eV : fderiv ℝ (fun y ↦ c • (u (y + a) - u y)) x =
      c • (fderiv ℝ u (x + a) - fderiv ℝ u x) :=
    (PDE.hasFDerivAt_smul_comp_add_sub hu1 a c x).fderiv
  have eB : fderiv ℝ (fun y ↦ c • (b (y + a) - b y)) x =
      c • (fderiv ℝ b (x + a) - fderiv ℝ b x) :=
    (PDE.hasFDerivAt_smul_comp_add_sub hb1 a c x).fderiv
  have eL : PDE.laplacian (fun y ↦ c • (u (y + a) - u y)) x =
      c • (PDE.laplacian u (x + a) - PDE.laplacian u x) :=
    PDE.laplacian_smul_comp_add_sub hu2 a c x
  have h1 := nearField_strong_pressure hu2.contDiffAt hb2.contDiffAt (D.eq (x + a))
  have h0 := nearField_strong_pressure hu2.contDiffAt hb2.contDiffAt (D.eq x)
  simp only [PDE.advectiveDerivative, hD, add_apply, map_add] at h1 h0
  rw [eV, eB, eL, hD]
  simp only [smul_apply, sub_apply, add_apply, map_add, map_sub, map_smul]
  linear_combination (norm := module) c • h1 - c • h0

/-- **The difference quotient of (2.17), paired with `V`**: the pairing of the self-similar
operator with the drift `W(· + a)`, applied to `V = c (u(· + a) - u)`, with `V` is the pairing
of the right side of `differenceQuotient_equation` with `V`, the pressure term being
`∇(D P)·V` with `D P = c (P(· + a) - P)`. -/
theorem similarityPairing_differenceQuotient (a : ℝ^3) (c : ℝ) (x : ℝ^3) :
    similarityPairing (-(1 / 2)) (fun y ↦ c • (u (y + a) - u y))
        (fun y ↦ u (y + a) + b (y + a)) x =
      ⟪(1 / 2 : ℝ) • (c • fderiv ℝ u (x + a) a) + c • (forcing b (x + a) - forcing b x) -
          fderiv ℝ (fun y ↦ c • (b (y + a) - b y)) x (u (x + a) + b (x + a)) -
          fderiv ℝ (fun y ↦ u y + b y) x (c • (u (x + a) - u x) + c • (b (x + a) - b x)),
        c • (u (x + a) - u x)⟫_ℝ -
      fderiv ℝ (fun y ↦ c • (P (y + a) - P y)) x (c • (u (x + a) - u x)) := by
  have hP1 : Differentiable ℝ P := D.contDiff_P.differentiable (by simp)
  have hQ : fderiv ℝ (fun y ↦ c • (P (y + a) - P y)) x =
      c • (fderiv ℝ P (x + a) - fderiv ℝ P x) :=
    (PDE.hasFDerivAt_smul_comp_add_sub hP1 a c x).fderiv
  have hg : ⟪c • (gradient P (x + a) - gradient P x), c • (u (x + a) - u x)⟫_ℝ =
      fderiv ℝ (fun y ↦ c • (P (y + a) - P y)) x (c • (u (x + a) - u x)) := by
    rw [hQ, real_inner_smul_left, inner_sub_left, inner_gradient_left, inner_gradient_left]
    rfl
  rw [← hg, ← inner_sub_left, ← D.differenceQuotient_equation a c x]
  rfl

/-- **The energy identity of a difference quotient of the near field.** For a vector `a` and
a scalar `c`, with `V = c (u(· + a) - u)`, `B = c (b(· + a) - b)`, `W = u + b`:

`∫ Σᵢ|∂ᵢV|² + ¼ ∫ |V|² = ½ ⟨c (a·∇u)(· + a), V⟩ + ⟨c (F(· + a) - F), V⟩
  - ⟨(W(· + a)·∇)B, V⟩ - ⟨((V + B)·∇)W, V⟩`.

This is the computation of pp. 11-12 of the paper: the equation of `V`
(`differenceQuotient_equation`) is paired with `χ_R V` and `R → ∞`, which is
`PDE.Analysis.integral_energy_eq_of_similarityPairing`. The transport `(W(· + a)·∇)V` and the
pressure drop out because `V` and `W(· + a)` are divergence free. Every field on the right is
square integrable: `∇u`, `F`, `∇b` and `∇W` are, their translates are, and `W`, `V + B` are
bounded. -/
theorem integral_energy_differenceQuotient (a : ℝ^3) (c : ℝ) :
    (∫ x, ∑ i : Fin 3, ‖∂[i] (fun y ↦ c • (u (y + a) - u y)) x‖ ^ 2) +
        (1 / 4 : ℝ) * ∫ x, ‖c • (u (x + a) - u x)‖ ^ 2 =
      (1 / 2 : ℝ) * (∫ x, ⟪c • fderiv ℝ u (x + a) a, c • (u (x + a) - u x)⟫_ℝ) +
        (∫ x, ⟪c • (forcing b (x + a) - forcing b x), c • (u (x + a) - u x)⟫_ℝ) -
        (∫ x, ⟪fderiv ℝ (fun y ↦ c • (b (y + a) - b y)) x (u (x + a) + b (x + a)),
          c • (u (x + a) - u x)⟫_ℝ) -
        ∫ x, ⟪fderiv ℝ (fun y ↦ u y + b y) x (c • (u (x + a) - u x) + c • (b (x + a) - b x)),
          c • (u (x + a) - u x)⟫_ℝ := by
  have hu1 : Differentiable ℝ u := D.contDiff_u.differentiable (by simp)
  have hb1 : Differentiable ℝ b := D.contDiff_b.differentiable (by simp)
  have hτ : ContDiff ℝ ∞ (fun y : ℝ^3 ↦ y + a) := contDiff_id.add contDiff_const
  -- Smoothness of the fields.
  have hV : ContDiff ℝ ∞ (fun y ↦ c • (u (y + a) - u y)) :=
    ((D.contDiff_u.comp hτ).sub D.contDiff_u).const_smul c
  have hB : ContDiff ℝ ∞ (fun y ↦ c • (b (y + a) - b y)) :=
    ((D.contDiff_b.comp hτ).sub D.contDiff_b).const_smul c
  have hQ : ContDiff ℝ ∞ (fun y ↦ c • (P (y + a) - P y)) :=
    ((D.contDiff_P.comp hτ).sub D.contDiff_P).const_smul c
  have hF : ContDiff ℝ ∞ (fun y ↦ c • (forcing b (y + a) - forcing b y)) :=
    (((contDiff_forcing D.contDiff_b).comp hτ).sub (contDiff_forcing D.contDiff_b)).const_smul c
  have hW : ContDiff ℝ ∞ (fun y ↦ u y + b y) := D.contDiff_u.add D.contDiff_b
  have hτW : ContDiff ℝ ∞ (fun y ↦ u (y + a) + b (y + a)) :=
    (D.contDiff_u.comp hτ).add (D.contDiff_b.comp hτ)
  have hDu : Continuous (fderiv ℝ u) := D.contDiff_u.continuous_fderiv (by simp)
  -- Square integrability of the data.
  have mDb : MemLp (fderiv ℝ b) 2 volume :=
    D.decay_b.fderiv.memLp (D.contDiff_b.fderiv_right (by simp)) (by
      simp only [finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_ofNat]
      norm_num)
  have mF : MemLp (forcing b) 2 volume :=
    D.decay_forcing.memLp (contDiff_forcing D.contDiff_b) (by
      simp only [finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_ofNat]
      norm_num)
  have eV : fderiv ℝ (fun y ↦ c • (u (y + a) - u y)) =
      fun x ↦ c • (fderiv ℝ u (x + a) - fderiv ℝ u x) :=
    funext fun x ↦ (PDE.hasFDerivAt_smul_comp_add_sub hu1 a c x).fderiv
  have eB : fderiv ℝ (fun y ↦ c • (b (y + a) - b y)) =
      fun x ↦ c • (fderiv ℝ b (x + a) - fderiv ℝ b x) :=
    funext fun x ↦ (PDE.hasFDerivAt_smul_comp_add_sub hb1 a c x).fderiv
  have eW : fderiv ℝ (fun y ↦ u y + b y) = fun x ↦ fderiv ℝ u x + fderiv ℝ b x :=
    funext fun x ↦ fderiv_fun_add (hu1 x) (hb1 x)
  have mV : MemLp (fun y ↦ c • (u (y + a) - u y)) 2 volume :=
    memLp_two_smul_comp_add_sub D.memLp_two a c
  have mDV : MemLp (fderiv ℝ (fun y ↦ c • (u (y + a) - u y))) 2 volume := by
    rw [eV]
    exact memLp_two_smul_comp_add_sub D.memLp_fderiv a c
  have mDB : MemLp (fderiv ℝ (fun y ↦ c • (b (y + a) - b y))) 2 volume := by
    rw [eB]
    exact memLp_two_smul_comp_add_sub mDb a c
  have mDW : MemLp (fderiv ℝ (fun y ↦ u y + b y)) 2 volume := by
    rw [eW]
    exact D.memLp_fderiv.add mDb
  have mQ : MemLp (fun y ↦ c • (P (y + a) - P y)) 2 volume :=
    memLp_two_smul_comp_add_sub D.memLp_P a c
  -- The four fields on the right are continuous and square integrable.
  have c₁ : Continuous fun x ↦ c • fderiv ℝ u (x + a) a :=
    ((hDu.comp hτ.continuous).clm_apply continuous_const).const_smul c
  have c₃ : Continuous fun x ↦
      fderiv ℝ (fun y ↦ c • (b (y + a) - b y)) x (u (x + a) + b (x + a)) :=
    (hB.continuous_fderiv (by simp)).clm_apply hτW.continuous
  have c₄ : Continuous fun x ↦
      fderiv ℝ (fun y ↦ u y + b y) x (c • (u (x + a) - u x) + c • (b (x + a) - b x)) :=
    (hW.continuous_fderiv (by simp)).clm_apply (hV.continuous.add hB.continuous)
  have m₁ : MemLp (fun x ↦ c • fderiv ℝ u (x + a) a) 2 volume :=
    (D.memLp_fderiv.comp_measurePreserving (measurePreserving_add_right volume a)).of_le_mul
      (c := |c| * ‖a‖) c₁.aestronglyMeasurable (.of_forall fun x ↦ by
        rw [norm_smul, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (((fderiv ℝ u (x + a)).le_opNorm a).trans_eq (mul_comm _ _)) (abs_nonneg c))
  have m₂ : MemLp (fun x ↦ c • (forcing b (x + a) - forcing b x)) 2 volume :=
    memLp_two_smul_comp_add_sub mF a c
  have m₃ : MemLp (fun x ↦
      fderiv ℝ (fun y ↦ c • (b (y + a) - b y)) x (u (x + a) + b (x + a))) 2 volume :=
    mDB.of_le_mul (c := M) c₃.aestronglyMeasurable (.of_forall fun x ↦
      ((fderiv ℝ (fun y ↦ c • (b (y + a) - b y)) x).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left (D.bound (x + a)) (norm_nonneg _)).trans_eq
          (mul_comm _ _)))
  have m₄ : MemLp (fun x ↦
      fderiv ℝ (fun y ↦ u y + b y) x (c • (u (x + a) - u x) + c • (b (x + a) - b x)))
      2 volume :=
    mDW.of_le_mul (c := |c| * (M + M)) c₄.aestronglyMeasurable (.of_forall fun x ↦ by
      have e : c • (u (x + a) - u x) + c • (b (x + a) - b x) =
          c • ((u (x + a) + b (x + a)) - (u x + b x)) := by module
      have hx : ‖c • (u (x + a) - u x) + c • (b (x + a) - b x)‖ ≤ |c| * (M + M) := by
        rw [e, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          ((norm_sub_le _ _).trans (add_le_add (D.bound (x + a)) (D.bound x))) (abs_nonneg c)
      exact ((fderiv ℝ (fun y ↦ u y + b y) x).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left hx (norm_nonneg _)).trans_eq (mul_comm _ _)))
  have hsplit := integral_inner_combination m₁ m₂ m₃ m₄ mV
  -- The hypotheses of the energy identity.
  have hdivV : ∀ x, PDE.divergence (fun y ↦ c • (u (y + a) - u y)) x = 0 := fun x ↦ by
    rw [PDE.divergence_smul_comp_add_sub hu1 a c x, D.divergence_u, D.divergence_u, sub_zero,
      mul_zero]
  have hdivW : ∀ x, PDE.divergence (fun y ↦ u (y + a) + b (y + a)) x = 0 := fun x ↦
    (PDE.divergence_comp_add_right (fun y ↦ u y + b y) a x).trans (D.divergence_add (x + a))
  have hG : Continuous fun x ↦
      (1 / 2 : ℝ) • (c • fderiv ℝ u (x + a) a) + c • (forcing b (x + a) - forcing b x) -
        fderiv ℝ (fun y ↦ c • (b (y + a) - b y)) x (u (x + a) + b (x + a)) -
        fderiv ℝ (fun y ↦ u y + b y) x (c • (u (x + a) - u x) + c • (b (x + a) - b x)) :=
    (((c₁.const_smul (1 / 2 : ℝ)).add hF.continuous).sub c₃).sub c₄
  have hQV : Integrable fun x ↦ |c • (P (x + a) - P x)| * ‖c • (u (x + a) - u x)‖ :=
    mQ.norm.integrable_mul mV.norm
  have key := integral_energy_eq_of_similarityPairing (c := -(1 / 2)) (M := M)
    (hV.of_le (by simp)) hdivV (hτW.of_le (by simp)) hdivW (fun x ↦ D.bound (x + a))
    (hQ.of_le (by simp)) hG (D.similarityPairing_differenceQuotient a c)
    ((memLp_two_iff_integrable_sq_norm hV.continuous.aestronglyMeasurable).mp mV)
    (integrable_sum_norm_partialDeriv_sq_of_memLp (hV.of_le (by simp)) mDV) hsplit.1 hQV
  have e : (-(1 / 2) + ((3 : ℕ) : ℝ) / 4 : ℝ) = 1 / 4 := by norm_num
  rw [e] at key
  exact key.trans hsplit.2

/-- **Equation (2.14)** (p. 12), in the setting of the proof: for a direction `ℓ` and `h ≠ 0`,
with `τ_h f(ξ) = f(ξ + h e_ℓ)`, `D_h f = h⁻¹ (τ_h f - f)`, `V = D_h u`, `B_h = D_h b` and
`W = u + b`,

`‖∇V‖² + ¼ ‖V‖² = ½ ⟨τ_h ∂_ℓ u, V⟩ + ⟨D_h F, V⟩ - ⟨(τ_h W·∇)B_h, V⟩ - ⟨((V + B_h)·∇)W, V⟩`.

It is `integral_energy_differenceQuotient` for the step `a = h e_ℓ` and the scalar `c = h⁻¹`,
for which `c (a·∇u) = ∂_ℓ u`. -/
theorem energy_differenceQuotient_eq (l : Fin 3) {h : ℝ} (hh : h ≠ 0) :
    (∫ x, ∑ i : Fin 3, ‖∂[i] (fun y ↦ h⁻¹ • (u (y + coordinateStep l h) - u y)) x‖ ^ 2) +
        (1 / 4 : ℝ) * ∫ x, ‖h⁻¹ • (u (x + coordinateStep l h) - u x)‖ ^ 2 =
      (1 / 2 : ℝ) * (∫ x, ⟪∂[l] u (x + coordinateStep l h),
          h⁻¹ • (u (x + coordinateStep l h) - u x)⟫_ℝ) +
        (∫ x, ⟪h⁻¹ • (forcing b (x + coordinateStep l h) - forcing b x),
          h⁻¹ • (u (x + coordinateStep l h) - u x)⟫_ℝ) -
        (∫ x, ⟪fderiv ℝ (fun y ↦ h⁻¹ • (b (y + coordinateStep l h) - b y)) x
            (u (x + coordinateStep l h) + b (x + coordinateStep l h)),
          h⁻¹ • (u (x + coordinateStep l h) - u x)⟫_ℝ) -
        ∫ x, ⟪fderiv ℝ (fun y ↦ u y + b y) x
            (h⁻¹ • (u (x + coordinateStep l h) - u x) +
              h⁻¹ • (b (x + coordinateStep l h) - b x)),
          h⁻¹ • (u (x + coordinateStep l h) - u x)⟫_ℝ := by
  have e : ∀ x, h⁻¹ • fderiv ℝ u (x + coordinateStep l h) (coordinateStep l h) =
      ∂[l] u (x + coordinateStep l h) := fun x ↦ by
    rw [coordinateStep, map_smul, smul_smul, inv_mul_cancel₀ hh, one_smul]
    rfl
  have key := D.integral_energy_differenceQuotient (coordinateStep l h) h⁻¹
  simp only [e] at key
  exact key

end NearFieldEquation

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))

variable {Ubar A : ℝ^3 → ℝ^3} {U : H}

/-! ### The classical form as a corollary of the form with weak derivatives -/

/-- The integral of a function that is almost everywhere a sum of three integrable functions
is the sum of their integrals. -/
private theorem integral_eq_sum_of_ae_eq_sum {f : ℝ^3 → ℝ} {g : Fin 3 → ℝ^3 → ℝ}
    (hg : ∀ k, Integrable (g k)) (hfg : f =ᵐ[volume] fun x ↦ ∑ k, g k x) :
    ∫ x, f x = ∑ k, ∫ x, g k x :=
  (integral_congr_ae hfg).trans (integral_finsetSum _ fun k _ ↦ hg k)

/-- The integral of a function that is almost everywhere a double sum of nine integrable
functions is the double sum of their integrals. -/
private theorem integral_eq_sum_sum_of_ae_eq_sum {f : ℝ^3 → ℝ} {g : Fin 3 → Fin 3 → ℝ^3 → ℝ}
    (hg : ∀ k j, Integrable (g k j)) (hfg : f =ᵐ[volume] fun x ↦ ∑ k, ∑ j, g k j x) :
    ∫ x, f x = ∑ k, ∑ j, ∫ x, g k j x :=
  (integral_eq_sum_of_ae_eq_sum (g := fun k x ↦ ∑ j, g k j x)
    (fun k ↦ integrable_finsetSum _ fun j _ ↦ hg k j) hfg).trans
    (Finset.sum_congr rfl fun k _ ↦ integral_finsetSum _ fun j _ ↦ hg k j)

/-- The components of the difference quotient of a field are the forward differences of its
components. -/
private theorem smul_shift_sub_apply (N : ℝ^3 → ℝ^3) (l : Fin 3) (h : ℝ) (x : ℝ^3)
    (k : Fin 3) :
    (h⁻¹ • (N (x + coordinateStep l h) - N x)) k = forwardDifference l h (fun z ↦ N z k) x := by
  simp only [forwardDifference, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]

/-- The components of the sum of the difference quotients of two fields. -/
private theorem smul_shift_sub_add_apply (N b : ℝ^3 → ℝ^3) (l : Fin 3) (h : ℝ) (x : ℝ^3)
    (j : Fin 3) :
    (h⁻¹ • (N (x + coordinateStep l h) - N x) + h⁻¹ • (b (x + coordinateStep l h) - b x)) j =
      forwardDifference l h (fun z ↦ N z j) x + forwardDifference l h (fun z ↦ b z j) x := by
  simp only [forwardDifference, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]

/-- The components of a partial derivative of the difference quotient of a differentiable
field are the forward differences of the partial derivatives of its components:
`(∂ᵢ(D_h N))ₖ = D_h(∂ᵢNₖ)`. -/
private theorem partialDeriv_smul_shift_sub_apply {N : ℝ^3 → ℝ^3} (hN : Differentiable ℝ N)
    (l : Fin 3) (h : ℝ) (i k : Fin 3) (x : ℝ^3) :
    (∂[i] (fun y ↦ h⁻¹ • (N (y + coordinateStep l h) - N y)) x) k =
      forwardDifference l h (fun z ↦ ∂[i] (fun w ↦ N w k) z) x := by
  have hW : DifferentiableAt ℝ (fun y ↦ h⁻¹ • (N (y + coordinateStep l h) - N y)) x :=
    (PDE.hasFDerivAt_smul_comp_add_sub hN (coordinateStep l h) h⁻¹ x).differentiableAt
  have hk : Differentiable ℝ fun w ↦ N w k :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiable.comp hN
  have e : (fun y ↦ (h⁻¹ • (N (y + coordinateStep l h) - N y)) k) =
      forwardDifference l h fun w ↦ N w k :=
    funext fun y ↦ smul_shift_sub_apply N l h y k
  exact (PDE.partialDeriv_apply i k hW).trans
    ((congrArg (fun f : ℝ^3 → ℝ ↦ ∂[i] f x) e).trans
      (SobolevSpace.GraphSpace.DifferenceQuotient.partialDeriv_forwardDifference hk i l h x))

/-- The components of the derivative of the difference quotient of a differentiable field `b`
in a direction `v`: `(D(D_h b)(x) v)ₖ = Σⱼ vⱼ ∂ⱼ(D_h bₖ)(x)`. -/
private theorem fderiv_smul_shift_sub_apply {b : ℝ^3 → ℝ^3} (hb : Differentiable ℝ b)
    (l : Fin 3) (h : ℝ) (x v : ℝ^3) (k : Fin 3) :
    (fderiv ℝ (fun y ↦ h⁻¹ • (b (y + coordinateStep l h) - b y)) x v) k =
      ∑ j, v j * ∂[j] (forwardDifference l h fun z ↦ b z k) x := by
  have hB : DifferentiableAt ℝ (fun y ↦ h⁻¹ • (b (y + coordinateStep l h) - b y)) x :=
    (PDE.hasFDerivAt_smul_comp_add_sub hb (coordinateStep l h) h⁻¹ x).differentiableAt
  have e : (fun y ↦ (h⁻¹ • (b (y + coordinateStep l h) - b y)) k) =
      forwardDifference l h fun z ↦ b z k :=
    funext fun y ↦ smul_shift_sub_apply b l h y k
  exact (PDE.Analysis.fderiv_apply_component hB v k).trans
    (Finset.sum_congr rfl fun j _ ↦ congrArg (fun f : ℝ^3 → ℝ ↦ v j * ∂[j] f x) e)

/-- The components of the derivative of the sum of two differentiable fields `N` and `b` in a
direction `v`: `(D(N + b)(x) v)ₖ = Σⱼ vⱼ (∂ⱼbₖ(x) + ∂ⱼNₖ(x))`. -/
private theorem fderiv_add_apply_eq_sum {N b : ℝ^3 → ℝ^3} (hN : Differentiable ℝ N)
    (hb : Differentiable ℝ b) (x v : ℝ^3) (k : Fin 3) :
    (fderiv ℝ (fun y ↦ N y + b y) x v) k =
      ∑ j, v j * (∂[j] (fun z ↦ b z k) x + ∂[j] (fun z ↦ N z k) x) := by
  have hW : DifferentiableAt ℝ (fun y ↦ N y + b y) x := (hN x).add (hb x)
  have hNk : Differentiable ℝ fun z ↦ N z k :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiable.comp hN
  have hbk : Differentiable ℝ fun z ↦ b z k :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiable.comp hb
  have e : (fun y ↦ (N y + b y) k) = fun y ↦ N y k + b y k :=
    funext fun _ ↦ rfl
  have hc : ∀ j : Fin 3, ∂[j] (fun y ↦ (N y + b y) k) x =
      ∂[j] (fun z ↦ b z k) x + ∂[j] (fun z ↦ N z k) x := fun j ↦
    ((congrArg (fun f : ℝ^3 → ℝ ↦ ∂[j] f x) e).trans
      (PDE.partialDeriv_add (hNk x) (hbk x))).trans (add_comm _ _)
  exact (PDE.Analysis.fderiv_apply_component hW v k).trans
    (Finset.sum_congr rfl fun j _ ↦ congrArg (fun t : ℝ ↦ v j * t) (hc j))

/-- The term `‖∇V‖²` of (2.14) in components. For `V = D_h N` with `N` differentiable,
`∫ Σᵢ |∂ᵢV|² = Σₖ Σᵢ ∫ gₖᵢ²` for functions `gₖᵢ` with integrable squares that are
`D_h(∂ᵢNₖ)` almost everywhere. -/
private theorem integral_sum_norm_partialDeriv_smul_shift_sub_sq (N : ℝ^3 → ℝ^3)
    (hN : Differentiable ℝ N) (l : Fin 3) (h : ℝ) {g : Fin 3 → Fin 3 → ℝ^3 → ℝ}
    (hg : ∀ k i : Fin 3, Integrable fun y ↦ g k i y ^ 2)
    (hge : ∀ k i : Fin 3, (fun y ↦ g k i y) =ᵐ[volume]
      forwardDifference l h fun z ↦ ∂[i] (fun w ↦ N w k) z) :
    (∫ x, ∑ i : Fin 3, ‖∂[i] (fun y ↦
          h⁻¹ • (N (y + coordinateStep l h) - N y)) x‖ ^ 2) =
      ∑ k, ∑ i, ∫ y, g k i y ^ 2 := by
  have hpt : ∀ x : ℝ^3, ∑ i : Fin 3, ‖∂[i] (fun y ↦
        h⁻¹ • (N (y + coordinateStep l h) - N y)) x‖ ^ 2 =
      ∑ i : Fin 3, ∑ k : Fin 3,
        forwardDifference l h (fun z ↦ ∂[i] (fun w ↦ N w k) z) x ^ 2 := fun x ↦
    Finset.sum_congr rfl fun i _ ↦ by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [partialDeriv_smul_shift_sub_apply hN l h i k x]
  have hsum : (fun x ↦ ∑ i : Fin 3, ‖∂[i] (fun y ↦
        h⁻¹ • (N (y + coordinateStep l h) - N y)) x‖ ^ 2) =ᵐ[volume]
      fun x ↦ ∑ i : Fin 3, ∑ k : Fin 3, g k i x ^ 2 := by
    filter_upwards [ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun i ↦ hge k i] with x hx
    refine (hpt x).trans (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [hx k i]
  exact (integral_eq_sum_sum_of_ae_eq_sum (g := fun i k y ↦ g k i y ^ 2)
    (fun i k ↦ hg k i) hsum).trans Finset.sum_comm

/-- The term `‖V‖²` of (2.14) in components. For `V = D_h N`, `∫ |V|² = Σₖ ∫ vₖ²` for
functions `vₖ` with integrable squares that are `D_h Nₖ` almost everywhere. -/
private theorem integral_norm_smul_shift_sub_sq (N : ℝ^3 → ℝ^3) (l : Fin 3) (h : ℝ)
    {v : Fin 3 → ℝ^3 → ℝ} (hv : ∀ k : Fin 3, Integrable fun y ↦ v k y ^ 2)
    (hve : ∀ k : Fin 3, (fun y ↦ v k y) =ᵐ[volume] forwardDifference l h fun z ↦ N z k) :
    (∫ x, ‖h⁻¹ • (N (x + coordinateStep l h) - N x)‖ ^ 2) = ∑ k, ∫ y, v k y ^ 2 := by
  have hpt : ∀ x : ℝ^3, ‖h⁻¹ • (N (x + coordinateStep l h) - N x)‖ ^ 2 =
      ∑ k : Fin 3, forwardDifference l h (fun z ↦ N z k) x ^ 2 := fun x ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_shift_sub_apply N l h x k]
  refine integral_eq_sum_of_ae_eq_sum (g := fun k y ↦ v k y ^ 2) hv ?_
  filter_upwards [ae_all_iff.mpr hve] with x hx
  refine (hpt x).trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [hx k]

/-- The pairing `⟨τ_h ∂_ℓ N, V⟩` of (2.14) in components. For `V = D_h N` with `N`
differentiable it is `Σₖ ∫ pₖ vₖ`, for functions `pₖ` and `vₖ` with integrable products that
are `τ_h ∂_ℓ Nₖ` and `D_h Nₖ` almost everywhere. -/
private theorem integral_inner_partialDeriv_shift (N : ℝ^3 → ℝ^3) (hN : Differentiable ℝ N)
    (l : Fin 3) (h : ℝ) {p v : Fin 3 → ℝ^3 → ℝ}
    (hpv : ∀ k : Fin 3, Integrable fun y ↦ p k y * v k y)
    (hpe : ∀ k : Fin 3, (fun y ↦ p k y) =ᵐ[volume]
      fun y ↦ ∂[l] (fun z ↦ N z k) (y + coordinateStep l h))
    (hve : ∀ k : Fin 3, (fun y ↦ v k y) =ᵐ[volume] forwardDifference l h fun z ↦ N z k) :
    (∫ x, ⟪∂[l] N (x + coordinateStep l h),
        h⁻¹ • (N (x + coordinateStep l h) - N x)⟫_ℝ) = ∑ k, ∫ y, p k y * v k y := by
  have hpt : ∀ x : ℝ^3,
      ⟪∂[l] N (x + coordinateStep l h), h⁻¹ • (N (x + coordinateStep l h) - N x)⟫_ℝ =
      ∑ k : Fin 3, ∂[l] (fun z ↦ N z k) (x + coordinateStep l h) *
        forwardDifference l h (fun z ↦ N z k) x := fun x ↦ by
    rw [EuclideanSpace.real_inner_eq_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [PDE.partialDeriv_apply l k (hN (x + coordinateStep l h)),
        smul_shift_sub_apply N l h x k]
  refine integral_eq_sum_of_ae_eq_sum (g := fun k y ↦ p k y * v k y) hpv ?_
  filter_upwards [ae_all_iff.mpr hpe, ae_all_iff.mpr hve] with x hp hv
  refine (hpt x).trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [hp k, hv k]

/-- The pairing `⟨D_h F, V⟩` of (2.14) in components. For `V = D_h N` it is
`Σₖ ∫ D_h Fₖ vₖ`, for functions `vₖ` that are `D_h Nₖ` almost everywhere, when the products
are integrable. -/
private theorem integral_inner_smul_shift_sub (F N : ℝ^3 → ℝ^3) (l : Fin 3) (h : ℝ)
    {v : Fin 3 → ℝ^3 → ℝ}
    (hfv : ∀ k : Fin 3, Integrable fun y ↦ forwardDifference l h (fun z ↦ F z k) y * v k y)
    (hve : ∀ k : Fin 3, (fun y ↦ v k y) =ᵐ[volume] forwardDifference l h fun z ↦ N z k) :
    (∫ x, ⟪h⁻¹ • (F (x + coordinateStep l h) - F x),
        h⁻¹ • (N (x + coordinateStep l h) - N x)⟫_ℝ) =
      ∑ k, ∫ y, forwardDifference l h (fun z ↦ F z k) y * v k y := by
  have hpt : ∀ x : ℝ^3, ⟪h⁻¹ • (F (x + coordinateStep l h) - F x),
        h⁻¹ • (N (x + coordinateStep l h) - N x)⟫_ℝ =
      ∑ k : Fin 3, forwardDifference l h (fun z ↦ F z k) x *
        forwardDifference l h (fun z ↦ N z k) x := fun x ↦ by
    rw [EuclideanSpace.real_inner_eq_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [smul_shift_sub_apply F l h x k, smul_shift_sub_apply N l h x k]
  refine integral_eq_sum_of_ae_eq_sum
    (g := fun k y ↦ forwardDifference l h (fun z ↦ F z k) y * v k y) hfv ?_
  filter_upwards [ae_all_iff.mpr hve] with x hv
  refine (hpt x).trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [hv k]

/-- The pairing `⟨(τ_h W·∇)B_h, V⟩` of (2.14) in components. For `τ_h W = τ_h N + τ_h b`,
`B_h = D_h b` with `b` differentiable, and `V = D_h N`, it is `Σₖ Σⱼ ∫ sⱼ ∂ⱼ(D_h bₖ) vₖ`, for
functions `sⱼ` and `vₖ` that are `τ_h Wⱼ` and `D_h Nₖ` almost everywhere, when the products are
integrable. -/
private theorem integral_inner_fderiv_smul_shift_sub (N : ℝ^3 → ℝ^3) {b : ℝ^3 → ℝ^3}
    (hb : Differentiable ℝ b) (l : Fin 3) (h : ℝ) {s v : Fin 3 → ℝ^3 → ℝ}
    (hi : ∀ k j : Fin 3, Integrable fun y ↦
      s j y * ∂[j] (forwardDifference l h fun z ↦ b z k) y * v k y)
    (hse : ∀ j : Fin 3, (fun y ↦ s j y) =ᵐ[volume]
      fun y ↦ (N (y + coordinateStep l h) + b (y + coordinateStep l h)) j)
    (hve : ∀ k : Fin 3, (fun y ↦ v k y) =ᵐ[volume] forwardDifference l h fun z ↦ N z k) :
    (∫ x, ⟪fderiv ℝ (fun y ↦
          h⁻¹ • (b (y + coordinateStep l h) - b y)) x
        (N (x + coordinateStep l h) +
          b (x + coordinateStep l h)),
      h⁻¹ • (N (x + coordinateStep l h) - N x)⟫_ℝ) =
      ∑ k, ∑ j, ∫ y, s j y * ∂[j] (forwardDifference l h fun z ↦ b z k) y * v k y := by
  have hpt : ∀ x : ℝ^3,
      ⟪fderiv ℝ (fun y ↦ h⁻¹ • (b (y + coordinateStep l h) - b y)) x
          (N (x + coordinateStep l h) + b (x + coordinateStep l h)),
        h⁻¹ • (N (x + coordinateStep l h) - N x)⟫_ℝ =
      ∑ k : Fin 3, ∑ j : Fin 3,
        (N (x + coordinateStep l h) + b (x + coordinateStep l h)) j *
          ∂[j] (forwardDifference l h fun z ↦ b z k) x *
          forwardDifference l h (fun z ↦ N z k) x := fun x ↦ by
    rw [EuclideanSpace.real_inner_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fderiv_smul_shift_sub_apply hb l h x _ k, smul_shift_sub_apply N l h x k]
    exact Finset.sum_mul _ _ _
  refine integral_eq_sum_sum_of_ae_eq_sum
    (g := fun k j y ↦ s j y * ∂[j] (forwardDifference l h fun z ↦ b z k) y * v k y) hi ?_
  filter_upwards [ae_all_iff.mpr hse, ae_all_iff.mpr hve] with x hs hv
  refine (hpt x).trans (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [hs j, hv k]

/-- The pairing `⟨((V + B_h)·∇)W, V⟩` of (2.14) in components. For `W = N + b` with `N` and `b`
differentiable, `V = D_h N` and `B_h = D_h b`, it is `Σₖ Σⱼ ∫ (vⱼ + D_h bⱼ) (∂ⱼbₖ + dₖⱼ) vₖ`,
for functions `vₖ` and `dₖⱼ` that are `D_h Nₖ` and `∂ⱼNₖ` almost everywhere, when the products
are integrable. -/
private theorem integral_inner_fderiv_add (N : ℝ^3 → ℝ^3) {b : ℝ^3 → ℝ^3}
    (hN : Differentiable ℝ N) (hb : Differentiable ℝ b) (l : Fin 3) (h : ℝ)
    {v : Fin 3 → ℝ^3 → ℝ} {d : Fin 3 → Fin 3 → ℝ^3 → ℝ}
    (hi : ∀ k j : Fin 3, Integrable fun y ↦
      (v j y + forwardDifference l h (fun z ↦ b z j) y) *
        (∂[j] (fun z ↦ b z k) y + d k j y) * v k y)
    (hde : ∀ k j : Fin 3, (fun y ↦ d k j y) =ᵐ[volume] fun y ↦ ∂[j] (fun z ↦ N z k) y)
    (hve : ∀ k : Fin 3, (fun y ↦ v k y) =ᵐ[volume] forwardDifference l h fun z ↦ N z k) :
    (∫ x, ⟪fderiv ℝ (fun y ↦ N y + b y) x
        (h⁻¹ • (N (x + coordinateStep l h) - N x) +
          h⁻¹ • (b (x + coordinateStep l h) - b x)),
      h⁻¹ • (N (x + coordinateStep l h) - N x)⟫_ℝ) =
      ∑ k, ∑ j, ∫ y, (v j y + forwardDifference l h (fun z ↦ b z j) y) *
        (∂[j] (fun z ↦ b z k) y + d k j y) * v k y := by
  have hpt : ∀ x : ℝ^3,
      ⟪fderiv ℝ (fun y ↦ N y + b y) x
          (h⁻¹ • (N (x + coordinateStep l h) - N x) +
            h⁻¹ • (b (x + coordinateStep l h) - b x)),
        h⁻¹ • (N (x + coordinateStep l h) - N x)⟫_ℝ =
      ∑ k : Fin 3, ∑ j : Fin 3,
        (forwardDifference l h (fun z ↦ N z j) x + forwardDifference l h (fun z ↦ b z j) x) *
          (∂[j] (fun z ↦ b z k) x + ∂[j] (fun z ↦ N z k) x) *
          forwardDifference l h (fun z ↦ N z k) x := fun x ↦ by
    rw [EuclideanSpace.real_inner_eq_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fderiv_add_apply_eq_sum hN hb x _ k, smul_shift_sub_apply N l h x k]
    refine (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [smul_shift_sub_add_apply N b l h x j]
  refine integral_eq_sum_sum_of_ae_eq_sum
    (g := fun k j y ↦ (v j y + forwardDifference l h (fun z ↦ b z j) y) *
      (∂[j] (fun z ↦ b z k) y + d k j y) * v k y) hi ?_
  filter_upwards [ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun j ↦ hde k j,
    ae_all_iff.mpr hve] with x hd hv
  refine (hpt x).trans (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [hd k j, hv j, hv k]

/-- If each of the six terms of the classical form of (2.14) is the corresponding term of the
form with weak derivatives, the classical form follows from that form. -/
private theorem energy_differenceQuotient_nearField_of_terms
    {C₁ C₂ C₃ C₄ C₅ C₆ S₁ S₂ S₃ S₄ S₅ S₆ : ℝ} (h₁ : C₁ = S₁) (h₂ : C₂ = S₂) (h₃ : C₃ = S₃)
    (h₄ : C₄ = S₄) (h₅ : C₅ = S₅) (h₆ : C₆ = S₆)
    (key : S₁ + 1 / 4 * S₂ = 1 / 2 * S₃ + S₄ - S₅ - S₆) :
    C₁ + 1 / 4 * C₂ = 1 / 2 * C₃ + C₄ - C₅ - C₆ := by
  subst h₁ h₂ h₃ h₄ h₅ h₆
  exact key

/-- **Equation (2.14) in classical form** (arXiv:2509.25116v3, p. 12) for the smooth near
field of the paper. Let `Ū` have the profile clauses of Assumption 1 and let `U ∈ H¹` be
divergence free with `Ū + U` a weak solution of the profile equation. With `u = U_near`,
`b = U_far`, `W = u + b = Ũ`, `F` the forcing (2.7), `τ_h f(ξ) = f(ξ + h e_ℓ)`,
`D_h f = h⁻¹ (τ_h f - f)`, `V = D_h u` and `B_h = D_h b`, for every direction `ℓ` and every
`h ≠ 0`,

`‖∇V‖² + ¼ ‖V‖² = ½ ⟨τ_h ∂_ℓ u, V⟩ + ⟨D_h F, V⟩ - ⟨(τ_h W·∇)B_h, V⟩ - ⟨((V + B_h)·∇)W, V⟩`,

with the derivatives of the smooth fields and the norms and pairings of vector fields.

This is `energy_differenceQuotient_eq`, the identity that the proof of Proposition 3 uses, for the
class of the near field in `H¹` (`exists_nearField`). The smooth near field is a member of that
class. So its components are the representatives almost everywhere, and its classical partial
derivatives are the weak derivatives almost everywhere
(`Stationary.gradientRepresentative_ae_eq_partialDeriv`). The same holds for the translates
and for the difference quotients (`Stationary.representative_differenceQuotient_ae`,
`Stationary.gradientRepresentative_differenceQuotient_ae`). Each of the six terms here is then
the term of `energy_differenceQuotient_eq`, written in components with `‖v‖² = Σᵢ vᵢ²`,
`⟨v, w⟩ = Σᵢ vᵢ wᵢ` and `(Df(x) v)ᵢ = Σⱼ vⱼ ∂ⱼfᵢ(x)`. The integrals and the finite sums are
exchanged with `integrable_energy_differenceQuotient`.
`NearFieldEquation.energy_differenceQuotient_eq` proves the same identity a second time, from the
equation (2.17) at every point. -/
theorem energy_differenceQuotient_nearField (hP : ApproximateSolution.Profile Ubar A)
    (hUdiv : Stationary.divergenceCLM U = 0)
    (hweak : WeakProfileEquation (Ubar + Stationary.representative U)) (l : Fin 3) {h : ℝ}
    (hh : h ≠ 0) :
    (∫ x, ∑ i : Fin 3, ‖∂[i] (fun y ↦
          h⁻¹ • (nearField Ubar U (y + coordinateStep l h) - nearField Ubar U y)) x‖ ^ 2) +
        (1 / 4 : ℝ) *
          ∫ x, ‖h⁻¹ • (nearField Ubar U (x + coordinateStep l h) - nearField Ubar U x)‖ ^ 2 =
      (1 / 2 : ℝ) * (∫ x, ⟪∂[l] (nearField Ubar U) (x + coordinateStep l h),
          h⁻¹ • (nearField Ubar U (x + coordinateStep l h) - nearField Ubar U x)⟫_ℝ) +
        (∫ x, ⟪h⁻¹ • (forcing (farField Ubar) (x + coordinateStep l h) -
            forcing (farField Ubar) x),
          h⁻¹ • (nearField Ubar U (x + coordinateStep l h) - nearField Ubar U x)⟫_ℝ) -
        (∫ x, ⟪fderiv ℝ (fun y ↦
              h⁻¹ • (farField Ubar (y + coordinateStep l h) - farField Ubar y)) x
            (nearField Ubar U (x + coordinateStep l h) +
              farField Ubar (x + coordinateStep l h)),
          h⁻¹ • (nearField Ubar U (x + coordinateStep l h) - nearField Ubar U x)⟫_ℝ) -
        ∫ x, ⟪fderiv ℝ (fun y ↦ nearField Ubar U y + farField Ubar y) x
            (h⁻¹ • (nearField Ubar U (x + coordinateStep l h) - nearField Ubar U x) +
              h⁻¹ • (farField Ubar (x + coordinateStep l h) - farField Ubar x)),
          h⁻¹ • (nearField Ubar U (x + coordinateStep l h) - nearField Ubar U x)⟫_ℝ := by
  obtain ⟨u, hu, hae⟩ := exists_nearField hP.contDiffOn hP.locallyH1 hP.divergenceFree U hUdiv
  have hweak' : WeakProfileEquation (farField Ubar + Stationary.representative u) :=
    hweak.congr_ae hae
  have hN : ContDiff ℝ ∞ (nearField Ubar U) := contDiff_nearField hP hUdiv hweak
  have hN1 : ContDiff ℝ 1 (nearField Ubar U) := hN.of_le (by simp)
  have hNd : Differentiable ℝ (nearField Ubar U) := hN.differentiable (by simp)
  have hbd : Differentiable ℝ (farField Ubar) :=
    (contDiff_farField hP.contDiffOn).differentiable (by simp)
  -- The smooth near field is a member of the class of `u`.
  have hNu : nearField Ubar U =ᵐ[volume] Stationary.representative u := by
    filter_upwards [(smoothProfile_ae_eq Ubar U).trans hae] with y hy
    have e₁ : nearField Ubar U y = smoothProfile Ubar U y - farField Ubar y := rfl
    have e₂ : (farField Ubar + Stationary.representative u) y =
        farField Ubar y + Stationary.representative u y := rfl
    rw [e₁, hy, e₂, add_sub_cancel_left]
  -- Almost everywhere: the representatives and the weak derivatives of `u`, their translates,
  -- and those of `V = D_h u`, against the smooth near field.
  have hrep : ∀ k : Fin 3, (fun y ↦ Stationary.representative u y k) =ᵐ[volume]
      fun y ↦ nearField Ubar U y k := fun k ↦ by
    filter_upwards [hNu] with y hy
    rw [hy]
  have hgrad : ∀ k j : Fin 3, (fun y ↦ Stationary.gradientRepresentative u y k j) =ᵐ[volume]
      fun y ↦ ∂[j] (fun z ↦ nearField Ubar U z k) y := fun k j ↦
    Stationary.gradientRepresentative_ae_eq_partialDeriv hN1 hNu k j
  have hτ : ∀ f g : ℝ^3 → ℝ, f =ᵐ[volume] g →
      (fun y ↦ f (y + coordinateStep l h)) =ᵐ[volume] fun y ↦ g (y + coordinateStep l h) :=
    fun _ _ hfg ↦
      (measurePreserving_add_right volume (coordinateStep l h)).quasiMeasurePreserving.ae_eq_comp
        hfg
  have hV : ∀ k : Fin 3,
      (fun y ↦ Stationary.representative (Stationary.differenceQuotient l h u) y k) =ᵐ[volume]
        forwardDifference l h fun z ↦ nearField Ubar U z k := fun k ↦
    (Stationary.representative_differenceQuotient_ae l h u k).trans
      (SobolevSpace.GraphSpace.DifferenceQuotient.forwardDifference_congr_ae (hrep k) l h)
  have hDV : ∀ k i : Fin 3, (fun y ↦
        Stationary.gradientRepresentative (Stationary.differenceQuotient l h u) y k i) =ᵐ[volume]
      forwardDifference l h fun z ↦ ∂[i] (fun w ↦ nearField Ubar U w k) z := fun k i ↦
    (Stationary.gradientRepresentative_differenceQuotient_ae l h u k i).trans
      (SobolevSpace.GraphSpace.DifferenceQuotient.forwardDifference_congr_ae (hgrad k i) l h)
  have hp : ∀ k : Fin 3,
      (fun y ↦ Stationary.gradientRepresentative u (y + coordinateStep l h) k l) =ᵐ[volume]
        fun y ↦ ∂[l] (fun z ↦ nearField Ubar U z k) (y + coordinateStep l h) := fun k ↦
    hτ _ _ (hgrad k l)
  have hs : ∀ j : Fin 3, (fun y ↦
        (farField Ubar + Stationary.representative u) (y + coordinateStep l h) j) =ᵐ[volume]
      fun y ↦ (nearField Ubar U (y + coordinateStep l h) +
        farField Ubar (y + coordinateStep l h)) j := fun j ↦ by
    filter_upwards [hτ _ _ (hrep j)] with y hy
    have e₁ : (farField Ubar + Stationary.representative u) (y + coordinateStep l h) j =
        farField Ubar (y + coordinateStep l h) j +
          Stationary.representative u (y + coordinateStep l h) j := rfl
    have e₂ : (nearField Ubar U (y + coordinateStep l h) +
          farField Ubar (y + coordinateStep l h)) j =
        nearField Ubar U (y + coordinateStep l h) j +
          farField Ubar (y + coordinateStep l h) j := rfl
    rw [e₁, e₂, hy]
    exact add_comm _ _
  -- The six terms.
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := integrable_energy_differenceQuotient hP hu l hh
  have t1 := integral_sum_norm_partialDeriv_smul_shift_sub_sq (nearField Ubar U) hNd l h
    (g := fun k i y ↦
      Stationary.gradientRepresentative (Stationary.differenceQuotient l h u) y k i) i1 hDV
  have t2 := integral_norm_smul_shift_sub_sq (nearField Ubar U) l h
    (v := fun k y ↦ Stationary.representative (Stationary.differenceQuotient l h u) y k) i2 hV
  have t3 := integral_inner_partialDeriv_shift (nearField Ubar U) hNd l h
    (p := fun k y ↦ Stationary.gradientRepresentative u (y + coordinateStep l h) k l)
    (v := fun k y ↦ Stationary.representative (Stationary.differenceQuotient l h u) y k)
    i3 hp hV
  have t4 := integral_inner_smul_shift_sub (forcing (farField Ubar)) (nearField Ubar U) l h
    (v := fun k y ↦ Stationary.representative (Stationary.differenceQuotient l h u) y k) i4 hV
  have t5 := integral_inner_fderiv_smul_shift_sub (nearField Ubar U) hbd l h
    (s := fun j y ↦ (farField Ubar + Stationary.representative u) (y + coordinateStep l h) j)
    (v := fun k y ↦ Stationary.representative (Stationary.differenceQuotient l h u) y k)
    i5 hs hV
  have t6 := integral_inner_fderiv_add (nearField Ubar U) hNd hbd l h
    (v := fun k y ↦ Stationary.representative (Stationary.differenceQuotient l h u) y k)
    (d := fun k j y ↦ Stationary.gradientRepresentative u y k j) i6 hgrad hV
  exact energy_differenceQuotient_nearField_of_terms t1 t2 t3 t4 t5 t6
      (energy_differenceQuotient_eq hP hu hweak' l hh)

end NavierStokes.Nonuniqueness.Exact
