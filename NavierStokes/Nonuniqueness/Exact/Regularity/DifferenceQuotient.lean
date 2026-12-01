/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Regularity.TestedEquation
public import Upstream.PDEAtlas.Fluid.NavierStokes.Stationary.DifferenceQuotient
public import PDE.Spaces.Sobolev.Calculus.DifferenceQuotient.SelfSimilar
import PDE.Analysis.MeasureTheory.Lp.EuclideanFields
import PDE.Analysis.MeasureTheory.Lp.SymbolDecay
import PDE.FDeriv.PartialDeriv.Smooth
import PDE.Spaces.Sobolev.Approximation.Density.SmoothFields
import PDE.FDeriv.ForwardDifference
import Upstream.PDEAtlas.Fluid.NavierStokes.Stationary.ConvectionParts
import Upstream.PDEAtlas.Spaces.Sobolev.Calculus.DifferenceQuotient.ForwardDifference

/-!
# Equation (2.14): the energy identity of a difference quotient of the near field

T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
incompressible 3D Navier–Stokes Equation*, arXiv:2509.25116v3, pp. 11-12:

> We test the original weak equation against `-D_{-h}(χ_R V)`, equivalently testing its
> difference quotient against `χ_R V`. […] We can therefore send `R → ∞` and obtain
>
> `‖∇V‖² + ¼ ‖V‖² = ½ ⟨τ_h ∂_ℓ u, V⟩ + ⟨D_h F, V⟩ - ⟨(τ_h W·∇)B_h, V⟩ - ⟨((V + B_h)·∇)W, V⟩`. (2.14)

Here `u = U_near ∈ H¹`, `b = U_far`, `W = Ũ = u + b`, `τ_h f(ξ) = f(ξ + h e_ℓ)`,
`D_h f = h⁻¹ (τ_h f - f)`, `V = D_h u` and `B_h = D_h b`.

## Motivation

The paper proves `U_near ∈ H²` from the identity (2.14), which it derives while `U_near` is
only known to be in `H¹`. Is the identity true at that stage, with these four terms?

## The idea

Three steps, in the order of the paper.

1. The difference quotient of the weak equation is again a tested self-similar equation, for
   `V`, with the flux `D_h(W ⊗ W)`, the pressure `D_h P` and the right side
   `D_h F + ½ τ_h ∂_ℓ u`. The last term is the discrete product rule
   `D_h(ξ·∇u) = ξ·∇V + τ_h ∂_ℓ u`.
2. That equation is tested with the compactly supported `H¹` field `χ_R V`, and `R → ∞`. The
   drift gives `¼ ‖V‖²`, the Laplacian gives `‖∇V‖²`, the pressure drops out because `V` is
   divergence free. This is the flux form of (2.14):
   `‖∇V‖² + ¼ ‖V‖² = ½ ⟨τ_h ∂_ℓ u, V⟩ + ⟨D_h F, V⟩ + Σᵢⱼ ⟨D_h(WᵢWⱼ), ∂ⱼVᵢ⟩`.
3. The discrete product rule `D_h(WᵢWⱼ) = τ_h Wⱼ D_h Wᵢ + Wᵢ D_h Wⱼ`, with `D_h W = V + B_h`,
   and the vanishing of `∫ A·∇(f Vᵢ)` for the divergence-free fields `A = τ_h W` and
   `A = V + B_h` turn the flux term into `-⟨(τ_h W·∇)B_h, V⟩ - ⟨((V + B_h)·∇)W, V⟩`. The
   transport of `V`, `⟨(τ_h W·∇)V, V⟩`, is zero.

## Main results

All for `Ū` with the profile clauses of Assumption 1 and a divergence-free `u ∈ H¹(ℝ³)³` such
that `U_far + u` is a weak solution of the profile equation, for every direction `ℓ` and every
`h ≠ 0`.

* `integral_energy_differenceQuotient_component` (scope: all such `u`, all components): the energy
  identity of one component of `V`, with the pressure.
* `sum_integral_energy_differenceQuotient` (all such `u`): (2.14) with the nonlinear term in
  flux form.
* `sum_integral_flux_differenceQuotient` (all divergence-free `u ∈ H¹(ℝ³)³`, all components):
  the flux term is minus the two convection terms of (2.14).
* `energy_differenceQuotient_eq` (all such `u`): equation (2.14), as printed.
* `integrable_energy_differenceQuotient` (all divergence-free `u ∈ H¹(ℝ³)³`): every integrand of
  (2.14) is integrable.

## Readings

`‖∇V‖²` is `Σᵢⱼ ∫ (∂ⱼVᵢ)²` with the weak derivatives, and every pairing is a sum of integrals
of components. `τ_h W` is evaluated as `(U_far + u)(ξ + h e_ℓ)` and `∂ⱼW` as `∂ⱼb + ∂ⱼu`. The
identity holds for every `h ≠ 0`; the paper takes `0 < h < 1`. The paper tests with
`-D_{-h}(χ_R V)`; here the difference quotient of the tested equation is taken first and then
tested with `χ_R V`, which the paper states to be equivalent. The nonlinear term is tested in
flux form, `D_h(WᵢWⱼ) ∂ⱼVᵢ`, and the transport of `V` is removed after the limit `R → ∞` by an
identity on the whole space; the paper removes it in the limit, with the bound
`R⁻¹ ‖W‖_{L⁴} ‖V‖_{L⁴} ‖V‖_{L²}` of the cutoff error.

## Relations

Uses `nearField_weak_pressure_flux`, `exists_abs_farField_le`, `memLp_two_partialDeriv_farField`,
`SobolevSpace.GraphSpace.DifferenceQuotient.integral_tested_similarity_forwardDifference`,
`SobolevSpace.GraphSpace.integral_energy_eq_of_tested_similarity`,
`NavierStokes.Stationary.sum_integral_convection_product_eq_zero`,
`NavierStokes.Stationary.sum_integral_convection_self_eq_zero` and
`NavierStokes.Stationary.representative_add_smul_differenceQuotient_ae`. The bound of the
right side of (2.14) and `U_near ∈ H²` are in the module `BaseCase`.
`energy_differenceQuotient_nearField` is the corollary for the smooth near field with classical
derivatives, and `NearFieldEquation.energy_differenceQuotient_eq` is the same identity for a smooth
solution of (2.17), proved from the equation at every point.

## What stays open

Nothing here.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set
open SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.DifferenceQuotient
open scoped ContDiff Topology InnerProductSpace Sobolev SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.Nonuniqueness.Exact

set_option linter.missingDocs true

local notation "H" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))

variable {Ubar A : ℝ^3 → ℝ^3} (hP : ApproximateSolution.Profile Ubar A) {u : H}
  (hu : Stationary.divergenceCLM u = 0)
  (hweak : WeakProfileEquation (farField Ubar + Stationary.representative u))

/-- Translates of square-integrable functions are square integrable. -/
private theorem memLp_two_comp_add_right {f : ℝ^3 → ℝ} (hf : MemLp f 2 volume) (a : ℝ^3) :
    MemLp (fun y ↦ f (y + a)) 2 volume :=
  hf.comp_measurePreserving (measurePreserving_add_right volume a)

/-- The pairing of a square-integrable function with the divergence of a divergence-free
field of `H¹(ℝ³)³` vanishes: `Σᵢ ∫ q ∂ᵢVᵢ = 0`. -/
private theorem sum_integral_mul_gradientRepresentative_diag {V : H}
    (hV : Stationary.divergenceCLM V = 0) {q : ℝ^3 → ℝ} (hq : MemLp q 2 volume) :
    ∑ i, ∫ y, q y * Stationary.gradientRepresentative V y i i = 0 := by
  have hq' : MemLp q 2 (domainMeasure 3 univ) := by
    simpa only [domainMeasure, Measure.restrict_univ] using hq
  have hQ : ((hq'.toLp q : DerivLp 3 2 univ) : ℝ^3 → ℝ) =ᵐ[volume] q := by
    simpa only [domainMeasure, Measure.restrict_univ] using hq'.coeFn_toLp
  have hi : ∀ i : Fin 3, ∫ y, q y * Stationary.gradientRepresentative V y i i =
      inner ℝ (hq'.toLp q : DerivLp 3 2 univ) (Stationary.gradientCLM V i i) := fun i ↦
    (integrable_and_integral_eq_inner
      (f := fun y ↦ q y * Stationary.gradientRepresentative V y i i) hQ
      (Filter.EventuallyEq.refl _ _) (.of_forall fun y ↦ rfl)).2
  have hsum : ∑ i, Stationary.gradientCLM V i i = Stationary.divergenceCLM V := by
    rw [Stationary.divergenceCLM_apply]
    rfl
  simp only [hi]
  rw [← inner_sum, hsum, hV, inner_zero_right]

include hP hu hweak in
/-- **The energy identity of one component of the difference quotient, with the nonlinear
term in flux form** (pp. 11-12). For a direction `eₗ`, `h ≠ 0` and `V = D_h U_near`,

`¼ ‖Vᵢ‖² + ‖∇Vᵢ‖² = Σⱼ ⟨D_h(WᵢWⱼ), ∂ⱼVᵢ⟩ + ⟨D_h Fᵢ + ½ τ_h ∂ₗuᵢ, Vᵢ⟩ + ⟨D_h P, ∂ᵢVᵢ⟩`.

The paper tests "the original weak equation against `-D_{-h}(χ_R V)`, equivalently testing
its difference quotient against `χ_R V`", and sends `R → ∞`. Here the difference quotient of the
tested equation is `integral_tested_similarity_forwardDifference`, with the term
`½ τ_h ∂ₗu` from "`D_h(ξ·∇u) = ξ·∇V + τ_h ∂ₗu`", and the test with the `H¹` function `χ_R Vᵢ`
and the limit are `SobolevSpace.GraphSpace.integral_energy_eq_of_tested_similarity`. -/
theorem integral_energy_differenceQuotient_component (i l : Fin 3) {h : ℝ} (hh : h ≠ 0) :
    (1 / 4 : ℝ) *
        (∫ y, Stationary.representative (Stationary.differenceQuotient l h u) y i ^ 2) +
        ∑ j, ∫ y,
          Stationary.gradientRepresentative (Stationary.differenceQuotient l h u) y i j ^ 2 =
      (∑ j, ∫ y, forwardDifference l h (fun z ↦
          (farField Ubar + Stationary.representative u) z i *
            (farField Ubar + Stationary.representative u) z j) y *
          Stationary.gradientRepresentative (Stationary.differenceQuotient l h u) y i j) +
        (∫ y, (forwardDifference l h (fun z ↦ forcing (farField Ubar) z i) y +
            (1 / 2 : ℝ) * Stationary.gradientRepresentative u (y + coordinateStep l h) i l) *
          Stationary.representative (Stationary.differenceQuotient l h u) y i) +
        ∫ y, forwardDifference l h
            (rieszPressure (farField Ubar + Stationary.representative u)) y *
          Stationary.gradientRepresentative (Stationary.differenceQuotient l h u) y i i := by
  have huc2 : MemLp (fun y ↦ Stationary.representative u y i) 2 volume :=
    (Stationary.memLp_representative u).eval_piLp i
  have hN2 : ∀ j : Fin 3, MemLp (fun y ↦ (farField Ubar + Stationary.representative u) y i *
      (farField Ubar + Stationary.representative u) y j) 2 volume := fun j ↦
    memLp_two_mul_of_memLp_four (memLp_four_farField_add hP u) i j
  have hPr2 : MemLp (rieszPressure (farField Ubar + Stationary.representative u)) 2 volume :=
    memLp_two_rieszPressure _
  have hF2 := memLp_two_forcing_farField hP i
  have hgl2 : MemLp (fun y ↦ Stationary.gradientRepresentative u y i l) 2 volume :=
    Stationary.memLp_gradientRepresentative u i l
  have hFp2 : MemLp (fun y ↦ forwardDifference l h (fun z ↦ forcing (farField Ubar) z i) y +
      (1 / 2 : ℝ) * Stationary.gradientRepresentative u (y + coordinateStep l h) i l) 2
      volume :=
    (memLp_forwardDifference hF2 l h).add
      ((memLp_two_comp_add_right hgl2 (coordinateStep l h)).const_mul (1 / 2 : ℝ))
  have e : (1 - ((3 : ℕ) : ℝ) / 4 : ℝ) = 1 / 4 := by norm_num
  rw [← e]
  refine integral_energy_eq_of_tested_similarity (Stationary.differenceQuotient l h u i) i
    (fun j ↦ memLp_forwardDifference (hN2 j) l h) hFp2
    (memLp_forwardDifference hPr2 l h) (fun ψ hψ hψc ↦ ?_)
  -- The difference quotient of the tested equation.
  rw [← integral_tested_similarity_forwardDifference i l (huc2.locallyIntegrable one_le_two)
    (hgl2.locallyIntegrable one_le_two) (hF2.locallyIntegrable one_le_two)
    (hPr2.locallyIntegrable one_le_two) (fun j ↦ (hN2 j).locallyIntegrable one_le_two)
    (fun ψ hψ hψc ↦ nearField_weak_pressure_flux hP hu hweak i hψ hψc)
    (fun φ hφ hφc ↦ Stationary.integral_representative_mul_partialDeriv u i l hφ hφc) hh hψ hψc]
  refine integral_congr_ae ?_
  filter_upwards [Stationary.representative_differenceQuotient_ae l h u i] with y hy
  have hy' : (wkpBaseCoordinateCLM (Stationary.differenceQuotient l h u i) : ℝ^3 → ℝ) y =
      forwardDifference l h (fun z ↦ Stationary.representative u z i) y := hy
  rw [hy']

include hP hu hweak in
/-- **Equation (2.14) with the nonlinear term in flux form** (pp. 11-12). For a direction
`eₗ`, `h ≠ 0` and `V = D_h U_near`,

`‖∇V‖² + ¼ ‖V‖² = ½ ⟨τ_h ∂ₗu, V⟩ + ⟨D_h F, V⟩ + Σᵢⱼ ⟨D_h(WᵢWⱼ), ∂ⱼVᵢ⟩`.

It is the sum over the components of `integral_energy_differenceQuotient_component`. The
pressure drops out: "the pressure … vanish[es] in the same limit, because `∇·V = 0`". -/
theorem sum_integral_energy_differenceQuotient (l : Fin 3) {h : ℝ} (hh : h ≠ 0) :
    (∑ i, ∑ j, ∫ y,
        Stationary.gradientRepresentative (Stationary.differenceQuotient l h u) y i j ^ 2) +
      (1 / 4 : ℝ) * ∑ i, ∫ y,
        Stationary.representative (Stationary.differenceQuotient l h u) y i ^ 2 =
    (1 / 2 : ℝ) * (∑ i, ∫ y,
        Stationary.gradientRepresentative u (y + coordinateStep l h) i l *
          Stationary.representative (Stationary.differenceQuotient l h u) y i) +
      (∑ i, ∫ y, forwardDifference l h (fun z ↦ forcing (farField Ubar) z i) y *
          Stationary.representative (Stationary.differenceQuotient l h u) y i) +
      ∑ i, ∑ j, ∫ y, forwardDifference l h (fun z ↦
          (farField Ubar + Stationary.representative u) z i *
            (farField Ubar + Stationary.representative u) z j) y *
        Stationary.gradientRepresentative (Stationary.differenceQuotient l h u) y i j := by
  have hVdiv := Stationary.divergenceCLM_differenceQuotient l h hu
  have hpr := sum_integral_mul_gradientRepresentative_diag hVdiv
    (memLp_forwardDifference
      (memLp_two_rieszPressure (farField Ubar + Stationary.representative u)) l h)
  -- The two parts of the forcing of the difference quotient.
  have hsplit : ∀ i : Fin 3,
      ∫ y, (forwardDifference l h (fun z ↦ forcing (farField Ubar) z i) y +
          (1 / 2 : ℝ) * Stationary.gradientRepresentative u (y + coordinateStep l h) i l) *
        Stationary.representative (Stationary.differenceQuotient l h u) y i =
      (∫ y, forwardDifference l h (fun z ↦ forcing (farField Ubar) z i) y *
          Stationary.representative (Stationary.differenceQuotient l h u) y i) +
        (1 / 2 : ℝ) * ∫ y, Stationary.gradientRepresentative u (y + coordinateStep l h) i l *
          Stationary.representative (Stationary.differenceQuotient l h u) y i := fun i ↦ by
    have hV2 : MemLp (fun y ↦
        Stationary.representative (Stationary.differenceQuotient l h u) y i) 2 volume :=
      (Stationary.memLp_representative _).eval_piLp i
    have i1 : Integrable fun y ↦ forwardDifference l h (fun z ↦ forcing (farField Ubar) z i) y *
        Stationary.representative (Stationary.differenceQuotient l h u) y i :=
      (memLp_forwardDifference (memLp_two_forcing_farField hP i) l h).integrable_mul
        (q := 2) hV2
    have i2 : Integrable fun y ↦
        Stationary.gradientRepresentative u (y + coordinateStep l h) i l *
          Stationary.representative (Stationary.differenceQuotient l h u) y i :=
      (memLp_two_comp_add_right (Stationary.memLp_gradientRepresentative u i l)
        (coordinateStep l h)).integrable_mul (q := 2) hV2
    rw [← integral_const_mul, ← integral_add i1 (i2.const_mul _)]
    exact integral_congr_ae (.of_forall fun y ↦ by ring)
  have hsum := Finset.sum_congr rfl fun (i : Fin 3) (_ : i ∈ Finset.univ) ↦
    (integral_energy_differenceQuotient_component hP hu hweak i l hh).trans
      (congrArg (fun t ↦ _ + t + _) (hsplit i))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  rw [hpr, add_zero] at hsum
  linear_combination hsum

/-! ### The transport of `V` drops out: from the flux form to (2.14) -/

include hP hu in
/-- **The nonlinear term of (2.14), from the flux form** (pp. 11-12). For a component `i`, a
direction `eₗ`, `h ≠ 0` and `V = D_h U_near`, `B_h = D_h b`, `W = b + u`,

`Σⱼ ⟨D_h(WᵢWⱼ), ∂ⱼVᵢ⟩ = -Σⱼ ⟨τ_h Wⱼ ∂ⱼB_{h,i}, Vᵢ⟩ - Σⱼ ⟨(Vⱼ + B_{h,j}) ∂ⱼWᵢ, Vᵢ⟩`.

The discrete product rule gives `D_h(WᵢWⱼ) = τ_h Wⱼ D_h Wᵢ + Wᵢ D_h Wⱼ` with `D_h W = V + B_h`,
"`D_h(W·∇W) = (τ_h W·∇)(V + B_h) + ((V + B_h)·∇)W`". The fields `τ_h W = τ_h b + (u + h V)` and
`V + B_h` are divergence free, so `Σⱼ ∫ Aⱼ ∂ⱼ(f Vᵢ) = 0` for each of them
(`NavierStokes.Stationary.sum_integral_convection_product_eq_zero`), and the transport of `V`
vanishes, `Σⱼ ∫ τ_h Wⱼ ∂ⱼVᵢ Vᵢ = 0`
(`NavierStokes.Stationary.sum_integral_convection_self_eq_zero`): "the transport of `V`
vanish[es] … because `∇·V = ∇·W = 0`". The statement includes that the integrands of the two
terms on the right are integrable. -/
theorem sum_integral_flux_differenceQuotient (i l : Fin 3) {h : ℝ} (hh : h ≠ 0) :
    (∀ j : Fin 3, Integrable fun y ↦
      (farField Ubar + Stationary.representative u) (y + coordinateStep l h) j *
        ∂[j] (forwardDifference l h fun z ↦ farField Ubar z i) y *
        Stationary.representative (Stationary.differenceQuotient l h u) y i) ∧
    (∀ j : Fin 3, Integrable fun y ↦
      (Stationary.representative (Stationary.differenceQuotient l h u) y j +
          forwardDifference l h (fun z ↦ farField Ubar z j) y) *
        (∂[j] (fun z ↦ farField Ubar z i) y + Stationary.gradientRepresentative u y i j) *
        Stationary.representative (Stationary.differenceQuotient l h u) y i) ∧
    ∑ j, ∫ y, forwardDifference l h (fun z ↦
          (farField Ubar + Stationary.representative u) z i *
            (farField Ubar + Stationary.representative u) z j) y *
        Stationary.gradientRepresentative (Stationary.differenceQuotient l h u) y i j =
      -(∑ j, ∫ y,
          (farField Ubar + Stationary.representative u) (y + coordinateStep l h) j *
            ∂[j] (forwardDifference l h fun z ↦ farField Ubar z i) y *
            Stationary.representative (Stationary.differenceQuotient l h u) y i) -
        ∑ j, ∫ y,
          (Stationary.representative (Stationary.differenceQuotient l h u) y j +
              forwardDifference l h (fun z ↦ farField Ubar z j) y) *
            (∂[j] (fun z ↦ farField Ubar z i) y + Stationary.gradientRepresentative u y i j) *
            Stationary.representative (Stationary.differenceQuotient l h u) y i := by
  obtain ⟨M, -, hMb, hMd, hMB⟩ := exists_abs_farField_le hP
  have hb := contDiff_farField hP.contDiffOn
  have hbdiv := divergence_farField hP.contDiffOn hP.divergenceFree
  have hb4 : MemLp (farField Ubar) 4 volume :=
    (farField_integrability hP.contDiffOn hP.divergenceFree hP.A_homogeneous hP.A_contDiffAt
      hP.farField).2.2.2.2
  obtain ⟨C₀, hC₀⟩ := exists_bound_iteratedFDeriv_farField hP.contDiffOn hP.divergenceFree
    hP.A_homogeneous hP.A_contDiffAt hP.farField 0
  have hbn : ∀ y, ‖farField Ubar y‖ ≤ C₀ := fun y ↦
    norm_iteratedFDeriv_zero.symm.le.trans (hC₀ y)
  have hbi : ∀ k : Fin 3, ContDiff ℝ (⊤ : ℕ∞) fun z ↦ farField Ubar z k := fun k ↦
    Stationary.contDiff_component hb k
  have hbk4 : ∀ k : Fin 3, MemLp (fun z ↦ farField Ubar z k) 4 volume := fun k ↦
    hb4.eval_piLp k
  obtain ⟨a, ha⟩ : ∃ a : ℝ^3, a = coordinateStep l h := ⟨_, rfl⟩
  obtain ⟨Vh, hVh⟩ : ∃ Vh : H, Vh = Stationary.differenceQuotient l h u := ⟨_, rfl⟩
  rw [← ha, ← hVh]
  -- The advecting field `τ_h b`, with `τ_h u = u + h V`.
  have hβ₁ : ContDiff ℝ 1 fun y ↦ farField Ubar (y + a) :=
    (hb.of_le (by simp)).comp (contDiff_id.add contDiff_const)
  have hβ₁div : ∀ x, PDE.divergence (fun y ↦ farField Ubar (y + a)) x = 0 := fun x ↦
    (PDE.divergence_comp_add_right _ a x).trans (hbdiv _)
  have hβ₁4 : MemLp (fun y ↦ farField Ubar (y + a)) 4 volume :=
    hb4.comp_measurePreserving (measurePreserving_add_right volume a)
  have hwdiv : Stationary.divergenceCLM (u + h • Vh) = 0 :=
    hVh ▸ Stationary.divergenceCLM_add_smul_differenceQuotient l h hu
  -- The advecting field `B_h`, with `V`.
  have hβ₂ : ContDiff ℝ 1 fun y ↦ h⁻¹ • (farField Ubar (y + a) - farField Ubar y) :=
    (hβ₁.sub (hb.of_le (by simp))).const_smul h⁻¹
  have hβ₂div : ∀ x,
      PDE.divergence (fun y ↦ h⁻¹ • (farField Ubar (y + a) - farField Ubar y)) x = 0 :=
    fun x ↦ by
      rw [PDE.divergence_smul_comp_add_sub (hb.differentiable (by simp)) a h⁻¹ x, hbdiv,
        hbdiv, sub_zero, mul_zero]
  have hβ₂b : ∀ x, ‖h⁻¹ • (farField Ubar (x + a) - farField Ubar x)‖ ≤ |h⁻¹| * (C₀ + C₀) :=
    fun x ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add (hbn _) (hbn _))) (abs_nonneg _)
  have hβ₂4 : MemLp (fun y ↦ h⁻¹ • (farField Ubar (y + a) - farField Ubar y)) 4 volume :=
    (hβ₁4.sub hb4).const_smul h⁻¹
  have hVdiv : Stationary.divergenceCLM Vh = 0 :=
    hVh ▸ Stationary.divergenceCLM_differenceQuotient l h hu
  -- The scalar `B_{h,i}`.
  have hdiff : Differentiable ℝ fun z ↦ farField Ubar z i := (hbi i).differentiable (by simp)
  have hDφ : ∀ (j : Fin 3) (x : ℝ^3),
      ∂[j] (forwardDifference l h fun z ↦ farField Ubar z i) x =
        forwardDifference l h (fun y ↦ ∂[j] (fun z ↦ farField Ubar z i) y) x := fun j x ↦
    partialDeriv_forwardDifference hdiff j l h x
  have hDφb : ∀ (j : Fin 3) (x : ℝ^3),
      |∂[j] (forwardDifference l h fun z ↦ farField Ubar z i) x| ≤ |h⁻¹| * (M + M) :=
    fun j x ↦ by
      rw [hDφ j x, forwardDifference, abs_mul]
      exact mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans (add_le_add (hMd i j _) (hMd i j _))) (abs_nonneg _)
  have hDφ2 : ∀ j : Fin 3,
      MemLp (∂[j] (forwardDifference l h fun z ↦ farField Ubar z i)) 2 volume := fun j ↦ by
    have e : ∂[j] (forwardDifference l h fun z ↦ farField Ubar z i) =
        forwardDifference l h (fun y ↦ ∂[j] (fun z ↦ farField Ubar z i) y) := funext (hDφ j)
    rw [e]
    exact memLp_forwardDifference (memLp_two_partialDeriv_farField hP i j) l h
  -- The three identities `Σⱼ ∫ Aⱼ ∂ⱼ(f g) = 0`.
  obtain ⟨I1a, I1b, T1⟩ := Stationary.sum_integral_convection_product_eq_zero hβ₁ hβ₁div
    (fun x ↦ hbn (x + a)) hβ₁4 hwdiv (contDiff_forwardDifference (hbi i) l h) (hMB l h hh i)
    (memLp_forwardDifference (hbk4 i) l h) hDφb hDφ2 (Vh i) (Vh i)
  obtain ⟨I1s, T1s⟩ := Stationary.sum_integral_convection_self_eq_zero hβ₁ hβ₁div
    (fun x ↦ hbn (x + a)) hwdiv (Vh i)
  obtain ⟨I2a, I2b, T2⟩ := Stationary.sum_integral_convection_product_eq_zero hβ₂ hβ₂div hβ₂b
    hβ₂4 hVdiv (hbi i) (hMb i) (hbk4 i) (hMd i)
    (fun j ↦ memLp_two_partialDeriv_farField hP i j) (u i) (Vh i)
  -- Almost everywhere: `τ_h u = u + h V` and `V = D_h u`.
  have hae1 : ∀ j : Fin 3, (fun y ↦ Stationary.representative (u + h • Vh) y j) =ᵐ[volume]
      fun y ↦ Stationary.representative u (y + a) j := fun j ↦ by
    rw [hVh, ha]
    exact Stationary.representative_add_smul_differenceQuotient_ae l h u j
  have hVae : ∀ k : Fin 3, (fun y ↦ Stationary.representative Vh y k) =ᵐ[volume]
      forwardDifference l h fun y ↦ Stationary.representative u y k := fun k ↦ by
    rw [hVh]
    exact Stationary.representative_differenceQuotient_ae l h u k
  -- The flux term is the sum of the second families of the two identities.
  have hflux : ∀ j : Fin 3, ∫ y, forwardDifference l h (fun z ↦
        (farField Ubar + Stationary.representative u) z i *
          (farField Ubar + Stationary.representative u) z j) y *
      Stationary.gradientRepresentative Vh y i j =
      (∫ x, ((h⁻¹ • (farField Ubar (x + a) - farField Ubar x)) j +
            Stationary.representative Vh x j) *
          (farField Ubar x i + (wkpBaseCoordinateCLM (u i) : ℝ^3 → ℝ) x) *
          (wkpCoordinateCLM (singleDerivIndex 3 j) (Vh i) : ℝ^3 → ℝ) x) +
        ∫ x, (farField Ubar (x + a) j + Stationary.representative (u + h • Vh) x j) *
          (forwardDifference l h (fun z ↦ farField Ubar z i) x +
            (wkpBaseCoordinateCLM (Vh i) : ℝ^3 → ℝ) x) *
          (wkpCoordinateCLM (singleDerivIndex 3 j) (Vh i) : ℝ^3 → ℝ) x := fun j ↦ by
    rw [← integral_add (I2b j) (I1b j)]
    refine integral_congr_ae ?_
    filter_upwards [hae1 j, hVae i, hVae j] with y h1 h2 h3
    rw [h1]
    have h2' : (wkpBaseCoordinateCLM (Vh i) : ℝ^3 → ℝ) y =
        forwardDifference l h (fun z ↦ Stationary.representative u z i) y := h2
    have h3' : Stationary.representative Vh y j =
        forwardDifference l h (fun z ↦ Stationary.representative u z j) y := h3
    rw [h2', h3', forwardDifference_mul' l h
      (fun z ↦ (farField Ubar + Stationary.representative u) z i)
      (fun z ↦ (farField Ubar + Stationary.representative u) z j) y]
    simp only [forwardDifference, ← ha, Pi.add_apply, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul, Stationary.gradientRepresentative,
      Stationary.gradientCLM_apply, Stationary.representative_apply, Stationary.massCLM_apply]
    ring
  -- The first family of the identity for `τ_h W`: the term of (2.14) and the transport of `V`.
  have hA : ∀ j : Fin 3, Integrable fun x ↦
      (farField Ubar + Stationary.representative u) (x + a) j *
        ∂[j] (forwardDifference l h fun z ↦ farField Ubar z i) x *
        Stationary.representative Vh x i := fun j ↦ by
    refine ((I1a j).sub (I1s j)).congr ?_
    filter_upwards [hae1 j] with y h1
    simp only [Pi.sub_apply]
    rw [h1]
    simp only [Pi.add_apply, PiLp.add_apply, Stationary.representative_apply,
      Stationary.massCLM_apply]
    ring
  have h1a : ∀ j : Fin 3, ∫ x, (farField Ubar (x + a) j +
        Stationary.representative (u + h • Vh) x j) *
      (∂[j] (forwardDifference l h fun z ↦ farField Ubar z i) x +
        (wkpCoordinateCLM (singleDerivIndex 3 j) (Vh i) : ℝ^3 → ℝ) x) *
      (wkpBaseCoordinateCLM (Vh i) : ℝ^3 → ℝ) x =
      (∫ x, (farField Ubar + Stationary.representative u) (x + a) j *
        ∂[j] (forwardDifference l h fun z ↦ farField Ubar z i) x *
        Stationary.representative Vh x i) +
      ∫ x, (farField Ubar (x + a) j + Stationary.representative (u + h • Vh) x j) *
        (wkpCoordinateCLM (singleDerivIndex 3 j) (Vh i) : ℝ^3 → ℝ) x *
        (wkpBaseCoordinateCLM (Vh i) : ℝ^3 → ℝ) x := fun j ↦ by
    rw [← integral_add (hA j) (I1s j)]
    refine integral_congr_ae ?_
    filter_upwards [hae1 j] with y h1
    rw [h1]
    simp only [Pi.add_apply, PiLp.add_apply, Stationary.representative_apply,
      Stationary.massCLM_apply]
    ring
  -- The first family of the identity for `V + B_h`: the last term of (2.14).
  have h2a : ∀ j : Fin 3, ∫ x, ((h⁻¹ • (farField Ubar (x + a) - farField Ubar x)) j +
        Stationary.representative Vh x j) *
      (∂[j] (fun z ↦ farField Ubar z i) x +
        (wkpCoordinateCLM (singleDerivIndex 3 j) (u i) : ℝ^3 → ℝ) x) *
      (wkpBaseCoordinateCLM (Vh i) : ℝ^3 → ℝ) x =
      ∫ y, (Stationary.representative Vh y j +
          forwardDifference l h (fun z ↦ farField Ubar z j) y) *
        (∂[j] (fun z ↦ farField Ubar z i) y + Stationary.gradientRepresentative u y i j) *
        Stationary.representative Vh y i := fun j ↦
    integral_congr_ae (.of_forall fun y ↦ by
      simp only [forwardDifference, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, ← ha,
        Stationary.gradientRepresentative, Stationary.gradientCLM_apply,
        Stationary.representative_apply, Stationary.massCLM_apply]
      ring)
  have hB : ∀ j : Fin 3, Integrable fun y ↦ (Stationary.representative Vh y j +
        forwardDifference l h (fun z ↦ farField Ubar z j) y) *
      (∂[j] (fun z ↦ farField Ubar z i) y + Stationary.gradientRepresentative u y i j) *
      Stationary.representative Vh y i := fun j ↦
    (I2a j).congr (.of_forall fun y ↦ by
      simp only [forwardDifference, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, ← ha,
        Stationary.gradientRepresentative, Stationary.gradientCLM_apply,
        Stationary.representative_apply, Stationary.massCLM_apply]
      ring)
  refine ⟨hA, hB, ?_⟩
  simp only [hflux, h1a, h2a, Finset.sum_add_distrib] at T1 T2 ⊢
  linear_combination T1 + T2 - T1s

include hP hu hweak in
/-- **Equation (2.14)** (arXiv:2509.25116v3, p. 12), for `u ∈ H¹`, before any smoothness is
known. Let `Ū` have the profile clauses of Assumption 1 and let `u ∈ H¹(ℝ³)³` be divergence
free with `U_far + u` a weak solution of the profile equation. With `b = U_far`, `W = u + b`,
`F` the forcing (2.7), `τ_h f(ξ) = f(ξ + h eₗ)`, `D_h f = h⁻¹ (τ_h f - f)`, `V = D_h u` and
`B_h = D_h b`, for every direction `ℓ` and every `h ≠ 0`,

`‖∇V‖² + ¼ ‖V‖² = ½ ⟨τ_h ∂_ℓ u, V⟩ + ⟨D_h F, V⟩ - ⟨(τ_h W·∇)B_h, V⟩ - ⟨((V + B_h)·∇)W, V⟩`.

All norms and pairings are in `L²`, by components; `∇V` and `∇u` are the weak gradients.

The proof follows the order of the paper, with the changes listed in the module docstring.
The difference quotient of the weak equation, with the pressure, is tested with the compactly
supported `H¹` field `χ_R V`, and `R → ∞`: this is `sum_integral_energy_differenceQuotient`,
in which the pressure has dropped out because `∇·V = 0`. (`nearField_tested` is the same density
step for the equation itself; it is not used here.) The nonlinear term is rewritten with the
discrete product rule, and the transport of `V` drops out because `∇·W = 0`:
`sum_integral_flux_differenceQuotient`. All the integrals converge:
`integrable_energy_differenceQuotient`. -/
theorem energy_differenceQuotient_eq (l : Fin 3) {h : ℝ} (hh : h ≠ 0) :
    (∑ i, ∑ j, ∫ y,
        Stationary.gradientRepresentative (Stationary.differenceQuotient l h u) y i j ^ 2) +
      (1 / 4 : ℝ) * ∑ i, ∫ y,
        Stationary.representative (Stationary.differenceQuotient l h u) y i ^ 2 =
    (1 / 2 : ℝ) * (∑ i, ∫ y,
        Stationary.gradientRepresentative u (y + coordinateStep l h) i l *
          Stationary.representative (Stationary.differenceQuotient l h u) y i) +
      (∑ i, ∫ y, forwardDifference l h (fun z ↦ forcing (farField Ubar) z i) y *
          Stationary.representative (Stationary.differenceQuotient l h u) y i) -
      (∑ i, ∑ j, ∫ y,
        (farField Ubar + Stationary.representative u) (y + coordinateStep l h) j *
          ∂[j] (forwardDifference l h fun z ↦ farField Ubar z i) y *
          Stationary.representative (Stationary.differenceQuotient l h u) y i) -
      ∑ i, ∑ j, ∫ y,
        (Stationary.representative (Stationary.differenceQuotient l h u) y j +
            forwardDifference l h (fun z ↦ farField Ubar z j) y) *
          (∂[j] (fun z ↦ farField Ubar z i) y + Stationary.gradientRepresentative u y i j) *
          Stationary.representative (Stationary.differenceQuotient l h u) y i := by
  have h1 := sum_integral_energy_differenceQuotient hP hu hweak l hh
  have hflux := fun i ↦ (sum_integral_flux_differenceQuotient hP hu i l hh).2.2
  simp only [hflux, Finset.sum_sub_distrib, Finset.sum_neg_distrib] at h1
  linear_combination h1

include hP hu in
/-- **Every term of (2.14) is the integral of an integrable function**: the squares of the
components of `∇V` and of `V`, and the integrands of the four pairings on the right. So the
identity `energy_differenceQuotient_eq` is an identity between convergent integrals. The first four
are products of square-integrable functions; the last two are in
`sum_integral_flux_differenceQuotient`. -/
theorem integrable_energy_differenceQuotient (l : Fin 3) {h : ℝ} (hh : h ≠ 0) :
    (∀ i j : Fin 3, Integrable fun y ↦
      Stationary.gradientRepresentative (Stationary.differenceQuotient l h u) y i j ^ 2) ∧
    (∀ i : Fin 3, Integrable fun y ↦
      Stationary.representative (Stationary.differenceQuotient l h u) y i ^ 2) ∧
    (∀ i : Fin 3, Integrable fun y ↦
      Stationary.gradientRepresentative u (y + coordinateStep l h) i l *
        Stationary.representative (Stationary.differenceQuotient l h u) y i) ∧
    (∀ i : Fin 3, Integrable fun y ↦
      forwardDifference l h (fun z ↦ forcing (farField Ubar) z i) y *
        Stationary.representative (Stationary.differenceQuotient l h u) y i) ∧
    (∀ i j : Fin 3, Integrable fun y ↦
      (farField Ubar + Stationary.representative u) (y + coordinateStep l h) j *
        ∂[j] (forwardDifference l h fun z ↦ farField Ubar z i) y *
        Stationary.representative (Stationary.differenceQuotient l h u) y i) ∧
    ∀ i j : Fin 3, Integrable fun y ↦
      (Stationary.representative (Stationary.differenceQuotient l h u) y j +
          forwardDifference l h (fun z ↦ farField Ubar z j) y) *
        (∂[j] (fun z ↦ farField Ubar z i) y + Stationary.gradientRepresentative u y i j) *
        Stationary.representative (Stationary.differenceQuotient l h u) y i := by
  have hV2 : ∀ i : Fin 3, MemLp (fun y ↦
      Stationary.representative (Stationary.differenceQuotient l h u) y i) 2 volume := fun i ↦
    (Stationary.memLp_representative _).eval_piLp i
  exact ⟨fun i j ↦ (Stationary.memLp_gradientRepresentative _ i j).integrable_sq,
    fun i ↦ (hV2 i).integrable_sq,
    fun i ↦ (memLp_two_comp_add_right (Stationary.memLp_gradientRepresentative u i l)
      (coordinateStep l h)).integrable_mul (q := 2) (hV2 i),
    fun i ↦ (memLp_forwardDifference (memLp_two_forcing_farField hP i) l h).integrable_mul
      (q := 2) (hV2 i),
    fun i ↦ (sum_integral_flux_differenceQuotient hP hu i l hh).1,
    fun i ↦ (sum_integral_flux_differenceQuotient hP hu i l hh).2.1⟩

end NavierStokes.Nonuniqueness.Exact
