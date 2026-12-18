/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Uniqueness.ClassicalWeak
import PDE.FDeriv.PartialDeriv.Support

import BoussinesqBlowup.Main
import EulerBlowup.Ring
import BoussinesqBlowup.Hypotheses
public import EulerBlowup.Ring3D.Cyl
import EulerBlowup.Ring3D.Potential
import EulerBlowup.Ring3D.Lit3.PotentialTheory3
import BoussinesqBlowup.Uniqueness.LipschitzSolutions.LipschitzFields
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init
import Mathlib.Topology.UniformSpace.Uniformizable

/-!
# The Leray projection on `R^3`

We define the square integrable vector fields `L2Vec3` on `R^3` and the orthogonal projection
`lerayQ3` onto the weakly curl-free fields, the fields orthogonal to every curl of a test field. Its
kernel is the weakly divergence-free fields, and this is what lets the three-dimensional uniqueness
proof do without the pressure. We also prove the integrations by parts that the energy argument
needs for Lipschitz square integrable fields.

## Main definitions

* `L2Vec3`, `toL2Vec3`: the square integrable vector fields on `R^3`, and the class of a field.
* `curlTests3`, `gradTests3`: the spans of the curls of smooth compactly supported fields and of
  the gradients of smooth compactly supported functions.
* `curlFreeL2_3`, `divFreeL2_3`: the weakly curl-free and the weakly divergence-free fields, the
  orthogonal complements of `curlTests3` and `gradTests3`.
* `lerayQ3`: the orthogonal projection onto `curlFreeL2_3`.

## Main results

* `lerayQ3_ker`: the kernel of `lerayQ3` is `divFreeL2_3`, and `lerayQ3 v` is orthogonal to every
  weakly divergence-free field.
* `s_unq_4_auxHodge`: for square integrable `A`, `B`, `Φ`, `W` with `A`, `B`, `W` Lipschitz and
  divergence free, if `B - A - Φ` is weakly curl free then `B - A` and `Φ` have the same inner
  product with `W`.
* `s_unq_4_aux_transport`: transport by a divergence-free field conserves `L²` mass.
* `s_unq_4_auxIBP`: the convective term integrates by parts against test fields.

## How it works

The kernel of `lerayQ3` is the closure of `curlTests3`. It lies in the weakly divergence-free
fields, since the gradient of a test function is orthogonal to the curl of a test field. For the
converse, a weakly divergence-free field orthogonal to the kernel is weakly curl free as well. Its
components are then weakly harmonic, because `Δφ = ∇ (div φ) - curl (curl φ)`, and they vanish by
the field `weylLiouville_L2` of `Lit3.potential_theory_R3`. So the kernel is all of the weakly
divergence-free fields. A Lipschitz square integrable field that is divergence free almost
everywhere is weakly divergence free, so `lerayQ3` kills it. In `s_unq_4_auxHodge` the field
`B - A - Φ` is weakly curl free, so `lerayQ3` fixes it, while it kills `A` and `B`. Hence
`B - A - Φ = -lerayQ3 Φ`, which is orthogonal to the divergence-free `W`. The weak equations of two
solutions say only that the increment of their difference minus the integrated convective
difference is weakly curl free, and with this lemma the proof of `uniqueness_lipschitz3` pairs the
increment with a divergence-free field and never meets the pressure.

## References

* H. Weyl, *The method of orthogonal projection in potential theory*, Duke Math. J. 7 (1940),
  411–444, [doi:10.1215/S0012-7094-40-00725-6](https://doi.org/10.1215/S0012-7094-40-00725-6).
  As its review JFM 66.0444.01 summarises, on a domain in space the square integrable vector fields
  split orthogonally into the closure of the curls of fields that vanish near the boundary and the
  weakly curl-free fields, and the weakly divergence-free fields split into the closure of the
  curls and the fields that are weakly divergence free and weakly curl free, whose components are
  harmonic. On `R^3` square integrability makes the last space zero, and the two splittings become
  `lerayQ3` and `lerayQ3_ker`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric InnerProductSpace Laplacian
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring3D

open PDE

/-- Square integrable vector fields on `R^3`. -/
abbrev L2Vec3 : Type := Lp R3 2 (volume : Measure R3)

/-- The class in `L2Vec3` of a field, or 0 when the field is not square integrable. -/
def toL2Vec3 (v : R3 → R3) : L2Vec3 := by
  classical
  exact if h : MemLp v 2 (volume : Measure R3) then h.toLp v else 0

/-- The span in `L2Vec3` of the curls of smooth compactly supported fields. -/
def curlTests3 : Submodule ℝ L2Vec3 :=
  Submodule.span ℝ
    {v | ∃ φ : R3 → R3, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ v = toL2Vec3 (curl3 φ)}

/-- The span in `L2Vec3` of the gradients of smooth compactly supported functions. -/
def gradTests3 : Submodule ℝ L2Vec3 :=
  Submodule.span ℝ {v | ∃ φ : R3 → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
    v = toL2Vec3 (fun x ↦ ∑ i : Fin 3, (pd3 i φ x) • e3 i)}

/-- The weakly curl-free fields: the orthogonal complement of the curls of test fields. -/
abbrev curlFreeL2_3 : Submodule ℝ L2Vec3 := curlTests3ᗮ
/-- The weakly divergence-free fields: the orthogonal complement of the gradients of test
functions. -/
abbrev divFreeL2_3 : Submodule ℝ L2Vec3 := gradTests3ᗮ

/-- The weakly curl-free subspace is closed, so it has an orthogonal projection. -/
instance instHasOrthogonalProjectionCurlFree3 : curlFreeL2_3.HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace _

/-- The orthogonal projection onto the weakly curl-free fields. -/
def lerayQ3 : L2Vec3 →L[ℝ] L2Vec3 := curlFreeL2_3.subtypeL ∘L curlFreeL2_3.orthogonalProjectionOnto

/-- A Lipschitz, square integrable field on `R^3` is bounded. -/
private theorem uniq_lip_L2_bounded3 {F : Type*} [NormedAddCommGroup F]
    (v : R3 → F) (L : NNReal) (hv : LipschitzWith L v) (h2 : MemLp v 2 volume) :
    ∃ C : ℝ, ∀ x, ‖v x‖ ≤ C :=
  BoussinesqBlowup.SolutionConstruction.bounded_of_lipschitzWith_memLp_two volume 3
    (by positivity : (0 : ℝ) < π * 4 / 3)
    (fun x r hr ↦ by cas)
    v L hv h2

/-- The partial derivatives of a constant vanish. -/
private theorem s_unq_2_auxPdConst (c : ℝ) (i : Fin 3) (x : R3) : pd3 i (fun _ ↦ c) x = 0 := by
  simp [pd3]

/-- Second partial derivatives of a smooth function on `R^3` commute. -/
private theorem s_unq_2_auxPdComm (φ : R3 → ℝ) (hφ : ContDiff ℝ ∞ φ) (i j : Fin 3) (x : R3) :
    pd3 i (pd3 j φ) x = pd3 j (pd3 i φ) x := by
  apply partialDeriv_partialDeriv_comm; (apply ContDiff.of_le <;> first | assumption | simp)

/-- The `L²` inner product of a square integrable field with `d` is the integral of the pointwise
dot product. -/
private theorem s_unq_2_auxInner (F : R3 → R3) (hF : MemLp F 2 volume) (d : L2Vec3) :
    inner ℝ (toL2Vec3 F) d = ∫ x, ((F x) 0 * (d x) 0 + (F x) 1 * (d x) 1 + (F x) 2 * (d x) 2) := by
  rw [toL2Vec3, dite_eq_left hF, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hF.coeFn_toLp] with x hx
  rw [hx, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- The `L²` inner product of two square integrable fields is the integral of their dot product. -/
private theorem s_unq_2_auxInner2 (F G : R3 → R3) (hF : MemLp F 2 volume) (hG : MemLp G 2 volume) :
    inner ℝ (toL2Vec3 F) (toL2Vec3 G) =
      ∫ x, ((F x) 0 * (G x) 0 + (F x) 1 * (G x) 1 + (F x) 2 * (G x) 2) := by
  rw [s_unq_2_auxInner F hF]
  refine integral_congr_ae ?_
  have hG' : (toL2Vec3 G : R3 → R3) =ᵐ[volume] G := by
    rw [toL2Vec3, dite_eq_left hG]
    exact hG.coeFn_toLp
  filter_upwards [hG'] with x hx
  rw [hx]

/-- `toL2Vec3` commutes with subtraction of square integrable fields. -/
private theorem s_unq_2_auxSub (F G : R3 → R3) (hF : MemLp F 2 volume) (hG : MemLp G 2 volume) :
    toL2Vec3 F - toL2Vec3 G = toL2Vec3 (F - G) := by
  rw [toL2Vec3, dite_eq_left hF, toL2Vec3, dite_eq_left hG, toL2Vec3, dite_eq_left (hF.sub hG)]
  exact (MemLp.toLp_sub hF hG).symm

/-- `toL2Vec3` commutes with addition of square integrable fields. -/
private theorem s_unq_2_auxAdd (F G : R3 → R3) (hF : MemLp F 2 volume) (hG : MemLp G 2 volume) :
    toL2Vec3 F + toL2Vec3 G = toL2Vec3 (F + G) := by
  rw [toL2Vec3, dite_eq_left hF, toL2Vec3, dite_eq_left hG, toL2Vec3, dite_eq_left (hF.add hG)]
  exact (MemLp.toLp_add hF hG).symm

/-- The gradient of a test function is continuous, compactly supported and square integrable. -/
private theorem s_unq_2_auxGradMem (φ : R3 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Continuous (fun x ↦ ∑ i : Fin 3, (pd3 i φ x) • e3 i) ∧
    HasCompactSupport (fun x ↦ ∑ i : Fin 3, (pd3 i φ x) • e3 i) ∧
    MemLp (fun x ↦ ∑ i : Fin 3, (pd3 i φ x) • e3 i) 2 volume := by
  have hcont : Continuous (fun x ↦ ∑ i : Fin 3, (pd3 i φ x) • e3 i) :=
    continuous_finsetSum _ fun i _ ↦
      (contDiff_top_partialDeriv (i := i) hφ).continuous.smul continuous_const
  have hsupp : HasCompactSupport (fun x ↦ ∑ i : Fin 3, (pd3 i φ x) • e3 i) :=
    HasCompactSupport.intro hc fun x hx ↦ by simp [pd3, fderiv_of_notMem_tsupport ℝ hx]
  exact ⟨hcont, hsupp, hcont.memLp_of_hasCompactSupport hsupp⟩

/-- Outside the support of a field, the partial derivatives of its components vanish. -/
private theorem s_unq_2_auxCompZero (ψ : R3 → R3) (x : R3) (hx : x ∉ tsupport ψ) (i j : Fin 3) :
    pd3 i (fun y ↦ ψ y j) x = 0 := by
  refine (PDE.partialDeriv_eq_zero_of_notMem_tsupport i (fun h ↦ hx ?_))
  exact closure_mono (fun y hy ↦ by
    intro h0
    exact hy (by simp [h0])) h

/-- The curl of a smooth compactly supported field is continuous, compactly supported and square
integrable. -/
private theorem s_unq_2_auxCurlMem (ψ : R3 → R3) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    Continuous (curl3 ψ) ∧ HasCompactSupport (curl3 ψ) ∧ MemLp (curl3 ψ) 2 volume := by
  have hp : ∀ i j, Continuous (pd3 i (fun y ↦ ψ y j)) := fun i j ↦
    (contDiff_top_partialDeriv (i := i) (s_pot_8_auxA1 ψ hψ j)).continuous
  have hcont : Continuous (curl3 ψ) := by
    unfold curl3
    exact ((((hp 1 2).sub (hp 2 1)).smul continuous_const).add
      (((hp 2 0).sub (hp 0 2)).smul continuous_const)).add
      (((hp 0 1).sub (hp 1 0)).smul continuous_const)
  have hsupp : HasCompactSupport (curl3 ψ) :=
    HasCompactSupport.intro hc fun x hx ↦ by simp [curl3, s_unq_2_auxCompZero ψ x hx]
  exact ⟨hcont, hsupp, hcont.memLp_of_hasCompactSupport hsupp⟩

/-- For a test function `φ` and a smooth `g`, `∫ ∂_a φ ∂_b g = ∫ ∂_b φ ∂_a g`, by integrating by
parts twice. -/
private theorem s_unq_2_auxSymm (φ g : R3 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (hg : ContDiff ℝ ∞ g) (a b : Fin 3) :
    ∫ x, pd3 a φ x * pd3 b g x = ∫ x, pd3 b φ x * pd3 a g x := by
  rw [Lit3.newton3_poisson_aux_ibp (pd3 a φ) g (contDiff_top_partialDeriv (i := a) hφ)
      (HasCompactSupport.partialDeriv hcφ a) hg b,
    Lit3.newton3_poisson_aux_ibp (pd3 b φ) g (contDiff_top_partialDeriv (i := b) hφ)
      (HasCompactSupport.partialDeriv hcφ b) hg a]
  simp_rw [s_unq_2_auxPdComm φ hφ b a]

/-- `∂_a φ ∂_b g` is integrable for a test function `φ` and a smooth `g`. -/
private theorem s_unq_2_auxInt (φ g : R3 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
    (hg : ContDiff ℝ ∞ g) (a b : Fin 3) :
    Integrable (fun x ↦ pd3 a φ x * pd3 b g x) volume :=
  ((contDiff_top_partialDeriv (i := a) hφ).continuous.mul
    (contDiff_top_partialDeriv (i := b) hg).continuous)
    |>.integrable_of_hasCompactSupport ((HasCompactSupport.partialDeriv hcφ a).mul_right)

/-- Gradients of test functions are `L²` orthogonal to curls of test fields. -/
private theorem s_unq_2_auxOrth (φ : R3 → ℝ) (ψ : R3 → R3) (hφ : ContDiff ℝ ∞ φ)
    (hcφ : HasCompactSupport φ)
    (hψ : ContDiff ℝ ∞ ψ) (hcψ : HasCompactSupport ψ) :
    inner ℝ (toL2Vec3 (fun x ↦ ∑ i : Fin 3, (pd3 i φ x) • e3 i)) (toL2Vec3 (curl3 ψ)) = 0 := by
  rw [s_unq_2_auxInner2 _ _ (s_unq_2_auxGradMem φ hφ hcφ).2.2 (s_unq_2_auxCurlMem ψ hψ hcψ).2.2]
  have hs : ∀ x, (∑ i : Fin 3, (pd3 i φ x) • e3 i) 0 * (curl3 ψ x) 0 +
      (∑ i : Fin 3, (pd3 i φ x) • e3 i) 1 * (curl3 ψ x) 1 + (∑ i : Fin 3, (pd3 i φ x) • e3 i) 2 *
        (curl3 ψ x) 2 =
      ((pd3 0 φ x * pd3 1 (fun y ↦ ψ y 2) x - pd3 0 φ x * pd3 2 (fun y ↦ ψ y 1) x) +
      (pd3 1 φ x * pd3 2 (fun y ↦ ψ y 0) x - pd3 1 φ x * pd3 0 (fun y ↦ ψ y 2) x)) +
      (pd3 2 φ x * pd3 0 (fun y ↦ ψ y 1) x - pd3 2 φ x * pd3 1 (fun y ↦ ψ y 0) x) := by
    intro x
    simp [curl3, e3, Fin.sum_univ_three]
    ring
  simp_rw [hs]
  have hI := fun j a b ↦ s_unq_2_auxInt φ (fun y ↦ ψ y j) hφ hcφ (s_pot_8_auxA1 ψ hψ j) a b
  have hS := fun j a b ↦ s_unq_2_auxSymm φ (fun y ↦ ψ y j) hφ hcφ (s_pot_8_auxA1 ψ hψ j) a b
  rw [integral_add, integral_add, integral_sub (hI 2 0 1) (hI 1 0 2),
      integral_sub (hI 0 1 2) (hI 2 1 0),
    integral_sub (hI 1 2 0) (hI 0 2 1), hS 2 0 1, hS 0 1 2, hS 1 2 0]
  · ring
  all_goals first
    | exact ((hI _ _ _).sub (hI _ _ _)).add ((hI _ _ _).sub (hI _ _ _))
    | exact (hI _ _ _).sub (hI _ _ _)

/-- Every gradient test field is weakly curl-free. -/
private theorem s_unq_2_auxLe : gradTests3 ≤ curlTests3ᗮ := by
  refine (Submodule.isOrtho_span.2 ?_).le
  rintro u ⟨φ, hφ, hcφ, rfl⟩ v ⟨ψ, hψ, hcψ, rfl⟩
  exact s_unq_2_auxOrth φ ψ hφ hcφ hψ hcψ

/-- A test function times a basis vector is a smooth compactly supported field. -/
private theorem s_unq_2_auxVec (g : R3 → ℝ) (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (b : Fin 3) :
    ContDiff ℝ ∞ (fun x ↦ g x • e3 b) ∧ HasCompactSupport (fun x ↦ g x • e3 b) := by
  refine ⟨hg.smul contDiff_const, ?_⟩
  exact HasCompactSupport.intro hc fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]

/-- Each component of a field that is weakly divergence-free and weakly curl-free is weakly
harmonic: `∫ d_k Δχ = 0` for every test function `χ`. -/
private theorem s_unq_2_auxWeak (d : L2Vec3) (hd : d ∈ divFreeL2_3) (hc : d ∈ curlFreeL2_3)
    (χ : R3 → ℝ) (hχ : ContDiff ℝ ∞ χ) (hcχ : HasCompactSupport χ) (k : Fin 3) :
    ∫ x, (d x) k * Δ χ x = 0 := by
  have hgrad : ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      inner ℝ (toL2Vec3 (fun x ↦ ∑ i : Fin 3, (pd3 i φ x) • e3 i)) d = 0 := by
    intro φ hφ hcφ
    have hmem : toL2Vec3 (fun x ↦ ∑ i : Fin 3, (pd3 i φ x) • e3 i) ∈ gradTests3 :=
      Submodule.subset_span ⟨φ, hφ, hcφ, rfl⟩
    exact (Submodule.mem_orthogonal _ _).1 hd _ hmem
  have hcurl : ∀ ψ : R3 → R3, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      inner ℝ (toL2Vec3 (curl3 ψ)) d = 0 := by
    intro ψ hψ hcψ
    have hmem : toL2Vec3 (curl3 ψ) ∈ curlTests3 := Submodule.subset_span ⟨ψ, hψ, hcψ, rfl⟩
    exact (Submodule.mem_orthogonal _ _).1 hc _ hmem
  have hs : ∀ i, ContDiff ℝ ∞ (pd3 i χ) := (fun i ↦ contDiff_top_partialDeriv (i := i) hχ)
  have hcs : ∀ i, HasCompactSupport (pd3 i χ) := HasCompactSupport.partialDeriv hcχ
  have hV := fun a b ↦ s_unq_2_auxVec (pd3 a χ) (hs a) (hcs a) b
  have hG := fun a ↦ s_unq_2_auxGradMem (pd3 a χ) (hs a) (hcs a)
  have hC := fun a b ↦ s_unq_2_auxCurlMem _ (hV a b).1 (hV a b).2
  have key : ∀ a b c : Fin 3,
      inner ℝ (toL2Vec3 ((fun x ↦ ∑ i : Fin 3, (pd3 i (pd3 a χ) x) • e3 i) -
        curl3 (fun x ↦ pd3 b χ x • e3 c)
        + curl3 (fun x ↦ pd3 c χ x • e3 b))) d = 0 := by
    intro a b c
    rw [← s_unq_2_auxAdd _ _ ((hG a).2.2.sub (hC b c).2.2) (hC c b).2.2,
      ← s_unq_2_auxSub _ _ (hG a).2.2 (hC b c).2.2, inner_add_left, inner_sub_left,
      hgrad _ (hs a) (hcs a), hcurl _ (hV b c).1 (hV b c).2, hcurl _ (hV c b).1 (hV c b).2]
    ring
  have hpc : ∀ (a b i j : Fin 3) (x : R3), pd3 i (fun y ↦ (pd3 a χ y • e3 b) j) x =
      if j = b then pd3 i (pd3 a χ) x else 0 := by
    intro a b i j x
    by_cases h : j = b
    · subst h; simp [e3]
    · simp [e3, h, s_unq_2_auxPdConst]
  fin_cases k
  · have h := key 0 2 1
    rw [s_unq_2_auxInner _ (((hG 0).2.2.sub (hC 2 1).2.2).add (hC 1 2).2.2)] at h
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply, curl3, hpc]
    simp [e3, Fin.sum_univ_three, Lit3.newton3_poisson_aux_lap χ hχ, s_unq_2_auxPdComm χ hχ 1 0,
        s_unq_2_auxPdComm χ hχ 2 0]
    ring
  · have h := key 1 0 2
    rw [s_unq_2_auxInner _ (((hG 1).2.2.sub (hC 0 2).2.2).add (hC 2 0).2.2)] at h
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply, curl3, hpc]
    simp [e3, Fin.sum_univ_three, Lit3.newton3_poisson_aux_lap χ hχ, s_unq_2_auxPdComm χ hχ 1 0,
        s_unq_2_auxPdComm χ hχ 2 1]
    ring
  · have h := key 2 1 0
    rw [s_unq_2_auxInner _ (((hG 2).2.2.sub (hC 1 0).2.2).add (hC 0 1).2.2)] at h
    rw [← h]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [Pi.add_apply, Pi.sub_apply, curl3, hpc]
    simp [e3, Fin.sum_univ_three, Lit3.newton3_poisson_aux_lap χ hχ, s_unq_2_auxPdComm χ hχ 2 0,
        s_unq_2_auxPdComm χ hχ 2 1]
    ring

/-- A field in `L²` that is both weakly divergence-free and weakly curl-free is zero, by the
Weyl–Liouville field of `Lit3.potential_theory_R3`. -/
private theorem s_unq_2_auxZero (d : L2Vec3) (hd : d ∈ divFreeL2_3) (hc : d ∈ curlFreeL2_3) :
    d = 0 := by
  have hcomp : ∀ k : Fin 3, (fun x ↦ (d x) k) =ᵐ[volume] (0 : R3 → ℝ) := by
    intro k
    have hmem : MemLp (fun x ↦ (d x) k) 2 volume :=
      (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).comp_memLp' (Lp.memLp d)
    exact Lit3.potential_theory_R3.weylLiouville_L2 _ hmem
      (fun φ hφ hcφ ↦ s_unq_2_auxWeak d hd hc φ hφ hcφ k)
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [hcomp 0, hcomp 1, hcomp 2] with x h0 h1 h2
  ext k
  fin_cases k
  · simpa using h0
  · simpa using h1
  · simpa using h2

/-- The kernel of `lerayQ3` is the weakly divergence-free subspace, and `lerayQ3 v` is orthogonal to
every weakly divergence-free field. -/
theorem lerayQ3_ker : LinearMap.ker lerayQ3.toLinearMap = divFreeL2_3 ∧
    ∀ v w : L2Vec3, w ∈ divFreeL2_3 → inner ℝ (lerayQ3 v) w = 0 := by
  have hA : curlTests3ᗮᗮ = divFreeL2_3 := by
    have hle : curlTests3ᗮᗮ ≤ gradTests3ᗮ := Submodule.orthogonal_le s_unq_2_auxLe
    have hbot : curlTests3ᗮᗮᗮ ⊓ gradTests3ᗮ = ⊥ := by
      rw [Submodule.triorthogonal_eq_orthogonal, eq_bot_iff]
      intro d hd
      exact (Submodule.mem_bot ℝ).2 (s_unq_2_auxZero d hd.2 hd.1)
    have h := Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection hle
    rwa [hbot, sup_bot_eq] at h
  have hker : LinearMap.ker lerayQ3.toLinearMap = curlTests3ᗮᗮ := by
    ext v
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, lerayQ3,
        ContinuousLinearMap.coe_comp,
      Function.comp_apply, Submodule.subtypeL_apply, ZeroMemClass.coe_eq_zero,
      Submodule.orthogonalProjectionOnto_eq_zero_iff]
  refine ⟨hker.trans hA, fun v w hw ↦ ?_⟩
  have hv : lerayQ3 v ∈ curlFreeL2_3 := by
    simp only [lerayQ3, ContinuousLinearMap.coe_comp, Function.comp_apply, Submodule.subtypeL_apply]
    exact Submodule.coe_mem _
  rw [← hA] at hw
  exact Submodule.inner_right_of_mem_orthogonal hv hw

/-- The coordinate sum `∑ a i b i` is the inner product on `R^3`. -/
theorem s_unq_4_auxSumInner (a b : R3) : ∑ i : Fin 3, a i * b i = inner ℝ a b := by
  rw [s_cyl_1_aux_fo_inner, Fin.sum_univ_three]

/-- The `L²` inner product of a square integrable field with `d` is the integral of `∑ F_i d_i`. -/
private theorem s_unq_4_aux_hInner (F : R3 → R3) (hF : MemLp F 2 volume) (d : L2Vec3) :
    inner ℝ (toL2Vec3 F) d = ∫ x, ∑ i : Fin 3, (F x) i * (d x) i := by
  rw [toL2Vec3, dite_eq_left hF, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hF.coeFn_toLp] with x hx
  rw [hx, s_unq_4_auxSumInner]

/-- The `L²` inner product of two square integrable fields is the integral of `∑ F_i G_i`. -/
private theorem s_unq_4_aux_hInner2 (F G : R3 → R3) (hF : MemLp F 2 volume)
    (hG : MemLp G 2 volume) :
    inner ℝ (toL2Vec3 F) (toL2Vec3 G) = ∫ x, ∑ i : Fin 3, (F x) i * (G x) i := by
  rw [s_unq_4_aux_hInner F hF]
  refine integral_congr_ae ?_
  have hG' : (toL2Vec3 G : R3 → R3) =ᵐ[volume] G := by
    rw [toL2Vec3, dite_eq_left hG]
    exact hG.coeFn_toLp
  filter_upwards [hG'] with x hx
  rw [hx]

/-- Each component of an `M`-Lipschitz field is `M`-Lipschitz. -/
private theorem s_unq_4_auxCompLip {M : NNReal} (v : R3 → R3) (hv : LipschitzWith M v) (i : Fin 3) :
    LipschitzWith M (fun y ↦ (v y) i) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  calc dist ((v x) i) ((v y) i) = ‖(v x - v y) i‖ := by simp [dist_eq_norm]
    _ ≤ ‖v x - v y‖ := PiLp.norm_apply_le (p := 2) (v x - v y) i
    _ = dist (v x) (v y) := (dist_eq_norm _ _).symm
    _ ≤ M * dist x y := hv.dist_le_mul x y

/-- The partial derivatives of an `M`-Lipschitz function are at most `M` in absolute value. -/
theorem s_unq_4_auxPdBoundS {M : NNReal} (g : R3 → ℝ) (hg : LipschitzWith M g) (x : R3)
    (j : Fin 3) : |pd3 j g x| ≤ M := by
  have h1 : ‖fderiv ℝ g x (e3 j)‖ ≤ ‖fderiv ℝ g x‖ * ‖(e3 j : R3)‖ :=
    ContinuousLinearMap.le_opNorm _ _
  rw [s_cyl_0_aux_e3_norm, mul_one] at h1
  have h2 : ‖fderiv ℝ g x‖ ≤ M := norm_fderiv_le_of_lipschitz ℝ hg
  have : |pd3 j g x| = ‖fderiv ℝ g x (e3 j)‖ := by rw [Real.norm_eq_abs]; rfl
  rw [this]
  exact h1.trans h2
/-- The partial derivatives of the components of an `M`-Lipschitz field are at most `M`. -/
theorem s_unq_4_auxPdBoundV {M : NNReal} (v : R3 → R3) (hv : LipschitzWith M v) (x : R3)
    (i j : Fin 3) : |pd3 j (fun y ↦ (v y) i) x| ≤ M :=
  s_unq_4_auxPdBoundS _ (s_unq_4_auxCompLip v hv i) x j

/-- `|v · ∇g| ≤ 3 M |v|` for an `M`-Lipschitz `g`. -/
private theorem s_unq_4_auxAdvBound {M : NNReal} (v : R3) (g : R3 → ℝ) (hg : LipschitzWith M g)
    (x : R3) : |v 0 * pd3 0 g x + v 1 * pd3 1 g x + v 2 * pd3 2 g x| ≤ 3 * M * ‖v‖ := by
  have h0 := s_unq_4_auxPdBoundS g hg x 0
  have h1 := s_unq_4_auxPdBoundS g hg x 1
  have h2 := s_unq_4_auxPdBoundS g hg x 2
  have hv0 := s_cyl_0_aux_coord_le v 0
  have hv1 := s_cyl_0_aux_coord_le v 1
  have hv2 := s_cyl_0_aux_coord_le v 2
  calc |v 0 * pd3 0 g x + v 1 * pd3 1 g x + v 2 * pd3 2 g x|
      ≤ |v 0 * pd3 0 g x + v 1 * pd3 1 g x| + |v 2 * pd3 2 g x| := abs_add_le _ _
    _ ≤ (|v 0 * pd3 0 g x| + |v 1 * pd3 1 g x|) + |v 2 * pd3 2 g x| := by grind
    _ = |v 0| * |pd3 0 g x| + |v 1| * |pd3 1 g x| + |v 2| * |pd3 2 g x| := by norm_num
    _ ≤ ‖v‖ * M + ‖v‖ * M + ‖v‖ * M := by gcongr
    _ = 3 * M * ‖v‖ := by ring

/-- The norm of `∑ a i e3 i` is at most `|a 0| + |a 1| + |a 2|`. -/
theorem s_unq_4_auxNormVec (a : Fin 3 → ℝ) : ‖(∑ i : Fin 3, a i • e3 i : R3)‖ ≤
    |a 0| + |a 1| + |a 2| := by
  calc ‖(∑ i : Fin 3, a i • e3 i : R3)‖ ≤ ∑ i : Fin 3, ‖a i • (e3 i : R3)‖ := norm_sum_le _ _
    _ = |a 0| + |a 1| + |a 2| := by
      rw [Fin.sum_univ_three, norm_smul, norm_smul, norm_smul, s_cyl_0_aux_e3_norm,
          s_cyl_0_aux_e3_norm,
        s_cyl_0_aux_e3_norm, mul_one, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs,
          Real.norm_eq_abs]

/-- Each component of `(v · ∇) v` is at most `3 M |v|` for an `M`-Lipschitz `v`. -/
theorem s_unq_4_auxQuadBound {M : NNReal} (v : R3 → R3) (hv : LipschitzWith M v) (x : R3)
    (i : Fin 3) : |∑ j : Fin 3, (v x) j * pd3 j (fun y ↦ (v y) i) x| ≤ 3 * M * ‖v x‖ := by
  rw [Fin.sum_univ_three]
  exact s_unq_4_auxAdvBound (v x) _ (s_unq_4_auxCompLip v hv i) x

/-- The spatial partial derivative of a jointly continuous function is jointly measurable. -/
private theorem s_unq_4_auxMeasPd (f : ℝ → R3 → ℝ)
    (hf : Continuous (fun z : ℝ × R3 ↦ f z.1 z.2)) (j : Fin 3) :
    Measurable (fun z : ℝ × R3 ↦ pd3 j (f z.1) z.2) := by
  have : Continuous (Function.uncurry f) := hf
  exact measurable_fderiv_apply_const_with_param ℝ this (e3 j)

/-- The spatial partial derivatives of the components of a jointly continuous field are jointly
measurable. -/
theorem s_unq_4_auxMeasPdV (u : ℝ → R3 → R3)
    (hu : Continuous (fun z : ℝ × R3 ↦ u z.1 z.2)) (i j : Fin 3) :
    Measurable (fun z : ℝ × R3 ↦ pd3 j (fun y ↦ (u z.1 y) i) z.2) := by
  have hc : Continuous (fun z : ℝ × R3 ↦ (u z.1 z.2) i) :=
    (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).continuous.comp hu
  exact s_unq_4_auxMeasPd (fun t y ↦ (u t y) i) hc j

/-- The difference of two Lipschitz fields that are divergence-free almost everywhere is
divergence-free almost everywhere. -/
theorem s_unq_4_auxDivSub (u v : R3 → R3) (Ku Kv : NNReal) (hu : LipschitzWith Ku u)
    (hv : LipschitzWith Kv v) (hdu : ∀ᵐ x ∂(volume : Measure R3), div3 u x = 0)
    (hdv : ∀ᵐ x ∂(volume : Measure R3), div3 v x = 0) :
    ∀ᵐ x ∂(volume : Measure R3), div3 (fun y ↦ v y - u y) x = 0 := by
  have hu0 := (s_unq_4_auxCompLip u hu 0).ae_differentiableAt_of_real (μ := volume)
  have hu1 := (s_unq_4_auxCompLip u hu 1).ae_differentiableAt_of_real (μ := volume)
  have hu2 := (s_unq_4_auxCompLip u hu 2).ae_differentiableAt_of_real (μ := volume)
  have hv0 := (s_unq_4_auxCompLip v hv 0).ae_differentiableAt_of_real (μ := volume)
  have hv1 := (s_unq_4_auxCompLip v hv 1).ae_differentiableAt_of_real (μ := volume)
  have hv2 := (s_unq_4_auxCompLip v hv 2).ae_differentiableAt_of_real (μ := volume)
  filter_upwards [hu0, hu1, hu2, hv0, hv1, hv2, hdu, hdv] with x h0 h1 h2 h0' h1' h2' hdx hdx'
  have e0 : (fun y ↦ (v y - u y) 0) = fun y ↦ (v y) 0 - (u y) 0 := by funext y; simp
  have e1 : (fun y ↦ (v y - u y) 1) = fun y ↦ (v y) 1 - (u y) 1 := by funext y; simp
  have e2 : (fun y ↦ (v y - u y) 2) = fun y ↦ (v y) 2 - (u y) 2 := by funext y; simp
  simp only [div3, Fin.sum_univ_three] at hdx hdx' ⊢
  rw [e0, e1, e2, s_pot_8_auxA3 _ _ x h0' h0, s_pot_8_auxA3 _ _ x h1' h1,
    s_pot_8_auxA3 _ _ x h2' h2]
  linarith

/-- `toL2Vec3` commutes with pointwise subtraction of square integrable fields. -/
private theorem s_unq_4_auxToL2sub (f g : R3 → R3) (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) : toL2Vec3 (fun x ↦ f x - g x) = toL2Vec3 f - toL2Vec3 g := by
  have h : MemLp (fun x ↦ f x - g x) 2 volume := hf.sub hg
  rw [toL2Vec3, dite_eq_left h, toL2Vec3, dite_eq_left hf, toL2Vec3, dite_eq_left hg]
  exact MemLp.toLp_sub hf hg

/-- What the Lipschitz class gives at each time: joint continuity, local Lipschitz continuity, and
one constant `M` bounding the derivative, the Lipschitz constant and the `L²` norm. -/
theorem s_unq_4_auxReg (T' : ℝ) (u : ℝ → R3 → R3) (f : ℝ → R3 → R3)
    (h : InLipschitzClass3 T' u f) :
    ContinuousOn (fun z : ℝ × R3 ↦ u z.1 z.2) (Icc 0 T' ×ˢ univ) ∧
    (∀ t ∈ Icc 0 T', LocallyLipschitz (u t)) ∧
    ∃ M : NNReal, ∀ t ∈ Icc 0 T', (∀ x, ‖fderiv ℝ (u t) x‖ ≤ M) ∧ LipschitzWith M (u t) ∧
      MemLp (u t) 2 volume ∧ (eLpNorm (u t) 2 volume).toReal ≤ M := by
  have hcu : ContinuousOn (fun z : ℝ × R3 ↦ u z.1 z.2) (Icc 0 T' ×ˢ univ) := h.lip.continuousOn
  have hll : ∀ t ∈ Icc 0 T', LocallyLipschitz (u t) := fun t ht ↦
    SolutionConstruction.locallyLipschitz_slice _ T' h.lip t ht
  obtain ⟨M, hM⟩ := h.energyGrad
  refine ⟨hcu, hll, M.toNNReal, fun t ht ↦ ?_⟩
  have hM' : ∀ x, ‖fderiv ℝ (u t) x‖ ≤ (M.toNNReal : ℝ) :=
    fun x ↦ ((hM t ht).2.2 x).trans (Real.le_coe_toNNReal M)
  refine ⟨hM', ?_, (hM t ht).1, (hM t ht).2.1.trans (Real.le_coe_toNNReal M)⟩
  exact SolutionConstruction.lipschitzWith_of_ae_norm_fderiv_le (u t) _ (hll t ht)
      (Eventually.of_forall fun x ↦ hM' x)

/-- Clamping time to `[0, T']` turns a function continuous on `[0, T'] × R^3` into a continuous
one. -/
theorem s_unq_4_auxClampCont (T' : ℝ) (hT' : 0 ≤ T') {F : Type*} [TopologicalSpace F]
    (g : ℝ → R3 → F) (hg : ContinuousOn (fun z : ℝ × R3 ↦ g z.1 z.2) (Icc 0 T' ×ˢ univ)) :
    Continuous (fun z : ℝ × R3 ↦ g (max 0 (min z.1 T')) z.2) := by
  have hmap : Continuous (fun z : ℝ × R3 ↦ (max 0 (min z.1 T'), z.2)) := by fun_prop
  have hrange : ∀ z : ℝ × R3, (max 0 (min z.1 T'), z.2) ∈ Icc 0 T' ×ˢ (univ : Set R3) := fun z ↦
    ⟨(SolutionConstruction.uniqueness_lipschitz_auxClamp T' hT' z.1).1, mem_univ _⟩
  exact hg.comp_continuous hmap hrange

/-- Integration by parts against a compactly supported Lipschitz function:
`∫ ∂_j f g = -∫ f ∂_j g`. -/
private theorem s_unq_4_aux_transport_aux3 (f g : R3 → ℝ) (C D : NNReal) (hf : LipschitzWith C f)
    (hg : LipschitzWith D g) (hcg : HasCompactSupport g) (j : Fin 3) :
    ∫ x, pd3 j f x * g x = - ∫ x, f x * pd3 j g x := by
  have hibp := LipschitzWith.integral_lineDeriv_mul_eq (μ := (volume : Measure R3)) hf hg hcg (e3 j)
  have h1 : ∫ x, lineDeriv ℝ f x (e3 j) * g x = ∫ x, pd3 j f x * g x := by
    refine integral_congr_ae ?_
    filter_upwards [hf.ae_differentiableAt_of_real] with x hx
    rw [hx.lineDeriv_eq_fderiv]
    rfl
  have h2 : ∫ x, lineDeriv ℝ g x (-e3 j) * f x = - ∫ x, f x * pd3 j g x := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hg.ae_differentiableAt_of_real] with x hx
    rw [hx.lineDeriv_eq_fderiv, map_neg]
    change -(fderiv ℝ g x (e3 j)) * f x = -(f x * pd3 j g x)
    rw [pd3]
    ring
  rw [← h1, hibp, h2]

/-- Smooth cutoffs `χ (x / (n + 1))`, for a bump `χ` equal to `1` on the unit ball: smooth,
compactly supported, equal to `1` on the ball of radius `n + 1`, bounded by `1`, and with partial
derivatives at most `M / (n + 1)`. -/
private theorem s_unq_4_aux_cutoffs : ∃ (χR : ℕ → R3 → ℝ) (Mχ : ℝ),
    (∀ n, ContDiff ℝ ∞ (χR n)) ∧ (∀ n, HasCompactSupport (χR n)) ∧
    (∀ (n : ℕ) (x : R3), ‖x‖ ≤ (n : ℝ) + 1 → χR n x = 1) ∧ (∀ (n : ℕ) (x : R3), |χR n x| ≤ 1) ∧
    ∀ (n : ℕ) (x : R3) (j : Fin 3), |pd3 j (χR n) x| ≤ ((n : ℝ) + 1)⁻¹ * Mχ := by
  let χ : ContDiffBump (0 : R3) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨Mχ, hMχ⟩ : ∃ M, ∀ x, ‖fderiv ℝ (χ : R3 → ℝ) x‖ ≤ M :=
    (χ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
      ((χ.contDiff (n := 1)).continuous_fderiv (by simp))
  have hn1 : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n ↦ by positivity
  set χR : ℕ → R3 → ℝ := fun n x ↦ χ (((n : ℝ) + 1)⁻¹ • x) with hχR_def
  have hχR_smooth : ∀ n, ContDiff ℝ ∞ (χR n) := fun n ↦
    (χ.contDiff (n := ⊤)).comp (contDiff_const_smul _)
  have hχR_supp : ∀ n, HasCompactSupport (χR n) := by
    intro n
    refine HasCompactSupport.intro (isCompact_closedBall (0 : R3) (2 * ((n : ℝ) + 1))) fun x hx ↦ ?_
    rw [hχR_def]
    simp only
    apply χ.zero_of_le_dist
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hn1 n)]
    change (2 : ℝ) ≤ _
    rw [le_inv_mul_iff₀ (hn1 n)]
    linarith
  have hχR_one : ∀ (n : ℕ) (x : R3), ‖x‖ ≤ (n : ℝ) + 1 → χR n x = 1 := by
    intro n x hx
    rw [hχR_def]
    simp only
    apply χ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos (hn1 n)]
    change _ ≤ (1 : ℝ)
    rw [inv_mul_le_iff₀ (hn1 n)]
    linarith
  have hχR_bound : ∀ (n : ℕ) (x : R3), |χR n x| ≤ 1 := fun n x ↦ by
    rw [abs_of_nonneg χ.nonneg]
    exact χ.le_one
  have hχR_deriv : ∀ (n : ℕ) (x : R3) (j : Fin 3), pd3 j (χR n) x =
      ((n : ℝ) + 1)⁻¹ * pd3 j χ (((n : ℝ) + 1)⁻¹ • x) := by
    intro n x j
    have h1 : HasFDerivAt (((n : ℝ) + 1)⁻¹ • (id : R3 → R3))
        (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ R3) x := (hasFDerivAt_id x).const_smul _
    have h2 : HasFDerivAt (χ : R3 → ℝ) (fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • x)) (((n : ℝ) + 1)⁻¹ • x) :=
      ((χ.contDiff (n := 1)).differentiable (by simp) _).hasFDerivAt
    have h1' : HasFDerivAt (((n : ℝ) + 1)⁻¹ • (id : R3 → R3))
        (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ R3) x := h1
    have hx1 : (((n : ℝ) + 1)⁻¹ • (id : R3 → R3)) x = ((n : ℝ) + 1)⁻¹ • x := rfl
    rw [← hx1] at h2
    have h := h2.comp x h1'
    have hfun : (χ : R3 → ℝ) ∘ (((n : ℝ) + 1)⁻¹ • (id : R3 → R3)) = χR n := by rfl
    rw [hfun] at h
    change fderiv ℝ (χR n) x (e3 j) = ((n : ℝ) + 1)⁻¹ * fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • x) (e3 j)
    rw [h.fderiv]
    simp
  have hχR_dbound : ∀ (n : ℕ) (x : R3) (j : Fin 3), |pd3 j (χR n) x| ≤ ((n : ℝ) + 1)⁻¹ * Mχ := by
    intro n x j
    rw [hχR_deriv, abs_mul, abs_of_pos (inv_pos.2 (hn1 n))]
    gcongr
    have := (ContinuousLinearMap.le_opNorm (fderiv ℝ (χ : R3 → ℝ) (((n : ℝ) + 1)⁻¹ • x)) (e3 j))
    rw [s_cyl_0_aux_e3_norm, mul_one, Real.norm_eq_abs] at this
    exact this.trans (hMχ _)
  exact ⟨χR, Mχ, hχR_smooth, hχR_supp, hχR_one, hχR_bound, hχR_dbound⟩

/-- Half the square `v ^ 2 / 2` of a bounded Lipschitz function `v` is Lipschitz, and its partial
derivatives are `v ∂_j v` almost everywhere. -/
private theorem s_unq_4_aux_halfSq (v : R3 → ℝ) {Lv : NNReal} (hv : LipschitzWith Lv v) {Cv : ℝ}
    (hCv0 : 0 ≤ Cv) (hCv' : ∀ x, |v x| ≤ Cv) :
    LipschitzWith (NNReal.mk Cv hCv0 * Lv) (fun x ↦ v x * v x / 2) ∧
      ∀ᵐ x ∂(volume : Measure R3), ∀ j : Fin 3,
        pd3 j (fun x ↦ v x * v x / 2) x = v x * pd3 j v x := by
  set w : R3 → ℝ := fun x ↦ v x * v x / 2 with hw_def
  have hw : LipschitzWith (NNReal.mk Cv hCv0 * Lv) w := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have h1 := hv.dist_le_mul x y
    rw [Real.dist_eq] at h1 ⊢
    have key : w x - w y = (v x + v y) / 2 * (v x - v y) := by rw [hw_def]; ring
    rw [key, abs_mul, abs_div, abs_two]
    simp only [NNReal.coe_mul, NNReal.coe_mk]
    have h3 : |v x + v y| / 2 ≤ Cv := by grind
    calc |v x + v y| / 2 * |v x - v y| ≤ Cv * (Lv * dist x y) :=
          mul_le_mul h3 h1 (abs_nonneg _) hCv0
      _ = Cv * Lv * dist x y := by ring
  have hwd : ∀ᵐ x ∂(volume : Measure R3), ∀ j : Fin 3, pd3 j w x = v x * pd3 j v x := by
    filter_upwards [hv.ae_differentiableAt_of_real] with x hx
    intro j
    have h := (hx.hasFDerivAt.mul hx.hasFDerivAt).const_smul (2⁻¹ : ℝ)
    have hfun : ((2⁻¹ : ℝ) • (v * v)) = w := by
      funext y
      rw [hw_def]
      simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      ring
    rw [hfun] at h
    change fderiv ℝ w x (e3 j) = v x * fderiv ℝ v x (e3 j)
    rw [h.fderiv]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  exact ⟨hw, hwd⟩

/-- Transport by a divergence-free field conserves `L²` mass: for Lipschitz, square integrable `b`
and `v` with `div b = 0`, `∫ (b · ∇v) v = 0`. -/
theorem s_unq_4_aux_transport (b : R3 → R3) (v : R3 → ℝ) (Lb Lv : NNReal)
    (hb : LipschitzWith Lb b) (hv : LipschitzWith Lv v) (hb2 : MemLp b 2 volume)
    (hv2 : MemLp v 2 volume) (hdiv : ∀ᵐ x ∂(volume : Measure R3), div3 b x = 0) :
    ∫ x, ((b x) 0 * pd3 0 v x + (b x) 1 * pd3 1 v x + (b x) 2 * pd3 2 v x) * v x = 0 := by
  obtain ⟨Cv, hCv⟩ := uniq_lip_L2_bounded3 v Lv hv hv2
  obtain ⟨Cb, hCb⟩ := uniq_lip_L2_bounded3 b Lb hb hb2
  have hCv0 : 0 ≤ Cv := (norm_nonneg _).trans (hCv 0)
  have hCb0 : 0 ≤ Cb := (norm_nonneg _).trans (hCb 0)
  have hCv' : ∀ x, |v x| ≤ Cv := fun x ↦ by rw [← Real.norm_eq_abs]; exact hCv x
  have hbj : ∀ j : Fin 3, LipschitzWith (‖(EuclideanSpace.proj j : R3 →L[ℝ] ℝ)‖₊ * Lb)
      (fun y ↦ (b y) j) :=
    fun j ↦ (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).lipschitzWith.comp hb
  have hbjb : ∀ (j : Fin 3) (x : R3), |(b x) j| ≤ Cb := fun j x ↦
    (s_cyl_0_aux_coord_le (b x) j).trans (hCb x)
  have hbjn : ∀ (j : Fin 3) (x : R3), |(b x) j| ≤ ‖b x‖ := fun j x ↦
    s_cyl_0_aux_coord_le (b x) j
  have hbjc : ∀ j : Fin 3, Continuous (fun y ↦ (b y) j) := fun j ↦ (hbj j).continuous
  set w : R3 → ℝ := fun x ↦ v x * v x / 2 with hw_def
  have hwb : ∀ x, |w x| ≤ Cv * Cv / 2 := fun x ↦ by
    rw [hw_def]
    simp only
    rw [abs_div, abs_mul, abs_two]
    gcongr
    · exact hCv' x
    · exact hCv' x
  have hwv : ∀ x, |w x| ≤ Cv / 2 * ‖v x‖ := fun x ↦ by
    rw [hw_def]
    simp only
    rw [abs_div, abs_mul, abs_two, Real.norm_eq_abs]
    nlinarith [hCv' x, abs_nonneg (v x)]
  have hw : LipschitzWith (NNReal.mk Cv hCv0 * Lv) w := (s_unq_4_aux_halfSq v hv hCv0 hCv').1
  have hwd : ∀ᵐ x ∂(volume : Measure R3), ∀ j : Fin 3, pd3 j w x = v x * pd3 j v x :=
    (s_unq_4_aux_halfSq v hv hCv0 hCv').2
  have hbv : Integrable (fun x ↦ ‖b x‖ * ‖v x‖) volume := hb2.norm.integrable_mul hv2.norm
  set I : R3 → ℝ := fun x ↦ ((b x) 0 * pd3 0 v x + (b x) 1 * pd3 1 v x + (b x) 2 * pd3 2 v x) *
      v x with hI_def
  have hpm : ∀ (g : R3 → ℝ) (j : Fin 3), Measurable (pd3 j g) := fun g j ↦
    measurable_fderiv_apply_const ℝ g (e3 j)
  have hImeas : AEStronglyMeasurable I volume :=
    (((((hbjc 0).measurable.mul (hpm v 0)).add ((hbjc 1).measurable.mul (hpm v 1))).add
      ((hbjc 2).measurable.mul (hpm v 2))).mul hv.continuous.measurable).aestronglyMeasurable
  have hIbound : ∀ x, ‖I x‖ ≤ (3 * Lv) * (‖b x‖ * ‖v x‖) := by
    intro x
    rw [Real.norm_eq_abs, hI_def]
    simp only
    rw [abs_mul, ← Real.norm_eq_abs (v x)]
    have hs : |(b x) 0 * pd3 0 v x + (b x) 1 * pd3 1 v x + (b x) 2 * pd3 2 v x| ≤ 3 * Lv * ‖b x‖ :=
      s_unq_4_auxAdvBound (b x) v hv x
    calc |(b x) 0 * pd3 0 v x + (b x) 1 * pd3 1 v x + (b x) 2 * pd3 2 v x| * ‖v x‖
        ≤ (3 * Lv * ‖b x‖) * ‖v x‖ := by gcongr
      _ = 3 * Lv * (‖b x‖ * ‖v x‖) := by ring
  have hIint : Integrable I volume :=
    Integrable.mono' (hbv.const_mul (3 * Lv)) hImeas (Eventually.of_forall hIbound)
  obtain ⟨χR, Mχ, hχR_smooth, hχR_supp, hχR_one, hχR_bound, hχR_dbound⟩ :=
    s_unq_4_aux_cutoffs
  have hχR_lip : ∀ n, ∃ K, LipschitzWith K (χR n) := fun n ↦
    (hχR_smooth n).lipschitzWith_of_hasCompactSupport (hχR_supp n) (by simp)
  have hA : Tendsto (fun n ↦ ∫ x, χR n x * I x) atTop (𝓝 (∫ x, I x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖I x‖) (fun n ↦ ?_) hIint.norm
      (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · exact (hχR_smooth n).continuous.aestronglyMeasurable.mul hImeas
    · rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [Real.norm_eq_abs]
      exact hχR_bound n x
    · apply tendsto_atTop_of_eventually_const (i₀ := ⌈‖x‖⌉₊)
      intro n hn
      rw [hχR_one n x ?_, one_mul]
      have h1 : ‖x‖ ≤ (⌈‖x‖⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈‖x‖⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
      linarith
  have hB : ∀ n, ∫ x, χR n x * I x =
      - ∫ x, w x * (pd3 0 (χR n) x * (b x) 0 + pd3 1 (χR n) x * (b x) 1 +
        pd3 2 (χR n) x * (b x) 2) := by
    intro n
    obtain ⟨Kχ, hKχ⟩ := hχR_lip n
    have hg : ∀ j : Fin 3, LipschitzWith
        ((1 : ℝ).toNNReal * (‖(EuclideanSpace.proj j : R3 →L[ℝ] ℝ)‖₊ * Lb) +
        Cb.toNNReal * Kχ) (fun x ↦ χR n x * (b x) j) :=
      fun j ↦ SolutionConstruction.lipschitzWith_mul_of_abs_le _ _ Kχ _ 1 Cb zero_le_one
        hCb0 hKχ (hbj j)
        (hχR_bound n) (hbjb j)
    have hgc : ∀ j : Fin 3, HasCompactSupport (fun x ↦ χR n x * (b x) j) := fun j ↦
      (hχR_supp n).mul_right
    have hi : ∫ x, χR n x * I x =
        ∫ x, (pd3 0 w x * (χR n x * (b x) 0) + pd3 1 w x * (χR n x * (b x) 1) +
          pd3 2 w x * (χR n x * (b x) 2)) := by
      refine integral_congr_ae ?_
      filter_upwards [hwd] with x hx
      rw [hx 0, hx 1, hx 2, hI_def]
      simp only
      ring
    have hii : ∀ j : Fin 3, Integrable (fun x ↦ pd3 j w x * (χR n x * (b x) j)) volume := by
      intro j
      refine Integrable.bdd_mul (c := ((NNReal.mk Cv hCv0 * Lv : NNReal) : ℝ)) ?_
        (hpm w j).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ ?_)
      · exact ((hχR_smooth n).continuous.mul (hbjc j)).integrable_of_hasCompactSupport (hgc j)
      · rw [Real.norm_eq_abs]
        exact s_unq_4_auxPdBoundS w hw x j
    have hii01 : Integrable (fun x ↦
        pd3 0 w x * (χR n x * (b x) 0) + pd3 1 w x * (χR n x * (b x) 1)) volume :=
      (hii 0).add (hii 1)
    rw [hi, integral_add hii01 (hii 2), integral_add (hii 0) (hii 1),
      s_unq_4_aux_transport_aux3 w _ _ _ hw (hg 0) (hgc 0) 0,
      s_unq_4_aux_transport_aux3 w _ _ _ hw (hg 1) (hgc 1) 1,
        s_unq_4_aux_transport_aux3 w _ _ _ hw (hg 2) (hgc 2) 2]
    have hiii : ∀ j : Fin 3, Integrable (fun x ↦
        w x * pd3 j (fun y ↦ χR n y * (b y) j) x) volume := by
      intro j
      have hcs : HasCompactSupport (pd3 j (fun y ↦ χR n y * (b y) j)) :=
        (hgc j).fderiv_apply (𝕜 := ℝ) (e3 j)
      have hint : Integrable (pd3 j (fun y ↦ χR n y * (b y) j)) volume := by
        rw [← integrableOn_iff_integrable_of_support_subset (subset_tsupport _)]
        refine Measure.integrableOn_of_bounded (hcs.measure_lt_top).ne
            (hpm _ j).aestronglyMeasurable
          (M := (((1 : ℝ).toNNReal * (‖(EuclideanSpace.proj j : R3 →L[ℝ] ℝ)‖₊ * Lb) +
            Cb.toNNReal * Kχ : NNReal) : ℝ))
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs]
        exact s_unq_4_auxPdBoundS _ (hg j) x j
      have hwm : AEStronglyMeasurable w volume :=
        ((hv.continuous.mul hv.continuous).div_const 2).aestronglyMeasurable
      exact hint.bdd_mul (c := Cv * Cv / 2) hwm (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact hwb x)
    have hiii01 : Integrable (fun x ↦ w x * pd3 0 (fun y ↦ χR n y * (b y) 0) x +
        w x * pd3 1 (fun y ↦ χR n y * (b y) 1) x) volume := (hiii 0).add (hiii 1)
    rw [← neg_add, ← integral_add (hiii 0) (hiii 1), ← neg_add, ← integral_add hiii01 (hiii 2)]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hb.ae_differentiableAt (μ := (volume : Measure R3)), hdiv] with x hx hdx
    have hdj : ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ (b y) j) x := fun j ↦
      (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).differentiableAt.comp x hx
    have hprod : ∀ j : Fin 3, pd3 j (fun y ↦ χR n y * (b y) j) x =
        pd3 j (χR n) x * (b x) j + χR n x * pd3 j (fun y ↦ (b y) j) x := by
      intro j
      change fderiv ℝ (fun y ↦ χR n y * (b y) j) x (e3 j) = _
      rw [fderiv_fun_mul ((hχR_smooth n).differentiable (by simp) x) (hdj j)]
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, pd3]
      ring
    rw [hprod 0, hprod 1, hprod 2]
    have hd0 : pd3 0 (fun y ↦ (b y) 0) x + pd3 1 (fun y ↦ (b y) 1) x +
        pd3 2 (fun y ↦ (b y) 2) x = 0 := by
      simpa [div3, Fin.sum_univ_three] using hdx
    linear_combination (w x * χR n x) * hd0
  have hC : ∀ n, |∫ x, w x * (pd3 0 (χR n) x * (b x) 0 + pd3 1 (χR n) x * (b x) 1 +
      pd3 2 (χR n) x * (b x) 2)| ≤
      ((n : ℝ) + 1)⁻¹ * (3 / 2 * Mχ * Cv * ∫ x, ‖b x‖ * ‖v x‖) := by
    intro n
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hbv.const_mul (((n : ℝ) + 1)⁻¹ * (3 / 2 * Mχ * Cv)))
      (Eventually.of_forall fun x ↦ ?_)).trans (le_of_eq ?_)
    · have hwx := hwv x
      have h0 := hχR_dbound n x 0
      have h1 := hχR_dbound n x 1
      have h2 := hχR_dbound n x 2
      have hb0 := hbjn 0 x
      have hb1 := hbjn 1 x
      have hb2 := hbjn 2 x
      rw [Real.norm_eq_abs, abs_mul]
      have hs : |pd3 0 (χR n) x * (b x) 0 + pd3 1 (χR n) x * (b x) 1 + pd3 2 (χR n) x * (b x) 2| ≤
          3 * (((n : ℝ) + 1)⁻¹ * Mχ) * ‖b x‖ := by
        refine (abs_add_three _ _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul]
        nlinarith [abs_nonneg (pd3 0 (χR n) x), abs_nonneg (pd3 1 (χR n) x),
            abs_nonneg (pd3 2 (χR n) x),
          abs_nonneg ((b x) 0), abs_nonneg ((b x) 1), abs_nonneg ((b x) 2), norm_nonneg (b x)]
      calc |w x| * |pd3 0 (χR n) x * (b x) 0 + pd3 1 (χR n) x * (b x) 1 + pd3 2 (χR n) x * (b x) 2|
          ≤ (Cv / 2 * ‖v x‖) * (3 * (((n : ℝ) + 1)⁻¹ * Mχ) * ‖b x‖) :=
            mul_le_mul hwx hs (abs_nonneg _) (by positivity)
        _ = ((n : ℝ) + 1)⁻¹ * (3 / 2 * Mχ * Cv) * (‖b x‖ * ‖v x‖) := by ring
    · rw [integral_const_mul]
      ring
  have hlim0 : Tendsto (fun n : ℕ ↦ ∫ x, χR n x * I x) atTop (𝓝 0) := by
    have hB' : (fun n : ℕ ↦ ∫ x, χR n x * I x) =
        fun n ↦ -∫ x, w x * (pd3 0 (χR n) x * (b x) 0 + pd3 1 (χR n) x * (b x) 1 +
          pd3 2 (χR n) x * (b x) 2) := funext hB
    rw [hB']
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * (3 / 2 * Mχ * Cv * ∫ x, ‖b x‖ * ‖v x‖))
        atTop (𝓝 0) := by
      simpa using h1.mul_const (3 / 2 * Mχ * Cv * ∫ x, ‖b x‖ * ‖v x‖)
    exact squeeze_zero_norm (fun n ↦ by rw [norm_neg, Real.norm_eq_abs]; exact hC n) h2
  exact tendsto_nhds_unique hA hlim0

/-- A smooth compactly supported field is continuous, compactly supported and square integrable. -/
theorem s_unq_4_aux_wMem (w : R3 → R3) (hw : ContDiff ℝ ∞ w) (hcw : HasCompactSupport w) :
    Continuous w ∧ HasCompactSupport w ∧ MemLp w 2 volume :=
  ⟨hw.continuous, hcw, hw.continuous.memLp_of_hasCompactSupport hcw⟩

/-- The curl of a test field is a smooth, compactly supported, divergence-free field. -/
theorem s_unq_4_aux_curlTest (Ψ : R3 → R3) (hΨ : ContDiff ℝ ∞ Ψ)
    (hcΨ : HasCompactSupport Ψ) :
    ContDiff ℝ ∞ (curl3 Ψ) ∧ HasCompactSupport (curl3 Ψ) ∧ ∀ x, div3 (curl3 Ψ) x = 0 := by
  have hci : ∀ i : Fin 3, ContDiff ℝ ∞ (fun y ↦ (Ψ y) i) := fun i ↦
    (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).contDiff.comp hΨ
  have hpd : ∀ i j : Fin 3, ContDiff ℝ ∞ (pd3 j (fun y ↦ (Ψ y) i)) := fun i j ↦
    contDiff_top_partialDeriv (i := j) (hci i)
  have e0 : (fun x ↦ (curl3 Ψ x) 0) = fun x ↦
      pd3 1 (fun y ↦ (Ψ y) 2) x - pd3 2 (fun y ↦ (Ψ y) 1) x :=
    funext fun x ↦ (s_cyl_0_aux_curl_apply Ψ x).1
  have e1 : (fun x ↦ (curl3 Ψ x) 1) = fun x ↦
      pd3 2 (fun y ↦ (Ψ y) 0) x - pd3 0 (fun y ↦ (Ψ y) 2) x :=
    funext fun x ↦ (s_cyl_0_aux_curl_apply Ψ x).2.1
  have e2 : (fun x ↦ (curl3 Ψ x) 2) = fun x ↦
      pd3 0 (fun y ↦ (Ψ y) 1) x - pd3 1 (fun y ↦ (Ψ y) 0) x :=
    funext fun x ↦ (s_cyl_0_aux_curl_apply Ψ x).2.2
  have hC : ContDiff ℝ ∞ (curl3 Ψ) := by
    unfold curl3
    exact ((((hpd 2 1).sub (hpd 1 2)).smul contDiff_const).add
        (((hpd 0 2).sub (hpd 2 0)).smul contDiff_const)).add
      (((hpd 1 0).sub (hpd 0 1)).smul contDiff_const)
  have hzero : ∀ x, x ∉ tsupport Ψ → curl3 Ψ x = 0 := by
    intro x hx
    have hz : ∀ i j : Fin 3, pd3 j (fun y ↦ (Ψ y) i) x = 0 := by
      intro i j
      refine (PDE.partialDeriv_eq_zero_of_notMem_tsupport j (fun h ↦ hx ?_))
      exact (tsupport_comp_subset (g := fun v : R3 ↦ v i) rfl Ψ) h
    simp [curl3, hz]
  have hK : HasCompactSupport (curl3 Ψ) := HasCompactSupport.intro hcΨ hzero
  refine ⟨hC, hK, fun x ↦ ?_⟩
  have h2 : ∀ i : Fin 3, ContDiff ℝ 2 (fun y ↦ (Ψ y) i) := fun i ↦ (hci i).of_le (by norm_cast)
  have hcomm := fun i ↦ calc3_kit.2.1 (fun y ↦ (Ψ y) i) (h2 i)
  have hd : ∀ i j : Fin 3, ∀ y, DifferentiableAt ℝ (pd3 j (fun y ↦ (Ψ y) i)) y := fun i j y ↦
    ((hpd i j).differentiable (by simp)) y
  simp only [div3, Fin.sum_univ_three, e0, e1, e2]
  rw [s_pot_8_auxA3 _ _ x (hd 2 1 x) (hd 1 2 x), s_pot_8_auxA3 _ _ x (hd 0 2 x) (hd 2 0 x),
    s_pot_8_auxA3 _ _ x (hd 1 0 x) (hd 0 1 x)]
  change pd3 0 (pd3 1 (fun y ↦ (Ψ y) 2)) x - pd3 0 (pd3 2 (fun y ↦ (Ψ y) 1)) x +
    (pd3 1 (pd3 2 (fun y ↦ (Ψ y) 0)) x - pd3 1 (pd3 0 (fun y ↦ (Ψ y) 2)) x) +
    (pd3 2 (pd3 0 (fun y ↦ (Ψ y) 1)) x - pd3 2 (pd3 1 (fun y ↦ (Ψ y) 0)) x) = 0
  rw [hcomm 2 0 1 x, hcomm 1 0 2 x, hcomm 0 1 2 x]
  ring

/-- Integration by parts of a test function against a component of a Lipschitz field. -/
private theorem s_unq_4_aux_memDivFree_aux2 (V : R3 → R3) (K : NNReal) (hV : LipschitzWith K V)
    (φ : R3 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (j : Fin 3) :
    ∫ x, pd3 j φ x * (V x) j = - ∫ x, pd3 j (fun y ↦ (V y) j) x * φ x := by
  obtain ⟨D, hD⟩ := hφ.lipschitzWith_of_hasCompactSupport hc (by simp)
  have hVj := SolutionConstruction.lipschitzWith_coord V K hV j
  have hibp := LipschitzWith.integral_lineDeriv_mul_eq (μ := (volume : Measure R3)) hVj hD hc (e3 j)
  have hlφ : ∀ x, lineDeriv ℝ φ x (-e3 j) = - pd3 j φ x := fun x ↦ by
    rw [(hφ.differentiable (by simp) x).lineDeriv_eq_fderiv, map_neg]
    rfl
  have hlV : ∀ᵐ x ∂(volume : Measure R3),
      lineDeriv ℝ (fun y ↦ (V y) j) x (e3 j) = pd3 j (fun y ↦ (V y) j) x := by
    filter_upwards [hVj.ae_differentiableAt_of_real] with x hx
    rw [hx.lineDeriv_eq_fderiv]
    rfl
  have h1 : ∫ x, lineDeriv ℝ (fun y ↦ (V y) j) x (e3 j) * φ x = ∫ x,
      pd3 j (fun y ↦ (V y) j) x * φ x := by
    refine integral_congr_ae ?_
    filter_upwards [hlV] with x hx
    rw [hx]
  have h2 : ∫ x, lineDeriv ℝ φ x (-e3 j) * (V x) j = - ∫ x, pd3 j φ x * (V x) j := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [hlφ, neg_mul]
  rw [h1, h2] at hibp
  linarith

/-- A Lipschitz, square integrable field that is divergence-free almost everywhere is weakly
divergence-free. -/
private theorem s_unq_4_aux_memDivFree (V : R3 → R3) (K : NNReal) (hV : LipschitzWith K V)
    (hV2 : MemLp V 2 volume) (hdiv : ∀ᵐ x ∂(volume : Measure R3), div3 V x = 0) :
    toL2Vec3 V ∈ divFreeL2_3 := by
  have hint : ∀ (φ : R3 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ j : Fin 3,
      Integrable (fun x ↦ pd3 j (fun y ↦ (V y) j) x * φ x) volume := by
    intro φ hφ hc j
    have hVj := SolutionConstruction.lipschitzWith_coord V K hV j
    refine Integrable.bdd_mul
      (c := ((‖(EuclideanSpace.proj j : R3 →L[ℝ] ℝ)‖₊ * K : NNReal) : ℝ) * ‖e3 j‖)
      (hφ.continuous.integrable_of_hasCompactSupport hc)
      (measurable_fderiv_apply_const ℝ (fun y ↦ (V y) j) (e3 j)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    exact (ContinuousLinearMap.le_opNorm (fderiv ℝ (fun y ↦ (V y) j) x) (e3 j)).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hVj) (norm_nonneg _))
  have horth : gradTests3 ⟂ Submodule.span ℝ {toL2Vec3 V} := by
    refine Submodule.isOrtho_span.2 ?_
    rintro u ⟨φ, hφ, hcφ, rfl⟩ v hv
    rw [Set.mem_singleton_iff] at hv
    subst hv
    rw [s_unq_4_aux_hInner2 _ _ (s_unq_2_auxGradMem φ hφ hcφ).2.2 hV2]
    have hs : ∀ x, ∑ i : Fin 3, (∑ k : Fin 3, (pd3 k φ x) • e3 k : R3) i * (V x) i =
        pd3 0 φ x * (V x) 0 + pd3 1 φ x * (V x) 1 + pd3 2 φ x * (V x) 2 := fun x ↦ by
      simp only [sum_smul_e3_apply]
      rw [Fin.sum_univ_three]
    simp_rw [hs]
    have hi : ∀ i : Fin 3, Integrable (fun x ↦ pd3 i φ x * (V x) i) volume := fun i ↦
      ((contDiff_top_partialDeriv (i := i) hφ).continuous.mul
        ((EuclideanSpace.proj i : R3 →L[ℝ] ℝ).continuous.comp hV.continuous))
        |>.integrable_of_hasCompactSupport ((HasCompactSupport.partialDeriv hcφ i).mul_right)
    have hi01 : Integrable (fun x ↦ pd3 0 φ x * (V x) 0 + pd3 1 φ x * (V x) 1) volume :=
      (hi 0).add (hi 1)
    have hint01 : Integrable (fun x ↦
        pd3 0 (fun y ↦ (V y) 0) x * φ x + pd3 1 (fun y ↦ (V y) 1) x * φ x)
        volume := (hint φ hφ hcφ 0).add (hint φ hφ hcφ 1)
    rw [integral_add hi01 (hi 2), integral_add (hi 0) (hi 1),
      s_unq_4_aux_memDivFree_aux2 V K hV φ hφ hcφ 0,
      s_unq_4_aux_memDivFree_aux2 V K hV φ hφ hcφ 1, s_unq_4_aux_memDivFree_aux2 V K hV φ hφ hcφ 2,
      ← neg_add, ← integral_add (hint φ hφ hcφ 0) (hint φ hφ hcφ 1), ← neg_add,
      ← integral_add hint01 (hint φ hφ hcφ 2), neg_eq_zero]
    have hae : (fun x ↦ pd3 0 (fun y ↦ (V y) 0) x * φ x + pd3 1 (fun y ↦ (V y) 1) x * φ x +
        pd3 2 (fun y ↦ (V y) 2) x * φ x) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hdiv] with x hx
      have : div3 V x * φ x = 0 := by rw [hx, zero_mul]
      simpa [div3, Fin.sum_univ_three, add_mul] using this
    rw [integral_congr_ae hae, integral_zero]
  exact horth.symm.le (Submodule.mem_span_singleton_self _)

/-- The product rule for `pd3` at a point of differentiability. -/
private theorem s_unq_4_auxIBP_aux2 (f g : R3 → ℝ) (x : R3) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (j : Fin 3) :
    pd3 j (fun y ↦ f y * g y) x = pd3 j f x * g x + f x * pd3 j g x := partialDeriv_mul hf hg

/-- A Lipschitz, square integrable field has uniformly bounded components. -/
private theorem s_unq_4_auxIBP_aux3 (V : R3 → R3) (K : NNReal) (hV : LipschitzWith K V)
    (hV2 : MemLp V 2 volume) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ∀ i : Fin 3, |(V x) i| ≤ C := by
  obtain ⟨C, hC⟩ := uniq_lip_L2_bounded3 V K hV hV2
  refine ⟨max C 0, le_max_right _ _, fun x i ↦ ?_⟩
  have h := PiLp.norm_apply_le (V x) i
  rw [Real.norm_eq_abs] at h
  exact h.trans ((hC x).trans (le_max_left _ _))

/-- Integration by parts for the convective term: for a Lipschitz, divergence-free, square
integrable `V` and a test field `w`, `∫ V_i V_j ∂_j w_i = -∫ ((V · ∇) V) · w`. -/
theorem s_unq_4_auxIBP (V : R3 → R3) (K : NNReal) (hV : LipschitzWith K V)
    (hV2 : MemLp V 2 volume) (hdiv : ∀ᵐ x ∂(volume : Measure R3), div3 V x = 0)
    (w : R3 → R3) (hw : ContDiff ℝ ∞ w) (hcw : HasCompactSupport w) :
    ∫ x, ∑ i : Fin 3, ∑ j : Fin 3, (V x) i * (V x) j * pd3 j (fun y ↦ (w y) i) x =
      -∫ x, ∑ i : Fin 3, (∑ j : Fin 3, (V x) j * pd3 j (fun y ↦ (V y) i) x) * (w x) i := by
  obtain ⟨C, hC0, hC⟩ := s_unq_4_auxIBP_aux3 V K hV hV2
  have hVi : ∀ i : Fin 3, LipschitzWith (‖(EuclideanSpace.proj i : R3 →L[ℝ] ℝ)‖₊ * K)
      (fun y ↦ (V y) i) :=
    fun i ↦ SolutionConstruction.lipschitzWith_coord V K hV i
  have hVV : ∀ i j : Fin 3, LipschitzWith _ (fun x ↦ (V x) i * (V x) j) := fun i j ↦
    SolutionConstruction.lipschitzWith_mul_of_abs_le _ _ _ _ C C hC0 hC0 (hVi i) (hVi j)
      (fun x ↦ hC x i)
      (fun x ↦ hC x j)
  have hwi := SolutionConstruction.contDiff_and_hasCompactSupport_coord w hw hcw
  have hibp : ∀ i j : Fin 3, ∫ x, (V x) i * (V x) j * pd3 j (fun y ↦ (w y) i) x =
      -∫ x, pd3 j (fun y ↦ (V y) i * (V y) j) x * (w x) i := by
    intro i j
    obtain ⟨D, hD⟩ := (hwi i).1.lipschitzWith_of_hasCompactSupport (hwi i).2 (by simp)
    have h := s_unq_4_aux_transport_aux3 (fun x ↦ (V x) i * (V x) j) (fun y ↦ (w y) i)
        _ D (hVV i j) hD
      (hwi i).2 j
    rw [h, neg_neg]
  have hint1 : ∀ i j : Fin 3,
      Integrable (fun x ↦ (V x) i * (V x) j * pd3 j (fun y ↦ (w y) i) x) volume :=
    fun i j ↦ ((hVV i j).continuous.mul (contDiff_top_partialDeriv (i := j) (hwi i).1).continuous)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.partialDeriv (hwi i).2 j).mul_left
  have hint2 : ∀ i j : Fin 3,
      Integrable (fun x ↦ pd3 j (fun y ↦ (V y) i * (V y) j) x * (w x) i) volume := by
    intro i j
    refine Integrable.bdd_mul (c := C.toNNReal * (‖(EuclideanSpace.proj j : R3 →L[ℝ] ℝ)‖₊ * K) +
        C.toNNReal * (‖(EuclideanSpace.proj i : R3 →L[ℝ] ℝ)‖₊ * K))
      ((hwi i).1.continuous.integrable_of_hasCompactSupport (hwi i).2)
      (measurable_fderiv_apply_const ℝ (fun y ↦ (V y) i * (V y) j) (e3 j)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact s_unq_4_auxPdBoundS _ (hVV i j) x j
  have hae : (fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3,
      pd3 j (fun y ↦ (V y) i * (V y) j) x * (w x) i) =ᵐ[volume]
      fun x ↦ ∑ i : Fin 3, (∑ j : Fin 3, (V x) j * pd3 j (fun y ↦ (V y) i) x) * (w x) i := by
    filter_upwards [hV.ae_differentiableAt (μ := volume), hdiv] with x hx hdx
    have hd : ∀ i : Fin 3, DifferentiableAt ℝ (fun y ↦ (V y) i) x :=
      fun i ↦ (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).differentiableAt.comp x hx
    simp only [Fin.sum_univ_three, s_unq_4_auxIBP_aux2 _ _ x (hd _) (hd _)]
    simp only [div3, Fin.sum_univ_three] at hdx
    linear_combination ((V x) 0 * (w x) 0 + (V x) 1 * (w x) 1 + (V x) 2 * (w x) 2) * hdx
  calc ∫ x, ∑ i : Fin 3, ∑ j : Fin 3, (V x) i * (V x) j * pd3 j (fun y ↦ (w y) i) x
      = ∑ i : Fin 3, ∑ j : Fin 3, ∫ x, (V x) i * (V x) j * pd3 j (fun y ↦ (w y) i) x := by
        rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hint1 i j))]
        exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ (fun j _ ↦ hint1 i j)
    _ = ∑ i : Fin 3, ∑ j : Fin 3, -∫ x, pd3 j (fun y ↦ (V y) i * (V y) j) x * (w x) i := by cas
    _ = -∫ x, ∑ i : Fin 3, ∑ j : Fin 3, pd3 j (fun y ↦ (V y) i * (V y) j) x * (w x) i := by
        rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hint2 i j))]
        simp only [Finset.sum_neg_distrib]
        congr 1
        exact (Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ (fun j _ ↦ hint2 i j)).symm
    _ = -∫ x, ∑ i : Fin 3, (∑ j : Fin 3, (V x) j * pd3 j (fun y ↦ (V y) i) x) * (w x) i := by
        rw [integral_congr_ae hae]

/-- A square integrable field orthogonal to all curls of test fields is fixed by `lerayQ3`. -/
private theorem s_unq_4_aux_QeqSelf (W : R3 → R3) (hW : MemLp W 2 volume)
    (h : ∀ Ψ : R3 → R3, ContDiff ℝ ∞ Ψ → HasCompactSupport Ψ →
      ∫ x, ∑ i : Fin 3, (W x) i * (curl3 Ψ x) i = 0) :
    lerayQ3 (toL2Vec3 W) = toL2Vec3 W := by
  have hmem : toL2Vec3 W ∈ curlFreeL2_3 := by
    have horth : (Submodule.span ℝ {toL2Vec3 W}) ⟂ curlTests3 := by
      refine Submodule.isOrtho_span.2 ?_
      rintro u hu v ⟨Ψ, hΨ, hcΨ, rfl⟩
      rw [Set.mem_singleton_iff] at hu
      subst hu
      rw [s_unq_4_aux_hInner2 _ _ hW (s_unq_2_auxCurlMem Ψ hΨ hcΨ).2.2]
      exact h Ψ hΨ hcΨ
    exact horth.le (Submodule.mem_span_singleton_self _)
  have hP : curlFreeL2_3.orthogonalProjectionOnto (toL2Vec3 W) = ⟨toL2Vec3 W, hmem⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨toL2Vec3 W, hmem⟩ : curlFreeL2_3)
  simp only [lerayQ3, ContinuousLinearMap.coe_comp, Function.comp_apply,
      Submodule.subtypeL_apply, hP]

/-- `lerayQ3` kills a Lipschitz, square integrable field that is divergence-free almost
everywhere. -/
private theorem s_unq_4_auxKerQ (A : R3 → R3) (K : NNReal)
    (hA : LipschitzWith K A) (hA2 : MemLp A 2 volume)
    (hdA : ∀ᵐ x ∂(volume : Measure R3), div3 A x = 0) : lerayQ3 (toL2Vec3 A) = 0 := by
  have h := s_unq_4_aux_memDivFree A K hA hA2 hdA
  rw [← lerayQ3_ker.1, LinearMap.mem_ker] at h
  exact h

/-- If `B - A - Φ` is weakly curl-free and `A`, `B`, `W` are Lipschitz and divergence-free, then
`B - A` and `Φ` have the same inner product with `W`. This is how the pressure drops out. -/
theorem s_unq_4_auxHodge (A B Φ W : R3 → R3)
    (KA KB KW : NNReal) (hA : LipschitzWith KA A) (hB : LipschitzWith KB B)
    (hW : LipschitzWith KW W)
    (hA2 : MemLp A 2 volume) (hB2 : MemLp B 2 volume) (hΦ2 : MemLp Φ 2 volume)
    (hW2 : MemLp W 2 volume)
    (hdA : ∀ᵐ x ∂(volume : Measure R3), div3 A x = 0)
    (hdB : ∀ᵐ x ∂(volume : Measure R3), div3 B x = 0)
    (hdW : ∀ᵐ x ∂(volume : Measure R3), div3 W x = 0)
    (horth : ∀ Ψ : R3 → R3, ContDiff ℝ ∞ Ψ → HasCompactSupport Ψ →
      ∫ x, inner ℝ (B x - A x - Φ x) (curl3 Ψ x) = 0) :
    ∫ x, inner ℝ (B x - A x) (W x) = ∫ x, inner ℝ (Φ x) (W x) := by
  have hBA2 : MemLp (fun x ↦ B x - A x) 2 volume := hB2.sub hA2
  have hD2 : MemLp (fun x ↦ B x - A x - Φ x) 2 volume := hBA2.sub hΦ2
  have hQ : lerayQ3 (toL2Vec3 fun x ↦ B x - A x - Φ x) = toL2Vec3 fun x ↦ B x - A x - Φ x := by
    refine s_unq_4_aux_QeqSelf _ hD2 fun Ψ hΨ hcΨ ↦ ?_
    rw [← horth Ψ hΨ hcΨ]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [s_unq_4_auxSumInner]
  have hQA := s_unq_4_auxKerQ A KA hA hA2 hdA
  have hQB := s_unq_4_auxKerQ B KB hB hB2 hdB
  have hWmem : toL2Vec3 W ∈ divFreeL2_3 := s_unq_4_aux_memDivFree W KW hW hW2 hdW
  have hsub1 : toL2Vec3 (fun x ↦ B x - A x - Φ x) = toL2Vec3 B - toL2Vec3 A - toL2Vec3 Φ := by
    rw [s_unq_4_auxToL2sub _ _ hBA2 hΦ2, s_unq_4_auxToL2sub _ _ hB2 hA2]
  rw [hsub1, map_sub, map_sub, hQA, hQB] at hQ
  have hQ' : -lerayQ3 (toL2Vec3 Φ) = toL2Vec3 B - toL2Vec3 A - toL2Vec3 Φ := by simpa using hQ
  have hid : toL2Vec3 B - toL2Vec3 A = toL2Vec3 Φ - lerayQ3 (toL2Vec3 Φ) := by
    rw [sub_eq_add_neg (toL2Vec3 Φ), hQ']; abel
  have hi : inner ℝ (toL2Vec3 B - toL2Vec3 A) (toL2Vec3 W) = inner ℝ (toL2Vec3 Φ) (toL2Vec3 W) := by
    rw [hid, inner_sub_left, lerayQ3_ker.2 _ _ hWmem, sub_zero]
  rw [← s_unq_4_auxToL2sub _ _ hB2 hA2, s_unq_4_aux_hInner2 _ _ hBA2 hW2,
    s_unq_4_aux_hInner2 _ _ hΦ2 hW2] at hi
  simpa only [s_unq_4_auxSumInner] using hi

end Ring3D
end EulerBlowup
