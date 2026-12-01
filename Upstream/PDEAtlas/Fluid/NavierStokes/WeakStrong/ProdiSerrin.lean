/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import PDE.Fluid.NavierStokes.Selfsimilar.GraphLinearization
public import PDE.Spaces.Sobolev.GraphSpace.Operators.BaseInjectivity
public import Upstream.PDEAtlas.Analysis.Evolution.WeakStrong.Uniqueness
public import Upstream.PDEAtlas.Fluid.NavierStokes.Stationary.ConvectionLebesgue
public import PDE.Fluid.NavierStokes.Stationary.ConvectionSkew
public import Upstream.PDEAtlas.Fluid.NavierStokes.Stationary.SolenoidalL2Density

/-!
# The uniqueness theorem of Prodi and Serrin on `ℝ³`, for paths in `H¹`

## Motivation

Hou, Wang and Yang (arXiv:2509.25116v3, p. 2) cite Prodi and Serrin for the fact that a Leray–Hopf
solution of the Navier–Stokes equations in `Lˢ_t L^q_x` with `3/q + 2/s ≤ 1`, `3 < q < ∞`, is the
only Leray–Hopf solution with its datum: the condition (1.3). Is this an instance of the abstract
weak-strong uniqueness theorem?

## The idea

It is, with the following dictionary. The energy space is `E = H¹(ℝ³)³`, the pivot map is the
mass `massCLM : E → L²(ℝ³)³`, the form `a` is PDEAtlas's Dirichlet form
`NavierStokes.Selfsimilar.gradientForm`, `⟨∇x, ∇y⟩`, the form `b` is PDEAtlas's convection
form `∫ (x·∇)y·z`, the constraint subspace is the kernel of the
divergence, and the test set is the set of smooth compactly supported divergence-free fields.
The second space is `X = L^q(ℝ³; ℝ³)`, related to `E` by "is the class of the same field", and
the exponent is `α = 3/q`. Each hypothesis of the abstract theorem is a theorem about `H¹`:
the form is skew on divergence-free fields, the test fields are dense, the
divergence-free `H¹` fields are dense in the solenoidal `L²` fields, and the critical bound
is the trilinear bound with the third slot in `L^q`.

## Main results

* `solenoidal`, `lebesgueClass` (all dimensions): the two new entries of the dictionary.
* `massCLM_injective`, `secondCountableTopology`, `solenoidal_subset_closure`,
  `mem_closure_massCLM_image_solenoidal` (**all** dimensions `n`, the last two for `n ≥ 1`): the
  facts about `H¹(ℝⁿ)ⁿ` that the abstract theorem asks for.
* `exists_criticalBound` (**all** `q > 3`): the critical bound with `α = 3/q`, on `ℝ³`.
* `ae_eq_of_isWeakSolution` (**all** `q > 3`, all `T`, all pairs of weak solutions with one
  solenoidal datum and the energy inequality, one of them with an `L^q` companion in
  `L^{2q/(q-3)}_t`): the two paths agree at almost every time.
* `energy_equality` (**all** `q > 3`, all `T`, all such solutions with an `L^q` companion): the
  energy inequality is an equality at almost every time.

## Relations

`ae_eq_of_isWeakSolution` is `PDE.Analysis.Evolution.WeakStrong.ae_eq_of_isWeakSolution` with
the staged `exists_abs_convectionTrilinear_le_norm_Lp`, `convectionTrilinear_skew`,
`mem_closure_massCLM_image_of_isSolenoidalL2` and PDEAtlas's
`mem_topologicalClosure_span_solenoidalTestFields`. The
transcription of Definition 1 of the paper into these terms, and the theorem for functions
`u(t, x)`, are in the folder `NavierStokes/Nonuniqueness/Exact/Uniqueness/`
(`NavierStokes.Nonuniqueness.Exact.ae_eq_of_isProdiSerrin`).

## What stays open

The endpoint `q = 3`, `s = ∞` (Escauriaza, Seregin and Šverák) and `q = ∞`, `s = 2` are not
covered. The theorem is on `ℝ³`: the convection form of PDEAtlas and its critical bound are
three-dimensional. The paths are in `H¹(ℝ³)³` at almost every time; PDEAtlas's
`LerayHopfSolution` structure is not connected to this statement.
-/

@[expose] public noncomputable section

open MeasureTheory Set PDE.Analysis PDE.Analysis.Evolution.WeakStrong NavierStokes.Stationary
  SobolevSpace SobolevSpace.GraphSpace
open NavierStokes.Selfsimilar (gradientForm gradientForm_self)
open scoped ENNReal Sobolev SobolevSpace.WholeSpaceHilbert

namespace NavierStokes.WeakStrong

variable {n : ℕ}

local notation "E" => PiLp 2 (fun _ : Fin 3 ↦ H¹(ℝ^3))
local notation "M" => PiLp 2 (fun _ : Fin 3 ↦ DerivLp 3 2 univ)

set_option linter.missingDocs true

/-- PDEAtlas's Dirichlet form is the inner product of the gradients in `L²`. -/
theorem gradientForm_eq_inner (x y : PiLp 2 (fun _ : Fin n ↦ H¹(ℝ^n))) :
    gradientForm x y = inner ℝ (gradientCLM x) (gradientCLM y) := rfl

/-- The Dirichlet form of PDEAtlas, `gradientForm x y = ⟨∇x, ∇y⟩`, is nonnegative on the
diagonal. -/
theorem gradientForm_self_nonneg (x : PiLp 2 (fun _ : Fin n ↦ H¹(ℝ^n))) :
    0 ≤ gradientForm x x := by
  rw [gradientForm_self]
  positivity

/-- `√(a(x, x)) = ‖∇x‖` for the Dirichlet form. -/
theorem sqrt_gradientForm_self (x : PiLp 2 (fun _ : Fin n ↦ H¹(ℝ^n))) :
    √(gradientForm x x) = ‖gradientCLM x‖ := by
  rw [gradientForm_self, Real.sqrt_sq (norm_nonneg _)]

/-- The divergence-free fields of `H¹(ℝⁿ)ⁿ`: the kernel of the weak divergence. -/
def solenoidal (n : ℕ) : Submodule ℝ (PiLp 2 (fun _ : Fin n ↦ H¹(ℝ^n))) :=
  LinearMap.ker (divergenceCLM (n := n)).toLinearMap

/-- A field of `H¹(ℝⁿ)ⁿ` is in `solenoidal n` exactly when its weak divergence vanishes. -/
theorem mem_solenoidal {w : PiLp 2 (fun _ : Fin n ↦ H¹(ℝ^n))} :
    w ∈ solenoidal n ↔ divergenceCLM w = 0 := LinearMap.mem_ker

/-- The relation between a field of `H¹(ℝⁿ)ⁿ` and its class in `L^q(ℝⁿ; ℝⁿ)`: the pair
`(e, ξ)` is related when `ξ` is almost everywhere the representative of `e`. -/
def lebesgueClass (n : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    Submodule ℝ (PiLp 2 (fun _ : Fin n ↦ H¹(ℝ^n)) × Lp (ℝ^n) q (volume : Measure (ℝ^n))) where
  carrier := {p | representative p.1 =ᵐ[volume] p.2}
  add_mem' := fun {p p'} hp hp' ↦ by
    have h3 : representative p.1 =ᵐ[volume] p.2 := hp
    have h4 : representative p'.1 =ᵐ[volume] p'.2 := hp'
    change representative (p + p').1 =ᵐ[volume] ((p + p').2 : ℝ^n → ℝ^n)
    filter_upwards [representative_add_ae p.1 p'.1, Lp.coeFn_add p.2 p'.2, h3, h4]
      with x h1 h2 h3 h4
    rw [Prod.fst_add, Prod.snd_add, h1, h2, Pi.add_apply, Pi.add_apply, h3, h4]
  zero_mem' := by
    change representative (0 : PiLp 2 (fun _ : Fin n ↦ H¹(ℝ^n)) ×
        Lp (ℝ^n) q (volume : Measure (ℝ^n))).1 =ᵐ[volume]
      ((0 : PiLp 2 (fun _ : Fin n ↦ H¹(ℝ^n)) × Lp (ℝ^n) q (volume : Measure (ℝ^n))).2 :
        ℝ^n → ℝ^n)
    filter_upwards [representative_zero_ae (n := n), Lp.coeFn_zero (ℝ^n) q volume]
      with x h1 h2
    rw [Prod.fst_zero, Prod.snd_zero, h1, h2]
  smul_mem' := fun c p hp ↦ by
    have h3 : representative p.1 =ᵐ[volume] p.2 := hp
    change representative (c • p).1 =ᵐ[volume] ((c • p).2 : ℝ^n → ℝ^n)
    filter_upwards [representative_smul_ae c p.1, Lp.coeFn_smul c p.2, h3] with x h1 h2 h3
    rw [Prod.smul_fst, Prod.smul_snd, h1, h2, Pi.smul_apply, Pi.smul_apply, h3]

/-- A pair `(e, ξ)` is in `lebesgueClass n q` exactly when `ξ` is almost everywhere the
representative of `e`. -/
theorem mem_lebesgueClass {q : ℝ≥0∞} [Fact (1 ≤ q)] {e : PiLp 2 (fun _ : Fin n ↦ H¹(ℝ^n))}
    {ξ : Lp (ℝ^n) q (volume : Measure (ℝ^n))} :
    (e, ξ) ∈ lebesgueClass n q ↔ representative e =ᵐ[volume] ξ := Iff.rfl

/-- The mass map `H¹(ℝⁿ)ⁿ → L²(ℝⁿ)ⁿ` is injective. -/
theorem massCLM_injective : Function.Injective (massCLM (n := n)) := fun x y h ↦ by
  ext i : 1
  exact wkpBaseCoordinateCLM_injective isOpen_univ
    (congrFun (congrArg (fun z : PiLp 2 (fun _ : Fin n ↦ DerivLp n 2 univ) ↦ z.ofLp) h) i)

/-- `H¹(ℝⁿ)ⁿ` is second countable. -/
theorem secondCountableTopology :
    SecondCountableTopology (PiLp 2 (fun _ : Fin n ↦ H¹(ℝ^n))) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : SecondCountableTopology (DerivLp n 2 univ) := Lp.SecondCountableTopology
  have : SecondCountableTopology H¹(ℝ^n) := inferInstance
  infer_instance

/-- The convection form on `H¹(ℝ³)³` is skew in its last two slots when the first is divergence
free. -/
theorem isSkewInLastTwoOn : ContinuousTrilinearForm.IsSkewInLastTwoOn convectionTrilinear
    (solenoidal 3) := fun _ hu v w ↦ convectionTrilinear_skew (mem_solenoidal.mp hu) v w

/-- For `n ≥ 1`, the span of the smooth compactly supported divergence-free fields is dense in
the divergence-free part of `H¹(ℝⁿ)ⁿ`. This is PDEAtlas's
`mem_topologicalClosure_span_solenoidalTestFields` as an inclusion of sets. -/
theorem solenoidal_subset_closure (hn : 0 < n) :
    (solenoidal n : Set (PiLp 2 (fun _ : Fin n ↦ H¹(ℝ^n)))) ⊆
      closure (Submodule.span ℝ (solenoidalTestFields n) : Set _) :=
  fun v hv ↦ by
    have h := mem_topologicalClosure_span_solenoidalTestFields hn v (mem_solenoidal.mp hv)
    rwa [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at h

/-- For `n ≥ 1`, a solenoidal field of `L²(ℝⁿ)ⁿ` lies in the closure of the masses of the
divergence-free fields of `H¹(ℝⁿ)ⁿ`. -/
theorem mem_closure_massCLM_image_solenoidal (hn : 0 < n)
    {y : PiLp 2 (fun _ : Fin n ↦ DerivLp n 2 univ)} (hy : IsSolenoidalL2 y) :
    y ∈ closure (massCLM '' (solenoidal n : Set (PiLp 2 (fun _ : Fin n ↦ H¹(ℝ^n))))) := by
  have hset : {w : PiLp 2 (fun _ : Fin n ↦ H¹(ℝ^n)) | divergenceCLM w = 0} =
      (solenoidal n : Set _) := Set.ext fun _ ↦ mem_solenoidal.symm
  rw [← hset]
  exact mem_closure_massCLM_image_of_isSolenoidalL2 hn hy

/-- **The critical bound of Prodi and Serrin on `ℝ³`.** For `q > 3` there is `C ≥ 0` with

`|∫ (x·∇)y·d| ≤ C ‖d‖_q ‖x‖₂^{1-3/q} ‖∇x‖₂^{3/q} ‖∇y‖₂`

for all divergence-free `x, y` in `H¹(ℝ³)³` and every `d` in `H¹(ℝ³)³` with a class in `L^q`.
This is the abstract `CriticalBound` with `α = 3/q`, which asks for the bound on the constraint
subspace only. The staged `exists_abs_convectionTrilinear_le_norm_Lp` has it for all `x, y`. -/
theorem exists_criticalBound {q : ℝ} (hq : 3 < q) [Fact (1 ≤ ENNReal.ofReal q)] :
    ∃ C : ℝ, 0 ≤ C ∧ CriticalBound (massCLM (n := 3)) gradientForm convectionTrilinear
      (solenoidal 3) (lebesgueClass 3 (ENNReal.ofReal q)) (3 / q) C := by
  obtain ⟨C, hC, h⟩ := exists_abs_convectionTrilinear_le_norm_Lp hq
  refine ⟨C, hC, fun p hp x _ y _ ↦ ?_⟩
  rw [sqrt_gradientForm_self, sqrt_gradientForm_self]
  exact h x y p.1 p.2 hp

/-- **The uniqueness theorem of Prodi and Serrin on `ℝ³`, for paths in `H¹`.** Let `q > 3`.
Let `u` and `v` be weak solutions of the Navier–Stokes equations on `(0, T)`, as paths in
`H¹(ℝ³)³` tested against smooth compactly supported divergence-free fields, with the same
solenoidal datum `u₀ ∈ L²(ℝ³)³` and both with the energy inequality. If `u` has an `L^q` class
`U t` at almost every time, measurable in `t`, with `‖U‖_q ∈ L^{2/(1-3/q)}(0, T)` (so
`3/q + 2/s = 1` for `s = 2q/(q-3)`), then `u(t) = v(t)` for almost every `t ∈ (0, T)`.

Why it matters: this is the theorem that Hou, Wang and Yang cite for (1.3), for paths. Proof:
`PDE.Analysis.Evolution.WeakStrong.ae_eq_of_isWeakSolution` with `α = 3/q`, and the mass map
is injective. -/
theorem ae_eq_of_isWeakSolution {q T : ℝ} (hq : 3 < q) [Fact (1 ≤ ENNReal.ofReal q)] {u₀ : M}
    {u v : ℝ → E} {U : ℝ → Lp (ℝ^3) (ENNReal.ofReal q) (volume : Measure (ℝ^3))}
    (hu₀ : IsSolenoidalL2 u₀)
    (hu : IsWeakSolution (massCLM (n := 3)) gradientForm convectionTrilinear (solenoidal 3)
      (solenoidalTestFields 3) T u₀ u)
    (hv : IsWeakSolution (massCLM (n := 3)) gradientForm convectionTrilinear (solenoidal 3)
      (solenoidalTestFields 3) T u₀ v)
    (hEu : HasEnergyInequality (massCLM (n := 3)) gradientForm T u₀ u)
    (hEv : HasEnergyInequality (massCLM (n := 3)) gradientForm T u₀ v)
    (hcp : IsCriticalPath (lebesgueClass 3 (ENNReal.ofReal q)) T (3 / q) u U) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), u t = v t := by
  have : SecondCountableTopology E := secondCountableTopology
  obtain ⟨C, hC, hbR⟩ := exists_criticalBound hq
  have hq0 : 0 < q := by linarith
  have h := PDE.Analysis.Evolution.WeakStrong.ae_eq_of_isWeakSolution hu hv
    (solenoidal_subset_closure (by norm_num)) isSkewInLastTwoOn gradientForm_self_nonneg
    (mem_closure_massCLM_image_solenoidal (by norm_num) hu₀) hEu hEv hbR (by positivity)
    ((div_lt_one hq0).mpr hq) hC hcp
  filter_upwards [h] with t ht
  exact massCLM_injective ht

/-- **The energy equality under the condition of Prodi and Serrin, for paths in `H¹`.** Let
`q > 3`. A weak solution of the Navier–Stokes equations on `(0, T)`, as a path in `H¹(ℝ³)³`
with a solenoidal datum `u₀ ∈ L²(ℝ³)³` and the energy inequality, that has an `L^q` class `U t`
at almost every time, measurable in `t`, with `‖U‖_q ∈ L^{2/(1-3/q)}(0, T)`, satisfies
`½ ‖u(t)‖₂² + ∫₀ᵗ ‖∇u‖₂² = ½ ‖u₀‖₂²` at almost every `t ∈ (0, T)`. Here `‖∇u‖₂²` is written as
the Dirichlet form `gradientForm (u s) (u s)`.

Why it matters: a Leray–Hopf solution has the inequality only; the condition of Prodi and
Serrin excludes a loss of energy. Proof: `IsWeakSolution.energy_equality` with `α = 3/q`. -/
theorem energy_equality {q T : ℝ} (hq : 3 < q) [Fact (1 ≤ ENNReal.ofReal q)] {u₀ : M}
    {u : ℝ → E} {U : ℝ → Lp (ℝ^3) (ENNReal.ofReal q) (volume : Measure (ℝ^3))}
    (hu₀ : IsSolenoidalL2 u₀)
    (hu : IsWeakSolution (massCLM (n := 3)) gradientForm convectionTrilinear (solenoidal 3)
      (solenoidalTestFields 3) T u₀ u)
    (hEu : HasEnergyInequality (massCLM (n := 3)) gradientForm T u₀ u)
    (hcp : IsCriticalPath (lebesgueClass 3 (ENNReal.ofReal q)) T (3 / q) u U) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), 2⁻¹ * ‖massCLM (u t)‖ ^ 2 +
      ∫ s in (0 : ℝ)..t, gradientForm (u s) (u s) = 2⁻¹ * ‖u₀‖ ^ 2 := by
  have : SecondCountableTopology E := secondCountableTopology
  obtain ⟨C, hC, hbR⟩ := exists_criticalBound hq
  have hq0 : 0 < q := by linarith
  exact hu.energy_equality (solenoidal_subset_closure (by norm_num)) isSkewInLastTwoOn
    gradientForm_self_nonneg (mem_closure_massCLM_image_solenoidal (by norm_num) hu₀) hEu hbR
    (by positivity) ((div_lt_one hq0).mpr hq) hC hcp

end NavierStokes.WeakStrong
