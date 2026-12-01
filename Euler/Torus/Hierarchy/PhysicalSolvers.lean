/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyPhysicalSolvers.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.PhysicalMeanEstimate
public import Euler.Torus.Endpoint.PhysicalMeanParity
public import Euler.Torus.Hierarchy.TwistedCompletion
public import Euler.Torus.Hierarchy.TwistedSolves

/-!
# The three solvers of the expansion over a parent

The recursion of the expansion is written for an abstract mean solve, transverse solve and
divergence completion, and here are the ones used over a parent.
`TorusEuler.HierarchyTwistedProfile.exists_meanResult` solves the mean equation
`(∂ₜ + M) B + d q = S` for `0 < T ≤ 1`, every record `MeanCoefficients` and every source `S` that
equals its phase average. `TorusEuler.HierarchyTwistedProfile.physicalSolvers` joins this solve with
the transverse solve and the curl completion into the record that the recursion takes.
`Euler.Torus.Hierarchy.PhysicalApproximation` applies it to the coefficients of a parent.

## Motivation

The recursion of the finite expansion (Proposition 5.4 of the paper, Section 5.5) is written for
an abstract mean solve, an abstract transverse solve and an abstract divergence completion. Which
solves does the proof use over a parent? This module gives the mean solve: the endpoint inverse
of Theorem 4.2 applied to the mean equation (5.11), with the bound (5.12) of Proposition 5.2. It
then joins the mean solve, the transverse solve and the curl completion into the record that the
ordered expansion takes. Every profile of the expansion of a step is produced by these solvers.
The steps are those of the sequence of approximate solutions in the proof of Theorem 1.1.

## The idea

A mean source is a profile without phase, so it is a smooth periodic force `f̄(t, a)` on the
label torus. The endpoint problem with this force has a solution: a label velocity `v` with
`div_a v = 0` whose primitive `z` in time vanishes at `t = 0` and at `t = T`, the mean
`B = (DₐX) v`, and a pressure `q̄` of mean zero with `∂ₜB + M B + (DₐX)⁻ᵀ ∇ₐq̄ = f̄`. This needs
`T ≤ 1` and the Hessian bound `H# = -(Mₜ + M²) ≤ Id`. Read as profiles without phase, `B` and
`q̄` solve the mean equation of the expansion. If the coefficients are even in the label and the
force is odd, the solver replaces the mean by its odd part and the pressure by its even part.
This is again a solution, and it keeps the construction odd. The odd part is not larger in the
label norms than the mean itself, so the bound of Proposition 5.2 holds for the selected mean.
The transverse solve, the forced amplitude equation from zero data, and the completion, the curl
of the potential, come from other modules.

## Main results

* **definition** `TorusEuler.HierarchyTwistedProfile.MeanCoefficients`: the coefficients of the
  mean equation as fields on the label torus: the deformation `F = DₐX`, its inverse, the strain
  `M` and its time derivative, with `∂ₜF = M F`, the bounds for the inverse and for `M`, and the
  inequality `⟪H# x, x⟫ ≤ ‖x‖²`. The profiles `G` and `M` of the expansion have these values.
* **definition** `TorusEuler.HierarchyTwistedProfile.MeanResult`: a solution of the mean equation
  for a source `S`: the mean `B` and its pressure `q` as profiles with `(∂ₜ + M) B + d q = S`, the
  label velocity `v` and its primitive `Z` with `Z 0 = Z T = 0`, `∂ₜZ = v`, `div v = 0` and
  `B = F v`, the pressure of mean zero, the parity of `B` and `q` for even coefficients and an
  odd source, and the record of the endpoint solve from which the bounds are read.
* **all** `TorusEuler.HierarchyTwistedProfile.exists_meanResult`: for `0 < T ≤ 1`, every record
  of mean coefficients and every source that equals its phase average, a `MeanResult` exists.
* **definition** `TorusEuler.HierarchyTwistedProfile.solveMean`: the mean solve of the expansion,
  a result chosen by `exists_meanResult`.
* **all** `TorusEuler.HierarchyTwistedProfile.exists_solveMean_labelNormBound`: for every table
  `R` of nonnegative constants there are exponents `p`, `s₀` and constants `C n ≥ 0` such that,
  for every smooth periodic parent `U` with flow `X` on `[0, T]`, `0 < T ≤ 1`, and `D ≥ 2` with
  `‖DₐX‖ ≤ D`, `‖(DₐX)⁻¹‖ ≤ D` and `‖Dᵏ U‖ ≤ R n * D ^ k` (`1 ≤ k ≤ n`), every record of mean
  coefficients of this flow with bounds at most `D`, every source `S` and all `s ≥ s₀`, `n`: the
  mean of `solveMean` satisfies `‖B‖_[n] ≤ C n * D ^ (p + 2 + 2 * s) * ‖S‖_[n+1]` in the label
  norm with radius `ℓ = (D ^ s)⁻¹`. This is (5.12).
* **definition** `TorusEuler.HierarchyTwistedProfile.physicalSolvers`: the record
  `FiniteHierarchySolvers` over a parent: `solveMean`, the transverse solve `solveTransverse` and
  the curl completion, with the three laws of the phase average that the recursion needs.

## Relations

The endpoint solve is `TorusEuler.exists_endpointPhysicalForcedMean_withRecovery`
(`Euler.Torus.Endpoint.PhysicalMeanSolve`), the odd part is taken by
`TorusEuler.endpointPhysicalMean_reflectionSelection` (`Euler.Torus.Endpoint.PhysicalMeanParity`),
and the bound comes from `TorusEuler.exists_endpointPhysicalRecoveredMean_parentBound`
(`Euler.Torus.Endpoint.PhysicalMeanEstimate`). The passage from a solution on the label torus to
a profile is `exists_meanOutput_of_solution`, and the transverse solve is `solveTransverse`, both
in `Euler.Torus.Hierarchy.TwistedSolves`; the curl completion is defined in
`Euler.Torus.Hierarchy.TwistedCompletion`. The record `TorusEuler.FiniteHierarchySolvers` and the
recursion are in `Euler.Torus.Hierarchy.FiniteHierarchyConstruction`.

`Euler.Torus.Hierarchy.ParentGeometry` builds the two records of coefficients for the label flow
of a parent, and `Euler.Torus.Hierarchy.PhysicalApproximation` applies `physicalSolvers` to them.
`Euler.Torus.Hierarchy.PhysicalMeanBounds` restates `exists_solveMean_labelNormBound` in the norm
of the expansion, `Euler.Torus.Hierarchy.PhysicalPiola` proves that the selected mean is
divergence free, and `Euler.Torus.Hierarchy.PhysicalSupport` and
`Euler.Torus.Hierarchy.TransverseNorms` use the solvers for the supports and for the transverse
bounds. The modules `Euler.Torus.Terminal.MeanGain` and `Euler.Torus.Terminal.MeanTimeReadout`
read the record of the endpoint solve in `MeanResult` for the auxiliary theorem.

## What stays open

The solvers take the records of coefficients as inputs: that the label flow of a parent has
them, with `H# ≤ Id`, is proved in `Euler.Torus.Hierarchy.ParentGeometry` from the hypothesis
(5.2). The bound is for the selected solution of the mean equation, not for every solution. The
bounds for the transverse solve and for the completion are in other modules. The mean solve is
a choice from an existence statement; uniqueness of the solution of the mean equation is not
used here.
-/

@[expose] public section

open Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler.HierarchyTwistedProfile

noncomputable section

variable {T : ℝ} {k₀ : Vec3}

local notation "VP" => HierarchyTwistedProfile T k₀ Vec3
local notation "MP" => HierarchyTwistedProfile T k₀ (Vec3 →L[ℝ] Vec3)
local notation "LC" => ℝ × UnitAddTorus (Fin 3) → (Vec3 →L[ℝ] Vec3)
local notation "J" => Set.prod (Icc (0 : ℝ) T) (univ : Set Vec3)

/-- The label deformation and parent strain in the endpoint equation. The record holds, as
fields on `[0, T]` times the label torus: the deformation `F = DₐX`, its inverse, the strain `M`
and the time derivative `Mₜ`. It asks that `F` and `M` are smooth, that the profiles `G` and `M`
of the expansion have the values of the inverse and of the strain, that `∂ₜF = M F` and
`∂ₜM = Mₜ` with `Mₜ` continuous in time, that the inverse is two-sided, that
`‖F⁻¹‖ ≤ inverse_bound` and `‖M‖ ≤ strain_bound` with `inverse_bound ≥ 1`, and that
`⟪H# x, x⟫ ≤ ‖x‖²` for `H# = -(Mₜ + M²)`, the hypothesis of Theorem 4.2 of the paper. These are
the inputs of the mean solve `solveMean`; `ParentGeometry` supplies them for the label flow of a
parent. -/
structure MeanCoefficients (G M : MP) where
  deformation : LC
  inverse : LC
  strain : LC
  strain_time : LC
  deformation_smooth : ContDiffOn ℝ ∞
    (fun z : ℝ × Vec3 => deformation (z.1, toUnitTorus z.2)) J
  strain_smooth : ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => strain (z.1, toUnitTorus z.2)) J
  inverse_value : ∀ x ∈ hierarchyProfileSlab T, G.val.val.val x = inverse (x.1, toUnitTorus x.2.1)
  strain_value : ∀ x ∈ hierarchyProfileSlab T, M.val.val.val x = strain (x.1, toUnitTorus x.2.1)
  deformation_equation : ∀ a t, t ∈ Icc 0 T →
    HasDerivWithinAt (fun r => deformation (r,a)) ((strain (t,a)).comp (deformation (t,a)))
      (Icc 0 T) t
  strain_equation : ∀ a t, t ∈ Icc 0 T →
    HasDerivWithinAt (fun r => strain (r,a)) (strain_time (t,a)) (Icc 0 T) t
  strain_time_continuous : ∀ a, ContinuousOn (fun r => strain_time (r,a)) (Icc 0 T)
  inverse_left : ∀ a t, t ∈ Icc 0 T → (inverse (t,a)).comp (deformation (t,a)) =
    ContinuousLinearMap.id ℝ Vec3
  inverse_right : ∀ a t, t ∈ Icc 0 T → (deformation (t,a)).comp (inverse (t,a)) =
    ContinuousLinearMap.id ℝ Vec3
  inverse_bound : ℝ
  strain_bound : ℝ
  inverse_bound_ge_one : 1 ≤ inverse_bound
  strain_bound_nonneg : 0 ≤ strain_bound
  norm_inverse_le : ∀ a t, t ∈ Icc 0 T → ‖inverse (t,a)‖ ≤ inverse_bound
  norm_strain_le : ∀ a t, t ∈ Icc 0 T → ‖strain (t,a)‖ ≤ strain_bound
  coercivity : ∀ a t, t ∈ Icc 0 T → ∀ x : Vec3,
    ⟪endpointHessian (strain (t,a)) (strain_time (t,a)) x, x⟫_ℝ ≤ ‖x‖ ^ 2

/-- The deformation, inverse coframe and strain of an odd parent are
all even functions of the starting label. -/
def MeanCoefficients.Even {G M : MP} (d : MeanCoefficients G M) : Prop :=
  (∀ t ∈ Icc 0 T, Function.Even (fun a => d.deformation (t, toUnitTorus a))) ∧
  (∀ t ∈ Icc 0 T, Function.Even (fun a => d.inverse (t, toUnitTorus a))) ∧
  (∀ t ∈ Icc 0 T, Function.Even (fun a => d.strain (t, toUnitTorus a)))

/-- The coframe profile `G` of a record of mean coefficients does not depend on the phase: its
value at `(t, a, s)` is the inverse deformation at `(t, a)`. -/
theorem MeanCoefficients.inverse_independent {G M : MP} (d : MeanCoefficients G M) :
    HierarchyPeriodicProfile.PhaseIndependent G.val.val := by
  intro x hx s
  exact (d.inverse_value (x.1,x.2.1,s) ⟨hx.1, mem_univ _⟩).trans (d.inverse_value x hx).symm

/-- The wave vector profile `κ` of a record of transverse coefficients has no zero on the slab:
`κ (t, a, 0) ≠ 0` for every `t ∈ [0, T]` and every label `a`. It solves the linear equation
`κₜ = -Mᵀ κ` along each label and is nonzero at time zero. -/
theorem TransverseCoefficients.covector_ne_zero {M : MP} {κ : VP} (d : TransverseCoefficients M κ)
    (t : ℝ) (ht : t ∈ Icc 0 T) (a : Vec3) : κ.val.val.val (t,a,0) ≠ 0 := by
  have hc : ContinuousOn (fun r => d.strain r a) (Icc 0 T) :=
    d.strain_smooth.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hr => ⟨hr, mem_univ a⟩)
  have hAdj : ContinuousOn (fun r => -(d.strain r a).adjoint) (Icc 0 T) :=
    ((ContinuousLinearMap.adjoint (𝕜 := ℝ)).continuous.comp_continuousOn hc).neg
  rw [d.covector_value (t,a,0) ⟨ht, mem_univ _⟩]
  exact linearODE_ne_zero_of_mem ordConnected_Icc ⟨le_rfl, ht.1.trans ht.2⟩ hAdj
    (fun r hr => by simpa only [neg_apply] using d.covector_equation a r hr)
    (d.initial_nonzero a) t ht

/-- The physical mean solve includes the solenoidal label velocity and its
primitive with two fixed endpoints. Its Eulerian pullback is the mean profile. For a source `S`
and coefficients `d`, the record holds: the mean `B` and its pressure `q` as profiles with
`(∂ₜ + M) B + d q = S`; a smooth periodic label velocity `v` and displacement `Z` with
`Z 0 = Z T = 0`, `∂ₜZ = v` and `div v = 0`; the identity `B = F v`; the pressure of mean zero over
the cell; the parity `B (t, -a, -s) = -B (t, a, s)`, `q (t, -a, -s) = q (t, a, s)` when the
coefficients are even and `S` is odd in the label; the solution `rawVelocity`, `rawMean` of the
endpoint solve before the odd part is taken, with the record `recovery` of that solve; and the
fact that `B` is `rawMean` or its odd part, with label norms at most those of `rawMean`. This is
the solution of the mean equation (5.11) of the paper; the support, divergence and norm
statements about the means of the expansion are read from these fields. -/
structure MeanResult (hT : 0 < T) (G M : MP) (κ S : VP) (d : MeanCoefficients G M) where
  output : HierarchyMeanOutput (twistedHierarchyOperators hT G M κ)
  momentum : (twistedHierarchyOperators hT G M κ).material output.B +
    (twistedHierarchyOperators hT G M κ).labelGrad output.q = S
  velocity : Velocity
  displacement : Velocity
  velocity_smooth : ContDiffOn ℝ ∞ (Function.uncurry velocity) J
  displacement_smooth : ContDiffOn ℝ ∞ (Function.uncurry displacement) J
  velocity_periodic : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (velocity t)
  displacement_periodic : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (displacement t)
  displacement_initial : displacement 0 = 0
  displacement_final : displacement T = 0
  displacement_equation : ∀ t ∈ Icc 0 T, ∀ a,
    HasDerivWithinAt (fun r => displacement r a) (velocity t a) (Icc 0 T) t
  velocity_divergence : ∀ t ∈ Icc 0 T, ∀ a, divergence (velocity t) a = 0
  mean_velocity : ∀ t ∈ Icc 0 T, ∀ a s,
    output.B.val.val.val (t,a,s) = d.deformation (t, toUnitTorus a) (velocity t a)
  pressure_normalized : ∀ t ∈ Icc 0 T, (∫ a in centeredCell, output.q.val.val.val (t,a,0)) = 0
  reflection : d.Even → (∀ t ∈ Icc 0 T, Function.Odd (fun a => S.val.val.val (t,a,0))) →
    ∀ t ∈ Icc 0 T, ∀ a s, output.B.val.val.val (t,-a,-s) = -output.B.val.val.val (t,a,s) ∧
      output.q.val.val.val (t,-a,-s) = output.q.val.val.val (t,a,s)
  rawVelocity : Velocity
  rawMean : Velocity
  rawVelocity_smooth : ContDiffOn ℝ ∞ (Function.uncurry rawVelocity) J
  rawMean_smooth : ContDiffOn ℝ ∞ (Function.uncurry rawMean) J
  rawMean_periodic : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (rawMean t)
  rawMean_value : ∀ t ∈ Icc 0 T, ∀ a,
    rawMean t a = d.deformation (t, toUnitTorus a) (rawVelocity t a)
  meanSelection :
    (∀ t ∈ Icc 0 T, ∀ a, output.B.val.val.val (t,a,0) = rawMean t a) ∨
    (∀ t ∈ Icc 0 T, ∀ a, output.B.val.val.val (t,a,0) = endpointTimeParityPart (-1) rawMean t a)
  recovery : EndpointPhysicalMeanRecovery hT d.inverse_bound d.strain_bound d.deformation d.strain
    (fun t a => S.val.val.val (t,a,0)) rawVelocity
  labelNorm_le_raw : ∀ ℓ : ℝ, 0 ≤ ℓ → ∀ n : ℕ,
    hierarchyFiniteWordNorm False (hierarchyLabelDirection ℓ) n
      (fun (t : Icc (0 : ℝ) T) a => output.B.val.val.val (t,a,0)) ≤
    hierarchyFiniteWordNorm False (hierarchyLabelDirection ℓ) n
      (fun (t : Icc (0 : ℝ) T) => rawMean t)

set_option maxHeartbeats 3000000 in
/-- Solve the mean equation for the actual phase average on the label torus. For `0 < T ≤ 1`,
every record `d` of mean coefficients and every source `S` that equals its phase average, a
record `MeanResult` exists. This is the existence part of Theorem 4.2 of the paper for the mean
equation (5.11), and `solveMean` chooses its result. The proof applies
`exists_endpointPhysicalForcedMean_withRecovery` to the force `S (t, a, 0)`. If the coefficients
are even and the force is odd in the label, it replaces the solution by its parity part
(`endpointPhysicalMean_reflectionSelection`), which is again a solution with label norms that are
not larger. -/
theorem exists_meanResult (hT : 0 < T) (hT₁ : T ≤ 1) (G M : MP) (κ : VP)
    (d : MeanCoefficients G M) (S : VP)
    (hS : (twistedHierarchyOperators hT G M κ).average S = S) :
    Nonempty (MeanResult hT G M κ S d) := by
  let force (t : ℝ) (a : Vec3) := S.val.val.val (t,a,0)
  obtain ⟨hforce, hforcePer, hSval⟩ := meanSource_properties hT G M κ S hS
  obtain ⟨v, Z, B, q, hv, hZ, hB, hq, hper, hZ0, hZT, hEq, ⟨rec⟩⟩ :=
    exists_endpointPhysicalForcedMean_withRecovery hT hT₁ d.inverse_bound_ge_one d.strain_bound_nonneg
      d.deformation d.inverse d.strain d.strain_time force d.deformation_smooth d.strain_smooth
      hforce hforcePer d.deformation_equation d.strain_equation d.strain_time_continuous
      d.inverse_left d.inverse_right d.norm_inverse_le d.norm_strain_le d.coercivity
  have package (v' Z' B' : Velocity) (q' : Pressure)
      (hv' : ContDiffOn ℝ ∞ (Function.uncurry v') J) (hZ' : ContDiffOn ℝ ∞ (Function.uncurry Z') J)
      (hB' : ContDiffOn ℝ ∞ (Function.uncurry B') J) (hq' : ContDiffOn ℝ ∞ (Function.uncurry q') J)
      (hper' : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (v' t) ∧ SpatiallyPeriodic (Z' t) ∧
        SpatiallyPeriodic (B' t) ∧ SpatiallyPeriodic (q' t) ∧ (∫ x in centeredCell, q' t x) = 0)
      (hZ0' : Z' 0 = 0) (hZT' : Z' T = 0)
      (hEq' : ∀ t ∈ Icc 0 T, ∀ x,
        B' t x = d.deformation (t,toUnitTorus x) (v' t x) ∧
        HasDerivWithinAt (fun r => Z' r x) (v' t x) (Icc 0 T) t ∧
        divergence (v' t) x = 0 ∧
        derivWithin (fun r => B' r x) (Icc 0 T) t + d.strain (t,toUnitTorus x) (B' t x) +
          (d.inverse (t,toUnitTorus x)).adjoint (gradient (q' t) x) = force t x)
      (hpar : d.Even → (∀ t ∈ Icc 0 T, Function.Odd (force t)) → ∀ t ∈ Icc 0 T,
        Function.Odd (B' t) ∧ Function.Even (q' t))
      (selected : B' = B ∨ B' = endpointTimeParityPart (-1) B)
      (hNorm : ∀ ℓ : ℝ, 0 ≤ ℓ → ∀ n : ℕ,
        hierarchyFiniteWordNorm False (hierarchyLabelDirection ℓ) n
          (fun (t : Icc (0 : ℝ) T) => B' t) ≤
        hierarchyFiniteWordNorm False (hierarchyLabelDirection ℓ) n
          (fun (t : Icc (0 : ℝ) T) => B t)) : Nonempty (MeanResult hT G M κ S d) := by
    obtain ⟨out, hm, hval⟩ := exists_meanOutput_of_solution hT G M κ S B' q' hB' hq'
      (fun t ht => (hper' t ht).2.2.1) (fun t ht => (hper' t ht).2.2.2.1) (by
        intro t a s ht
        rw [d.strain_value (t,a,s) ⟨ht, mem_univ _⟩, d.inverse_value (t,a,s) ⟨ht, mem_univ _⟩,
          hSval t ht a s]
        exact (hEq' t ht a).2.2.2)
    refine ⟨⟨out, hm, v', Z', hv', hZ', fun t ht => (hper' t ht).1, fun t ht => (hper' t ht).2.1,
      hZ0', hZT', fun t ht a => (hEq' t ht a).2.1, fun t ht a => (hEq' t ht a).2.2.1,
      fun t ht a s => (hval t ht a s).1.trans (hEq' t ht a).1, ?_, ?_,
      v, B, hv, hB, (fun t ht => (hper t ht).2.2.1), (fun t ht a => (hEq t ht a).1), ?_, rec, ?_⟩⟩
    · intro t ht
      simpa only [(hval t ht _ 0).2] using (hper' t ht).2.2.2.2
    · intro he ho t ht a s
      obtain ⟨hBo, hqe⟩ := hpar he ho t ht
      simpa only [(hval t ht (-a) (-s)).1, (hval t ht (-a) (-s)).2, (hval t ht a s).1,
        (hval t ht a s).2] using And.intro (hBo a) (hqe a)
    · rcases selected with selected | selected
      · exact Or.inl (fun t ht a => (hval t ht a 0).1.trans (congrFun (congrFun selected t) a))
      · exact Or.inr (fun t ht a => (hval t ht a 0).1.trans (congrFun (congrFun selected t) a))
    · intro ℓ hℓ n
      have hSlice : (fun (t : Icc (0 : ℝ) T) a => out.B.val.val.val (t,a,0)) =
          (fun (t : Icc (0 : ℝ) T) => B' t) :=
        funext fun t => funext fun a => (hval t t.property a 0).1
      rw [hSlice]
      exact hNorm ℓ hℓ n
  classical
  by_cases h : d.Even ∧ (∀ t ∈ Icc 0 T, Function.Odd (force t))
  · obtain ⟨hv', hZ', hB', hq', hp', hZ0', hZT', hEq', hpar⟩ :=
      endpointPhysicalMean_reflectionSelection hT
        (fun t a => d.deformation (t,toUnitTorus a)) (fun t a => d.inverse (t,toUnitTorus a))
        (fun t a => d.strain (t,toUnitTorus a)) force v Z B q h.1.1 h.1.2.1 h.1.2.2 h.2
        hv hZ hB hq hper hZ0 hZT hEq
    refine package _ _ _ _ hv' hZ' hB' hq' hp' hZ0' hZT' hEq'
      (fun _ _ t _ => ⟨(hpar t).2.2.1, (hpar t).2.2.2⟩)
      (Or.inr rfl)
      ?_
    intro ℓ hℓ n
    exact hierarchyFiniteLabelNorm_endpointParityPart_le
      (f := fun (t : Icc (0 : ℝ) T) => B t)
      (fun t => contDiffOn_univ.mp (hB.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun x _ => ⟨t.property, mem_univ x⟩)))
      False ℓ n (sign := -1) (by norm_num)
      (fun w _ => (bddAbove_endpointLabelWord_of_smooth_periodic hT hℓ hB
        (fun t ht => (hper t ht).2.2.1) w).1)
  · exact package v Z B q hv hZ hB hq hper hZ0 hZT hEq (fun he ho => (h ⟨he,ho⟩).elim)
      (Or.inl rfl)
      (fun _ _ _ => le_rfl)

/-- The physical mean solve selected at a finite correction level: for a source `S` that equals
its phase average, a result `MeanResult` chosen from `exists_meanResult`. Every mean `B_p` and
mean pressure `q̄_p` of the expansion over a parent is the output of this solve
(`physicalSolvers`). -/
def solveMean (hT : 0 < T) (hT₁ : T ≤ 1) (G M : MP) (κ : VP) (d : MeanCoefficients G M)
    (S : VP) (hS : (twistedHierarchyOperators hT G M κ).average S = S) :
    MeanResult hT G M κ S d := Classical.choice (exists_meanResult hT hT₁ G M κ d S hS)

set_option maxHeartbeats 2300000 in
/-- The physical mean selected by the hierarchy has the uniform label norm
estimate after the optional odd projection.

Statement: for every table `R` of nonnegative constants there are exponents `p`, `s₀` and
constants `C n ≥ 0` with the following property. Let `U` be a smooth periodic velocity with flow
`X` on `[0, T]`, `0 < T ≤ 1`, and let `D ≥ 2` bound the derivative of the flow and of its inverse,
with `‖Dᵏ U‖ ≤ R n * D ^ k` for `1 ≤ k ≤ n`. Let `d` be a record of mean coefficients whose
deformation and strain are those of this flow and whose bounds are at most `D`. Then for every
source `S` that equals its phase average, every `s ≥ s₀` and every `n`, the mean `B` of
`solveMean` satisfies `‖B‖_[n] ≤ C n * D ^ (p + 2 + 2 * s) * ‖S‖_[n+1]`, in the label norm
`hierarchyFiniteWordNorm False (hierarchyLabelDirection ℓ)` with `ℓ = (D ^ s)⁻¹`.

This is (5.12) of Proposition 5.2 of the paper for the selected mean;
`exists_physicalSolvers_meanSeminormBound` restates it in the norm of the expansion. The proof
bounds `B` by the solution before the odd part is taken (field `labelNorm_le_raw`) and applies
`exists_endpointPhysicalRecoveredMean_parentBound` to the record of the endpoint solve. -/
theorem exists_solveMean_labelNormBound (R : ℕ → ℝ) (hR : ∀ n, 0 ≤ R n) :
    ∃ (p s₀ : ℕ) (C : ℕ → ℝ), (∀ n, 0 ≤ C n) ∧
      ∀ {T D : ℝ} {κ₀ : Vec3} {U : Velocity} {X : ℝ → Velocity}
        (hT : 0 < T) (hT₁ : T ≤ 1), 2 ≤ D →
      IsLabelFlowOn U X (Icc 0 T) →
      ContDiffOn ℝ ∞ (Function.uncurry U) (Icc 0 T ×ˢ (univ : Set Vec3)) →
      (∀ t ∈ Icc 0 T, SpatiallyPeriodic (U t)) →
      (∀ t ∈ Icc 0 T, ∀ a, ‖fderiv ℝ (X 0 t) a‖ ≤ D) →
      (∀ t ∈ Icc 0 T, ∀ a, ‖fderiv ℝ (X t 0) (X 0 t a)‖ ≤ D) →
      (∀ n k : ℕ, 1 ≤ k → k ≤ n → ∀ t ∈ Icc 0 T, ∀ x,
        ‖iteratedFDeriv ℝ k (U t) x‖ ≤ R n * D ^ k) →
      ∀ (G M : HierarchyTwistedProfile T κ₀ (Vec3 →L[ℝ] Vec3))
        (κ : HierarchyTwistedProfile T κ₀ Vec3) (d : MeanCoefficients G M),
      d.inverse_bound ≤ D → d.strain_bound ≤ D →
      (∀ t ∈ Icc 0 T, ∀ a, d.deformation (t, toUnitTorus a) = fderiv ℝ (X 0 t) a) →
      (∀ t ∈ Icc 0 T, ∀ a, d.strain (t, toUnitTorus a) = fderiv ℝ (U t) (X 0 t a)) →
      ∀ (S : HierarchyTwistedProfile T κ₀ Vec3)
        (hS : (twistedHierarchyOperators hT G M κ).average S = S),
      ∀ s : ℕ, s₀ ≤ s → ∀ n : ℕ,
        let ℓ := (D ^ s)⁻¹
        hierarchyFiniteWordNorm False (hierarchyLabelDirection ℓ) n
          (fun (t : Icc (0 : ℝ) T) a => (solveMean hT hT₁ G M κ d S hS).output.B.val.val.val (t,a,0)) ≤
          C n * D ^ (p + 2 + 2 * s) *
            hierarchyFiniteWordNorm False (hierarchyLabelDirection ℓ) (n + 1)
              (fun (t : Icc (0 : ℝ) T) a => S.val.val.val (t,a,0)) := by
  obtain ⟨p, s₀, C, hC, hEstimate⟩ := exists_endpointPhysicalRecoveredMean_parentBound R hR
  refine ⟨p, s₀, C, hC, ?_⟩
  intro T D κ₀ U X hT hT₁ hD hX hU hUper hF₀ hG₀ hUjets G M κ d hD₀ hLD hF hM S hS s hs n
  let out := solveMean hT hT₁ G M κ d S hS
  let force (t : ℝ) (a : Vec3) := S.val.val.val (t,a,0)
  have hForce := meanSource_properties hT G M κ S hS
  have hD₀pos : 0 < d.inverse_bound := zero_lt_one.trans_le d.inverse_bound_ge_one
  have hℓ : 0 ≤ (D ^ s)⁻¹ := inv_nonneg.mpr (pow_nonneg (by linarith only [hD]) s)
  exact (out.labelNorm_le_raw _ hℓ n).trans
    (hEstimate hT hT₁ hD d.strain_bound_nonneg hLD hX hU hUper hF₀ hG₀ hUjets
      d.deformation d.strain force out.rawVelocity out.rawMean d.deformation_smooth d.strain_smooth
      hF hM hForce.1 hForce.2.1 out.rawVelocity_smooth out.rawMean_value
      (out.recovery.weakenInverseBound hD₀pos hD₀ d.strain_bound_nonneg) s hs n)

/-- Concrete solvers for the finite expansion over one parent: the record
`FiniteHierarchySolvers` for the operators `twistedHierarchyOperators hT G M κ`, made of the
mean solve `solveMean` with the coefficients `mean`, the transverse solve `solveTransverse` with
the coefficients `osc`, and the curl completion of the same coefficients. The three laws of the
record hold for these operators: the phase average is idempotent, the advection of a phase by a
mean has average zero, and the completion of a profile of average zero has average zero. The
profiles of the expansion over a parent (`PhysicalApproximationData.profiles`) are built from
this record by `FiniteHierarchySolvers.construct`. -/
def physicalSolvers (hT : 0 < T) (hT₁ : T ≤ 1) (G M : MP) (κ : VP)
    (mean : MeanCoefficients G M) (osc : TransverseCoefficients M κ) :
    FiniteHierarchySolvers (twistedHierarchyOperators hT G M κ) where
  average_idempotent := average_idempotent hT G M κ
  average_meanPhaseAdv := fun B hB Y => average_meanPhaseAdv hT G M κ B Y osc.covector_independent hB
  solveMean := fun S hS =>
    let meanResult := solveMean hT hT₁ G M κ mean S hS
    ⟨meanResult.output, meanResult.momentum⟩
  solveTransverse := fun S hS =>
    let oscResult := solveTransverse hT G M κ osc S hS
    ⟨oscResult.output, oscResult.momentum⟩
  complete := complete hT G κ osc.covector_independent osc.covector_ne_zero
  average_complete := fun V _ =>
    average_complete hT G M κ mean.inverse_independent osc.covector_independent osc.covector_ne_zero V

end

end TorusEuler.HierarchyTwistedProfile
