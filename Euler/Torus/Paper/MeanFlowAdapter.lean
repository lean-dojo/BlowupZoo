/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperMeanFlowAdapter.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Paper.PhysicalMeanStatements

/-!
# Theorem 4.2 for a parent given by its velocity and its flow

## Motivation

Does the endpoint inverse apply to a parent that is given by its velocity and its flow?
Theorem 4.2 of the paper (Subsection 4.3) is stated for a smooth divergence-free parent `u` on
`[0, T] × 𝕋³` with its flow `X`, under the one hypothesis `H# ≤ Id`. The library states the
endpoint inverse for a record of the coefficient fields `D_aX`, `(D_aX)⁻¹`, `M = (∇u)∘X` and `Mₜ`
on the torus of labels. This module closes the gap between the two forms: it builds the record
from a velocity and its flow, and it restates the smooth-force part of the theorem, equation
(4.12), in Eulerian variables. The mean corrections of every level of the expansion of Section 5
are obtained from this inverse.

## The idea

The flow of a periodic velocity commutes with the translations by the lattice, so the
deformation `D_aX`, its inverse and the gradient `M` along the flow are periodic in the label and
descend to the torus. The flow equation gives `∂ₜ D_aX = M D_aX`, and the two inverse identities
are the chain rule for `X` and its inverse. With the bounds for `(D_aX)⁻¹` and `∇u` and the
inequality `⟨H# w, w⟩ ≤ |w|²` for `H# = -(Mₜ + M²)`, these are the clauses of the record. The
endpoint inverse then gives, for a smooth force read in labels, a smooth label velocity `v` with
`div_a v = 0` whose displacement vanishes at both ends, the mean `B = D_aX v` and a label
pressure. Composing `B` and the pressure with the inverse flow gives Eulerian fields `b` and `q`.
The Piola identity turns `div_a v = 0` into `div b = 0`, and the time derivative at a fixed label
is the material derivative along `u`, so the label equation becomes
`∂ₜb + (u·∇)b + (b·∇)u + ∇q = f`.

## Main results

* **all** `TorusEuler.exists_paperMeanParent_of_flow`: for every smooth periodic velocity `U` on
  `[0, T]`, `T > 0`, with label flow `X`, with `|(D_aX)⁻¹| ≤ D`, `|∇U| ≤ L` and
  `⟨H# w, w⟩ ≤ |w|²` at every time and label, there is a record
  `TorusEuler.PaperMeanParent` with the constants `D` and `L` whose fields are `D_aX`,
  `(D_aX)⁻¹`, `M = (∇U)∘X` and `∂ₜM` at every label.
* **all** `TorusEuler.paper_mean_inverse_smooth_force_of_flow`: for every such `U` that is also
  divergence free, with `T ≤ 1`, `D ≥ 1`, `L ≥ 0`, and every smooth periodic force `f` on
  `[0, T]`, there are a smooth label solution of the mean equation with force `f∘X`, with
  displacement zero at `t = 0` and `t = T` and label pressure of mean zero over the cell, and
  the Eulerian fields `b = B∘X⁻¹`, `q = 𝗾∘X⁻¹` are smooth and periodic and satisfy `div b = 0`
  and `∂ₜb + (U·∇)b + (b·∇)U + ∇q = f` on `[0, T] × ℝ³`. This is (4.12).

## Relations

The record `TorusEuler.PaperMeanParent`, the label solution
`TorusEuler.PaperSmoothMeanSolution`, the label form of the theorem
`TorusEuler.paper_mean_inverse_smooth_force` and the passage to Eulerian variables
`TorusEuler.PaperSmoothMeanSolution.eulerian_equation` are in
`Euler.Torus.Paper.PhysicalMeanStatements`; the second theorem of this module is a corollary of
these and of the first. The facts about the flow are
`TorusEuler.IsLabelFlowOn.labelDerivative_evolves` and
`TorusEuler.IsLabelFlowOn.labelDerivative_inverse` (`Euler.Torus.Flow.LabelFlowGeometry`). The
operator `H#` is `TorusEuler.endpointHessian` (`Euler.Torus.Endpoint.Energy`). No other module
uses the two theorems: the authors' ledger lists them under Theorem 4.2 and Proposition 5.2,
and the main theorems obtain the coefficients of the endpoint inverse for the parent of a step
from `TorusEuler.HierarchyTwistedProfile.exists_parentGeometry_withBounds`
(`Euler.Torus.Hierarchy.ParentGeometry`).

## What stays open

The inequality `H# ≤ Id` is a hypothesis, in the form `⟨-(Mₜ + M²) w, w⟩ ≤ |w|²`. For a parent
with a pressure and a residual it follows from `D²p - ∇R ≤ Id` by (4.3), which is
`TorusEuler.endpointHessian_eq_pressureHessian_sub_residualGradient`
(`Euler.Torus.Endpoint.ResidualGradient`); the induction supplies that bound. The Hölder bound
of Theorem 4.2 and the uniqueness of the solution are not in this module; they are
`TorusEuler.paper_mean_inverse` and `TorusEuler.PaperSmoothMeanSolution.mean_eq_of_endpoints`.
The first theorem does not need the parent to be divergence free; the second uses it for
`div b = 0`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler

noncomputable section

local notation "A" => UnitAddTorus (Fin 3)
local notation "J(" T ")" => Icc (0 : ℝ) T
local notation "LiftSlab(" T ")" => Set.prod (J(T)) (univ : Set Vec3)

private def paperMeanDescend {E : Type*} (f : ℝ → Vec3 → E) : ℝ × A → E :=
  fun z => f z.1 (toUnitTorus_surjective z.2).choose

private theorem paperMeanDescend_apply {E : Type*} {f : ℝ → Vec3 → E}
    {t : ℝ} (hf : SpatiallyPeriodic (f t)) (a : Vec3) :
    paperMeanDescend f (t, toUnitTorus a) = f t a := by
  obtain ⟨n, hn⟩ := (toUnitTorus_eq_iff _ _).mp (toUnitTorus_surjective (toUnitTorus a)).choose_spec
  change f t (toUnitTorus_surjective (toUnitTorus a)).choose = _
  rw [hn, hf n a]

/-- The deformation, inverse deformation and velocity gradient of a smooth
periodic parent yield the coefficient object of Theorem 4.2.

Statement. Let `U` be smooth on `[0, T] × ℝ³`, `T > 0`, and periodic at each time, with label flow
`X`. Assume `|(D_aX)⁻¹| ≤ D` and `|∇U| ≤ L` on `[0, T]`, and `⟨H# w, w⟩ ≤ |w|²` for every vector `w`
at every time and label, where `H# = -(Mₜ + M²)`, `M(t, a) = ∇U(t, X(t, a))` and `Mₜ` is the time
derivative of `M` at a fixed label within `[0, T]`. Then there is a record `p` of the
coefficients of the parent on the torus of labels, with the constants `D` and `L`, such that at
every time of `[0, T]` and every label `a`: `p.F = D_aX`, `p.G = (D_aX)⁻¹`, `p.M = M` and
`p.Mt = Mₜ`.

Use. The paper states Theorem 4.2 for a velocity with its flow; the library states the endpoint
inverse for the record. This theorem gives the first form from the second.

Proof. The four fields are periodic in the label, because the flow commutes with the lattice
translations, so they descend to the torus. The flow equation `∂ₜ D_aX = M D_aX` and the two
inverse identities are those of the label flow; the bounds and the Hessian inequality are the
hypotheses. -/
theorem exists_paperMeanParent_of_flow {T D L : ℝ} {U : Velocity} {X : ℝ → Velocity}
    (hT : 0 < T) (hX : IsLabelFlowOn U X J(T))
    (hU : ContDiffOn ℝ ∞ (Function.uncurry U) LiftSlab(T))
    (hper : ∀ t ∈ J(T), SpatiallyPeriodic (U t))
    (hD : ∀ t ∈ J(T), ∀ a, ‖fderiv ℝ (X t 0) (X 0 t a)‖ ≤ D)
    (hL : ∀ t ∈ J(T), ∀ x, ‖fderiv ℝ (U t) x‖ ≤ L)
    (hsharp : ∀ t ∈ J(T), ∀ a w,
      ⟪endpointHessian (fderiv ℝ (U t) (X 0 t a))
        (derivWithin (fun r => fderiv ℝ (U r) (X 0 r a)) J(T) t) w, w⟫_ℝ ≤ ‖w‖ ^ 2) :
    ∃ p : PaperMeanParent T D L,
      ∀ t ∈ J(T), ∀ a,
        p.F (t, toUnitTorus a) = fderiv ℝ (X 0 t) a ∧
        p.G (t, toUnitTorus a) = fderiv ℝ (X t 0) (X 0 t a) ∧
        p.M (t, toUnitTorus a) = fderiv ℝ (U t) (X 0 t a) ∧
        p.Mt (t, toUnitTorus a) = derivWithin (fun r => fderiv ℝ (U r) (X 0 r a)) J(T) t := by
  -- the four coefficient fields as functions of the time and of a label in `ℝ³`
  let F (t : ℝ) (a : Vec3) := fderiv ℝ (X 0 t) a
  let G (t : ℝ) (a : Vec3) := fderiv ℝ (X t 0) (X 0 t a)
  let M (t : ℝ) (a : Vec3) := fderiv ℝ (U t) (X 0 t a)
  let Mt (t : ℝ) (a : Vec3) := derivWithin (fun r => M r a) J(T) t
  have h0 : (0 : ℝ) ∈ J(T) := ⟨le_rfl, hT.le⟩
  have hU₂ : ContDiffOn ℝ 2 (Function.uncurry U) LiftSlab(T) := hU.of_le (by simp)
  obtain ⟨K, hK⟩ := exists_lipschitzWith_of_contDiffOn_periodic hT (hU.of_le (by simp)) hper
  -- each of them is periodic in the label
  have hFper (t : ℝ) (ht : t ∈ J(T)) : SpatiallyPeriodic (F t) :=
    fderiv_lattice_equivariant (hX.add_latticeVector hK hper h0 ht)
  have hGper (t : ℝ) (ht : t ∈ J(T)) : SpatiallyPeriodic (G t) := by
    intro n a
    change fderiv ℝ (X t 0) (X 0 t (a + latticeVector n)) = G t a
    rw [hX.add_latticeVector hK hper h0 ht n a,
      fderiv_lattice_equivariant (hX.add_latticeVector hK hper ht h0) n (X 0 t a)]
  have hMper (t : ℝ) (ht : t ∈ J(T)) : SpatiallyPeriodic (M t) := by
    intro n a
    change fderiv ℝ (U t) (X 0 t (a + latticeVector n)) = M t a
    rw [hX.add_latticeVector hK hper h0 ht n a, fderiv_is_periodic (hper t ht) n (X 0 t a)]
  have hMtper (t : ℝ) (ht : t ∈ J(T)) : SpatiallyPeriodic (Mt t) := by
    intro n a
    exact derivWithin_congr (fun r hr => hMper r hr n a) (hMper t ht n a)
  -- the deformation and the gradient along the flow are smooth on the slab
  have hFsm : ContDiffOn ℝ ∞ (Function.uncurry F) LiftSlab(T) :=
    hX.contDiffOn_forwardLabelDerivative hT hU hper
  have hMsm : ContDiffOn ℝ ∞ (Function.uncurry M) LiftSlab(T) :=
    hX.contDiffOn_materialGradient hT hU hper
  have hMtime (a : Vec3) : ContDiffOn ℝ ∞ (fun r => M r a) J(T) :=
    hMsm.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hr => ⟨hr, mem_univ a⟩)
  -- so they descend to functions on the torus of labels with the same values
  have hFd (t : ℝ) (ht : t ∈ J(T)) (a : Vec3) :
      paperMeanDescend F (t, toUnitTorus a) = F t a := paperMeanDescend_apply (hFper t ht) a
  have hGd (t : ℝ) (ht : t ∈ J(T)) (a : Vec3) :
      paperMeanDescend G (t, toUnitTorus a) = G t a := paperMeanDescend_apply (hGper t ht) a
  have hMd (t : ℝ) (ht : t ∈ J(T)) (a : Vec3) :
      paperMeanDescend M (t, toUnitTorus a) = M t a := paperMeanDescend_apply (hMper t ht) a
  have hMtd (t : ℝ) (ht : t ∈ J(T)) (a : Vec3) :
      paperMeanDescend Mt (t, toUnitTorus a) = Mt t a := paperMeanDescend_apply (hMtper t ht) a
  -- the record: flow equation, time derivative of `M`, inverse identities, bounds, Hessian
  let p : PaperMeanParent T D L :=
    { F := paperMeanDescend F
      G := paperMeanDescend G
      M := paperMeanDescend M
      Mt := paperMeanDescend Mt
      deformation_smooth := hFsm.congr fun x hx => hFd x.1 hx.1 x.2
      gradient_smooth := hMsm.congr fun x hx => hMd x.1 hx.1 x.2
      deformation_ode := by
        intro b t ht
        obtain ⟨a, rfl⟩ := toUnitTorus_surjective b
        rw [hMd t ht a, hFd t ht a]
        exact ((hX.labelDerivative_evolves hT hU₂ hper h0 a).2 t ht).congr_of_mem
          (fun r hr => hFd r hr a) ht
      gradient_derivative := by
        intro b t ht
        obtain ⟨a, rfl⟩ := toUnitTorus_surjective b
        rw [hMtd t ht a]
        exact (((hMtime a).differentiableOn (by simp) t ht).hasDerivWithinAt).congr_of_mem
          (fun r hr => hMd r hr a) ht
      gradient_derivative_continuous := by
        intro b
        obtain ⟨a, rfl⟩ := toUnitTorus_surjective b
        exact ((hMtime a).continuousOn_derivWithin (uniqueDiffOn_Icc hT) (by simp)).congr
          (fun r hr => hMtd r hr a)
      left_inverse := by
        intro b t ht
        obtain ⟨a, rfl⟩ := toUnitTorus_surjective b
        rw [hGd t ht a, hFd t ht a]
        exact (hX.labelDerivative_inverse hT hU₂ hper h0 ht a).1
      right_inverse := by
        intro b t ht
        obtain ⟨a, rfl⟩ := toUnitTorus_surjective b
        rw [hGd t ht a, hFd t ht a]
        exact (hX.labelDerivative_inverse hT hU₂ hper h0 ht a).2
      inverse_bound := by
        intro b t ht
        obtain ⟨a, rfl⟩ := toUnitTorus_surjective b
        rw [hGd t ht a]
        exact hD t ht a
      gradient_bound := by
        intro b t ht
        obtain ⟨a, rfl⟩ := toUnitTorus_surjective b
        rw [hMd t ht a]
        exact hL t ht (X 0 t a)
      hessian_upper := by
        intro b t ht w
        obtain ⟨a, rfl⟩ := toUnitTorus_surjective b
        rw [hMd t ht a, hMtd t ht a]
        exact hsharp t ht a w }
  exact ⟨p, fun t ht a => ⟨hFd t ht a, hGd t ht a, hMd t ht a, hMtd t ht a⟩⟩


/-- The smooth-force part of Theorem 4.2 for an actual Eulerian parent and
Eulerian force. The label pressure is normalized and the reconstructed
Eulerian fields obey the equation on the closed slab.

Statement. Let `0 < T ≤ 1`, `D ≥ 1`, `L ≥ 0`. Let `U` be smooth on `[0, T] × ℝ³`, periodic and
divergence free at each time, with label flow `X`, with `|(D_aX)⁻¹| ≤ D`, `|∇U| ≤ L` and
`⟨H# w, w⟩ ≤ |w|²` for `H# = -(Mₜ + M²)`, `M = (∇U)∘X`. Let `f` be smooth on `[0, T] × ℝ³` and
periodic. Then there are a coefficient record `p` of the parent, with `p.F = D_aX` and `p.M = M`,
and a smooth label solution `s` of the mean equation with the force `f(t, X(t, a))`: a label
velocity `v` with `div_a v = 0`, a displacement with time derivative `v` that vanishes at `t = 0`
and at `t = T`, the mean `B = D_aX v`, and a pressure whose integral over the cell is zero at each
time. The fields `b(t, x) = B(t, X⁻¹(t, x))` and `q(t, x) = 𝗾(t, X⁻¹(t, x))` are smooth on
`[0, T] × ℝ³`, periodic, and satisfy `div b = 0` and
`∂ₜb + (U·∇)b + (b·∇)U + ∇q = f` at every point, where `∂ₜb + (U·∇)b` is the derivative of `b` in
`(t, x)` within the slab in the direction `(1, U)`. This is (4.12).

Use. This is the smooth part of Theorem 4.2 as the paper states it; no module of the library
uses it.

Proof. Build the record from the flow, apply the label form of the theorem to the force read in
labels, and pass to Eulerian variables; the label of the point `x` at time `t` is `X⁻¹(t, x)`, so
the force is recovered as `f(t, x)`. -/
theorem paper_mean_inverse_smooth_force_of_flow {T D L : ℝ} {U f : Velocity} {X : ℝ → Velocity}
    (hT : 0 < T) (hT₁ : T ≤ 1) (hD₁ : 1 ≤ D) (hL₀ : 0 ≤ L)
    (hX : IsLabelFlowOn U X J(T))
    (hU : ContDiffOn ℝ ∞ (Function.uncurry U) LiftSlab(T))
    (hper : ∀ t ∈ J(T), SpatiallyPeriodic (U t))
    (hdiv : ∀ t ∈ J(T), ∀ x, divergence (U t) x = 0)
    (hD : ∀ t ∈ J(T), ∀ a, ‖fderiv ℝ (X t 0) (X 0 t a)‖ ≤ D)
    (hL : ∀ t ∈ J(T), ∀ x, ‖fderiv ℝ (U t) x‖ ≤ L)
    (hsharp : ∀ t ∈ J(T), ∀ a w,
      ⟪endpointHessian (fderiv ℝ (U t) (X 0 t a))
        (derivWithin (fun r => fderiv ℝ (U r) (X 0 r a)) J(T) t) w, w⟫_ℝ ≤ ‖w‖ ^ 2)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) LiftSlab(T))
    (hfper : ∀ t ∈ J(T), SpatiallyPeriodic (f t)) :
    let force (t : ℝ) (a : Vec3) := f t (X 0 t a)
    ∃ (p : PaperMeanParent T D L) (s : PaperSmoothMeanSolution p force),
      (∀ t ∈ J(T), ∀ a, p.F (t, toUnitTorus a) = fderiv ℝ (X 0 t) a ∧
        p.M (t, toUnitTorus a) = fderiv ℝ (U t) (X 0 t a)) ∧
      (∀ t ∈ J(T), (∫ x in centeredCell, s.pressure t x) = 0) ∧
      let b (t : ℝ) (x : Vec3) := s.mean t (X t 0 x)
      let q (t : ℝ) (x : Vec3) := s.pressure t (X t 0 x)
      ContDiffOn ℝ ∞ (Function.uncurry b) LiftSlab(T) ∧
      ContDiffOn ℝ ∞ (Function.uncurry q) LiftSlab(T) ∧
      (∀ t ∈ J(T), SpatiallyPeriodic (b t) ∧ SpatiallyPeriodic (q t)) ∧
      ∀ t ∈ J(T), ∀ x, divergence (b t) x = 0 ∧
        fderivWithin ℝ (Function.uncurry b) LiftSlab(T) (t, x) (1, U t x) +
          fderiv ℝ (U t) x (b t x) + gradient (q t) x = f t x := by
  intro force
  have h0 : (0 : ℝ) ∈ J(T) := ⟨le_rfl, hT.le⟩
  obtain ⟨p, hp⟩ := exists_paperMeanParent_of_flow hT hX hU hper hD hL hsharp
  obtain ⟨K, hK⟩ := exists_lipschitzWith_of_contDiffOn_periodic hT (hU.of_le (by simp)) hper
  have hforce : ContDiffOn ℝ ∞ (Function.uncurry force) LiftSlab(T) := by
    exact hf.comp (contDiffOn_fst.prodMk (hX.contDiffOn_forwardLabelFlow hT hU hper))
      (fun z hz => ⟨hz.1, mem_univ _⟩)
  have hforceper (t : ℝ) (ht : t ∈ J(T)) : SpatiallyPeriodic (force t) := by
    intro n a
    change f t (X 0 t (a + latticeVector n)) = f t (X 0 t a)
    rw [hX.add_latticeVector hK hper h0 ht n a, hfper t ht n]
  obtain ⟨s, hs⟩ := paper_mean_inverse_smooth_force hT hT₁ hD₁ hL₀ p force hforce hforceper
  refine ⟨p, s, (fun t ht a => ⟨(hp t ht a).1, (hp t ht a).2.2.1⟩), hs, ?_⟩
  obtain ⟨hb, hq, hper', hsol⟩ := s.eulerian_equation hT hX hU hper hdiv
    (fun t ht a => (hp t ht a).1) (fun t ht a => (hp t ht a).2.2.1)
  refine ⟨hb, hq, hper', fun t ht x => ?_⟩
  simpa only [force, (hX.inverse hK h0 ht).2 x] using hsol t ht x

end

end TorusEuler
