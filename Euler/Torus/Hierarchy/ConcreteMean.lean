/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyConcreteMean.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.ConcreteTransverse

/-!
# The mean equation on smooth profiles

A smooth solution `B(t, a)`, `q(t, a)` of the mean equation `∂ₜB + M B + Gᵀ ∇_a q = F` becomes a
mean of the expansion once it is extended to profiles that are constant in the phase.
`TorusEuler.HierarchySmoothProfile.exists_hierarchyConcreteMeanOutput` gives a mean output `o` of
the concrete operators with `(∂ₜ + M) o.B + d o.q = F`, `o.B = B` and `o.q = q` at every phase.
`TorusEuler.HierarchyPeriodicProfile.exists_periodicHierarchyMeanOutput` in
`Euler.Torus.Hierarchy.PeriodicSolves` puts this output into the profiles of period one.

## Motivation

How does a smooth solution of the mean equation enter the expansion? The mean equation (5.11) of
the paper (Section 5.3), `Bₜ + M B + d q̄ = f̄`, is solved by the endpoint inverse of Theorem 4.2
for fields `B(t, a)` and `q̄(t, a)` of time and label. The algebra of the expansion works with
profiles of time, label and phase and with the operators of the hierarchy. This module reads a
smooth solution of the mean equation as an output of the concrete hierarchy: a pair of profiles
that do not depend on the phase, with the three properties of a mean that the residual identity of
Proposition 5.4 uses. The means are the corrections that remove the phase average of the error
and the residual of the parent at each step of the construction of Theorem 1.1.

## The idea

Extend `B` and `q̄` to profiles that are constant in the phase. Such a profile equals its phase
average. Its phase derivative is zero, so it is not changed by the advection of the phase, and
the pressure has no phase gradient. The operator `∂ₜ + M` acts on it by the time derivative at a
fixed label. The label gradient `d q̄` is the transpose of the coframe applied to the ordinary
gradient in the label. With these two formulas the equation for the fields is the equation for
the profiles.

## Main results

* **lemma** `TorusEuler.HierarchySmoothProfile.exists_hierarchyConcreteMeanOutput`: for all smooth
  coefficient profiles `G`, `M`, `κ`, every source profile `F` and all fields `B(t, a)`, `q(t, a)`
  that are smooth on `[0, T] × ℝ³` and satisfy `∂ₜB + M B + Gᵀ ∇_a q = F` at every time of
  `[0, T]`, every label and every phase, there is a mean output `o` of the concrete operators
  with `(∂ₜ + M) o.B + d o.q = F`, `o.B(t, a, s) = B(t, a)` and `o.q(t, a, s) = q(t, a)`.
* **lemma** `TorusEuler.HierarchySmoothProfile.labelGradient_eq_adjoint_gradient`: for a scalar
  profile `q` and a coframe profile `G`, at a time of the slab, `d q = Gᵀ ∇_a q`.
* **lemma** `TorusEuler.HierarchySmoothProfile.profileLabelDerivative`: at a time of the slab, the
  derivative of a profile within the slab in a label direction is its derivative in the label at
  fixed time and phase.

## Relations

The operators are `TorusEuler.HierarchySmoothProfile.hierarchyConcreteOperators`
(`Euler.Torus.Hierarchy.ConcreteOperators`), the record of a mean output is
`TorusEuler.HierarchyMeanOutput` (`Euler.Torus.Hierarchy.FiniteHierarchyConstruction`), and the
derivatives along the time and phase lines come from `Euler.Torus.Hierarchy.ConcreteTransverse`.
`exists_hierarchyConcreteMeanOutput` is used by
`TorusEuler.HierarchyPeriodicProfile.exists_periodicHierarchyMeanOutput`
(`Euler.Torus.Hierarchy.PeriodicSolves`), which puts the output into the profiles of period one.
`labelGradient_eq_adjoint_gradient` is used in `Euler.Torus.Hierarchy.TwistedRelayBounds` and
`Euler.Torus.Paper.HierarchyUnswitchedRelay`, and `profileLabelDerivative` in
`Euler.Torus.Hierarchy.TwistedCompletion`.

## What stays open

The solution `(B, q̄)` of the mean equation is an input. It comes from the endpoint inverse of
Theorem 4.2 (`Euler.Torus.Endpoint.PhysicalMeanSolve`). The condition `d·B = 0` and the two end
conditions of (5.11) are not part of the statement here, and no estimate is proved.
-/

@[expose] public section

open ContinuousLinearMap Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler

noncomputable section

namespace HierarchySmoothProfile

variable {T : ℝ}

local notation "VP" => HierarchySmoothProfile T Vec3
local notation "SP" => HierarchySmoothProfile T ℝ
local notation "VPmap" => HierarchySmoothProfile T (Vec3 →L[ℝ] Vec3)
local notation "J" => hierarchyProfileSlab T

/-- The derivative on the spatial label line is the label component of
the actual joint derivative.

Statement: for a smooth profile `f`, a time `t` of `[0, T]`, a label `a`, a phase `s` and a
direction `d`, the derivative of `f` within the slab at `(t, a, s)` in the direction `(0, d, 0)`
is the derivative at `a` of `y ↦ f(t, y, s)` in the direction `d`. The operators of the hierarchy
are defined by derivatives within the slab; this lemma turns them into ordinary label
derivatives. The proof composes with the inclusion of the label line into the slab. -/
theorem profileLabelDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : HierarchySmoothProfile T E) {t : ℝ} (ht : t ∈ Icc 0 T) (a d : Vec3) (s : ℝ) :
    fderivWithin ℝ f.val J (t, a, s) (0, d, 0) =
      fderiv ℝ (fun y => f.val (t, y, s)) a d := by
  let i : Vec3 →L[ℝ] HierarchyProfilePoint :=
    (inr ℝ ℝ (Vec3 × ℝ)).comp (inl ℝ Vec3 ℝ)
  have hx : (t, a, s) ∈ J := ⟨ht, mem_univ _⟩
  have hf := ((smooth f).differentiableOn (by simp) _ hx).hasFDerivWithinAt
  have hi : HasFDerivAt (fun y : Vec3 => (t, y, s)) i a := by
    have ht' : HasFDerivAt (fun _ : Vec3 => t) (0 : Vec3 →L[ℝ] ℝ) a := hasFDerivAt_const _ _
    have hs' : HasFDerivAt (fun _ : Vec3 => s) (0 : Vec3 →L[ℝ] ℝ) a := hasFDerivAt_const _ _
    have h := ht'.prodMk ((hasFDerivAt_id (𝕜 := ℝ) a).prodMk hs')
    refine h.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro y
    simp [i]
  have hInside (y : Vec3) : (t, y, s) ∈ J := ⟨ht, mem_univ _⟩
  have h := hf.comp_hasFDerivAt a hi (Filter.Eventually.of_forall hInside)
  exact (congrArg (fun B : Vec3 →L[ℝ] E => B d) h.fderiv).symm

/-- At a time of the slab and a label where a profile is constant in the phase, its derivative
within the slab in every phase direction is zero. -/
theorem phaseDerivative_zero_of_independent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : HierarchySmoothProfile T E) {t : ℝ} (ht : t ∈ Icc 0 T) (a : Vec3) (s : ℝ)
    (h : ∀ r : ℝ, f.val (t, a, r) = f.val (t, a, s)) (c : ℝ) :
    fderivWithin ℝ f.val J (t, a, s) (0, 0, c) = 0 := by
  have hc := (hasDerivAt_profilePhase f ht a s).deriv
  rw [show (fun r => f.val (t, a, r)) = (fun _ : ℝ => f.val (t, a, s)) from funext h,
    (hasDerivAt_const (c := f.val (t, a, s)) s).deriv] at hc
  have hc' : ((0, 0, c) : HierarchyProfilePoint) = c • ((0, 0, 1) : HierarchyProfilePoint) := by simp
  rw [hc', map_smul, ← hc, smul_zero]

/-- The coframe label gradient of a scalar profile is the coframe transpose
applied to its ordinary label gradient.

Statement: for a scalar profile `q`, a coframe profile `G` and a point `(t, a, s)` with
`t ∈ [0, T]`, the label gradient of the hierarchy, `(d q)(t, a, s)`, equals
`G(t, a, s)ᵀ ∇_a q(t, ·, s)(a)`. With `G = (D_a X)⁻¹` this is the formula `d = (D_a X)⁻ᵀ ∇_a` of
Section 3.1. It is used to read the pressure term of the mean equation and of the relay
estimates. The proof computes the three components with `profileLabelDerivative`. -/
theorem labelGradient_eq_adjoint_gradient (hT : 0 < T) (G : VPmap) (q : SP)
    {t : ℝ} (ht : t ∈ Icc 0 T) (a : Vec3) (s : ℝ) :
    (labelGradient hT G q).val (t, a, s) =
      (G.val (t, a, s)).adjoint (gradient (fun y => q.val (t, y, s)) a) := by
  have hx : (t, a, s) ∈ J := ⟨ht, mem_univ _⟩
  rw [labelGradient_apply hT G q hx]
  have hdiff : DifferentiableAt ℝ (fun y => q.val (t, y, s)) a := by
    have hsl : ContDiff ℝ ∞ (fun y => q.val (t, y, s)) := by
      have hEmbed : ContDiffOn ℝ ∞ (fun y : Vec3 => (t, y, s)) (univ : Set Vec3) :=
        contDiffOn_const.prodMk (contDiffOn_id.prodMk contDiffOn_const)
      have h := (smooth q).comp hEmbed (fun _ _ => ⟨ht, mem_univ _⟩)
      exact contDiffOn_univ.mp h
    exact hsl.differentiable (by simp) a
  have hcoord (i : Fin 3) :
      fderivWithin ℝ q.val J (t, a, s) (0, G.val (t, a, s) (EuclideanSpace.single i 1), 0) =
        ((G.val (t, a, s)).adjoint (gradient (fun y => q.val (t, y, s)) a)) i := by
    rw [profileLabelDerivative q ht a _ s, hdiff.hasGradientAt.hasFDerivAt.fderiv]
    change ⟪gradient (fun y => q.val (t, y, s)) a, G.val (t, a, s) (EuclideanSpace.single i 1)⟫_ℝ = _
    rw [← ContinuousLinearMap.adjoint_inner_left, real_inner_comm, EuclideanSpace.inner_single_left]
    simp
  change (∑ i : Fin 3, fderivWithin ℝ q.val J (t, a, s)
    (0, G.val (t, a, s) (EuclideanSpace.single i 1), 0) • EuclideanSpace.single i 1) = _
  simp only [hcoord]
  apply PiLp.ext
  intro i
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, EuclideanSpace.single, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj.symm]
  · simp

set_option maxHeartbeats 1200000 in
/-- The phase-independent smooth solution of the actual mean equation gives
the corresponding output of the concrete hierarchy.

Statement: let `G`, `M`, `κ` and `F` be smooth profiles on the slab and let `B(t, a)`, `q(t, a)` be
smooth on `[0, T] × ℝ³` with `∂ₜB(t, a) + M(t, a, s) B(t, a) + G(t, a, s)ᵀ ∇_a q(t, a) = F(t, a, s)`
for all `t ∈ [0, T]`, `a` and `s`, the time derivative taken within `[0, T]`. Then there is a mean
output `o` of the concrete operators with `(∂ₜ + M) o.B + d o.q = F` and with `o.B = B`, `o.q = q`
at every phase. As a mean output, `o.B` equals its phase average, is not changed by the advection
of the phase, and `o.q` has no phase gradient.

This is how a solution of the mean equation (5.11) becomes the mean `B_p` and the pressure `q̄_p`
of a level of the expansion. The proof extends `B` and `q` constantly in the phase and checks the
three properties and the equation pointwise. -/
theorem exists_hierarchyConcreteMeanOutput (hT : 0 < T) (G M : VPmap) (κ F : VP)
    (B : ℝ → Vec3 → Vec3) (q : ℝ → Vec3 → ℝ)
    (hB : ContDiffOn ℝ ∞ (Function.uncurry B) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hq : ContDiffOn ℝ ∞ (Function.uncurry q) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (heq : ∀ (t : ℝ) (a : Vec3) (s : ℝ), t ∈ Icc 0 T →
      derivWithin (fun r => B r a) (Icc 0 T) t + M.val (t, a, s) (B t a) +
          (G.val (t, a, s)).adjoint (gradient (q t) a) = F.val (t, a, s)) :
    let A := hierarchyConcreteOperators hT G M κ
    ∃ o : HierarchyMeanOutput A, A.material o.B + A.labelGrad o.q = F ∧
      (∀ (t : ℝ) (a : Vec3) (s : ℝ), t ∈ Icc 0 T →
        o.B.val (t, a, s) = B t a ∧ o.q.val (t, a, s) = q t a) := by
  intro A
  have hproj : ContDiffOn ℝ ∞ (fun z : HierarchyProfilePoint => (z.1, z.2.1)) J :=
    contDiffOn_fst.prodMk contDiffOn_snd.fst
  have hmaps : MapsTo (fun z : HierarchyProfilePoint => (z.1, z.2.1)) J
      (Icc 0 T ×ˢ (univ : Set Vec3)) := fun z hz => ⟨hz.1, mem_univ z.2.1⟩
  -- the profiles: `B` and `q` extended constantly in the phase
  let Bp := ofSmooth _ (hB.comp hproj hmaps)
  let qp := ofSmooth _ (hq.comp hproj hmaps)
  have hBp (t : ℝ) (a : Vec3) (s : ℝ) (ht : t ∈ Icc 0 T) : Bp.val (t, a, s) = B t a :=
    ofSmooth_apply (hB.comp hproj hmaps) ⟨ht, mem_univ _⟩
  have hqp (t : ℝ) (a : Vec3) (s : ℝ) (ht : t ∈ Icc 0 T) : qp.val (t, a, s) = q t a :=
    ofSmooth_apply (hq.comp hproj hmaps) ⟨ht, mem_univ _⟩
  -- the three properties of a mean: fixed by the average, no phase advection, no phase gradient
  have hMean : A.average Bp = Bp :=
    profilePhaseAverage_eq_self_of_independent hT Bp
      (fun x hx s => (hBp x.1 x.2.1 s hx.1).trans (hBp x.1 x.2.1 x.2.2 hx.1).symm)
  have hPhase (u : VP) : A.phaseAdv u Bp = 0 := by
    apply ext
    rintro ⟨t, a, s⟩ hx
    change (advect hT (phaseDirections κ) u Bp).val (t, a, s) = 0
    rw [advect_apply hT _ u Bp hx, phaseDirections_apply κ u hx]
    exact phaseDerivative_zero_of_independent Bp hx.1 a s
      (fun r => (hBp t a r hx.1).trans (hBp t a s hx.1).symm) _
  have hGrad : A.phaseGrad qp = 0 := by
    apply ext
    rintro ⟨t, a, s⟩ hx
    change (phaseGradient hT κ qp).val (t, a, s) = 0
    rw [phaseGradient_apply hT κ qp hx, phaseDerivative_zero_of_independent qp hx.1 a s
      (fun r => (hqp t a r hx.1).trans (hqp t a s hx.1).symm), zero_smul]
  refine ⟨⟨Bp, qp, hMean, hPhase, hGrad⟩, ?_, fun t a s ht => ⟨hBp t a s ht, hqp t a s ht⟩⟩
  -- the equation, pointwise: time derivative at fixed label, and `d q = Gᵀ ∇_a q`
  apply ext
  rintro ⟨t, a, s⟩ hx
  have ht := hx.1
  have hDer := (hasDerivWithinAt_profileTime Bp ht a s).congr
    (fun r hr => (hBp r a s hr).symm) (hBp t a s ht).symm
  have hLabel : (fun y => qp.val (t, y, s)) = q t := funext (fun y => hqp t y s ht)
  change (A.material Bp).val (t, a, s) + (labelGradient hT G qp).val (t, a, s) = F.val (t, a, s)
  rw [hierarchyConcreteOperators_material_apply hT G M κ Bp hx,
    labelGradient_eq_adjoint_gradient hT G qp ht a s, hBp t a s ht, hLabel,
    ← hDer.derivWithin (uniqueDiffOn_Icc hT t ht)]
  exact heq t a s ht

end HierarchySmoothProfile

end

end TorusEuler
