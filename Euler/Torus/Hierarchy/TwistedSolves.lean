/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/HierarchyTwistedSolves.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.OscillatorySolveSymmetries
public import Euler.Torus.Hierarchy.PeriodicSolves
public import Euler.Torus.Hierarchy.TwistedProfiles

/-!
# The transverse solve and the mean output in the space of twisted profiles

The transverse equation `∂ₜV + M V + κ ∂ₛ𝗽 = f`, `κ·V = 0`, is solved here for twisted profiles.
`TorusEuler.HierarchyTwistedProfile.exists_transverseResult`: for coefficients `M`, `κ` without
phase, with `κ ≠ 0` at time zero and `∂ₜκ = -Mᵀκ`, every twisted source `F` with zero phase average
has a twisted solution `V`, `𝗽` with `V = 0` at time zero. Its record
`TorusEuler.HierarchyTwistedProfile.TransverseResult` also holds the pressure formula, the parity
under reflection and the vanishing where `F` vanishes. `Euler.Torus.Hierarchy.PhysicalSolvers`
builds the solvers over a parent from `TorusEuler.HierarchyTwistedProfile.solveTransverse` and
`TorusEuler.HierarchyTwistedProfile.exists_meanOutput_of_solution`.

## Motivation

At each level the expansion solves two linear problems: the transverse equation
`∂ₜV + M V + κ ∂ₛ𝗽 = f`, `κ·V = 0`, for the oscillation (equation (5.15), Section 5.4 of the
paper), and the mean equation `∂ₜB + M B + d q̄ = f̄` (equation (5.11), Section 5.3). Do their
solutions lie in the space of twisted profiles in which the expansion is computed, with the
properties that the recursion and the later estimates need? For the transverse equation the
paper records them after (5.17): the solution with `V(0) = 0` is smooth, perpendicular to `κ`,
vanishes where and while the source vanishes, and its pressure is the primitive in the phase
with mean zero of (5.16). This module proves these properties for twisted profiles, and it
brings a solution of the mean equation into the same space. The two solves produce the
correctors of each step of the proof of Theorem 1.1.

## The idea

The transverse equation is a linear ordinary differential equation at each label and phase. The
earlier modules solve it for all labels and phases at once, with joint smoothness in time,
label and phase, and with the symmetries of the source. If the source is invariant under the
twisted translations `(a, s) ↦ (a + n, s + k·n)` and the coefficients are periodic in the label,
then the translated solution solves the same equation with the same initial value, so the
solution is invariant by uniqueness. The same argument gives the sign under the reflection
`(a, s) ↦ (-a, -s)` and the vanishing where the source vanishes. The mean equation is solved on
the torus of labels by the endpoint problem; its solution has no phase and is periodic in the
label, so it is a twisted profile for every wave vector.

## Main results

* **definition** `TorusEuler.HierarchyTwistedProfile.TransverseCoefficients`: the strain `M` and
  the wave vector `κ` as smooth functions of time and label on `[0, T] × ℝ³` that give the
  values of two twisted profiles, with `κ ≠ 0` at time zero and `∂ₜκ = -Mᵀκ`.
* **definition** `TorusEuler.HierarchyTwistedProfile.TransverseResult`: a solution of the
  transverse equation with source `F` as twisted profiles, with the properties listed in the
  motivation, the formula for the pressure, the equation at each label and phase, the sign
  under reflection when `M` and `κ` are even and `F` is odd, and the vanishing on every region
  `t < τ` or `a ∉ S` on which `F` vanishes.
* **family** `TorusEuler.HierarchyTwistedProfile.exists_transverseResult`: for coefficient data
  as above and every twisted source `F` with zero phase average, such a solution exists.
* **definition** `TorusEuler.HierarchyTwistedProfile.solveTransverse`: one such solution, chosen
  for each source; it is the transverse solve of the solvers over a parent.
* **lemma** `TorusEuler.HierarchyTwistedProfile.exists_meanOutput_of_solution`: if `B(t, a)` and
  `q(t, a)` are smooth on `[0, T] × ℝ³`, periodic in the label, and satisfy
  `∂ₜB + M B + Gᵀ∇q = F` at every time, label and phase, then they define twisted profiles
  that solve the mean equation of the operators with source `F`.
* **lemma** `TorusEuler.HierarchyTwistedProfile.meanSource_properties`: a twisted source that
  equals its phase average is a smooth function of time and label, periodic in the label.

## Relations

The solution for all labels and phases with its symmetries is
`TorusEuler.exists_jointSmooth_oscillatoryPhaseSolve_withConditionalSymmetries`
(`Euler.Torus.Hierarchy.OscillatorySolveSymmetries`). Its passage to smooth profiles and to
profiles of period one is in `Euler.Torus.Hierarchy.ConcreteTransverse` and
`Euler.Torus.Hierarchy.PeriodicSolves`. The twisted space and its operators are in
`Euler.Torus.Hierarchy.TwistedProfiles`, and the records `TorusEuler.HierarchyTransverseOutput`
and `TorusEuler.HierarchyMeanOutput` are in `Euler.Torus.Hierarchy.FiniteHierarchyConstruction`.

`Euler.Torus.Hierarchy.PhysicalSolvers` builds the solvers over a parent from `solveTransverse`,
from `exists_meanOutput_of_solution` applied to the endpoint solution, and from the divergence
correction of `Euler.Torus.Hierarchy.TwistedCompletion`. The fields of `TransverseResult` are
used for the support of the correctors (`Euler.Torus.Hierarchy.PhysicalSupport`), for their
weighted bound (`TorusEuler.HierarchyTwistedProfile.TransverseResult.norm_bound` in
`Euler.Torus.Hierarchy.TransverseNorms`), for the symmetry
(`Euler.Torus.Hierarchy.ParityPropagation`), and in the folder `Terminal` for the time
derivatives of the oscillations.

## What stays open

No estimate is proved here. The solution `solveTransverse` is chosen among the solutions with
the listed properties; that there is only one is not stated in this module, and the later
modules use the listed properties only. The mean equation is not solved here: a solution on the
torus of labels is an input, supplied by the endpoint problem of the folder `Endpoint`.
-/

@[expose] public section

open Set
open scoped ContDiff InnerProductSpace

namespace TorusEuler.HierarchyTwistedProfile

noncomputable section

variable {T : ℝ} {k₀ : Vec3}

local notation "VP" => HierarchyTwistedProfile T k₀ Vec3
local notation "SP" => HierarchyTwistedProfile T k₀ ℝ
local notation "MP" => HierarchyTwistedProfile T k₀ (Vec3 →L[ℝ] Vec3)

/-- Smooth phase-independent coefficients of the actual affine-wave equation
on the label torus. The record gives, for twisted profiles `M` and `κ`, two functions
`strain t a` and `covector t a` that are smooth on `[0, T] × ℝ³` and are the values of `M` and
`κ` at every point of the slab, so that `M` and `κ` have no phase; the wave vector does not
vanish at time zero; and it satisfies `∂ₜκ = -Mᵀκ` within `[0, T]` at every label. These are the
hypotheses under which the transverse equation is solved. For a parent, `M = (∇U) ∘ X` and
`κ = (D_a X)⁻ᵀ k`. -/
structure TransverseCoefficients (M : MP) (κ : VP) where
  strain : ℝ → Vec3 → Vec3 →L[ℝ] Vec3
  covector : ℝ → Vec3 → Vec3
  strain_smooth : ContDiffOn ℝ ∞ (Function.uncurry strain) (Icc 0 T ×ˢ (univ : Set Vec3))
  covector_smooth : ContDiffOn ℝ ∞ (Function.uncurry covector) (Icc 0 T ×ˢ (univ : Set Vec3))
  strain_value : ∀ x ∈ hierarchyProfileSlab T, M.val.val.val x = strain x.1 x.2.1
  covector_value : ∀ x ∈ hierarchyProfileSlab T, κ.val.val.val x = covector x.1 x.2.1
  initial_nonzero : ∀ a, covector 0 a ≠ 0
  covector_equation : ∀ a t, t ∈ Icc 0 T →
    HasDerivWithinAt (fun u => covector u a) (-((strain t a).adjoint (covector t a))) (Icc 0 T) t

/-- The strain of the coefficient data is periodic in the label at every time of `[0, T]`,
because it is the value of a twisted profile without phase. -/
theorem TransverseCoefficients.strain_periodic {M : MP} {κ : VP}
    (d : TransverseCoefficients M κ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    SpatiallyPeriodic (d.strain t) := by
  intro n a
  have h := twistedSlice M t a 0 n
  rw [d.strain_value _ ⟨ht, mem_univ _⟩, d.strain_value _ ⟨ht, mem_univ _⟩] at h
  exact h

/-- The wave vector of the coefficient data is periodic in the label at every time of
`[0, T]`. -/
theorem TransverseCoefficients.covector_periodic {M : MP} {κ : VP}
    (d : TransverseCoefficients M κ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    SpatiallyPeriodic (d.covector t) := by
  intro n a
  have h := twistedSlice κ t a 0 n
  rw [d.covector_value _ ⟨ht, mem_univ _⟩, d.covector_value _ ⟨ht, mem_univ _⟩] at h
  exact h

/-- A wave vector profile with coefficient data does not depend on the phase on the slab. -/
theorem TransverseCoefficients.covector_independent {M : MP} {κ : VP}
    (d : TransverseCoefficients M κ) : HierarchyPeriodicProfile.PhaseIndependent κ.val.val := by
  intro x hx s
  exact (d.covector_value (x.1, x.2.1, s) ⟨hx.1, mem_univ _⟩).trans
    (d.covector_value x hx).symm

/-- The twisted solve retains the actual momentum, transverse constraint,
zero initial velocity, and parity and support laws of the selected profile. The record holds a
velocity `V` and a pressure `𝗽` as twisted profiles, with `V` of zero phase average and
advecting no phase, together with: the equation `(∂ₜ + M) V + κ ∂ₛ𝗽 = F` of the operators; the
constraint `κ·V = 0` on the slab; `V = 0` at time zero; the zero phase mean of `𝗽`; the formula
for `𝗽` as the primitive in the phase with mean zero of `(κ·F - 2 κ·M V)/|κ|²`; the equation
`∂ₜV = F - M V - (∂ₛ𝗽) κ` at each label and phase within `[0, T]`; the phase derivative of `𝗽`;
the signs under `(a, s) ↦ (-a, -s)`, `V` odd and `𝗽` even, when `M` and `κ` are even and `F` is
odd; and the vanishing of `V` and `𝗽` at the points with `t < τ` or `a ∉ S`, for every `τ` and
`S` such that `F` vanishes there. These are the properties of the transverse solution that the
paper lists after (5.17), in the form in which the later modules use them. -/
structure TransverseResult (hT : 0 < T) (G M : MP) (κ F : VP) where
  output : HierarchyTransverseOutput (twistedHierarchyOperators hT G M κ)
  momentum : (twistedHierarchyOperators hT G M κ).material output.V +
    (twistedHierarchyOperators hT G M κ).phaseGrad output.p = F
  transverse : ∀ t ∈ Icc 0 T, ∀ a s, ⟪κ.val.val.val (t,a,s), output.V.val.val.val (t,a,s)⟫_ℝ = 0
  velocity_initial : ∀ a s, output.V.val.val.val (0,a,s) = 0
  pressure_mean : ∀ t ∈ Icc 0 T, ∀ a, phaseMean (fun s => output.p.val.val.val (t,a,s)) = 0
  pressure_value : ∀ t ∈ Icc 0 T, ∀ a s,
    output.p.val.val.val (t,a,s) = oscillatoryPhasePressure (M.val.val.val (t,a,0))
      (κ.val.val.val (t,a,0)) (fun r => F.val.val.val (t,a,r))
      (fun r => output.V.val.val.val (t,a,r)) s
  velocity_equation : ∀ t ∈ Icc 0 T, ∀ a s,
    HasDerivWithinAt (fun r => output.V.val.val.val (r,a,s))
      (F.val.val.val (t,a,s) - M.val.val.val (t,a,0) (output.V.val.val.val (t,a,s)) -
        deriv (fun r => output.p.val.val.val (t,a,r)) s • κ.val.val.val (t,a,0)) (Icc 0 T) t
  pressure_slope : ∀ t ∈ Icc 0 T, ∀ a s,
    HasDerivAt (fun r => output.p.val.val.val (t,a,r))
      (oscillatoryPressureSlope (M.val.val.val (t,a,0)) (κ.val.val.val (t,a,0))
        (F.val.val.val (t,a,s)) (output.V.val.val.val (t,a,s))) s
  reflection :
    (∀ t ∈ Icc 0 T, ∀ a, M.val.val.val (t,-a,0) = M.val.val.val (t,a,0)) →
    (∀ t ∈ Icc 0 T, ∀ a, κ.val.val.val (t,-a,0) = κ.val.val.val (t,a,0)) →
    (∀ t ∈ Icc 0 T, ∀ a s, F.val.val.val (t,-a,-s) = -F.val.val.val (t,a,s)) →
    ∀ t ∈ Icc 0 T, ∀ a s,
      output.V.val.val.val (t,-a,-s) = -output.V.val.val.val (t,a,s) ∧
      output.p.val.val.val (t,-a,-s) = output.p.val.val.val (t,a,s)
  inactive : ∀ (τ : ℝ) (S : Set Vec3),
    (∀ t ∈ Icc 0 T, ∀ a s, t < τ ∨ a ∉ S → F.val.val.val (t,a,s) = 0) →
    ∀ t ∈ Icc 0 T, ∀ a s, t < τ ∨ a ∉ S →
      output.V.val.val.val (t,a,s) = 0 ∧ output.p.val.val.val (t,a,s) = 0

set_option maxHeartbeats 2000000 in
/-- Solve the projected oscillatory equation and reconstruct its unique
normalized pressure in the twisted profile space. In detail: for `T > 0`, twisted coefficient
profiles `G`, `M`, `κ` with the data `TransverseCoefficients M κ`, and every twisted profile `F`
with zero phase average, there is a `TransverseResult hT G M κ F`: a velocity and a pressure in
the space of twisted profiles that solve the transverse equation with source `F` from the
initial value zero and have all the properties of that record. This is the solvability of the
transverse equation (5.15) of the paper in the space where the expansion is computed; every
oscillatory corrector `V_p`, `p ≥ 2`, is obtained from it. The proof takes the jointly smooth
solution with its symmetries, checks that its slices have period one in the phase and are
invariant under the twisted translations, and reads off the fields of the record. -/
theorem exists_transverseResult (hT : 0 < T) (G M : MP) (κ : VP)
    (d : TransverseCoefficients M κ) (F : VP)
    (hFMean : (twistedHierarchyOperators hT G M κ).average F = 0) :
    Nonempty (TransverseResult hT G M κ F) := by
  let f (t : ℝ) (as : Vec3 × ℝ) := F.val.val.val (t, as)
  have hf : ContDiffOn ℝ ∞ (Function.uncurry f) (hierarchyProfileSlab T) := (HierarchySmoothProfile.smooth F.val.val)
  have hfmean (a : Vec3) (t : ℝ) (ht : t ∈ Icc 0 T) : phaseMean (fun s => f t (a,s)) = 0 := by
    have h := congrArg (fun u : VP => u.val.val.val (t,a,0)) hFMean
    change (HierarchySmoothProfile.profilePhaseAverage hT F.val.val).val (t,a,0) = 0 at h
    rw [HierarchySmoothProfile.profilePhaseAverage_apply hT F.val.val ⟨ht, mem_univ _⟩] at h
    exact h
  -- the jointly smooth solution at all labels and phases, with its symmetries
  obtain ⟨v, q, h0, hv, hqdef, hq, hspec, htwist, hreflect, hzero⟩ :=
    exists_jointSmooth_oscillatoryPhaseSolve_withConditionalSymmetries
      (M := d.strain) (κ := d.covector) (f := f) (k := k₀) hT d.strain_smooth d.covector_smooth
      hf d.initial_nonzero d.covector_equation (fun a t _ => HierarchyPeriodicProfile.phasePeriodic F.val t a) hfmean
      d.strain_periodic d.covector_periodic (fun t _ a s n => twistedSlice F t a s n)
  -- the solution as smooth profiles on the slab, with the momentum equation of the operators
  obtain ⟨out, hmomentum, hval⟩ :=
    HierarchySmoothProfile.exists_hierarchyConcreteTransverseOutput_of_solution
      hT G.val.val M.val.val κ.val.val F.val.val d.strain_value d.covector_value hv hq
      (fun a t ht => (hspec a t ht).2.1) (fun t ht a s => ((hspec a t ht).2.2.2.2 s).1)
      (fun t ht a s => ((hspec a t ht).2.2.2.2 s).2.2.2)
  -- period one in the phase, then invariance under the twisted translations
  let vp := HierarchyPeriodicProfile.ofPeriodicSlices out.V fun t ht a s => by
    change out.V.val (t,a,s+1) = out.V.val (t,a,s)
    rw [(hval t ht a _).1, (hval t ht a _).1]
    exact (hspec a t ht).1 s
  let qp := HierarchyPeriodicProfile.ofPeriodicSlices out.p fun t ht a s => by
    change out.p.val (t,a,s+1) = out.p.val (t,a,s)
    rw [(hval t ht a _).2, (hval t ht a _).2]
    exact (hspec a t ht).2.2.1 s
  let V := ofTwistedSlices vp fun t ht a s n => by
    change out.V.val _ = out.V.val _
    rw [(hval t ht _ _).1, (hval t ht _ _).1]
    exact (htwist t ht a s n).1
  let Q := ofTwistedSlices qp fun t ht a s n => by
    change out.p.val _ = out.p.val _
    rw [(hval t ht _ _).2, (hval t ht _ _).2]
    exact (htwist t ht a s n).2
  let A := twistedHierarchyOperators hT G M κ
  have hmean : A.average V = 0 := Subtype.ext (Subtype.ext out.average_V)
  have hphase (r : VP) : A.phaseAdv V r = 0 := Subtype.ext (Subtype.ext (out.phaseAdv_V r.val.val))
  have hvq (t : ℝ) (ht : t ∈ Icc 0 T) (a : Vec3) (s : ℝ) :
      V.val.val.val (t,a,s) = v t (a,s) ∧ Q.val.val.val (t,a,s) = q t (a,s) := hval t ht a s
  -- the remaining fields of the record, in order, read from the properties of `v` and `q`
  refine ⟨⟨⟨V,Q,hmean,hphase⟩, Subtype.ext (Subtype.ext hmomentum), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro t ht a s
    change ⟪κ.val.val.val (t,a,s), V.val.val.val (t,a,s)⟫_ℝ = 0
    rw [d.covector_value _ ⟨ht, mem_univ _⟩, (hvq t ht a s).1]
    exact ((hspec a t ht).2.2.2.2 s).1
  · intro a s
    change V.val.val.val (0,a,s) = 0
    rw [(hvq 0 ⟨le_rfl, hT.le⟩ a s).1, h0]
    rfl
  · intro t ht a
    change phaseMean (fun s => Q.val.val.val (t,a,s)) = 0
    rw [show (fun s => Q.val.val.val (t,a,s)) = (fun s => q t (a,s)) from
      funext (fun s => (hvq t ht a s).2)]
    exact (hspec a t ht).2.2.2.1
  · intro t ht a s
    change Q.val.val.val (t,a,s) = _
    rw [(hvq t ht a s).2, d.strain_value (t,a,0) ⟨ht, mem_univ _⟩,
      d.covector_value (t,a,0) ⟨ht, mem_univ _⟩,
      show (fun r => V.val.val.val (t,a,r)) = (fun r => v t (a,r)) from
        funext (fun r => (hvq t ht a r).1), hqdef]
  · intro t ht a s
    change HasDerivWithinAt (fun r => V.val.val.val (r,a,s)) _ (Icc 0 T) t
    have hs := ((hspec a t ht).2.2.2.2 s).2.2.2
    have hqSlice : (fun r => Q.val.val.val (t,a,r)) = (fun r => q t (a,r)) :=
      funext (fun r => (hvq t ht a r).2)
    rw [d.strain_value (t,a,0) ⟨ht, mem_univ _⟩, d.covector_value (t,a,0) ⟨ht, mem_univ _⟩,
      (hvq t ht a s).1, hqSlice]
    exact hs.congr_of_mem (fun r hr => (hvq r hr a s).1) ht
  · intro t ht a s
    change HasDerivAt (fun r => Q.val.val.val (t,a,r)) _ s
    have hqSlice : (fun r => Q.val.val.val (t,a,r)) = (fun r => q t (a,r)) :=
      funext (fun r => (hvq t ht a r).2)
    rw [d.strain_value (t,a,0) ⟨ht, mem_univ _⟩, d.covector_value (t,a,0) ⟨ht, mem_univ _⟩,
      (hvq t ht a s).1, hqSlice]
    exact ((hspec a t ht).2.2.2.2 s).2.2.1
  · intro hm hk hf t ht a s
    have hm' (r : ℝ) (hr : r ∈ Icc 0 T) (b : Vec3) : d.strain r (-b) = d.strain r b := by
      simpa only [d.strain_value (r,-b,0) ⟨hr, mem_univ _⟩,
        d.strain_value (r,b,0) ⟨hr, mem_univ _⟩] using hm r hr b
    have hk' (r : ℝ) (hr : r ∈ Icc 0 T) (b : Vec3) : d.covector r (-b) = d.covector r b := by
      simpa only [d.covector_value (r,-b,0) ⟨hr, mem_univ _⟩,
        d.covector_value (r,b,0) ⟨hr, mem_univ _⟩] using hk r hr b
    change V.val.val.val (t,-a,-s) = -V.val.val.val (t,a,s) ∧
      Q.val.val.val (t,-a,-s) = Q.val.val.val (t,a,s)
    rw [(hvq t ht (-a) (-s)).1, (hvq t ht a s).1, (hvq t ht (-a) (-s)).2, (hvq t ht a s).2]
    exact hreflect hm' hk' hf t ht a s
  · intro τ S hf t ht a s hi
    change V.val.val.val (t,a,s) = 0 ∧ Q.val.val.val (t,a,s) = 0
    rw [(hvq t ht a s).1, (hvq t ht a s).2]
    exact hzero τ S hf t ht a s hi

/-- The selected transverse solve used at each retained correction level: for a source `F` with
zero phase average, one solution of the transverse equation with the properties of
`TransverseResult`, chosen from `exists_transverseResult`. The recursion of the expansion over
a parent calls it at every level `p ≥ 2`, and all later statements about `V_p` and `𝗽_p` are
derived from the fields of the record. -/
def solveTransverse (hT : 0 < T) (G M : MP) (κ : VP) (d : TransverseCoefficients M κ)
    (F : VP) (hF : (twistedHierarchyOperators hT G M κ).average F = 0) :
    TransverseResult hT G M κ F :=
  Classical.choice (exists_transverseResult hT G M κ d F hF)

/-- A mean solution on the label torus gives a solution of the mean
hierarchy equation without changing its velocity or pressure. In detail: let `B(t, a)` and
`q(t, a)` be smooth on `[0, T] × ℝ³` and periodic in the label at every time of `[0, T]`, and let
`∂ₜB + M B + Gᵀ∇q = F` hold at every time of `[0, T]`, label and phase, for twisted profiles
`G`, `M`, `F`. Then there are a twisted velocity profile and a twisted pressure profile with the
values `B(t, a)` and `q(t, a)` on the slab, with the properties of a mean
(`HierarchyMeanOutput`), that satisfy `(∂ₜ + M) B + d q = F` for the operators on twisted
profiles. This brings the solution of the endpoint problem into the space of the expansion;
the mean solve over a parent is built on it. The proof uses the same statement for profiles of
period one and checks the invariance under the twisted translations, which holds because `B`
and `q` have no phase and are periodic. -/
theorem exists_meanOutput_of_solution (hT : 0 < T) (G M : MP) (κ F : VP)
    (B : ℝ → Vec3 → Vec3) (q : ℝ → Vec3 → ℝ)
    (hB : ContDiffOn ℝ ∞ (Function.uncurry B) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hq : ContDiffOn ℝ ∞ (Function.uncurry q) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (hBper : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (B t))
    (hqper : ∀ t ∈ Icc 0 T, SpatiallyPeriodic (q t))
    (heq : ∀ (t : ℝ) (a : Vec3) (s : ℝ), t ∈ Icc 0 T →
      derivWithin (fun r => B r a) (Icc 0 T) t + M.val.val.val (t, a, s) (B t a) +
        (G.val.val.val (t, a, s)).adjoint (gradient (q t) a) = F.val.val.val (t, a, s)) :
    let A := twistedHierarchyOperators hT G M κ
    ∃ o : HierarchyMeanOutput A, A.material o.B + A.labelGrad o.q = F ∧
      ∀ t ∈ Icc 0 T, ∀ a s, o.B.val.val.val (t,a,s) = B t a ∧ o.q.val.val.val (t,a,s) = q t a := by
  intro A
  obtain ⟨out, hmomentum, hval⟩ := HierarchyPeriodicProfile.exists_periodicHierarchyMeanOutput
    hT G.val M.val κ.val F.val B q hB hq heq
  let Bp : VP := ofTwistedSlices out.B fun t ht a s n => by
    rw [(hval t (a + latticeVector n) (s + ⟪k₀, latticeVector n⟫_ℝ) ht).1, (hval t a s ht).1]
    exact hBper t ht n a
  let qp : SP := ofTwistedSlices out.q fun t ht a s n => by
    rw [(hval t (a + latticeVector n) (s + ⟪k₀, latticeVector n⟫_ℝ) ht).2, (hval t a s ht).2]
    exact hqper t ht n a
  have hmean : A.average Bp = Bp := Subtype.ext out.average_B
  have hphase (v : VP) : A.phaseAdv v Bp = 0 := Subtype.ext (out.phaseAdv_B v.val)
  have hqgrad : A.phaseGrad qp = 0 := Subtype.ext out.phaseGrad_q
  exact ⟨⟨Bp, qp, hmean, hphase, hqgrad⟩, Subtype.ext hmomentum, fun t ht a s => hval t a s ht⟩

/-- A source fixed by the phase average is an actual phase-independent,
periodic label field: if the twisted profile `F` equals its phase average, then the function
`f(t, a) = F(t, a, 0)` is smooth on `[0, T] × ℝ³`, periodic in the label at every time of
`[0, T]`, and `F(t, a, s) = f(t, a)` for every phase. So the source of a mean equation is a
field on the torus of labels, to which the endpoint problem applies. It follows from
`average_is_mean`. -/
theorem meanSource_properties (hT : 0 < T) (G M : MP) (κ F : VP)
    (hF : (twistedHierarchyOperators hT G M κ).average F = F) :
    let f := fun (t : ℝ) (a : Vec3) => F.val.val.val (t,a,0)
    ContDiffOn ℝ ∞ (Function.uncurry f) (Icc 0 T ×ˢ (univ : Set Vec3)) ∧
      (∀ t ∈ Icc 0 T, SpatiallyPeriodic (f t)) ∧
      ∀ t ∈ Icc 0 T, ∀ a s, F.val.val.val (t,a,s) = f t a := by
  intro f
  have hmean := average_is_mean hT G M κ F
  rw [hF] at hmean
  refine ⟨?_, hmean.2, ?_⟩
  · have hins : ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => (z.1, z.2, (0 : ℝ)))
        (Icc 0 T ×ˢ (univ : Set Vec3)) :=
      contDiffOn_fst.prodMk (contDiffOn_snd.prodMk contDiffOn_const)
    exact (HierarchySmoothProfile.smooth F.val.val).comp hins (fun _ hz => ⟨hz.1, mem_univ _⟩)
  · exact fun t ht a s => hmean.1 (t,a,0) ⟨ht, mem_univ _⟩ s


end

end TorusEuler.HierarchyTwistedProfile
