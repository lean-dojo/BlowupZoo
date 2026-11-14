/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Iteration.Endpoint.Spacetime
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import PDE.Common.Euclidean

/-!
# Endpoint limits from joint jets and local one-sided extensions

Step 3 of the proof of Proposition 9.9 and Lemma 10.2 (Section 10.2) need
the endpoint regularity of the residual. The input is a
function smooth on `t < 1` whose full Fréchet jets vanish jointly at
`(1, 0)` and which has a smooth local extension near every other point of
the terminal slice. These data give the boundary jet family, which
converges locally uniformly, and the function extends smoothly to the
closed past `t ≤ 1`.

## Main definitions

* `OneSidedExtension`: a smooth extension near `(1, x)` agreeing with the function for `t < 1`.
* `AwayExtensions`: one-sided extensions at every `(1, x)` with `x ≠ 0`.
* `VanishingJointJets`: all full jets tend to zero at `(1, 0)` from the past.
* `boundaryLimits`: the boundary jet family.

## Main results

* `locallyUniform_of_joint_limits`: joint limits are locally uniform limits.
* `boundaryLimits_joint`: the jets converge from the past to the boundary limits.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 10.2: one-sided extensions away from the origin and the bound (10.9) near it
  give the limits (10.6); the proof of Proposition 9.9, Step 3.
-/

open NavierStokes.ProblemStatement (SpaceTime)

noncomputable section

namespace NavierStokes.JointResidualLimits

open Set Filter
open scoped Topology ContDiff

section JointTopology

variable {ι X V : Type*} [TopologicalSpace X] [PseudoMetricSpace V]
  {p : Filter ι} [p.NeBot] {F : ι × X → V} {L : X → V}

/-- If `F` converges to `L x` jointly along `p ×ˢ 𝓝 x` for every `x`, then `L` is continuous. -/
private theorem continuous_of_joint_limits
    (hlim : ∀ x, Tendsto F (p ×ˢ 𝓝 x) (𝓝 (L x))) : Continuous L := by
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hh : {q : ι × X | dist (F q) (L x) < ε / 2} ∈ p ×ˢ 𝓝 x :=
    (hlim x).eventually (Metric.ball_mem_nhds (L x) (half_pos hε))
  obtain ⟨U, hU, W, hW, hUW⟩ := Filter.mem_prod_iff.mp hh
  filter_upwards [hW] with y hy
  have hpoint : Tendsto (fun i ↦ F (i, y)) p (𝓝 (L y)) :=
    (hlim y).comp (tendsto_id.prodMk tendsto_const_nhds)
  have hnear : ∀ᶠ i in p, dist (F (i, y)) (L y) < ε / 2 :=
    hpoint.eventually (Metric.ball_mem_nhds (L y) (half_pos hε))
  have hU' : ∀ᶠ i in p, i ∈ U := hU
  obtain ⟨i, hiU, hi⟩ := (hU'.and hnear).exists
  have hix : dist (F (i, y)) (L x) < ε / 2 := hUW ⟨hiU, hy⟩
  calc
    dist (L y) (L x) ≤ dist (L y) (F (i, y)) + dist (F (i, y)) (L x) :=
      dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (by simpa only [dist_comm] using hi) hix
    _ = ε := by ring

/-- Reverse joint-to-local-uniform implication, using the uniform-space
characterization of local uniform convergence. -/
theorem locallyUniform_of_joint_limits
    (hlim : ∀ x, Tendsto F (p ×ˢ 𝓝 x) (𝓝 (L x))) :
    TendstoLocallyUniformly (fun i x ↦ F (i, x)) L p := by
  apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
  intro x
  have hL : Tendsto (fun q : ι × X ↦ L q.2) (p ×ˢ 𝓝 x) (𝓝 (L x)) :=
    ((continuous_of_joint_limits hlim).tendsto x).comp tendsto_snd
  exact (tendsto_right_nhds_uniformity.comp hL).uniformity_trans
    (tendsto_left_nhds_uniformity.comp (hlim x))

end JointTopology

section Jets

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A smooth extension on a neighborhood, agreeing with the original
function on the portion of that neighborhood with `t < 1`. -/
structure OneSidedExtension (f : SpaceTime → V) (x : ℝ^3) where
  /-- The extended function. -/
  value : SpaceTime → V
  /-- The open neighborhood of `(1, x)` on which the extension is smooth. -/
  domain : Set SpaceTime
  /-- The domain of the terminal-time extension is open. -/
  isOpen : IsOpen domain
  /-- The extension domain contains the specified terminal spacetime point. -/
  mem : (1, x) ∈ domain
  /-- The extended function is smooth on its domain. -/
  smooth : ContDiffOn ℝ ∞ value domain
  /-- The extension agrees with the original function on the part of its domain before time one. -/
  agrees : EqOn value f (domain ∩ SpacetimeEndpoint.openPast 1)

/-- Every terminal point `(1, x)` with `x ≠ 0` has a one-sided smooth extension. -/
def AwayExtensions (f : SpaceTime → V) : Prop :=
  ∀ x : ℝ^3, x ≠ 0 → Nonempty (OneSidedExtension f x)

/-- All full jets tend to zero at `(1, 0)` from the past. -/
def VanishingJointJets (f : SpaceTime → V) : Prop :=
  ∀ n : ℕ, Tendsto (iteratedFDeriv ℝ n f)
    (𝓝[SpacetimeEndpoint.openPast 1] ((1 : ℝ), (0 : ℝ^3))) (𝓝 0)

/-- The past filter at `(1, x)` is the product of the left filter at `1` and the neighborhood filter
of `x`. -/
theorem past_filter (x : ℝ^3) :
    𝓝[SpacetimeEndpoint.openPast 1] ((1 : ℝ), x) = (𝓝[<] (1 : ℝ)) ×ˢ 𝓝 x := by
  simp only [SpacetimeEndpoint.openPast, nhdsWithin_prod_eq, nhdsWithin_univ]

/-- Near `(1, x)` from the past the function agrees with its extension. -/
private theorem OneSidedExtension.eventuallyEq {f : SpaceTime → V} {x : ℝ^3}
    (e : OneSidedExtension f x) :
    f =ᶠ[𝓝[SpacetimeEndpoint.openPast 1] (1, x)] e.value := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (e.isOpen.mem_nhds e.mem)] with z hz he
  exact (e.agrees ⟨he, hz⟩).symm

/-- Local agreement on the open past gives agreement of every jet. -/
private theorem OneSidedExtension.jets_eventuallyEq {f : SpaceTime → V} {x : ℝ^3}
    (e : OneSidedExtension f x) (n : ℕ) :
    iteratedFDeriv ℝ n f =ᶠ[𝓝[SpacetimeEndpoint.openPast 1] (1, x)]
      iteratedFDeriv ℝ n e.value := by
  have he := e.eventuallyEq.iteratedFDerivWithin (𝕜 := ℝ) n
  filter_upwards [he, self_mem_nhdsWithin] with z hz hp
  simpa only [iteratedFDerivWithin_of_isOpen n (SpacetimeEndpoint.openPast_isOpen 1) hp] using hz

/-- The jets of the function tend to the jets of the extension at `(1, x)`. -/
theorem OneSidedExtension.jet_tendsto {f : SpaceTime → V} {x : ℝ^3}
    (e : OneSidedExtension f x) (n : ℕ) :
    Tendsto (iteratedFDeriv ℝ n f) (𝓝[SpacetimeEndpoint.openPast 1] (1, x))
      (𝓝 (iteratedFDeriv ℝ n e.value (1, x))) := by
  have hg : ContDiffAt ℝ ∞ e.value (1, x) := e.smooth.contDiffAt (e.isOpen.mem_nhds e.mem)
  have hj : ContDiffAt ℝ 0 (iteratedFDeriv ℝ n e.value) (1, x) :=
    hg.iteratedFDeriv_right (by exact_mod_cast (le_top : 0 + (n : ℕ∞) ≤ ⊤))
  exact (hj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    (e.jets_eventuallyEq n).symm

/-- The Taylor series at `(1, x)` of a chosen one-sided extension for `x ≠ 0`, and `0` at the
origin. -/
noncomputable def boundaryLimits (f : SpaceTime → V) (hext : AwayExtensions f)
    (x : ℝ^3) : FormalMultilinearSeries ℝ SpaceTime V := by
  classical
  exact if hx : x = 0 then 0 else
    ftaylorSeries ℝ (Classical.choice (hext x hx)).value (1, x)

/-- The boundary limits vanish at `x = 0`. -/
@[simp] private theorem boundaryLimits_zero (f : SpaceTime → V) (hext : AwayExtensions f) (n : ℕ) :
    boundaryLimits f hext 0 n = 0 := by
  simp [boundaryLimits]

/-- The jets converge from the past to the boundary limits at every terminal point. -/
theorem boundaryLimits_joint {f : SpaceTime → V} (hzero : VanishingJointJets f)
    (hext : AwayExtensions f) (n : ℕ) (x : ℝ^3) :
    Tendsto (iteratedFDeriv ℝ n f) (𝓝[SpacetimeEndpoint.openPast 1] (1, x))
      (𝓝 (boundaryLimits f hext x n)) := by
  classical
  by_cases hx : x = 0
  · subst x
    simpa only [boundaryLimits_zero] using hzero n
  · simp only [boundaryLimits, dite_eq_right hx]
    exact (Classical.choice (hext x hx)).jet_tendsto n

end Jets

end NavierStokes.JointResidualLimits
