/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Topology.UniformSpace.UniformApproximation
import NavierStokes.ProblemStatement
import PDE.Common.Euclidean

/-!
# Joint spacetime endpoint regularity from locally uniform derivative limits

Lemma 10.2 of the paper (Section 10.2) passes from uniform convergence of
all derivatives as `t → 1` to smoothness up to the terminal slice. That
step holds on the spacetime `ℝ × ℝ³`: if every full Fréchet
derivative tensor converges locally uniformly in space, the extension by the
boundary trace is smooth on the closed past `t ≤ T`, and its jets at `t = T`
are the limits.

## Main definitions

* `openPast`, `closedPast`: the regions `t < T` and `t ≤ T`.
* `extendTrace`: the function extended by its boundary trace.
* `extendJets`: the derivative tensors extended by their traces.

## Main results

* `hasFTaylorSeriesUpToOn_extension`: the extended jets are a Taylor series on the closed past.
* `contDiffOn_joint_extension`: the extension is smooth on the closed past.
* `boundary_jets_eq_limits`: its jets at `t = T` are the limits.
* `unit_periods_joint_extension`: the extension keeps unit spatial periods.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 10.2: the uniform limits are the derivatives of the limits `F_j`, with (10.10).
-/

open NavierStokes.ProblemStatement (SpaceTime)

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.SpacetimeEndpoint

/-- The open past `t < T`. -/
def openPast (T : ℝ) : Set SpaceTime := Iio T ×ˢ univ
/-- The closed past `t ≤ T`. -/
def closedPast (T : ℝ) : Set SpaceTime := Iic T ×ˢ univ

/-- The open past is open. -/
theorem openPast_isOpen (T : ℝ) : IsOpen (openPast T) :=
  isOpen_Iio.prod isOpen_univ

/-- The function `f` for `t < T`, extended by the boundary trace `L` for `t ≥ T`. -/
def extendTrace {V : Type*} (T : ℝ) (f : SpaceTime → V) (L : ℝ^3 → V)
    (z : SpaceTime) : V := if z.1 < T then f z else L z.2

/-- Before the terminal time the extension is the original function. -/
theorem extendTrace_of_lt {V : Type*} {T : ℝ} {f : SpaceTime → V} {L : ℝ^3 → V}
    {z : SpaceTime} (hz : z.1 < T) : extendTrace T f L z = f z := by
  simp only [extendTrace, ite_eq_left hz]

/-- At the terminal time the extension is the trace. -/
@[simp] private theorem extendTrace_at {V : Type*} (T : ℝ) (f : SpaceTime → V)
    (L : ℝ^3 → V) (x : ℝ^3) : extendTrace T f L (T, x) = L x := by
  simp only [extendTrace, lt_self_iff_false, ite_false]

section Normed

variable {V : Type*} [NormedAddCommGroup V]

/-- Before the terminal time the extension has the derivative of the original function. -/
private theorem hasFDerivAt_extendTrace [NormedSpace ℝ V] {T : ℝ} {f : SpaceTime → V} {L : ℝ^3 → V}
    {z : SpaceTime} {f' : SpaceTime →L[ℝ] V} (hz : z.1 < T)
    (hf : HasFDerivAt f f' z) : HasFDerivAt (extendTrace T f L) f' z := by
  apply hf.congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto z).eventually (Iio_mem_nhds hz)] with y hy
  exact extendTrace_of_lt hy

/-- Locally uniform convergence to a continuous limit gives the joint limit `f → L x` at `(T, x)`
within the open past. -/
private theorem joint_tendsto_at_boundary {T : ℝ} {f : SpaceTime → V} {L : ℝ^3 → V}
    (hL : Continuous L)
    (hlim : TendstoLocallyUniformly (fun t x ↦ f (t, x)) L (𝓝[<] T)) (x : ℝ^3) :
    Tendsto f (𝓝[openPast T] (T, x)) (𝓝 (L x)) := by
  have ht : Tendsto (fun z : SpaceTime ↦ z.1) (𝓝[openPast T] (T, x)) (𝓝[<] T) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · exact (continuous_fst.tendsto (T, x)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact hz.1
  have hx : Tendsto (fun z : SpaceTime ↦ z.2) (𝓝[openPast T] (T, x)) (𝓝 x) :=
    (continuous_snd.tendsto (T, x)).mono_left nhdsWithin_le_nhds
  apply tendsto_comp_of_locally_uniform_limit
    (F := fun z : SpaceTime ↦ fun y : ℝ^3 ↦ f (z.1, y)) hL.continuousAt hx
  intro u hu
  obtain ⟨s, hs, hU⟩ := hlim u hu x
  exact ⟨s, hs, ht.eventually hU⟩

variable [NormedSpace ℝ V]

/-- The full Frechet derivative extends to the boundary. The proof uses
the mean-value theorem on the convex open past halfspace. -/
private theorem hasFDerivWithinAt_extendTrace {T : ℝ}
    {f : SpaceTime → V} {f' : SpaceTime → SpaceTime →L[ℝ] V}
    {L : ℝ^3 → V} {L' : ℝ^3 → SpaceTime →L[ℝ] V}
    (hderiv : ∀ z : SpaceTime, z.1 < T → HasFDerivAt f (f' z) z)
    (hL : Continuous L) (hL' : Continuous L')
    (hlim : TendstoLocallyUniformly (fun t x ↦ f (t, x)) L (𝓝[<] T))
    (hlim' : TendstoLocallyUniformly (fun t x ↦ f' (t, x)) L' (𝓝[<] T))
    (z : SpaceTime) (hz : z ∈ closedPast T) :
    HasFDerivWithinAt (extendTrace T f L) (extendTrace T f' L' z) (closedPast T) z := by
  rcases z with ⟨t, x⟩
  rcases lt_or_eq_of_le (show t ≤ T from hz.1) with hlt | heq
  · rw [extendTrace_of_lt hlt]
    exact (hasFDerivAt_extendTrace hlt (hderiv (t, x) hlt)).hasFDerivWithinAt
  · subst t
    rw [extendTrace_at]
    have hd : DifferentiableOn ℝ (extendTrace T f L) (openPast T) := by
      intro y hy
      exact (hasFDerivAt_extendTrace hy.1 (hderiv y hy.1)).differentiableAt.differentiableWithinAt
    have hcl : closure (openPast T) = closedPast T := by
      simp only [openPast, closedPast, closure_prod_eq, closure_Iio, closure_univ]
    have hc : ∀ y ∈ closure (openPast T),
        ContinuousWithinAt (extendTrace T f L) (openPast T) y := by
      rintro ⟨s, y⟩ hy
      rw [hcl] at hy
      rcases lt_or_eq_of_le (show s ≤ T from hy.1) with hs | hs
      · exact (hasFDerivAt_extendTrace hs (hderiv (s, y) hs)).continuousAt.continuousWithinAt
      · subst s
        change Tendsto (extendTrace T f L) (𝓝[openPast T] (T, y)) (𝓝 (extendTrace T f L (T, y)))
        rw [extendTrace_at]
        apply (joint_tendsto_at_boundary hL hlim y).congr'
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact (extendTrace_of_lt hz.1).symm
    have hdf : Tendsto (fun y ↦ fderiv ℝ (extendTrace T f L) y)
        (𝓝[openPast T] (T, x)) (𝓝 (L' x)) := by
      apply (joint_tendsto_at_boundary hL' hlim' x).congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (hasFDerivAt_extendTrace (L := L) hy.1 (hderiv y hy.1)).fderiv.symm
    simpa only [hcl] using
      hasFDerivWithinAt_closure_of_tendsto_fderiv hd ((convex_Iio T).prod convex_univ)
        (openPast_isOpen T) hc hdf

/-- Extend every mixed derivative tensor by its spatial boundary trace. -/
def extendJets (T : ℝ) (J : SpaceTime → FormalMultilinearSeries ℝ SpaceTime V)
    (L : ℝ^3 → FormalMultilinearSeries ℝ SpaceTime V)
    (z : SpaceTime) : FormalMultilinearSeries ℝ SpaceTime V :=
  fun n ↦ extendTrace T (fun y ↦ J y n) (fun x ↦ L x n) z

/-- The derivative traces are continuous in space. -/
private theorem derivative_trace_continuous {T : ℝ}
    {J : SpaceTime → FormalMultilinearSeries ℝ SpaceTime V}
    {L : ℝ^3 → FormalMultilinearSeries ℝ SpaceTime V}
    (hderiv : ∀ n : ℕ, ∀ z : SpaceTime, z.1 < T →
      HasFDerivAt (fun y ↦ J y n) (J z (n + 1)).curryLeft z)
    (hlim : ∀ n : ℕ, TendstoLocallyUniformly (fun t x ↦ J (t, x) n)
      (fun x ↦ L x n) (𝓝[<] T)) (n : ℕ) :
    Continuous (fun x ↦ L x n) := by
  apply (hlim n).continuous
  apply Filter.Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact continuous_iff_continuousAt.mpr fun x ↦ (hderiv n (t, x) ht).continuousAt.comp
    (continuous_const.prodMk continuous_id).continuousAt

/-- On the closed past, each extended jet has the next extended jet as its derivative. -/
private theorem extendedJets_hasFDerivWithinAt {T : ℝ}
    {J : SpaceTime → FormalMultilinearSeries ℝ SpaceTime V}
    {L : ℝ^3 → FormalMultilinearSeries ℝ SpaceTime V}
    (hderiv : ∀ n : ℕ, ∀ z : SpaceTime, z.1 < T →
      HasFDerivAt (fun y ↦ J y n) (J z (n + 1)).curryLeft z)
    (hlim : ∀ n : ℕ, TendstoLocallyUniformly (fun t x ↦ J (t, x) n)
      (fun x ↦ L x n) (𝓝[<] T)) (n : ℕ) (z : SpaceTime)
    (hz : z ∈ closedPast T) :
    HasFDerivWithinAt (fun y ↦ extendJets T J L y n)
      (extendJets T J L z (n + 1)).curryLeft (closedPast T) z := by
  let A : (SpaceTime[×(n + 1)]→L[ℝ] V) →L[ℝ]
      (SpaceTime →L[ℝ] (SpaceTime[×n]→L[ℝ] V)) :=
    (continuousMultilinearCurryLeftEquiv ℝ
    (fun _ : Fin (n + 1) ↦ SpaceTime) V).toContinuousLinearEquiv.toContinuousLinearMap
  have hLC : Continuous (fun x ↦ (L x (n + 1)).curryLeft) :=
    A.continuous.comp (derivative_trace_continuous hderiv hlim (n + 1))
  have hlimC : TendstoLocallyUniformly (fun t x ↦ (J (t, x) (n + 1)).curryLeft)
      (fun x ↦ (L x (n + 1)).curryLeft) (𝓝[<] T) := by
    intro u hu x
    exact hlim (n + 1) _ (A.uniformContinuous hu) x
  have h := hasFDerivWithinAt_extendTrace (T := T) (f := fun z ↦ J z n)
    (f' := fun z ↦ (J z (n + 1)).curryLeft)
    (L := fun x ↦ L x n) (L' := fun x ↦ (L x (n + 1)).curryLeft) (hderiv n)
    (derivative_trace_continuous hderiv hlim n) hLC (hlim n) hlimC z hz
  unfold extendJets extendTrace
  unfold extendTrace at h
  split_ifs at h ⊢ <;> exact h

/-- The extended jets are a Taylor series of the extension by the trace on the closed past. -/
theorem hasFTaylorSeriesUpToOn_extension {T : ℝ} {f : SpaceTime → V}
    {J : SpaceTime → FormalMultilinearSeries ℝ SpaceTime V}
    {L : ℝ^3 → FormalMultilinearSeries ℝ SpaceTime V}
    (hzero : ∀ z : SpaceTime, z.1 < T → (J z 0).curry0 = f z)
    (hderiv : ∀ n : ℕ, ∀ z : SpaceTime, z.1 < T →
      HasFDerivAt (fun y ↦ J y n) (J z (n + 1)).curryLeft z)
    (hlim : ∀ n : ℕ, TendstoLocallyUniformly (fun t x ↦ J (t, x) n)
      (fun x ↦ L x n) (𝓝[<] T)) :
    HasFTaylorSeriesUpToOn ∞ (extendTrace T f (fun x ↦ (L x 0).curry0))
      (extendJets T J L) (closedPast T) := by
  constructor
  · intro z _
    by_cases hzt : z.1 < T
    · simpa only [extendJets, extendTrace, ite_eq_left hzt] using hzero z hzt
    · simp only [extendJets, extendTrace, ite_eq_right hzt]
  · intro n _ z hz
    exact extendedJets_hasFDerivWithinAt hderiv hlim n z hz
  · intro n _ z hz
    exact (extendedJets_hasFDerivWithinAt hderiv hlim n z hz).continuousWithinAt

/-- Lemma 10.2 on spacetime: if every full Fréchet derivative converges locally uniformly as
`t → T`, the extension by the trace is smooth on the closed past. -/
theorem contDiffOn_joint_extension {T : ℝ} {f : SpaceTime → V}
    {J : SpaceTime → FormalMultilinearSeries ℝ SpaceTime V}
    {L : ℝ^3 → FormalMultilinearSeries ℝ SpaceTime V}
    (hzero : ∀ z : SpaceTime, z.1 < T → (J z 0).curry0 = f z)
    (hderiv : ∀ n : ℕ, ∀ z : SpaceTime, z.1 < T →
      HasFDerivAt (fun y ↦ J y n) (J z (n + 1)).curryLeft z)
    (hlim : ∀ n : ℕ, TendstoLocallyUniformly (fun t x ↦ J (t, x) n)
      (fun x ↦ L x n) (𝓝[<] T)) :
    ContDiffOn ℝ ∞ (extendTrace T f (fun x ↦ (L x 0).curry0)) (closedPast T) :=
  (hasFTaylorSeriesUpToOn_extension hzero hderiv hlim).contDiffOn

/-- The jets of the extension on the closed past at the boundary are the limits. -/
theorem boundary_jets_eq_limits {T : ℝ} {f : SpaceTime → V}
    {J : SpaceTime → FormalMultilinearSeries ℝ SpaceTime V}
    {L : ℝ^3 → FormalMultilinearSeries ℝ SpaceTime V}
    (hzero : ∀ z : SpaceTime, z.1 < T → (J z 0).curry0 = f z)
    (hderiv : ∀ n : ℕ, ∀ z : SpaceTime, z.1 < T →
      HasFDerivAt (fun y ↦ J y n) (J z (n + 1)).curryLeft z)
    (hlim : ∀ n : ℕ, TendstoLocallyUniformly (fun t x ↦ J (t, x) n)
      (fun x ↦ L x n) (𝓝[<] T)) (n : ℕ) (x : ℝ^3) :
    iteratedFDerivWithin ℝ n (extendTrace T f (fun y ↦ (L y 0).curry0))
      (closedPast T) (T, x) = L x n := by
  rw [← ((hasFTaylorSeriesUpToOn_extension hzero
    hderiv hlim).eq_iteratedFDerivWithin_of_uniqueDiffOn
      (ENat.natCast_lt_of_coe_top_le_withTop le_rfl n).le
      ((uniqueDiffOn_Iic T).prod uniqueDiffOn_univ)
      (show ((T, x) : SpaceTime) ∈ closedPast T from ⟨le_refl T, mem_univ x⟩))]
  exact extendTrace_at T _ _ x

/-- Unit spatial periods are retained by the constructed endpoint extension: the field
converges locally uniformly to its trace, so each period of the slices passes to the limit. -/
theorem unit_periods_joint_extension {T : ℝ} {f : SpaceTime → V}
    {J : SpaceTime → FormalMultilinearSeries ℝ SpaceTime V}
    {L : ℝ^3 → FormalMultilinearSeries ℝ SpaceTime V}
    (hzero : ∀ z : SpaceTime, z.1 < T → (J z 0).curry0 = f z)
    (hlim : TendstoLocallyUniformly (fun t x ↦ J (t, x) 0)
      (fun x ↦ L x 0) (𝓝[<] T))
    (hperiod : ProblemStatement.UnitSpatialPeriodsOn (Iio T) f) :
    ProblemStatement.UnitSpatialPeriodsOn univ
      (extendTrace T f (fun x ↦ (L x 0).curry0)) := by
  let A : (SpaceTime[×0]→L[ℝ] V) →L[ℝ] V :=
    (continuousMultilinearCurryFin0 ℝ SpaceTime V).toContinuousLinearEquiv.toContinuousLinearMap
  have hf : TendstoLocallyUniformly (fun t x ↦ f (t, x)) (fun x ↦ (L x 0).curry0) (𝓝[<] T) := by
    intro u hu x
    obtain ⟨s, hs, hU⟩ := hlim _ (A.uniformContinuous hu) x
    refine ⟨s, hs, ?_⟩
    filter_upwards [hU, self_mem_nhdsWithin] with t ht htime y hy
    rw [← hzero (t, y) htime]
    exact ht y hy
  intro t _ x i
  by_cases ht : t < T
  · simp only [extendTrace, ite_eq_left ht]
    exact hperiod t ht x i
  · simp only [extendTrace, ite_eq_right ht]
    have h₁ := (hf.tendstoLocallyUniformlyOn (s := univ)).tendsto_at
      (mem_univ (x + ProblemStatement.coordinateVector i))
    have h₂ := (hf.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ x)
    apply tendsto_nhds_unique h₁
    apply h₂.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hperiod s hs x i).symm

end Normed

end NavierStokes.SpacetimeEndpoint
