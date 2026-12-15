import Upstream.PDEAtlas.Elliptic.HalfPlane.InteriorWindow
import PDE.Elliptic.PotentialTheory.GreenFunction.HalfSpace.QuadrantPotential

/-!
# Folding an arbitrary source window

## Motivation
How does the four-image subtraction localize when the window crosses an axis?

## The idea
Mask each image at its own source. Outside the window the moving disk is absent.
Subtract the integrable near row from the corrected total before taking the limit.

## Main results
* `integral_window_eq_folded` (all): the integrable near row on the quadrant.
* `hasPrincipalValueAt_window_of_folded` (all): localization with one corrected exterior.

## Relations
Uses `integrableOn_symmetrizedKernel_mul`; supplies `hasPrincipalValueAt_hessianWindow`.

## What stays open
The four exterior terms need not be separately integrable.
-/

noncomputable section
open Set Filter Topology MeasureTheory Metric PDE.Common PDE.Analysis
namespace GreenFunction

open Classical in
/-- An absolutely integrable window can be folded even if it meets either axis. Each of
the four kernel images carries the indicator of its own source point. -/
theorem integral_window_eq_folded {k W : ℝ^2 → ℝ} {x : ℝ^2} {S : Set (ℝ^2)}
    (hS : MeasurableSet S) (ho : ∀ i y, W (coordinateReflection i y) = -W y)
    (hi : IntegrableOn (fun y ↦ k (x - y) * W y) S) :
    let masked := fun d ↦ if x - d ∈ S then k d else 0
    IntegrableOn (fun y ↦ symmetrizedKernel masked x y * W y) quadrant ∧
      (∫ y in S, k (x - y) * W y) = ∫ y in quadrant, symmetrizedKernel masked x y * W y := by
  intro masked
  have he : (fun y ↦ masked (x - y) * W y) = S.indicator (fun y ↦ k (x-y) * W y) := by
    funext y
    by_cases hy : y ∈ S <;> simp [masked, hy, Set.indicator]
  have hg := he ▸ hi.integrable_indicator hS
  refine ⟨integrableOn_symmetrizedKernel_mul x (ho 0) (ho 1) hg, ?_⟩
  have hl := integral_mul_eq_setIntegral_quadrant_symmetrizedKernel x (ho 0) (ho 1) hg
  rwa [he, integral_indicator hS] at hl

open Classical in
/-- An arbitrary measurable source window, including one crossing either wall, separates
from a folded principal value. Only the combined corrected exterior is asserted integrable. -/
theorem hasPrincipalValueAt_window_of_folded {k J W : ℝ^2 → ℝ} {S : Set (ℝ^2)}
    {x : ℝ^2} {v r : ℝ} (hS : MeasurableSet S) (hr : 0 < r) (hb : ball x r ⊆ S)
    (ho : ∀ i y, W (coordinateReflection i y) = -W y)
    (hi : ∀ᶠ ε : ℝ in 𝓝[>] 0, IntegrableOn (fun y ↦ k (x - y) * W y)
      (S ∩ {y | ε < ‖x - y‖}))
    (hcut : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntegrableOn (fun y ↦
      (symmetrizedKernel (diskTruncatedKernel k ε) x y - J y) * W y) quadrant)
    (ht : Tendsto (fun ε ↦ ∫ y in quadrant,
      (symmetrizedKernel (diskTruncatedKernel k ε) x y - J y) * W y) (𝓝[>] 0) (𝓝 v)) :
    let far := fun d ↦ if x - d ∈ S then 0 else k d
    let F := fun y ↦ (symmetrizedKernel far x y - J y) * W y
    IntegrableOn F quadrant ∧ HasPrincipalValueAt S (fun p y ↦ k (p - y)) W x
      (v - ∫ y in quadrant, F y) := by
  classical
  intro far F
  have ids : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntegrableOn F quadrant ∧
      (∫ y in quadrant, (symmetrizedKernel (diskTruncatedKernel k ε) x y - J y) * W y) -
        (∫ y in quadrant, F y) = principalValueTruncation S (fun p y ↦ k (p-y)) W x ε := by
    filter_upwards [hi, hcut, eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hr)]
      with ε hnear hfull hε
    let near := fun d ↦ if x - d ∈ S then diskTruncatedKernel k ε d else 0
    let E := S ∩ {y : ℝ^2 | ε < ‖x - y‖}
    have hE : MeasurableSet E := hS.inter (measurableSet_lt measurable_const
      (measurable_const.sub measurable_id).norm)
    let g := fun y ↦ near (x - y) * W y
    have heg : g = E.indicator (fun y ↦ k (x-y) * W y) := by
      funext y
      by_cases hs : y ∈ S <;> by_cases hd : ε < ‖x-y‖ <;>
        simp [g, near, E, diskTruncatedKernel, hs, hd, Set.indicator]
    have hg : Integrable g := heg ▸ hnear.integrable_indicator hE
    have hfold := integrableOn_symmetrizedKernel_mul x (ho 0) (ho 1) hg
    have hsplit (d : ℝ^2) : diskTruncatedKernel k ε d = near d + far d := by
      by_cases hd : x - d ∈ S
      · simp [near, far, hd]
      · have hh : r ≤ ‖d‖ := by
          by_contra! hc
          exact hd (hb (by simpa [Metric.mem_ball, dist_eq_norm] using hc))
        simp [near, far, hd, diskTruncatedKernel, hε.trans_le hh]
    have hp : (fun y ↦ (symmetrizedKernel (diskTruncatedKernel k ε) x y - J y) * W y) -
        (fun y ↦ symmetrizedKernel near x y * W y) = F := by
      funext y; simp only [Pi.sub_apply, F, symmetrizedKernel, hsplit]; ring
    have hf := integral_sub hfull hfold
    rw [← Pi.sub_def, hp] at hf
    have hn := integral_mul_eq_setIntegral_quadrant_symmetrizedKernel x (ho 0) (ho 1) hg
    change (∫ y, g y) = _ at hn
    rw [heg, integral_indicator hE] at hn
    exact ⟨hp ▸ hfull.sub hfold, by change _ = ∫ y in E, _; linarith only [hf, hn]⟩
  exact ⟨ids.exists.choose_spec.1, hi, (ht.sub tendsto_const_nhds).congr' (ids.mono fun _ h ↦ h.2)⟩

open Classical in
/-- Before any absolute values, the commutator and exterior give the full folded kernel
minus the folded, weighted near kernel. Each mask is attached to its own image. -/
theorem symmetrizedKernel_window_split (k w : ℝ^2 → ℝ) (S : Set (ℝ^2)) (x y : ℝ^2) :
    let near := fun d ↦ if x - d ∈ S then k d * (w x - w (x - d)) else 0
    let far := fun d ↦ if x - d ∈ S then 0 else k d
    let localK := fun d ↦ if x - d ∈ S then k d * w (x - d) else 0
    symmetrizedKernel near x y + w x * symmetrizedKernel far x y =
      w x * symmetrizedKernel k x y - symmetrizedKernel localK x y := by
  intro near far localK
  have h d : near d + w x * far d = w x * k d - localK d := by
    by_cases hd : x - d ∈ S
    · simp [near, far, localK, hd]; ring
    · simp [near, far, localK, hd, mul_comm]
  unfold symmetrizedKernel
  linear_combination h (x - y) - h (x - coordinateReflection 0 y) -
    h (x - coordinateReflection 1 y) + h (x + y)

open Classical in
/-- A source window inside the open quadrant has only its physical image at quadrant
source points. This statement does not require a kernel to be even or continuous. -/
theorem symmetrizedKernel_masked_inside (k w : ℝ^2 → ℝ) {S : Set (ℝ^2)} (hs : S ⊆ quadrant)
    (x : ℝ^2) {y : ℝ^2} (hy : y ∈ quadrant) :
    symmetrizedKernel (fun d ↦ if x - d ∈ S then k d * w (x - d) else 0) x y =
      S.indicator (fun z ↦ k (x - z) * w z) y := by
  have h₀ : coordinateReflection 0 y ∉ S := fun h ↦ by
    have hh := (hs h).1
    rw [coordinateReflection_apply_same] at hh
    linarith [hy.1]
  have h₁ : coordinateReflection 1 y ∉ S := fun h ↦ by
    have hh := (hs h).2
    rw [coordinateReflection_apply_same] at hh
    linarith [hy.2]
  have hn : -y ∉ S := fun h ↦ by
    have hh := (hs h).1
    rw [PiLp.neg_apply] at hh
    linarith [hy.1]
  by_cases hp : y ∈ S <;> simp [symmetrizedKernel, h₀, h₁, hn, hp]

end GreenFunction
