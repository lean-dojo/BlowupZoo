/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Panels.Curvature
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# The canonical velocity curvature at every interior knot

The finite log-panel formula is continuous away from the two support
endpoints. The existing differentiation formula excludes the spline knots.
One-sided derivative extension removes those finite exclusions, so the
curvature sampled by the fine comparison mesh is the same continuous
function at every interior point.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Stability.Refined.Canonical

open PDE.Analysis CAS.Splines Profiles Certificates.Residual Set Filter
open CAS.Analysis
open scoped Topology Polynomial

local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes

/-- The finite canonical curvature formula, including the support-slope logarithm. -/
def curvatureFormula (x : ℝ) : ℝ :=
  Real.pi⁻¹ *
    ((∑ i : Fin 8000,
      (polynomialLogPanel (profilePanel exactSlopes i).derivative.derivative
        (referenceMesh.panelLeft i) (referenceMesh.panelRight i) x -
      polynomialLogPanel (profilePanel exactSlopes i).derivative.derivative
        (referenceMesh.panelLeft i) (referenceMesh.panelRight i) (-x))) +
    exactSlopes (Fin.last 8000) * (Real.log (x + 10) - Real.log (x - 10)))

private theorem continuous_quadraticLogEndpoint (a b c t : ℝ) :
    Continuous (quadraticLogEndpoint a b c t) := by
  have h0 := continuous_logMonomialPrimitive 0
  have h1 := continuous_logMonomialPrimitive 1
  have h2 := continuous_logMonomialPrimitive 2
  unfold quadraticLogEndpoint
  fun_prop

private theorem continuous_panel (i : Fin 8000) :
    Continuous (polynomialLogPanel (profilePanel exactSlopes i).derivative.derivative
      (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) := by
  let p := (profilePanel exactSlopes i).derivative.derivative
  have hp1 : (profilePanel exactSlopes i).derivative.natDegree ≤ 2 :=
    (profilePanel exactSlopes i).natDegree_derivative_le.trans
      (Nat.sub_le_sub_right
        (((referenceInput exactSlopes).polynomialData referenceMesh).degree_le i) 1)
  have hp2 := (profilePanel exactSlopes i).derivative.natDegree_derivative_le
  have hp : p.natDegree ≤ 2 := by
    dsimp only [p]
    omega
  have heq : polynomialLogPanel p (referenceMesh.panelLeft i) (referenceMesh.panelRight i) =
      fun x ↦ quadraticLogEndpoint (p.coeff 0) (p.coeff 1) (p.coeff 2)
        (referenceMesh.panelRight i) x -
      quadraticLogEndpoint (p.coeff 0) (p.coeff 1) (p.coeff 2)
        (referenceMesh.panelLeft i) x :=
    funext (polynomialLogPanel_eq_quadratic p hp _ _)
  rw [heq]
  exact (continuous_quadraticLogEndpoint _ _ _ _).sub
    (continuous_quadraticLogEndpoint _ _ _ _)

/-- Every log-panel term is continuous, including at the canonical spline knots. -/
private theorem continuousAt_curvatureFormula {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) :
    ContinuousAt curvatureFormula x := by
  have hsum : Continuous (fun x : ℝ ↦ ∑ i : Fin 8000,
      (polynomialLogPanel (profilePanel exactSlopes i).derivative.derivative
        (referenceMesh.panelLeft i) (referenceMesh.panelRight i) x -
      polynomialLogPanel (profilePanel exactSlopes i).derivative.derivative
        (referenceMesh.panelLeft i) (referenceMesh.panelRight i) (-x))) :=
    continuous_finsetSum _ fun i _ ↦
      (continuous_panel i).sub ((continuous_panel i).comp continuous_neg)
  have hp : x + 10 ≠ 0 := by linarith [hx.1]
  have hm : x - 10 ≠ 0 := sub_ne_zero.mpr hx.2.ne
  have hlog := ((continuousAt_id.add_const 10).log hp).sub
    ((continuousAt_id.sub_const 10).log hm)
  exact (hsum.continuousAt.add (hlog.const_mul _)).const_mul _

private theorem eventually_ne_knots (x : ℝ) :
    ∀ᶠ y in 𝓝[≠] x, ∀ i : Fin 8001, y ≠ referenceMesh.knot i := by
  rw [Filter.eventually_all]
  intro i
  by_cases hi : x = referenceMesh.knot i
  · filter_upwards [self_mem_nhdsWithin] with y hy
    simpa only [mem_compl_iff, mem_singleton_iff, hi] using hy
  · exact eventually_ne_nhdsWithin hi

/-- The exact velocity derivative differentiates to the panel formula at every interior point. -/
private theorem hasDerivAt_velocity_deriv {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) :
    HasDerivAt (deriv u₀) (curvatureFormula x) x := by
  let s := Ioo (0 : ℝ) 10 \ range referenceMesh.knot
  have hs : s ∈ 𝓝[≠] x := by
    have hi : Ioo (0 : ℝ) 10 ∈ 𝓝[≠] x :=
      mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hx)
    filter_upwards [hi, eventually_ne_knots x] with y hy hk
    refine ⟨hy, ?_⟩
    rintro ⟨i, rfl⟩
    exact hk i rfl
  have hd (y : ℝ) (hy : y ∈ s) :
      HasDerivAt (deriv u₀) (curvatureFormula y) y := by
    have hk : ∀ i, y ≠ referenceMesh.knot i := by
      intro i heq
      exact hy.2 ⟨i, heq.symm⟩
    have hneg : ∀ i, -y ≠ referenceMesh.knot i := by
      intro i
      have hi : 0 ≤ referenceMesh.knot i := by
        change 0 ≤ (i.val : ℝ) / 800
        positivity
      linarith [hy.1.1]
    have heq : deriv u₀ = hilbertPV f₀ :=
      funext fun z ↦ (hasDerivAt_interpolatedVelocity exactSlopes z).deriv
    rw [heq]
    exact hasDerivAt_hilbertPV_interpolatedProfile exactSlopes y hk hneg
  have hdiff : DifferentiableOn ℝ (deriv u₀) s :=
    fun y hy ↦ (hd y hy).differentiableAt.differentiableWithinAt
  have hc : ContinuousAt (deriv u₀) x :=
    (contDiff_one_interpolatedVelocity exactSlopes).continuous_deriv_one.continuousAt
  have hlim : Tendsto (deriv (deriv u₀)) (𝓝[≠] x) (𝓝 (curvatureFormula x)) := by
    apply ((continuousAt_curvatureFormula hx).tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [hs] with y hy
    exact (hd y hy).deriv.symm
  have hrfilter : 𝓝[>] x ≤ 𝓝[≠] x :=
    nhdsWithin_mono _ fun y hy ↦ ne_of_gt hy
  have hlfilter : 𝓝[<] x ≤ 𝓝[≠] x :=
    nhdsWithin_mono _ fun y hy ↦ ne_of_lt hy
  have hr := hasDerivWithinAt_Ici_of_tendsto_deriv hdiff hc.continuousWithinAt
    (hrfilter hs) (hlim.mono_left hrfilter)
  have hl := hasDerivWithinAt_Iic_of_tendsto_deriv hdiff hc.continuousWithinAt
    (hlfilter hs) (hlim.mono_left hlfilter)
  simpa using hl.union hr

/-- The sampled canonical curvature equals the continuous log-panel formula, also at knots. -/
theorem velocity_curvature_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10) :
    deriv (deriv u₀) x = curvatureFormula x :=
  (hasDerivAt_velocity_deriv hx).deriv

/-- The canonical velocity curvature is continuous on the whole open support. -/
theorem continuousOn_velocity_curvature :
    ContinuousOn (deriv (deriv u₀)) (Ioo (0 : ℝ) 10) := by
  have hc : ContinuousOn curvatureFormula (Ioo (0 : ℝ) 10) :=
    fun _ hx ↦ (continuousAt_curvatureFormula hx).continuousWithinAt
  exact hc.congr fun _ hx ↦ velocity_curvature_eq hx

end DeGregorio.Stability.Refined.Canonical
