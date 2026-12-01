/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Panels.Curvature
public import DeGregorio.Stability.Nonlocal.Canonical.Curvature.InteriorCells

/-!
# Third velocity derivative with all spline boundary terms

The second spline jets need not match at the knots. Differentiating their
logarithmic panels therefore keeps every boundary logarithm. The outer slope
term also contributes a rational function. This identity is valid for arbitrary
nodal slopes and does not impose the exact spline equations on rounded data.
-/

@[expose] public section

noncomputable section

open Filter Set PDE.Analysis CAS.Splines
open CAS.Analysis
open DeGregorio.Profiles
open DeGregorio.Stability.Nonlocal.Canonical.Curvature
  (referencePanel_ne_knot neg_referencePanel_ne_knot)
open scoped Topology Polynomial

namespace DeGregorio.Certificates.Residual

/-- The even logarithmic convolution of the piecewise constant third spline jet. -/
def velocityThirdSource (slopes : Fin 8001 → ℝ) (x : ℝ) : ℝ :=
  ∑ i : Fin 8000,
    (polynomialLogPanel (profilePanel slopes i).derivative.derivative.derivative
        (referenceMesh.panelLeft i) (referenceMesh.panelRight i) x +
      polynomialLogPanel (profilePanel slopes i).derivative.derivative.derivative
        (referenceMesh.panelLeft i) (referenceMesh.panelRight i) (-x))

/-- Boundary logarithms from the second jets, together with the outer slope's rational term. -/
def velocityThirdBoundary (slopes : Fin 8001 → ℝ) (x : ℝ) : ℝ :=
  (∑ i : Fin 8000,
    ((profilePanel slopes i).derivative.derivative.eval (referenceMesh.panelLeft i) *
        (Real.log (x - referenceMesh.panelLeft i) + Real.log (-x - referenceMesh.panelLeft i)) -
      (profilePanel slopes i).derivative.derivative.eval (referenceMesh.panelRight i) *
        (Real.log (x - referenceMesh.panelRight i) + Real.log (-x - referenceMesh.panelRight i)))) +
    slopes (Fin.last 8000) * (1 / (x + 10) - 1 / (x - 10))

private theorem hasDerivAt_odd_log_panel (p : ℝ[X]) (hp : p.natDegree ≤ 2)
    (a b x : ℝ) (ha : x ≠ a) (hb : x ≠ b) (hna : -x ≠ a) (hnb : -x ≠ b) :
    HasDerivAt (fun y ↦ polynomialLogPanel p a b y - polynomialLogPanel p a b (-y))
      (polynomialLogPanel p.derivative a b x + polynomialLogPanel p.derivative a b (-x) +
        (p.eval a * (Real.log (x - a) + Real.log (-x - a)) -
          p.eval b * (Real.log (x - b) + Real.log (-x - b)))) x := by
  have hn := (hasDerivAt_polynomialLogPanel p hp a b (-x) hna hnb).comp x
    (hasDerivAt_id x).neg
  have h := (hasDerivAt_polynomialLogPanel p hp a b x ha hb).sub hn
  convert h using 1 <;> cas

/-- The ordinary third velocity derivative retains every boundary contribution. -/
theorem hasDerivAt_velocityCurvature (slopes : Fin 8001 → ℝ) (i : Fin 8000) {x : ℝ}
    (hx : x ∈ Ioo (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
    HasDerivAt (deriv (deriv (interpolatedVelocity slopes)))
      ((velocityThirdSource slopes x + velocityThirdBoundary slopes x) / Real.pi) x := by
  let q (j : Fin 8000) := (profilePanel slopes j).derivative.derivative
  let l (y : ℝ) := ∑ j : Fin 8000,
    (polynomialLogPanel (q j) (referenceMesh.panelLeft j) (referenceMesh.panelRight j) y -
      polynomialLogPanel (q j) (referenceMesh.panelLeft j) (referenceMesh.panelRight j) (-y))
  have hp (j : Fin 8000) : (q j).natDegree ≤ 2 := by
    have h : (profilePanel slopes j).natDegree ≤ 3 :=
      ((referenceInput slopes).polynomialData referenceMesh).degree_le j
    have h₁ := (profilePanel slopes j).natDegree_derivative_le
    have h₂ := (profilePanel slopes j).derivative.natDegree_derivative_le
    dsimp only [q]
    omega
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦
    hasDerivAt_odd_log_panel (q j) (hp j) _ _ x
      (referencePanel_ne_knot i hx j.castSucc) (referencePanel_ne_knot i hx j.succ)
      (neg_referencePanel_ne_knot i hx j.castSucc) (neg_referencePanel_ne_knot i hx j.succ))
  have hxminus : x - 10 ≠ 0 := sub_ne_zero.mpr (by
    simpa only [referenceMesh_endpoints.2] using referencePanel_ne_knot i hx (Fin.last 8000))
  have hxplus : x + 10 ≠ 0 := by
    have h := neg_referencePanel_ne_knot i hx (Fin.last 8000)
    rw [referenceMesh_endpoints.2] at h
    intro he
    apply h
    linarith
  have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (y + 10) - Real.log (y - 10))
      (1 / (x + 10) - 1 / (x - 10)) x := by
    have hp : HasDerivAt (fun y : ℝ ↦ Real.log (y + 10)) (1 / (x + 10)) x := by
      simpa only [one_div, id_eq] using ((hasDerivAt_id x).add_const 10).log hxplus
    have hm : HasDerivAt (fun y : ℝ ↦ Real.log (y - 10)) (1 / (x - 10)) x := by
      simpa only [one_div, id_eq] using ((hasDerivAt_id x).sub_const 10).log hxminus
    exact hp.sub hm
  have h := (hsum.add (hlog.const_mul (slopes (Fin.last 8000)))).div_const Real.pi
  have heq : deriv (deriv (interpolatedVelocity slopes)) =ᶠ[𝓝 x]
      (fun y ↦ (l y + slopes (Fin.last 8000) *
        (Real.log (y + 10) - Real.log (y - 10))) / Real.pi) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    have hu : deriv (interpolatedVelocity slopes) = hilbertPV (interpolatedProfile slopes) :=
      funext fun z ↦ (hasDerivAt_interpolatedVelocity slopes z).deriv
    rw [hu, (hasDerivAt_hilbertPV_interpolatedProfile slopes y
      (referencePanel_ne_knot i hy) (neg_referencePanel_ne_knot i hy)).deriv]
    dsimp only [l, q]
    cas
  apply HasDerivAt.congr_of_eventuallyEq (f := fun y ↦
    (l y + slopes (Fin.last 8000) *
      (Real.log (y + 10) - Real.log (y - 10))) / Real.pi) _ heq
  convert h using 1
  · rfl
  · simp only [Finset.sum_add_distrib, velocityThirdSource, velocityThirdBoundary, q, add_assoc]
    rfl

end DeGregorio.Certificates.Residual
