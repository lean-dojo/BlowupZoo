/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.CurvatureKnots
public import DeGregorio.Profiles.EnergyWeights.Comparison
public import DeGregorio.Certificates.ProfileFactors.Signs

/-!
# Differentiating the canonical velocity curvature

The exact C² equations cancel every interior second-jet boundary term.
The natural origin row cancels the first boundary term. The final second
jet remains: the prescribed backward-difference slope does not impose a
natural condition at ten.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Stability.Refined.Canonical

open PDE.Analysis CAS.Splines Profiles Certificates.Residual Set Filter
open CAS.Analysis
open _root_.DeGregorio.LinearStability
open scoped Topology
open scoped Polynomial

local notation "p" => profilePanel exactSlopes
local notation "f₀" => interpolatedProfile exactSlopes
local notation "u₀" => interpolatedVelocity exactSlopes
local notation "ψ" => derivativeEnergyWeight 10 f₀

/-- The shared canonical second jet, using the incoming polynomial at the last knot. -/
def secondJet (k : Fin 8001) : ℝ :=
  if hk : k.val < 8000 then
    (p ⟨k.val, hk⟩).derivative.derivative.eval (referenceMesh.knot k)
  else
    (p (Fin.last 7999)).derivative.derivative.eval (referenceMesh.knot k)

/-- The left second jet is the prescribed shared knot value. -/
private theorem secondJet_left (i : Fin 8000) :
    (p i).derivative.derivative.eval (referenceMesh.panelLeft i) = secondJet i.castSucc := by
  simp only [secondJet, Fin.val_castSucc, i.isLt, ↓reduceDIte]
  rfl

/-- C² matching identifies every right second jet, including the final endpoint value. -/
theorem secondJet_right (i : Fin 8000) :
    (p i).derivative.derivative.eval (referenceMesh.panelRight i) = secondJet i.succ := by
  by_cases hi : i.val + 1 < 8000
  · have hm := ((referenceInput exactSlopes).toC2Spline referenceMesh
      c2SlopeEquations_exactSlopes).matchesJets i hi 2 (by norm_num)
    simpa only [secondJet, Fin.val_succ, hi, ↓reduceDIte,
      polynomialJet_succ, polynomialJet_zero, HermiteData.toC2Spline,
      StrictKnotMesh.rightNeighbor, StrictKnotMesh.panelRight, profilePanel] using hm
  · have heq : i = Fin.last 7999 := by
      apply Fin.ext
      simp only [Fin.val_last]
      omega
    subst i
    simp only [secondJet, Fin.val_succ, Fin.val_last, Nat.reduceAdd, lt_self_iff_false,
      ↓reduceDIte]
    rfl

/-- The natural first row is exactly the vanishing of the first shared second jet. -/
private theorem secondJet_zero : secondJet 0 = 0 := by
  have h := (referenceInput exactSlopes).second_origin_eq_zero referenceMesh
    naturalOriginRow_exactSlopes
  simpa only [secondJet, Fin.val_zero, Nat.ofNat_pos, ↓reduceDIte,
    polynomialJet_succ, polynomialJet_zero, StrictKnotMesh.panelLeft, profilePanel,
    Fin.castSucc_zero, Fin.mk_zero] using h

/-- The curvature derivative contains the final second-jet logarithm and slope rational term. -/
def curvatureDerivFormula (x : ℝ) : ℝ :=
  Real.pi⁻¹ *
    ((∑ i : Fin 8000,
      (polynomialLogPanel (p i).derivative.derivative.derivative
        (referenceMesh.panelLeft i) (referenceMesh.panelRight i) x +
      polynomialLogPanel (p i).derivative.derivative.derivative
        (referenceMesh.panelLeft i) (referenceMesh.panelRight i) (-x))) -
    secondJet (Fin.last 8000) * (Real.log (x + 10) + Real.log (x - 10)) +
    exactSlopes (Fin.last 8000) * ((x + 10)⁻¹ - (x - 10)⁻¹))

private theorem secondPanel_degree (i : Fin 8000) :
    (p i).derivative.derivative.natDegree ≤ 2 := by
  have h0 := ((referenceInput exactSlopes).polynomialData referenceMesh).degree_le i
  have h1 := (p i).natDegree_derivative_le
  have h2 := (p i).derivative.natDegree_derivative_le
  change (p i).natDegree ≤ 3 at h0
  omega

private theorem hasDerivAt_second_log_sum (x : ℝ)
    (hx : ∀ k, x ≠ referenceMesh.knot k) (hneg : ∀ k, -x ≠ referenceMesh.knot k) :
    HasDerivAt
      (fun z ↦ ∑ i : Fin 8000,
        (polynomialLogPanel (p i).derivative.derivative
          (referenceMesh.panelLeft i) (referenceMesh.panelRight i) z -
        polynomialLogPanel (p i).derivative.derivative
          (referenceMesh.panelLeft i) (referenceMesh.panelRight i) (-z)))
      ((∑ i : Fin 8000,
        (polynomialLogPanel (p i).derivative.derivative.derivative
          (referenceMesh.panelLeft i) (referenceMesh.panelRight i) x +
        polynomialLogPanel (p i).derivative.derivative.derivative
          (referenceMesh.panelLeft i) (referenceMesh.panelRight i) (-x))) -
        secondJet (Fin.last 8000) * (Real.log (x + 10) + Real.log (x - 10))) x := by
  let B (k : Fin 8001) :=
    secondJet k * (Real.log (x + referenceMesh.knot k) + Real.log (x - referenceMesh.knot k))
  have hd (i : Fin 8000) :
      HasDerivAt
        (fun z ↦ polynomialLogPanel (p i).derivative.derivative
          (referenceMesh.panelLeft i) (referenceMesh.panelRight i) z -
        polynomialLogPanel (p i).derivative.derivative
          (referenceMesh.panelLeft i) (referenceMesh.panelRight i) (-z))
        ((polynomialLogPanel (p i).derivative.derivative.derivative
          (referenceMesh.panelLeft i) (referenceMesh.panelRight i) x +
        polynomialLogPanel (p i).derivative.derivative.derivative
          (referenceMesh.panelLeft i) (referenceMesh.panelRight i) (-x)) +
          (B i.castSucc - B i.succ)) x := by
    have h₁ := hasDerivAt_polynomialLogPanel (p i).derivative.derivative
      (secondPanel_degree i) (referenceMesh.panelLeft i) (referenceMesh.panelRight i) x
      (hx i.castSucc) (hx i.succ)
    have h₂ := (hasDerivAt_polynomialLogPanel (p i).derivative.derivative
      (secondPanel_degree i) (referenceMesh.panelLeft i) (referenceMesh.panelRight i) (-x)
      (hneg i.castSucc) (hneg i.succ)).comp x (hasDerivAt_neg x)
    convert h₁.sub h₂ using 1
    · funext z
      rfl
    · rw [secondJet_left, secondJet_right]
      simp only [B, StrictKnotMesh.panelLeft, StrictKnotMesh.panelRight]
      rw [show -x - referenceMesh.knot i.castSucc = -(x + referenceMesh.knot i.castSucc) by cas,
        show -x - referenceMesh.knot i.succ = -(x + referenceMesh.knot i.succ) by cas,
        Real.log_neg_eq_log, Real.log_neg_eq_log]
      cas
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hd i)
  have ht : (∑ i : Fin 8000, (B i.castSucc - B i.succ)) = -B (Fin.last 8000) := by
    have h₁ := Fin.sum_univ_succ B
    have h₂ := Fin.sum_univ_castSucc B
    have h₀ : B 0 = 0 := by simp [B, secondJet_zero]
    rw [Finset.sum_sub_distrib]
    linarith
  rw [Finset.sum_add_distrib, ht] at hs
  simpa only [B, referenceMesh_endpoints.2, sub_eq_add_neg] using hs

/-- The canonical curvature formula differentiates away from the reflected spline knots. -/
private theorem hasDerivAt_curvatureFormula_of_ne_knots (x : ℝ)
    (hx : ∀ k, x ≠ referenceMesh.knot k) (hneg : ∀ k, -x ≠ referenceMesh.knot k) :
    HasDerivAt curvatureFormula (curvatureDerivFormula x) x := by
  have hplus : x + 10 ≠ 0 := by
    have h := hneg (Fin.last 8000)
    rw [referenceMesh_endpoints.2] at h
    contrapose h
    linarith
  have hminus : x - 10 ≠ 0 := sub_ne_zero.mpr
    (by simpa only [referenceMesh_endpoints.2] using hx (Fin.last 8000))
  have hlog : HasDerivAt (fun z : ℝ ↦ Real.log (z + 10) - Real.log (z - 10))
      ((x + 10)⁻¹ - (x - 10)⁻¹) x := by
    cas
  exact ((hasDerivAt_second_log_sum x hx hneg).add
    (hlog.const_mul (exactSlopes (Fin.last 8000)))).const_mul Real.pi⁻¹

/-- The third velocity derivative is the canonical formula throughout each open spline panel. -/
private theorem hasDerivAt_velocity_curvature_of_ne_knots {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 10)
    (hk : ∀ k, x ≠ referenceMesh.knot k) :
    HasDerivAt (deriv (deriv u₀)) (curvatureDerivFormula x) x := by
  have hneg : ∀ k, -x ≠ referenceMesh.knot k := by
    intro k
    have hnonneg : 0 ≤ referenceMesh.knot k := by
      change 0 ≤ (k.val : ℝ) / 800
      positivity
    linarith [hx.1]
  apply (hasDerivAt_curvatureFormula_of_ne_knots x hk hneg).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact velocity_curvature_eq hy

/-- The exact derivative of the function sampled by K, away from the coarse spline knots. -/
theorem hasDerivAt_weighted_curvature_of_ne_knots {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 10) (hk : ∀ k, x ≠ referenceMesh.knot k) :
    HasDerivAt (fun y ↦ deriv (deriv u₀) y * ψ y)
      (curvatureDerivFormula x * ψ x + curvatureFormula x * deriv ψ x) x := by
  have h := (hasDerivAt_velocity_curvature_of_ne_knots hx hk).fun_mul
    (hasDerivAt_derivativeEnergyWeight_exactSlopes hx)
  simpa only [velocity_curvature_eq hx] using h

end DeGregorio.Stability.Refined.Canonical
