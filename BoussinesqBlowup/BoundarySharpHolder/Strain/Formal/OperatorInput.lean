import BoussinesqBlowup.BoundarySharpHolder.Strain.Formal.ControlPairing

/-!
# Using Part II's operator lemma for its chosen approximation

## Motivation
Does (2.19) have to hold for a linear extension chosen independently of the paper?

## The idea
Choose the extension of the actual mode integrals. Every source with a stream and finite
control pairs integrably with these kernels. Thus both observations of the physical remainder
are unchanged, without a finite-energy test on any evolved mode error.

## Main results
* `VelocityModeParameters.velocityCertificates_of_integral_rows` (construction): the four
  printed rows and the functional kernel budgets give the headline velocity certificate.

## Relations
Uses `integralApproximation_apply_of_control` and `integralApproximation_functional_of_energy`.

## What stays open
The inequalities are inputs for the same modes and tables, not consequences of their mere
existence or of the six sharp constants.
-/

open MeasureTheory
open scoped ENNReal

namespace Boussinesq.BoundaryBlowup.VelocityModeParameters

variable (p : VelocityModeParameters)

/-- Strain-free velocity minus the integral of the finite mode kernel, Part II (4.50). -/
noncomputable def integralRemainder (ω ψ : ℝ^2 → ℝ) (f : VelocityComponent) (x : ℝ^2) : ℝ :=
  strainFreeVelocity ψ f x - ∫ y in quadrant, ω y * ∑ i, p.kernel i y * p.mode i f x

/-- For the constructed approximation, Part II Lemma 2.3 and the prices of (5.66) give H3.
The global and localized inputs concern the integral itself. Apply its identity on the full
control domain at each endpoint; the finite-energy identity is needed only for the functional. -/
theorem velocityCertificates_of_integral_rows (b : VelocityBudget p.integralApproximation)
    (hk : ∀ i, ∫⁻ y in quadrant, ENNReal.ofReal (|p.kernel i y| / functionalWeight y) ≤
      ENNReal.ofReal (b.functional i))
    (globalSup : ∀ (f : VelocityComponent) (k : Fin 3) (ω ψ : ℝ^2 → ℝ),
      IsTangentiallyOdd ω → IsHalfPlaneStream ω ψ →
      let V := velocityControl (b.supGamma k) f.holderSwitch (velocityNormWeight k) ω quadrant
        upperHalfPlane
      V < ⊤ → ∀ x ∈ quadrant,
        ENNReal.ofReal |f.supWeight x * p.integralRemainder ω ψ f x| ≤
          ENNReal.ofReal (b.sup f k x) * V)
    (globalHolder : ∀ (f : VelocityComponent) (k : Fin 3) (ω ψ : ℝ^2 → ℝ),
      IsTangentiallyOdd ω → IsHalfPlaneStream ω ψ →
      let V := velocityControl b.gamma f.holderSwitch (velocityNormWeight k) ω quadrant
        upperHalfPlane
      V < ⊤ → ∀ x ∈ quadrant,
        ∀ (i : Fin 2) z, z ∈ quadrant → x i.rev = z i.rev → x ≠ z →
          ENNReal.ofReal (|f.seminormWeight x * p.integralRemainder ω ψ f x -
            f.seminormWeight z * p.integralRemainder ω ψ f z| / ‖x - z‖ ^ (1 / 2 : ℝ)) ≤
            ENNReal.ofReal (b.holder f k i x z) * V)
    (localRows : ∀ (f : VelocityComponent) (ω ψ : ℝ^2 → ℝ),
      IsTangentiallyOdd ω → IsHalfPlaneStream ω ψ →
      velocityControl b.gamma f.holderSwitch ellipticWeight ω quadrant upperHalfPlane < ⊤ →
      ∀ x ∈ quadrant, ENNReal.ofReal |f.supWeight x * p.integralRemainder ω ψ f x| ≤
        ∑ j, ENNReal.ofReal (b.localSup f j x) *
          supNormOn (b.region j x) (fun y ↦ ω y * ellipticWeight y) +
        ENNReal.ofReal (b.localSupSingular f x) *
          velocityControl b.gamma f.holderSwitch 0 ω ∅ (b.singularRegion x) ∧
        ∀ (i : Fin 2) z, z ∈ quadrant → x i.rev = z i.rev → x ≠ z →
          ENNReal.ofReal (|f.seminormWeight x * p.integralRemainder ω ψ f x -
            f.seminormWeight z * p.integralRemainder ω ψ f z| / ‖x - z‖ ^ (1 / 2 : ℝ)) ≤
          ∑ j, ENNReal.ofReal (b.localHolder f i j x z) *
            supNormOn (b.holderRegion j x z) (fun y ↦ ω y * ellipticWeight y) +
          ENNReal.ofReal (b.localHolderSingular f i x z) *
            velocityControl b.gamma f.holderSwitch 0 ω ∅ (b.holderSingularRegion x z)) :
    VelocityCertificates p.integralApproximation b := by
  have eqRow {ω ψ : ℝ^2 → ℝ} {k : Fin 3} {f : VelocityComponent} {γ : Fin 2 → ℝ}
      (hs : IsHalfPlaneStream ω ψ)
      (hc : velocityControl γ f.holderSwitch (velocityNormWeight k) ω quadrant
        upperHalfPlane < ⊤) : p.integralApproximation.remainder ω ψ f = p.integralRemainder ω ψ f :=
    funext fun x ↦ congrArg (strainFreeVelocity ψ f x - ·)
      (p.integralApproximation_apply_of_control hs hc hk f x)
  exact {
    kernel_le := hk
    functional_eq := fun i _ _ he ↦ p.integralApproximation_functional_of_energy i (hk i) he
    sup := fun f k ω ψ ho hs hc x hx ↦ eqRow hs hc ▸ globalSup f k ω ψ ho hs hc x hx
    holder := fun f k i ω ψ ho hs hc x hx z hz hd hn ↦ eqRow hs hc ▸
      globalHolder f k ω ψ ho hs hc x hx i z hz hd hn
    localSup := fun f ω ψ ho hs _ hc x hx ↦ eqRow (k := 2) hs hc ▸
      (localRows f ω ψ ho hs hc x hx).1
    localHolder := fun f i ω ψ ho hs _ hc x hx z hz hd hn ↦ eqRow (k := 2) hs hc ▸
      (localRows f ω ψ ho hs hc x hx).2 i z hz hd hn }

end Boussinesq.BoundaryBlowup.VelocityModeParameters
