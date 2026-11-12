/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Hypotheses
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# The meridional half-plane and the velocity law interface

The ring equations live on the meridional half-plane with coordinates `(z, r - r₀)`: slot 0 is the
height and slot 1 the radial offset from the ring radius `r₀`, so the distance to the axis is
`rr r₀ x = r₀ + x 1` and the half-plane `halfPlane r₀` is where it is positive. We define the
stream-function velocity `streamVel`, the operator `Lop` with `-Lop Ψ = r ω`, admissible sources
`AdmSrc`, and the swirl and vorticity residuals `resGam` and `resOm` of a pair `(Γ, ω)`.

`KaxiFacts r₀ K` is the interface every velocity law `K` of the ring tower must satisfy. Its derived
facts `KaxiFacts.curl_eq` and `KaxiFacts.div_eq` say that `K f` has vorticity `f` and divergence
`-(K f)_r / r`, the half-plane form of incompressibility in space.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring3D

/-- The meridional half-plane `{x | -r₀ < x 1}`, the points at positive distance from the axis. -/
@[expose] def halfPlane (r₀ : ℝ) : Set R2 := {x | -r₀ < x 1}

/-- The distance to the axis of the meridional point `x`, namely `r₀ + x 1`. -/
@[expose] def rr (r₀ : ℝ) (x : R2) : ℝ := r₀ + x 1

/-- The operator `∂_r² Ψ - r⁻¹ ∂_r Ψ + ∂_z² Ψ` on the half-plane. A stream function `Ψ` gives a
velocity of vorticity `f` exactly when `-Lop r₀ Ψ = r f`. -/
@[expose] def Lop (r₀ : ℝ) (Ψ : R2 → ℝ) (x : R2) : ℝ :=
  pd 1 (pd 1 Ψ) x - (rr r₀ x)⁻¹ * pd 1 Ψ x + pd 0 (pd 0 Ψ) x

/-- The meridional velocity of a stream function: `-(1/r)` times the rotated gradient of `Ψ`, so
that `v_z = ∂_r Ψ / r` and `v_r = -∂_z Ψ / r`. -/
@[expose] def streamVel (r₀ : ℝ) (Ψ : R2 → ℝ) (x : R2) : R2 := -((rr r₀ x)⁻¹) • perpGrad Ψ x

/-- An admissible source: smooth, compactly supported, with support inside the half-plane. -/
@[expose] def AdmSrc (r₀ : ℝ) (f : R2 → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ halfPlane r₀

/-- The swirl residual `∂_t Γ + (K ω) · ∇Γ` of a pair `(Γ, ω)` under the velocity law `K`. -/
@[expose] def resGam (K : (R2 → ℝ) → (R2 → R2)) (Γ Om : ℝ → R2 → ℝ) (t : ℝ) (x : R2) : ℝ :=
  pdt Γ t x + advect (K (Om t)) (Γ t) x

/-- The vorticity residual `∂_t ω + v · ∇ω - (v_r / r) ω - r⁻³ ∂_z (Γ²)` with `v = K ω`: transport,
stretching and the swirl torque. -/
@[expose] def resOm (r₀ : ℝ) (K : (R2 → ℝ) → (R2 → R2)) (Γ Om : ℝ → R2 → ℝ) (t : ℝ) (x : R2) : ℝ :=
  pdt Om t x + advect (K (Om t)) (Om t) x - (K (Om t) x 1 / rr r₀ x) * Om t x
    - (rr r₀ x)⁻¹ ^ 3 * pd 0 (fun y ↦ (Γ t y) ^ 2) x

/-- The properties of a meridional velocity law `K` that the ring tower uses: linearity on
admissible sources, smoothness on the half-plane, a stream function with `-Lop Ψ = r f`, `C^j`
bounds, a representation formula, a sup bound and smooth dependence on a time parameter. -/
structure KaxiFacts (r₀ : ℝ) (K : (R2 → ℝ) → (R2 → R2)) : Prop where
  /-- `K` is linear on admissible sources. -/
  linear : ∀ f g : R2 → ℝ, ∀ a b : ℝ, AdmSrc r₀ f → AdmSrc r₀ g →
    K (a • f + b • g) = a • K f + b • K g
  /-- `K f` is smooth on the half-plane for every admissible source `f`. -/
  smooth : ∀ f : R2 → ℝ, AdmSrc r₀ f → ContDiffOn ℝ ∞ (K f) (halfPlane r₀)
  /-- `K f` is the velocity of a stream function `Ψ`, smooth on the half-plane, with
  `-Lop r₀ Ψ = r f`. -/
  stream : ∀ f : R2 → ℝ, AdmSrc r₀ f → ∃ Ψ : R2 → ℝ, ContDiffOn ℝ ∞ Ψ (halfPlane r₀) ∧
    (∀ x ∈ halfPlane r₀, K f x = streamVel r₀ Ψ x) ∧
    (∀ x ∈ halfPlane r₀, -Lop r₀ Ψ x = rr r₀ x * f x)
  /-- For sources supported in a disc of radius `R₀ < r₀`, each `C^j` norm of `K f` on the
  half-plane is bounded by a constant times the `C^j` norm of `f`. -/
  cbound : ∀ R₀ : ℝ, R₀ < r₀ → ∀ j : ℕ, ∃ C : ℝ≥0, ∀ f : R2 → ℝ,
    IsSmoothSupportedIn (closedBall (0 : R2) R₀) f → ∀ i : Fin 2,
      Analysis.cnormOn (halfPlane r₀) j (fun x ↦ K f x i) ≤ C * cnorm j f
  /-- The same `C^j` bound for `K (h / r)` in terms of the `C^j` norm of `h`. -/
  cbound_div : ∀ R₀ : ℝ, R₀ < r₀ → ∀ j : ℕ, ∃ C : ℝ≥0, ∀ h : R2 → ℝ,
    IsSmoothSupportedIn (closedBall (0 : R2) R₀) h → ∀ i : Fin 2,
      Analysis.cnormOn (halfPlane r₀) j (fun x ↦ K (fun y ↦ h y / rr r₀ y) x i) ≤ C * cnorm j h
  /-- For an admissible stream function `Ψ`, `K` applied to `-Lop Ψ / r` gives back the velocity of
  `Ψ`. -/
  rep : ∀ Ψ : R2 → ℝ, AdmSrc r₀ Ψ →
    ∀ x ∈ halfPlane r₀, K (fun y ↦ -((rr r₀ y)⁻¹ * Lop r₀ Ψ y)) x = streamVel r₀ Ψ x
  /-- For sources supported in a disc of radius `R₀ < r₀`, `|f| ≤ M` gives `‖K f‖ ≤ C M` on the
  half-plane. -/
  sup_le : ∀ R₀ : ℝ, R₀ < r₀ → ∃ C : ℝ, ∀ f : R2 → ℝ,
    IsSmoothSupportedIn (closedBall (0 : R2) R₀) f →
    ∀ M : ℝ, (∀ y, |f y| ≤ M) → ∀ x ∈ halfPlane r₀, ‖K f x‖ ≤ C * M
  /-- For a vorticity smooth in `(t, x)` and supported in a fixed disc, `K ω` is smooth in `(t, x)`
  on `[0, T) × halfPlane r₀` and commutes with the time derivative. -/
  param : ∀ (T R₀ : ℝ), R₀ < r₀ → ∀ Om : ℝ → R2 → ℝ,
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ Om z.1 z.2) (Ico 0 T ×ˢ univ) →
    (∀ t ∈ Ico 0 T, tsupport (Om t) ⊆ closedBall (0 : R2) R₀) →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ K (Om z.1) z.2) (Ico 0 T ×ˢ halfPlane r₀) ∧
      ∀ t ∈ Ico 0 T, ∀ x ∈ halfPlane r₀, ∀ i : Fin 2,
        pdt (fun τ y ↦ K (Om τ) y i) t x = K (fun y ↦ pdt Om t y) x i

/-- The half-plane is open. -/
theorem s_cyl_4_aux_ce_open (r₀ : ℝ) : IsOpen (halfPlane r₀) := by
  have hc : Continuous (fun x : R2 ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).continuous
  exact isOpen_lt continuous_const hc

/-- A partial derivative of a function smooth on an open set is smooth on that set. -/
private theorem s_cyl_4_aux_ce_pdsmooth {S : Set R2} (hS : IsOpen S) {f : R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f S) (j : Fin 2) :
    ContDiffOn ℝ ∞ (pd j f) S :=
  ((contDiffOn_infty_iff_fderiv_of_isOpen hS).1 hf).2.clm_apply contDiffOn_const

/-- A function smooth on an open set is differentiable at each of its points. -/
theorem s_cyl_4_aux_ce_diffAt {S : Set R2} (hS : IsOpen S) {f : R2 → ℝ}
    (hf : ContDiffOn ℝ ∞ f S) {x : R2}
    (hx : x ∈ S) : DifferentiableAt ℝ f x :=
  (hf.differentiableOn (by simp)).differentiableAt (hS.mem_nhds hx)

/-- The derivative of `1 / r` on the half-plane is `-(1 / r²)` times the radial coordinate
projection. -/
private theorem s_cyl_4_aux_ce_rrinv (r₀ : ℝ) {x : R2} (hx : x ∈ halfPlane r₀) :
    HasFDerivAt (fun y : R2 ↦ (rr r₀ y)⁻¹)
      ((-(rr r₀ x ^ 2)⁻¹) • (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 : R2 →L[ℝ] ℝ)) x := by
  have hpos : 0 < rr r₀ x := by
    unfold rr; have := hx; unfold halfPlane at this; simp only [mem_ofPred_eq] at this; linarith
  have hrr : HasFDerivAt (rr r₀) (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 : R2 →L[ℝ] ℝ) x :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1 : R2 →L[ℝ] ℝ).hasFDerivAt).const_add r₀
  exact (hasDerivAt_inv hpos.ne').comp_hasFDerivAt x hrr

/-- Product rule step of `KaxiFacts.curl_eq`: the partial derivatives of `c (1/r) ∂_j Ψ`. -/
private theorem s_cyl_4_aux_ce_prod (r₀ c : ℝ) {Ψ : R2 → ℝ}
    (hΨ : ContDiffOn ℝ ∞ Ψ (halfPlane r₀)) {x : R2}
    (hx : x ∈ halfPlane r₀) (i j : Fin 2) :
    pd i (fun y ↦ c * ((rr r₀ y)⁻¹ * pd j Ψ y)) x
      = c * ((-(rr r₀ x ^ 2)⁻¹ * (e i 1)) * pd j Ψ x + (rr r₀ x)⁻¹ * pd i (pd j Ψ) x) := by
  have hS := s_cyl_4_aux_ce_open r₀
  have hd : DifferentiableAt ℝ (pd j Ψ) x :=
    s_cyl_4_aux_ce_diffAt hS (s_cyl_4_aux_ce_pdsmooth hS hΨ j) hx
  have h := ((s_cyl_4_aux_ce_rrinv r₀ hx).fun_mul hd.hasFDerivAt).const_mul c
  change fderiv ℝ (fun y ↦ c * ((rr r₀ y)⁻¹ * pd j Ψ y)) x (e i)
    = c * ((-(rr r₀ x ^ 2)⁻¹ * (e i 1)) * pd j Ψ x + (rr r₀ x)⁻¹ * fderiv ℝ (pd j Ψ) x (e i))
  rw [h.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul,
    EuclideanSpace.coe_proj]
  ring

/-- A velocity law with the interface reproduces the vorticity: `curl2 (K f) = f` on the
half-plane. -/
theorem KaxiFacts.curl_eq {r₀ : ℝ} {K : (R2 → ℝ) → (R2 → R2)} (hK : KaxiFacts r₀ K)
    (f : R2 → ℝ) (hf : AdmSrc r₀ f) : ∀ x ∈ halfPlane r₀, curl2 (K f) x = f x := by
  intro x hx
  obtain ⟨Ψ, hΨ, hKΨ, hL⟩ := hK.stream f hf
  have hS := s_cyl_4_aux_ce_open r₀
  have hpos : 0 < rr r₀ x := by
    unfold rr; have := hx; unfold halfPlane at this; simp only [mem_ofPred_eq] at this; linarith
  have hne : rr r₀ x ≠ 0 := hpos.ne'
  have hc0 : EqOn (fun y ↦ K f y 0) (fun y ↦ 1 * ((rr r₀ y)⁻¹ * pd 1 Ψ y)) (halfPlane r₀) := by
    intro y hy
    simp only [hKΨ y hy, streamVel, perpGrad, e, PiLp.smul_apply, PiLp.add_apply,
      PiLp.single_apply, smul_eq_mul]
    simp
  have hc1 : EqOn (fun y ↦ K f y 1) (fun y ↦ -1 * ((rr r₀ y)⁻¹ * pd 0 Ψ y)) (halfPlane r₀) := by
    intro y hy
    simp only [hKΨ y hy, streamVel, perpGrad, e, PiLp.smul_apply, PiLp.add_apply,
      PiLp.single_apply, smul_eq_mul]
    simp
  have hf' : f x = -(Lop r₀ Ψ x) / rr r₀ x := by grind
  unfold curl2
  rw [pd_congr_nhds (Filter.eventuallyEq_of_mem (hS.mem_nhds hx) hc1),
      pd_congr_nhds (Filter.eventuallyEq_of_mem (hS.mem_nhds hx) hc0),
      s_cyl_4_aux_ce_prod r₀ (-1) hΨ hx,
    s_cyl_4_aux_ce_prod r₀ 1 hΨ hx, hf']
  unfold Lop
  simp [e]
  field_simp
  ring

/-- Second partial derivatives of a function smooth at `x` commute at `x`. -/
theorem s_cyl_k_aux_pd_comm (f : R2 → ℝ) (x : R2) (hf : ContDiffAt ℝ ∞ f x) (i j : Fin 2) :
    pd i (pd j f) x = pd j (pd i f) x := by
  have h2 : ContDiffAt ℝ 2 f x := hf.of_le (by norm_cast)
  have hsymm := h2.isSymmSndFDerivAt (by simp)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := ∞) (by norm_cast)).differentiableAt (by simp)
  have key : ∀ a b : Fin 2, pd a (pd b f) x = fderiv ℝ (fderiv ℝ f) x (e a) (e b) := by
    intro a b
    unfold pd
    rw [fderiv_clm_apply hdf (differentiableAt_const _)]
    simp
  rw [key, key]
  exact hsymm (e i) (e j)

/-- The divergence of `K f` on the half-plane is `-(K f)_r / r`, the meridional form of `div u = 0`
for the lifted flow in space. -/
theorem KaxiFacts.div_eq {r₀ : ℝ} {K : (R2 → ℝ) → (R2 → R2)} (hK : KaxiFacts r₀ K)
    (f : R2 → ℝ) (hf : AdmSrc r₀ f) : ∀ x ∈ halfPlane r₀, div2 (K f) x = -(K f x 1) / rr r₀ x := by
  intro x hx
  obtain ⟨Ψ, hΨ, hKΨ, -⟩ := hK.stream f hf
  have hS := s_cyl_4_aux_ce_open r₀
  have hpos : 0 < rr r₀ x := by
    unfold rr; have := hx; unfold halfPlane at this; simp only [mem_ofPred_eq] at this; linarith
  have hne : rr r₀ x ≠ 0 := hpos.ne'
  have hc0 : EqOn (fun y ↦ K f y 0) (fun y ↦ 1 * ((rr r₀ y)⁻¹ * pd 1 Ψ y)) (halfPlane r₀) := by
    intro y hy
    simp only [hKΨ y hy, streamVel, perpGrad, e, PiLp.smul_apply, PiLp.add_apply,
      PiLp.single_apply, smul_eq_mul]
    simp
  have hc1 : EqOn (fun y ↦ K f y 1) (fun y ↦ -1 * ((rr r₀ y)⁻¹ * pd 0 Ψ y)) (halfPlane r₀) := by
    intro y hy
    simp only [hKΨ y hy, streamVel, perpGrad, e, PiLp.smul_apply, PiLp.add_apply,
      PiLp.single_apply, smul_eq_mul]
    simp
  have hK1 : K f x 1 = -1 * ((rr r₀ x)⁻¹ * pd 0 Ψ x) := hc1 hx
  unfold div2
  rw [pd_congr_nhds (Filter.eventuallyEq_of_mem (hS.mem_nhds hx) hc0),
      pd_congr_nhds (Filter.eventuallyEq_of_mem (hS.mem_nhds hx) hc1),
      s_cyl_4_aux_ce_prod r₀ 1 hΨ hx,
    s_cyl_4_aux_ce_prod r₀ (-1) hΨ hx,
      s_cyl_k_aux_pd_comm _ _ (hΨ.contDiffAt (hS.mem_nhds hx)) 1 0, hK1]
  simp [e]
  field_simp

/-- A smooth function supported in the closed disc of radius `R₀ < r₀` is an admissible source. -/
theorem admSrc_of_supportedIn {r₀ R₀ : ℝ} (hR : R₀ < r₀) (f : R2 → ℝ)
    (hf : IsSmoothSupportedIn (closedBall (0 : R2) R₀) f) : AdmSrc r₀ f := by
  refine ⟨hf.1, hf.2.1, fun x hx ↦ ?_⟩
  have hb : x ∈ closedBall (0 : R2) R₀ := hf.2.2 hx
  rw [mem_closedBall, dist_zero_right] at hb
  have h1 : ‖x 1‖ ≤ ‖x‖ := PiLp.norm_apply_le x 1
  have h2 : -(x 1) ≤ ‖x 1‖ := by rw [Real.norm_eq_abs]; exact neg_le_abs _
  change -r₀ < x 1
  linarith

end Ring3D
end EulerBlowup
