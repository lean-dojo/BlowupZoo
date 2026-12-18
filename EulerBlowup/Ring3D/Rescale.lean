/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import EulerBlowup.Geometry.Statement
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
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
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses
import Mathlib.Tactic.Monotonicity.Lemmas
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
import Mathlib.Topology.Sheaves.Presheaf
import Mathlib.Topology.UniformSpace.Uniformizable
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Rescaling the ring radius

The Euler equations are invariant under `u_c(t, x) = u(c t, c x)`, `p_c(t, x) = p(c t, c x)`,
`f_c(t, x) = c f(c t, c x)`. We define the scaled fields `scaleU`, `scaleP`, `scaleF` and the scaled
staircase `staircaseRescale`, and prove that each clause of the ring statement at one radius
survives the scaling: `classicalEuler_rescale`, `smoothForce_rescale`, `inLipschitzClass3_rescale`
and the readout identities `fderiv_angMom_rescale` and `curl3_rescale`.

`StatementAt r₀` is the ring theorem at the radius `r₀`, `statementAt_iff` identifies the ring
theorem with `StatementAt r₀` for every `r₀ > 0`, and `statementAt_rescale` moves the statement from
any radius to any other. The ring tower builds the flow for `r₀ ≥ 4` only, and this scaling gives
the smaller radii.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring3D

open EulerBlowup.Ring

/-- The scaled velocity `u_c(t, x) = u(c t, c x)`. -/
def scaleU (c : ℝ) (U : ℝ → R3 → R3) (t : ℝ) (x : R3) : R3 := U (c * t) (c • x)

/-- The scaled pressure `p_c(t, x) = p(c t, c x)`. -/
def scaleP (c : ℝ) (P : ℝ → R3 → ℝ) (t : ℝ) (x : R3) : ℝ := P (c * t) (c • x)

/-- The scaled force `f_c(t, x) = c f(c t, c x)`. -/
def scaleF (c : ℝ) (F : ℝ → R3 → R3) (t : ℝ) (x : R3) : R3 := c • F (c * t) (c • x)

/-- The staircase with the same heights and with the stage times and the end time divided by `c`. -/
def staircaseRescale {T : ℝ} (S : Staircase T) {c : ℝ} (hc : 0 < c) : Staircase (T / c) where
  t := fun n ↦ S.t n / c
  A := S.A
  t_zero := by simp [S.t_zero]
  t_strictMono := fun _ _ h ↦ div_lt_div_of_pos_right (S.t_strictMono h) hc
  t_lt := fun n ↦ div_lt_div_of_pos_right (S.t_lt n) hc
  t_tendsto := S.t_tendsto.div_const c
  A_pos := S.A_pos
  superexp := S.superexp

/-- The ring theorem at one radius `r₀`: a classical axisymmetric Euler solution on `[0, T)` with
smooth force, compactly supported initial velocity vanishing where `r < r₀ / 2` and outside the
torus of radius `r₀ / 4 + r₀ / 10^7`, nonzero initial swirl, swirl and vorticity readouts along a
staircase, an unbounded time integral of the vorticity, bounds, the Lipschitz class and
uniqueness. -/
@[expose] def StatementAt (r₀ : ℝ) : Prop :=
  ∃ (T : ℝ) (_ : 0 < T) (S : Staircase T) (u f : ℝ → R3 → R3) (p : ℝ → R3 → ℝ),
    ClassicalEuler T u f p ∧ (∀ t ∈ Ico 0 T, Axisymmetric (u t)) ∧
    HasCompactSupport (u 0) ∧ (∀ x, cylR x < r₀ / 2 → u 0 x = 0) ∧
    (∀ x, (r₀ / 4 + r₀ / 10 ^ 7) ^ 2 < (cylR x - r₀) ^ 2 + (x 2) ^ 2 → u 0 x = 0) ∧
    (∀ t ∈ Ico 0 T, ∀ x, (r₀ / 4 + r₀ / 10 ^ 7) ^ 2 < (cylR x - r₀) ^ 2 + (x 2) ^ 2 →
      angMom (u t) x = 0 ∧ curl3 (u t) x = 0) ∧
    (∃ x, angMom (u 0) x ≠ 0) ∧
    (∀ i : Fin 3, SmoothForce T (fun z ↦ (f z.1 z.2) i)) ∧
    (∃ δ > 0, ∀ t ∈ Ico 0 T, ∀ x, cylR x < δ → f t x = 0) ∧
    (∀ t ∈ Ico 0 T, Axisymmetric (f t)) ∧
    (∀ t ∈ Ico 0 T, ∀ x, (3 * r₀ / 4 + r₀ / 10 ^ 7) ^ 2 < (cylR x - r₀) ^ 2 +
      (x 2) ^ 2 → f t x = 0) ∧
    (∀ τ ∈ Ico 0 T, ∃ x, (cylR x - r₀) ^ 2 + (x 2) ^ 2 ≤ (r₀ / 4 + r₀ / 10 ^ 7) ^ 2 ∧
      ‖fderiv ℝ (angMom (u τ)) x‖ ≥ S.A (S.stage τ) / 2) ∧
    (∀ τ ∈ Ico 0 T, ∃ x, (cylR x - r₀) ^ 2 + (x 2) ^ 2 ≤ (r₀ / 4 + r₀ / 10 ^ 7) ^ 2 ∧
      ‖curl3 (u τ) x‖ ≥ S.A (S.stage τ) / (2 * r₀)) ∧
    Tendsto (fun τ ↦ S.A (S.stage τ)) (𝓝[<] T) atTop ∧
    (∀ M : ℝ, ∃ T' ∈ Ico 0 T, ∃ g : ℝ → ℝ, (∀ τ ∈ Icc 0 T', 0 ≤ g τ ∧ ∃ x, ‖curl3 (u τ) x‖ ≥ g τ) ∧
        IntervalIntegrable g volume 0 T' ∧ ∫ τ in (0 : ℝ)..T', g τ ≥ M) ∧
    (∃ M, ∀ τ ∈ Ico 0 T, ∀ x, |angMom (u τ) x - angMom (u 0) x| ≤ M ∧ |(u τ x) 2| ≤ M ∧
        |((x 0) * (u τ x) 0 + (x 1) * (u τ x) 1)| ≤ M * cylR x) ∧
    (∀ T' < T, 0 < T' → InLipschitzClass3 T' u f) ∧
    (∀ T' < T, 0 < T' → ∀ u', InLipschitzClass3 T' u' f → u' 0 = u 0 →
        ∀ t ∈ Icc 0 T', u' t = u t)

/-- The ring theorem `LocalizedRingBlowup` is `StatementAt r₀` for every `r₀ > 0`. -/
theorem statementAt_iff : Ring.LocalizedRingBlowup ↔ ∀ r₀ : ℝ, 0 < r₀ → StatementAt r₀ := by
  rfl

/-- The stage of the rescaled staircase at time `τ` is the original stage at time `c τ`. -/
theorem stage_rescale {T : ℝ} (S : Staircase T) {c : ℝ} (hc : 0 < c) (τ : ℝ) :
    (staircaseRescale S hc).stage τ = S.stage (c * τ) := by
  unfold Staircase.stage
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq, staircaseRescale]
  rw [div_le_iff₀ hc, mul_comm]

/-- For `c ≥ 0` the distance to the axis scales linearly: `cylR (c x) = c cylR x`. -/
theorem cylR_smul {c : ℝ} (hc : 0 ≤ c) (x : R3) : cylR (c • x) = c * cylR x := by
  unfold cylR
  have h0 : (c • x) 0 = c * x 0 := by simp
  have h1 : (c • x) 1 = c * x 1 := by simp
  rw [h0, h1, show (c * x 0) ^ 2 + (c * x 1) ^ 2 = c ^ 2 * ((x 0) ^ 2 + (x 1) ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- The angular momentum of `y ↦ v (c y)` at `x` is `c⁻¹` times the angular momentum of `v` at
`c x`. -/
private theorem angMom_rescale {c : ℝ} (hc : c ≠ 0) (v : R3 → R3) (x : R3) :
    angMom (fun y ↦ v (c • y)) x = c⁻¹ * angMom v (c • x) := by
  simp only [angMom, PiLp.smul_apply, smul_eq_mul]
  field_simp

/-- The curl of `y ↦ v (c y)` at `x` is `c` times the curl of `v` at `c x`. -/
private theorem curl3_rescale (c : ℝ) (v : R3 → R3) (x : R3) :
    curl3 (fun y ↦ v (c • y)) x = c • curl3 v (c • x) := by
  have hpd : ∀ (i j : Fin 3), pd3 i (fun y ↦ (v (c • y)) j) x =
      c * pd3 i (fun y ↦ (v y) j) (c • x) := by
    intro i j
    unfold pd3
    have h := fderiv_comp_smul (f := fun y ↦ (v y) j) (x := x) c
    rw [show (fun y ↦ (v (c • y)) j) = ((fun y ↦ (v y) j) <| c • ·) from rfl, h]
    simp
  simp only [curl3, hpd, smul_add, smul_smul, mul_sub]

/-- The gradient of the angular momentum of `y ↦ v (c y)` at `x` has the length of the original
gradient at `c x`, so the swirl readout is unchanged by the scaling. -/
private theorem fderiv_angMom_rescale {c : ℝ} (hc : c ≠ 0) (v : R3 → R3) (x : R3) :
    ‖fderiv ℝ (angMom (fun y ↦ v (c • y))) x‖ = ‖fderiv ℝ (angMom v) (c • x)‖ := by
  have hfun : angMom (fun y ↦ v (c • y)) = fun x ↦ c⁻¹ • (angMom v) (c • x) := by
    funext y; rw [angMom_rescale hc]; rfl
  rw [hfun]
  have h1 : fderiv ℝ (fun x ↦ c⁻¹ • (angMom v) (c • x)) x =
      c⁻¹ • fderiv ℝ (fun x ↦ (angMom v) (c • x)) x := by
    rw [show (fun x ↦ c⁻¹ • (angMom v) (c • x)) = c⁻¹ • (fun x ↦ (angMom v) (c • x)) from rfl,
      ← fderivWithin_univ, fderivWithin_const_smul_field c⁻¹ uniqueDiffWithinAt_univ,
        fderivWithin_univ]
  rw [h1, show (fun x ↦ angMom v (c • x)) = (angMom v <| c • ·) from rfl,
      fderiv_comp_smul, smul_smul,
    inv_mul_cancel₀ hc, one_smul]

/-- Scaling the argument and the value of an axisymmetric field keeps it axisymmetric. -/
private theorem axisymmetric_rescale (c a : ℝ) (v : R3 → R3) (h : Axisymmetric v) :
    Axisymmetric (fun x ↦ a • v (c • x)) := by
  intro φ x
  have hlin : rotZ φ (c • x) = c • rotZ φ x := by
    ext i; fin_cases i <;> simp [rotZ, e3] <;> ring
  have hlin2 : ∀ w : R3, rotZ φ (a • w) = a • rotZ φ w := fun w ↦ by
    ext i; fin_cases i <;> simp [rotZ, e3] <;> ring
  change a • v (c • rotZ φ x) = rotZ φ (a • v (c • x))
  rw [← hlin, h φ (c • x), hlin2]

/-- For `c ≠ 0`, `y ↦ v (c y)` has compact support when `v` has. -/
private theorem hasCompactSupport_rescale {c : ℝ} (hc : c ≠ 0) (v : R3 → R3)
    (h : HasCompactSupport v) :
    HasCompactSupport (fun x ↦ v (c • x)) := by
  have hcont : Continuous (fun x : R3 ↦ c⁻¹ • x) := continuous_const_smul _
  refine HasCompactSupport.of_support_subset_isCompact (h.isCompact.image hcont) ?_
  intro x hx
  refine ⟨c • x, subset_tsupport _ hx, ?_⟩
  change c⁻¹ • (c • x) = x
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- Scaling a force by `c` and then by `c⁻¹` gives it back. -/
private theorem scaleF_inv {c : ℝ} (hc : c ≠ 0) (F : ℝ → R3 → R3) :
    scaleF c⁻¹ (scaleF c F) = F := by
  funext t x
  simp only [scaleF, smul_smul, mul_inv_cancel₀ hc, one_smul, ← mul_assoc,
      inv_mul_cancel₀ hc, one_mul]

/-- For `c > 0` the scaled triple `(u_c, f_c, p_c)` is a classical Euler solution on `[0, T / c)`
whenever `(u, f, p)` is one on `[0, T)`. -/
theorem classicalEuler_rescale {c T : ℝ} (hc : 0 < c) {U F : ℝ → R3 → R3} {P : ℝ → R3 → ℝ}
    (h : ClassicalEuler T U F P) :
      ClassicalEuler (T / c) (scaleU c U) (scaleF c F) (scaleP c P) := by
  have hc0 : c ≠ 0 := hc.ne'
  have hL : ContDiff ℝ ∞ (fun z : ℝ × R3 ↦ ((c * z.1, c • z.2) : ℝ × R3)) :=
    (contDiff_const.mul contDiff_fst).prodMk (contDiff_snd.const_smul c)
  have hmapT : ∀ t ∈ Ico 0 (T / c), c * t ∈ Ico 0 T := fun t ht ↦
    ⟨mul_nonneg hc.le ht.1, by have := ht.2; rwa [lt_div_iff₀ hc, mul_comm] at this⟩
  have hmaps : MapsTo (fun z : ℝ × R3 ↦ ((c * z.1, c • z.2) : ℝ × R3)) (Ico 0 (T / c) ×ˢ univ)
      (Ico 0 T ×ˢ univ) :=
    fun z hz ↦ ⟨hmapT z.1 hz.1, mem_univ _⟩
  have hpd : ∀ (i : Fin 3) (g : R3 → ℝ) (x : R3), pd3 i (fun y ↦ g (c • y)) x =
      c * pd3 i g (c • x) := by
    intro i g x
    unfold pd3
    have h' := fderiv_comp_smul (f := g) (x := x) c
    rw [show (fun y ↦ g (c • y)) = (g <| c • ·) from rfl, h']
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (h.smoothu.comp hL.contDiffOn hmaps).congr fun z _ ↦ rfl
  · exact (h.smoothp.comp hL.contDiffOn hmaps).congr fun z _ ↦ rfl
  · intro t ht x
    have hd := h.divFree (c * t) (hmapT t ht) (c • x)
    unfold div3 at hd ⊢
    have : ∀ i : Fin 3, pd3 i (fun y ↦ (scaleU c U t y) i) x =
        c * pd3 i (fun y ↦ (U (c * t) y) i) (c • x) :=
      fun i ↦ hpd i (fun y ↦ (U (c * t) y) i) x
    simp only [this, ← Finset.mul_sum, hd, mul_zero]
  · intro t ht
    have hU := h.finiteEnergy (c * t) (hmapT t ht)
    have hmeas : AEMeasurable (fun x : R3 ↦ c • x) volume := (measurable_const_smul c).aemeasurable
    have hmap : Measure.map (fun x : R3 ↦ c • x) (volume : Measure R3) =
        ENNReal.ofReal (|(c ^ Module.finrank ℝ R3)⁻¹|) • volume :=
          Measure.map_addHaar_smul volume hc0
    have hU' : MemLp (U (c * t)) 2 (Measure.map (fun x : R3 ↦ c • x) volume) := by
      rw [hmap]; exact hU.smul_measure ENNReal.ofReal_ne_top
    exact hU'.comp_of_map hmeas
  · intro t ht x i
    have hct := hmapT t ht
    have heq := h.equ (c * t) hct (c • x) i
    have hslice : ContDiffOn ℝ ∞ (fun s ↦ (U s (c • x)) i) (Ico 0 T) := by
      have h1 : ContDiffOn ℝ ∞ (fun s : ℝ ↦ ((s, c • x) : ℝ × R3)) (Ico 0 T) :=
        (contDiff_id.prodMk contDiff_const).contDiffOn
      have h2 := h.smoothu.comp h1 (fun s hs ↦ ⟨hs, mem_univ _⟩)
      exact ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn h2).congr fun s _ ↦ rfl
    have hdiff : DifferentiableWithinAt ℝ (fun s ↦ (U s (c • x)) i) (Ico 0 T) (c * t) :=
      (hslice.differentiableOn (by simp)) (c * t) hct
    have hIco : Ico (0 : ℝ) T = Ici 0 ∩ Iio T := by ext s; simp [Ico, Ici, Iio]
    have hG : HasDerivWithinAt (fun s ↦ (U s (c • x)) i)
        (derivWithin (fun s ↦ (U s (c • x)) i) (Ici 0) (c * t)) (Ici 0) (c * t) := by
      have h1 : DifferentiableWithinAt ℝ (fun s ↦ (U s (c • x)) i) (Ici 0) (c * t) := by
        rw [hIco] at hdiff; exact (differentiableWithinAt_inter (Iio_mem_nhds hct.2)).mp hdiff
      exact h1.hasDerivWithinAt
    have hh : HasDerivWithinAt (fun τ : ℝ ↦ c * τ) c (Ici 0) t := by cas
    have hcomp := hG.scomp t hh (fun τ (hτ : τ ∈ Ici (0 : ℝ)) ↦
        show c * τ ∈ Ici (0 : ℝ) from mul_nonneg hc.le hτ)
    have hpdt : pdt3 (fun τ y ↦ (scaleU c U τ y) i) t x =
        c * pdt3 (fun τ y ↦ (U τ y) i) (c * t) (c • x) := by
      unfold pdt3 scaleU
      rw [show (fun τ ↦ (U (c * τ) (c • x)) i) =
          ((fun s ↦ (U s (c • x)) i) ∘ fun τ ↦ c * τ) from rfl,
        hcomp.derivWithin (uniqueDiffOn_Ici 0 t ht.1), smul_eq_mul]
    have hadv : advect3 (scaleU c U t) (fun y ↦ (scaleU c U t y) i) x =
        c * advect3 (U (c * t)) (fun y ↦ (U (c * t) y) i) (c • x) := by
      unfold advect3 scaleU
      have : ∀ j : Fin 3, pd3 j (fun y ↦ (U (c * t) (c • y)) i) x =
          c * pd3 j (fun y ↦ (U (c * t) y) i) (c • x) :=
        fun j ↦ hpd j (fun y ↦ (U (c * t) y) i) x
      simp only [this, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hpr : pd3 i (scaleP c P t) x = c * pd3 i (P (c * t)) (c • x) := by cas
    rw [hpdt, hadv, hpr]
    change _ = (c • F (c * t) (c • x)) i
    rw [PiLp.smul_apply, smul_eq_mul, ← heq]; ring

/-- Each component of the scaled force is a smooth force on `[0, T / c)` when the original is one on
`[0, T)`. -/
theorem smoothForce_rescale {c T : ℝ} (hc : 0 < c) {F : ℝ → R3 → R3} (i : Fin 3)
    (h : SmoothForce T (fun z : ℝ × R3 ↦ (F z.1 z.2) i)) :
    SmoothForce (T / c) (fun z : ℝ × R3 ↦ (scaleF c F z.1 z.2) i) := by
  set φ : ℝ × R3 → ℝ := fun z ↦ (F z.1 z.2) i with hφ
  set L : ℝ × R3 →L[ℝ] ℝ × R3 := c • ContinuousLinearMap.id ℝ (ℝ × R3) with hL
  have hLz : ∀ z : ℝ × R3, L z = ((c * z.1, c • z.2) : ℝ × R3) := fun z ↦ by rfl
  have hfun : (fun z : ℝ × R3 ↦ (scaleF c F z.1 z.2) i) = c • (φ ∘ L) := by rfl
  set s : Set (ℝ × R3) := Ico 0 T ×ˢ univ with hs
  set s' : Set (ℝ × R3) := Ico 0 (T / c) ×ˢ univ with hs'
  have hmapT : ∀ t : ℝ, t ∈ Ico 0 (T / c) ↔ c * t ∈ Ico 0 T := fun t ↦ by
    constructor
    · intro ht; exact ⟨mul_nonneg hc.le ht.1,
          by have := ht.2; rwa [lt_div_iff₀ hc, mul_comm] at this⟩
    · intro ht; refine ⟨?_, ?_⟩
      · have := ht.1; nlinarith
      · rw [lt_div_iff₀ hc, mul_comm]; exact ht.2
  have hpre : L ⁻¹' s = s' := by
    ext z
    simp only [Set.mem_preimage, hLz, hs, hs', Set.mem_prod, mem_univ, and_true]
    exact (hmapT z.1).symm
  have hsU : UniqueDiffOn ℝ s := (uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ
  have hs'U : UniqueDiffOn ℝ s' := (uniqueDiffOn_Ico 0 (T / c)).prod uniqueDiffOn_univ
  have hmaps : MapsTo L s' s := fun z hz ↦ by rw [← hpre] at hz; exact hz
  have hcomp : ContDiffOn ℝ ∞ (φ ∘ L) s' := h.smooth.comp L.contDiff.contDiffOn hmaps
  rw [hfun]
  refine ⟨?_, ?_, ?_⟩
  · exact contDiffOn_const.smul hcomp
  · obtain ⟨Rb, hRb⟩ := h.support
    refine ⟨Rb / c, fun t ht x hx ↦ ?_⟩
    change c • φ (L (t, x)) = 0
    rw [hLz]
    have hx' : Rb < ‖c • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg hc.le]; rwa [div_lt_iff₀' hc] at hx
    have := hRb (c * t) ((hmapT t).mp ht) (c • x) hx'
    simp only [hφ] at this ⊢
    rw [this, smul_zero]
  · intro k
    obtain ⟨M, hM⟩ := h.bounded k
    refine ⟨|c| * (M * ∏ _j : Fin k, ‖L‖), fun z hz ↦ ?_⟩
    have hz' : L z ∈ s := hmaps hz
    have hcd : ContDiffWithinAt ℝ k (φ ∘ L) s' z := (hcomp z hz).of_le (by exact_mod_cast le_top)
    rw [iteratedFDerivWithin_const_smul_apply hcd hs'U hz, norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hk : (k : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_top
    have e := ContinuousLinearMap.iteratedFDerivWithin_comp_right L h.smooth hsU
        (by rw [hpre]; exact hs'U) hz' hk
    rw [hpre] at e
    rw [e]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    exact mul_le_mul_of_nonneg_right (hM _ hz') (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)

/-- Lipschitz step of `inLipschitzClass3_rescale`: local Lipschitz continuity in `(t, x)` passes to
the scaled velocity. -/
private theorem inLipschitzClass3_rescale_s_cyl_5_aux_lip {c T' : ℝ} (hc : 0 < c) {U : ℝ → R3 → R3}
    (hU : LocallyLipschitzOn (Icc 0 T' ×ˢ univ) (fun z : ℝ × R3 ↦ U z.1 z.2)) :
    LocallyLipschitzOn (Icc 0 (T' / c) ×ˢ univ) (fun z : ℝ × R3 ↦ scaleU c U z.1 z.2) := by
  set L : ℝ × R3 →L[ℝ] ℝ × R3 :=
    (c • ContinuousLinearMap.fst ℝ ℝ R3).prod (c • ContinuousLinearMap.snd ℝ ℝ R3)
    with hL
  have hLapp : ∀ z : ℝ × R3, L z = (c * z.1, c • z.2) := fun z ↦ by simp [hL]
  have hfun : (fun z : ℝ × R3 ↦ scaleU c U z.1 z.2) = (fun z : ℝ × R3 ↦ U z.1 z.2) ∘ L := by rfl
  have hmaps : MapsTo L (Icc 0 (T' / c) ×ˢ (univ : Set R3)) (Icc 0 T' ×ˢ (univ : Set R3)) := by
    intro z hz
    rw [hLapp]
    refine ⟨⟨by nlinarith [hz.1.1], ?_⟩, mem_univ _⟩
    have := mul_le_mul_of_nonneg_left hz.1.2 hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  rw [hfun]
  intro x hx
  obtain ⟨K, V, hV, hLip⟩ := hU (hmaps hx)
  refine ⟨K * ‖L‖₊, L ⁻¹' V, ?_, ?_⟩
  · exact (L.continuous.continuousWithinAt.tendsto_nhdsWithin hmaps) hV
  · exact hLip.comp (L.lipschitzWith.lipschitzOnWith) (mapsTo_preimage _ _)

/-- Energy step of `inLipschitzClass3_rescale`: a uniform bound on the `L²` norm and on the gradient
of `u(t)` gives one for the scaled velocity. -/
private theorem inLipschitzClass3_rescale_s_cyl_5_aux_energy {c T' : ℝ} (hc : 0 < c)
    {U : ℝ → R3 → R3}
    (hE : ∃ M, ∀ t ∈ Icc 0 T', MemLp (U t) 2 volume ∧ (eLpNorm (U t) 2 volume).toReal ≤ M ∧
      ∀ x, ‖fderiv ℝ (U t) x‖ ≤ M) :
    ∃ M, ∀ t ∈ Icc 0 (T' / c), MemLp (scaleU c U t) 2 volume ∧
    (eLpNorm (scaleU c U t) 2 volume).toReal ≤ M ∧
      ∀ x, ‖fderiv ℝ (scaleU c U t) x‖ ≤ M := by
  obtain ⟨M, hM⟩ := hE
  set k : ℝ≥0∞ := ENNReal.ofReal (|(c ^ Module.finrank ℝ R3)⁻¹|)
  have hmap : Measure.map (fun x : R3 ↦ c • x) volume = k • (volume : Measure R3) :=
    Measure.map_addHaar_smul volume hc.ne'
  have hkT : k ≠ ⊤ := ENNReal.ofReal_ne_top
  set KR : ℝ := (k ^ (1 / (2 : ℝ≥0∞)).toReal).toReal with hKR
  refine ⟨KR * M + c * M, fun t ht ↦ ?_⟩
  have hs : c * t ∈ Icc 0 T' := by
    refine ⟨by nlinarith [ht.1], ?_⟩
    have := mul_le_mul_of_nonneg_left ht.2 hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  obtain ⟨hmem, hnorm, hgrad⟩ := hM (c * t) hs
  have hM0 : 0 ≤ M := le_trans ENNReal.toReal_nonneg hnorm
  have hfun : scaleU c U t = (U (c * t)) ∘ (fun x : R3 ↦ c • x) := by funext x; rfl
  have hmeas : AEMeasurable (fun x : R3 ↦ c • x) (volume : Measure R3) :=
    (measurable_const_smul c).aemeasurable
  have h1 : MemLp (U (c * t)) 2 (Measure.map (fun x : R3 ↦ c • x) volume) := by
    rw [hmap]; exact hmem.smul_measure hkT
  refine ⟨?_, ?_, ?_⟩
  · rw [hfun]; exact h1.comp_of_map hmeas
  · rw [hfun, ← eLpNorm_map_measure h1.aestronglyMeasurable hmeas, hmap,
      eLpNorm_smul_measure_of_ne_top (by norm_num) _ k hmem.aestronglyMeasurable, smul_eq_mul,
        ENNReal.toReal_mul, ← hKR]
    have hKR0 : 0 ≤ KR := ENNReal.toReal_nonneg
    calc KR * (eLpNorm (U (c * t)) 2 volume).toReal ≤ KR * M := mul_le_mul_of_nonneg_left hnorm hKR0
      _ ≤ KR * M + c * M := le_add_of_nonneg_right (mul_nonneg hc.le hM0)
  · intro x
    have hd : fderiv ℝ (scaleU c U t) x = c • fderiv ℝ (U (c * t)) (c • x) := by
      rw [hfun]; exact fderiv_comp_smul c
    rw [hd, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    calc c * ‖fderiv ℝ (U (c * t)) (c • x)‖ ≤ c * M := mul_le_mul_of_nonneg_left (hgrad _) hc.le
      _ ≤ KR * M + c * M := le_add_of_nonneg_left (mul_nonneg ENNReal.toReal_nonneg hM0)

/-- The divergence of `y ↦ v (c y)` at `x` is `c` times the divergence of `v` at `c x`. -/
private theorem inLipschitzClass3_rescale_s_cyl_5_aux_div3 (c : ℝ) (v : R3 → R3) (x : R3) :
    div3 (fun y ↦ v (c • y)) x = c * div3 v (c • x) := by
  unfold div3 pd3
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : fderiv ℝ (fun y ↦ (v (c • y)) i) x = c • fderiv ℝ (fun y ↦ (v y) i) (c • x) :=
    fderiv_comp_smul (f := fun y ↦ (v y) i) c
  rw [h, smul_apply, smul_eq_mul]

/-- Divergence step of `inLipschitzClass3_rescale`: a velocity divergence-free almost everywhere at
each time stays so after scaling. -/
private theorem inLipschitzClass3_rescale_s_cyl_5_aux_div {c T' : ℝ} (hc : 0 < c) {U : ℝ → R3 → R3}
    (hD : ∀ t ∈ Icc 0 T', ∀ᵐ x ∂(volume : Measure R3), div3 (U t) x = 0) :
    ∀ t ∈ Icc 0 (T' / c), ∀ᵐ x ∂(volume : Measure R3), div3 (scaleU c U t) x = 0 := by
  intro t ht
  have hs : c * t ∈ Icc 0 T' := by
    refine ⟨by nlinarith [ht.1], ?_⟩
    have := mul_le_mul_of_nonneg_left ht.2 hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  have hq : QuasiMeasurePreserving (fun x : R3 ↦ c • x) (volume : Measure R3) volume :=
    Measure.quasiMeasurePreserving_smul volume hc.ne'
  have hae := hq.ae (hD (c * t) hs)
  filter_upwards [hae] with x hx
  have hfun : scaleU c U t = fun y ↦ U (c * t) (c • y) := rfl
  rw [hfun, inLipschitzClass3_rescale_s_cyl_5_aux_div3 c (U (c * t)) x, hx, mul_zero]

/-- Weak form step of `inLipschitzClass3_rescale`: the scaled pair satisfies the weak Euler identity
against every smooth, compactly supported, divergence-free test field on `(0, T' / c) × R^3`. -/
private theorem inLipschitzClass3_rescale_s_pot_4_aux_weak {c T' : ℝ} (hc : 0 < c)
    {U F : ℝ → R3 → R3}
    (h : InLipschitzClass3 T' U F) :
    ∀ φ : ℝ × R3 → R3, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioo 0 (T' / c) ×ˢ univ → (∀ z : ℝ × R3, div3 (fun y ↦ φ (z.1, y)) z.2 = 0) →
      ∫ z : ℝ × R3, ∑ i : Fin 3,
        ( (scaleU c U z.1 z.2) i * deriv (fun τ ↦ (φ (τ, z.2)) i) z.1
          + ∑ j : Fin 3, (scaleU c U z.1 z.2) i * (scaleU c U z.1 z.2) j *
            pd3 j (fun y ↦ (φ (z.1, y)) i) z.2
          + (scaleF c F z.1 z.2) i * (φ z) i ) = 0 := by
  intro φ hφ hφc hφs hφd
  have hc0 : c ≠ 0 := hc.ne'
  have hci : c⁻¹ ≠ 0 := inv_ne_zero hc0
  set Φ : ℝ × R3 → R3 := fun w ↦ φ (c⁻¹ • w) with hΦ
  have hΦ1 : ∀ s : ℝ, ∀ y : R3, Φ (s, y) = φ (c⁻¹ * s, c⁻¹ • y) := fun s y ↦ by rfl
  have hΦsm : ContDiff ℝ ∞ Φ := hφ.comp (contDiff_id.const_smul c⁻¹)
  have hΦc : HasCompactSupport Φ := hφc.comp_homeomorph (Homeomorph.smulOfNeZero c⁻¹ hci)
  have hΦs : tsupport Φ ⊆ Ioo 0 T' ×ˢ univ := by
    intro w hw
    have hw' : c⁻¹ • w ∈ tsupport φ :=
      (tsupport_comp_subset_preimage φ (f := fun w : ℝ × R3 ↦ c⁻¹ • w)
        (continuous_id.const_smul c⁻¹)) hw
    have h1 := (hφs hw').1
    simp only [Prod.smul_fst, smul_eq_mul, mem_Ioo] at h1
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · nlinarith [h1.1, inv_pos.2 hc]
    · have : c⁻¹ * w.1 < c⁻¹ * T' := by rw [div_eq_inv_mul] at h1; exact h1.2
      nlinarith [inv_pos.2 hc, this]
  have hdy : ∀ (s : ℝ) (y : R3) (i j : Fin 3),
      pd3 j (fun y' ↦ (Φ (s, y')) i) y = c⁻¹ * pd3 j (fun y' ↦ (φ (c⁻¹ * s, y')) i) (c⁻¹ • y) := by
    intro s y i j
    simp only [pd3, hΦ1]
    have key : fderiv ℝ (fun y' : R3 ↦ φ (c⁻¹ * s, c⁻¹ • y') i) y =
        c⁻¹ • fderiv ℝ (fun y' : R3 ↦ φ (c⁻¹ * s, y') i) (c⁻¹ • y) :=
      fderiv_comp_smul (f := fun y' : R3 ↦ φ (c⁻¹ * s, y') i) c⁻¹
    rw [key, smul_apply, smul_eq_mul]
  have hdt : ∀ (s : ℝ) (y : R3) (i : Fin 3),
      deriv (fun τ ↦ (Φ (τ, y)) i) s = c⁻¹ * deriv (fun τ ↦ (φ (τ, c⁻¹ • y)) i) (c⁻¹ * s) := by
    intro s y i
    simp only [hΦ1]
    have key := deriv_comp_mul_left c⁻¹ (fun τ : ℝ ↦ φ (τ, c⁻¹ • y) i) s
    rw [smul_eq_mul] at key
    exact key
  have hΦd : ∀ w : ℝ × R3, div3 (fun y ↦ Φ (w.1, y)) w.2 = 0 := by
    intro w
    have h0 := hφd (c⁻¹ * w.1, c⁻¹ • w.2)
    simp only [div3] at h0 ⊢
    simp only [hdy, ← Finset.mul_sum]
    rw [h0, mul_zero]
  have hW := h.solvesWeak Φ hΦsm hΦc hΦs hΦd
  set g : ℝ × R3 → ℝ := fun w ↦ ∑ i : Fin 3,
      ( (U w.1 w.2) i * deriv (fun τ ↦ (Φ (τ, w.2)) i) w.1
        + ∑ j : Fin 3, (U w.1 w.2) i * (U w.1 w.2) j * pd3 j (fun y ↦ (Φ (w.1, y)) i) w.2
        + (F w.1 w.2) i * (Φ w) i ) with hg
  have : (volume : Measure (ℝ × R3)).IsAddHaarMeasure := by
    rw [show (volume : Measure (ℝ × R3)) = (volume : Measure ℝ).prod (volume : Measure R3) from rfl]
    infer_instance
  have hcv : ∫ z : ℝ × R3, g (c • z) = |(c ^ Module.finrank ℝ (ℝ × R3))⁻¹| • ∫ w, g w :=
    MeasureTheory.Measure.integral_comp_smul volume g c
  have hint : ∀ z : ℝ × R3, ∑ i : Fin 3,
      ( (scaleU c U z.1 z.2) i * deriv (fun τ ↦ (φ (τ, z.2)) i) z.1
          + ∑ j : Fin 3, (scaleU c U z.1 z.2) i * (scaleU c U z.1 z.2) j *
            pd3 j (fun y ↦ (φ (z.1, y)) i) z.2
          + (scaleF c F z.1 z.2) i * (φ z) i ) = c * g (c • z) := by
    intro z
    have e1 : (c • z).1 = c * z.1 := rfl
    have e2 : (c • z).2 = c • z.2 := rfl
    have e3 : c⁻¹ • (c • z.2) = z.2 := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
    have e4 : c⁻¹ * (c * z.1) = z.1 := by rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
    have e5 : c⁻¹ • (c • z) = z := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
    simp only [hg, e1, e2, hdt, hdy, e3, e4, scaleU, scaleF, PiLp.smul_apply, smul_eq_mul]
    have eΦ : Φ (c • z) = φ z := by simp only [hΦ, e5]
    rw [eΦ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hj : c * ∑ j : Fin 3, U (c * z.1) (c • z.2) i * U (c * z.1) (c • z.2) j *
        (c⁻¹ * pd3 j (fun y ↦ φ (z.1, y) i) z.2) =
        ∑ j : Fin 3, U (c * z.1) (c • z.2) i * U (c * z.1) (c • z.2) j *
          pd3 j (fun y ↦ φ (z.1, y) i) z.2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by field_simp
    rw [mul_add, mul_add, hj]
    have h1 : c * (U (c * z.1) (c • z.2) i * (c⁻¹ * deriv (fun τ ↦ φ (τ, z.2) i) z.1)) =
        U (c * z.1) (c • z.2) i * deriv (fun τ ↦ φ (τ, z.2) i) z.1 := by field_simp
    rw [h1]
    ring
  calc ∫ z : ℝ × R3, ∑ i : Fin 3,
        ( (scaleU c U z.1 z.2) i * deriv (fun τ ↦ (φ (τ, z.2)) i) z.1
          + ∑ j : Fin 3, (scaleU c U z.1 z.2) i * (scaleU c U z.1 z.2) j *
            pd3 j (fun y ↦ (φ (z.1, y)) i) z.2
          + (scaleF c F z.1 z.2) i * (φ z) i )
      = ∫ z : ℝ × R3, c * g (c • z) := integral_congr_ae (Filter.Eventually.of_forall hint)
    _ = c * ∫ z : ℝ × R3, g (c • z) := integral_const_mul _ _
    _ = 0 := by rw [hcv, hW, smul_zero, mul_zero]

/-- The Lipschitz class `InLipschitzClass3` on `[0, T']` passes to the scaled pair on
`[0, T' / c]`. -/
theorem inLipschitzClass3_rescale {c T' : ℝ} (hc : 0 < c) {U F : ℝ → R3 → R3}
    (h : InLipschitzClass3 T' U F) : InLipschitzClass3 (T' / c) (scaleU c U) (scaleF c F) := by
  exact ⟨inLipschitzClass3_rescale_s_cyl_5_aux_lip hc h.lip,
      inLipschitzClass3_rescale_s_cyl_5_aux_energy hc h.energyGrad,
    inLipschitzClass3_rescale_s_cyl_5_aux_div hc h.divFree,
      inLipschitzClass3_rescale_s_pot_4_aux_weak hc h⟩

/-- For `c > 0`, `t ∈ [0, T / c)` gives `c t ∈ [0, T)`. -/
private theorem statementAt_rescale_s_root_1_aux_mem {c T t : ℝ} (hc : 0 < c)
    (ht : t ∈ Ico 0 (T / c)) :
    c * t ∈ Ico 0 T := by
  refine ⟨mul_nonneg hc.le ht.1, ?_⟩
  have := ht.2
  rw [lt_div_iff₀ hc] at this
  linarith [mul_comm t c]

/-- For `c > 0`, `t ∈ [0, T / c]` gives `c t ∈ [0, T]`. -/
private theorem statementAt_rescale_s_root_1_aux_memIcc {c T t : ℝ} (hc : 0 < c)
    (ht : t ∈ Icc 0 (T / c)) :
    c * t ∈ Icc 0 T := by
  refine ⟨mul_nonneg hc.le ht.1, ?_⟩
  have := ht.2
  rw [le_div_iff₀ hc] at this
  linarith [mul_comm t c]

/-- For `c > 0`, `τ ↦ c τ` sends left neighbourhoods of `T / c` to left neighbourhoods of `T`. -/
private theorem statementAt_rescale_s_root_1_aux_tendsto {c T : ℝ} (hc : 0 < c) :
    Tendsto (fun τ : ℝ ↦ c * τ) (𝓝[<] (T / c)) (𝓝[<] T) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h : Tendsto (fun τ : ℝ ↦ c * τ) (𝓝 (T / c)) (𝓝 (c * (T / c))) :=
      (continuous_const.mul continuous_id).tendsto _
    rw [mul_div_cancel₀ _ hc.ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    have : τ < T / c := hτ
    rw [lt_div_iff₀ hc] at this
    change c * τ < T
    linarith [mul_comm τ c]

/-- The ring theorem at one positive radius `R` gives it at any other positive radius `r`, by
scaling with `c = R / r`. -/
theorem statementAt_rescale {R r : ℝ} (hR : 0 < R) (hr : 0 < r) : StatementAt R →
    StatementAt r := by
  intro h
  obtain ⟨T, hT, S, U, F, P, hE, hAx, hCpt, hSupp, hTor, hSup, hSwirl, hSF, hδ, hAxF, hFsup,
      hRg, hRv, hTend,
    hBKM, hBd, hCls, hUniq⟩ := h
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = R / r := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact div_pos hR hr
  have hcne : c ≠ 0 := hc0.ne'
  have hcr : c * r = R := by rw [hc]; field_simp
  have hcR : c / (2 * R) = 1 / (2 * r) := by grind
  have hA : ∀ n, (staircaseRescale S hc0).A n = S.A n := fun n ↦ rfl
  have hu : ∀ t x, scaleU c U t x = U (c * t) (c • x) := fun t x ↦ rfl
  have hf : ∀ t x, scaleF c F t x = c • F (c * t) (c • x) := fun t x ↦ rfl
  have hut : ∀ t, scaleU c U t = fun x ↦ U (c * t) (c • x) := fun t ↦ rfl
  have hft : ∀ t, scaleF c F t = fun x ↦ c • F (c * t) (c • x) := fun t ↦ rfl
  have hcurl : ∀ t x, curl3 (scaleU c U t) x = c • curl3 (U (c * t)) (c • x) := by
    intro t x; rw [hut]; exact curl3_rescale c (U (c * t)) x
  have hncurl : ∀ t x, ‖curl3 (scaleU c U t) x‖ = c * ‖curl3 (U (c * t)) (c • x)‖ := by
    intro t x; rw [hcurl, norm_smul, Real.norm_eq_abs, abs_of_pos hc0]
  have hcinv : ∀ y : R3, c • (c⁻¹ • y) = y := fun y ↦ by
    rw [smul_smul, mul_inv_cancel₀ hcne, one_smul]
  have hloc : ∀ y : R3, (cylR y - R) ^ 2 + (y 2) ^ 2 ≤ (R / 4 + R / 10 ^ 7) ^ 2 →
      (cylR (c⁻¹ • y) - r) ^ 2 + ((c⁻¹ • y) 2) ^ 2 ≤ (r / 4 + r / 10 ^ 7) ^ 2 := by
    intro y hy
    have hsm2 : (c⁻¹ • y) 2 = c⁻¹ * y 2 := by simp [smul_eq_mul]
    have hr' : r = c⁻¹ * R := by rw [← hcr, ← mul_assoc, inv_mul_cancel₀ hcne, one_mul]
    rw [cylR_smul (inv_pos.2 hc0).le, hsm2, hr']
    have h1 : (c⁻¹ * cylR y - c⁻¹ * R) ^ 2 + (c⁻¹ * y 2) ^ 2 =
        c⁻¹ ^ 2 * ((cylR y - R) ^ 2 + (y 2) ^ 2) := by ring
    have h2 : (c⁻¹ * R / 4 + c⁻¹ * R / 10 ^ 7) ^ 2 = c⁻¹ ^ 2 * (R / 4 + R / 10 ^ 7) ^ 2 := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hy (by positivity)
  have htor : ∀ x : R3, (r / 4 + r / 10 ^ 7) ^ 2 < (cylR x - r) ^ 2 + (x 2) ^ 2 →
      (R / 4 + R / 10 ^ 7) ^ 2 < (cylR (c • x) - R) ^ 2 + ((c • x) 2) ^ 2 := by
    intro x hx
    have hsm2 : (c • x) 2 = c * x 2 := by simp [smul_eq_mul]
    rw [cylR_smul hc0.le, hsm2]
    have h1 : (c * cylR x - R) ^ 2 + (c * x 2) ^ 2 = c ^ 2 * ((cylR x - r) ^ 2 + (x 2) ^ 2) := by
      rw [← hcr]; ring
    have h2 : (R / 4 + R / 10 ^ 7) ^ 2 = c ^ 2 * (r / 4 + r / 10 ^ 7) ^ 2 := by rw [← hcr]; ring
    rw [h1, h2]
    exact mul_lt_mul_of_pos_left hx (by positivity)
  have htorF : ∀ x : R3, (3 * r / 4 + r / 10 ^ 7) ^ 2 < (cylR x - r) ^ 2 + (x 2) ^ 2 →
      (3 * R / 4 + R / 10 ^ 7) ^ 2 < (cylR (c • x) - R) ^ 2 + ((c • x) 2) ^ 2 := by
    intro x hx
    have hsm2 : (c • x) 2 = c * x 2 := by simp [smul_eq_mul]
    rw [cylR_smul hc0.le, hsm2]
    have h1 : (c * cylR x - R) ^ 2 + (c * x 2) ^ 2 = c ^ 2 * ((cylR x - r) ^ 2 + (x 2) ^ 2) := by
      rw [← hcr]; ring
    have h2 : (3 * R / 4 + R / 10 ^ 7) ^ 2 = c ^ 2 * (3 * r / 4 + r / 10 ^ 7) ^ 2 := by
      rw [← hcr]; ring
    rw [h1, h2]
    exact mul_lt_mul_of_pos_left hx (by positivity)
  refine ⟨T / c, div_pos hT hc0, staircaseRescale S hc0, scaleU c U, scaleF c F,
    scaleP c P, classicalEuler_rescale hc0 hE, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
  · intro t ht
    have :=
      axisymmetric_rescale c 1 (U (c * t))
          (hAx (c * t) (statementAt_rescale_s_root_1_aux_mem hc0 ht))
    rw [hut]; simpa only [one_smul] using this
  · have h0 : scaleU c U 0 = fun x ↦ U 0 (c • x) := by funext x; rw [hu, mul_zero]
    rw [h0]; exact hasCompactSupport_rescale hcne (U 0) hCpt
  · intro x hx
    rw [hu, mul_zero]
    apply hSupp
    rw [cylR_smul hc0.le]
    calc c * cylR x < c * (r / 2) := mul_lt_mul_of_pos_left hx hc0
      _ = R / 2 := by rw [← hcr]; ring
  · intro x hx
    rw [hu, mul_zero]
    exact hTor _ (htor x hx)
  · intro t ht x hx
    obtain ⟨hA, hC⟩ := hSup (c * t) (statementAt_rescale_s_root_1_aux_mem hc0 ht)
        (c • x) (htor x hx)
    refine ⟨?_, ?_⟩
    · rw [hut, angMom_rescale hcne, hA, mul_zero]
    · rw [hcurl, hC, smul_zero]
  · obtain ⟨x₀, hx₀⟩ := hSwirl
    refine ⟨c⁻¹ • x₀, ?_⟩
    have h0 : scaleU c U 0 = fun y ↦ U 0 (c • y) := by funext y; rw [hu, mul_zero]
    rw [h0, angMom_rescale hcne (U 0), hcinv]
    exact mul_ne_zero (inv_ne_zero hcne) hx₀
  · intro i; exact smoothForce_rescale hc0 i (hSF i)
  · obtain ⟨δ, hδ0, hδF⟩ := hδ
    refine ⟨δ / c, div_pos hδ0 hc0, fun t ht x hx ↦ ?_⟩
    rw [hf]
    have : F (c * t) (c • x) = 0 := by
      apply hδF (c * t) (statementAt_rescale_s_root_1_aux_mem hc0 ht)
      rw [cylR_smul hc0.le]
      calc c * cylR x < c * (δ / c) := mul_lt_mul_of_pos_left hx hc0
        _ = δ := mul_div_cancel₀ _ hcne
    rw [this, smul_zero]
  · intro t ht
    rw [hft]
    exact axisymmetric_rescale c c (F (c * t))
        (hAxF (c * t) (statementAt_rescale_s_root_1_aux_mem hc0 ht))
  · intro t ht x hx
    rw [hf, hFsup (c * t) (statementAt_rescale_s_root_1_aux_mem hc0 ht) (c • x)
        (htorF x hx), smul_zero]
  · intro τ hτ
    obtain ⟨y, hyloc, hy⟩ := hRg (c * τ) (statementAt_rescale_s_root_1_aux_mem hc0 hτ)
    refine ⟨c⁻¹ • y, hloc y hyloc, ?_⟩
    rw [stage_rescale, hA, hut, fderiv_angMom_rescale hcne, hcinv]
    exact hy
  · intro τ hτ
    obtain ⟨y, hyloc, hy⟩ := hRv (c * τ) (statementAt_rescale_s_root_1_aux_mem hc0 hτ)
    refine ⟨c⁻¹ • y, hloc y hyloc, ?_⟩
    rw [stage_rescale, hA, hncurl, hcinv]
    have h1 : c * ‖curl3 (U (c * τ)) y‖ ≥ c * (S.A (S.stage (c * τ)) / (2 * R)) :=
      mul_le_mul_of_nonneg_left hy hc0.le
    calc c * ‖curl3 (U (c * τ)) y‖ ≥ c * (S.A (S.stage (c * τ)) / (2 * R)) := h1
      _ = S.A (S.stage (c * τ)) * (c / (2 * R)) := by ring
      _ = S.A (S.stage (c * τ)) / (2 * r) := by rw [hcR]; ring
  · have hfun : (fun τ ↦ (staircaseRescale S hc0).A ((staircaseRescale S hc0).stage τ)) =
        (fun s ↦ S.A (S.stage s)) ∘ fun τ ↦ c * τ := by
      funext τ; simp only [Function.comp, stage_rescale, hA]
    rw [hfun]
    exact hTend.comp (statementAt_rescale_s_root_1_aux_tendsto hc0)
  · intro M
    obtain ⟨T', hT', g, hg, hgi, hgM⟩ := hBKM M
    refine ⟨T' / c, ⟨by have := hT'.1; positivity, div_lt_div_of_pos_right hT'.2 hc0⟩,
      fun τ ↦ c * g (c * τ), fun τ hτ ↦ ?_, ?_, ?_⟩
    · have hcτ := statementAt_rescale_s_root_1_aux_memIcc hc0 hτ
      obtain ⟨hg0, y, hy⟩ := hg (c * τ) hcτ
      refine ⟨mul_nonneg hc0.le hg0, c⁻¹ • y, ?_⟩
      rw [hncurl, hcinv]
      exact mul_le_mul_of_nonneg_left hy hc0.le
    · have h1 : IntervalIntegrable (fun τ ↦ g (c * τ)) volume (0 / c) (T' / c) := hgi.comp_mul_left
      rw [zero_div] at h1
      exact h1.const_mul c
    · have h2 : (∫ τ in (0 : ℝ)..T' / c, c * g (c * τ)) = ∫ τ in (0 : ℝ)..T', g τ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_mul_left g hcne,
          mul_zero, mul_div_cancel₀ _ hcne, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hcne, one_mul]
      rw [h2]; exact hgM
  · obtain ⟨M, hM⟩ := hBd
    refine ⟨max M (c⁻¹ * M), fun τ hτ x ↦ ?_⟩
    have hcτ := statementAt_rescale_s_root_1_aux_mem hc0 hτ
    have h0T : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
    obtain ⟨h1, h2, h3⟩ := hM (c * τ) hcτ (c • x)
    obtain ⟨-, -, h3'⟩ := hM 0 h0T (c • x)
    have hM0 : 0 ≤ M := le_trans (abs_nonneg _) h2
    refine ⟨?_, ?_, ?_⟩
    · have e0 : scaleU c U 0 = fun y ↦ U 0 (c • y) := by funext y; rw [hu, mul_zero]
      rw [hut τ, e0, angMom_rescale hcne (U (c * τ)), angMom_rescale hcne (U 0), ← mul_sub, abs_mul,
        abs_of_pos (inv_pos.2 hc0)]
      exact le_trans (mul_le_mul_of_nonneg_left h1 (inv_pos.2 hc0).le) (le_max_right _ _)
    · rw [hu]; exact h2.trans (le_max_left _ _)
    · have hsm : ∀ i, (c • x) i = c * x i := fun i ↦ by simp [smul_eq_mul]
      rw [hsm, hsm, cylR_smul hc0.le] at h3
      rw [hu]
      have h4 : |x 0 * (U (c * τ) (c • x)) 0 + x 1 * (U (c * τ) (c • x)) 1| ≤ M * cylR x := by
        have e1 : c * x 0 * (U (c * τ) (c • x)) 0 + c * x 1 * (U (c * τ) (c • x)) 1 =
            c * (x 0 * (U (c * τ) (c • x)) 0 + x 1 * (U (c * τ) (c • x)) 1) := by ring
        rw [e1, abs_mul, abs_of_pos hc0] at h3
        have h5 : c * |x 0 * (U (c * τ) (c • x)) 0 + x 1 * (U (c * τ) (c • x)) 1| ≤
            c * (M * cylR x) := by
          linarith
        exact le_of_mul_le_mul_left h5 hc0
      have hcyl : 0 ≤ cylR x := Real.sqrt_nonneg _
      exact h4.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hcyl)
  · intro T' hT' hT'0
    have hcT : c * T' < T := by
      have := hT'; rw [lt_div_iff₀ hc0] at this; linarith [mul_comm T' c]
    have h1 := inLipschitzClass3_rescale hc0 (hCls (c * T') hcT (mul_pos hc0 hT'0))
    rw [mul_div_cancel_left₀ _ hcne] at h1
    exact h1
  · intro T' hT' hT'0 u' hu' hu'0 t ht
    have hcT : c * T' < T := by
      have := hT'; rw [lt_div_iff₀ hc0] at this; linarith [mul_comm T' c]
    have h1 := inLipschitzClass3_rescale (inv_pos.2 hc0) hu'
    rw [scaleF_inv hcne, div_inv_eq_mul, mul_comm] at h1
    have h0' : scaleU c⁻¹ u' 0 = U 0 := by
      funext y
      change u' (c⁻¹ * 0) (c⁻¹ • y) = U 0 y
      rw [mul_zero, hu'0, hu, mul_zero, hcinv]
    have h2 := hUniq (c * T') hcT (mul_pos hc0 hT'0) (scaleU c⁻¹ u') h1 h0' (c * t)
      ⟨mul_nonneg hc0.le ht.1, mul_le_mul_of_nonneg_left ht.2 hc0.le⟩
    funext x
    have h3 := congrArg (fun v : R3 → R3 ↦ v (c • x)) h2
    simp only [scaleU] at h3
    rw [← mul_assoc, inv_mul_cancel₀ hcne, one_mul, smul_smul, inv_mul_cancel₀ hcne, one_smul] at h3
    rw [h3]; rfl

end Ring3D
end EulerBlowup
