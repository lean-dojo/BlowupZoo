/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import EulerBlowup.Geometry.Objects
public import BoussinesqBlowup.TowerData.Ledger
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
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
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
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
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Init

/-!
# The ring force ledger

The ring analogue of the planar force ledger: the residuals of the designed fields are charged to
the layers one at a time. `fGamma` is the swirl leftover of layer `m` and `fOmega` its vorticity
leftover, which also carries the stretching term `(v_r/r) ω` and the part
`r⁻³ ∂_z(2 Γ_{<m} Γ_m + Γ_m²)` of the torque. `rSteer` is the leftover of the steering flow with the
torque of the background alone. `sum_fGamma_eq` and `sum_fOmega_eq` add the layer leftovers up and
recover the residual of the whole swirl and of the whole vorticity, with the torque of the whole
swirl.
-/

public section

noncomputable section
open Real Set Finset

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

/-- Swirl beneath layer `m`: the background `Γ̄` plus the layers `Γ_i` with `i < m`. -/
@[expose] def gammaLt (Γb : R2 → ℝ) (Γ : ℕ → ℝ → R2 → ℝ) (m : ℕ) (t : ℝ) (x : R2) : ℝ :=
  Γb x + ∑ i ∈ range m, Γ i t x

/-- Swirl leftover of layer `m`: `∂_t Γ_m + v_{<m+1} · ∇Γ_m + v_m · ∇Γ_{<m}`, the part of the
transport residual of the swirl charged to layer `m`. -/
@[expose]
def fGamma (Γb : R2 → ℝ) (vSt : ℝ → R2 → R2) (v : ℕ → ℝ → R2 → R2) (Γ : ℕ → ℝ → R2 → ℝ) (m : ℕ)
    (t : ℝ) (x : R2) : ℝ :=
  pdt (Γ m) t x + advect (Tower.velLt vSt v (m + 1) t) (Γ m t) x +
    advect (v m t) (gammaLt Γb Γ m t) x

/-- Vorticity leftover of layer `m`: its transport by the velocity of layers up to `m`, the
transport of the vorticity beneath it by `v_m`, minus the stretching terms `(v_r/r) ω` that involve
layer `m`, and minus the torque share `r⁻³ ∂_z(2 Γ_{<m} Γ_m + Γ_m²)`. -/
@[expose] def fOmega (g : RingGeom) (Γb : R2 → ℝ) (vSt : ℝ → R2 → R2) (omSt : ℝ → R2 → ℝ)
    (v : ℕ → ℝ → R2 → R2) (Γ om : ℕ → ℝ → R2 → ℝ) (m : ℕ) (t : ℝ) (x : R2) : ℝ :=
  pdt (om m) t x + advect (Tower.velLt vSt v (m + 1) t) (om m t) x +
    advect (v m t) (Tower.omegaLt omSt om m t) x -
    (Tower.velLt vSt v (m + 1) t x) 1 / g.rad x * om m t x -
    (v m t x) 1 / g.rad x * Tower.omegaLt omSt om m t x -
    (g.rad x)⁻¹ ^ 3 * pd 0 (fun y ↦ 2 * gammaLt Γb Γ m t y * Γ m t y + Γ m t y ^ 2) x

/-- Vorticity leftover of the steering flow: `∂_t ω_St + v_St · ∇ω_St - (v_{St,r}/r) ω_St` minus the
torque of the background swirl. -/
@[expose] def rSteer (g : RingGeom) (Γb : R2 → ℝ) (vSt : ℝ → R2 → R2) (omSt : ℝ → R2 → ℝ) (t : ℝ)
    (x : R2) : ℝ :=
  pdt omSt t x + advect (vSt t) (omSt t) x - (vSt t x) 1 / g.rad x * omSt t x - torque g Γb x

/-- Summing the swirl leftovers of layers `m < n` gives the transport residual
`∂_t Γ_{<n} + v_{<n} · ∇Γ_{<n}` of the swirl through layer `n`, minus the transport `v_St · ∇Γ̄` of
the background by the steering, for layers differentiable at `(t, x)`. -/
theorem sum_fGamma_eq (Γb : R2 → ℝ) (vSt : ℝ → R2 → R2) (v : ℕ → ℝ → R2 → R2) (Γ : ℕ → ℝ → R2 → ℝ)
    (n : ℕ) (t : ℝ) (x : R2)
    (hΓt : ∀ i < n, DifferentiableWithinAt ℝ (fun τ ↦ Γ i τ x) (Ici 0) t)
    (hΓx : ∀ i < n, DifferentiableAt ℝ (Γ i t) x) (hΓb : DifferentiableAt ℝ Γb x) :
    ∑ m ∈ range n, fGamma Γb vSt v Γ m t x =
      pdt (gammaLt Γb Γ n) t x + advect (Tower.velLt vSt v n t) (gammaLt Γb Γ n t) x
        - advect (vSt t) Γb x := by
  have hΓt' : ∀ i ∈ range n, DifferentiableWithinAt ℝ (fun τ ↦ Γ i τ x) (Ici 0) t :=
    fun i hi ↦ hΓt i (Finset.mem_range.mp hi)
  have hpdt : pdt (gammaLt Γb Γ n) t x = ∑ m ∈ range n, pdt (Γ m) t x := by
    unfold pdt gammaLt
    rw [derivWithin_fun_add (differentiableWithinAt_const _) (DifferentiableWithinAt.fun_sum hΓt'),
      derivWithin_fun_sum hΓt', derivWithin_fun_const, Pi.zero_apply, zero_add]
  have hpd : ∀ k ≤ n, ∀ j : Fin 2,
      pd j (gammaLt Γb Γ k t) x = pd j Γb x + ∑ m ∈ range k, pd j (Γ m t) x := by
    intro k hk j
    unfold pd
    have e1 : gammaLt Γb Γ k t = fun y ↦ Γb y + ∑ i ∈ range k, Γ i t y := rfl
    have hdiff : ∀ i ∈ range k, DifferentiableAt ℝ (Γ i t) x :=
      fun i hi ↦ hΓx i (lt_of_lt_of_le (Finset.mem_range.mp hi) hk)
    rw [e1, fderiv_fun_add hΓb (DifferentiableAt.fun_sum hdiff), fderiv_fun_sum hdiff,
      add_apply, _root_.sum_apply]
  have hadv_g : ∀ k ≤ n, ∀ w : R2 → R2,
      advect w (gammaLt Γb Γ k t) x = advect w Γb x + ∑ m ∈ range k, advect w (Γ m t) x := by
    intro k hk w
    unfold advect
    rw [hpd k hk 0, hpd k hk 1, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum,
      Finset.sum_add_distrib]
    ring
  have hvel : ∀ k, ∀ j : Fin 2,
      (Tower.velLt vSt v k t x) j = (vSt t x) j + ∑ i ∈ range k, (v i t x) j := by
    intro k j
    simp only [Tower.velLt, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply]
  have hadv_u : ∀ k, ∀ G : R2 → ℝ, advect (Tower.velLt vSt v k t) G x =
      advect (vSt t) G x + ∑ i ∈ range k, advect (v i t) G x := by
    intro k G
    unfold advect
    rw [hvel k 0, hvel k 1, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul,
      Finset.sum_add_distrib]
    ring
  have l2 : ∑ m ∈ range n, advect (Tower.velLt vSt v (m + 1) t) (Γ m t) x =
      ∑ m ∈ range n, (advect (vSt t) (Γ m t) x +
        ∑ i ∈ range (m + 1), advect (v i t) (Γ m t) x) :=
    Finset.sum_congr rfl (fun m _ ↦ hadv_u (m + 1) (Γ m t))
  have l3 : ∑ m ∈ range n, advect (v m t) (gammaLt Γb Γ m t) x =
      ∑ m ∈ range n, (advect (v m t) Γb x + ∑ i ∈ range m, advect (v m t) (Γ i t) x) :=
    Finset.sum_congr rfl (fun m hm ↦ hadv_g m (Finset.mem_range.mp hm).le (v m t))
  have r2 : advect (Tower.velLt vSt v n t) (gammaLt Γb Γ n t) x =
      (advect (vSt t) Γb x + ∑ m ∈ range n, advect (vSt t) (Γ m t) x) +
        ∑ i ∈ range n, (advect (v i t) Γb x + ∑ m ∈ range n, advect (v i t) (Γ m t) x) := by
    rw [hadv_u n, hadv_g n le_rfl]
    congr 1
    exact Finset.sum_congr rfl (fun i _ ↦ hadv_g n le_rfl (v i t))
  have comb := Tower.sum_triangle_add_sum_triangle (fun i m ↦ advect (v i t) (Γ m t) x) n
  beta_reduce at comb
  have comm : ∑ i ∈ range n, ∑ m ∈ range n, advect (v i t) (Γ m t) x =
      ∑ m ∈ range n, ∑ i ∈ range n, advect (v i t) (Γ m t) x := Finset.sum_comm
  unfold fGamma
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, l2, l3, Finset.sum_add_distrib,
    Finset.sum_add_distrib, hpdt, r2, Finset.sum_add_distrib, comm]
  linarith [comb]

/-- Telescoping of the torque shares: `∑_{m<n} (2 Γ_{<m} Γ_m + Γ_m²) = Γ_{<n}² - Γ̄²`. -/
private theorem s_cyl_0_aux_tele (Γb : R2 → ℝ) (Γ : ℕ → ℝ → R2 → ℝ) (n : ℕ) (t : ℝ) (y : R2) :
    ∑ m ∈ range n, (2 * gammaLt Γb Γ m t y * Γ m t y + Γ m t y ^ 2) =
      gammaLt Γb Γ n t y ^ 2 - Γb y ^ 2 := by
  induction n with
  | zero => simp [gammaLt]
  | succ n ih =>
    have hs : gammaLt Γb Γ (n + 1) t y = gammaLt Γb Γ n t y + Γ n t y := by
      unfold gammaLt
      rw [Finset.sum_range_succ]
      ring
    rw [Finset.sum_range_succ, ih, hs]
    ring

/-- Summing the vorticity leftovers of layers `m < n` gives the vorticity residual of the flow
through layer `n`, `∂_t ω + v · ∇ω - (v_r/r) ω - r⁻³ ∂_z(Γ_{<n}²)`, minus the steering leftover
`rSteer`, for fields differentiable at `(t, x)`. -/
theorem sum_fOmega_eq (g : RingGeom) (Γb : R2 → ℝ) (vSt : ℝ → R2 → R2) (omSt : ℝ → R2 → ℝ)
    (v : ℕ → ℝ → R2 → R2) (Γ om : ℕ → ℝ → R2 → ℝ) (n : ℕ) (t : ℝ) (x : R2)
    (hωt : ∀ i < n, DifferentiableWithinAt ℝ (fun τ ↦ om i τ x) (Ici 0) t)
    (hωx : ∀ i < n, DifferentiableAt ℝ (om i t) x)
    (hΓx : ∀ i < n, DifferentiableAt ℝ (Γ i t) x) (hΓb : DifferentiableAt ℝ Γb x)
    (hstt : DifferentiableWithinAt ℝ (fun τ ↦ omSt τ x) (Ici 0) t)
    (hstx : DifferentiableAt ℝ (omSt t) x) :
    ∑ m ∈ range n, fOmega g Γb vSt omSt v Γ om m t x =
      pdt (Tower.omegaLt omSt om n) t x +
        advect (Tower.velLt vSt v n t) (Tower.omegaLt omSt om n t) x
        - (Tower.velLt vSt v n t x) 1 / g.rad x * Tower.omegaLt omSt om n t x
        - torque g (gammaLt Γb Γ n t) x - rSteer g Γb vSt omSt t x := by
  have hωt' : ∀ i ∈ range n, DifferentiableWithinAt ℝ (fun τ ↦ om i τ x) (Ici 0) t :=
    fun i hi ↦ hωt i (Finset.mem_range.mp hi)
  have hpdtO : pdt (Tower.omegaLt omSt om n) t x = pdt omSt t x + ∑ m ∈ range n,
      pdt (om m) t x := by
    unfold pdt Tower.omegaLt
    rw [derivWithin_fun_add hstt (DifferentiableWithinAt.fun_sum hωt'), derivWithin_fun_sum hωt']
  have hpdO : ∀ k ≤ n, ∀ j : Fin 2,
      pd j (Tower.omegaLt omSt om k t) x = pd j (omSt t) x + ∑ m ∈ range k, pd j (om m t) x := by
    intro k hk j
    unfold pd
    have e1 : Tower.omegaLt omSt om k t = fun y ↦ omSt t y + ∑ i ∈ range k, om i t y := rfl
    have hdiff : ∀ i ∈ range k, DifferentiableAt ℝ (om i t) x :=
      fun i hi ↦ hωx i (lt_of_lt_of_le (Finset.mem_range.mp hi) hk)
    rw [e1, fderiv_fun_add hstx (DifferentiableAt.fun_sum hdiff), fderiv_fun_sum hdiff,
      add_apply, _root_.sum_apply]
  have hadv_g : ∀ k ≤ n, ∀ w : R2 → R2, advect w (Tower.omegaLt omSt om k t) x =
      advect w (omSt t) x + ∑ m ∈ range k, advect w (om m t) x := by
    intro k hk w
    unfold advect
    rw [hpdO k hk 0, hpdO k hk 1, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum,
      Finset.sum_add_distrib]
    ring
  have hvel : ∀ k, ∀ j : Fin 2,
      (Tower.velLt vSt v k t x) j = (vSt t x) j + ∑ i ∈ range k, (v i t x) j := by
    intro k j
    simp only [Tower.velLt, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply]
  have hadv_u : ∀ k, ∀ G : R2 → ℝ, advect (Tower.velLt vSt v k t) G x =
      advect (vSt t) G x + ∑ i ∈ range k, advect (v i t) G x := by
    intro k G
    unfold advect
    rw [hvel k 0, hvel k 1, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul,
      Finset.sum_add_distrib]
    ring
  have e2 : ∑ m ∈ range n, advect (Tower.velLt vSt v (m + 1) t) (om m t) x =
      ∑ m ∈ range n, advect (vSt t) (om m t) x +
        ∑ m ∈ range n, ∑ i ∈ range (m + 1), advect (v i t) (om m t) x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun m _ ↦ hadv_u (m + 1) (om m t))
  have e3 : ∑ m ∈ range n, advect (v m t) (Tower.omegaLt omSt om m t) x =
      ∑ m ∈ range n, advect (v m t) (omSt t) x +
        ∑ m ∈ range n, ∑ i ∈ range m, advect (v m t) (om i t) x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun m hm ↦ hadv_g m (Finset.mem_range.mp hm).le (v m t))
  have r2 : advect (Tower.velLt vSt v n t) (Tower.omegaLt omSt om n t) x =
      advect (vSt t) (omSt t) x + ∑ m ∈ range n, advect (vSt t) (om m t) x +
        (∑ i ∈ range n, advect (v i t) (omSt t) x +
          ∑ i ∈ range n, ∑ m ∈ range n, advect (v i t) (om m t) x) := by
    rw [hadv_u n, hadv_g n le_rfl, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl (fun i _ ↦ hadv_g n le_rfl (v i t))
  have comb := Tower.sum_triangle_add_sum_triangle (fun i m ↦ advect (v i t) (om m t) x) n
  beta_reduce at comb
  have comm : ∑ i ∈ range n, ∑ m ∈ range n, advect (v i t) (om m t) x =
      ∑ m ∈ range n, ∑ i ∈ range n, advect (v i t) (om m t) x := Finset.sum_comm
  have hq_u : ∀ k, ∀ a : ℝ, (Tower.velLt vSt v k t x) 1 / g.rad x * a =
      (vSt t x) 1 / g.rad x * a + ∑ i ∈ range k, (v i t x) 1 / g.rad x * a := by
    intro k a
    rw [hvel k 1, add_div, add_mul, Finset.sum_div, Finset.sum_mul]
  have hq_g : ∀ k, ∀ a : ℝ, a * Tower.omegaLt omSt om k t x =
      a * omSt t x + ∑ i ∈ range k, a * om i t x := by
    intro k a
    unfold Tower.omegaLt
    rw [mul_add, Finset.mul_sum]
  have e4 : ∑ m ∈ range n, (Tower.velLt vSt v (m + 1) t x) 1 / g.rad x * om m t x =
      ∑ m ∈ range n, (vSt t x) 1 / g.rad x * om m t x +
        ∑ m ∈ range n, ∑ i ∈ range (m + 1), (v i t x) 1 / g.rad x * om m t x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun m _ ↦ hq_u (m + 1) (om m t x))
  have e5 : ∑ m ∈ range n, (v m t x) 1 / g.rad x * Tower.omegaLt omSt om m t x =
      ∑ m ∈ range n, (v m t x) 1 / g.rad x * omSt t x +
        ∑ m ∈ range n, ∑ i ∈ range m, (v m t x) 1 / g.rad x * om i t x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun m _ ↦ hq_g m _)
  have r5 : (Tower.velLt vSt v n t x) 1 / g.rad x * Tower.omegaLt omSt om n t x =
      (vSt t x) 1 / g.rad x * omSt t x + ∑ m ∈ range n, (vSt t x) 1 / g.rad x * om m t x +
        (∑ i ∈ range n, (v i t x) 1 / g.rad x * omSt t x +
          ∑ i ∈ range n, ∑ m ∈ range n, (v i t x) 1 / g.rad x * om m t x) := by
    rw [hq_u n, hq_g n, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl (fun i _ ↦ hq_g n _)
  have comb2 := Tower.sum_triangle_add_sum_triangle (fun i m ↦ (v i t x) 1 / g.rad x * om m t x) n
  beta_reduce at comb2
  have comm2 : ∑ i ∈ range n, ∑ m ∈ range n, (v i t x) 1 / g.rad x * om m t x =
      ∑ m ∈ range n, ∑ i ∈ range n, (v i t x) 1 / g.rad x * om m t x := Finset.sum_comm
  have hB : ∀ k ≤ n, DifferentiableAt ℝ (gammaLt Γb Γ k t) x := by
    intro k hk
    have hdiff : ∀ i ∈ range k, DifferentiableAt ℝ (Γ i t) x :=
      fun i hi ↦ hΓx i (lt_of_lt_of_le (Finset.mem_range.mp hi) hk)
    exact hΓb.fun_add (DifferentiableAt.fun_sum hdiff)
  have hS : ∀ m ∈ range n,
      DifferentiableAt ℝ (fun y ↦ 2 * gammaLt Γb Γ m t y * Γ m t y + Γ m t y ^ 2) x := by
    intro m hm
    have hm' : m < n := Finset.mem_range.mp hm
    exact (((hB m hm'.le).const_mul 2).fun_mul (hΓx m hm')).fun_add ((hΓx m hm').fun_pow 2)
  have e6 : ∑ m ∈ range n, (g.rad x)⁻¹ ^ 3 *
        pd 0 (fun y ↦ 2 * gammaLt Γb Γ m t y * Γ m t y + Γ m t y ^ 2) x =
      torque g (gammaLt Γb Γ n t) x - torque g Γb x := by
    rw [← Finset.mul_sum]
    unfold torque
    rw [← mul_sub]
    congr 1
    unfold pd
    rw [← _root_.sum_apply, ← fderiv_fun_sum hS, ← sub_apply,
      ← fderiv_fun_sub ((hB n le_rfl).fun_pow 2) (hΓb.fun_pow 2)]
    congr 2
    funext y
    exact s_cyl_0_aux_tele Γb Γ n t y
  have eT : ∑ m ∈ range n, fOmega g Γb vSt omSt v Γ om m t x =
      ∑ m ∈ range n, pdt (om m) t x +
        ∑ m ∈ range n, advect (Tower.velLt vSt v (m + 1) t) (om m t) x +
        ∑ m ∈ range n, advect (v m t) (Tower.omegaLt omSt om m t) x -
        ∑ m ∈ range n, (Tower.velLt vSt v (m + 1) t x) 1 / g.rad x * om m t x -
        ∑ m ∈ range n, (v m t x) 1 / g.rad x * Tower.omegaLt omSt om m t x -
        ∑ m ∈ range n, (g.rad x)⁻¹ ^ 3 *
          pd 0 (fun y ↦ 2 * gammaLt Γb Γ m t y * Γ m t y + Γ m t y ^ 2) x := by
    unfold fOmega
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        Finset.sum_add_distrib,
      Finset.sum_add_distrib]
  unfold rSteer
  rw [eT, e2, e3, e4, e5, e6, hpdtO, r2, r5, comm, comm2]
  linarith [comb, comb2]

end Tower
end EulerBlowup.Ring
