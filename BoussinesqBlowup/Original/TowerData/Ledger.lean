/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Main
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
# The ledger of the layer residuals

The residual of each layer, `fTheta` for the temperature and `fOmega` for the vorticity, measured
against the background of the layers below it and the stirrer, and the stirrer's own vorticity
residual `fSteer`. Summed over the layers they telescope into the Boussinesq residual of the whole
partial sum (`sum_fTheta_eq`, `sum_fOmega_eq`). Chapter 10 uses the identities to write the force of
the blowup solution as a sum of layer residuals.
-/

public section

noncomputable section
open Real Set Finset

namespace BoussinesqBlowup
namespace Tower

/-- The temperature of layers `0` to `m - 1`. -/
@[expose] def thetaLt (θ : ℕ → ℝ → R2 → ℝ) (m : ℕ) (t : ℝ) (x : R2) : ℝ := ∑ i ∈ range m, θ i t x

/-- The vorticity of layers `0` to `m - 1` plus the stirrer vorticity `omSt`. -/
@[expose] def omegaLt (omSt : ℝ → R2 → ℝ) (om : ℕ → ℝ → R2 → ℝ) (m : ℕ) (t : ℝ) (x : R2) : ℝ :=
  omSt t x + ∑ i ∈ range m, om i t x

/-- The velocity of layers `0` to `m - 1` plus the stirrer velocity `uSt`. -/
@[expose] def velLt (uSt : ℝ → R2 → R2) (u : ℕ → ℝ → R2 → R2) (m : ℕ) (t : ℝ) (x : R2) : R2 :=
  uSt t x + ∑ i ∈ range m, u i t x

/-- The temperature residual of layer `m`: `∂_t θ_m` plus its transport by the velocity of layers
`0` to `m`, plus the transport of the older temperature by `u_m`. -/
@[expose] def fTheta (uSt : ℝ → R2 → R2) (u : ℕ → ℝ → R2 → R2) (θ : ℕ → ℝ → R2 → ℝ) (m : ℕ) (t : ℝ)
    (x : R2) : ℝ :=
  pdt (θ m) t x + advect (velLt uSt u (m + 1) t) (θ m t) x + advect (u m t) (thetaLt θ m t) x

/-- The vorticity residual of layer `m`: `∂_t ω_m` plus its transport by the velocity of layers `0`
to `m`, plus the transport of the older vorticity by `u_m`, minus the buoyancy `κ ∂_1 θ_m`. -/
@[expose] def fOmega (κ : ℝ) (uSt : ℝ → R2 → R2) (omSt : ℝ → R2 → ℝ) (u : ℕ → ℝ → R2 → R2)
    (θ om : ℕ → ℝ → R2 → ℝ) (m : ℕ) (t : ℝ) (x : R2) : ℝ :=
  pdt (om m) t x + advect (velLt uSt u (m + 1) t) (om m t) x +
    advect (u m t) (omegaLt omSt om m t) x - κ * pd 0 (θ m t) x

/-- The residual of the stirrer vorticity under its own transport, `∂_t ω_St + u_St · ∇ω_St`. -/
@[expose] def fSteer (uSt : ℝ → R2 → R2) (omSt : ℝ → R2 → ℝ) (t : ℝ) (x : R2) : ℝ :=
  pdt omSt t x + advect (uSt t) (omSt t) x

/-- Splitting the square `range n × range n` into the parts `i ≤ m` and `i > m`, the reindexing step
of the telescoping identities. -/
theorem sum_triangle_add_sum_triangle (a : ℕ → ℕ → ℝ) (n : ℕ) :
    ∑ m ∈ range n, ∑ i ∈ range (m + 1), a i m + ∑ m ∈ range n, ∑ i ∈ range m, a m i =
      ∑ m ∈ range n, ∑ i ∈ range n, a i m := by
  induction n with
  | zero => simp
  | succ n ih =>
    have s1 : ∑ m ∈ range (n + 1), ∑ i ∈ range (m + 1), a i m =
        ∑ m ∈ range n, ∑ i ∈ range (m + 1), a i m + ∑ i ∈ range (n + 1), a i n :=
      Finset.sum_range_succ _ _
    have s2 : ∑ m ∈ range (n + 1), ∑ i ∈ range m, a m i =
        ∑ m ∈ range n, ∑ i ∈ range m, a m i + ∑ i ∈ range n, a n i :=
      Finset.sum_range_succ _ _
    have s3 : ∑ m ∈ range (n + 1), ∑ i ∈ range (n + 1), a i m =
        ∑ m ∈ range n, ∑ i ∈ range (n + 1), a i m + ∑ i ∈ range (n + 1), a i n :=
      Finset.sum_range_succ _ _
    have s4 : ∀ m, ∑ i ∈ range (n + 1), a i m = ∑ i ∈ range n, a i m + a n m :=
      fun m ↦ Finset.sum_range_succ _ _
    rw [s1, s2, s3, Finset.sum_congr rfl (fun m _ ↦ s4 m), Finset.sum_add_distrib, ← ih]
    ring

/-- The temperature residuals of layers `0` to `n - 1` sum to the transport residual
`∂_t θ + u · ∇θ` of their total temperature by their total velocity with the stirrer. -/
theorem sum_fTheta_eq (uSt : ℝ → R2 → R2) (u : ℕ → ℝ → R2 → R2) (θ : ℕ → ℝ → R2 → ℝ) (n : ℕ)
    (t : ℝ) (x : R2)
    (hθt : ∀ i < n, DifferentiableWithinAt ℝ (fun τ ↦ θ i τ x) (Ici 0) t)
    (hθx : ∀ i < n, DifferentiableAt ℝ (θ i t) x) :
    ∑ m ∈ range n, fTheta uSt u θ m t x =
      pdt (thetaLt θ n) t x + advect (velLt uSt u n t) (thetaLt θ n t) x := by
  have hpdt : pdt (thetaLt θ n) t x = ∑ m ∈ range n, pdt (θ m) t x := by
    unfold pdt thetaLt
    exact derivWithin_fun_sum (fun i hi ↦ hθt i (Finset.mem_range.mp hi))
  have hpd : ∀ k ≤ n, ∀ j : Fin 2, pd j (thetaLt θ k t) x = ∑ m ∈ range k, pd j (θ m t) x := by
    intro k hk j
    unfold pd
    have e1 : thetaLt θ k t = fun y ↦ ∑ i ∈ range k, θ i t y := rfl
    rw [e1, fderiv_fun_sum (fun i hi ↦ hθx i (lt_of_lt_of_le (Finset.mem_range.mp hi) hk)),
      _root_.sum_apply]
  have hadv_g : ∀ k ≤ n, ∀ v : R2 → R2,
      advect v (thetaLt θ k t) x = ∑ m ∈ range k, advect v (θ m t) x := by
    intro k hk v
    unfold advect
    rw [hpd k hk 0, hpd k hk 1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hvel : ∀ k, ∀ j : Fin 2,
      (velLt uSt u k t x) j = (uSt t x) j + ∑ i ∈ range k, (u i t x) j := by
    intro k j
    simp only [velLt, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply]
  have hadv_u : ∀ k, ∀ g : R2 → ℝ, advect (velLt uSt u k t) g x =
      advect (uSt t) g x + ∑ i ∈ range k, advect (u i t) g x := by
    intro k g
    unfold advect
    rw [hvel k 0, hvel k 1, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul,
      Finset.sum_add_distrib]
    ring
  have l2 : ∑ m ∈ range n, advect (velLt uSt u (m + 1) t) (θ m t) x =
      ∑ m ∈ range n, (advect (uSt t) (θ m t) x +
        ∑ i ∈ range (m + 1), advect (u i t) (θ m t) x) :=
    Finset.sum_congr rfl (fun m _ ↦ hadv_u (m + 1) (θ m t))
  have l3 : ∑ m ∈ range n, advect (u m t) (thetaLt θ m t) x =
      ∑ m ∈ range n, ∑ i ∈ range m, advect (u m t) (θ i t) x :=
    Finset.sum_congr rfl (fun m hm ↦ hadv_g m (Finset.mem_range.mp hm).le (u m t))
  have r2 : advect (velLt uSt u n t) (thetaLt θ n t) x =
      ∑ m ∈ range n, advect (uSt t) (θ m t) x +
        ∑ i ∈ range n, ∑ m ∈ range n, advect (u i t) (θ m t) x := by
    rw [hadv_u n, hadv_g n le_rfl]
    congr 1
    exact Finset.sum_congr rfl (fun i _ ↦ hadv_g n le_rfl (u i t))
  have comb := sum_triangle_add_sum_triangle (fun i m ↦ advect (u i t) (θ m t) x) n
  beta_reduce at comb
  have comm : ∑ i ∈ range n, ∑ m ∈ range n, advect (u i t) (θ m t) x =
      ∑ m ∈ range n, ∑ i ∈ range n, advect (u i t) (θ m t) x := Finset.sum_comm
  unfold fTheta
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, l2, Finset.sum_add_distrib, l3, hpdt, r2,
    comm]
  linarith [comb]

/-- The vorticity residuals of layers `0` to `n - 1` sum to the Boussinesq vorticity residual of the
partial sum, `∂_t ω + u · ∇ω - κ ∂_1 θ`, less the stirrer residual `fSteer`. -/
theorem sum_fOmega_eq (κ : ℝ) (uSt : ℝ → R2 → R2) (omSt : ℝ → R2 → ℝ) (u : ℕ → ℝ → R2 → R2)
    (θ om : ℕ → ℝ → R2 → ℝ) (n : ℕ) (t : ℝ) (x : R2)
    (homt : ∀ i < n, DifferentiableWithinAt ℝ (fun τ ↦ om i τ x) (Ici 0) t)
    (homx : ∀ i < n, DifferentiableAt ℝ (om i t) x) (hθx : ∀ i < n, DifferentiableAt ℝ (θ i t) x)
    (hst : DifferentiableWithinAt ℝ (fun τ ↦ omSt τ x) (Ici 0) t)
    (hsx : DifferentiableAt ℝ (omSt t) x) :
    ∑ m ∈ range n, fOmega κ uSt omSt u θ om m t x =
      pdt (omegaLt omSt om n) t x + advect (velLt uSt u n t) (omegaLt omSt om n t) x -
        κ * pd 0 (thetaLt θ n t) x - fSteer uSt omSt t x := by
  have hpdtO : pdt (omegaLt omSt om n) t x = pdt omSt t x + ∑ m ∈ range n, pdt (om m) t x := by
    unfold pdt omegaLt
    rw [derivWithin_fun_add hst
      (DifferentiableWithinAt.fun_sum (fun i hi ↦ homt i (Finset.mem_range.mp hi))),
      derivWithin_fun_sum (fun i hi ↦ homt i (Finset.mem_range.mp hi))]
  have hpdO : ∀ k ≤ n, ∀ j : Fin 2,
      pd j (omegaLt omSt om k t) x = pd j (omSt t) x + ∑ m ∈ range k, pd j (om m t) x := by
    intro k hk j
    unfold pd
    have e1 : omegaLt omSt om k t = fun y ↦ omSt t y + ∑ i ∈ range k, om i t y := rfl
    have hdiff : ∀ i ∈ range k, DifferentiableAt ℝ (om i t) x :=
      fun i hi ↦ homx i (lt_of_lt_of_le (Finset.mem_range.mp hi) hk)
    rw [e1, fderiv_fun_add hsx (DifferentiableAt.fun_sum hdiff), fderiv_fun_sum hdiff,
      add_apply, _root_.sum_apply]
  have hpdT : pd 0 (thetaLt θ n t) x = ∑ m ∈ range n, pd 0 (θ m t) x := by
    unfold pd
    have e1 : thetaLt θ n t = fun y ↦ ∑ i ∈ range n, θ i t y := rfl
    rw [e1, fderiv_fun_sum (fun i hi ↦ hθx i (Finset.mem_range.mp hi)),
      _root_.sum_apply]
  have hadv_g : ∀ k ≤ n, ∀ v : R2 → R2, advect v (omegaLt omSt om k t) x =
      advect v (omSt t) x + ∑ m ∈ range k, advect v (om m t) x := by
    intro k hk v
    unfold advect
    rw [hpdO k hk 0, hpdO k hk 1, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum,
      Finset.sum_add_distrib]
    ring
  have hvel : ∀ k, ∀ j : Fin 2,
      (velLt uSt u k t x) j = (uSt t x) j + ∑ i ∈ range k, (u i t x) j := by
    intro k j
    simp only [velLt, PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply]
  have hadv_u : ∀ k, ∀ g : R2 → ℝ, advect (velLt uSt u k t) g x =
      advect (uSt t) g x + ∑ i ∈ range k, advect (u i t) g x := by
    intro k g
    unfold advect
    rw [hvel k 0, hvel k 1, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul,
      Finset.sum_add_distrib]
    ring
  have l2 : ∑ m ∈ range n, advect (velLt uSt u (m + 1) t) (om m t) x =
      ∑ m ∈ range n, (advect (uSt t) (om m t) x +
        ∑ i ∈ range (m + 1), advect (u i t) (om m t) x) :=
    Finset.sum_congr rfl (fun m _ ↦ hadv_u (m + 1) (om m t))
  have l3 : ∑ m ∈ range n, advect (u m t) (omegaLt omSt om m t) x =
      ∑ m ∈ range n, (advect (u m t) (omSt t) x + ∑ i ∈ range m, advect (u m t) (om i t) x) :=
    Finset.sum_congr rfl (fun m hm ↦ hadv_g m (Finset.mem_range.mp hm).le (u m t))
  have l4 : ∑ m ∈ range n, κ * pd 0 (θ m t) x = κ * ∑ m ∈ range n, pd 0 (θ m t) x :=
    (Finset.mul_sum _ _ _).symm
  have r2 : advect (velLt uSt u n t) (omegaLt omSt om n t) x =
      (advect (uSt t) (omSt t) x + ∑ m ∈ range n, advect (uSt t) (om m t) x) +
        ∑ i ∈ range n, (advect (u i t) (omSt t) x +
          ∑ m ∈ range n, advect (u i t) (om m t) x) := by
    rw [hadv_u n, hadv_g n le_rfl]
    congr 1
    exact Finset.sum_congr rfl (fun i _ ↦ hadv_g n le_rfl (u i t))
  have comb := sum_triangle_add_sum_triangle (fun i m ↦ advect (u i t) (om m t) x) n
  beta_reduce at comb
  have comm : ∑ i ∈ range n, ∑ m ∈ range n, advect (u i t) (om m t) x =
      ∑ m ∈ range n, ∑ i ∈ range n, advect (u i t) (om m t) x := Finset.sum_comm
  unfold fOmega fSteer
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, l2, l3, l4,
    Finset.sum_add_distrib, Finset.sum_add_distrib, hpdtO, r2, Finset.sum_add_distrib, hpdT, comm]
  linarith [comb]

end Tower
end BoussinesqBlowup
