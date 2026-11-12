/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.CNorm.SumProd
import BoussinesqBlowup.Layer.LayerSup
import BoussinesqBlowup.Layer.Stage.StageProposition.Force
import BoussinesqBlowup.Layer.TimeRates.Shear.StructuredShear.CorrectorRows
import Mathlib.Analysis.Complex.ExponentialBounds

import BoussinesqBlowup.Layer.TimeRates.Force.Corrector.RealPacket
public import BoussinesqBlowup.Layer.TimeRates.Shear.NonlocalShear
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Time rates of the corrector residual and the regularity constants

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `time_rates_force_corr_aux_dsupp`: A family that vanishes outside a closed set `K` at every time
  of `J` has each time derivative supported in `K`.
* `sum_choose_mul_le_mul_add_pow`: A binomial convolution of geometric bounds `a i ≤ α x ^ i` and `b
  i ≤ β y ^ i` is at most `α β (x + y) ^ n`.
* `kmaxβ`: The largest space order `m₀ + 2 + (M + 1)(2M + 2)` of the background rows `BgTimeData`,
  written in terms of `β`.
* `halvingChain`: The dyadic values `(1/80) / 2^i` for `i ≤ ⌊log₂(1/(80β))⌋ + 1`, the values of the
  halving rule from `1/80` down to `β` and one step past it.
* `CfAt`: The constants of the time rows of the layer fields (`nthrRates_spec`) at the exponent
  `β'`, with gauge exponent `Cg β'`.
* `Ereg`: The exponent of `log N` in the regularity statements at time order `n` and exponent `β`: a
  sum of `4 Cg β + 8/β + 8`, the square `(n + kmaxβ β + 3)^2`, and the field constants `CfAt` of
  every value of `halvingChain β` up to order `n + kmaxβ β + 1`.
* `Kreg`: The polynomial factor `(n + kmaxβ β + 2)^4` of the regularity statements at time order `n`
  and exponent `β`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup
namespace Layer

open PDE

/-- A family that vanishes outside a closed set `K` at every time of `J` has each time derivative
supported in `K`. -/
theorem time_rates_force_corr_aux_dsupp {J : Set ℝ} {f : ℝ → R2 → ℝ} {K : Set R2} (hK : IsClosed K)
    (hf : ∀ s ∈ J, ∀ x ∉ K, f s x = 0) (n : ℕ) {t : ℝ} (ht : t ∈ J) :
    tsupport (fun x ↦ iteratedDerivWithin n (fun s ↦ f s x) J t) ⊆ K := by
  refine closure_minimal (fun x hx ↦ ?_) hK
  by_contra hx'
  refine hx ?_
  have heq : Set.EqOn (fun s ↦ f s x) (fun _ ↦ (0 : ℝ)) J := fun s hs ↦ hf s hs x hx'
  change iteratedDerivWithin n (fun s ↦ f s x) J t = 0
  rw [iteratedDerivWithin_congr heq ht, iteratedDerivWithin_const]; simp

/-- A binomial convolution of geometric bounds `a i ≤ α x ^ i` and `b i ≤ β y ^ i` is at most
`α β (x + y) ^ n`. -/
theorem sum_choose_mul_le_mul_add_pow {n : ℕ} {a b : ℕ → ℝ} {α β x y : ℝ} (hb0 : ∀ i ≤ n, 0 ≤ b i)
    (hα : 0 ≤ α) (hx : 0 ≤ x) (ha : ∀ i ≤ n, a i ≤ α * x ^ i) (hb : ∀ i ≤ n, b i ≤ β * y ^ i) :
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (a i * b (n - i)) ≤ α * β * (x + y) ^ n := by
  rw [add_pow, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc (n.choose i : ℝ) * (a i * b (n - i)) ≤
        (n.choose i : ℝ) * ((α * x ^ i) * (β * y ^ (n - i))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (ha i hin) (hb _ (Nat.sub_le _ _)) (hb0 _ (Nat.sub_le _ _))
          (mul_nonneg hα (pow_nonneg hx i))) (Nat.cast_nonneg _)
    _ = α * β * (x ^ i * y ^ (n - i) * (n.choose i : ℝ)) := by ring

/-- The largest space order `m₀ + 2 + (M + 1)(2M + 2)` of the background rows `BgTimeData`, written
in terms of `β`. -/
@[expose] def kmaxβ (β : ℝ) : ℕ := (Nat.floor (1 / (8 * β)) - 10) + 2 + (Nat.ceil (1 / β ^ 2) + 1) *
    (2 * Nat.ceil (1 / β ^ 2) + 2)

/-- The dyadic values `(1/80) / 2^i` for `i ≤ ⌊log₂(1/(80β))⌋ + 1`, the values of the halving rule
from `1/80` down to `β` and one step past it. -/
@[expose] def halvingChain (β : ℝ) : Finset ℝ :=
  (Finset.range (Nat.floor (Real.logb 2 ((1 / 80) / β)) + 2)).image (fun i : ℕ ↦
    (1 / 80 : ℝ) / 2 ^ i)

/-- The constants of the time rows of the layer fields (`nthrRates_spec`) at the exponent `β'`, with
gauge exponent `Cg β'`. -/
@[expose] def CfAt (Pr : Profiles) (Cg : ℝ → ℝ) (β' : ℝ) : ℕ → ℝ :=
  Classical.choose (nthrRates_spec Pr β' (Cg β'))

/-- The exponent of `log N` in the regularity statements at time order `n` and exponent `β`: a sum
of `4 Cg β + 8/β + 8`, the square `(n + kmaxβ β + 3)^2`, and the field constants `CfAt` of every
value of `halvingChain β` up to order `n + kmaxβ β + 1`. -/
@[expose] def Ereg (Pr : Profiles) (Cg : ℝ → ℝ) (n : ℕ) (β : ℝ) : ℝ :=
  4 * Cg β + 8 / β + 8 + ((n : ℝ) + (kmaxβ β : ℝ) + 3) ^ 2 +
    ∑ β' ∈ halvingChain β, ∑ i ∈ Finset.range (n + kmaxβ β + 2), CfAt Pr Cg β' i

/-- The polynomial factor `(n + kmaxβ β + 2)^4` of the regularity statements at time order `n` and
exponent `β`. -/
@[expose] def Kreg (n : ℕ) (β : ℝ) : ℝ := ((n : ℝ) + (kmaxβ β : ℝ) + 2) ^ 4

end Layer
end BoussinesqBlowup
