/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import EulerBlowup.TowerData.State
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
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
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Echelon.Zsqrtd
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
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Drift of consecutive nodes

The separation lemma for consecutive nodes of the ring tower. Write the separation of node `m + 1`
from node `m` as `δ_⊥` across and `δ_∥` along the crests of layer `m`, with phase offset
`Φ = |ξ_m| δ_⊥`. `DriftHyps` packages the scalar facts a stage supplies: a stage of length at most
2, the stretched frequency between `2^(-1/2) N` and `6.5 N/ψ₀`, the cancelled phase equation and the
along-crest equation with their error bounds, small integrals, and the starting bounds.
`node_separation_le` bounds the separation over the whole stage by a two-step bootstrap
(`lemma984_separation_boot1_aux`, `lemma984_separation_boot2_aux`). The proof uses `c = 230000`
and `k = 5`, and `driftC`, `driftK` are constants chosen from the statement.

`pairing_integrated` is the integrated form `|Φ(t)| ≤ |Φ(a)| + ∫ g` of a derivative bound. The
centre stays within the distance it has travelled (`site_within_dTot`), and that distance is below
`10⁻⁷ r₀` (`dTot_booked`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

/-- Integrated derivative bound: if `|Φ'| ≤ g` on `[a, b]` with `g` integrable, then
`|Φ(t)| ≤ |Φ(a)| + ∫_a^b g` for all `t ∈ [a, b]`. -/
theorem pairing_integrated (Φ Φ' g : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hΦ : ∀ s ∈ Icc a b, HasDerivWithinAt Φ (Φ' s) (Icc a b) s) (hg : ∀ s ∈ Icc a b, |Φ' s| ≤ g s)
    (hgi : IntervalIntegrable g volume a b) :
    ∀ t ∈ Icc a b, |Φ t| ≤ |Φ a| + ∫ s in a..b, g s := by
  intro t ht
  have hat : a ≤ t := ht.1
  have hg0 : ∀ u ∈ Icc a b, 0 ≤ g u := fun u hu ↦ (abs_nonneg _).trans (hg u hu)
  have hcont : ContinuousOn Φ (Icc a t) := fun s hs ↦
    (hΦ s ⟨hs.1, hs.2.trans ht.2⟩).continuousWithinAt.mono (Icc_subset_Icc_right ht.2)
  have hder : ∀ x ∈ Ioo a t, HasDerivAt Φ (Φ' x) x := fun x hx ↦
    (hΦ x ⟨hx.1.le, hx.2.le.trans ht.2⟩).hasDerivAt (Icc_mem_nhds hx.1 (hx.2.trans_le ht.2))
  have hsubt : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le hat, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2
  have hsubb : uIcc t b ⊆ uIcc a b := by
    rw [uIcc_of_le ht.2, uIcc_of_le hab]; exact Icc_subset_Icc_left hat
  have hgt : IntervalIntegrable g volume a t := hgi.mono_set hsubt
  have hae : ∀ᵐ x ∂(volume.restrict (Set.uIoc a t)), x ∈ Ioo a t := by
    rw [uIoc_of_le hat, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  have hint : IntervalIntegrable Φ' volume a t := by
    refine hgt.mono_fun' ?_ ?_
    · refine (measurable_deriv Φ).aestronglyMeasurable.congr ?_
      filter_upwards [hae] with x hx
      exact (hder x hx).deriv
    · filter_upwards [hae] with x hx
      rw [Real.norm_eq_abs]; exact hg x ⟨hx.1.le, hx.2.le.trans ht.2⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hat hcont hder hint
  have h1 : |∫ s in a..t, Φ' s| ≤ ∫ s in a..t, g s := by
    have := intervalIntegral.norm_integral_le_of_norm_le (f := Φ') (μ := volume) hat
      (Filter.Eventually.of_forall fun x hx ↦ by
        rw [Real.norm_eq_abs]; exact hg x ⟨hx.1.le, hx.2.trans ht.2⟩) hgt
    rwa [Real.norm_eq_abs] at this
  have hnn : 0 ≤ ∫ s in t..b, g s :=
    intervalIntegral.integral_nonneg ht.2 fun u hu ↦ hg0 u ⟨hat.trans hu.1, hu.2⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hgt (hgi.mono_set hsubb)
  calc |Φ t| = |Φ a + ∫ s in a..t, Φ' s| := by rw [hftc]; ring_nf
    _ ≤ |Φ a| + |∫ s in a..t, Φ' s| := abs_add_le _ _
    _ ≤ |Φ a| + ∫ s in a..t, g s := by linarith
    _ ≤ |Φ a| + ∫ s in a..b, g s := by linarith

/-- Hypotheses of the separation lemma, as bounds on scalar functions of time on a stage `[a, b]` of
length at most 2. They fix the sizes of `N`, `β ≤ 1/80`, the gauge `P`, the rate `σ` and the angles,
the stretched frequency `2^(-1/2) N ≤ N' ≤ 6.5 N/ψ₀`, the node velocity bounds from `LnodeGrow`, the
cancelled equation for the phase offset `Φ = N' δ_⊥` with its quadratic remainder, the along-crest
equation `δ_∥' = s_∥ + Λ δ_⊥ + α δ_∥ + E_∥` with its error bound, the integrals
`∫|s_∥| ≤ 2σ N^(-2+3β/2) P`, `∫|Λ| ≤ 20/ψ₁`, `∫|α| ≤ 0.9`, and the starting bounds
`|δ_⊥| + |δ_∥| ≤ N^(-2+2β) P`, `|Φ| ≤ N^(-1+β) P`. -/
structure DriftHyps (N β P σ ψ0 ψ1 C a b : ℝ)
    (δperp δpar Φ Np vn vt erow erowfine eold Λ αp spar Epar : ℝ → ℝ) :
    Prop where
  /-- The sizes: `N ≥ e`, `0 < β ≤ 1/80`, `P ≥ 1`, `σ`, `ψ0` and `ψ1` positive, `C ≥ 0` and
  `a ≤ b`. -/
  pos : Real.exp 1 ≤ N ∧ 0 < β ∧ β ≤ 1 / 80 ∧ 1 ≤ P ∧ 0 < σ ∧ 0 < ψ0 ∧ 0 < ψ1 ∧ 0 ≤ C ∧ a ≤ b
  /-- The stage has length at most 2. -/
  time : b - a ≤ 2
  /-- `σ ≤ N^(β/2) P`, `ψ0⁻¹ ≤ P`, `ψ1⁻¹ ≤ N^(β/2) P` and `C ≤ P`. -/
  gauge : σ ≤ N ^ (β / 2) * P ∧ ψ0⁻¹ ≤ P ∧ ψ1⁻¹ ≤ N ^ (β / 2) * P ∧ C ≤ P
  /-- The stretched frequency satisfies `2^(-1/2) N ≤ N' ≤ 6.5 N/ψ0` on the stage. -/
  stretch : ∀ s ∈ Icc a b, (2 : ℝ) ^ (-(1 / 2 : ℝ)) * N ≤ Np s ∧ Np s ≤ 6.5 * N / ψ0
  /-- The phase offset is `Φ = N' δ_⊥` on the stage. -/
  phase : ∀ s ∈ Icc a b, Φ s = Np s * δperp s
  /-- On the stage the node velocities satisfy `|v_n| ≤ σ N^(-2+β) P` and
  `|v_t| ≤ σ N^(-2+3β/2) P`. -/
  nodevel : ∀ s ∈ Icc a b, |vn s| ≤ σ * N ^ (-2 + β) * P ∧ |vt s| ≤ σ * N ^ (-2 + 3 / 2 * β) * P

  /-- `|erow| ≤ σ N^(-3β/2) P` on the stage. -/
  erow_le : ∀ s ∈ Icc a b, |erow s| ≤ σ * N ^ (-(3 * β / 2)) * P
  /-- `|erowfine| ≤ σ N^(-1+5β/2) P` on the stage. -/
  erow_fine : ∀ s ∈ Icc a b, |erowfine s| ≤ σ * N ^ (-1 + 5 / 2 * β) * P
  /-- `eold` is nonnegative and integrable on `[a, b]` with integral at most `10⁻⁶`. -/
  eold : IntervalIntegrable eold volume a b ∧ (∀ s ∈ Icc a b, 0 ≤ eold s) ∧
    (∫ s in a..b, eold s) ≤ 1e-6
  /-- The cancelled equation for `Φ`: on the stage `Φ` has a derivative within `[a, b]` of size at
  most `N' |v_n| + N' |erow| (|δ_⊥| + |δ_∥|) + N' C (3σ N') (|δ_⊥| + |δ_∥|)²`. -/
  normal_eq : ∀ s ∈ Icc a b, ∃ Φ' : ℝ, HasDerivWithinAt Φ Φ' (Icc a b) s ∧
    |Φ'| ≤ Np s * |vn s| + Np s * |erow s| * (|δperp s| + |δpar s|) +
      Np s * (C * (3 * σ * Np s)) * (|δperp s| + |δpar s|) ^ 2
  /-- The along-crest equation `δ_∥' = s_∥ + Λ δ_⊥ + α δ_∥ + E_∥` on the stage. -/
  tangential_eq : ∀ s ∈ Icc a b,
    HasDerivWithinAt δpar (spar s + Λ s * δperp s + αp s * δpar s + Epar s) (Icc a b) s
  /-- `|E_∥| ≤ 2σ N^(-3β/2) P (|δ_⊥| + |δ_∥|) + 2C (2σ N') (|δ_⊥| + |δ_∥|)²` on the stage. -/
  Epar_le : ∀ s ∈ Icc a b,
    |Epar s| ≤ 2 * σ * N ^ (-(3 * β / 2)) * P * (|δperp s| + |δpar s|) +
      2 * C * (2 * σ * Np s) * (|δperp s| + |δpar s|) ^ 2
  /-- `s_∥`, `Λ`, `α` and `E_∥` are integrable on `[a, b]`, with `∫|s_∥| ≤ 2σ N^(-2+3β/2) P`,
  `∫|Λ| ≤ 20/ψ1` and `∫|α| ≤ 0.9`. -/
  integrals : IntervalIntegrable spar volume a b ∧ IntervalIntegrable Λ volume a b ∧
    IntervalIntegrable αp volume a b ∧ IntervalIntegrable Epar volume a b ∧
    (∫ s in a..b, |spar s|) ≤ 2 * σ * N ^ (-2 + 3 / 2 * β) * P ∧
    (∫ s in a..b, |Λ s|) ≤ 20 / ψ1 ∧ (∫ s in a..b, |αp s|) ≤ 0.9
  /-- The starting bounds `|δ_⊥ a| + |δ_∥ a| ≤ N^(-2+2β) P` and `|Φ a| ≤ N^(-1+β) P`. -/
  datum : |δperp a| + |δpar a| ≤ N ^ (-2 + 2 * β) * P ∧ |Φ a| ≤ N ^ (-1 + β) * P
  /-- `δ_⊥`, `δ_∥`, `N'` and `α` are continuous on the stage. -/
  cont : ContinuousOn δperp (Icc a b) ∧ ContinuousOn δpar (Icc a b) ∧ ContinuousOn Np (Icc a b) ∧
    ContinuousOn αp (Icc a b)

/-- Power bookkeeping `N · N^x · N^y · N^z = N^(1+x+y+z)` for the phase equation. -/
private theorem lemma984_normal_rpow4_aux {N : ℝ} (hN : 0 < N) (x y z : ℝ) :
    N * N ^ x * N ^ y * N ^ z = N ^ (1 + x + y + z) := by
  rw [Real.rpow_add hN, Real.rpow_add hN, Real.rpow_add hN, Real.rpow_one]

/-- Power bookkeeping `N · N · N^x · N^y · N^z = N^(2+x+y+z)` for the phase equation. -/
private theorem lemma984_normal_rpow5_aux {N : ℝ} (hN : 0 < N) (x y z : ℝ) :
    N * N * N ^ x * N ^ y * N ^ z = N ^ (2 + x + y + z) := by
  rw [Real.rpow_add hN, Real.rpow_add hN, Real.rpow_add hN,
    show (2 : ℝ) = 1 + 1 by norm_num, Real.rpow_add hN, Real.rpow_one]

/-- Power bookkeeping `N · N^x · N^y = N^(1+x+y)` for the bootstrap. -/
private theorem lemma984_separation_rpow3_aux {N : ℝ} (hN : 0 < N) (x y : ℝ) :
    N * N ^ x * N ^ y = N ^ (1 + x + y) := by cas

/-- Power bookkeeping `N^x · N^y · N^z = N^(x+y+z)` for the bootstrap. -/
private theorem lemma984_separation_rpowxyz_aux {N : ℝ} (hN : 0 < N) (x y z : ℝ) :
    N ^ x * N ^ y * N ^ z = N ^ (x + y + z) := by cas

/-- First bootstrap step of the separation lemma: while the separation stays below the bar
`|δ_⊥| + |δ_∥| ≤ N^(-2+9β/4)`, the phase equation gives `N' |δ_⊥| ≤ 281 P⁴ N^(-1+3β/2)` and
`|δ_⊥| ≤ 562 P⁴ N^(-2+3β/2)`. -/
private theorem lemma984_separation_boot1_aux (N β P σ ψ0 ψ1 C a b : ℝ)
    (δperp δpar Φ Np vn vt erow erowfine eold Λ αp spar Epar : ℝ → ℝ)
    (hH : DriftHyps N β P σ ψ0 ψ1 C a b δperp δpar Φ Np vn vt erow erowfine eold Λ αp spar Epar)
    (t : ℝ) (ht : t ∈ Icc a b)
    (hbar : ∀ s ∈ Icc a t, |δperp s| + |δpar s| ≤ N ^ (-2 + 9 / 4 * β)) :
    ∀ s ∈ Icc a t, Np s * |δperp s| ≤ 281 * P ^ 4 * N ^ (-1 + 3 / 2 * β) ∧
      |δperp s| ≤ 562 * P ^ 4 * N ^ (-2 + 3 / 2 * β) := by
  obtain ⟨hN, hβ, hβ1, hP, hσ, hψ0, _, hC, _⟩ := hH.pos
  have hN0 : 0 < N := lt_of_lt_of_le (Real.exp_pos 1) hN
  have hN1 : 1 ≤ N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hN
  have hP0 : 0 ≤ P := by linarith
  obtain ⟨hσle, hψ0le, -, hCle⟩ := hH.gauge
  have hat : a ≤ t := ht.1
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  set B : ℝ := N ^ (-2 + 9 / 4 * β) with hB
  set Nmax : ℝ := 6.5 * N / ψ0 with hNmax
  set K0 : ℝ := Nmax * (σ * N ^ (-2 + β) * P) with hK0
  set K1 : ℝ := Nmax * (σ * N ^ (-(3 * β / 2)) * P) * B with hK1
  set K2 : ℝ := Nmax * (C * (3 * σ * Nmax)) * B ^ 2 with hK2
  have hK00 : 0 ≤ K0 := by positivity
  have hNp : ∀ s ∈ Icc a b, 0 ≤ Np s ∧ Np s ≤ Nmax := fun s hs ↦ by
    obtain ⟨h1, h2⟩ := hH.stretch s hs
    exact ⟨le_trans (by positivity) h1, h2⟩
  choose! Φ' hΦ' using hH.normal_eq
  have hbound : ∀ s ∈ Icc a t, |Φ' s| ≤ (fun _ ↦ K0 + K1 + K2) s := fun s hs' ↦ by
    have hs := hsub hs'
    obtain ⟨hNp0, hNp1⟩ := hNp s hs
    have hD1 : |δperp s| + |δpar s| ≤ B := hbar s hs'
    have he := hH.erow_le s hs
    have hv := (hH.nodevel s hs).1
    have h1 : Np s * |vn s| ≤ K0 := by rw [hK0]; gcongr
    have h2 : Np s * |erow s| * (|δperp s| + |δpar s|) ≤ K1 := by rw [hK1]; gcongr
    have h3 : Np s * (C * (3 * σ * Np s)) * (|δperp s| + |δpar s|) ^ 2 ≤ K2 := by rw [hK2]; gcongr
    change |Φ' s| ≤ K0 + K1 + K2
    linarith [(hΦ' s hs).2]
  have hmain := pairing_integrated Φ Φ' (fun _ ↦ K0 + K1 + K2) a t hat
    (fun s hs ↦ ((hΦ' s (hsub hs)).1).mono hsub) hbound intervalIntegrable_const
  have hNmaxle : Nmax ≤ 6.5 * N * P := by
    rw [hNmax, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hψ0le (by positivity)
  have hA0 : N * N ^ (β / 2) * N ^ (-2 + β) = N ^ (-1 + 3 / 2 * β) := by
    rw [lemma984_separation_rpow3_aux hN0]; congr 1; ring
  have hA1 : N * N ^ (β / 2) * N ^ (-(3 * β / 2)) * B = N ^ (-1 + 5 / 4 * β) := by
    rw [hB, lemma984_normal_rpow4_aux hN0]; congr 1; ring
  have hA2 : N * N * N ^ (β / 2) * B * B = N ^ (-2 + 5 * β) := by
    rw [hB, lemma984_normal_rpow5_aux hN0]; congr 1; ring
  have hK0le : K0 ≤ 6.5 * P ^ 3 * N ^ (-1 + 3 / 2 * β) := by
    calc K0 ≤ (6.5 * N * P) * ((N ^ (β / 2) * P) * N ^ (-2 + β) * P) := by rw [hK0]; gcongr
      _ = 6.5 * P ^ 3 * (N * N ^ (β / 2) * N ^ (-2 + β)) := by ring
      _ = 6.5 * P ^ 3 * N ^ (-1 + 3 / 2 * β) := by rw [hA0]
  have hK1le : K1 ≤ 6.5 * P ^ 3 * N ^ (-1 + 5 / 4 * β) := by
    calc K1 ≤ (6.5 * N * P) * ((N ^ (β / 2) * P) * N ^ (-(3 * β / 2)) * P) * B := by
          rw [hK1]; gcongr
      _ = 6.5 * P ^ 3 * (N * N ^ (β / 2) * N ^ (-(3 * β / 2)) * B) := by ring
      _ = 6.5 * P ^ 3 * N ^ (-1 + 5 / 4 * β) := by rw [hA1]
  have hK2le : K2 ≤ 126.75 * P ^ 4 * N ^ (-2 + 5 * β) := by
    calc K2 ≤ (6.5 * N * P) * (P * (3 * (N ^ (β / 2) * P) * (6.5 * N * P))) * B ^ 2 := by
          rw [hK2]; gcongr
      _ = 126.75 * P ^ 4 * (N * N * N ^ (β / 2) * B * B) := by ring
      _ = 126.75 * P ^ 4 * N ^ (-2 + 5 * β) := by rw [hA2]
  have hE1 : N ^ (-1 + β) ≤ N ^ (-1 + 3 / 2 * β) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hE2 : N ^ (-1 + 5 / 4 * β) ≤ N ^ (-1 + 3 / 2 * β) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hE3 : N ^ (-2 + 5 * β) ≤ N ^ (-1 + 3 / 2 * β) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  set X : ℝ := N ^ (-1 + 3 / 2 * β) with hX
  have hX0 : 0 < X := Real.rpow_pos_of_pos hN0 _
  have hP1 : P ≤ P ^ 4 := by
    have := pow_le_pow_right₀ hP (show 1 ≤ 4 by norm_num); rwa [pow_one] at this
  have hP3 : P ^ 3 ≤ P ^ 4 := pow_le_pow_right₀ hP (by norm_num)
  have hdat := hH.datum.2
  have hΦb : ∀ s ∈ Icc a t, |Φ s| ≤ 281 * P ^ 4 * X := fun s hs ↦ by
    have h := hmain s hs
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    have htime : (t - a) * (K0 + K1 + K2) ≤ 2 * (K0 + K1 + K2) :=
      mul_le_mul_of_nonneg_right (by linarith [hH.time, ht.2]) (by positivity)
    have h1 : N ^ (-1 + β) * P ≤ P ^ 4 * X := by
      calc N ^ (-1 + β) * P ≤ X * P := mul_le_mul_of_nonneg_right hE1 hP0
        _ ≤ X * P ^ 4 := mul_le_mul_of_nonneg_left hP1 hX0.le
        _ = P ^ 4 * X := mul_comm _ _
    have h2 : P ^ 3 * X ≤ P ^ 4 * X := mul_le_mul_of_nonneg_right hP3 hX0.le
    have h3 : P ^ 3 * N ^ (-1 + 5 / 4 * β) ≤ P ^ 4 * X :=
      mul_le_mul hP3 hE2 (Real.rpow_pos_of_pos hN0 _).le (by positivity)
    have h4 : P ^ 4 * N ^ (-2 + 5 * β) ≤ P ^ 4 * X := mul_le_mul_of_nonneg_left hE3 (by positivity)
    linarith [hK0le, hK1le, hK2le]
  have hNmin : ∀ s ∈ Icc a b, N / 2 ≤ Np s := fun s hs ↦ by
    have h1 := (hH.stretch s hs).1
    have h2 : (2 : ℝ) ^ (-1 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_neg_one] at h2
    have : N / 2 = (2 : ℝ)⁻¹ * N := by ring
    rw [this]
    exact le_trans (mul_le_mul_of_nonneg_right h2 hN0.le) h1
  have hXdiv : X / N = N ^ (-2 + 3 / 2 * β) := by
    rw [hX, div_eq_iff hN0.ne', ← Real.rpow_add_one hN0.ne']; congr 1; ring
  intro s hs
  have hsb := hsub hs
  obtain ⟨hNp0, -⟩ := hNp s hsb
  have hΦs := hΦb s hs
  have hprod : Np s * |δperp s| = |Φ s| := by
    rw [hH.phase s hsb, abs_mul, abs_of_nonneg hNp0]
  refine ⟨by rw [hprod]; exact hΦs, ?_⟩
  have hNps : N / 2 ≤ Np s := hNmin s hsb
  have hNps0 : 0 < Np s := lt_of_lt_of_le (by positivity) hNps
  have hprod' : |δperp s| * Np s = |Φ s| := by rw [mul_comm, hprod]
  have h1 : |δperp s| ≤ 281 * P ^ 4 * X / Np s := by
    rw [le_div_iff₀ hNps0, hprod']; exact hΦs
  calc |δperp s| ≤ 281 * P ^ 4 * X / Np s := h1
    _ ≤ 281 * P ^ 4 * X / (N / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hNps
    _ = 562 * P ^ 4 * (X / N) := by ring
    _ = 562 * P ^ 4 * N ^ (-2 + 3 / 2 * β) := by rw [hXdiv]

/-- Second bootstrap step of the separation lemma: below the bar and with the bound on `δ_⊥` from
the first step, the along-crest equation gives `|δ_∥| ≤ 112990 P⁵ N^(-2+2β)`. -/
private theorem lemma984_separation_boot2_aux (N β P σ ψ0 ψ1 C a b : ℝ)
    (δperp δpar Φ Np vn vt erow erowfine eold Λ αp spar Epar : ℝ → ℝ)
    (hH : DriftHyps N β P σ ψ0 ψ1 C a b δperp δpar Φ Np vn vt erow erowfine eold Λ αp spar Epar)
    (t : ℝ) (ht : t ∈ Icc a b)
    (hbar : ∀ s ∈ Icc a t, |δperp s| + |δpar s| ≤ N ^ (-2 + 9 / 4 * β))
    (hperp : ∀ s ∈ Icc a t, |δperp s| ≤ 562 * P ^ 4 * N ^ (-2 + 3 / 2 * β)) :
    ∀ s ∈ Icc a t, |δpar s| ≤ 112990 * P ^ 5 * N ^ (-2 + 2 * β) := by
  obtain ⟨hN, hβ, hβ1, hP, hσ, hψ0, _, hC, hab⟩ := hH.pos
  have hN0 : 0 < N := lt_of_lt_of_le (Real.exp_pos 1) hN
  have hN1 : 1 ≤ N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hN
  obtain ⟨hσle, hψ0le, hψ1le, hCle⟩ := hH.gauge
  obtain ⟨hspi, hΛi, hαi, -, hS, hL, hAi⟩ := hH.integrals
  obtain ⟨-, hc2, -⟩ := hH.cont
  have hat : a ≤ t := ht.1
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hsub' : uIcc a t ⊆ uIcc a b := by rw [uIcc_of_le hat, uIcc_of_le hab]; exact hsub
  set B : ℝ := N ^ (-2 + 9 / 4 * β) with hB
  set Nmax : ℝ := 6.5 * N / ψ0 with hNmax
  set Pm : ℝ := 562 * P ^ 4 * N ^ (-2 + 3 / 2 * β) with hPm
  set KE : ℝ := 2 * σ * N ^ (-(3 * β / 2)) * P * B + 2 * C * (2 * σ * Nmax) * B ^ 2 with hKE
  have hPm0 : 0 ≤ Pm := by positivity
  have hKE0 : 0 ≤ KE := by positivity
  have hNp : ∀ s ∈ Icc a b, 0 ≤ Np s ∧ Np s ≤ Nmax := fun s hs ↦ by
    obtain ⟨h1, h2⟩ := hH.stretch s hs
    exact ⟨le_trans (by positivity) h1, h2⟩
  have hcabs : ContinuousOn (fun s ↦ |δpar s|) (Icc a t) :=
    continuous_abs.comp_continuousOn (hc2.mono hsub)
  obtain ⟨s₀, hs₀, hmax⟩ := (isCompact_Icc : IsCompact (Icc a t)).exists_isMaxOn
    ⟨a, left_mem_Icc.2 hat⟩ hcabs
  rw [isMaxOn_iff] at hmax
  set M : ℝ := |δpar s₀|
  have hM0 : 0 ≤ M := abs_nonneg _
  set g : ℝ → ℝ := fun u ↦ |spar u| + Pm * |Λ u| + M * |αp u| + KE with hg
  have i1 : IntervalIntegrable (fun u ↦ |spar u|) volume a t := (hspi.mono_set hsub').abs
  have i2 : IntervalIntegrable (fun u ↦ Pm * |Λ u|) volume a t :=
    ((hΛi.mono_set hsub').abs).const_mul Pm
  have i3 : IntervalIntegrable (fun u ↦ M * |αp u|) volume a t :=
    ((hαi.mono_set hsub').abs).const_mul M
  have i4 : IntervalIntegrable (fun _ ↦ KE) volume a t := intervalIntegrable_const
  have hgi : IntervalIntegrable g volume a t := ((i1.add i2).add i3).add i4
  have hbound : ∀ u ∈ Icc a t, |spar u + Λ u * δperp u + αp u * δpar u + Epar u| ≤
      g u := fun u hu' ↦ by
    have hu := hsub hu'
    obtain ⟨_, hNp1⟩ := hNp u hu
    have hD1 : |δperp u| + |δpar u| ≤ B := hbar u hu'
    have hEp : |Epar u| ≤ KE := by
      refine (hH.Epar_le u hu).trans ?_
      rw [hKE]; gcongr
    have h1 : |Λ u * δperp u| ≤ Pm * |Λ u| := by
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hperp u hu') (abs_nonneg _)
    have h2 : |αp u * δpar u| ≤ M * |αp u| := by
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hmax u hu') (abs_nonneg _)
    change _ ≤ |spar u| + Pm * |Λ u| + M * |αp u| + KE
    calc |spar u + Λ u * δperp u + αp u * δpar u + Epar u|
        ≤ |spar u + Λ u * δperp u + αp u * δpar u| + |Epar u| := abs_add_le _ _
      _ ≤ |spar u + Λ u * δperp u| + |αp u * δpar u| + |Epar u| := by
          gcongr; exact abs_add_le _ _
      _ ≤ |spar u| + |Λ u * δperp u| + |αp u * δpar u| + |Epar u| := by
          gcongr; exact abs_add_le _ _
      _ ≤ |spar u| + Pm * |Λ u| + M * |αp u| + KE := by linarith
  have hmain := pairing_integrated δpar (fun u ↦ spar u + Λ u * δperp u + αp u * δpar u + Epar u) g
    a t hat (fun u hu ↦ (hH.tangential_eq u (hsub hu)).mono hsub) hbound hgi s₀ hs₀
  have hint : ∫ u in a..t, g u = (∫ u in a..t, |spar u|) + Pm * (∫ u in a..t, |Λ u|) +
      M * (∫ u in a..t, |αp u|) + (t - a) * KE := by
    simp only [hg]
    rw [intervalIntegral.integral_add ((i1.add i2).add i3) i4,
        intervalIntegral.integral_add (i1.add i2) i3,
      intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
  have hmono : ∀ f : ℝ → ℝ, IntervalIntegrable f volume a b →
      (∫ u in a..t, |f u|) ≤ ∫ u in a..b, |f u| := fun f hf ↦
    intervalIntegral.integral_mono_interval le_rfl hat ht.2
      (Filter.Eventually.of_forall fun u ↦ abs_nonneg (f u)) hf.abs
  have hI1 := (hmono spar hspi).trans hS
  have hI2 := mul_le_mul_of_nonneg_left ((hmono Λ hΛi).trans hL) hPm0
  have hI3 := mul_le_mul_of_nonneg_left ((hmono αp hαi).trans hAi) hM0
  have htime : (t - a) * KE ≤ 2 * KE :=
    mul_le_mul_of_nonneg_right (by linarith [hH.time, ht.2]) hKE0
  have hdat : |δpar a| ≤ N ^ (-2 + 2 * β) * P :=
    le_trans (by linarith [abs_nonneg (δperp a)]) hH.datum.1
  have hM1 : M ≤ |δpar a| + ∫ u in a..t, g u := hmain
  have hM2 : M ≤ 10 * (N ^ (-2 + 2 * β) * P + 2 * σ * N ^ (-2 + 3 / 2 * β) * P +
      Pm * (20 / ψ1) + 2 * KE) := by linarith
  set Y : ℝ := N ^ (-2 + 2 * β) with hY
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hN0 _
  have hP15 : P ≤ P ^ 5 := by
    have := pow_le_pow_right₀ hP (show 1 ≤ 5 by norm_num); rwa [pow_one] at this
  have hP25 : P ^ 2 ≤ P ^ 5 := pow_le_pow_right₀ hP (by norm_num)
  have hP35 : P ^ 3 ≤ P ^ 5 := pow_le_pow_right₀ hP (by norm_num)
  have hNmaxle : Nmax ≤ 6.5 * N * P := by
    rw [hNmax, div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hψ0le (by positivity)
  have hF1 : N ^ (β / 2) * N ^ (-2 + 3 / 2 * β) = Y := by
    rw [hY, ← Real.rpow_add hN0]; congr 1; ring
  have hF2 : N ^ (β / 2) * N ^ (-(3 * β / 2)) * B = N ^ (-2 + 5 / 4 * β) := by
    rw [hB, lemma984_separation_rpowxyz_aux hN0]; congr 1; ring
  have hF3 : N * N ^ (β / 2) * B * B = N ^ (-3 + 5 * β) := by
    rw [hB, lemma984_normal_rpow4_aux hN0]; congr 1; ring
  have hE5 : N ^ (-2 + 5 / 4 * β) ≤ Y := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hE6 : N ^ (-3 + 5 * β) ≤ Y := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hB1 : N ^ (-2 + 2 * β) * P ≤ P ^ 5 * Y := by
    rw [← hY, mul_comm]; exact mul_le_mul_of_nonneg_right hP15 hY0.le
  have hB2 : 2 * σ * N ^ (-2 + 3 / 2 * β) * P ≤ 2 * P ^ 5 * Y := by
    calc 2 * σ * N ^ (-2 + 3 / 2 * β) * P ≤
          2 * (N ^ (β / 2) * P) * N ^ (-2 + 3 / 2 * β) * P := by gcongr
      _ = 2 * P ^ 2 * (N ^ (β / 2) * N ^ (-2 + 3 / 2 * β)) := by ring
      _ = 2 * P ^ 2 * Y := by rw [hF1]
      _ ≤ 2 * P ^ 5 * Y := by linarith [mul_le_mul_of_nonneg_right hP25 hY0.le]
  have hB3 : Pm * (20 / ψ1) ≤ 11240 * P ^ 5 * Y := by
    calc Pm * (20 / ψ1) = 562 * P ^ 4 * N ^ (-2 + 3 / 2 * β) * (20 * ψ1⁻¹) := by rw [hPm,
        div_eq_mul_inv (20 : ℝ) ψ1]
      _ ≤ 562 * P ^ 4 * N ^ (-2 + 3 / 2 * β) * (20 * (N ^ (β / 2) * P)) := by gcongr
      _ = 11240 * P ^ 5 * (N ^ (β / 2) * N ^ (-2 + 3 / 2 * β)) := by ring
      _ = 11240 * P ^ 5 * Y := by rw [hF1]
  have hB4 : KE ≤ 28 * P ^ 5 * Y := by
    have h1 : 2 * σ * N ^ (-(3 * β / 2)) * P * B ≤ 2 * P ^ 5 * Y := by
      calc 2 * σ * N ^ (-(3 * β / 2)) * P * B ≤
            2 * (N ^ (β / 2) * P) * N ^ (-(3 * β / 2)) * P * B := by
            gcongr
        _ = 2 * P ^ 2 * (N ^ (β / 2) * N ^ (-(3 * β / 2)) * B) := by ring
        _ = 2 * P ^ 2 * N ^ (-2 + 5 / 4 * β) := by rw [hF2]
        _ ≤ 2 * P ^ 5 * Y := by
            linarith [mul_le_mul hP25 hE5 (Real.rpow_pos_of_pos hN0 _).le (by positivity)]
    have h2 : 2 * C * (2 * σ * Nmax) * B ^ 2 ≤ 26 * P ^ 5 * Y := by
      calc 2 * C * (2 * σ * Nmax) * B ^ 2 ≤
            2 * P * (2 * (N ^ (β / 2) * P) * (6.5 * N * P)) * B ^ 2 := by
            gcongr
        _ = 26 * P ^ 3 * (N * N ^ (β / 2) * B * B) := by ring
        _ = 26 * P ^ 3 * N ^ (-3 + 5 * β) := by rw [hF3]
        _ ≤ 26 * P ^ 5 * Y := by
            linarith [mul_le_mul hP35 hE6 (Real.rpow_pos_of_pos hN0 _).le (by positivity)]
    rw [hKE]; linarith
  have hMle : M ≤ 112990 * P ^ 5 * Y := by linarith [hM2, hB1, hB2, hB3, hB4, hY0]
  intro s hs
  exact (hmax s hs).trans hMle

/-- The separation lemma for consecutive nodes. There are constants `c, k > 0` such that under
`DriftHyps` and the largeness condition `c P^k ≤ N^(β/4)`, on the whole stage the phase offset obeys
`N' |δ_⊥| ≤ c P^k N^(-1+3β/2)`, the along-crest separation obeys `|δ_∥| ≤ c P^k N^(-2+2β)`, and so
does `|δ_⊥| + |δ_∥|`. -/
theorem node_separation_le : ∃ c k : ℝ, 0 < c ∧ 0 < k ∧
    ∀ (N β P σ ψ0 ψ1 C a b : ℝ) (δperp δpar Φ Np vn vt erow erowfine eold Λ αp spar Epar : ℝ → ℝ),
      DriftHyps N β P σ ψ0 ψ1 C a b δperp δpar Φ Np vn vt erow erowfine eold Λ αp spar Epar →
      c * P ^ k ≤ N ^ (β / 4) →
      (∀ t ∈ Icc a b, Np t * |δperp t| ≤ c * P ^ k * N ^ (-1 + 3 / 2 * β)) ∧
        (∀ t ∈ Icc a b, |δpar t| ≤ c * P ^ k * N ^ (-2 + 2 * β)) ∧
        (∀ t ∈ Icc a b, |δperp t| + |δpar t| ≤ c * P ^ k * N ^ (-2 + 2 * β)) := by
  refine ⟨230000, 5, by norm_num, by norm_num, ?_⟩
  intro N β P σ ψ0 ψ1 C a b δperp δpar Φ Np vn vt erow erowfine eold Λ αp spar Epar hH hthr
  obtain ⟨hN, hβ, hβ1, hP, hσ, hψ0, hψ1, hC, hab⟩ := hH.pos
  have hN0 : 0 < N := lt_of_lt_of_le (Real.exp_pos 1) hN
  have hN1 : 1 ≤ N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hN
  have hP0 : 0 ≤ P := by linarith
  have hP5 : P ^ (5 : ℝ) = P ^ 5 := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hP5] at hthr ⊢
  obtain ⟨hc1, hc2, -⟩ := hH.cont
  set Bar : ℝ := N ^ (-2 + 9 / 4 * β) with hBar
  set Y : ℝ := N ^ (-2 + 2 * β) with hY
  have hBar0 : 0 < Bar := Real.rpow_pos_of_pos hN0 _
  have hY0 : 0 < Y := Real.rpow_pos_of_pos hN0 _
  have hBY : N ^ (β / 4) * Y = Bar := by
    rw [hY, hBar, ← Real.rpow_add hN0]; congr 1; ring
  have hE4 : N ^ (-2 + 3 / 2 * β) ≤ Y := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hP45 : P ^ 4 ≤ P ^ 5 := pow_le_pow_right₀ hP (by norm_num)
  have hP15 : P ≤ P ^ 5 := by
    have := pow_le_pow_right₀ hP (show 1 ≤ 5 by norm_num); rwa [pow_one] at this
  set D : ℝ → ℝ := fun s ↦ |δperp s| + |δpar s|
  have hhalf : ∀ t ∈ Icc a b, (∀ s ∈ Icc a t, D s ≤ Bar) → ∀ s ∈ Icc a t, D s ≤ Bar / 2 := by
    intro t ht hb s hs
    have h1 := lemma984_separation_boot1_aux N β P σ ψ0 ψ1 C a b δperp δpar Φ Np vn vt erow erowfine
      eold Λ αp spar Epar hH t ht hb
    have h2 := lemma984_separation_boot2_aux N β P σ ψ0 ψ1 C a b δperp δpar Φ Np vn vt erow erowfine
      eold Λ αp spar Epar hH t ht hb (fun u hu ↦ (h1 u hu).2) s hs
    have h3 := (h1 s hs).2
    have h4 : P ^ 4 * N ^ (-2 + 3 / 2 * β) ≤ P ^ 5 * Y :=
      mul_le_mul hP45 hE4 (Real.rpow_pos_of_pos hN0 _).le (by positivity)
    have h5 : 230000 * P ^ 5 * Y ≤ Bar := by
      rw [← hBY]; exact mul_le_mul_of_nonneg_right hthr hY0.le
    change |δperp s| + |δpar s| ≤ Bar / 2
    linarith
  have hDa : D a ≤ Bar := by
    have h5 : 230000 * P ^ 5 * Y ≤ Bar := by
      rw [← hBY]; exact mul_le_mul_of_nonneg_right hthr hY0.le
    have h6 : Y * P ≤ P ^ 5 * Y := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hP15 hY0.le
    have := hH.datum.1
    have h7 : 0 ≤ P ^ 5 * Y := by positivity
    change |δperp a| + |δpar a| ≤ Bar
    linarith
  have hDc : ContinuousOn D (Icc a b) :=
    (continuous_abs.comp_continuousOn hc1).add (continuous_abs.comp_continuousOn hc2)
  have hall : ∀ s ∈ Icc a b, D s ≤ Bar := by
    by_contra hcon
    push Not at hcon
    obtain ⟨s₁, hs₁, hs₁bad⟩ := hcon
    set Bad : Set ℝ := {s | s ∈ Icc a b ∧ Bar < D s}
    have hs₁B : s₁ ∈ Bad := ⟨hs₁, hs₁bad⟩
    have hne : Bad.Nonempty := ⟨s₁, hs₁B⟩
    have hbdd : BddBelow Bad := ⟨a, fun s hs ↦ hs.1.1⟩
    set t₀ : ℝ := sInf Bad
    have hat₀ : a ≤ t₀ := le_csInf hne fun s hs ↦ hs.1.1
    have ht₀b : t₀ ≤ b := (csInf_le hbdd hs₁B).trans hs₁.2
    have hgood : ∀ s ∈ Icc a b, s < t₀ → D s ≤ Bar := fun s hs hlt ↦ by
      by_contra h
      push Not at h
      exact absurd (csInf_le hbdd ⟨hs, h⟩) (not_le.2 hlt)
    have hDcont : ContinuousWithinAt D (Icc a b) t₀ := hDc t₀ ⟨hat₀, ht₀b⟩
    have hDt₀ : D t₀ ≤ Bar := by
      rcases eq_or_lt_of_le hat₀ with h0 | h0
      · rw [← h0]; exact hDa
      · by_contra h
        push Not at h
        obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1 hDcont (D t₀ - Bar) (by linarith)
        set s : ℝ := max a (t₀ - δ / 2)
        have hsa : a ≤ s := le_max_left _ _
        have hslt : s < t₀ := max_lt h0 (by linarith)
        have hsI : s ∈ Icc a b := ⟨hsa, hslt.le.trans ht₀b⟩
        have hsd : dist s t₀ < δ := by
          rw [Real.dist_eq, abs_of_nonpos (by linarith)]
          have : t₀ - δ / 2 ≤ s := le_max_right _ _
          linarith
        have h1 := hδ' hsI hsd
        rw [Real.dist_eq] at h1
        have h2 := hgood s hsI hslt
        have h3 := neg_abs_le (D s - D t₀)
        linarith [abs_sub_lt_iff.1 h1]
    have hbar₀ : ∀ s ∈ Icc a t₀, D s ≤ Bar := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with h | h
      · rw [h]; exact hDt₀
      · exact hgood s ⟨hs.1, hs.2.trans ht₀b⟩ h
    have hhalf₀ := hhalf t₀ ⟨hat₀, ht₀b⟩ hbar₀ t₀ ⟨hat₀, le_rfl⟩
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1 hDcont (Bar / 2) (by positivity)
    have hfar : ∀ s ∈ Bad, t₀ + δ ≤ s := fun s hs ↦ by
      by_contra h
      push Not at h
      have hst : t₀ ≤ s := csInf_le hbdd hs
      have hsd : dist s t₀ < δ := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
      have h1 := hδ' hs.1 hsd
      rw [Real.dist_eq] at h1
      have h2 := hs.2
      linarith [(abs_sub_lt_iff.1 h1).1]
    have := le_csInf hne hfar
    linarith
  have hb1 := lemma984_separation_boot1_aux N β P σ ψ0 ψ1 C a b δperp δpar Φ Np vn vt erow erowfine
    eold Λ αp spar Epar hH b ⟨hab, le_rfl⟩ hall
  have hb2 := lemma984_separation_boot2_aux N β P σ ψ0 ψ1 C a b δperp δpar Φ Np vn vt erow erowfine
    eold Λ αp spar Epar hH b ⟨hab, le_rfl⟩ hall (fun u hu ↦ (hb1 u hu).2)
  have hX0 : 0 < N ^ (-1 + 3 / 2 * β) := Real.rpow_pos_of_pos hN0 _
  have hZ0 : 0 < N ^ (-2 + 3 / 2 * β) := Real.rpow_pos_of_pos hN0 _
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have := (hb1 t ht).1
    have h7 : 0 ≤ P ^ 5 * N ^ (-1 + 3 / 2 * β) := by positivity
    linarith [mul_le_mul_of_nonneg_right hP45 hX0.le]
  · have := hb2 t ht
    have h7 : 0 ≤ P ^ 5 * Y := by positivity
    change |δpar t| ≤ 230000 * P ^ 5 * Y
    linarith
  · have h1 := (hb1 t ht).2
    have h2 := hb2 t ht
    have h4 : P ^ 4 * N ^ (-2 + 3 / 2 * β) ≤ P ^ 5 * Y :=
      mul_le_mul hP45 hE4 hZ0.le (by positivity)
    have h7 : 0 ≤ P ^ 5 * Y := by positivity
    change |δperp t| + |δpar t| ≤ 230000 * P ^ 5 * Y
    linarith

/-- The constant `c` of the separation lemma. -/
@[expose] def driftC : ℝ := Classical.choose node_separation_le
/-- The exponent `k` of the gauge in the separation lemma. -/
@[expose] def driftK : ℝ := Classical.choose (Classical.choose_spec node_separation_le)

/-- When the centre is within `d < r₀` of radius `r₀`, the stretching rate obeys
`|μ| ≤ ‖ẋ_c‖ / r_c ≤ ‖ẋ_c‖ / (r₀ - d)`. -/
theorem mu_le_muBar {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} (T : TowerData g κc Pr) (t d : ℝ)
    (hrc : 0 < T.rc t)
    (hd : |T.rc t - g.r₀| ≤ d) (hd' : d < g.r₀) :
    |T.mu t| ≤ T.muBar t ∧ T.muBar t ≤ ‖T.xcDot t‖ / (g.r₀ - d) := by
  have hcomp : |T.xcDot t 1| ≤ ‖T.xcDot t‖ := by
    have := PiLp.norm_apply_le (T.xcDot t) 1
    rwa [Real.norm_eq_abs] at this
  have hrd : g.r₀ - d ≤ T.rc t := by grind
  have hrd0 : 0 < g.r₀ - d := by linarith
  constructor
  · change |nodeVel T.xc t 1 / g.rc T.xc t| ≤ ‖T.xcDot t‖ / T.rc t
    rw [abs_div, abs_of_pos (show 0 < g.rc T.xc t from hrc)]
    exact div_le_div_of_nonneg_right hcomp hrc.le
  · exact div_le_div_of_nonneg_left (norm_nonneg _) hrd0 hrd

/-- A `C¹` centre starting at 0 stays within the distance it has travelled: `‖x_c(t)‖ ≤ dTot 0 t`
and `|r_c(t) - r₀| ≤ dTot 0 t`. -/
theorem site_within_dTot {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles} (T : TowerData g κc Pr)
    (t : ℝ) (ht : 0 ≤ t)
    (hx0 : T.xc 0 = 0) (hsm : ContDiffOn ℝ 1 T.xc (Icc 0 t)) :
    ‖T.xc t‖ ≤ T.dTot 0 t ∧ |T.rc t - g.r₀| ≤ T.dTot 0 t := by
  have hrc : T.rc t - g.r₀ = T.xc t 1 := by
    change g.rad (T.xc t) - g.r₀ = _
    simp [RingGeom.rad, Ring3D.rr]
  have hcomp : |T.xc t 1| ≤ ‖T.xc t‖ := by
    have := PiLp.norm_apply_le (T.xc t) 1
    rwa [Real.norm_eq_abs] at this
  suffices h : ‖T.xc t‖ ≤ T.dTot 0 t from ⟨h, by rw [hrc]; exact hcomp.trans h⟩
  rcases eq_or_lt_of_le ht with h0 | htpos
  · subst h0
    simp [TowerData.dTot, hx0]
  · have hcont : ContinuousOn T.xc (Icc 0 t) := hsm.continuousOn
    have hg'c : ContinuousOn (derivWithin T.xc (Icc 0 t)) (Icc 0 t) :=
      hsm.continuousOn_derivWithin (uniqueDiffOn_Icc htpos) le_rfl
    have hder : ∀ x ∈ Ioo 0 t, HasDerivAt T.xc (derivWithin T.xc (Icc 0 t) x) x := by
      intro x hx
      have hdiff : DifferentiableAt ℝ T.xc x :=
        (hsm.differentiableOn one_ne_zero x (Ioo_subset_Icc_self hx)).differentiableAt
          (Icc_mem_nhds hx.1 hx.2)
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
      exact hdiff.hasDerivAt
    have heq : ∀ x ∈ Ioo 0 t, T.xcDot x = derivWithin T.xc (Icc 0 t) x := by
      intro x hx
      change derivWithin T.xc (Ici 0) x = derivWithin T.xc (Icc 0 t) x
      rw [derivWithin_of_mem_nhds (Ici_mem_nhds hx.1),
          derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]
    have hint : IntervalIntegrable (derivWithin T.xc (Icc 0 t)) volume 0 t :=
      hg'c.intervalIntegrable_of_Icc htpos.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htpos.le hcont hder hint
    rw [hx0, sub_zero] at hftc
    have hae : ∀ᵐ x ∂volume, x ∈ Set.uIoc (0 : ℝ) t → ‖derivWithin T.xc (Icc 0 t) x‖ =
        ‖T.xcDot x‖ := by
      filter_upwards [MeasureTheory.Measure.ae_ne volume t] with x hxt hx
      rw [Set.uIoc_of_le htpos.le] at hx
      rw [heq x ⟨hx.1, lt_of_le_of_ne hx.2 hxt⟩]
    calc ‖T.xc t‖ = ‖∫ u in (0 : ℝ)..t, derivWithin T.xc (Icc 0 t) u‖ := by rw [hftc]
      _ ≤ ∫ u in (0 : ℝ)..t, ‖derivWithin T.xc (Icc 0 t) u‖ :=
          intervalIntegral.norm_integral_le_integral_norm htpos.le
      _ = T.dTot 0 t := by
          unfold TowerData.dTot
          exact intervalIntegral.integral_congr_ae hae

/-- Numerical bound on the travelled distance: if `dtot ≤ N₁^(-2+2β₁) P₁`, `N₁^(-1+2β₁) P₁ ≤ r₀`,
`N₀ ≥ 10⁵` and `N₁ ≥ N₀²`, then `dtot / r₀ ≤ N₀⁻² ≤ 10⁻⁷`. -/
theorem dTot_booked (dtot r₀ N₀ N₁ β₁ P₁ : ℝ) (hr : 0 < r₀) (hN₀ : 1e5 ≤ N₀) (hN₁ : N₀ ^ 2 ≤ N₁)
    (habs : N₁ ^ (-1 + 2 * β₁) * P₁ ≤ r₀)
    (hd : 0 ≤ dtot ∧ dtot ≤ N₁ ^ (-2 + 2 * β₁) * P₁) :
    dtot / r₀ ≤ N₀ ^ (-(2 : ℝ)) ∧ N₀ ^ (-(2 : ℝ)) ≤ (1e-7 : ℝ) := by
  have hN0 : 0 < N₀ := lt_of_lt_of_le (by norm_num) hN₀
  have hN1 : 0 < N₁ := lt_of_lt_of_le (pow_pos hN0 2) hN₁
  have hsplit : N₁ ^ (-2 + 2 * β₁) * P₁ = N₁ ^ (-1 : ℝ) * (N₁ ^ (-1 + 2 * β₁) * P₁) := by
    rw [show (-2 + 2 * β₁ : ℝ) = -1 + (-1 + 2 * β₁) by ring, Real.rpow_add hN1]; ring
  have h1 : dtot / r₀ ≤ N₁ ^ (-1 : ℝ) := by
    rw [div_le_iff₀ hr]
    calc dtot ≤ N₁ ^ (-2 + 2 * β₁) * P₁ := hd.2
      _ = N₁ ^ (-1 : ℝ) * (N₁ ^ (-1 + 2 * β₁) * P₁) := hsplit
      _ ≤ N₁ ^ (-1 : ℝ) * r₀ := mul_le_mul_of_nonneg_left habs (Real.rpow_nonneg hN1.le _)
  have h2 : N₁ ^ (-1 : ℝ) ≤ N₀ ^ (-(2 : ℝ)) := by
    rw [Real.rpow_neg_one, Real.rpow_neg hN0.le, Real.rpow_two]
    exact inv_anti₀ (pow_pos hN0 2) hN₁
  have h3 : N₀ ^ (-(2 : ℝ)) ≤ (1e5 : ℝ) ^ (-(2 : ℝ)) := by
    rw [Real.rpow_neg hN0.le, Real.rpow_neg (by norm_num), Real.rpow_two, Real.rpow_two]
    exact inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hN₀ 2)
  have h4 : (1e5 : ℝ) ^ (-(2 : ℝ)) ≤ (1e-7 : ℝ) := by norm_num
  exact ⟨h1.trans h2, h3.trans h4⟩

end Tower
end EulerBlowup.Ring
