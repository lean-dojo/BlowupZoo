/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.TangentCone.Prod
import BoussinesqBlowup.Analysis.DiffToolkit
import BoussinesqBlowup.CurlInversion.Basic

public import EulerBlowup.SolutionConstruction.RowConstants
import PDE.Spaces.Sobolev.Approximation.Density.UpToBoundary.Translation
public import EulerBlowup.Layer.TimeRates.JointSmooth.Layer
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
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
# Thresholds, staircase facts and row transport

The thresholds `ThresholdsR` of the ring tower, the eventual smallness of the junk term
(`nthrRegR_junk_eventually`) with its threshold `NthrRegR`, the envelope factors `envU` and row
scales `Rnd` of the layers, and the staircase facts (`staircase_facts_ring`). Row transport along a
moving point (`rowTransport_ring`, `rowTransportOn_ring`, `rowTransportW_ring`,
`rowTransportWsplit_ring`) bounds the `C^k` norm of `dⁱ/dsⁱ f(s, x + α(s))` through the Faà di
Bruno representation as a sum of monomials in the derivatives of `α`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal

namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace SolutionConstruction

open BoussinesqBlowup.Layer BoussinesqBlowup.Tower BoussinesqBlowup.SolutionConstruction
    EulerBlowup.Ring.Tower
open PDE

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {pde : Tower.PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {b : Tower.RingBaseParams g}

/-- The constants of the ring layer time rates from `Layer.nthrRatesRing_spec`, one per order. -/
@[expose]
def CfAtR (Cg : ℝ → ℝ) (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (β : ℝ) : ℕ → ℝ :=
  Classical.choose (Layer.nthrRatesRing_spec g K hK Pr β (max (Cg β) 0) (le_max_right _ _) χ₀ hχ)

/-- For large `N` the junk term `log N ∑ CfAtR (log N)^CfAtR`, summed over the halving chain and the
orders, is at most `N^(1/10)`. -/
theorem nthrRegR_junk_eventually (g : RingGeom) (K : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ K) (Pr : Profiles)
    (Cg : ℝ → ℝ) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (β : ℝ) :
    ∃ N₀ : ℝ, ∀ N : ℝ, N₀ ≤ N →
      Real.log N * ∑ β' ∈ Layer.halvingChain (β / 2),
        ∑ j ∈ Finset.range (Tower.m0β (β / 2) + Layer.kmaxβ (β / 2) + 2),
        CfAtR (g := g) (Pr := Pr) Cg K hK χ₀ hχ β' j * Real.log N ^ CfAtR (g := g)
        (Pr := Pr) Cg K hK χ₀ hχ β' j ≤ N ^ (1 / 10 : ℝ) := by
  classical
  set B := Layer.halvingChain (β / 2) with hB
  set R := Finset.range (Tower.m0β (β / 2) + Layer.kmaxβ (β / 2) + 2) with hR
  set M : ℝ := (B.card : ℝ) * (R.card : ℝ) + 1 with hM
  have hM0 : 0 < M := by positivity
  have E : ∀ᶠ N : ℝ in Filter.atTop, ∀ β' ∈ B, ∀ j ∈ R,
      (M * (|CfAtR (g := g) (Pr := Pr) Cg K hK χ₀ hχ β' j| + 1)) * Real.log N ^
        (|CfAtR (g := g) (Pr := Pr) Cg K hK χ₀ hχ β' j| + 1) ≤ N ^ (1 / 10 : ℝ) :=
    (Finset.eventually_all _).2 fun β' _ ↦ (Finset.eventually_all _).2 fun j _ ↦
      Tower.absExplicit_eventually_evt_aux _ (1 / 10) _ (by norm_num) (by positivity)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (E.and (Filter.eventually_ge_atTop (3 : ℝ)))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨e, hN3⟩ := hN₀ N hN
  have hNpos : 0 < N := by linarith
  have hlog1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hNpos]
    have := Real.exp_one_lt_d9; linarith
  have hlog0 : 0 ≤ Real.log N := by linarith
  have hq : 0 ≤ N ^ (1 / 10 : ℝ) := Real.rpow_nonneg hNpos.le _
  have hterm : ∀ β' ∈ B, ∀ j ∈ R,
      Real.log N * (CfAtR (g := g) (Pr := Pr) Cg K hK χ₀ hχ β' j * Real.log N ^ CfAtR (g := g)
        (Pr := Pr) Cg K hK χ₀ hχ β' j) ≤ N ^ (1 / 10 : ℝ) / M := by
    intro β' hβ' j hj
    set c := CfAtR (g := g) (Pr := Pr) Cg K hK χ₀ hχ β' j
    have h1 : c * Real.log N ^ c ≤ |c| * Real.log N ^ |c| := by
      rcases le_or_gt 0 c with h | h
      · rw [abs_of_nonneg h]
      · have : c * Real.log N ^ c ≤
            0 := mul_nonpos_of_nonpos_of_nonneg h.le (Real.rpow_nonneg hlog0 _)
        exact this.trans (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hlog0 _))
    have h2 : Real.log N * (|c| * Real.log N ^ |c|) = |c| * Real.log N ^ (|c| + 1) := by
      rw [Real.rpow_add_one (by linarith : Real.log N ≠ 0)]; ring
    have h3 : Real.log N * (c * Real.log N ^ c) ≤ |c| * Real.log N ^ (|c| + 1) := by nlinarith
    have e' := e β' hβ' j hj
    have h4 : M * (|c| * Real.log N ^ (|c| + 1)) ≤ N ^ (1 / 10 : ℝ) := by
      have hx : 0 ≤ Real.log N ^ (|c| + 1) := Real.rpow_nonneg hlog0 _
      nlinarith [e', hx, abs_nonneg c]
    rw [le_div_iff₀ hM0]
    calc Real.log N * (c * Real.log N ^ c) * M = M * (Real.log N * (c * Real.log N ^ c)) := by ring
      _ ≤ M * (|c| * Real.log N ^ (|c| + 1)) := mul_le_mul_of_nonneg_left h3 hM0.le
      _ ≤ N ^ (1 / 10 : ℝ) := h4
  rw [Finset.mul_sum]
  calc ∑ β' ∈ B, Real.log N * ∑ j ∈ R, CfAtR (g := g) (Pr := Pr) Cg K hK χ₀ hχ β' j * Real.log N ^
        CfAtR (g := g) (Pr := Pr) Cg K hK χ₀ hχ β' j
      = ∑ β' ∈ B, ∑ j ∈ R, Real.log N * (CfAtR (g := g) (Pr := Pr) Cg K hK χ₀ hχ β' j * Real.log N ^
        CfAtR (g := g) (Pr := Pr) Cg K hK χ₀ hχ β' j) := by
        refine Finset.sum_congr rfl fun β' _ ↦ ?_; rw [Finset.mul_sum]
    _ ≤ ∑ _ ∈ B, ∑ _ ∈ R, N ^ (1 / 10 : ℝ) / M :=
        Finset.sum_le_sum fun β' hβ' ↦ Finset.sum_le_sum fun j hj ↦ hterm β' hβ' j hj
    _ = (B.card : ℝ) * (R.card : ℝ) * (N ^ (1 / 10 : ℝ) / M) := by
        simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ N ^ (1 / 10 : ℝ) := by
        rw [← mul_div_assoc, div_le_iff₀ hM0, hM]
        nlinarith [hq]

/-- A frequency threshold beyond which `nthrRegR_junk_eventually` holds. -/
@[expose]
def NthrRegR (g : RingGeom) (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (Pr : Profiles)
    (Cg : ℝ → ℝ) (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (β : ℝ) : ℝ :=
  if 0 < β then Classical.choose (nthrRegR_junk_eventually g K hK Pr Cg χ₀ hχ β) else 0

/-- The envelope factor `Kreg (log N_m)^E N_(m-1)³` of the time rows of layer `m` at order `j`. -/
@[expose] def envU (Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr) (j m : ℕ) : ℝ :=
  Layer.Kreg j (T.pl.P m).β * Real.log (T.pl.N m) ^ SolutionConstruction.EregS7 Pr Cg j
    (T.pl.P m).β * T.pl.N (m - 1) ^ 3

/-- The row scale of layer `m`: the envelope factor plus `ψ₀ σ_flat`. -/
@[expose] noncomputable def Rnd (Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr) (j m : ℕ) : ℝ :=
  envU Cg T j m + T.pl.psi0 (m + 1) * T.pl.sigmaFlat m

/-- Each stage `k ≥ 1` of the ring tower satisfies the reduced state facts. -/
theorem staircase_facts_ring_red_aux (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) (k : ℕ) (hk : 1 ≤ k) : T.StateRed Cg k :=
  (hT.state k hk).1

/-- The flat values multiply by the ratios: `A_(n+1) = ρ_(n+1) A_n`. -/
theorem staircase_facts_ring_succ_aux (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) (n : ℕ) :
    T.pl.Aflat (n + 1) = T.pl.rho (n + 1) * T.pl.Aflat n := by
  have h := SolutionConstruction.staircase_facts_Apos_aux NStar T.pl hT.toCore n
  unfold Tower.TowerData.rho
  rw [Nat.add_sub_cancel]
  field_simp

/-- The flat values grow at least like `10^(10 n)`. -/
theorem staircase_facts_ring_geom_aux (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) (n : ℕ) :
    (1e10 : ℝ) ^ n * T.pl.Aflat 0 ≤ T.pl.Aflat n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [staircase_facts_ring_succ_aux NStar Cr Cg T hT n]
    have hρ := (staircase_facts_ring_red_aux NStar Cr Cg T hT (n + 1) (by omega)).S7_rho (n + 1)
        (by omega) le_rfl
    have h0 := SolutionConstruction.staircase_facts_Apos_aux NStar T.pl hT.toCore 0
    calc (1e10 : ℝ) ^ (n + 1) * T.pl.Aflat 0 = 1e10 * ((1e10 : ℝ) ^ n * T.pl.Aflat 0) := by ring
      _ ≤ T.pl.rho (n + 1) * T.pl.Aflat n :=
        mul_le_mul hρ ih (by positivity) (le_trans (by norm_num) hρ)

/-- The planar tower of a ring tower satisfies `SolutionConstruction.StaircaseFacts`. -/
theorem staircase_facts_ring (NStar Cr Cg : ℝ → ℝ) (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing pde K NStar Cr Cg b T) :
    SolutionConstruction.StaircaseFacts T.pl := by
  obtain ⟨_, hlt, htend⟩ := Tstar_finite NStar Cr Cg T hT
  have hred := staircase_facts_ring_red_aux NStar Cr Cg T hT
  have hApos := SolutionConstruction.staircase_facts_Apos_aux NStar T.pl hT.toCore
  refine ⟨(hred 1 le_rfl).t_zero, ?_, hlt, htend, hApos, ?_⟩
  · intro a b hab
    exact (hred (b + 1) (by omega)).t_mono (show a ≤ b + 1 by omega) (show b ≤ b + 1 by omega) hab
  · intro q
    have hκ := hT.kpos
    have h0 := hApos 0
    have htt : Tendsto (fun n : ℕ ↦ κc * T.pl.Aflat 0 * (1e10 : ℝ) ^ n) atTop atTop :=
      Tendsto.const_mul_atTop (mul_pos hκ h0) (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    filter_upwards [htt.eventually_ge_atTop (max |q| 1), eventually_ge_atTop 1] with n hn hn1
    have hfrak : max |q| 1 ≤ T.pl.frakA n := by
      refine le_trans hn ?_
      unfold Tower.TowerData.frakA
      have := staircase_facts_ring_geom_aux NStar Cr Cg T hT n
      nlinarith
    have h1 : 1 ≤ T.pl.frakA n := le_trans (le_max_right _ _) hfrak
    have hgap := (hred (n + 1) (by omega)).S7_gap (n + 1) (by omega) le_rfl
    rw [Nat.add_sub_cancel] at hgap
    have hexp : (n : ℝ) ≤ 2.5 + 3.17 * (((n + 1 : ℕ) : ℝ) - 2) := by
      push_cast
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      linarith
    have hrho : (max |q| 1) ^ n ≤ T.pl.rho (n + 1) :=
      calc (max |q| 1) ^ n ≤ T.pl.frakA n ^ n := pow_le_pow_left₀ (by positivity) hfrak n
        _ = T.pl.frakA n ^ (n : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ T.pl.frakA n ^ (2.5 + 3.17 * (((n + 1 : ℕ) : ℝ) - 2)) :=
          Real.rpow_le_rpow_of_exponent_le h1 hexp
        _ ≤ Real.exp 67 * T.pl.frakA n ^ (2.5 + 3.17 * (((n + 1 : ℕ) : ℝ) - 2)) :=
          le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by norm_num))
        _ ≤ T.pl.rho (n + 1) := hgap
    rw [staircase_facts_ring_succ_aux NStar Cr Cg T hT n]
    have hAn := hApos n
    calc q ^ n * T.pl.Aflat n ≤ |q| ^ n * T.pl.Aflat n := by
          rw [← abs_pow]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hAn.le
      _ ≤ (max |q| 1) ^ n * T.pl.Aflat n :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) n) hAn.le
      _ ≤ T.pl.rho (n + 1) * T.pl.Aflat n := mul_le_mul_of_nonneg_right hrho hAn.le

/-- The derivative of a monomial in the derivatives of the path `α`. -/
private theorem rowTransport_ring_s_for_3_aux_monoDeriv {a b : ℝ} (hab : a < b) (α : ℝ → R2)
    (hα : ContDiffOn ℝ ∞ α (Icc a b))
    (s : ℝ) (hs : s ∈ Icc a b) :
    ∀ M : List (Fin 2 × ℕ),
      HasDerivWithinAt (fun s' ↦
        (M.map fun cl ↦ (iteratedDerivWithin cl.2 α (Icc a b) s') cl.1).prod)
        (∑ r ∈ Finset.range M.length,
          ((M.modify r fun cl ↦ (cl.1, cl.2 + 1)).map fun cl ↦
            (iteratedDerivWithin cl.2 α (Icc a b) s) cl.1).prod)
        (Icc a b) s := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  have hfac : ∀ (c : Fin 2) (l : ℕ),
      HasDerivWithinAt (fun s' ↦ (iteratedDerivWithin l α (Icc a b) s') c)
      ((iteratedDerivWithin (l + 1) α (Icc a b) s) c) (Icc a b) s := by
    intro c l
    have hd : DifferentiableWithinAt ℝ (iteratedDerivWithin l α (Icc a b)) (Icc a b) s :=
      (hα.differentiableOn_iteratedDerivWithin (m := l)
        (by exact_mod_cast ENat.natCast_lt_top l) hU) s hs
    have h1 : HasDerivWithinAt (iteratedDerivWithin l α (Icc a b))
        (iteratedDerivWithin (l + 1) α (Icc a b) s) (Icc a b) s := by
      rw [iteratedDerivWithin_succ]; exact hd.hasDerivWithinAt
    exact (Analysis.hasDerivWithinAt_euclidean.1 h1) c
  intro M
  induction M with
  | nil => simpa using hasDerivWithinAt_const s (Icc a b) (1 : ℝ)
  | cons cl M ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have h := (hfac cl.1 cl.2).mul ih
    refine h.congr_deriv ?_
    rw [Finset.sum_range_succ']
    simp only [List.modify_zero_cons, List.modify_succ_cons, List.map_cons,
        List.prod_cons, Finset.mul_sum]
    ring

/-- A monomial in derivatives of `α` bounded by `Na` is at most `Na` to its length. -/
private theorem rowTransport_ring_s_for_3_aux_monoBound {a b : ℝ} (α : ℝ → R2) (j : ℕ)
    (Na : ℝ) (hNa : 0 ≤ Na)
    (hαrows : ∀ l, 1 ≤ l → l ≤ j → ∀ t ∈ Icc a b, ‖iteratedDerivWithin l α (Icc a b) t‖ ≤ Na)
    (s : ℝ) (hs : s ∈ Icc a b) :
    ∀ M : List (Fin 2 × ℕ), (∀ cl ∈ M, 1 ≤ cl.2 ∧ cl.2 ≤ j) →
      |(M.map fun cl ↦ (iteratedDerivWithin cl.2 α (Icc a b) s) cl.1).prod| ≤ Na ^ M.length := by
  have hcomp : ∀ (c : Fin 2) (l : ℕ), 1 ≤ l → l ≤ j →
      |(iteratedDerivWithin l α (Icc a b) s) c| ≤ Na := by
    intro c l hl1 hlj
    have h1 : |(iteratedDerivWithin l α (Icc a b) s) c| ≤
        ‖iteratedDerivWithin l α (Icc a b) s‖ := by
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ c
    exact h1.trans (hαrows l hl1 hlj s hs)
  intro M hM
  induction M with
  | nil => simp
  | cons cl M ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, abs_mul, pow_succ]
    have h1 := hcomp cl.1 cl.2 (hM cl (by simp)).1 (hM cl (by simp)).2
    have h2 := ih (fun cl' hcl' ↦ hM cl' (by simp [hcl']))
    rw [mul_comm (Na ^ M.length)]
    exact mul_le_mul h1 h2 (abs_nonneg _) hNa

/-- Raising the order of one factor keeps the monomial within order `j` and of the same length. -/
private theorem rowTransport_ring_s_for_3_aux_monoModify (j : ℕ) :
    ∀ (M : List (Fin 2 × ℕ)) (r : ℕ), (∀ cl ∈ M, 1 ≤ cl.2 ∧ cl.2 + 1 ≤ j) →
      (∀ cl ∈ M.modify r (fun cl ↦ (cl.1, cl.2 + 1)), 1 ≤ cl.2 ∧ cl.2 ≤ j) ∧
      (M.modify r (fun cl ↦ (cl.1, cl.2 + 1))).length = M.length := by
  intro M
  induction M with
  | nil => intro r _; simp
  | cons cl M ih =>
    intro r hM
    cases r with
    | zero =>
      simp only [List.modify_zero_cons, List.mem_cons, List.length_cons]
      refine ⟨?_, by simp⟩
      rintro cl' (rfl | h)
      · exact ⟨by simp, (hM cl (by simp)).2⟩
      · have := hM cl' (by simp [h]); exact ⟨this.1, by omega⟩
    | succ r =>
      simp only [List.modify_succ_cons, List.mem_cons, List.length_cons]
      obtain ⟨ih1, ih2⟩ := ih r (fun cl' h ↦ hM cl' (by simp [h]))
      refine ⟨?_, by rw [ih2]⟩
      rintro cl' (rfl | h)
      · have := hM cl' (by simp); exact ⟨this.1, by omega⟩
      · exact ih1 cl' h

/-- Chain rule for `s ↦ G(s, x + α(s))`. -/
private theorem rowTransport_ring_s_for_3_aux_termDeriv {a b : ℝ} (hab : a < b) (G : ℝ → R2 → ℝ)
    (hG : Layer.EnvSmooth (Icc a b) G)
    (α : ℝ → R2) (hα : ContDiffOn ℝ ∞ α (Icc a b)) (s : ℝ) (hs : s ∈ Icc a b) (x : R2) :
    HasDerivWithinAt (fun s' ↦ G s' (x + α s'))
      (derivWithin (fun s' ↦ G s' (x + α s)) (Icc a b) s +
        ∑ c : Fin 2, (derivWithin α (Icc a b) s) c * pd c (G s) (x + α s)) (Icc a b) s := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  set y : R2 := x + α s with hy
  have hmem : ((s, y) : ℝ × R2) ∈ Icc a b ×ˢ (univ : Set R2) := ⟨hs, mem_univ _⟩
  set D := fderivWithin ℝ (fun z : ℝ × R2 ↦ G z.1 z.2) (Icc a b ×ˢ univ) (s, y)
  have hGd : HasFDerivWithinAt (fun z : ℝ × R2 ↦ G z.1 z.2) D (Icc a b ×ˢ univ) (s, y) :=
    ((hG.differentiableOn (by simp)) (s, y) hmem).hasFDerivWithinAt
  have hαd : HasDerivWithinAt α (derivWithin α (Icc a b) s) (Icc a b) s :=
    ((hα.differentiableOn (by simp)) s hs).hasDerivWithinAt
  have hγ : HasDerivWithinAt (fun s' ↦ ((s', x + α s') : ℝ × R2)) ((1 : ℝ),
      derivWithin α (Icc a b) s) (Icc a b) s := by
    refine (hasDerivWithinAt_id s (Icc a b)).prodMk ?_
    exact hαd.const_add x
  have hmaps : MapsTo (fun s' ↦ ((s', x + α s') : ℝ × R2)) (Icc a b) (Icc a b ×ˢ univ) :=
    fun s' hs' ↦ ⟨hs', mem_univ _⟩
  have hcomp : HasDerivWithinAt (fun s' ↦ G s' (x + α s')) (D ((1 : ℝ), derivWithin α (Icc a b) s))
      (Icc a b) s := by
    have := hGd.comp_hasDerivWithinAt s (by simpa [hy] using hγ) hmaps
    simpa [Function.comp_def] using this
  refine hcomp.congr_deriv ?_
  have hsplit : D ((1 : ℝ), derivWithin α (Icc a b) s) = D ((1 : ℝ), (0 : R2)) +
      D ((0 : ℝ), derivWithin α (Icc a b) s) := by
    rw [← map_add]; simp
  have ht : D ((1 : ℝ), (0 : R2)) = derivWithin (fun s' ↦ G s' y) (Icc a b) s :=
    ((biotSavart_iteratedDerivWithin_comm_aux_slice_t G hG s hs y).derivWithin (hU s hs)).symm
  have hx : ∀ v : R2, D ((0 : ℝ), v) = fderiv ℝ (G s) y v := by
    intro v
    have hι : HasFDerivWithinAt (fun y' : R2 ↦ ((s, y') : ℝ × R2))
        (ContinuousLinearMap.inr ℝ ℝ R2) univ y :=
      ((hasFDerivAt_const s y).prodMk (hasFDerivAt_id y)).hasFDerivWithinAt
    have h2 := hGd.comp y hι (fun y' _ ↦ ⟨hs, mem_univ _⟩)
    have h3 : HasFDerivAt (G s) (D.comp (ContinuousLinearMap.inr ℝ ℝ R2)) y := by
      simpa [Function.comp_def] using h2.hasFDerivAt_of_univ
    rw [h3.fderiv]; rfl
  have h4 : ∀ v : R2, fderiv ℝ (G s) y v = v 0 * pd 0 (G s) y + v 1 * pd 1 (G s) y := fun v ↦
    (fderiv_apply_eq_sum_smul_partialDeriv (G s) y v).trans (Fin.sum_univ_two _)
  rw [hsplit, ht, hx, h4, Fin.sum_univ_two]

/-- Spatial partials commute with time derivatives within `[a, b]` for jointly smooth families. -/
private theorem rowTransport_ring_s_for_3_aux_gfacts {a b : ℝ} (hab : a < b) (f : ℝ → R2 → ℝ)
    (hf : Layer.EnvSmooth (Icc a b) f)
    (p : ℕ) (w : List (Fin 2)) :
    Layer.EnvSmooth (Icc a b) (fun s y ↦
      iteratedDerivWithin p (fun u ↦ iteratedPartialDeriv w (f u) y) (Icc a b) s) ∧
    (∀ s y, derivWithin (fun s' ↦
      iteratedDerivWithin p (fun u ↦ iteratedPartialDeriv w (f u) y) (Icc a b) s') (Icc a b) s =
      iteratedDerivWithin (p + 1) (fun u ↦ iteratedPartialDeriv w (f u) y) (Icc a b) s) ∧
    (∀ (c : Fin 2), ∀ s ∈ Icc a b, ∀ y,
      pd c (fun y' ↦ iteratedDerivWithin p (fun u ↦
        iteratedPartialDeriv w (f u) y') (Icc a b) s) y =
        iteratedDerivWithin p (fun u ↦ iteratedPartialDeriv (c :: w) (f u) y) (Icc a b) s) := by
  have hfw : Layer.EnvSmooth (Icc a b) (fun u y ↦ iteratedPartialDeriv w (f u) y) :=
    timeRows_parA_aux_pdw f hf w
  refine ⟨phaseLeibniz_rows_aux_dtn hab p _ hfw, fun s y ↦ ?_, fun c s hs y ↦ ?_⟩
  · rw [iteratedDerivWithin_succ]
  · exact timeRows_recip_aux_comm hab c p (fun u y ↦ iteratedPartialDeriv w (f u) y) hfw s hs y

/-- The derivative of a finite sum over a list is the sum of the derivatives. -/
private theorem rowTransport_ring_s_for_3_aux_listDeriv {ι : Type*} (φ : ℝ → ι → ℝ) (ψ : ι → ℝ)
    (S : Set ℝ) (s : ℝ) :
    ∀ L : List ι, (∀ T ∈ L, HasDerivWithinAt (fun s' ↦ φ s' T) (ψ T) S s) →
      HasDerivWithinAt (fun s' ↦ (L.map (φ s')).sum) ((L.map ψ).sum) S s := by
  intro L
  induction L with
  | nil => intro _; simpa using hasDerivWithinAt_const s S (0 : ℝ)
  | cons T L ih =>
    intro h
    simp only [List.map_cons, List.sum_cons]
    exact (h T (by simp)).add (ih fun T' hT' ↦ h T' (by simp [hT']))

/-- Summing over a flat map is summing the inner sums. -/
private theorem rowTransport_ring_s_for_3_aux_sumFlatMap {ι κ : Type*}
    (step : ι → List κ) (g : κ → ℝ) :
    ∀ L : List ι, ((L.flatMap step).map g).sum = (L.map fun T ↦ ((step T).map g).sum).sum := by
  intro L
  induction L with
  | nil => simp
  | cons T L ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- A list sum over `range n` is a `Finset` sum. -/
private theorem rowTransport_ring_s_for_3_aux_sumRange (g : ℕ → ℝ) :
    ∀ n : ℕ, ((List.range n).map g).sum = ∑ r ∈ Finset.range n, g r := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

/-- Raising one order in a monomial raises its total order by one. -/
private theorem rowTransportW_ring_s_for_3_aux_sumModify :
    ∀ (M : List (Fin 2 × ℕ)) (r : ℕ), r < M.length →
    ((M.modify r fun cl ↦ (cl.1, cl.2 + 1)).map fun cl ↦ cl.2).sum =
      (M.map fun cl ↦ cl.2).sum + 1 := by
  intro M
  induction M with
  | nil => intro r hr; simp at hr
  | cons cl M ih =>
    intro r hr
    cases r with
    | zero => simp [List.modify_zero_cons]; ring
    | succ r =>
      simp only [List.modify_succ_cons, List.map_cons, List.sum_cons]
      rw [ih r (by simpa using hr)]; ring

/-- A family smooth on `[a, b] × V` can be cut off near a point of `V` into a family smooth on the
whole plane. -/
theorem rowTransportOn_ring_s_for_3_aux_cut {a b : ℝ} (V : Set R2) (hV : IsOpen V)
    (x₀ : R2) (hx₀ : x₀ ∈ V)
    (f : ℝ → R2 → ℝ) (hf : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ V)) :
    ∃ χ : R2 → ℝ, ContDiff ℝ ∞ χ ∧ (∀ᶠ y in 𝓝 x₀, χ y = 1) ∧
      Layer.EnvSmooth (Icc a b) (fun s y ↦ χ y * f s y) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV x₀ hx₀
  let χb : ContDiffBump x₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨χb, χb.contDiff, ?_, ?_⟩
  · exact Filter.eventually_of_mem
        (Metric.ball_mem_nhds x₀ (by positivity : (0 : ℝ) < ε / 4)) fun y hy ↦
      χb.one_of_mem_closedBall (Metric.mem_closedBall.2 (Metric.mem_ball.1 hy).le)
  · have hVo : IsOpen (Metric.ball x₀ ε) := Metric.isOpen_ball
    have hprod : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (χb : R2 → ℝ) z.2 * f z.1 z.2)
        (Icc a b ×ˢ Metric.ball x₀ ε) :=
      (χb.contDiff.comp_contDiffOn contDiffOn_snd).mul (hf.mono (prod_mono le_rfl hball))
    have hsupp : tsupport (χb : R2 → ℝ) ⊆ Metric.closedBall x₀ (ε / 2) := by rw [χb.tsupport_eq]
    intro z hz
    by_cases hx : z.2 ∈ Metric.ball x₀ ε
    · have hmem : Icc a b ×ˢ Metric.ball x₀ ε ∈ 𝓝[Icc a b ×ˢ univ] z := by
        have h1 : Icc a b ×ˢ Metric.ball x₀ ε = (Icc a b ×ˢ univ) ∩ (univ ×ˢ Metric.ball x₀ ε) := by
          grind
        rw [h1]
        exact inter_mem_nhdsWithin _ ((isOpen_univ.prod hVo).mem_nhds ⟨mem_univ _, hx⟩)
      exact (hprod z ⟨hz.1, hx⟩).mono_of_mem_nhdsWithin hmem
    · have hx' : z.2 ∉ tsupport (χb : R2 → ℝ) := fun h ↦ hx (by
        have := hsupp h; rw [Metric.mem_closedBall] at this; rw [Metric.mem_ball]; linarith)
      have hev : (fun z : ℝ × R2 ↦ (χb : R2 → ℝ) z.2 * f z.1 z.2) =ᶠ[𝓝 z] fun _ ↦ 0 := by
        have h0 : (χb : R2 → ℝ) =ᶠ[𝓝 z.2] 0 := notMem_tsupport_iff_eventuallyEq.1 hx'
        have h1 : ∀ᶠ w in 𝓝 z, (χb : R2 → ℝ) w.2 = 0 := (continuous_snd.tendsto z).eventually h0
        exact h1.mono fun w hw ↦ by simp [hw]
      exact (contDiffWithinAt_const.congr_of_eventuallyEq_insert
          (hev.filter_mono nhdsWithin_le_nhds)).of_le le_rfl

/-- Spatial partials commute with iterated time derivatives on `[a, b] × V`. -/
private theorem rowTransportOn_ring_s_for_3_aux_comm {a b : ℝ} (hab : a < b) (V : Set R2)
    (hV : IsOpen V)
    (f : ℝ → R2 → ℝ) (hf : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ V))
    (i : Fin 2) (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (x : R2) (hx : x ∈ V) :
    pd i (fun y ↦ iteratedDerivWithin n (fun s ↦ f s y) (Icc a b) t) x =
      iteratedDerivWithin n (fun s ↦ pd i (f s) x) (Icc a b) t := by
  obtain ⟨χ, _, h1, hEnv⟩ := rowTransportOn_ring_s_for_3_aux_cut V hV x hx f hf
  have hglob := timeRows_recip_aux_comm hab i n (fun s y ↦ χ y * f s y) hEnv t ht x
  have hL : (fun y ↦ iteratedDerivWithin n (fun s ↦ χ y * f s y) (Icc a b) t) =ᶠ[𝓝 x]
      (fun y ↦ iteratedDerivWithin n (fun s ↦ f s y) (Icc a b) t) :=
    h1.mono fun y hy ↦ by simp [hy]
  have hR : (fun s ↦ pd i (fun y ↦ χ y * f s y) x) = fun s ↦ pd i (f s) x := by
    funext s
    have hev : (fun y ↦ χ y * f s y) =ᶠ[𝓝 x] f s := h1.mono fun y hy ↦ by simp [hy]
    change fderiv ℝ (fun y ↦ χ y * f s y) x (e i) = fderiv ℝ (f s) x (e i)
    rw [hev.fderiv_eq]
  have hLd : pd i (fun y ↦ iteratedDerivWithin n (fun s ↦ χ y * f s y) (Icc a b) t) x =
      pd i (fun y ↦ iteratedDerivWithin n (fun s ↦ f s y) (Icc a b) t) x := by
    change fderiv ℝ _ x (e i) = fderiv ℝ _ x (e i)
    rw [hL.fderiv_eq]
  rw [← hLd, hglob, hR]

/-- Iterated partials of a family smooth on `[a, b] × V` are smooth there. -/
theorem rowTransportOn_ring_s_for_3_aux_pdw {a b : ℝ} (V : Set R2) (hV : IsOpen V) :
    ∀ (w : List (Fin 2)) (f : ℝ → R2 → ℝ),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ V) →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ iteratedPartialDeriv w (f z.1) z.2) (Icc a b ×ˢ V) := by
  intro w
  induction w with
  | nil => intro f hf; exact hf
  | cons c w ih =>
    intro f hf
    have hw := ih f hf
    intro z hz
    obtain ⟨χ, _, h1, hEnv⟩ :=
      rowTransportOn_ring_s_for_3_aux_cut V hV z.2 hz.2 (fun s y ↦
          iteratedPartialDeriv w (f s) y) hw
    have hpd : Layer.EnvSmooth (Icc a b) (fun s y ↦
        pd c (fun y' ↦ χ y' * iteratedPartialDeriv w (f s) y') y) :=
      timeRows_recip_aux_pd _ hEnv c
    obtain ⟨N, hN, hNo, hzN⟩ := _root_.mem_nhds_iff.1 (show {y | χ y = 1} ∈ 𝓝 z.2 from h1)
    have hagree : ∀ z' ∈ Icc a b ×ˢ N,
        pd c (fun y' ↦ χ y' * iteratedPartialDeriv w (f z'.1) y') z'.2 =
        iteratedPartialDeriv (c :: w) (f z'.1) z'.2 := by
      intro z' hz'
      have hev : (fun y' ↦ χ y' * iteratedPartialDeriv w (f z'.1) y') =ᶠ[𝓝 z'.2]
          iteratedPartialDeriv w (f z'.1) :=
        Filter.eventually_of_mem (hNo.mem_nhds hz'.2) fun y hy ↦ by grind
      change fderiv ℝ _ z'.2 (e c) =
          fderiv ℝ (iteratedPartialDeriv w (f z'.1)) z'.2 (EuclideanSpace.single c (1 : ℝ))
      rw [hev.fderiv_eq]; rfl
    have hmem : Icc a b ×ˢ N ∈ 𝓝[Icc a b ×ˢ V] z := by
      refine Filter.mem_of_superset
          (inter_mem_nhdsWithin _ ((isOpen_univ.prod hNo).mem_nhds ⟨mem_univ _, hzN⟩)) ?_
      intro w' hw'; exact ⟨hw'.1.1, hw'.2.2⟩
    have h3 : ContDiffWithinAt ℝ ∞ (fun z' : ℝ × R2 ↦
        pd c (fun y' ↦ χ y' * iteratedPartialDeriv w (f z'.1) y') z'.2)
        (Icc a b ×ˢ V) z := ((hpd z ⟨hz.1, mem_univ _⟩).mono_of_mem_nhdsWithin (by
          exact Filter.mem_of_superset hmem (fun w' hw' ↦ ⟨hw'.1, mem_univ _⟩)))
    have hev2 : (fun z' : ℝ × R2 ↦
        iteratedPartialDeriv (c :: w) (f z'.1) z'.2) =ᶠ[𝓝[Icc a b ×ˢ V] z]
        (fun z' : ℝ × R2 ↦ pd c (fun y' ↦ χ y' * iteratedPartialDeriv w (f z'.1) y') z'.2) :=
      Filter.eventually_of_mem hmem fun z' hz' ↦ (hagree z' hz').symm
    exact h3.congr_of_eventuallyEq hev2 (hagree z ⟨hz.1, hzN⟩).symm

/-- Iterated time derivatives of a family smooth on `[a, b] × V` are smooth there. -/
theorem rowTransportOn_ring_s_for_3_aux_dtp {a b : ℝ} (hab : a < b) (V : Set R2) (hV : IsOpen V) :
    ∀ (p : ℕ) (h : ℝ → R2 → ℝ), ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ h z.1 z.2) (Icc a b ×ˢ V) →
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ iteratedDerivWithin p (fun u ↦ h u z.2) (Icc a b) z.1)
        (Icc a b ×ˢ V) := by
  have hU : UniqueDiffOn ℝ (Icc a b ×ˢ V) := (uniqueDiffOn_Icc hab).prod hV.uniqueDiffOn
  intro p
  induction p with
  | zero => intro h hh; simpa only [iteratedDerivWithin_zero] using hh
  | succ p ih =>
    intro h hh
    have hmap : ∀ y ∈ V, MapsTo (fun s : ℝ ↦ ((s, y) : ℝ × R2)) (Icc a b) (Icc a b ×ˢ V) :=
      fun y hy s hs ↦ ⟨hs, hy⟩
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ derivWithin (fun u ↦ h u z.2) (Icc a b) z.1)
        (Icc a b ×ˢ V) := by
      have hG := (((contDiffOn_infty_iff_fderivWithin hU).1 hh).2).clm_apply
          (contDiffOn_const (c := ((1 : ℝ), (0 : R2))))
      refine hG.congr ?_
      rintro ⟨s', y⟩ ⟨hs', hy⟩
      have hd : HasFDerivWithinAt (fun z : ℝ × R2 ↦ h z.1 z.2)
          (fderivWithin ℝ (fun z : ℝ × R2 ↦ h z.1 z.2) (Icc a b ×ˢ V) (s', y))
            (Icc a b ×ˢ V) (s', y) :=
        ((hh.differentiableOn (by simp)) (s', y) ⟨hs', hy⟩).hasFDerivWithinAt
      have hc : HasDerivWithinAt (fun s : ℝ ↦ ((s, y) : ℝ × R2)) ((1 : ℝ), (0 : R2)) (Icc a b) s' :=
        (hasDerivWithinAt_id s' (Icc a b)).prodMk (hasDerivWithinAt_const s' (Icc a b) y)
      have := hd.comp_hasDerivWithinAt s' hc (hmap y hy)
      exact (this.derivWithin (uniqueDiffOn_Icc hab s' hs')).symm ▸ rfl
    have h2 := ih (fun s y ↦ derivWithin (fun u ↦ h u y) (Icc a b) s) h1
    refine h2.congr ?_
    rintro ⟨s, y⟩ _
    simp only [iteratedDerivWithin_succ']

/-- Chain rule for `s ↦ G(s, x + α(s))` on `V`. -/
private theorem rowTransportOn_ring_s_for_3_aux_termDeriv {a b : ℝ} (hab : a < b) (V : Set R2)
    (hV : IsOpen V)
    (G : ℝ → R2 → ℝ) (hG : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ G z.1 z.2) (Icc a b ×ˢ V))
    (α : ℝ → R2) (hα : ContDiffOn ℝ ∞ α (Icc a b)) (s : ℝ) (hs : s ∈ Icc a b) (x : R2)
    (hxs : x + α s ∈ V) :
    HasDerivWithinAt (fun s' ↦ G s' (x + α s'))
      (derivWithin (fun s' ↦ G s' (x + α s)) (Icc a b) s +
        ∑ c : Fin 2, (derivWithin α (Icc a b) s) c * pd c (G s) (x + α s)) (Icc a b) s := by
  obtain ⟨χ, _, h1, hEnv⟩ := rowTransportOn_ring_s_for_3_aux_cut V hV (x + α s) hxs G hG
  have hglob := rowTransport_ring_s_for_3_aux_termDeriv hab (fun s y ↦ χ y * G s y) hEnv α hα s hs x
  have hαc : ContinuousWithinAt α (Icc a b) s := (hα.continuousOn s hs)
  have hpath : ContinuousWithinAt (fun s' ↦ x + α s') (Icc a b) s :=
    continuousWithinAt_const.add hαc
  have hev : (fun s' ↦ χ (x + α s') * G s' (x + α s')) =ᶠ[𝓝[Icc a b] s] fun s' ↦
      G s' (x + α s') := by
    have := hpath.preimage_mem_nhdsWithin h1
    exact Filter.mem_of_superset this fun s' hs' ↦ by
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hs'; simp [hs']
  have h1s : χ (x + α s) = 1 := h1.self_of_nhds
  refine (hglob.congr_of_eventuallyEq hev.symm (by simp [h1s])).congr_deriv ?_
  congr 1
  · congr 1; funext s'; simp [h1s]
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    congr 1
    have hevx : (fun y ↦ χ y * G s y) =ᶠ[𝓝 (x + α s)] G s := h1.mono fun y hy ↦ by simp [hy]
    change fderiv ℝ (fun y ↦ χ y * G s y) (x + α s) (e c) = fderiv ℝ (G s) (x + α s) (e c)
    rw [hevx.fderiv_eq]

/-- Iterated partials commute with iterated time derivatives on `V`. -/
theorem rowTransportOn_ring_s_for_3_aux_commw {a b : ℝ} (hab : a < b) (V : Set R2) (hV : IsOpen V)
    (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
    ∀ (w : List (Fin 2)) (f : ℝ → R2 → ℝ),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ V) →
      ∀ y ∈ V, iteratedDerivWithin n (fun u ↦ iteratedPartialDeriv w (f u) y) (Icc a b) t =
        iteratedPartialDeriv w (fun y' ↦ iteratedDerivWithin n (fun u ↦ f u y') (Icc a b) t) y := by
  intro w
  induction w with
  | nil => intro f _ y _; rfl
  | cons c v ih =>
    intro f hf y hy
    have hv : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ iteratedPartialDeriv v (f z.1) z.2) (Icc a b ×ˢ V) :=
      rowTransportOn_ring_s_for_3_aux_pdw V hV v f hf
    have h1 := rowTransportOn_ring_s_for_3_aux_comm hab V hV (fun u y' ↦
        iteratedPartialDeriv v (f u) y') hv c n t ht y hy
    have hev :
        (fun y' ↦ iteratedDerivWithin n (fun u ↦
          iteratedPartialDeriv v (f u) y') (Icc a b) t) =ᶠ[𝓝 y]
        iteratedPartialDeriv v (fun y' ↦ iteratedDerivWithin n (fun u ↦ f u y') (Icc a b) t) :=
      Filter.eventually_of_mem (hV.mem_nhds hy) fun y' hy' ↦ ih f hf y' hy'
    change iteratedDerivWithin n (fun u ↦ pd c (iteratedPartialDeriv v (f u)) y) (Icc a b) t =
      fderiv ℝ (iteratedPartialDeriv v fun y' ↦ iteratedDerivWithin n (fun u ↦ f u y') (Icc a b) t)
        y (EuclideanSpace.single c (1 : ℝ))
    rw [← hev.fderiv_eq, ← h1]; rfl

/-- Faà di Bruno representation of `dⁱ/dsⁱ f(s, x + α(s))` as a sum of monomials in the derivatives
of `α` times mixed derivatives of `f`. -/
theorem rowTransportW_ring_s_for_3_aux_reprW {a b : ℝ} (hab : a < b) (V W : Set R2) (hV : IsOpen V)
    (f : ℝ → R2 → ℝ) (hf : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ V))
    (α : ℝ → R2) (hα : ContDiffOn ℝ ∞ α (Icc a b)) (hWV : ∀ s ∈ Icc a b, ∀ x ∈ W, x + α s ∈ V) :
    ∀ i : ℕ, ∃ L : List (ℕ × List (Fin 2) × List (Fin 2 × ℕ)),
      L.length ≤ (i + 3) ^ i ∧
      (∀ T ∈ L, T.1 + T.2.1.length ≤ i ∧ T.2.2.length ≤ i ∧ (∀ cl ∈ T.2.2, 1 ≤ cl.2 ∧ cl.2 ≤ i) ∧
        T.1 + (T.2.2.map fun cl ↦ cl.2).sum = i ∧ T.2.1.length = T.2.2.length) ∧
      ∀ x ∈ W, ∀ s ∈ Icc a b,
        iteratedDerivWithin i (fun s' ↦ f s' (x + α s')) (Icc a b) s =
          (L.map fun T ↦ (T.2.2.map fun cl ↦ (iteratedDerivWithin cl.2 α (Icc a b) s) cl.1).prod *
            iteratedDerivWithin T.1 (fun u ↦ iteratedPartialDeriv T.2.1 (f u) (x + α s))
              (Icc a b) s).sum := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  intro i
  induction i with
  | zero =>
    refine ⟨[(0, [], [])], by simp, ?_, ?_⟩
    · intro T hT; simp only [List.mem_singleton] at hT; subst hT; simp
    · intro x _ s _; simp [iteratedPartialDeriv_word]
  | succ i ih =>
    obtain ⟨L, hLlen, hLspec, hLeq⟩ := ih
    let step : ℕ × List (Fin 2) × List (Fin 2 × ℕ) →
        List (ℕ × List (Fin 2) × List (Fin 2 × ℕ)) := fun T ↦
      ((List.range T.2.2.length).map fun r ↦
        (T.1, T.2.1, T.2.2.modify r fun cl ↦ (cl.1, cl.2 + 1))) ++
        [(T.1 + 1, T.2.1, T.2.2), (T.1, (0 : Fin 2) :: T.2.1, T.2.2 ++ [((0 : Fin 2), 1)]),
          (T.1, (1 : Fin 2) :: T.2.1, T.2.2 ++ [((1 : Fin 2), 1)])]
    refine ⟨L.flatMap step, ?_, ?_, ?_⟩
    · have hstep : ∀ T ∈ L, (step T).length ≤ i + 3 := by grind
      calc (L.flatMap step).length = (L.map fun T ↦ (step T).length).sum := by norm_num
        _ ≤ (L.map fun _ ↦ i + 3).sum := List.sum_le_sum (fun T hT ↦ hstep T hT)
        _ = L.length * (i + 3) := by simp
        _ ≤ (i + 3) ^ i * (i + 3) := Nat.mul_le_mul_right _ hLlen
        _ = (i + 3) ^ (i + 1) := by ring
        _ ≤ (i + 1 + 3) ^ (i + 1) := Nat.pow_le_pow_left (by omega) _
    · intro T hT
      rw [List.mem_flatMap] at hT
      obtain ⟨T₀, hT₀, hT⟩ := hT
      obtain ⟨hp, hM, hcl, hsumI, hwM⟩ := hLspec T₀ hT₀
      simp only [step, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
          List.mem_nil_iff, or_false] at hT
      rcases hT with ⟨r, hr, rfl⟩ | rfl | rfl | rfl
      · obtain ⟨h1, h2⟩ := rowTransport_ring_s_for_3_aux_monoModify (i + 1) T₀.2.2 r
          (fun cl h ↦ ⟨(hcl cl h).1, by have := (hcl cl h).2; omega⟩)
        have h3 := rowTransportW_ring_s_for_3_aux_sumModify T₀.2.2 r hr
        exact ⟨by simp; omega, by simp [h2]; omega, h1, by simp only; rw [h3]; omega,
            by simp only; rw [h2]; exact hwM⟩
      · exact ⟨by simp; omega, by simp; omega, fun cl h ↦
            ⟨(hcl cl h).1, by have := (hcl cl h).2; omega⟩, by simp only; omega, hwM⟩
      · refine ⟨by simp; omega, by simp; omega, fun cl h ↦
            ?_, by simp only [List.map_append, List.sum_append]; simp; omega, by simp; omega⟩
        simp only [List.mem_append, List.mem_singleton] at h
        rcases h with h | rfl
        · exact ⟨(hcl cl h).1, by have := (hcl cl h).2; omega⟩
        · exact ⟨le_rfl, by omega⟩
      · refine ⟨by simp; omega, by simp; omega, fun cl h ↦
            ?_, by simp only [List.map_append, List.sum_append]; simp; omega, by simp; omega⟩
        simp only [List.mem_append, List.mem_singleton] at h
        rcases h with h | rfl
        · exact ⟨(hcl cl h).1, by have := (hcl cl h).2; omega⟩
        · exact ⟨le_rfl, by omega⟩
    · intro x hx s hs
      rw [iteratedDerivWithin_succ]
      have hcongr :
          derivWithin (iteratedDerivWithin i (fun s' ↦ f s' (x + α s')) (Icc a b)) (Icc a b) s =
          derivWithin (fun s' ↦ (L.map fun T ↦
            (T.2.2.map fun cl ↦ (iteratedDerivWithin cl.2 α (Icc a b) s') cl.1).prod *
            iteratedDerivWithin T.1 (fun u ↦ iteratedPartialDeriv T.2.1 (f u) (x + α s')) (Icc a b)
              s').sum) (Icc a b) s :=
        derivWithin_congr (fun s' hs' ↦ hLeq x hx s' hs') (hLeq x hx s hs)
      rw [hcongr]
      have hterm : ∀ T ∈ L, HasDerivWithinAt
          (fun s' ↦ (T.2.2.map fun cl ↦ (iteratedDerivWithin cl.2 α (Icc a b) s') cl.1).prod *
            iteratedDerivWithin T.1 (fun u ↦
              iteratedPartialDeriv T.2.1 (f u) (x + α s')) (Icc a b) s')
          (((step T).map fun T' ↦ (T'.2.2.map fun cl ↦
            (iteratedDerivWithin cl.2 α (Icc a b) s) cl.1).prod *
            iteratedDerivWithin T'.1 (fun u ↦ iteratedPartialDeriv T'.2.1 (f u) (x + α s)) (Icc a b)
              s).sum) (Icc a b) s := by
        intro T _
        obtain ⟨p, w, M⟩ := T
        have hGw : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ iteratedPartialDeriv w (f z.1) z.2)
            (Icc a b ×ˢ V) :=
          rowTransportOn_ring_s_for_3_aux_pdw V hV w f hf
        have hG : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
            iteratedDerivWithin p (fun u ↦ iteratedPartialDeriv w (f u) z.2) (Icc a b) z.1)
            (Icc a b ×ˢ V) := rowTransportOn_ring_s_for_3_aux_dtp hab V hV p _ hGw
        have hmono := rowTransport_ring_s_for_3_aux_monoDeriv hab α hα s hs M
        have hg := rowTransportOn_ring_s_for_3_aux_termDeriv hab V hV
          (fun s' y ↦ iteratedDerivWithin p (fun u ↦ iteratedPartialDeriv w (f u) y) (Icc a b) s')
            hG α hα s hs x (hWV s hs x hx)
        have hprod := hmono.mul hg
        refine hprod.congr_deriv ?_
        have hGt : derivWithin (fun s' ↦
            iteratedDerivWithin p (fun u ↦ iteratedPartialDeriv w (f u) (x + α s)) (Icc a b) s')
            (Icc a b) s =
            iteratedDerivWithin (p + 1) (fun u ↦ iteratedPartialDeriv w (f u) (x + α s))
              (Icc a b) s := by
          rw [iteratedDerivWithin_succ]
        have hGx : ∀ c : Fin 2, pd c (fun y' ↦
            iteratedDerivWithin p (fun u ↦ iteratedPartialDeriv w (f u) y') (Icc a b) s) (x + α s) =
            iteratedDerivWithin p (fun u ↦ iteratedPartialDeriv (c :: w) (f u) (x + α s))
              (Icc a b) s := fun c ↦
          rowTransportOn_ring_s_for_3_aux_comm hab V hV (fun u y' ↦ iteratedPartialDeriv w (f u) y')
            hGw c p s hs (x + α s) (hWV s hs x hx)
        simp only [step, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
            List.map_nil, List.sum_nil,
          List.map_map, Function.comp_def, List.prod_append, List.prod_cons, List.prod_nil,
            mul_one, add_zero]
        rw [rowTransport_ring_s_for_3_aux_sumRange, hGt, Fin.sum_univ_two, hGx 0, hGx 1,
            iteratedDerivWithin_one, Finset.sum_mul]
        ring
      have hsum := rowTransport_ring_s_for_3_aux_listDeriv
        (fun s' T ↦ (T.2.2.map fun cl ↦ (iteratedDerivWithin cl.2 α (Icc a b) s') cl.1).prod *
            iteratedDerivWithin T.1 (fun u ↦
              iteratedPartialDeriv T.2.1 (f u) (x + α s')) (Icc a b) s')
        (fun T ↦ ((step T).map fun T' ↦
          (T'.2.2.map fun cl ↦ (iteratedDerivWithin cl.2 α (Icc a b) s) cl.1).prod *
            iteratedDerivWithin T'.1 (fun u ↦ iteratedPartialDeriv T'.2.1 (f u) (x + α s))
              (Icc a b) s).sum)
        (Icc a b) s L hterm
      rw [hsum.derivWithin (hU s hs), rowTransport_ring_s_for_3_aux_sumFlatMap]

/-- The same representation for families smooth on the whole plane. -/
private theorem rowTransport_ring_s_for_3_aux_repr {a b : ℝ} (hab : a < b) (f : ℝ → R2 → ℝ)
    (hf : Layer.EnvSmooth (Icc a b) f)
    (α : ℝ → R2) (hα : ContDiffOn ℝ ∞ α (Icc a b)) :
    ∀ i : ℕ, ∃ L : List (ℕ × List (Fin 2) × List (Fin 2 × ℕ)),
      L.length ≤ (i + 3) ^ i ∧
      (∀ T ∈ L, T.1 + T.2.1.length ≤ i ∧ T.2.2.length ≤ i ∧ ∀ cl ∈ T.2.2, 1 ≤ cl.2 ∧ cl.2 ≤ i) ∧
      ∀ s ∈ Icc a b, ∀ x : R2,
        iteratedDerivWithin i (fun s' ↦ f s' (x + α s')) (Icc a b) s =
          (L.map fun T ↦ (T.2.2.map fun cl ↦ (iteratedDerivWithin cl.2 α (Icc a b) s) cl.1).prod *
            iteratedDerivWithin T.1 (fun u ↦ iteratedPartialDeriv T.2.1 (f u) (x + α s))
              (Icc a b) s).sum := by
  intro i
  obtain ⟨L, hlen, hspec, heq⟩ :=
    rowTransportW_ring_s_for_3_aux_reprW hab univ univ isOpen_univ f hf α hα
    (fun _ _ _ _ ↦ mem_univ _) i
  exact ⟨L, hlen, fun T hT ↦ ⟨(hspec T hT).1, (hspec T hT).2.1, (hspec T hT).2.2.1⟩,
    fun s hs x ↦ heq x (mem_univ x) s hs⟩

/-- Iterated partials of a finite linear combination over a list. -/
theorem rowTransport_ring_s_for_3_aux_listPartial {ι : Type*} (c : ι → ℝ) (F : ι → R2 → ℝ)
    (w : List (Fin 2)) :
    ∀ L : List ι, (∀ T ∈ L, ContDiff ℝ ∞ (F T)) →
      ContDiff ℝ ∞ (fun x ↦ (L.map fun T ↦ c T * F T x).sum) ∧
      ∀ y, iteratedPartialDeriv w (fun x ↦ (L.map fun T ↦ c T * F T x).sum) y =
        (L.map fun T ↦ c T * iteratedPartialDeriv w (F T) y).sum := by
  intro L
  induction L with
  | nil =>
    intro _
    refine ⟨by simpa using contDiff_const (c := (0 : ℝ)), fun y ↦ ?_⟩
    have h0 : (fun x : R2 ↦ (([] : List ι).map fun T ↦ c T * F T x).sum) = fun x ↦
        (0 : ℝ) * (fun _ : R2 ↦ (1 : ℝ)) x := by
      norm_num
    rw [h0, Analysis.iterPartial_const_mul (0 : ℝ) (fun _ : R2 ↦ (1 : ℝ)) w]; simp
  | cons T L ih =>
    intro hL
    obtain ⟨hsm, heq⟩ := ih (fun T' h ↦ hL T' (by simp [h]))
    have hT : ContDiff ℝ ∞ (F T) := hL T (by simp)
    have hcT : ContDiff ℝ ∞ (fun x ↦ c T * F T x) := contDiff_const.mul hT
    have hfun : (fun x ↦ ((T :: L).map fun T' ↦ c T' * F T' x).sum) = fun x ↦
        c T * F T x + (L.map fun T' ↦ c T' * F T' x).sum := by
      rfl
    refine ⟨by rw [hfun]; exact hcT.add hsm, fun y ↦ ?_⟩
    rw [hfun, Analysis.iterPartial_add (n := w.length) (hcT.of_le (by exact_mod_cast le_top))
        (hsm.of_le (by exact_mod_cast le_top)) w le_rfl]
    simp only [List.map_cons, List.sum_cons]
    rw [heq y]
    congr 1
    rw [Analysis.iterPartial_const_mul (c T) (F T) w]

/-- Row transport along a moving point: the `C^k` norm of `dⁱ/dsⁱ f(s, x + α(s))` is at most a
constant times the mixed row bounds `A p q` of `f` times `(1 + Na)^i`, with `Na` a bound on the
derivatives of `α`. -/
theorem rowTransport_ring (j kTop : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {a b : ℝ}, a < b → ∀ (f : ℝ → R2 → ℝ) (α : ℝ → R2),
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ univ) → ContDiffOn ℝ ∞ α (Icc a b) →
    ∀ (A : ℕ → ℕ → ℝ), (∀ p k, 0 ≤ A p k) →
    (∀ p ≤ j, ∀ k ≤ kTop + j, ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) t) ≤
        ENNReal.ofReal (A p k)) →
    ∀ (Na : ℝ), 0 ≤ Na → (∀ l, 1 ≤ l → l ≤ j →
      ∀ t ∈ Icc a b, ‖iteratedDerivWithin l α (Icc a b) t‖ ≤ Na) →
    ∀ i ≤ j, ∀ k ≤ kTop, ∀ t ∈ Icc a b,
      Analysis.cnorm k (fun x ↦ iteratedDerivWithin i (fun s ↦ f s (x + α s)) (Icc a b) t) ≤
        ENNReal.ofReal (C * (∑ p ∈ Finset.range (i + 1),
          ∑ q ∈ Finset.range (i + 1), A p (k + q)) * (1 + Na) ^ i) := by
  refine ⟨((j : ℝ) + 3) ^ j, by positivity, ?_⟩
  intro a b hab f α hf hα A hA0 hrows Na hNa hαrows i hi k hk t ht
  obtain ⟨L, hLlen, hLspec, hLeq⟩ := rowTransport_ring_s_for_3_aux_repr hab f hf α hα i
  set S : ℝ := ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (i + 1), A p (k + q) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hA0 _ _
  have hNa1 : 1 ≤ 1 + Na := by linarith
  apply Analysis.cnorm_le_of_forall_le
  intro w' hw' x
  have hfun : (fun x ↦ iteratedDerivWithin i (fun s ↦ f s (x + α s)) (Icc a b) t) =
      fun x ↦
        (L.map fun T ↦ (T.2.2.map fun cl ↦ (iteratedDerivWithin cl.2 α (Icc a b) t) cl.1).prod *
        (fun y ↦ iteratedDerivWithin T.1 (fun u ↦ iteratedPartialDeriv T.2.1 (f u) y) (Icc a b) t)
          (x + α t)).sum := by
    cas
  have hGsm : ∀ T ∈ L, ContDiff ℝ ∞ (fun x ↦
      (fun y ↦ iteratedDerivWithin T.1 (fun u ↦ iteratedPartialDeriv T.2.1 (f u) y) (Icc a b) t)
      (x + α t)) := by
    intro T _
    have hG := (rowTransport_ring_s_for_3_aux_gfacts hab f hf T.1 T.2.1).1
    have hsl : ContDiff ℝ ∞ (fun y ↦
        iteratedDerivWithin T.1 (fun u ↦ iteratedPartialDeriv T.2.1 (f u) y) (Icc a b) t) :=
      timeRows_recip_aux_slice hab _ hG t ht
    exact hsl.comp (contDiff_id.add contDiff_const)
  obtain ⟨-, hpart⟩ := rowTransport_ring_s_for_3_aux_listPartial
    (fun T : ℕ × List (Fin 2) × List (Fin 2 × ℕ) ↦
      (T.2.2.map fun cl ↦ (iteratedDerivWithin cl.2 α (Icc a b) t) cl.1).prod)
    (fun T x ↦
      (fun y ↦ iteratedDerivWithin T.1 (fun u ↦ iteratedPartialDeriv T.2.1 (f u) y) (Icc a b) t)
      (x + α t)) w' L hGsm
  rw [hfun, hpart x]
  have hterm : ∀ T ∈ L, |(T.2.2.map fun cl ↦ (iteratedDerivWithin cl.2 α (Icc a b) t) cl.1).prod *
      iteratedPartialDeriv w' (fun x ↦
        (fun y ↦ iteratedDerivWithin T.1 (fun u ↦
          iteratedPartialDeriv T.2.1 (f u) y) (Icc a b) t) (x + α t)) x|
      ≤ (1 + Na) ^ i * S := by
    intro T hT
    obtain ⟨hpw, hMlen, hcl⟩ := hLspec T hT
    have hm : |(T.2.2.map fun cl ↦ (iteratedDerivWithin cl.2 α (Icc a b) t) cl.1).prod| ≤
        (1 + Na) ^ i := by
      have h1 := rowTransport_ring_s_for_3_aux_monoBound α j Na hNa hαrows t ht T.2.2
        (fun cl h ↦ ⟨(hcl cl h).1, (hcl cl h).2.trans hi⟩)
      refine h1.trans ?_
      calc Na ^ T.2.2.length ≤ (1 + Na) ^ T.2.2.length := pow_le_pow_left₀ hNa (by linarith) _
        _ ≤ (1 + Na) ^ i := pow_le_pow_right₀ hNa1 hMlen
    have hd : |iteratedPartialDeriv w' (fun x ↦
        (fun y ↦ iteratedDerivWithin T.1 (fun u ↦
          iteratedPartialDeriv T.2.1 (f u) y) (Icc a b) t) (x + α t)) x|
        ≤ S := by
      have htr := SobolevSpace.Approximation.UpToBoundary.iteratedPartialDeriv_comp_add w'
        (fun y ↦ iteratedDerivWithin T.1 (fun u ↦
          iteratedPartialDeriv T.2.1 (f u) y) (Icc a b) t) (α t) x
      simp only [] at htr ⊢
      rw [htr, timeRows_parA_aux_appw hab T.1 t ht w' T.2.1 f hf (x + α t)]
      have hk' : (w' ++ T.2.1).length ≤ k + T.2.1.length := by simp; omega
      have hrow := hrows T.1 (by omega) (k + T.2.1.length) (by omega) t ht
      refine (Analysis.abs_iterPartial_le_of_cnorm_le (hA0 _ _) hrow
          (w' ++ T.2.1) hk' (x + α t)).trans ?_
      rw [hS]
      have h1 : A T.1 (k + T.2.1.length) ≤ ∑ q ∈ Finset.range (i + 1), A T.1 (k + q) :=
        Finset.single_le_sum (f := fun q ↦ A T.1 (k + q)) (fun q _ ↦ hA0 _ _)
          (Finset.mem_range.2 (by omega))
      exact h1.trans (Finset.single_le_sum (f := fun p ↦ ∑ q ∈ Finset.range (i + 1), A p (k + q))
        (fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hA0 _ _) (Finset.mem_range.2 (by omega)))
    rw [abs_mul]
    exact mul_le_mul hm hd (abs_nonneg _) (by positivity)
  refine (CurlInversion.abs_list_sum_le_length_mul _ _ L hterm).trans ?_
  have hlen : (L.length : ℝ) ≤ ((j : ℝ) + 3) ^ j := by
    have h1 : (L.length : ℝ) ≤ ((i + 3) ^ i : ℕ) := by exact_mod_cast hLlen
    refine h1.trans ?_
    have h2 : ((i + 3) ^ i : ℕ) ≤ (j + 3) ^ j :=
      (Nat.pow_le_pow_left (by omega) i).trans (Nat.pow_le_pow_right (by omega) hi)
    exact_mod_cast h2
  have := mul_le_mul_of_nonneg_right hlen (show 0 ≤ (1 + Na) ^ i * S by positivity)
  calc (L.length : ℝ) * ((1 + Na) ^ i * S) ≤ ((j : ℝ) + 3) ^ j * ((1 + Na) ^ i * S) := this
    _ = ((j : ℝ) + 3) ^ j * S * (1 + Na) ^ i := by ring

/-- The Faà di Bruno representation on a subset `V`. -/
private theorem rowTransportOn_ring_s_for_3_aux_repr {a b : ℝ} (hab : a < b) (V W : Set R2)
    (hV : IsOpen V)
    (f : ℝ → R2 → ℝ) (hf : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ V))
    (α : ℝ → R2) (hα : ContDiffOn ℝ ∞ α (Icc a b)) (hWV : ∀ s ∈ Icc a b, ∀ x ∈ W, x + α s ∈ V) :
    ∀ i : ℕ, ∃ L : List (ℕ × List (Fin 2) × List (Fin 2 × ℕ)),
      L.length ≤ (i + 3) ^ i ∧
      (∀ T ∈ L, T.1 + T.2.1.length ≤ i ∧ T.2.2.length ≤ i ∧ ∀ cl ∈ T.2.2, 1 ≤ cl.2 ∧ cl.2 ≤ i) ∧
      ∀ x ∈ W, ∀ s ∈ Icc a b,
        iteratedDerivWithin i (fun s' ↦ f s' (x + α s')) (Icc a b) s =
          (L.map fun T ↦ (T.2.2.map fun cl ↦ (iteratedDerivWithin cl.2 α (Icc a b) s) cl.1).prod *
            iteratedDerivWithin T.1 (fun u ↦ iteratedPartialDeriv T.2.1 (f u) (x + α s))
              (Icc a b) s).sum := by
  intro i
  obtain ⟨L, hlen, hspec, heq⟩ := rowTransportW_ring_s_for_3_aux_reprW hab V W hV f hf α hα hWV i
  exact ⟨L, hlen, fun T hT ↦ ⟨(hspec T hT).1, (hspec T hT).2.1, (hspec T hT).2.2.1⟩, heq⟩

/-- Row transport on a subset with the triangular sum of row bounds and explicit constant
`(j + 3)^j`. -/
theorem timeReg_bgTimeData_ring_s_for_3_aux_rowTransportOnTriE (j kTop : ℕ) :
    ∀ {a b : ℝ}, a < b → ∀ (f : ℝ → R2 → ℝ) (α : ℝ → R2) (V W : Set R2), IsOpen V → IsOpen W →
    (∀ s ∈ Icc a b, ∀ x ∈ W, x + α s ∈ V) →
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ V) → ContDiffOn ℝ ∞ α (Icc a b) →
    ∀ (A : ℕ → ℕ → ℝ), (∀ p k, 0 ≤ A p k) →
    (∀ p ≤ j, ∀ k ≤ kTop + j, ∀ t ∈ Icc a b,
      Analysis.cnormOn V k (fun x ↦ iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) t) ≤
        ENNReal.ofReal (A p k)) →
    ∀ (Na : ℝ), 0 ≤ Na → (∀ l, 1 ≤ l → l ≤ j →
      ∀ t ∈ Icc a b, ‖iteratedDerivWithin l α (Icc a b) t‖ ≤ Na) →
    ∀ i ≤ j, ∀ k ≤ kTop, ∀ t ∈ Icc a b,
      Analysis.cnormOn W k (fun x ↦ iteratedDerivWithin i (fun s ↦ f s (x + α s)) (Icc a b) t) ≤
        ENNReal.ofReal (((j : ℝ) + 3) ^ j * (∑ p ∈ Finset.range (i + 1),
          ∑ q ∈ Finset.range (i + 1 - p), A p (k + q)) * (1 + Na) ^ i) := by
  intro a b hab f α V W hV hW hWV hf hα A hA0 hrows Na hNa hαrows i hi k hk t ht
  obtain ⟨L, hLlen, hLspec, hLeq⟩ := rowTransportOn_ring_s_for_3_aux_repr hab V W hV f hf α hα hWV i
  set S : ℝ := ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (i + 1 - p), A p (k + q) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hA0 _ _
  have hNa1 : 1 ≤ 1 + Na := by linarith
  apply BoussinesqBlowup.Analysis.cnormOn_le_of_forall
  intro w' hw' x hx
  have hxt : x + α t ∈ V := hWV t ht x hx
  have hgerm : (fun x ↦ iteratedDerivWithin i (fun s ↦ f s (x + α s)) (Icc a b) t) =ᶠ[𝓝 x]
      fun x ↦
        (L.map fun T ↦ (T.2.2.map fun cl ↦ (iteratedDerivWithin cl.2 α (Icc a b) t) cl.1).prod *
        iteratedDerivWithin T.1 (fun u ↦ iteratedPartialDeriv T.2.1 (f u) (x + α t))
          (Icc a b) t).sum :=
    Filter.eventually_of_mem (hW.mem_nhds hx) fun x' hx' ↦ hLeq x' hx' t ht
  rw [(Filter.EventuallyEq.iteratedPartialDeriv hgerm w').eq_of_nhds]
  have hGsm : ∀ T : ℕ × List (Fin 2) × List (Fin 2 × ℕ),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        iteratedDerivWithin T.1 (fun u ↦ iteratedPartialDeriv T.2.1 (f u) z.2) (Icc a b) z.1)
        (Icc a b ×ˢ V) :=
    fun T ↦ rowTransportOn_ring_s_for_3_aux_dtp hab V hV T.1 _
      (rowTransportOn_ring_s_for_3_aux_pdw V hV T.2.1 f hf)
  have hcutT : ∀ T : ℕ × List (Fin 2) × List (Fin 2 × ℕ), ∃ χ : R2 → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ᶠ y in 𝓝 (x + α t), χ y = 1) ∧
      Layer.EnvSmooth (Icc a b) (fun s y ↦
        χ y * iteratedDerivWithin T.1 (fun u ↦ iteratedPartialDeriv T.2.1 (f u) y) (Icc a b) s) :=
    fun T ↦ rowTransportOn_ring_s_for_3_aux_cut V hV (x + α t) hxt _ (hGsm T)
  choose χ _ hχ1 hχE using hcutT
  have hFsm : ∀ T ∈ L, ContDiff ℝ ∞ (fun y ↦
      (fun y' ↦ χ T y' * iteratedDerivWithin T.1 (fun u ↦
        iteratedPartialDeriv T.2.1 (f u) y') (Icc a b) t) (y + α t)) := by
    intro T _
    exact (timeRows_recip_aux_slice hab _ (hχE T) t ht).comp (contDiff_id.add contDiff_const)
  have hFeq : ∀ T, (fun y ↦
      (fun y' ↦ χ T y' * iteratedDerivWithin T.1 (fun u ↦
        iteratedPartialDeriv T.2.1 (f u) y') (Icc a b) t) (y + α t)) =ᶠ[𝓝 x]
      fun y ↦ iteratedDerivWithin T.1 (fun u ↦ iteratedPartialDeriv T.2.1 (f u) (y + α t))
        (Icc a b) t := by
    intro T
    have hc : ContinuousAt (fun y : R2 ↦ y + α t) x :=
      (continuous_id.add continuous_const).continuousAt
    have := hc.preimage_mem_nhds (hχ1 T)
    exact Filter.mem_of_superset this fun y hy ↦ by grind
  have hsumeq :
      (fun x' ↦
        (L.map fun T ↦ (T.2.2.map fun cl ↦ (iteratedDerivWithin cl.2 α (Icc a b) t) cl.1).prod *
        iteratedDerivWithin T.1 (fun u ↦ iteratedPartialDeriv T.2.1 (f u) (x' + α t)) (Icc a b)
          t).sum) =ᶠ[𝓝 x]
      fun x' ↦
        (L.map fun T ↦ (T.2.2.map fun cl ↦ (iteratedDerivWithin cl.2 α (Icc a b) t) cl.1).prod *
        (fun y ↦
          (fun y' ↦ χ T y' * iteratedDerivWithin T.1 (fun u ↦
            iteratedPartialDeriv T.2.1 (f u) y') (Icc a b) t) (y + α t)) x').sum := by
    have hall : ∀ᶠ x' in 𝓝 x, ∀ T ∈ L,
        (fun y' ↦ χ T y' * iteratedDerivWithin T.1 (fun u ↦
          iteratedPartialDeriv T.2.1 (f u) y') (Icc a b) t) (x' + α t) =
        iteratedDerivWithin T.1 (fun u ↦ iteratedPartialDeriv T.2.1 (f u) (x' + α t))
          (Icc a b) t := by
      have : ∀ T ∈ L, ∀ᶠ x' in 𝓝 x,
          (fun y' ↦ χ T y' * iteratedDerivWithin T.1 (fun u ↦
            iteratedPartialDeriv T.2.1 (f u) y') (Icc a b) t) (x' + α t) =
          iteratedDerivWithin T.1 (fun u ↦ iteratedPartialDeriv T.2.1 (f u) (x' + α t)) (Icc a b)
            t := fun T _ ↦ hFeq T
      exact (Filter.eventually_all_finite (L.finite_toSet)).2 (fun T hT ↦ this T hT) |>.mono
          fun x' h T hT ↦ h T hT
    refine hall.mono fun x' h ↦ ?_
    exact congrArg List.sum (List.map_congr_left fun T hT ↦ by rw [h T hT])
  rw [(Filter.EventuallyEq.iteratedPartialDeriv hsumeq w').eq_of_nhds]
  obtain ⟨-, hpart⟩ := rowTransport_ring_s_for_3_aux_listPartial
    (fun T : ℕ × List (Fin 2) × List (Fin 2 × ℕ) ↦
      (T.2.2.map fun cl ↦ (iteratedDerivWithin cl.2 α (Icc a b) t) cl.1).prod)
    (fun T y ↦
      (fun y' ↦ χ T y' * iteratedDerivWithin T.1 (fun u ↦
        iteratedPartialDeriv T.2.1 (f u) y') (Icc a b) t) (y + α t)) w' L hFsm
  rw [hpart x]
  have hterm : ∀ T ∈ L, |(T.2.2.map fun cl ↦ (iteratedDerivWithin cl.2 α (Icc a b) t) cl.1).prod *
      iteratedPartialDeriv w' (fun y ↦
        (fun y' ↦ χ T y' * iteratedDerivWithin T.1 (fun u ↦
          iteratedPartialDeriv T.2.1 (f u) y') (Icc a b) t) (y + α t)) x|
      ≤ (1 + Na) ^ i * S := by
    intro T hT
    obtain ⟨hpw, hMlen, hcl⟩ := hLspec T hT
    have hm : |(T.2.2.map fun cl ↦ (iteratedDerivWithin cl.2 α (Icc a b) t) cl.1).prod| ≤
        (1 + Na) ^ i := by
      have h1 := rowTransport_ring_s_for_3_aux_monoBound α j Na hNa hαrows t ht T.2.2
        (fun cl h ↦ ⟨(hcl cl h).1, (hcl cl h).2.trans hi⟩)
      refine h1.trans ?_
      calc Na ^ T.2.2.length ≤ (1 + Na) ^ T.2.2.length := pow_le_pow_left₀ hNa (by linarith) _
        _ ≤ (1 + Na) ^ i := pow_le_pow_right₀ hNa1 hMlen
    have hd : |iteratedPartialDeriv w' (fun y ↦
        (fun y' ↦ χ T y' * iteratedDerivWithin T.1 (fun u ↦
          iteratedPartialDeriv T.2.1 (f u) y') (Icc a b) t) (y + α t)) x| ≤ S := by
      rw [(Filter.EventuallyEq.iteratedPartialDeriv (hFeq T) w').eq_of_nhds]
      have htr := SobolevSpace.Approximation.UpToBoundary.iteratedPartialDeriv_comp_add w'
        (fun y ↦ iteratedDerivWithin T.1 (fun u ↦
          iteratedPartialDeriv T.2.1 (f u) y) (Icc a b) t) (α t) x
      rw [htr]
      have hcommw :
          (fun y ↦ iteratedDerivWithin T.1 (fun u ↦
            iteratedPartialDeriv T.2.1 (f u) y) (Icc a b) t) =ᶠ[𝓝 (x + α t)]
          iteratedPartialDeriv T.2.1 (fun y' ↦
            iteratedDerivWithin T.1 (fun u ↦ f u y') (Icc a b) t) :=
        Filter.eventually_of_mem (hV.mem_nhds hxt) fun y hy ↦
          rowTransportOn_ring_s_for_3_aux_commw hab V hV T.1 t ht T.2.1 f hf y hy
      rw [(Filter.EventuallyEq.iteratedPartialDeriv hcommw w').eq_of_nhds,
          ← congrFun (Analysis.iterPartial_append w' T.2.1 _) (x + α t)]
      have hk' : (w' ++ T.2.1).length ≤ k + T.2.1.length := by simp; omega
      have hrow := hrows T.1 (by omega) (k + T.2.1.length) (by omega) t ht
      refine (BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn (hA0 _ _) hrow
          (w' ++ T.2.1) hk' (x + α t) hxt).trans ?_
      rw [hS]
      have h1 : A T.1 (k + T.2.1.length) ≤ ∑ q ∈ Finset.range (i + 1 - T.1), A T.1 (k + q) :=
        Finset.single_le_sum (f := fun q ↦ A T.1 (k + q)) (fun q _ ↦ hA0 _ _)
          (Finset.mem_range.2 (by omega))
      exact h1.trans (Finset.single_le_sum (f := fun p ↦
          ∑ q ∈ Finset.range (i + 1 - p), A p (k + q))
        (fun p _ ↦ Finset.sum_nonneg fun q _ ↦ hA0 _ _) (Finset.mem_range.2 (by omega)))
    rw [abs_mul]
    exact mul_le_mul hm hd (abs_nonneg _) (by positivity)
  refine (CurlInversion.abs_list_sum_le_length_mul _ _ L hterm).trans ?_
  have hlen : (L.length : ℝ) ≤ ((j : ℝ) + 3) ^ j := by
    have h1 : (L.length : ℝ) ≤ ((i + 3) ^ i : ℕ) := by exact_mod_cast hLlen
    refine h1.trans ?_
    have h2 : ((i + 3) ^ i : ℕ) ≤ (j + 3) ^ j :=
      (Nat.pow_le_pow_left (by omega) i).trans (Nat.pow_le_pow_right (by omega) hi)
    exact_mod_cast h2
  have := mul_le_mul_of_nonneg_right hlen (show 0 ≤ (1 + Na) ^ i * S by positivity)
  calc (L.length : ℝ) * ((1 + Na) ^ i * S) ≤ ((j : ℝ) + 3) ^ j * ((1 + Na) ^ i * S) := this
    _ = ((j : ℝ) + 3) ^ j * S * (1 + Na) ^ i := by ring

/-- Row transport on a subset `W`, as `rowTransport_ring`. -/
theorem rowTransportOn_ring (j kTop : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {a b : ℝ}, a < b → ∀ (f : ℝ → R2 → ℝ) (α : ℝ → R2) (V W : Set R2), IsOpen V → IsOpen W →
    (∀ s ∈ Icc a b, ∀ x ∈ W, x + α s ∈ V) →
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ V) → ContDiffOn ℝ ∞ α (Icc a b) →
    ∀ (A : ℕ → ℕ → ℝ), (∀ p k, 0 ≤ A p k) →
    (∀ p ≤ j, ∀ k ≤ kTop + j, ∀ t ∈ Icc a b,
      Analysis.cnormOn V k (fun x ↦ iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) t) ≤
        ENNReal.ofReal (A p k)) →
    ∀ (Na : ℝ), 0 ≤ Na → (∀ l, 1 ≤ l → l ≤ j →
      ∀ t ∈ Icc a b, ‖iteratedDerivWithin l α (Icc a b) t‖ ≤ Na) →
    ∀ i ≤ j, ∀ k ≤ kTop, ∀ t ∈ Icc a b,
      Analysis.cnormOn W k (fun x ↦ iteratedDerivWithin i (fun s ↦ f s (x + α s)) (Icc a b) t) ≤
        ENNReal.ofReal (C * (∑ p ∈ Finset.range (i + 1),
          ∑ q ∈ Finset.range (i + 1), A p (k + q)) * (1 + Na) ^ i) := by
  refine ⟨((j : ℝ) + 3) ^ j, by positivity, ?_⟩
  intro a b hab f α V W hV hW hWV hf hα A hA0 hrows Na hNa hαrows i hi k hk t ht
  refine (timeReg_bgTimeData_ring_s_for_3_aux_rowTransportOnTriE j kTop hab f α V W hV hW hWV hf hα
      A hA0 hrows Na hNa
    hαrows i hi k hk t ht).trans (ENNReal.ofReal_le_ofReal ?_)
  have hS : ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (i + 1 - p), A p (k + q) ≤
      ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (i + 1), A p (k + q) :=
    Finset.sum_le_sum fun p _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (Nat.sub_le _ _))
      fun q _ _ ↦ hA0 _ _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS (by positivity)) (by positivity)

/-- Weighted bound on a monomial in derivatives of `α`. -/
theorem rowTransportW_ring_s_for_3_aux_monoBoundW {a b : ℝ} (α : ℝ → R2) (j : ℕ) (Y : ℝ)
    (hY : 0 ≤ Y) (W : ℕ → ℝ) (hW0 : ∀ n, 0 < W n)
    (hαrows : ∀ l, 1 ≤ l → l ≤ j → ∀ t ∈ Icc a b, ‖iteratedDerivWithin l α (Icc a b) t‖ ≤ Y * W l)
    (s : ℝ) (hs : s ∈ Icc a b) :
    ∀ M : List (Fin 2 × ℕ), (∀ cl ∈ M, 1 ≤ cl.2 ∧ cl.2 ≤ j) →
      |(M.map fun cl ↦ (iteratedDerivWithin cl.2 α (Icc a b) s) cl.1).prod| ≤
          Y ^ M.length * (M.map fun cl ↦ W cl.2).prod := by
  have hcomp : ∀ (c : Fin 2) (l : ℕ), 1 ≤ l → l ≤ j →
      |(iteratedDerivWithin l α (Icc a b) s) c| ≤ Y * W l := by
    intro c l hl1 hlj
    have h1 : |(iteratedDerivWithin l α (Icc a b) s) c| ≤
        ‖iteratedDerivWithin l α (Icc a b) s‖ := by
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ c
    exact h1.trans (hαrows l hl1 hlj s hs)
  intro M hM
  induction M with
  | nil => simp
  | cons cl M ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, abs_mul, pow_succ]
    have h1 := hcomp cl.1 cl.2 (hM cl (by simp)).1 (hM cl (by simp)).2
    have h2 := ih (fun cl' hcl' ↦ hM cl' (by simp [hcl']))
    have hW : 0 ≤ W cl.2 := (hW0 _).le
    calc |(iteratedDerivWithin cl.2 α (Icc a b) s) cl.1| * |(M.map fun cl ↦
          (iteratedDerivWithin cl.2 α (Icc a b) s) cl.1).prod|
        ≤ (Y * W cl.2) * (Y ^ M.length * (M.map fun cl ↦ W cl.2).prod) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = Y ^ M.length * Y * (W cl.2 * (M.map fun cl ↦ W cl.2).prod) := by ring

/-- Submultiplicativity of the weights along a monomial. -/
private theorem rowTransportW_ring_s_for_3_aux_prodW {Kw : ℝ} {W : ℕ → ℝ}
    (hW : Kit.Weight.SubMult Kw W) :
    ∀ (M : List (Fin 2 × ℕ)) (p : ℕ), (M.map fun cl ↦ W cl.2).prod * W p ≤
      Kw ^ M.length * W (p + (M.map fun cl ↦ cl.2).sum) := by
  intro M
  induction M with
  | nil => intro p; simp
  | cons cl M ih =>
    intro p
    simp only [List.map_cons, List.prod_cons, List.sum_cons, List.length_cons, pow_succ]
    have hK : 0 ≤ Kw := hW.K_pos.le
    have h1 := ih p
    have hWl : 0 ≤ W cl.2 := (hW.pos _).le
    calc W cl.2 * (M.map fun cl ↦ W cl.2).prod * W p =
          W cl.2 * ((M.map fun cl ↦ W cl.2).prod * W p) := by ring
      _ ≤ W cl.2 * (Kw ^ M.length * W (p + (M.map fun cl ↦ cl.2).sum)) :=
        mul_le_mul_of_nonneg_left h1 hWl
      _ = Kw ^ M.length * (W cl.2 * W (p + (M.map fun cl ↦ cl.2).sum)) := by ring
      _ ≤ Kw ^ M.length * (Kw * W (cl.2 + (p + (M.map fun cl ↦ cl.2).sum))) :=
          mul_le_mul_of_nonneg_left (hW.mul_le _ _) (pow_nonneg hK _)
      _ = Kw ^ M.length * Kw * W (p + (cl.2 + (M.map fun cl ↦ cl.2).sum)) := by ring_nf

/-- Weighted row transport: bounds with weights `Wt i` on the derivatives of `α` give weighted `C^k`
bounds on `dⁱ/dsⁱ f(s, x + α(s))`. -/
theorem rowTransportW_ring (j kTop : ℕ) :
    ∀ {a b : ℝ}, a < b → ∀ (f : ℝ → R2 → ℝ) (α : ℝ → R2) (V W : Set R2), IsOpen V → IsOpen W →
    (∀ s ∈ Icc a b, ∀ x ∈ W, x + α s ∈ V) →
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ V) → ContDiffOn ℝ ∞ α (Icc a b) →
    ∀ (Kw : ℝ) (Wt : ℕ → ℝ), Kit.Weight.SubMult Kw Wt →
    ∀ (A : ℕ → ℕ → ℝ), (∀ p k, 0 ≤ A p k) →
    (∀ p ≤ j, ∀ k ≤ kTop + j, ∀ t ∈ Icc a b,
      Analysis.cnormOn V k (fun x ↦ iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) t) ≤
        ENNReal.ofReal (A p k * Wt p)) →
    ∀ (Y : ℝ), 0 ≤ Y → (∀ l, 1 ≤ l → l ≤ j →
      ∀ t ∈ Icc a b, ‖iteratedDerivWithin l α (Icc a b) t‖ ≤ Y * Wt l) →
    ∀ i ≤ j, ∀ k ≤ kTop, ∀ t ∈ Icc a b,
      Analysis.cnormOn W k (fun x ↦ iteratedDerivWithin i (fun s ↦ f s (x + α s)) (Icc a b) t) ≤
        ENNReal.ofReal (((j : ℝ) + 3) ^ j * (A i k + ∑ p ∈ Finset.range i,
          ∑ q ∈ Finset.Icc 1 (i - p), A p (k + q) * Y ^ q) *
          (max 1 Y) ^ i * (max 1 Kw) ^ i * Wt i) := by
  intro a b hab f α V W hV hW hWV hf hα Kw Wt hSM A hA0 hrows Y hY hαrows i hi k hk t ht
  obtain ⟨L, hLlen, hLspec, hLeq⟩ := rowTransportW_ring_s_for_3_aux_reprW hab V W hV f hf α hα hWV i
  have hW0 : ∀ n, 0 < Wt n := hSM.pos
  have hKw0 : 0 ≤ Kw := hSM.K_pos.le
  set S : ℝ := A i k + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p), A p (k + q) * Y ^ q with hS
  have hS0 : 0 ≤ S :=
    add_nonneg (hA0 _ _) (Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦
      mul_nonneg (hA0 _ _) (pow_nonneg hY _))
  have hY1 : 1 ≤ max 1 Y := le_max_left _ _
  have hK1 : 1 ≤ max 1 Kw := le_max_left _ _
  apply BoussinesqBlowup.Analysis.cnormOn_le_of_forall
  intro w' hw' x hx
  have hxt : x + α t ∈ V := hWV t ht x hx
  have hgerm : (fun x ↦ iteratedDerivWithin i (fun s ↦ f s (x + α s)) (Icc a b) t) =ᶠ[𝓝 x]
      fun x ↦
        (L.map fun T ↦ (T.2.2.map fun cl ↦ (iteratedDerivWithin cl.2 α (Icc a b) t) cl.1).prod *
        iteratedDerivWithin T.1 (fun u ↦ iteratedPartialDeriv T.2.1 (f u) (x + α t))
          (Icc a b) t).sum :=
    Filter.eventually_of_mem (hW.mem_nhds hx) fun x' hx' ↦ hLeq x' hx' t ht
  rw [(Filter.EventuallyEq.iteratedPartialDeriv hgerm w').eq_of_nhds]
  have hGsm : ∀ T : ℕ × List (Fin 2) × List (Fin 2 × ℕ),
      ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦
        iteratedDerivWithin T.1 (fun u ↦ iteratedPartialDeriv T.2.1 (f u) z.2) (Icc a b) z.1)
        (Icc a b ×ˢ V) :=
    fun T ↦ rowTransportOn_ring_s_for_3_aux_dtp hab V hV T.1 _
      (rowTransportOn_ring_s_for_3_aux_pdw V hV T.2.1 f hf)
  have hcutT : ∀ T : ℕ × List (Fin 2) × List (Fin 2 × ℕ), ∃ χ : R2 → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ᶠ y in 𝓝 (x + α t), χ y = 1) ∧
      Layer.EnvSmooth (Icc a b) (fun s y ↦
        χ y * iteratedDerivWithin T.1 (fun u ↦ iteratedPartialDeriv T.2.1 (f u) y) (Icc a b) s) :=
    fun T ↦ rowTransportOn_ring_s_for_3_aux_cut V hV (x + α t) hxt _ (hGsm T)
  choose χ _ hχ1 hχE using hcutT
  have hFsm : ∀ T ∈ L, ContDiff ℝ ∞ (fun y ↦
      (fun y' ↦ χ T y' * iteratedDerivWithin T.1 (fun u ↦
        iteratedPartialDeriv T.2.1 (f u) y') (Icc a b) t) (y + α t)) := by
    intro T _
    exact (timeRows_recip_aux_slice hab _ (hχE T) t ht).comp (contDiff_id.add contDiff_const)
  have hFeq : ∀ T, (fun y ↦
      (fun y' ↦ χ T y' * iteratedDerivWithin T.1 (fun u ↦
        iteratedPartialDeriv T.2.1 (f u) y') (Icc a b) t) (y + α t)) =ᶠ[𝓝 x]
      fun y ↦ iteratedDerivWithin T.1 (fun u ↦ iteratedPartialDeriv T.2.1 (f u) (y + α t))
        (Icc a b) t := by
    intro T
    have hc : ContinuousAt (fun y : R2 ↦ y + α t) x :=
      (continuous_id.add continuous_const).continuousAt
    have := hc.preimage_mem_nhds (hχ1 T)
    exact Filter.mem_of_superset this fun y hy ↦ by grind
  have hsumeq :
      (fun x' ↦
        (L.map fun T ↦ (T.2.2.map fun cl ↦ (iteratedDerivWithin cl.2 α (Icc a b) t) cl.1).prod *
        iteratedDerivWithin T.1 (fun u ↦ iteratedPartialDeriv T.2.1 (f u) (x' + α t)) (Icc a b)
          t).sum) =ᶠ[𝓝 x]
      fun x' ↦
        (L.map fun T ↦ (T.2.2.map fun cl ↦ (iteratedDerivWithin cl.2 α (Icc a b) t) cl.1).prod *
        (fun y ↦
          (fun y' ↦ χ T y' * iteratedDerivWithin T.1 (fun u ↦
            iteratedPartialDeriv T.2.1 (f u) y') (Icc a b) t) (y + α t)) x').sum := by
    have hall : ∀ᶠ x' in 𝓝 x, ∀ T ∈ L,
        (fun y' ↦ χ T y' * iteratedDerivWithin T.1 (fun u ↦
          iteratedPartialDeriv T.2.1 (f u) y') (Icc a b) t) (x' + α t) =
        iteratedDerivWithin T.1 (fun u ↦ iteratedPartialDeriv T.2.1 (f u) (x' + α t))
          (Icc a b) t := by
      have : ∀ T ∈ L, ∀ᶠ x' in 𝓝 x,
          (fun y' ↦ χ T y' * iteratedDerivWithin T.1 (fun u ↦
            iteratedPartialDeriv T.2.1 (f u) y') (Icc a b) t) (x' + α t) =
          iteratedDerivWithin T.1 (fun u ↦ iteratedPartialDeriv T.2.1 (f u) (x' + α t)) (Icc a b)
            t := fun T _ ↦ hFeq T
      exact (Filter.eventually_all_finite (L.finite_toSet)).2 (fun T hT ↦ this T hT) |>.mono
          fun x' h T hT ↦ h T hT
    refine hall.mono fun x' h ↦ ?_
    exact congrArg List.sum (List.map_congr_left fun T hT ↦ by rw [h T hT])
  rw [(Filter.EventuallyEq.iteratedPartialDeriv hsumeq w').eq_of_nhds]
  obtain ⟨-, hpart⟩ := rowTransport_ring_s_for_3_aux_listPartial
    (fun T : ℕ × List (Fin 2) × List (Fin 2 × ℕ) ↦
      (T.2.2.map fun cl ↦ (iteratedDerivWithin cl.2 α (Icc a b) t) cl.1).prod)
    (fun T y ↦
      (fun y' ↦ χ T y' * iteratedDerivWithin T.1 (fun u ↦
        iteratedPartialDeriv T.2.1 (f u) y') (Icc a b) t) (y + α t)) w' L hFsm
  rw [hpart x]
  have hterm : ∀ T ∈ L, |(T.2.2.map fun cl ↦ (iteratedDerivWithin cl.2 α (Icc a b) t) cl.1).prod *
      iteratedPartialDeriv w' (fun y ↦
        (fun y' ↦ χ T y' * iteratedDerivWithin T.1 (fun u ↦
          iteratedPartialDeriv T.2.1 (f u) y') (Icc a b) t) (y + α t)) x|
      ≤ (max 1 Y) ^ i * (max 1 Kw) ^ i * Wt i * S := by
    intro T hT
    obtain ⟨hpw, hMlen, hcl, hsumI, hwM⟩ := hLspec T hT
    have hm := rowTransportW_ring_s_for_3_aux_monoBoundW α j Y hY Wt hW0 hαrows t ht T.2.2
        (fun cl h ↦ ⟨(hcl cl h).1, (hcl cl h).2.trans hi⟩)
    have hPnn : 0 ≤ (T.2.2.map fun cl ↦ Wt cl.2).prod := List.prod_nonneg (fun x hx ↦ by grind)
    have hd : |iteratedPartialDeriv w' (fun y ↦
        (fun y' ↦ χ T y' * iteratedDerivWithin T.1 (fun u ↦
          iteratedPartialDeriv T.2.1 (f u) y') (Icc a b) t) (y + α t)) x|
        ≤ A T.1 (k + T.2.1.length) * Wt T.1 := by
      rw [(Filter.EventuallyEq.iteratedPartialDeriv (hFeq T) w').eq_of_nhds]
      have htr := SobolevSpace.Approximation.UpToBoundary.iteratedPartialDeriv_comp_add w'
        (fun y ↦ iteratedDerivWithin T.1 (fun u ↦
          iteratedPartialDeriv T.2.1 (f u) y) (Icc a b) t) (α t) x
      rw [htr]
      have hcommw :
          (fun y ↦ iteratedDerivWithin T.1 (fun u ↦
            iteratedPartialDeriv T.2.1 (f u) y) (Icc a b) t) =ᶠ[𝓝 (x + α t)]
          iteratedPartialDeriv T.2.1 (fun y' ↦
            iteratedDerivWithin T.1 (fun u ↦ f u y') (Icc a b) t) :=
        Filter.eventually_of_mem (hV.mem_nhds hxt) fun y hy ↦
          rowTransportOn_ring_s_for_3_aux_commw hab V hV T.1 t ht T.2.1 f hf y hy
      rw [(Filter.EventuallyEq.iteratedPartialDeriv hcommw w').eq_of_nhds,
          ← congrFun (Analysis.iterPartial_append w' T.2.1 _) (x + α t)]
      have hk' : (w' ++ T.2.1).length ≤ k + T.2.1.length := by simp; omega
      have hrow := hrows T.1 (by omega) (k + T.2.1.length) (by omega) t ht
      exact BoussinesqBlowup.Evolution.abs_iterPartial_le_of_cnormOn
          (mul_nonneg (hA0 _ _) (hW0 _).le) hrow
          (w' ++ T.2.1) hk' (x + α t) hxt
    have hAS : A T.1 (k + T.2.1.length) * Y ^ T.2.1.length ≤ S := by
      rw [hS]
      have hnn : 0 ≤ ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p), A p (k + q) * Y ^ q :=
        Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦
          mul_nonneg (hA0 _ _) (pow_nonneg hY _)
      rcases Nat.lt_or_ge T.1 i with hlt | hge
      · have hq1 : 1 ≤ T.2.1.length := by grind
        have hqi : T.2.1.length ≤ i - T.1 := by omega
        have h1 : A T.1 (k + T.2.1.length) * Y ^ T.2.1.length ≤ ∑ q ∈ Finset.Icc 1 (i - T.1),
            A T.1 (k + q) * Y ^ q :=
          Finset.single_le_sum (f := fun q ↦ A T.1 (k + q) * Y ^ q) (fun q _ ↦
            mul_nonneg (hA0 _ _) (pow_nonneg hY _))
            (Finset.mem_Icc.2 ⟨hq1, hqi⟩)
        have h2 : ∑ q ∈ Finset.Icc 1 (i - T.1), A T.1 (k + q) * Y ^ q ≤
            ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p), A p (k + q) * Y ^ q :=
          Finset.single_le_sum (f := fun p ↦ ∑ q ∈ Finset.Icc 1 (i - p), A p (k + q) * Y ^ q)
            (fun p _ ↦ Finset.sum_nonneg fun q _ ↦ mul_nonneg (hA0 _ _) (pow_nonneg hY _))
              (Finset.mem_range.2 hlt)
        linarith [hA0 i k]
      · have hpi : T.1 = i := le_antisymm (by omega) hge
        have hw0 : T.2.1.length = 0 := by omega
        rw [hpi, hw0, pow_zero, mul_one, add_zero]
        linarith
    have hYsplit : Y ^ T.2.2.length ≤ (max 1 Y) ^ i * Y ^ T.2.1.length := by
      rw [← hwM]
      exact le_mul_of_one_le_left (pow_nonneg hY _) (one_le_pow₀ hY1)
    have hWabs : (T.2.2.map fun cl ↦ Wt cl.2).prod * Wt T.1 ≤ (max 1 Kw) ^ i * Wt i := by
      have h1 := rowTransportW_ring_s_for_3_aux_prodW hSM T.2.2 T.1
      rw [hsumI] at h1
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (hW0 i).le)
      calc Kw ^ T.2.2.length ≤ (max 1 Kw) ^ T.2.2.length := pow_le_pow_left₀ hKw0
            (le_max_right _ _) _
        _ ≤ (max 1 Kw) ^ i := pow_le_pow_right₀ hK1 hMlen
    rw [abs_mul]
    calc |(T.2.2.map fun cl ↦ (iteratedDerivWithin cl.2 α (Icc a b) t) cl.1).prod| *
          |iteratedPartialDeriv w' (fun y ↦
              (fun y' ↦ χ T y' * iteratedDerivWithin T.1 (fun u ↦
                iteratedPartialDeriv T.2.1 (f u) y') (Icc a b) t) (y + α t)) x|
        ≤ (Y ^ T.2.2.length * (T.2.2.map fun cl ↦ Wt cl.2).prod) *
              (A T.1 (k + T.2.1.length) * Wt T.1) :=
          mul_le_mul hm hd (abs_nonneg _) (by positivity)
      _ = Y ^ T.2.2.length * A T.1 (k + T.2.1.length) *
          ((T.2.2.map fun cl ↦ Wt cl.2).prod * Wt T.1) := by ring
      _ ≤ ((max 1 Y) ^ i * Y ^ T.2.1.length) * A T.1 (k + T.2.1.length) *
          ((max 1 Kw) ^ i * Wt i) := by
          have hA : 0 ≤ A T.1 (k + T.2.1.length) := hA0 _ _
          exact mul_le_mul (mul_le_mul_of_nonneg_right hYsplit hA) hWabs
              (mul_nonneg hPnn (hW0 _).le)
            (mul_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hY1) _) (pow_nonneg hY _)) hA)
      _ = (max 1 Y) ^ i * (max 1 Kw) ^ i * Wt i *
          (A T.1 (k + T.2.1.length) * Y ^ T.2.1.length) := by ring
      _ ≤ (max 1 Y) ^ i * (max 1 Kw) ^ i * Wt i * S :=
          mul_le_mul_of_nonneg_left hAS (by have := (hW0 i).le; positivity)
  refine (CurlInversion.abs_list_sum_le_length_mul _ _ L hterm).trans ?_
  have hlen : (L.length : ℝ) ≤ ((j : ℝ) + 3) ^ j := by
    have h1 : (L.length : ℝ) ≤ ((i + 3) ^ i : ℕ) := by exact_mod_cast hLlen
    refine h1.trans ?_
    have h2 : ((i + 3) ^ i : ℕ) ≤ (j + 3) ^ j :=
      (Nat.pow_le_pow_left (by omega) i).trans (Nat.pow_le_pow_right (by omega) hi)
    exact_mod_cast h2
  have hpos : 0 ≤ (max 1 Y) ^ i * (max 1 Kw) ^ i * Wt i * S := by have := (hW0 i).le; positivity
  have := mul_le_mul_of_nonneg_right hlen hpos
  calc (L.length : ℝ) * ((max 1 Y) ^ i * (max 1 Kw) ^ i * Wt i * S) ≤
        ((j : ℝ) + 3) ^ j * ((max 1 Y) ^ i * (max 1 Kw) ^ i * Wt i * S) := this
    _ = ((j : ℝ) + 3) ^ j * S * (max 1 Y) ^ i * (max 1 Kw) ^ i * Wt i := by ring

/-- Weighted row transport with the time and space orders split by a factor `Λ`. -/
theorem rowTransportWsplit_ring (j kTop : ℕ) :
    ∀ {a b : ℝ}, a < b → ∀ (f : ℝ → R2 → ℝ) (α : ℝ → R2) (V W : Set R2), IsOpen V → IsOpen W →
    (∀ s ∈ Icc a b, ∀ x ∈ W, x + α s ∈ V) →
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ f z.1 z.2) (Icc a b ×ˢ V) → ContDiffOn ℝ ∞ α (Icc a b) →
    ∀ (A : ℕ → ℕ → ℝ), (∀ p k, 0 ≤ A p k) →
    (∀ p ≤ j, ∀ k ≤ kTop + j, ∀ t ∈ Icc a b,
      Analysis.cnormOn V k (fun x ↦ iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) t) ≤
        ENNReal.ofReal (A p k)) →
    ∀ (Λ : ℝ), 0 < Λ → ∀ (Y : ℝ), 0 ≤ Y →
    (∀ l, 1 ≤ l → l ≤ j → ∀ t ∈ Icc a b, ‖iteratedDerivWithin l α (Icc a b) t‖ ≤ Y * Λ ^ l) →
    ∀ i ≤ j, ∀ k ≤ kTop, ∀ t ∈ Icc a b,
      Analysis.cnormOn W k (fun x ↦ iteratedDerivWithin i (fun s ↦ f s (x + α s)) (Icc a b) t) ≤
        ENNReal.ofReal (((j : ℝ) + 3) ^ j * (A i k + ∑ p ∈ Finset.range i,
          ∑ q ∈ Finset.Icc 1 (i - p), A p (k + q) * Y ^ q * Λ ^ (i - p)) *
          (max 1 Y) ^ i) := by
  intro a b hab f α V W hV hWo hWV hf hα A hA0 hrows Λ hΛ Y hY hαrows i hi k hk t ht
  have hW := @rowTransportW_ring j kTop a b hab f α V W hV hWo hWV hf hα
  have hSM : Kit.Weight.SubMult 1 (fun q ↦ Λ ^ q) :=
    ⟨fun q ↦ pow_pos hΛ q, fun m' n' ↦ by rw [one_mul, pow_add]⟩
  have hA' : ∀ p k, 0 ≤ A p k / Λ ^ p := fun p k ↦ div_nonneg (hA0 p k) (pow_nonneg hΛ.le p)
  have hrows' : ∀ p ≤ j, ∀ k ≤ kTop + j, ∀ t ∈ Icc a b,
      Analysis.cnormOn V k (fun x ↦ iteratedDerivWithin p (fun s ↦ f s x) (Icc a b) t) ≤
        ENNReal.ofReal (A p k / Λ ^ p * Λ ^ p) := by
    intro p hp k hk t ht
    rw [div_mul_cancel₀ _ (pow_ne_zero p hΛ.ne')]
    exact hrows p hp k hk t ht
  have h := hW 1 (fun q ↦ Λ ^ q) hSM (fun p k ↦ A p k / Λ ^ p) hA' hrows' Y hY hαrows i hi k hk t ht
  refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [max_eq_left (le_refl (1 : ℝ)), one_pow, mul_one]
  have hsum : (A i k / Λ ^ i + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
      A p (k + q) / Λ ^ p * Y ^ q) * Λ ^ i =
      A i k + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
        A p (k + q) * Y ^ q * Λ ^ (i - p) := by
    have hΛi : Λ ^ i ≠ 0 := pow_ne_zero i hΛ.ne'
    rw [add_mul, div_mul_cancel₀ _ hΛi, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hpi : p ≤ i := (Finset.mem_range.1 hp).le
    have hΛp : Λ ^ p ≠ 0 := pow_ne_zero p hΛ.ne'
    rw [show Λ ^ i = Λ ^ p * Λ ^ (i - p) by rw [← pow_add, Nat.add_sub_cancel' hpi]]
    field_simp
  calc ((j : ℝ) + 3) ^ j * (A i k / Λ ^ i + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
        A p (k + q) / Λ ^ p * Y ^ q) * (max 1 Y) ^ i * Λ ^ i
      = ((j : ℝ) + 3) ^ j * ((A i k / Λ ^ i + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
        A p (k + q) / Λ ^ p * Y ^ q) * Λ ^ i) * (max 1 Y) ^ i := by ring
    _ = ((j : ℝ) + 3) ^ j * (A i k + ∑ p ∈ Finset.range i, ∑ q ∈ Finset.Icc 1 (i - p),
        A p (k + q) * Y ^ q * Λ ^ (i - p)) * (max 1 Y) ^ i := by
        grind

/-- The thresholds of the ring tower: the frequency threshold `NStar` dominates every planar and
ring threshold used, the gauge constants are ordered, the background swirl is flat at the centre,
centre and nodes are smooth, the amplitude propagators burn in and the layer pieces start flat. -/
structure ThresholdsR (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → R2 → R2)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (bp : Tower.RingBaseParams g)
    (T : Tower.TowerData g κc Pr) : Prop where
  /-- `NStar` dominates the planar threshold `Tower.NStar`. -/
  ndom : ∃ Kexp : ℕ, ∀ β : ℝ, 0 < β → Tower.NStar (Tower.thr4Of Pr Cg Kexp) Cg β ≤ NStar β
  /-- `NStar` dominates the uniform layer threshold. -/
  nuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β
  /-- `NStar` dominates the planar regularity threshold. -/
  nreg : ∀ β : ℝ, 0 < β → SolutionConstruction.NthrReg Pr Cg β ≤ NStar β
  /-- The gauge constant `Cg` is positive. -/
  cg : ∀ β : ℝ, 0 < β → 0 < Cg β
  /-- The rate constant `Cr` is positive. -/
  cr0 : ∀ β : ℝ, 0 < β → 0 < Cr β
  /-- `Cr ≤ Cg` for `β ≤ 1/80`. -/
  crle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β
  /-- `NStar` dominates the ring rate threshold. -/
  rateR : ∀ (β : ℝ) (hβ : 0 < β),
    Layer.NthrRatesRing g K hK Pr β (Cr β) (cr0 β hβ).le χ₀ hχ ≤ NStar β
  /-- `NStar` dominates the ring kinematic threshold. -/
  kinR : ∀ (β : ℝ) (hβ : 0 < β), Layer.NthrKinRing g β (Cr β) (cr0 β hβ).le ≤ NStar β
  /-- `NStar` dominates the threshold of the ring layer cut. -/
  cutR : ∀ β : ℝ, 0 < β →
    Classical.choose (Layer.layer_cut_jointSmooth_ring g K hK Pr β (Cr β) χ₀ hχ) ≤ NStar β
  /-- `NStar` dominates the ring size threshold. -/
  sizeR : ∀ β : ℝ, 0 < β → NthrSizeRing g K hK Pr Cr χ₀ hχ β ≤ NStar β
  /-- `NStar` dominates the ring regularity threshold. -/
  regR : ∀ β : ℝ, 0 < β → NthrRegR g K hK Pr Cr χ₀ hχ β ≤ NStar β
  /-- `NStar` dominates the explicit ring threshold `NStarRing` for the geometry. -/
  nring : ∃ (thr4 : ℝ → ℝ) (Kc : Tower.ThrConsts), (Kc.r₀ = g.r₀ ∧ Kc.R₀ = g.R₀) ∧
    ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Tower.NStarRing thr4 Cg Kc β ≤ NStar β
  /-- The background swirl is flat at the centre at all times. -/
  core : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u)
  /-- The first layer's centre displacement scale `N₁^(-2+2β) P` is at most `ℓ₀ / 4`. -/
  core0 : T.pl.N 1 ^ (-2 + 2 * T.betaL 1) * T.gaugeL Cg 1 ≤ bp.ell0 / 4
  /-- The centre is smooth in time. -/
  xc : ContDiffOn ℝ ∞ T.xc (Ico 0 T.pl.Tstar)
  /-- Each node is smooth after its entry time. -/
  node : ∀ m : ℕ, ContDiffOn ℝ ∞ (T.node m) (Ici (T.pl.tIn m) ∩ Iio T.pl.Tstar)
  /-- During the ramp the conjugated amplitude propagator stays below `e³`, and the ramp time
  `1 / N_(m-1)` is at most `2 / σ`. -/
  burn : ∀ m : ℕ, 1 ≤ m → ∀ s : ℝ, T.pl.t m ≤ s → s < T.pl.Tstar →
    ∀ R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m s), T.IsKinOnRing m s R →
      (∀ t ∈ Icc (T.pl.tIn m) s, t ≤ T.pl.tIn m + (T.pl.N (m - 1))⁻¹ →
        ‖R.Rtil t (T.pl.tIn m)‖ ≤ Real.exp 3) ∧
      (T.pl.N (m - 1))⁻¹ ≤ 2 / (T.nbg m s).sigma κc

  /-- The vorticity pieces of each layer are flat at its entry time to every order. -/
  flat : ∀ k m : ℕ, 1 ≤ m → m ≤ k →
    ∀ (R : Layer.NodeRecipeKin κc (T.pl.P m).M (T.nbg m (T.pl.t (k + 1)))),
    T.IsKinOnRing m (T.pl.t (k + 1)) R →
      (∀ n' m' : ℕ, ∃ C : ℝ, ∀ t ∈ Icc (T.nbg m (T.pl.t (k + 1))).tIn (T.nbg m (T.pl.t (k + 1))).τ,
        Analysis.cnorm m' (fun x ↦ Layer.gamLayer Pr (T.pl.P m) R (T.pl.N (m - 1)) t x) ≤
          ENNReal.ofReal (C * (t - (T.nbg m (T.pl.t (k + 1))).tIn) ^ n')) ∧
      (∀ n' m' : ℕ, ∃ C : ℝ, ∀ t ∈ Icc (T.nbg m (T.pl.t (k + 1))).tIn (T.nbg m (T.pl.t (k + 1))).τ,
        Analysis.cnorm m' (fun x ↦ Layer.omegaPiecesR Pr (T.pl.P m) R (T.pl.N (m - 1)) t x) ≤
          ENNReal.ofReal (C * (t - (T.nbg m (T.pl.t (k + 1))).tIn) ^ n'))

end SolutionConstruction
end Ring
end EulerBlowup
