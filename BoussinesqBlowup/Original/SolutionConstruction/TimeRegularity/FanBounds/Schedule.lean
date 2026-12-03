/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.SolutionConstruction.BaseTimeRows
import CAS.CEGA
import BoussinesqBlowup.Kit.SmoothODE
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Rat.Cast.OfScientific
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
# The fan bounds and the schedule facts

Defines the site gradients `siteG` and `siteD` of a layer, its time rows `LayerTimeRows`, the fan
bounds `FanBounds`, bounds on the time derivatives of the tilts, shears and amplitudes of the
layers in terms of the tilt sizes and slow rates of the stages, and the conditions `FanSched` on
the schedule that they need. `fan_sched` proves that every tower with the shared specification
satisfies `FanSched`, through geometric ladders of the tilts and slow rates and the
submultiplicativity and monotonicity of the fan sums `Ufan`. The last lemmas show that the base
fields and each switched-on layer are jointly smooth in time and space before `Tstar`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace SolutionConstruction

open Layer Tower

variable {κ : ℝ} {Pr : Profiles}

namespace Reg

variable (T : TowerData κ Pr)

/-- The site temperature gradient of layer `m`, the gradient of its temperature at the origin. -/
@[expose] def siteG (m : ℕ) (τ : ℝ) : R2 := siteGrad (T.θL m τ)

/-- The site velocity gradient of layer `m`, the derivative of its velocity at the origin. -/
@[expose] def siteD (m : ℕ) (τ : ℝ) : R2 →L[ℝ] R2 := fderiv ℝ (T.uL m τ) 0

/-- The time rate constants of the layer estimate `nthrRates_spec` for layer `m`. -/
@[expose] def Cf (Cg : ℝ → ℝ) (m : ℕ) : ℕ → ℝ :=
  Classical.choose (Layer.nthrRates_spec Pr (T.P m).β (Cg (T.P m).β))

end Reg

open Reg

/-- The time rows of layer `m` up to order `j`: `C^k` bounds on the time derivatives of its
temperature and vorticity with a rate `L` per time derivative, crude bounds on the derivatives of
its site gradients, and after its manoeuvre the structured bounds with rate `Ls` on the deviation of
its site gradients from the plane wave values and on its cross shear. -/
structure LayerTimeRows (Cg : ℝ → ℝ) (T : TowerData κ Pr) (j m : ℕ) (L Ls : ℝ) : Prop where
  /-- Time derivatives of the temperature in `C^k`. -/
  fieldTh : ∀ j' ≤ j, ∀ k : ℕ, ∀ t ∈ Ico 0 T.Tstar, T.tIn m < t →
    Analysis.cnorm k (Designed.dtj j' (fun τ y ↦ if T.tIn m ≤ τ then T.θL m τ y else 0) t) ≤
      ENNReal.ofReal (Cf T Cg m (j' + k) * Real.log (T.N m) ^ Cf T Cg m (j' + k) * L ^ j' *
        (T.P m).thetaPark * T.N m ^ ((j' + k : ℕ) : ℝ))
  /-- Time derivatives of the vorticity in `C^k`. -/
  fieldOm : ∀ j' ≤ j, ∀ k : ℕ, ∀ t ∈ Ico 0 T.Tstar, T.tIn m < t →
    Analysis.cnorm k (Designed.dtj j' (fun τ y ↦ if T.tIn m ≤ τ then T.omL m τ y else 0) t) ≤
      ENNReal.ofReal (Cf T Cg m (j' + k) * Real.log (T.N m) ^ Cf T Cg m (j' + k) * L ^ j' * T.nu m *
        (T.P m).thetaPark * T.N m ^ ((j' + k : ℕ) : ℝ))
  /-- Crude bounds on the derivatives of the site gradients. -/
  siteCrude : ∀ j' ≤ j + 1, ∃ C : ℝ, ∀ t ∈ Ico 0 T.Tstar, T.tIn m < t →
    ‖iteratedDerivWithin j' (Reg.siteG T m) (Ici 0) t‖ ≤ C ∧
    ‖iteratedDerivWithin j' (Reg.siteD T m) (Ici 0) t‖ ≤ C
  /-- The site temperature gradient is `Theta xi` up to `N^(-13β/8) Agrad`, with rate `Ls`. -/
  siteG : j ≤ (T.P m).m0 → ∀ j' ≤ j + 1, ∀ t ∈ Ico 0 T.Tstar, T.manStart (m + 1) ≤ t →
    ‖iteratedDerivWithin j' (fun s ↦ Reg.siteG T m s - T.Theta m s • T.xi m s) (Ici 0) t‖ ≤
      Ls ^ j' * (T.N m ^ (-(13 / 8 * (T.P m).β)) * T.Agrad m t)
  /-- The site velocity gradient is the shear up to `N^(-13β/8) ν |Theta|`, with rate `Ls`. -/
  siteD : j ≤ (T.P m).m0 → ∀ j' ≤ j + 1, ∀ t ∈ Ico 0 T.Tstar, T.manStart (m + 1) ≤ t →
    ‖iteratedDerivWithin j' (fun s ↦
      Reg.siteD T m s - T.Omega m s • Layer.shearCLM (T.xi m s)) (Ici 0) t‖ ≤
      Ls ^ j' * (T.N m ^ (-(13 / 8 * (T.P m).β)) * (T.nu m * |T.Theta m t|))
  /-- The cross shear is at most `N^(-29β/8) ν |Theta|`, with rate `Ls`. -/
  cross : j ≤ (T.P m).m0 → ∀ j' ≤ j + 1, ∀ t ∈ Ico 0 T.Tstar, T.manStart (m + 1) ≤ t →
    |iteratedDerivWithin j'
        (fun s ↦ inner ℝ (‖T.xi m s‖⁻¹ • T.xi m s)
          ((Reg.siteD T m s) (perp (‖T.xi m s‖⁻¹ • T.xi m s)))) (Ici 0) t| ≤
      Ls ^ j' * (T.N m ^ (-(29 / 8 * (T.P m).β)) * (T.nu m * |T.Theta m t|))

/-- The fan bounds of order `n`: on every stage, the time derivatives up to order `n` of the tilts,
shears, log gradient sizes, log wave vector lengths and site gradient errors of every layer are
bounded by constants times the fan sums `Ufan`, together with bounded derivatives of `Strue`, the
lever, the dressing errors, and smoothness on each stage. -/
structure FanBounds (T : TowerData κ Pr) (n : ℕ) : Prop where
  /-- The tilts. -/
  tilt : ∃ C : ℝ, ∀ i ≤ n, ∀ k, 1 ≤ k → ∀ l, l ≤ k →
    ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), t' < T.Tstar →
      |iteratedDerivWithin i (T.tauTilt l) (Ici 0) t'| ≤ C * ∑ m ∈ Finset.Icc l k,
          T.psi0 (m + 1) * T.varpiS m ^ i
  /-- The shears. -/
  shear : ∃ C : ℝ, ∀ i ≤ n, ∀ k, 1 ≤ k → ∀ l, l ≤ k →
    ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), t' < T.Tstar →
      |iteratedDerivWithin i (T.Omega l) (Ici 0) t'| ≤ C * T.sigmaFlat l * T.Ufan l k i
  /-- The log gradient sizes. -/
  logA : ∃ C : ℝ, ∀ i, 1 ≤ i → i ≤ n → ∀ k, 1 ≤ k → ∀ l, l ≤ k →
    ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), t' < T.Tstar →
      |iteratedDerivWithin i (fun x ↦ Real.log (T.Agrad l x)) (Ici 0) t'| ≤ C * T.Ufan l k i
  /-- The log wave vector lengths. -/
  xinorm : ∃ C : ℝ, ∀ i, 1 ≤ i → i ≤ n → ∀ k, 1 ≤ k → ∀ l, 1 ≤ l → l ≤ k →
    ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), t' < T.Tstar →
      |iteratedDerivWithin i (fun x ↦ Real.log ‖T.xiN l x‖) (Ici 0) t'| ≤ C * T.Ufan (l - 1) k i
  /-- The site gradient errors of the older layers. -/
  err : ∃ C : ℝ, ∀ i ≤ n, ∀ k, 1 ≤ k → ∀ l', 1 ≤ l' → l' < k →
    ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), t' < T.Tstar →
      ‖iteratedDerivWithin i (fun s ↦
          Reg.siteD T l' s - T.Omega l' s • Layer.shearCLM (T.xi l' s)) (Ici 0) t'‖ ≤
          C * T.psi0 (l' + 1) * T.varpiS l' * T.Ufan l' k i ∧
      ‖iteratedDerivWithin i (fun s ↦ Reg.siteG T l' s - T.Theta l' s • T.xi l' s) (Ici 0) t'‖ ≤
          C * T.psi0 (l' + 1) ^ 2 * T.Agrad l' t' * T.Ufan l' k i
  /-- The rotation rate `Strue`. -/
  strue : ∃ C : ℝ, ∀ i ≤ n, ∀ k, 1 ≤ k →
    ∀ t' ∈ Ico (T.t k) (T.t (k + 1)), t' < T.Tstar →
          |iteratedDerivWithin i (T.Strue k) (Ici 0) t'| ≤ C
  /-- The lever coordinates of the reduced state, to order `n + 1`. -/
  leverSlow : ∃ C : ℝ, ∀ i ≤ n + 1, ∀ k, ∀ s ∈ Icc 0 (T.slow k (T.t (k + 1))),
    ∀ j : Fin 4, (j = 0 ∨ j = 1) →
          |iteratedDerivWithin i (fun s' ↦ T.zOf k s' j) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ C
  /-- The realised dressing errors. -/
  slots : ∃ C : ℝ, ∀ i ≤ n, ∀ k, ∀ s ∈ Icc 0 (T.slow k (T.t (k + 1))),
    |iteratedDerivWithin i (T.realEps1 k) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ C ∧
    |iteratedDerivWithin i (T.realEps2 k) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ C ∧
    |iteratedDerivWithin i (T.realEps3 k) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ C ∧
    |iteratedDerivWithin i (T.realLam k) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ C ∧
    |iteratedDerivWithin i (T.realEta k) (Icc 0 (T.slow k (T.t (k + 1)))) s| ≤ C
  /-- `Strue` is smooth on each stage. -/
  strue_smooth : ∀ k, 1 ≤ k → ContDiffOn ℝ ∞ (T.Strue k) (Icc (T.t k) (T.t (k + 1)))
  /-- The child tilt is smooth in slow time. -/
  childC_smooth : ∀ k, ContDiffOn ℝ ∞ (fun s ↦ T.childC k (T.ofSlow k s))
        (Icc 0 (T.slow k (T.t (k + 1))))
  /-- The readings are smooth on a neighbourhood of each stage. -/
  smooth : ∀ k, 1 ≤ k → ∃ a < T.t k, (∀ l, l ≤ k →
      ContDiffOn ℝ ∞ (T.tauTilt l) (Icc a (T.t (k + 1))) ∧
        ContDiffOn ℝ ∞ (T.Omega l) (Icc a (T.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (T.Agrad l) (Icc a (T.t (k + 1))) ∧
        ContDiffOn ℝ ∞ (fun x ↦ ‖T.xiN l x‖) (Icc a (T.t (k + 1)))) ∧
    ContDiffOn ℝ ∞ (T.Strue k) (Icc a (T.t (k + 1)))

/-- The schedule facts the fan induction needs: positive tilts and slow rates, geometric ladders of
the tilts and slow rates, the fan sums `Ufan` positive, submultiplicative, monotone and dominating
their own rate, every order eventually below `m0`, bounded sums, and `varpi` comparable to
`sigmaFlat psi0`. -/
structure FanSched (T : TowerData κ Pr) : Prop where
  /-- Tilts and slow rates are positive. -/
  pos : ∀ k, 0 < T.psi0 (k + 1) ∧ 0 < T.varpiS k
  /-- The tilts decrease geometrically from stage `1` on. -/
  psi_ladder : ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ k, 1 ≤ k → T.psi0 (k + 2) ≤ q * T.psi0 (k + 1)
  /-- The tilts decrease. -/
  psi_mono : ∀ k, T.psi0 (k + 2) ≤ T.psi0 (k + 1)
  /-- The slow rates increase geometrically. -/
  varpi_ladder : ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ k, T.varpiS k ≤ q * T.varpiS (k + 1)
  /-- `psi0 varpi` decreases from stage `1` on. -/
  xi_decr : ∀ k, 1 ≤ k → T.psi0 (k + 2) * T.varpiS (k + 1) ≤ T.psi0 (k + 1) * T.varpiS k
  /-- The fan sums are positive. -/
  U_pos : ∀ l k a, l ≤ k → 0 < T.Ufan l k a
  /-- The fan sums are submultiplicative in the order. -/
  U_submult : ∃ C : ℝ, ∀ l k a b, l ≤ k → T.Ufan l k a * T.Ufan l k b ≤ C * T.Ufan l k (a + b)
  /-- The fan sums are monotone in the starting layer up to a constant. -/
  U_mono : ∃ C : ℝ, ∀ l l' k a, l ≤ l' → l' ≤ k → T.Ufan l k a ≤ C * T.Ufan l' k a
  /-- A fan sum dominates its own rate. -/
  U_own : ∀ l k a, l ≤ k → T.varpiS l ^ a ≤ T.Ufan l k a
  /-- The fan sums are dominated by the weights `Wst`. -/
  U_wst : ∃ C : ℝ, ∀ l k a, 1 ≤ k → l < k → T.psi0 (l + 1) * T.Ufan l k a ≤
    C * T.psi0 (l + 1) * T.Wst k a
  /-- Every order is eventually affordable, `a ≤ m0 β_l` for large `l`. -/
  exceptional : ∀ a : ℕ, ∃ l₀ : ℕ, ∀ l, l₀ ≤ l → a ≤ Tower.m0β (T.P l).β
  /-- The sums `∑ psi0 varpi^a` are bounded. -/
  xi_sum : ∀ a : ℕ, ∃ Ξ : ℝ, ∀ k, ∑ m ∈ Finset.range k, T.psi0 (m + 1) * T.varpiS m ^ a ≤ Ξ
  /-- `varpi l` is comparable to `sigmaFlat l psi0 (l + 1)`. -/
  sigma_psi : ∃ C : ℝ, ∀ l, T.sigmaFlat l * T.psi0 (l + 1) ≤ C * T.varpiS l ∧
    T.varpiS l ≤ C * T.sigmaFlat l * T.psi0 (l + 1)
  /-- The fan sums are at most a constant times `varpi l^a`. -/
  U_varpi : ∀ a : ℕ, ∃ C : ℝ, ∀ l k, l ≤ k → T.Ufan l k a ≤ C * T.varpiS l ^ a
  /-- `Aflat m psi0 (m + 1)` increases. -/
  aflat_psi_mono : ∀ m, T.Aflat m * T.psi0 (m + 1) ≤ T.Aflat (m + 1) * T.psi0 (m + 2)

/-- The scheduled tilt and slow rate are nonnegative under the gap law. -/
private theorem Xi_bound_aux_nonneg (frakA rho : ℕ → ℝ) (h : Schedule.GapLaw frakA rho) (j n : ℕ) :
    0 ≤ Schedule.psi0R frakA (Schedule.steerR frakA rho) (n + 1) ∧
    0 ≤ Schedule.varpiR frakA (Schedule.steerR frakA rho) n ∧
    0 ≤ Schedule.psi0R frakA (Schedule.steerR frakA rho) (n + 1) * Schedule.varpiR frakA
      (Schedule.steerR frakA rho) n ^ j := by
  obtain ⟨-, -, -, -, -, hnn⟩ := Schedule.steer_small_facts_aux frakA rho h
  have hA := h.frakA_pos
  have h1 : 0 ≤ Schedule.psi0R frakA (Schedule.steerR frakA rho) (n + 1) := by
    unfold Schedule.psi0R; exact mul_nonneg (hnn _) (Real.rpow_nonneg (hA _).le _)
  have h2 : 0 ≤ Schedule.varpiR frakA (Schedule.steerR frakA rho) n := by
    unfold Schedule.varpiR; exact mul_nonneg (hnn _) (Real.rpow_nonneg (hA _).le _)
  exact ⟨h1, h2, mul_nonneg h1 (pow_nonneg h2 _)⟩

/-- For every order `j` the products `psi0 (n + 1) varpi n^j` are bounded uniformly in `n`. -/
theorem Xi_bound (NStar : ℝ → ℝ) (T : TowerData κ Pr) (hT : TowerSpecCore NStar T) :
    ∀ j : ℕ, ∃ Ξ : ℝ, ∀ n : ℕ, T.psi0 (n + 1) * T.varpiS n ^ j ≤ Ξ := by
  intro j
  have hgl := Tstar_le_gap_aux NStar T hT
  have hA := hgl.frakA_pos
  obtain ⟨-, -, -, -, -, hnn⟩ := Schedule.steer_small_facts_aux T.frakA T.rho hgl
  have hsum := Schedule.Xi_summable T.frakA T.rho hgl j
  set ΞR : ℝ := ∑' n, Schedule.psi0R T.frakA (Schedule.steerR T.frakA T.rho) (n + 1) *
    Schedule.varpiR T.frakA (Schedule.steerR T.frakA T.rho) n ^ j
  set rlo : ℝ := Real.exp (-(1e-6 : ℝ))
  set rhi : ℝ := Real.exp 0.123
  have hrlopos : 0 < rlo := Real.exp_pos _
  set K : ℝ := rlo ^ (-(1 / 3 : ℝ)) * (rhi ^ (1 / 6 : ℝ)) ^ j with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨max (T.psi0 1 * T.varpiS 0 ^ j) (K * ΞR), fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; exact le_max_left _ _
  · obtain ⟨haPrev, hsteer⟩ := hT.params n hn
    obtain ⟨hms1, hms2⟩ := hT.tD_gt n hn
    have hmono : Monotone T.t := by
      intro a' b' hab
      rcases eq_or_lt_of_le hab with h | h
      · rw [h]
      · exact ((hT.state (b' + 1) (by omega)).t_mono
          (show a' ≤ b' + 1 by omega) (show b' ≤ b' + 1 by omega) h).le
    have hI : T.t (n + 1) ∈ T.I (n + 1) := ⟨le_rfl, hmono (Nat.le_succ _)⟩
    have hW := hT.windows (n + 1) (by omega) (T.t (n + 1)) hI n le_rfl
    have hgrad :=
      hW.grad (T.manStart (n + 1)) ⟨(hmono (Nat.sub_le n 1)).trans hms1.le, hms2.le⟩ hms1.le
    set a : ℝ := T.frakA n with ha
    set r : ℝ := T.Agrad n (T.manStart (n + 1)) / T.Aflat n with hr
    set s : ℝ := Schedule.steerR T.frakA T.rho (n + 1)
    have hapos : 0 < a := hA n
    have hAflat : 0 < T.Aflat n := staircase_facts_Apos_aux NStar T hT n
    have hκ : 0 < κ := hT.kpos
    have hrlo : rlo ≤ r := hgrad.1
    have hrhi : r ≤ rhi := hgrad.2
    have hrpos : 0 < r := lt_of_lt_of_le hrlopos hrlo
    have ham : T.frakAman n = r * a := by
      unfold TowerData.frakAman; rw [hr, ha]; unfold TowerData.frakA; field_simp
    have hs0 : 0 ≤ s := hnn _
    have hpsi : T.psi0 (n + 1) = s * (r * a) ^ (-(1 / 3 : ℝ)) := by
      unfold TowerData.psi0 LayerParams.psi0
      rw [hsteer, haPrev, ham]; rfl
    have hvarpi : T.varpiS n = s * (r * a) ^ (1 / 6 : ℝ) := by
      unfold TowerData.varpiS
      rw [hpsi, show κ * T.Agrad n (T.manStart (n + 1)) = T.frakAman n from rfl, ham,
          Real.sqrt_eq_rpow,
        mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < r * a)]
      norm_num
    have hpsiR : Schedule.psi0R T.frakA (Schedule.steerR T.frakA T.rho) (n + 1) =
        s * a ^ (-(1 / 3 : ℝ)) := by
      rfl
    have hvarpiR : Schedule.varpiR T.frakA (Schedule.steerR T.frakA T.rho) n =
        s * a ^ (1 / 6 : ℝ) := rfl
    have h1 : (r * a) ^ (-(1 / 3 : ℝ)) ≤ rlo ^ (-(1 / 3 : ℝ)) * a ^ (-(1 / 3 : ℝ)) := by
      rw [Real.mul_rpow hrpos.le hapos.le]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hrlopos hrlo (by norm_num)) (Real.rpow_nonneg hapos.le _)
    have h2 : (r * a) ^ (1 / 6 : ℝ) ≤ rhi ^ (1 / 6 : ℝ) * a ^ (1 / 6 : ℝ) := by
      rw [Real.mul_rpow hrpos.le hapos.le]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hrpos.le hrhi (by norm_num))
          (Real.rpow_nonneg hapos.le _)
    have hT1 : T.psi0 (n + 1) ≤ rlo ^ (-(1 / 3 : ℝ)) * (s * a ^ (-(1 / 3 : ℝ))) := by
      rw [hpsi]
      calc s * (r * a) ^ (-(1 / 3 : ℝ)) ≤ s * (rlo ^ (-(1 / 3 : ℝ)) * a ^ (-(1 / 3 : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 hs0
        _ = rlo ^ (-(1 / 3 : ℝ)) * (s * a ^ (-(1 / 3 : ℝ))) := by ring
    have hT2 : T.varpiS n ≤ rhi ^ (1 / 6 : ℝ) * (s * a ^ (1 / 6 : ℝ)) := by
      rw [hvarpi]
      calc s * (r * a) ^ (1 / 6 : ℝ) ≤
            s * (rhi ^ (1 / 6 : ℝ) * a ^ (1 / 6 : ℝ)) := mul_le_mul_of_nonneg_left h2 hs0
        _ = rhi ^ (1 / 6 : ℝ) * (s * a ^ (1 / 6 : ℝ)) := by ring
    have hT20 : 0 ≤ T.varpiS n := by rw [hvarpi]; positivity
    have hRle : Schedule.psi0R T.frakA (Schedule.steerR T.frakA T.rho) (n + 1) *
        Schedule.varpiR T.frakA (Schedule.steerR T.frakA T.rho) n ^ j ≤ ΞR :=
      hsum.le_tsum n (fun m _ ↦ (Xi_bound_aux_nonneg T.frakA T.rho hgl j m).2.2)
    calc T.psi0 (n + 1) * T.varpiS n ^ j
        ≤ (rlo ^ (-(1 / 3 : ℝ)) * (s * a ^ (-(1 / 3 : ℝ)))) *
          (rhi ^ (1 / 6 : ℝ) * (s * a ^ (1 / 6 : ℝ))) ^ j :=
          mul_le_mul hT1 (pow_le_pow_left₀ hT20 hT2 j) (pow_nonneg hT20 _) (by positivity)
      _ = K * (Schedule.psi0R T.frakA (Schedule.steerR T.frakA T.rho) (n + 1) *
          Schedule.varpiR T.frakA (Schedule.steerR T.frakA T.rho) n ^ j) := by
          rw [hpsiR, hvarpiR, hK, mul_pow]; ring
      _ ≤ K * ΞR := mul_le_mul_of_nonneg_left hRle hK0
      _ ≤ max (T.psi0 1 * T.varpiS 0 ^ j) (K * ΞR) := le_max_right _ _

/-- A geometric ladder sums to at most its first term over `1 - q`. -/
private theorem fan_sched_aux_geom (ψ : ℕ → ℝ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (h0 : ∀ m, 0 ≤ ψ m)
    (hlad : ∀ m, ψ (m + 1) ≤ q * ψ m) (l k : ℕ) :
    ∑ m ∈ Finset.Icc l k, ψ m ≤ ψ l / (1 - q) := by
  have hj : ∀ j, ψ (l + j) ≤ ψ l * q ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ i ih =>
      calc ψ (l + (i + 1)) = ψ (l + i + 1) := by rw [add_assoc]
        _ ≤ q * ψ (l + i) := hlad _
        _ ≤ q * (ψ l * q ^ i) := mul_le_mul_of_nonneg_left ih hq0
        _ = ψ l * q ^ (i + 1) := by ring
  have hIcc : Finset.Icc l k = Finset.Ico l (k + 1) := by rfl
  rw [hIcc, Finset.sum_Ico_eq_sum_range]
  have hq1' : 0 < 1 - q := by linarith
  calc ∑ j ∈ Finset.range (k + 1 - l), ψ (l + j) ≤ ∑ j ∈ Finset.range (k + 1 - l), ψ l * q ^ j :=
        Finset.sum_le_sum fun j _ ↦ hj j
    _ = ψ l * ∑ j ∈ Finset.range (k + 1 - l), q ^ j := by rw [Finset.mul_sum]
    _ ≤ ψ l * (1 / (1 - q)) := by
        apply mul_le_mul_of_nonneg_left _ (h0 l)
        have := geom_sum_Ico_le_of_lt_one (m := 0) (n := k + 1 - l) hq0 hq1
        rw [pow_zero] at this
        rwa [Finset.range_eq_Ico]
    _ = ψ l / (1 - q) := by field_simp

/-- The scheduled tilts and slow rates under the gap law: positive steering, a tilt ladder and the
decrease of `psi0 varpi` by a factor `1/4`. -/
private theorem fan_sched_aux_sched (frakA rho : ℕ → ℝ) (h : Schedule.GapLaw frakA rho) :
    (∀ m, 0 < Schedule.steerR frakA rho m) ∧
    (∀ m, 1 ≤ m → Schedule.psi0R frakA (Schedule.steerR frakA rho) (m + 1) ≤
      1 / 8 * Schedule.psi0R frakA (Schedule.steerR frakA rho) m) ∧
    (∀ n, Schedule.varpiR frakA (Schedule.steerR frakA rho) n ≤
      1.9e-4 * Schedule.varpiR frakA (Schedule.steerR frakA rho) (n + 1)) ∧
    (∀ k, 1 ≤ k → Schedule.psi0R frakA (Schedule.steerR frakA rho) (k + 2) *
        Schedule.varpiR frakA (Schedule.steerR frakA rho) (k + 1) ≤
      1 / 4 * (Schedule.psi0R frakA (Schedule.steerR frakA rho) (k + 1) *
        Schedule.varpiR frakA (Schedule.steerR frakA rho) k)) := by
  obtain ⟨hfloor, hgrow, -, -, hsmall, -⟩ := Schedule.steer_small_facts_aux frakA rho h
  obtain ⟨hθ, hϖ⟩ := Schedule.Lm_le_pos_aux frakA rho h
  have hA := h.frakA_pos
  have hρpos : ∀ n, 1 ≤ n → 0 < rho n := fun n hn ↦ lt_of_lt_of_le (by norm_num) (h.rho_floor n hn)
  set s : ℕ → ℝ := Schedule.steerR frakA rho with hs
  have hs12 : ∀ m, m ≤ 2 → s m = 0.45 / Real.sqrt 2 := by
    intro m hm; rw [hs]; unfold Schedule.steerR; rw [ite_eq_left hm]
  have hθ2 : (0.3 : ℝ) ≤ 0.45 / Real.sqrt 2 := by cega
  have hθ2sq : (0.45 / Real.sqrt 2) ^ 2 = 0.10125 := by grind
  have hAmono : ∀ n, frakA n ≤ frakA (n + 1) := fun n ↦ by
    have h := hgrow (n + 1) (Nat.le_add_left 1 n)
    rw [Nat.add_sub_cancel] at h
    linarith only [h, hA n]
  have hA1 : ∀ n, (1 : ℝ) ≤ frakA n := fun n ↦ le_trans (by norm_num) (hfloor n)
  have hgap2 : ∀ n, 1 ≤ n → 16 * rho n ^ 2 ≤ rho (n + 1) := by
    intro n hn
    have hAn := hA n
    have hρn := hρpos n hn
    have hρle : rho n ≤ frakA n := by
      rw [h.mult n hn]
      have := hA1 (n - 1)
      nlinarith
    have hexp : (2 : ℝ) ≤ 2.5 + 3.17 * ((n : ℝ) - 1) := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have h1 : frakA n ^ (2 : ℕ) ≤ frakA n ^ (2.5 + 3.17 * ((n : ℝ) - 1)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (hA1 n) (by push_cast; linarith)
    have h16 : (16 : ℝ) ≤ Real.exp 67 := by cega
    calc 16 * rho n ^ 2 ≤ 16 * frakA n ^ 2 := by gcongr
      _ ≤ Real.exp 67 * frakA n ^ (2.5 + 3.17 * ((n : ℝ) - 1)) :=
          mul_le_mul h16 h1 (by positivity) (by positivity)
      _ ≤ rho (n + 1) := h.gap n hn
  refine ⟨hθ, ?_, ?_, ?_⟩
  · intro m hm
    rcases (show m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with h1 | h2 | h3
    · subst h1
      unfold Schedule.psi0R
      rw [show (1 + 1 - 1 : ℕ) = 1 from rfl, show (1 - 1 : ℕ) = 0 from rfl,
          hs12 (1 + 1) (by norm_num),
        hs12 1 (by norm_num), h.mult 1 le_rfl, Nat.sub_self,
          Real.mul_rpow (hA 0).le (hρpos 1 le_rfl).le]
      have hρ : rho 1 ^ (-(1 / 3 : ℝ)) ≤ 1 / 8 := by
        have h512 : (512 : ℝ) ≤ rho 1 := le_trans (by norm_num) (h.rho_floor 1 le_rfl)
        rw [Real.rpow_neg (hρpos 1 le_rfl).le]
        have h8 : (8 : ℝ) ≤ rho 1 ^ (1 / 3 : ℝ) := by
          calc (8 : ℝ) = ((8 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by norm_num
            _ ≤ rho 1 ^ (1 / 3 : ℝ) :=
              Real.rpow_le_rpow (by norm_num) (by norm_num; linarith) (by norm_num)
        calc (rho 1 ^ (1 / 3 : ℝ))⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h8
          _ = 1 / 8 := by norm_num
      have hA0 := hA 0
      have hc : 0 ≤ 0.45 / Real.sqrt 2 * frakA 0 ^ (-(1 / 3 : ℝ)) := by positivity
      calc 0.45 / Real.sqrt 2 * (frakA 0 ^ (-(1 / 3 : ℝ)) * rho 1 ^ (-(1 / 3 : ℝ)))
          = (0.45 / Real.sqrt 2 * frakA 0 ^ (-(1 / 3 : ℝ))) * rho 1 ^ (-(1 / 3 : ℝ)) := by ring
        _ ≤ (0.45 / Real.sqrt 2 * frakA 0 ^ (-(1 / 3 : ℝ))) * (1 / 8) :=
          mul_le_mul_of_nonneg_left hρ hc
        _ = 1 / 8 * (0.45 / Real.sqrt 2 * frakA 0 ^ (-(1 / 3 : ℝ))) := by ring
    · subst h2
      unfold Schedule.psi0R
      rw [show (2 + 1 - 1 : ℕ) = 2 from rfl, show (2 - 1 : ℕ) = 1 from rfl, hs12 2 le_rfl]
      have hs3 : s (2 + 1) ≤ 1e-3 := hsmall 2 le_rfl
      have hs3' : 0 ≤ s (2 + 1) := (hθ _).le
      have ha : frakA 2 ^ (-(1 / 3 : ℝ)) ≤ frakA 1 ^ (-(1 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (hA 1) (hAmono 1) (by norm_num)
      have ha0 : 0 ≤ frakA 2 ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg (hA 2).le _
      calc s (2 + 1) * frakA 2 ^ (-(1 / 3 : ℝ)) ≤ 1e-3 * frakA 1 ^ (-(1 / 3 : ℝ)) :=
            mul_le_mul hs3 ha ha0 (by norm_num)
        _ ≤ 1 / 8 * (0.45 / Real.sqrt 2 * frakA 1 ^ (-(1 / 3 : ℝ))) := by nlinarith
    · obtain ⟨e1, -⟩ := Schedule.Xi_summable_form_aux frakA rho h m (by omega)
      obtain ⟨e2, -⟩ := Schedule.Xi_summable_form_aux frakA rho h (m - 1) (by omega)
      rw [show m - 1 + 1 = m by omega] at e2
      rw [← hs] at e1 e2
      rw [e1, e2]
      have hρm := hρpos m (by omega)
      have hρm1 := hρpos (m - 1) (by omega)
      have h64 : 64 * rho (m - 1) ≤ rho m := by
        have hg := hgap2 (m - 1) (by omega)
        rw [show m - 1 + 1 = m by omega] at hg
        have hρ4 : (4 : ℝ) ≤ rho (m - 1) := le_trans (by norm_num) (h.rho_floor (m - 1) (by omega))
        nlinarith
      have h8 : 8 * rho (m - 1) ^ (1 / 2 : ℝ) ≤ rho m ^ (1 / 2 : ℝ) := by
        have e : (64 * rho (m - 1)) ^ (1 / 2 : ℝ) = 8 * rho (m - 1) ^ (1 / 2 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) hρm1.le, show (64 : ℝ) = (8 : ℝ) ^ (2 : ℕ) by norm_num,
            show (1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num,
            Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]
        rw [← e]; exact Real.rpow_le_rpow (by positivity) h64 (by norm_num)
      have key : rho m ^ (-(1 / 2 : ℝ)) ≤ 1 / 8 * rho (m - 1) ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hρm.le, Real.rpow_neg hρm1.le,
          show 1 / 8 * (rho (m - 1) ^ (1 / 2 : ℝ))⁻¹ = (8 * rho (m - 1) ^ (1 / 2 : ℝ))⁻¹ by
            rw [mul_inv]; norm_num]
        exact inv_anti₀ (by positivity) h8
      nlinarith
  · intro n
    have := Schedule.varpi_ratio frakA rho h (n + 1) (by omega)
    rw [Nat.add_sub_cancel, div_le_iff₀ (hϖ (n + 1))] at this
    exact this
  · intro k hk
    rcases (show k = 1 ∨ 2 ≤ k by omega) with h1 | h2
    · subst h1
      unfold Schedule.psi0R Schedule.varpiR
      rw [show (1 + 2 - 1 : ℕ) = 2 from rfl, show (1 + 1 - 1 : ℕ) = 1 from rfl, show (1 + 2 : ℕ) =
          2 + 1 from rfl,
        hs12 (1 + 1) (by norm_num)]
      have hs3 : s (2 + 1) ≤ 1e-3 := hsmall 2 le_rfl
      have hs3' : 0 ≤ s (2 + 1) := (hθ _).le
      have hs3sq : s (2 + 1) ^ 2 ≤ 1e-6 := by nlinarith
      have ha : frakA 2 ^ (-(1 / 6 : ℝ)) ≤ frakA 1 ^ (-(1 / 6 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (hA 1) (hAmono 1) (by norm_num)
      have ha0 : 0 ≤ frakA 2 ^ (-(1 / 6 : ℝ)) := Real.rpow_nonneg (hA 2).le _
      have eL : s (2 + 1) * frakA 2 ^ (-(1 / 3 : ℝ)) * (s (2 + 1) * frakA 2 ^ (1 / 6 : ℝ)) =
          s (2 + 1) ^ 2 * frakA 2 ^ (-(1 / 6 : ℝ)) := by
        rw [show -(1 / 6 : ℝ) = -(1 / 3) + 1 / 6 by norm_num, Real.rpow_add (hA 2)]; ring
      have eR : 0.45 / Real.sqrt 2 * frakA 1 ^ (-(1 / 3 : ℝ)) *
          (0.45 / Real.sqrt 2 * frakA 1 ^ (1 / 6 : ℝ)) =
          0.10125 * frakA 1 ^ (-(1 / 6 : ℝ)) := by
        rw [← hθ2sq, show -(1 / 6 : ℝ) = -(1 / 3) + 1 / 6 by norm_num, Real.rpow_add (hA 1)]; ring
      rw [eL, eR]
      calc s (2 + 1) ^ 2 * frakA 2 ^ (-(1 / 6 : ℝ)) ≤ 1e-6 * frakA 1 ^ (-(1 / 6 : ℝ)) :=
            mul_le_mul hs3sq ha ha0 (by norm_num)
        _ ≤ 1 / 4 * (0.10125 * frakA 1 ^ (-(1 / 6 : ℝ))) := by nlinarith
    · obtain ⟨e1, e2⟩ := Schedule.Xi_summable_form_aux frakA rho h (k + 1) (by omega)
      obtain ⟨e3, e4⟩ := Schedule.Xi_summable_form_aux frakA rho h k h2
      rw [← hs] at e1 e2 e3 e4
      rw [show k + 2 = k + 1 + 1 by ring, e1, e2, e3, e4, Nat.add_sub_cancel, h.mult k (by omega)]
      have hρk := hρpos k (by omega)
      have hρk1 := hρpos (k + 1) (by omega)
      have hAk1 := hA (k - 1)
      rw [Real.mul_rpow hAk1.le hρk.le]
      have h4 : 4 * rho k ≤ rho (k + 1) ^ (1 / 2 : ℝ) := by
        have e : (16 * rho k ^ 2) ^ (1 / 2 : ℝ) = 4 * rho k := by
          rw [show (16 : ℝ) * rho k ^ 2 = (4 * rho k) ^ (2 : ℕ) by ring,
            show (1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num,
            Real.pow_rpow_inv_natCast (by positivity) (by norm_num)]
        rw [← e]; exact Real.rpow_le_rpow (by positivity) (hgap2 k (by omega)) (by norm_num)
      have key : rho (k + 1) ^ (-(1 / 2 : ℝ)) * rho k ^ (1 / 2 : ℝ) ≤
          1 / 4 * rho k ^ (-(1 / 2 : ℝ)) := by
        have hh : rho k ^ (1 / 2 : ℝ) * rho k ^ (1 / 2 : ℝ) = rho k := by cas
        rw [Real.rpow_neg hρk1.le, Real.rpow_neg hρk.le]
        have hp1 : 0 < rho (k + 1) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρk1 _
        rw [inv_mul_le_iff₀ hp1]
        have hb : 4 * (rho k ^ (1 / 2 : ℝ) * rho k ^ (1 / 2 : ℝ)) *
            (1 / 4 * (rho k ^ (1 / 2 : ℝ))⁻¹) =
            rho k ^ (1 / 2 : ℝ) := by grind
        rw [hh] at hb
        calc rho k ^ (1 / 2 : ℝ) = 4 * rho k * (1 / 4 * (rho k ^ (1 / 2 : ℝ))⁻¹) := hb.symm
          _ ≤ rho (k + 1) ^ (1 / 2 : ℝ) * (1 / 4 * (rho k ^ (1 / 2 : ℝ))⁻¹) :=
              mul_le_mul_of_nonneg_right h4 (by positivity)
      have hc : 0 ≤ 55.2 * (55.2 * frakA (k - 1) ^ (1 / 2 : ℝ)) := by positivity
      calc 55.2 * rho (k + 1) ^ (-(1 / 2 : ℝ)) * (55.2 *
          (frakA (k - 1) ^ (1 / 2 : ℝ) * rho k ^ (1 / 2 : ℝ)))
          = 55.2 * (55.2 * frakA (k - 1) ^ (1 / 2 : ℝ)) *
            (rho (k + 1) ^ (-(1 / 2 : ℝ)) * rho k ^ (1 / 2 : ℝ)) := by
            ring
        _ ≤ 55.2 * (55.2 * frakA (k - 1) ^ (1 / 2 : ℝ)) * (1 / 4 * rho k ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left key hc
        _ = 1 / 4 * (55.2 * rho k ^ (-(1 / 2 : ℝ)) * (55.2 * frakA (k - 1) ^ (1 / 2 : ℝ))) := by
          ring

/-- Numerical bounds on `e^(-1e-6/6)` and `e^(0.123/6)`. -/
theorem fan_sched_aux_consts :
    0 < Real.exp (-(1e-6 : ℝ) * (1 / 6)) ∧
    Real.exp (-(1e-6 : ℝ) * (1 / 6)) ≤ Real.exp (0.123 * (1 / 6)) ∧
    Real.exp (0.123 * (1 / 6)) ≤ 2 * Real.exp (-(1e-6 : ℝ) * (1 / 6)) ∧
    Real.exp (0.123 * (1 / 6)) ^ 2 ≤ 2 * Real.exp (-(1e-6 : ℝ) * (1 / 6)) ^ 2 := by cega

/-- The tower's tilt and slow rate are the scheduled ones up to a factor `ρ` near `1`, and
`varpi = ρ^3 sigmaFlat psi0`. -/
theorem fan_sched_aux_bridge (NStar : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpecCore NStar T) (n : ℕ) :
    ∃ ρ : ℝ, Real.exp (-(1e-6 : ℝ) * (1 / 6)) ≤ ρ ∧ ρ ≤ Real.exp (0.123 * (1 / 6)) ∧
      T.psi0 (n + 1) = Schedule.psi0R T.frakA (Schedule.steerR T.frakA T.rho) (n + 1) / ρ ^ 2 ∧
      T.varpiS n = ρ * Schedule.varpiR T.frakA (Schedule.steerR T.frakA T.rho) n ∧
      T.varpiS n = ρ ^ 3 * (T.sigmaFlat n * T.psi0 (n + 1)) := by
  have hgl := Tstar_le_gap_aux NStar T hT
  have hA := hgl.frakA_pos
  have hSR : T.StateCore (n + 1) := (hT.state (n + 1) (by omega))
  obtain ⟨hsteer, haPrev⟩ := hSR.sched (n + 1) (by omega) le_rfl
  have hms := hSR.man_mem (n + 1) (by omega) le_rfl
  simp only [Nat.add_sub_cancel] at haPrev hms
  have hmono : Monotone T.t := by
    intro a' b' hab
    rcases eq_or_lt_of_le hab with h | h
    · rw [h]
    · exact ((hT.state (b' + 1) (by omega)).t_mono
        (show a' ≤ b' + 1 by omega) (show b' ≤ b' + 1 by omega) h).le
  have hI : T.t (n + 1) ∈ T.I (n + 1) := ⟨le_rfl, hmono (Nat.le_succ _)⟩
  have hW := hT.windows (n + 1) (by omega) (T.t (n + 1)) hI n le_rfl
  have htIn : T.tIn n ≤ T.manStart (n + 1) := (hmono (Nat.sub_le n 1)).trans hms.1.le
  have hgrad := hW.grad (T.manStart (n + 1)) ⟨htIn, hms.2.le⟩ hms.1.le
  have hAflat : 0 < T.Aflat n := staircase_facts_Apos_aux NStar T hT n
  have hκ : 0 < κ := hT.kpos
  set a : ℝ := T.frakA n with ha
  set r : ℝ := T.Agrad n (T.manStart (n + 1)) / T.Aflat n with hr
  set s : ℝ := Schedule.steerR T.frakA T.rho (n + 1)
  have hapos : 0 < a := hA n
  have hrpos : 0 < r := lt_of_lt_of_le (Real.exp_pos _) hgrad.1
  have ham : T.frakAman n = r * a := by
    unfold TowerData.frakAman; rw [hr, ha]; unfold TowerData.frakA; field_simp
  have hpsi : T.psi0 (n + 1) = s * (r * a) ^ (-(1 / 3 : ℝ)) := by
    unfold TowerData.psi0 LayerParams.psi0
    rw [hsteer, haPrev, show κ * T.Agrad n (T.manStart (n + 1)) = T.frakAman n from rfl, ham]; rfl
  have hvarpi : T.varpiS n = s * (r * a) ^ (1 / 6 : ℝ) := by
    unfold TowerData.varpiS
    rw [hpsi, show κ * T.Agrad n (T.manStart (n + 1)) = T.frakAman n from rfl, ham,
        Real.sqrt_eq_rpow,
      mul_assoc, ← Real.rpow_add (by positivity : (0 : ℝ) < r * a)]
    norm_num
  have hpsiR : Schedule.psi0R T.frakA (Schedule.steerR T.frakA T.rho) (n + 1) =
      s * a ^ (-(1 / 3 : ℝ)) := by
    unfold Schedule.psi0R; rw [Nat.add_sub_cancel]
  have hvarpiR : Schedule.varpiR T.frakA (Schedule.steerR T.frakA T.rho) n =
      s * a ^ (1 / 6 : ℝ) := rfl
  have hρ2 : (r ^ (1 / 6 : ℝ)) ^ 2 = r ^ (1 / 3 : ℝ) := by cas
  have hρ3 : (r ^ (1 / 6 : ℝ)) ^ 3 = Real.sqrt r := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hrpos.le, Real.sqrt_eq_rpow]; norm_num
  refine ⟨r ^ (1 / 6 : ℝ), ?_, ?_, ?_, ?_, ?_⟩
  · rw [Real.exp_mul]; exact Real.rpow_le_rpow (Real.exp_pos _).le hgrad.1 (by norm_num)
  · rw [Real.exp_mul]; exact Real.rpow_le_rpow hrpos.le hgrad.2 (by norm_num)
  · rw [hρ2, hpsi, hpsiR, Real.mul_rpow hrpos.le hapos.le,
        Real.rpow_neg hrpos.le, div_eq_mul_inv]; ring
  · rw [hvarpi, hvarpiR, Real.mul_rpow hrpos.le hapos.le]; ring
  · rw [hρ3]
    unfold TowerData.varpiS TowerData.sigmaFlat
    rw [show κ * T.Agrad n (T.manStart (n + 1)) = T.frakAman n from rfl, ham, ha]
    unfold TowerData.frakA
    rw [Real.sqrt_mul hrpos.le]; ring

/-- Transferring the ladders from the scheduled sequences to the tower's through the factor `ρ`. -/
private theorem fan_sched_aux_tower (ψ ϖ ψR ϖR ρ : ℕ → ℝ) (c₁ c₂ : ℝ) (hc₁ : 0 < c₁)
    (hc₂ : c₂ ≤ 2 * c₁)
    (hc₂' : c₂ ^ 2 ≤ 2 * c₁ ^ 2) (hρ : ∀ n, c₁ ≤ ρ n ∧ ρ n ≤ c₂)
    (hψ : ∀ n, ψ n = ψR n / ρ n ^ 2) (hϖ : ∀ n, ϖ n = ρ n * ϖR n)
    (hψR : ∀ n, 0 < ψR n) (hϖR : ∀ n, 0 < ϖR n)
    (l1 : ∀ n, ψR (n + 1) ≤ 1 / 8 * ψR n) (l2 : ∀ n, ϖR n ≤ 1.9e-4 * ϖR (n + 1))
    (l3 : ∀ k, 1 ≤ k → ψR (k + 1) * ϖR (k + 1) ≤ 1 / 4 * (ψR k * ϖR k)) :
    (∀ n, 0 < ψ n ∧ 0 < ϖ n) ∧ (∀ n, ψ (n + 1) ≤ 1 / 4 * ψ n) ∧ (∀ n, ϖ n ≤ 1 / 2 * ϖ (n + 1)) ∧
    (∀ k, 1 ≤ k → ψ (k + 1) * ϖ (k + 1) ≤ ψ k * ϖ k) := by
  have hρpos : ∀ n, 0 < ρ n := fun n ↦ hc₁.trans_le (hρ n).1
  have eψR : ∀ n, ψR n = ψ n * ρ n ^ 2 := by
    intro n; rw [hψ n, div_mul_cancel₀ _ (pow_pos (hρpos n) 2).ne']
  have hpos : ∀ n, 0 < ψ n ∧ 0 < ϖ n := fun n ↦
    ⟨by rw [hψ n]; exact div_pos (hψR n) (pow_pos (hρpos n) 2),
     by rw [hϖ n]; exact mul_pos (hρpos n) (hϖR n)⟩
  refine ⟨hpos, ?_, ?_, ?_⟩
  · intro n
    have h1 : ψ (n + 1) * c₁ ^ 2 ≤ ψR (n + 1) := by
      rw [eψR]; exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc₁.le (hρ _).1 2) (hpos _).1.le
    have h2 : ψR n ≤ ψ n * c₂ ^ 2 := by
      rw [eψR]; exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hρpos _).le (hρ _).2 2) (hpos _).1.le
    have h4 : ψ n * c₂ ^ 2 ≤ ψ n * (2 * c₁ ^ 2) := mul_le_mul_of_nonneg_left hc₂' (hpos n).1.le
    have h3 : ψ (n + 1) * c₁ ^ 2 ≤ 1 / 4 * ψ n * c₁ ^ 2 := by linarith [l1 n]
    exact le_of_mul_le_mul_right h3 (pow_pos hc₁ 2)
  · intro n
    have hc₂0 : 0 ≤ c₂ := hc₁.le.trans ((hρ 0).1.trans (hρ 0).2)
    have h1 : ϖ n ≤ c₂ * ϖR n := by rw [hϖ n]; exact mul_le_mul_of_nonneg_right (hρ n).2 (hϖR n).le
    have h2 : c₁ * ϖR (n + 1) ≤ ϖ (n + 1) := by cas
    have h3 : c₂ * ϖR n ≤ c₂ * (1.9e-4 * ϖR (n + 1)) := mul_le_mul_of_nonneg_left (l2 n) hc₂0
    have h4 : c₂ * (1.9e-4 * ϖR (n + 1)) ≤ 2 * c₁ * (1.9e-4 * ϖR (n + 1)) :=
      mul_le_mul_of_nonneg_right hc₂ (by have := hϖR (n + 1); positivity)
    have h5 := (hpos (n + 1)).2
    linarith
  · intro k hk
    have e : ∀ n, ψR n * ϖR n = ψ n * ϖ n * ρ n := by intro n; rw [eψR n, hϖ n]; ring
    have h := l3 k hk
    rw [e, e] at h
    have hX1 : 0 ≤ ψ (k + 1) * ϖ (k + 1) := (mul_pos (hpos _).1 (hpos _).2).le
    have hX0 : 0 ≤ ψ k * ϖ k := (mul_pos (hpos _).1 (hpos _).2).le
    have h1 : ψ (k + 1) * ϖ (k + 1) * c₁ ≤ ψ (k + 1) * ϖ (k + 1) * ρ (k + 1) :=
      mul_le_mul_of_nonneg_left (hρ _).1 hX1
    have h2 : ψ k * ϖ k * ρ k ≤ ψ k * ϖ k * (2 * c₁) :=
      mul_le_mul_of_nonneg_left ((hρ _).2.trans hc₂) hX0
    have h5 : 0 ≤ ψ k * ϖ k * c₁ := mul_nonneg hX0 hc₁.le
    have h3 : ψ (k + 1) * ϖ (k + 1) * c₁ ≤ ψ k * ϖ k * c₁ := by linarith
    exact le_of_mul_le_mul_right h3 hc₁

/-- Tilts decreasing by `1/4` and rates increasing by `2` give monotone sequences and tilt sums at
most `4/3` of the first. -/
private theorem fan_sched_aux_mono (ψ ϖ : ℕ → ℝ) (h0 : ∀ m, 0 < ψ m ∧ 0 < ϖ m)
    (hψ : ∀ m, ψ (m + 1) ≤ 1 / 4 * ψ m) (hϖ : ∀ m, ϖ m ≤ 1 / 2 * ϖ (m + 1)) :
    Antitone ψ ∧ Monotone ϖ ∧ ∀ l k, ∑ m ∈ Finset.Icc l k, ψ m ≤ 4 / 3 * ψ l := by
  refine ⟨antitone_nat_of_succ_le fun m ↦ ?_, monotone_nat_of_le_succ fun m ↦ ?_, fun l k ↦ ?_⟩
  · linarith [hψ m, (h0 m).1]
  · linarith [hϖ m, (h0 (m + 1)).2]
  · have := fan_sched_aux_geom ψ (1 / 4) (by norm_num) (by norm_num) (fun m ↦ (h0 m).1.le) hψ l k
    calc ∑ m ∈ Finset.Icc l k, ψ m ≤ ψ l / (1 - 1 / 4) := this
      _ = 4 / 3 * ψ l := by ring

/-- A fan sum is positive and dominates its own rate. -/
private theorem fan_sched_aux_Uown (ψ ϖ : ℕ → ℝ) (h0 : ∀ m, 0 < ψ m ∧ 0 < ϖ m) (l k a : ℕ)
    (hlk : l ≤ k) :
    0 < (∑ m ∈ Finset.Icc l k, ψ m * ϖ m ^ a) / ψ l ∧
    ϖ l ^ a ≤ (∑ m ∈ Finset.Icc l k, ψ m * ϖ m ^ a) / ψ l := by
  have hl : l ∈ Finset.Icc l k := Finset.mem_Icc.2 ⟨le_rfl, hlk⟩
  have hnn : ∀ m ∈ Finset.Icc l k, 0 ≤ ψ m * ϖ m ^ a :=
    fun m _ ↦ (mul_pos (h0 m).1 (pow_pos (h0 m).2 _)).le
  have hle : ψ l * ϖ l ^ a ≤ ∑ m ∈ Finset.Icc l k, ψ m * ϖ m ^ a := Finset.single_le_sum hnn hl
  have hψl := (h0 l).1
  have hown := mul_pos hψl (pow_pos (h0 l).2 a)
  constructor
  · exact div_pos (lt_of_lt_of_le hown hle) hψl
  · rw [le_div_iff₀ hψl]; linarith

/-- Fan sums are submultiplicative with constant `4`. -/
private theorem fan_sched_aux_Usub (ψ ϖ : ℕ → ℝ) (h0 : ∀ m, 0 < ψ m ∧ 0 < ϖ m)
    (hψ : ∀ m, ψ (m + 1) ≤ 1 / 4 * ψ m) (hϖ : ∀ m, ϖ m ≤ 1 / 2 * ϖ (m + 1)) (l k a b : ℕ) :
    (∑ m ∈ Finset.Icc l k, ψ m * ϖ m ^ a) / ψ l * ((∑ m ∈ Finset.Icc l k, ψ m * ϖ m ^ b) / ψ l) ≤
      4 * ((∑ m ∈ Finset.Icc l k, ψ m * ϖ m ^ (a + b)) / ψ l) := by
  obtain ⟨-, -, hgeom⟩ := fan_sched_aux_mono ψ ϖ h0 hψ hϖ
  have hψl := (h0 l).1
  have hgl := hgeom l k
  set S := Finset.Icc l k
  have hpt : ∀ i j : ℕ, ϖ i ^ a * ϖ j ^ b ≤ ϖ i ^ (a + b) + ϖ j ^ (a + b) := by
    intro i j
    have hi := (h0 i).2.le
    have hj := (h0 j).2.le
    rcases le_total (ϖ i) (ϖ j) with h | h
    · calc ϖ i ^ a * ϖ j ^ b ≤ ϖ j ^ a * ϖ j ^ b :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hi h a) (pow_nonneg hj _)
        _ = ϖ j ^ (a + b) := by rw [pow_add]
        _ ≤ ϖ i ^ (a + b) + ϖ j ^ (a + b) := le_add_of_nonneg_left (pow_nonneg hi _)
    · calc ϖ i ^ a * ϖ j ^ b ≤ ϖ i ^ a * ϖ i ^ b :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hj h b) (pow_nonneg hi _)
        _ = ϖ i ^ (a + b) := by rw [pow_add]
        _ ≤ ϖ i ^ (a + b) + ϖ j ^ (a + b) := le_add_of_nonneg_right (pow_nonneg hj _)
  have hC0 : 0 ≤ ∑ j ∈ S, ψ j * ϖ j ^ (a + b) :=
    Finset.sum_nonneg fun j _ ↦ (mul_pos (h0 j).1 (pow_pos (h0 j).2 _)).le
  have key : (∑ m ∈ S, ψ m * ϖ m ^ a) * (∑ m ∈ S, ψ m * ϖ m ^ b) ≤
      2 * (∑ i ∈ S, ψ i) * ∑ j ∈ S, ψ j * ϖ j ^ (a + b) := by
    rw [Finset.sum_mul_sum]
    calc ∑ i ∈ S, ∑ j ∈ S, ψ i * ϖ i ^ a * (ψ j * ϖ j ^ b)
        ≤ ∑ i ∈ S, ∑ j ∈ S, (ψ i * ϖ i ^ (a + b) * ψ j + ψ i * (ψ j * ϖ j ^ (a + b))) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have h := mul_le_mul_of_nonneg_left (hpt i j) (mul_pos (h0 i).1 (h0 j).1).le
          calc ψ i * ϖ i ^ a * (ψ j * ϖ j ^ b) = ψ i * ψ j * (ϖ i ^ a * ϖ j ^ b) := by ring
            _ ≤ ψ i * ψ j * (ϖ i ^ (a + b) + ϖ j ^ (a + b)) := h
            _ = ψ i * ϖ i ^ (a + b) * ψ j + ψ i * (ψ j * ϖ j ^ (a + b)) := by ring
      _ = (∑ i ∈ S, ψ i * ϖ i ^ (a + b)) * (∑ j ∈ S, ψ j) + (∑ i ∈ S, ψ i) * ∑ j ∈ S,
          ψ j * ϖ j ^ (a + b) := by
          rw [Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_add_distrib]
      _ = 2 * (∑ i ∈ S, ψ i) * ∑ j ∈ S, ψ j * ϖ j ^ (a + b) := by ring
  calc (∑ m ∈ S, ψ m * ϖ m ^ a) / ψ l * ((∑ m ∈ S, ψ m * ϖ m ^ b) / ψ l)
      = (∑ m ∈ S, ψ m * ϖ m ^ a) * (∑ m ∈ S, ψ m * ϖ m ^ b) / (ψ l * ψ l) := by ring
    _ ≤ 2 * (4 / 3 * ψ l) * (∑ j ∈ S, ψ j * ϖ j ^ (a + b)) / (ψ l * ψ l) := by
        apply div_le_div_of_nonneg_right _ (mul_pos hψl hψl).le
        exact key.trans (mul_le_mul_of_nonneg_right (by linarith) hC0)
    _ = 8 / 3 * ((∑ j ∈ S, ψ j * ϖ j ^ (a + b)) / ψ l) := by grind
    _ ≤ 4 * ((∑ j ∈ S, ψ j * ϖ j ^ (a + b)) / ψ l) := by
        have := div_nonneg hC0 hψl.le
        linarith

/-- Fan sums are monotone in the starting layer with constant `3`. -/
private theorem fan_sched_aux_Umono (ψ ϖ : ℕ → ℝ) (h0 : ∀ m, 0 < ψ m ∧ 0 < ϖ m)
    (hψ : ∀ m, ψ (m + 1) ≤ 1 / 4 * ψ m) (hϖ : ∀ m, ϖ m ≤ 1 / 2 * ϖ (m + 1)) (l l' k a : ℕ)
    (hll' : l ≤ l') (hl'k : l' ≤ k) :
    (∑ m ∈ Finset.Icc l k, ψ m * ϖ m ^ a) / ψ l ≤
      3 * ((∑ m ∈ Finset.Icc l' k, ψ m * ϖ m ^ a) / ψ l') := by
  obtain ⟨hanti, hmono, hgeom⟩ := fan_sched_aux_mono ψ ϖ h0 hψ hϖ
  obtain ⟨hUpos, hown⟩ := fan_sched_aux_Uown ψ ϖ h0 l' k a hl'k
  have hψl := (h0 l).1
  have hψl' := (h0 l').1
  set S' := ∑ m ∈ Finset.Icc l' k, ψ m * ϖ m ^ a with hS'
  have hS'0 : 0 ≤ S' := Finset.sum_nonneg fun j _ ↦ (mul_pos (h0 j).1 (pow_pos (h0 j).2 _)).le
  have hpt : ∀ m ∈ Finset.Icc l k,
      ψ m * ϖ m ^ a ≤ ψ m * ϖ l' ^ a + if l' ≤ m then ψ m * ϖ m ^ a else 0 := by
    intro m _
    split_ifs with h
    · linarith [mul_nonneg (h0 m).1.le (pow_nonneg (h0 l').2.le a)]
    · have : ϖ m ^ a ≤ ϖ l' ^ a := pow_le_pow_left₀ (h0 m).2.le (hmono (by omega)) a
      linarith [mul_le_mul_of_nonneg_left this (h0 m).1.le]
  have hfilter : (Finset.Icc l k).filter (fun m ↦ l' ≤ m) = Finset.Icc l' k := by grind
  have hS'eq : S' = ∑ m ∈ Finset.Icc l k, if l' ≤ m then ψ m * ϖ m ^ a else 0 := by
    rw [hS', ← hfilter, Finset.sum_filter]
  have hsum : ∑ m ∈ Finset.Icc l k, ψ m * ϖ m ^ a ≤ 4 / 3 * ψ l * ϖ l' ^ a + S' := by
    calc ∑ m ∈ Finset.Icc l k, ψ m * ϖ m ^ a
        ≤ ∑ m ∈ Finset.Icc l k, (ψ m * ϖ l' ^ a + if l' ≤ m then ψ m * ϖ m ^ a else 0) :=
          Finset.sum_le_sum hpt
      _ = (∑ m ∈ Finset.Icc l k, ψ m) * ϖ l' ^ a + S' := by
          rw [Finset.sum_add_distrib, Finset.sum_mul, hS'eq]
      _ ≤ 4 / 3 * ψ l * ϖ l' ^ a + S' := by cas
  have e : (4 / 3 * ϖ l' ^ a + S' / ψ l) * ψ l = 4 / 3 * ψ l * ϖ l' ^ a + S' := by grind
  have h1 : (∑ m ∈ Finset.Icc l k, ψ m * ϖ m ^ a) / ψ l ≤ 4 / 3 * ϖ l' ^ a + S' / ψ l := by
    rw [div_le_iff₀ hψl, e]; exact hsum
  have h2 : S' / ψ l ≤ S' / ψ l' := div_le_div_of_nonneg_left hS'0 hψl' (hanti hll')
  linarith

/-- Fan sums are dominated by the weights `Wst` with constant `3`. -/
private theorem fan_sched_aux_Uwst (ψ ϖ : ℕ → ℝ) (h0 : ∀ m, 0 < ψ m ∧ 0 < ϖ m)
    (hψ : ∀ m, ψ (m + 1) ≤ 1 / 4 * ψ m) (hϖ : ∀ m, ϖ m ≤ 1 / 2 * ϖ (m + 1)) (l k' a : ℕ)
    (hlk : l ≤ k') :
    ψ l * ((∑ m ∈ Finset.Icc l (k' + 1), ψ m * ϖ m ^ a) / ψ l) ≤
      3 * ψ l * (ϖ k' ^ a + ψ (k' + 1) * ϖ (k' + 1) / (ψ k' * ϖ k') * ϖ (k' + 1) ^ a) := by
  obtain ⟨hanti, hmono, hgeom⟩ := fan_sched_aux_mono ψ ϖ h0 hψ hϖ
  have hψl := (h0 l).1
  rw [mul_div_cancel₀ _ hψl.ne', Finset.sum_Icc_succ_top (by omega)]
  have h1 : ∑ m ∈ Finset.Icc l k', ψ m * ϖ m ^ a ≤ 4 / 3 * ψ l * ϖ k' ^ a := by
    calc ∑ m ∈ Finset.Icc l k', ψ m * ϖ m ^ a ≤ ∑ m ∈ Finset.Icc l k', ψ m * ϖ k' ^ a := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (h0 m).2.le (hmono (Finset.mem_Icc.1 hm).2) a) (h0 m).1.le
      _ = (∑ m ∈ Finset.Icc l k', ψ m) * ϖ k' ^ a := by rw [Finset.sum_mul]
      _ ≤ 4 / 3 * ψ l * ϖ k' ^ a :=
          mul_le_mul_of_nonneg_right (hgeom l k') (pow_nonneg (h0 k').2.le a)
  have h2 : ψ (k' + 1) ≤ ψ l * (ψ (k' + 1) * ϖ (k' + 1) / (ψ k' * ϖ k')) := by
    rw [mul_div_assoc', le_div_iff₀ (mul_pos (h0 k').1 (h0 k').2)]
    have hψk : ψ k' ≤ ψ l := hanti hlk
    have hϖk : ϖ k' ≤ ϖ (k' + 1) := hmono (Nat.le_succ _)
    have := mul_le_mul hψk hϖk (h0 k').2.le hψl.le
    nlinarith [(h0 (k' + 1)).1]
  have h3 : ψ (k' + 1) * ϖ (k' + 1) ^ a ≤
      ψ l * (ψ (k' + 1) * ϖ (k' + 1) / (ψ k' * ϖ k')) * ϖ (k' + 1) ^ a :=
    mul_le_mul_of_nonneg_right h2 (pow_nonneg (h0 _).2.le a)
  have hc0 : 0 ≤ ψ l * (ψ (k' + 1) * ϖ (k' + 1) / (ψ k' * ϖ k')) * ϖ (k' + 1) ^ a := by
    obtain ⟨h01, h02⟩ := h0 (k' + 1); obtain ⟨h03, h04⟩ := h0 k'; positivity
  have h4 : 0 ≤ ψ l * ϖ k' ^ a := mul_nonneg hψl.le (pow_nonneg (h0 k').2.le a)
  linarith

/-- `varpi l` is comparable to `sigmaFlat l psi0 (l + 1)`. -/
theorem fan_sched_aux_sigma_psi (NStar : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpecCore NStar T) :
    ∃ C : ℝ, ∀ l, T.sigmaFlat l * T.psi0 (l + 1) ≤ C * T.varpiS l ∧
      T.varpiS l ≤ C * T.sigmaFlat l * T.psi0 (l + 1) := by
  have hgl := Tstar_le_gap_aux NStar T hT
  obtain ⟨hc₁, -, hc₂, -⟩ := fan_sched_aux_consts
  have hc₁lo : (1 / 2 : ℝ) ≤ Real.exp (-(1e-6 : ℝ) * (1 / 6)) := by cega
  have hc₁hi : Real.exp (-(1e-6 : ℝ) * (1 / 6)) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  refine ⟨8, fun l ↦ ?_⟩
  obtain ⟨ρ, hρ1, hρ2, hψ, -, hϖ⟩ := fan_sched_aux_bridge NStar T hT l
  have hρlo : 1 / 2 ≤ ρ := hc₁lo.trans hρ1
  have hρhi : ρ ≤ 2 := hρ2.trans (hc₂.trans (by linarith))
  have hρ3lo : (1 / 2 : ℝ) ^ 3 ≤ ρ ^ 3 := pow_le_pow_left₀ (by norm_num) hρlo 3
  have hρ3hi : ρ ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (by linarith) hρhi 3
  have hψ0 : 0 ≤ T.psi0 (l + 1) := by
    rw [hψ]
    exact div_nonneg (Xi_bound_aux_nonneg T.frakA T.rho hgl 0 l).1 (sq_nonneg _)
  have hX : 0 ≤ T.sigmaFlat l * T.psi0 (l + 1) := mul_nonneg (Real.sqrt_nonneg _) hψ0
  rw [hϖ]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hρ3lo hX]
  · nlinarith [mul_le_mul_of_nonneg_right hρ3hi hX]

/-- `Aflat m * psi0 (m + 1)` is positive and grows at least fourfold from one layer to the next. -/
theorem aflat_mul_psi0_le_quarter (NStar : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpecCore NStar T) (m : ℕ) :
    T.Aflat m * T.psi0 (m + 1) ≤ 1 / 4 * (T.Aflat (m + 1) * T.psi0 (m + 2)) ∧
      0 < T.Aflat (m + 1) * T.psi0 (m + 2) := by
  change T.Aflat m * T.psi0 (m + 1) ≤ 1 / 4 * (T.Aflat (m + 1) * T.psi0 (m + 1 + 1)) ∧
    0 < T.Aflat (m + 1) * T.psi0 (m + 1 + 1)
  have hgl := Tstar_le_gap_aux NStar T hT
  have hA := hgl.frakA_pos
  obtain ⟨-, -, hϖlad, -⟩ := fan_sched_aux_sched T.frakA T.rho hgl
  obtain ⟨-, hϖR⟩ := Schedule.Lm_le_pos_aux T.frakA T.rho hgl
  obtain ⟨-, hgrow, -, -, -, -⟩ := Schedule.steer_small_facts_aux T.frakA T.rho hgl
  obtain ⟨hc₁, -, hc₂, -⟩ := fan_sched_aux_consts
  have hκ : 0 < κ := hT.kpos
  obtain ⟨ρ₀, hρ₀1, -, hψ₀, -, -⟩ := fan_sched_aux_bridge NStar T hT m
  obtain ⟨ρ₁, hρ₁1, hρ₁2, hψ₁, -, -⟩ := fan_sched_aux_bridge NStar T hT (m + 1)
  have hc₁lo : (1 / 2 : ℝ) ≤ Real.exp (-(1e-6 : ℝ) * (1 / 6)) := by cega
  have hc₁hi : Real.exp (-(1e-6 : ℝ) * (1 / 6)) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  have hρ₀lo : 1 / 2 ≤ ρ₀ := hc₁lo.trans hρ₀1
  have hρ₁pos : 0 < ρ₁ := hc₁.trans_le hρ₁1
  have e : ∀ n, Schedule.psi0R T.frakA (Schedule.steerR T.frakA T.rho) (n + 1) =
      Schedule.varpiR T.frakA (Schedule.steerR T.frakA T.rho) n * T.frakA n ^ (-(1 / 2 : ℝ)) := by
    intro n; unfold Schedule.psi0R Schedule.varpiR
    rw [Nat.add_sub_cancel, mul_assoc, ← Real.rpow_add (hA n)]; norm_num
  have hhalf : ∀ n, T.frakA n * T.frakA n ^ (-(1 / 2 : ℝ)) = T.frakA n ^ (1 / 2 : ℝ) := by
    intro n
    have h := Real.rpow_add (hA n) 1 (-(1 / 2 : ℝ))
    rw [Real.rpow_one] at h
    rw [← h]; norm_num
  have hAf : ∀ n, T.Aflat n = T.frakA n / κ := by
    intro n; unfold TowerData.frakA; field_simp
  set W0 := Schedule.varpiR T.frakA (Schedule.steerR T.frakA T.rho) m
  set W1 := Schedule.varpiR T.frakA (Schedule.steerR T.frakA T.rho) (m + 1)
  have hL : T.Aflat m * T.psi0 (m + 1) = T.frakA m ^ (1 / 2 : ℝ) * W0 / (κ * ρ₀ ^ 2) := by
    rw [hAf m, hψ₀, e m, div_mul_div_comm, mul_left_comm, hhalf m]; ring
  have hR : T.Aflat (m + 1) * T.psi0 (m + 1 + 1) =
      T.frakA (m + 1) ^ (1 / 2 : ℝ) * W1 / (κ * ρ₁ ^ 2) := by
    rw [hAf (m + 1), hψ₁, e (m + 1), div_mul_div_comm, mul_left_comm, hhalf (m + 1)]; ring
  have hAmono : T.frakA m ≤ T.frakA (m + 1) := by
    have h := hgrow (m + 1) (Nat.le_add_left 1 m)
    rw [Nat.add_sub_cancel] at h
    linarith only [h, hA m]
  have hB : T.frakA m ^ (1 / 2 : ℝ) ≤ T.frakA (m + 1) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (hA m).le hAmono (by norm_num)
  have hB1 : 0 < T.frakA (m + 1) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (hA _) _
  have hW0 : 0 < W0 := hϖR m
  have hW1 : 0 < W1 := hϖR (m + 1)
  have h1 : T.frakA m ^ (1 / 2 : ℝ) * W0 ≤ T.frakA (m + 1) ^ (1 / 2 : ℝ) * (1.9e-4 * W1) :=
    mul_le_mul hB (hϖlad m) hW0.le hB1.le
  have h2 : ρ₁ ^ 2 ≤ 4 := by nlinarith
  have h3 : 1 / 4 ≤ ρ₀ ^ 2 := by nlinarith
  refine ⟨?_, by rw [hR]; positivity⟩
  rw [hL, hR, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : T.frakA m ^ (1 / 2 : ℝ) * W0 * (κ * ρ₁ ^ 2) ≤
      T.frakA (m + 1) ^ (1 / 2 : ℝ) * (1.9e-4 * W1) * (κ * 4) :=
    mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 hκ.le) (by positivity) (by positivity)
  have h5 : T.frakA (m + 1) ^ (1 / 2 : ℝ) * W1 * (κ * (1 / 4)) ≤
      T.frakA (m + 1) ^ (1 / 2 : ℝ) * W1 * (κ * ρ₀ ^ 2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hκ.le) (by positivity)
  have h6 : 0 ≤ T.frakA (m + 1) ^ (1 / 2 : ℝ) * W1 * κ := by positivity
  nlinarith

/-- `Aflat m psi0 (m + 1)` increases. -/
private theorem fan_sched_aux_aflat_psi (NStar : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpecCore NStar T) (m : ℕ) :
    T.Aflat m * T.psi0 (m + 1) ≤ T.Aflat (m + 1) * T.psi0 (m + 2) := by
  have h := aflat_mul_psi0_le_quarter NStar T hT m
  linarith [h.1, h.2]

/-- The sums `∑ psi0 varpi^a` are bounded. -/
theorem fan_sched_aux_xi_sum (NStar : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpecCore NStar T) (a : ℕ) :
    ∃ Ξ : ℝ, ∀ k, ∑ m ∈ Finset.range k, T.psi0 (m + 1) * T.varpiS m ^ a ≤ Ξ := by
  have hgl := Tstar_le_gap_aux NStar T hT
  have hsum := Schedule.Xi_summable T.frakA T.rho hgl a
  obtain ⟨hc₁, -, hc₂, -⟩ := fan_sched_aux_consts
  have hc₁hi : Real.exp (-(1e-6 : ℝ) * (1 / 6)) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  set K : ℝ := (2 : ℝ) ^ a / Real.exp (-(1e-6 : ℝ) * (1 / 6)) ^ 2
  have hK0 : 0 ≤ K := by positivity
  have hterm : ∀ n, T.psi0 (n + 1) * T.varpiS n ^ a ≤
      K * (Schedule.psi0R T.frakA (Schedule.steerR T.frakA T.rho) (n + 1) *
        Schedule.varpiR T.frakA (Schedule.steerR T.frakA T.rho) n ^ a) := by
    intro n
    obtain ⟨ρ, hρ1, hρ2, hψ, hϖ, -⟩ := fan_sched_aux_bridge NStar T hT n
    obtain ⟨-, -, hRnn⟩ := Xi_bound_aux_nonneg T.frakA T.rho hgl a n
    have hρpos : 0 < ρ := hc₁.trans_le hρ1
    have hρhi : ρ ≤ 2 := hρ2.trans (hc₂.trans (by linarith))
    have hfac : ρ ^ a / ρ ^ 2 ≤ K := by
      calc ρ ^ a / ρ ^ 2 ≤ 2 ^ a / ρ ^ 2 :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ hρpos.le hρhi a) (sq_nonneg _)
        _ ≤ 2 ^ a / Real.exp (-(1e-6 : ℝ) * (1 / 6)) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos hc₁ 2)
              (pow_le_pow_left₀ hc₁.le hρ1 2)
    rw [hψ, hϖ, mul_pow]
    calc Schedule.psi0R T.frakA (Schedule.steerR T.frakA T.rho) (n + 1) / ρ ^ 2 *
          (ρ ^ a * Schedule.varpiR T.frakA (Schedule.steerR T.frakA T.rho) n ^ a)
        = ρ ^ a / ρ ^ 2 * (Schedule.psi0R T.frakA (Schedule.steerR T.frakA T.rho) (n + 1) *
            Schedule.varpiR T.frakA (Schedule.steerR T.frakA T.rho) n ^ a) := by ring
      _ ≤ K * _ := mul_le_mul_of_nonneg_right hfac hRnn
  refine ⟨K * ∑' n, Schedule.psi0R T.frakA (Schedule.steerR T.frakA T.rho) (n + 1) *
      Schedule.varpiR T.frakA (Schedule.steerR T.frakA T.rho) n ^ a, fun k ↦ ?_⟩
  calc ∑ m ∈ Finset.range k, T.psi0 (m + 1) * T.varpiS m ^ a
      ≤ ∑ m ∈ Finset.range k, K * (Schedule.psi0R T.frakA (Schedule.steerR T.frakA T.rho) (m + 1) *
          Schedule.varpiR T.frakA (Schedule.steerR T.frakA T.rho) m ^ a) := Finset.sum_le_sum
            fun m _ ↦ hterm m
    _ = K * ∑ m ∈ Finset.range k, Schedule.psi0R T.frakA (Schedule.steerR T.frakA T.rho) (m + 1) *
          Schedule.varpiR T.frakA (Schedule.steerR T.frakA T.rho) m ^ a := by rw [Finset.mul_sum]
    _ ≤ K * ∑' n, Schedule.psi0R T.frakA (Schedule.steerR T.frakA T.rho) (n + 1) *
          Schedule.varpiR T.frakA (Schedule.steerR T.frakA T.rho) n ^ a :=
        mul_le_mul_of_nonneg_left
          (hsum.sum_le_tsum (Finset.range k) fun n _ ↦
            (Xi_bound_aux_nonneg T.frakA T.rho hgl a n).2.2) hK0

/-- Tilts and slow rates are positive. -/
theorem fan_sched_aux_pos (NStar : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpecCore NStar T) (m : ℕ) :
    0 < T.psi0 (m + 1) ∧ 0 < T.varpiS m := by
  have hgl := Tstar_le_gap_aux NStar T hT
  obtain ⟨hθ, hϖR⟩ := Schedule.Lm_le_pos_aux T.frakA T.rho hgl
  have hA := hgl.frakA_pos
  obtain ⟨hc₁, -, -, -⟩ := fan_sched_aux_consts
  obtain ⟨ρ, hρ1, -, hψ, hϖ, -⟩ := fan_sched_aux_bridge NStar T hT m
  have hρpos : 0 < ρ := hc₁.trans_le hρ1
  have hψR : 0 < Schedule.psi0R T.frakA (Schedule.steerR T.frakA T.rho) (m + 1) := by
    unfold Schedule.psi0R; exact mul_pos (hθ _) (Real.rpow_pos_of_pos (hA _) _)
  rw [hψ, hϖ]
  exact ⟨div_pos hψR (pow_pos hρpos 2), mul_pos hρpos (hϖR m)⟩

/-- A sequence halving from `n₀` on sums to at most twice its first term. -/
private theorem fan_sched_aux_geom2 (ψ : ℕ → ℝ) (n₀ : ℕ) (h0 : ∀ m, 0 ≤ ψ m)
    (hlad : ∀ m, n₀ ≤ m → ψ (m + 1) ≤ 1 / 2 * ψ m) (l k : ℕ) (hl : n₀ ≤ l) :
    ∑ m ∈ Finset.Icc l k, ψ m ≤ 2 * ψ l := by
  rcases le_or_gt l k with hlk | hlk
  · have key : ∀ k', l ≤ k' → ∑ m ∈ Finset.Icc l k', ψ m ≤ 2 * ψ l - ψ k' := by
      intro k' hk'
      induction k', hk' using Nat.le_induction with
      | base => rw [Finset.Icc_self, Finset.sum_singleton]; linarith
      | succ n hn ih =>
        rw [Finset.sum_Icc_succ_top (by omega)]
        have := hlad n (by omega)
        linarith
    have := key k hlk
    linarith [h0 k]
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    linarith [h0 l]

/-- From stage `a + 3` on, `psi0 varpi^a` decreases by at least `(1/4)^(a + 3)`. -/
private theorem fan_sched_aux_Rratio (frakA rho : ℕ → ℝ) (h : Schedule.GapLaw frakA rho) (a k : ℕ)
    (hk : a + 3 ≤ k) :
    Schedule.psi0R frakA (Schedule.steerR frakA rho) (k + 1 + 1) *
        Schedule.varpiR frakA (Schedule.steerR frakA rho) (k + 1) ^ a ≤
      (1 / 4) ^ (a + 3) * (Schedule.psi0R frakA (Schedule.steerR frakA rho) (k + 1) *
        Schedule.varpiR frakA (Schedule.steerR frakA rho) k ^ a) := by
  obtain ⟨hfloor, -, -, -, -, -⟩ := Schedule.steer_small_facts_aux frakA rho h
  have hA := h.frakA_pos
  have hρ : 0 < rho k := lt_of_lt_of_le (by norm_num) (h.rho_floor k (by omega))
  have hρ' : 0 < rho (k + 1) := lt_of_lt_of_le (by norm_num) (h.rho_floor (k + 1) (by omega))
  obtain ⟨e1, e2⟩ := Schedule.Xi_summable_form_aux frakA rho h (k + 1) (by omega)
  obtain ⟨e3, e4⟩ := Schedule.Xi_summable_form_aux frakA rho h k (by omega)
  rw [e1, e2, e3, e4, Nat.add_sub_cancel, h.mult k (by omega),
    Real.mul_rpow (hA _).le hρ.le, Real.rpow_neg hρ.le, Real.rpow_neg hρ'.le]
  have hu : 0 < rho k ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρ _
  have hv : 0 < rho (k + 1) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρ' _
  have hs : 0 ≤ frakA (k - 1) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (hA _).le _
  have hu2 : (rho k ^ (1 / 2 : ℝ)) ^ 2 = rho k := by cas
  have hv2 : (rho (k + 1) ^ (1 / 2 : ℝ)) ^ 2 = rho (k + 1) := by cas
  have hA1 : (1 : ℝ) ≤ frakA k := le_trans (by norm_num) (hfloor k)
  have hρleA : rho k ≤ frakA k := by
    rw [h.mult k (by omega)]; have := hfloor (k - 1); nlinarith
  have h16 : (16 : ℝ) ≤ frakA k := le_trans (by norm_num) (hfloor k)
  have hgap : (16 : ℝ) ^ (a + 3) * rho k ^ (a + 1) ≤ rho (k + 1) := by
    have hg := h.gap k (by omega)
    have hexp : (((2 * a + 4 : ℕ) : ℝ)) ≤ 2.5 + 3.17 * ((k : ℝ) - 1) := by
      have : (a : ℝ) + 3 ≤ k := by exact_mod_cast hk
      push_cast; linarith
    calc (16 : ℝ) ^ (a + 3) * rho k ^ (a + 1) ≤ frakA k ^ (a + 3) * frakA k ^ (a + 1) :=
          mul_le_mul (pow_le_pow_left₀ (by norm_num) h16 _) (pow_le_pow_left₀ hρ.le hρleA _)
            (by positivity) (by positivity)
      _ = frakA k ^ (((2 * a + 4 : ℕ) : ℝ)) := by
          rw [Real.rpow_natCast, ← pow_add]; congr 1; omega
      _ ≤ frakA k ^ (2.5 + 3.17 * ((k : ℝ) - 1)) := Real.rpow_le_rpow_of_exponent_le hA1 hexp
      _ ≤ Real.exp 67 * frakA k ^ (2.5 + 3.17 * ((k : ℝ) - 1)) :=
          le_mul_of_one_le_left (Real.rpow_nonneg (hA _).le _) (Real.one_le_exp (by norm_num))
      _ ≤ rho (k + 1) := hg
  have hv' : (4 : ℝ) ^ (a + 3) * (rho k ^ (1 / 2 : ℝ)) ^ (a + 1) ≤ rho (k + 1) ^ (1 / 2 : ℝ) := by
    have hx : 0 ≤ (4 : ℝ) ^ (a + 3) * (rho k ^ (1 / 2 : ℝ)) ^ (a + 1) := by positivity
    rw [← Real.sqrt_sq hx, ← Real.sqrt_sq hv.le, hv2]
    apply Real.sqrt_le_sqrt
    calc ((4 : ℝ) ^ (a + 3) * (rho k ^ (1 / 2 : ℝ)) ^ (a + 1)) ^ 2
        = ((4 : ℝ) ^ (a + 3)) ^ 2 * ((rho k ^ (1 / 2 : ℝ)) ^ 2) ^ (a + 1) := by ring
      _ = 16 ^ (a + 3) * rho k ^ (a + 1) := by rw [hu2, sq, ← mul_pow]; norm_num
      _ ≤ rho (k + 1) := hgap
  have hcore : (rho (k + 1) ^ (1 / 2 : ℝ))⁻¹ * (rho k ^ (1 / 2 : ℝ)) ^ a ≤
      (1 / 4) ^ (a + 3) * (rho k ^ (1 / 2 : ℝ))⁻¹ := by
    rw [inv_mul_le_iff₀ hv]
    have h44 : (4 : ℝ) ^ (a + 3) * (1 / 4) ^ (a + 3) = 1 := by rw [← mul_pow]; norm_num
    calc (rho k ^ (1 / 2 : ℝ)) ^ a
        = (rho k ^ (1 / 2 : ℝ)) ^ a * ((4 : ℝ) ^ (a + 3) * (1 / 4) ^ (a + 3)) *
            (rho k ^ (1 / 2 : ℝ) * (rho k ^ (1 / 2 : ℝ))⁻¹) := by grind
      _ = (4 : ℝ) ^ (a + 3) * (rho k ^ (1 / 2 : ℝ)) ^ (a + 1) *
            ((1 / 4) ^ (a + 3) * (rho k ^ (1 / 2 : ℝ))⁻¹) := by ring
      _ ≤ rho (k + 1) ^ (1 / 2 : ℝ) * ((1 / 4) ^ (a + 3) * (rho k ^ (1 / 2 : ℝ))⁻¹) :=
          mul_le_mul_of_nonneg_right hv' (by positivity)
  have hc : 0 ≤ (55.2 : ℝ) * (55.2 * frakA (k - 1) ^ (1 / 2 : ℝ)) ^ a := by positivity
  calc 55.2 * (rho (k + 1) ^ (1 / 2 : ℝ))⁻¹ *
        (55.2 * (frakA (k - 1) ^ (1 / 2 : ℝ) * rho k ^ (1 / 2 : ℝ))) ^ a
      = 55.2 * (55.2 * frakA (k - 1) ^ (1 / 2 : ℝ)) ^ a *
          ((rho (k + 1) ^ (1 / 2 : ℝ))⁻¹ * (rho k ^ (1 / 2 : ℝ)) ^ a) := by ring
    _ ≤ 55.2 * (55.2 * frakA (k - 1) ^ (1 / 2 : ℝ)) ^ a *
        ((1 / 4) ^ (a + 3) * (rho k ^ (1 / 2 : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_left hcore hc
    _ = (1 / 4) ^ (a + 3) * (55.2 * (rho k ^ (1 / 2 : ℝ))⁻¹ *
        (55.2 * frakA (k - 1) ^ (1 / 2 : ℝ)) ^ a) := by
        rw [mul_pow]; ring

/-- One step of the ratio `ψ₀ ϖ^a` down the tower halves it, given the gap law and the schedule
bridge. -/
private theorem fan_sched_aux_Tratio (T : TowerData κ Pr) (hgl : Schedule.GapLaw T.frakA T.rho)
    (hbridge : ∀ n : ℕ, ∃ ρ : ℝ, Real.exp (-(1e-6 : ℝ) * (1 / 6)) ≤ ρ ∧
      ρ ≤ Real.exp (0.123 * (1 / 6)) ∧
      T.psi0 (n + 1) = Schedule.psi0R T.frakA (Schedule.steerR T.frakA T.rho) (n + 1) / ρ ^ 2 ∧
      T.varpiS n = ρ * Schedule.varpiR T.frakA (Schedule.steerR T.frakA T.rho) n ∧
      T.varpiS n = ρ ^ 3 * (T.sigmaFlat n * T.psi0 (n + 1))) (a m : ℕ)
    (hm : a + 3 ≤ m) :
    T.psi0 (m + 1 + 1) * T.varpiS (m + 1) ^ a ≤ 1 / 2 * (T.psi0 (m + 1) * T.varpiS m ^ a) := by
  obtain ⟨hc₁, -, hc₂, -⟩ := fan_sched_aux_consts
  have hc₁lo : (1 / 2 : ℝ) ≤ Real.exp (-(1e-6 : ℝ) * (1 / 6)) := by cega
  have hc₁hi : Real.exp (-(1e-6 : ℝ) * (1 / 6)) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  obtain ⟨ρ₀, hρ₀1, hρ₀2, hψ₀, hϖ₀, -⟩ := hbridge m
  obtain ⟨ρ₁, hρ₁1, hρ₁2, hψ₁, hϖ₁, -⟩ := hbridge (m + 1)
  have hρ₀pos : 0 < ρ₀ := hc₁.trans_le hρ₀1
  have hρ₁pos : 0 < ρ₁ := hc₁.trans_le hρ₁1
  have hρ₀lo : 1 / 2 ≤ ρ₀ := hc₁lo.trans hρ₀1
  have hρ₁hi : ρ₁ ≤ 2 := hρ₁2.trans (hc₂.trans (by linarith))
  have hR := fan_sched_aux_Rratio T.frakA T.rho hgl a m hm
  obtain ⟨-, -, hF0⟩ := Xi_bound_aux_nonneg T.frakA T.rho hgl a m
  obtain ⟨-, -, hF1⟩ := Xi_bound_aux_nonneg T.frakA T.rho hgl a (m + 1)
  have e1 : T.psi0 (m + 1 + 1) * T.varpiS (m + 1) ^ a = ρ₁ ^ a / ρ₁ ^ 2 *
      (Schedule.psi0R T.frakA (Schedule.steerR T.frakA T.rho) (m + 1 + 1) *
        Schedule.varpiR T.frakA (Schedule.steerR T.frakA T.rho) (m + 1) ^ a) := by
    rw [hψ₁, hϖ₁, mul_pow, div_mul_eq_mul_div, div_mul_eq_mul_div]; ring
  have e0 : T.psi0 (m + 1) * T.varpiS m ^ a = ρ₀ ^ a / ρ₀ ^ 2 *
      (Schedule.psi0R T.frakA (Schedule.steerR T.frakA T.rho) (m + 1) *
        Schedule.varpiR T.frakA (Schedule.steerR T.frakA T.rho) m ^ a) := by
    rw [hψ₀, hϖ₀, mul_pow, div_mul_eq_mul_div, div_mul_eq_mul_div]; ring
  have hb1 : ρ₁ ^ a / ρ₁ ^ 2 ≤ 2 ^ a * 4 := by
    have h14 : (1 / 4 : ℝ) ≤ ρ₁ ^ 2 := by nlinarith
    calc ρ₁ ^ a / ρ₁ ^ 2 ≤ 2 ^ a / ρ₁ ^ 2 :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ hρ₁pos.le hρ₁hi a) (sq_nonneg _)
      _ ≤ 2 ^ a / (1 / 4) := div_le_div_of_nonneg_left (by positivity) (by norm_num) h14
      _ = 2 ^ a * 4 := by rw [div_eq_mul_inv]; norm_num
  have hb0 : (1 / 2 : ℝ) ^ a / 4 ≤ ρ₀ ^ a / ρ₀ ^ 2 := by
    have h4 : ρ₀ ^ 2 ≤ 4 := by nlinarith
    calc (1 / 2 : ℝ) ^ a / 4 ≤ (1 / 2) ^ a / ρ₀ ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h4
      _ ≤ ρ₀ ^ a / ρ₀ ^ 2 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hρ₀lo a) (sq_nonneg _)
  have hnum : (2 : ℝ) ^ a * 4 * (1 / 4) ^ (a + 3) = 1 / 4 * ((1 / 2) ^ a / 4) := by cas
  have h1 : T.psi0 (m + 1 + 1) * T.varpiS (m + 1) ^ a ≤ 2 ^ a * 4 *
      (Schedule.psi0R T.frakA (Schedule.steerR T.frakA T.rho) (m + 1 + 1) *
        Schedule.varpiR T.frakA (Schedule.steerR T.frakA T.rho) (m + 1) ^ a) := by
    rw [e1]; exact mul_le_mul_of_nonneg_right hb1 hF1
  have h2 : 2 ^ a * 4 * (Schedule.psi0R T.frakA (Schedule.steerR T.frakA T.rho) (m + 1 + 1) *
        Schedule.varpiR T.frakA (Schedule.steerR T.frakA T.rho) (m + 1) ^ a) ≤
      2 ^ a * 4 * ((1 / 4) ^ (a + 3) *
        (Schedule.psi0R T.frakA (Schedule.steerR T.frakA T.rho) (m + 1) *
        Schedule.varpiR T.frakA (Schedule.steerR T.frakA T.rho) m ^ a)) :=
    mul_le_mul_of_nonneg_left hR (by positivity)
  have h3 : (1 / 2 : ℝ) ^ a / 4 * (Schedule.psi0R T.frakA (Schedule.steerR T.frakA T.rho) (m + 1) *
        Schedule.varpiR T.frakA (Schedule.steerR T.frakA T.rho) m ^ a) ≤
          T.psi0 (m + 1) * T.varpiS m ^ a := by
    rw [e0]; exact mul_le_mul_of_nonneg_right hb0 hF0
  have hf0 : 0 ≤ T.psi0 (m + 1) * T.varpiS m ^ a := by rw [e0]; exact mul_nonneg (by positivity) hF0
  calc T.psi0 (m + 1 + 1) * T.varpiS (m + 1) ^ a
      ≤ 2 ^ a * 4 * ((1 / 4) ^ (a + 3) *
        (Schedule.psi0R T.frakA (Schedule.steerR T.frakA T.rho) (m + 1) *
          Schedule.varpiR T.frakA (Schedule.steerR T.frakA T.rho) m ^ a)) := h1.trans h2
    _ = 2 ^ a * 4 * (1 / 4) ^ (a + 3) *
        (Schedule.psi0R T.frakA (Schedule.steerR T.frakA T.rho) (m + 1) *
          Schedule.varpiR T.frakA (Schedule.steerR T.frakA T.rho) m ^ a) := by ring
    _ = 1 / 4 * ((1 / 2) ^ a / 4) *
        (Schedule.psi0R T.frakA (Schedule.steerR T.frakA T.rho) (m + 1) *
          Schedule.varpiR T.frakA (Schedule.steerR T.frakA T.rho) m ^ a) := by rw [hnum]
    _ ≤ 1 / 4 * (T.psi0 (m + 1) * T.varpiS m ^ a) := by linarith
    _ ≤ 1 / 2 * (T.psi0 (m + 1) * T.varpiS m ^ a) := by linarith

/-- The fan sums are at most a constant times `varpi l^a`. -/
theorem fan_sched_aux_Uvarpi (NStar : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpecCore NStar T) (a : ℕ) :
    ∃ C : ℝ, ∀ l k, l ≤ k → T.Ufan l k a ≤ C * T.varpiS l ^ a := by
  have hpos := fan_sched_aux_pos NStar T hT
  obtain ⟨Ξ, hΞ⟩ := fan_sched_aux_xi_sum NStar T hT a
  have hf0 : ∀ m, 0 < T.psi0 (m + 1) * T.varpiS m ^ a :=
    fun m ↦ mul_pos (hpos m).1 (pow_pos (hpos m).2 a)
  have hΞ0 : 0 ≤ Ξ := by
    have := hΞ 0
    rw [Finset.range_zero, Finset.sum_empty] at this
    exact this
  have hCl : ∀ l, 0 ≤ Ξ / (T.psi0 (l + 1) * T.varpiS l ^ a) := fun l ↦ div_nonneg hΞ0 (hf0 l).le
  refine ⟨2 + ∑ l ∈ Finset.range (a + 3), Ξ / (T.psi0 (l + 1) * T.varpiS l ^ a), fun l k _ ↦ ?_⟩
  have hS0 : 0 ≤ ∑ l ∈ Finset.range (a + 3), Ξ / (T.psi0 (l + 1) * T.varpiS l ^ a) :=
    Finset.sum_nonneg fun l _ ↦ hCl l
  have hψl := (hpos l).1
  have hϖa : 0 ≤ T.varpiS l ^ a := (pow_pos (hpos l).2 a).le
  unfold TowerData.Ufan
  rw [div_le_iff₀ hψl]
  by_cases hl : a + 3 ≤ l
  · have hg : ∑ m ∈ Finset.Icc l k, T.psi0 (m + 1) * T.varpiS m ^ a ≤
        2 * (T.psi0 (l + 1) * T.varpiS l ^ a) :=
      fan_sched_aux_geom2 (fun m ↦ T.psi0 (m + 1) * T.varpiS m ^ a) (a + 3) (fun m ↦ (hf0 m).le)
        (fun m hm ↦ fan_sched_aux_Tratio T (Tstar_le_gap_aux NStar T hT)
          (fan_sched_aux_bridge NStar T hT) a m hm) l k hl
    have hnn : 0 ≤ T.varpiS l ^ a * T.psi0 (l + 1) := mul_nonneg hϖa hψl.le
    nlinarith [mul_nonneg hS0 hnn]
  · have hsub : Finset.Icc l k ⊆ Finset.range (k + 1) := by grind
    have h1 : ∑ m ∈ Finset.Icc l k, T.psi0 (m + 1) * T.varpiS m ^ a ≤
        ∑ m ∈ Finset.range (k + 1), T.psi0 (m + 1) * T.varpiS m ^ a :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ ↦ (hf0 m).le
    have hmem : l ∈ Finset.range (a + 3) := Finset.mem_range.2 (by omega)
    have h3 : Ξ / (T.psi0 (l + 1) * T.varpiS l ^ a) ≤
        ∑ l' ∈ Finset.range (a + 3), Ξ / (T.psi0 (l' + 1) * T.varpiS l' ^ a) :=
      Finset.single_le_sum (fun l' _ ↦ hCl l') hmem
    have e : Ξ = Ξ / (T.psi0 (l + 1) * T.varpiS l ^ a) * T.varpiS l ^ a * T.psi0 (l + 1) := by grind
    calc ∑ m ∈ Finset.Icc l k, T.psi0 (m + 1) * T.varpiS m ^ a ≤ Ξ := h1.trans (hΞ (k + 1))
      _ = Ξ / (T.psi0 (l + 1) * T.varpiS l ^ a) * T.varpiS l ^ a * T.psi0 (l + 1) := e
      _ ≤ (2 + ∑ l' ∈ Finset.range (a + 3), Ξ / (T.psi0 (l' + 1) * T.varpiS l' ^ a)) *
            T.varpiS l ^ a * T.psi0 (l + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hϖa) hψl.le

/-- Every tower with the shared specification satisfies the schedule facts `FanSched`. -/
theorem fan_sched (NStar : ℝ → ℝ) (T : TowerData κ Pr) (hT : TowerSpecCore NStar T) :
    FanSched T := by
  have hgl := Tstar_le_gap_aux NStar T hT
  obtain ⟨hθ, hψlad, hϖlad, hΞlad⟩ := fan_sched_aux_sched T.frakA T.rho hgl
  obtain ⟨-, hϖR⟩ := Schedule.Lm_le_pos_aux T.frakA T.rho hgl
  have hA := hgl.frakA_pos
  obtain ⟨hc₁, -, hc₂, hc₂'⟩ := fan_sched_aux_consts
  choose ρ hρ using fan_sched_aux_bridge NStar T hT
  have hψRpos : ∀ n, 0 < Schedule.psi0R T.frakA (Schedule.steerR T.frakA T.rho) (n + 1) :=
    fun n ↦ by
    unfold Schedule.psi0R; exact mul_pos (hθ _) (Real.rpow_pos_of_pos (hA _) _)
  obtain ⟨hpos, hψq, hϖq, hΞ⟩ := fan_sched_aux_tower (fun m ↦ T.psi0 (m + 1)) T.varpiS
    (fun m ↦ Schedule.psi0R T.frakA (Schedule.steerR T.frakA T.rho) (m + 1))
    (Schedule.varpiR T.frakA (Schedule.steerR T.frakA T.rho)) ρ _ _ hc₁ hc₂ hc₂'
    (fun n ↦ ⟨(hρ n).1, (hρ n).2.1⟩) (fun n ↦ (hρ n).2.2.1) (fun n ↦ (hρ n).2.2.2.1) hψRpos hϖR
    (fun n ↦ hψlad (n + 1) (by omega)) hϖlad (fun k hk ↦ hΞlad k hk)
  have hpos' : ∀ k, 0 < T.psi0 (k + 1) ∧ 0 < T.varpiS k := hpos
  have hψq' : ∀ k, T.psi0 (k + 2) ≤ 1 / 4 * T.psi0 (k + 1) := hψq
  have hΞ' : ∀ k, 1 ≤ k → T.psi0 (k + 2) * T.varpiS (k + 1) ≤ T.psi0 (k + 1) * T.varpiS k := hΞ
  refine ⟨hpos', ⟨1 / 4, by norm_num, by norm_num, fun k _ ↦ hψq' k⟩, fun k ↦ ?_,
    ⟨1 / 2, by norm_num, by norm_num, hϖq⟩, hΞ', fun l k a h ↦ ?_, ⟨4, fun l k a b _ ↦ ?_⟩,
    ⟨3, fun l l' k a h1 h2 ↦ ?_⟩, fun l k a h ↦ ?_, ⟨3, fun l k a hk hlk ↦ ?_⟩, fun a ↦ ?_,
    fan_sched_aux_xi_sum NStar T hT, fan_sched_aux_sigma_psi NStar T hT,
      fan_sched_aux_Uvarpi NStar T hT,
    fan_sched_aux_aflat_psi NStar T hT⟩
  · have := hψq' k; have := (hpos' k).1; linarith
  · unfold TowerData.Ufan; exact (fan_sched_aux_Uown _ _ hpos l k a h).1
  · unfold TowerData.Ufan; exact fan_sched_aux_Usub _ _ hpos hψq hϖq l k a b
  · unfold TowerData.Ufan; exact fan_sched_aux_Umono _ _ hpos hψq hϖq l l' k a h1 h2
  · unfold TowerData.Ufan; exact (fan_sched_aux_Uown _ _ hpos l k a h).2
  · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    unfold TowerData.Ufan TowerData.Wst
    simp only [Nat.add_sub_cancel]
    exact fan_sched_aux_Uwst _ _ hpos hψq hϖq l k' a (by omega)
  · obtain ⟨-, hm0⟩ := Escalation.beta_tendsto_zero NStar κ T.frakA T.rho
        (fun n ↦ (T.P n).β) hgl hT.halving
    obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.1 (Filter.tendsto_atTop.1 hm0 (a : ℝ))
    refine ⟨n₀, fun l hl ↦ ?_⟩
    have h := hn₀ l hl
    have e : Escalation.m0 ((T.P l).β) = Tower.m0β (T.P l).β := rfl
    rw [e] at h
    exact_mod_cast h

/-- The stirrer angle is smooth up to every time before `Tstar`. -/
theorem bg_coeff_smooth_aux_psi_smooth (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T)
    (τ : ℝ) (hτ : τ < T.Tstar) : ContDiffOn ℝ ∞ T.ψ (Icc 0 τ) := by
  obtain ⟨hbdd, -, -, -⟩ := Tstar_le NStar Cg T hT
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, τ < T.t k₀ := by
    unfold TowerData.Tstar at hτ; exact (lt_ciSup_iff hbdd).1 hτ
  have hmono := theta_bounded_mono_aux NStar Cg T hT
  obtain ⟨hD, hrun⟩ := hT.run (k₀ + 1) (by omega)
  exact hrun.smooth.mono (Icc_subset_Icc le_rfl (hk₀.le.trans (hmono (by omega))))

/-- The base temperature and stream profiles are jointly smooth in angle, amplitude and position. -/
private theorem bg_coeff_smooth_aux_shapes (χ : R2 → ℝ) (hχ : ContDiff ℝ ∞ χ) (N₀ Θ₀ : ℝ) :
    ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × R2 ↦
      Θ₀ * Real.sin (N₀ * (-Real.sin q.1.1 * q.2 0 + Real.cos q.1.1 * q.2 1)) *
        χ ((Real.cos q.1.1 * q.2 0 + Real.sin q.1.1 * q.2 1) • e 0 +
           (-Real.sin q.1.1 * q.2 0 + Real.cos q.1.1 * q.2 1) • e 1)) ∧
    ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × R2 ↦
      -(q.1.2 / N₀ ^ 2) * Real.cos (N₀ * (-Real.sin q.1.1 * q.2 0 + Real.cos q.1.1 * q.2 1)) *
        χ ((Real.cos q.1.1 * q.2 0 + Real.sin q.1.1 * q.2 1) • e 0 +
           (-Real.sin q.1.1 * q.2 0 + Real.cos q.1.1 * q.2 1) • e 1)) := by
  have hx0 : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × R2 ↦ q.2 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hx1 : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × R2 ↦ q.2 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hb : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × R2 ↦ q.1.1) := contDiff_fst.comp contDiff_fst
  have hΩ : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × R2 ↦ q.1.2) := contDiff_snd.comp contDiff_fst
  have hcos := Real.contDiff_cos.comp hb
  have hsin := Real.contDiff_sin.comp hb
  have hl1 : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × R2 ↦
      Real.cos q.1.1 * q.2 0 + Real.sin q.1.1 * q.2 1) :=
    (hcos.mul hx0).add (hsin.mul hx1)
  have hl2 : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × R2 ↦
      -Real.sin q.1.1 * q.2 0 + Real.cos q.1.1 * q.2 1) :=
    (hsin.neg.mul hx0).add (hcos.mul hx1)
  have hrot : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × R2 ↦
      (Real.cos q.1.1 * q.2 0 + Real.sin q.1.1 * q.2 1) • (e 0 : R2) +
        (-Real.sin q.1.1 * q.2 0 + Real.cos q.1.1 * q.2 1) • (e 1 : R2)) :=
    (hl1.smul contDiff_const).add (hl2.smul contDiff_const)
  have hχ' := hχ.comp hrot
  have hph : ContDiff ℝ ∞ (fun q : (ℝ × ℝ) × R2 ↦
      N₀ * (-Real.sin q.1.1 * q.2 0 + Real.cos q.1.1 * q.2 1)) :=
    contDiff_const.mul hl2
  exact ⟨(contDiff_const.mul (Real.contDiff_sin.comp hph)).mul hχ',
    ((hΩ.div_const _).neg.mul (Real.contDiff_cos.comp hph)).mul hχ'⟩

/-- The base temperature, vorticity and velocity are jointly smooth in time and space before
`Tstar`. -/
theorem bg_coeff_smooth_aux_base_jointSmooth (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T)
    (τ : ℝ) (hτ0 : 0 < τ) (hτ : τ < T.Tstar) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.θL 0 z.1 z.2) (Icc 0 τ ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.omL 0 z.1 z.2) (Icc 0 τ ×ˢ univ) ∧
    ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.uL 0 z.1 z.2 i) (Icc 0 τ ×ˢ univ) := by
  have hψ := bg_coeff_smooth_aux_psi_smooth NStar Cg T hT τ hτ
  have hΩ := base_time_rows_aux_Om0_smooth T τ hτ0 hψ
  obtain ⟨hGθ, hGΨ⟩ := bg_coeff_smooth_aux_shapes Pr.χ0 Pr.hχ.smooth T.base.N0 T.base.Theta0
  have hcurve : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ (((T.ψ z.1, T.Om0 z.1) : ℝ × ℝ), z.2))
      (Icc 0 τ ×ˢ univ) := by
    have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.ψ z.1) (Icc 0 τ ×ˢ univ) :=
      hψ.comp contDiffOn_fst (fun z hz ↦ hz.1)
    have h2 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.Om0 z.1) (Icc 0 τ ×ˢ univ) :=
      hΩ.comp contDiffOn_fst (fun z hz ↦ hz.1)
    exact (h1.prodMk h2).prodMk contDiffOn_snd
  have hθ : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.θL 0 z.1 z.2) (Icc 0 τ ×ˢ univ) := by
    refine (hGθ.comp_contDiffOn hcurve).congr (fun z hz ↦ ?_)
    have hz0 : 0 ≤ z.1 := hz.1.1
    change T.θL 0 z.1 z.2 = _
    rw [hT.base.theta0 z.1 hz0 z.2, base_time_rows_aux_inner, base_time_rows_aux_rot]
    rfl
  set Ψt : ℝ × R2 → ℝ := fun z ↦ -(T.Om0 z.1 / T.base.N0 ^ 2) *
      Real.cos (T.base.N0 * (-Real.sin (T.ψ z.1) * z.2 0 + Real.cos (T.ψ z.1) * z.2 1)) *
        Pr.χ0 ((Real.cos (T.ψ z.1) * z.2 0 + Real.sin (T.ψ z.1) * z.2 1) • e 0 +
          (-Real.sin (T.ψ z.1) * z.2 0 + Real.cos (T.ψ z.1) * z.2 1) • e 1)
  have hΨ : ContDiffOn ℝ ∞ Ψt (Icc 0 τ ×ˢ univ) := hGΨ.comp_contDiffOn hcurve
  have hbase : ∀ t, T.basePsi t = fun y ↦ Ψt (t, y) := by
    intro t; funext y
    change -(T.Om0 t / T.base.N0 ^ 2) * Real.cos (inner ℝ (T.xi 0 t) y) *
        Pr.χ0 (rot (-(T.ψ t)) y) = _
    rw [base_time_rows_aux_inner, base_time_rows_aux_rot]
  have hgrad := (Kit.fderiv_slice_contDiffOn (fun t y ↦ Ψt (t, y)) 0 τ hΨ).2
  have hpd : ∀ j : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pd j (fun y ↦ Ψt (z.1, y)) z.2)
      (Icc 0 τ ×ˢ univ) :=
    fun j ↦ (ContinuousLinearMap.apply ℝ ℝ (e j)).contDiff.comp_contDiffOn hgrad
  have hu : ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.uL 0 z.1 z.2 i) (Icc 0 τ ×ˢ univ) := by
    intro i
    have hform : ∀ z ∈ Icc 0 τ ×ˢ (univ : Set R2), T.uL 0 z.1 z.2 i =
        (-(pd 1 (fun y ↦ Ψt (z.1, y)) z.2)) * (e 0 : R2) i + (pd 0 (fun y ↦ Ψt (z.1, y)) z.2) *
          (e 1 : R2) i := by
      intro z hz
      rw [hT.base.u0 z.1 hz.1.1 z.2, hbase z.1]
      simp only [perpGrad, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ((((hpd 1).neg).mul contDiffOn_const).add ((hpd 0).mul contDiffOn_const)).congr hform
  have hω : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ T.omL 0 z.1 z.2) (Icc 0 τ ×ˢ univ) := by
    have hg1 := (Kit.fderiv_slice_contDiffOn (fun t y ↦ T.uL 0 t y 1) 0 τ (hu 1)).2
    have hg0 := (Kit.fderiv_slice_contDiffOn (fun t y ↦ T.uL 0 t y 0) 0 τ (hu 0)).2
    have hp1 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pd 0 (fun y ↦ T.uL 0 z.1 y 1) z.2)
        (Icc 0 τ ×ˢ univ) :=
      (ContinuousLinearMap.apply ℝ ℝ (e 0)).contDiff.comp_contDiffOn hg1
    have hp0 : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ pd 1 (fun y ↦ T.uL 0 z.1 y 0) z.2)
        (Icc 0 τ ×ˢ univ) :=
      (ContinuousLinearMap.apply ℝ ℝ (e 1)).contDiff.comp_contDiffOn hg0
    refine (hp1.sub hp0).congr (fun z hz ↦ ?_)
    rw [hT.base.om0 z.1 hz.1.1 z.2]
    rfl
  exact ⟨hθ, hω, hu⟩

/-- The stirrer speed is smooth and agrees with the derivative within `[0, T₂]`. -/
theorem bg_coeff_smooth_aux_steer (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T)
    (T₂ : ℝ) (hT0 : 0 < T₂) (hT₂ : T₂ < T.Tstar) :
    ContDiffOn ℝ ∞ (derivWithin T.ψ (Icc 0 T₂)) (Icc 0 T₂) ∧
    ∀ s ∈ Ico 0 T₂, deriv T.ψ s = derivWithin T.ψ (Icc 0 T₂) s := by
  have hψ := bg_coeff_smooth_aux_psi_smooth NStar Cg T hT T₂ hT₂
  have hU : UniqueDiffOn ℝ (Icc 0 T₂) := uniqueDiffOn_Icc hT0
  refine ⟨((contDiffOn_infty_iff_derivWithin hU).1 hψ).2, fun s hs ↦ ?_⟩
  rcases eq_or_lt_of_le hs.1 with h0 | hpos
  · subst h0
    have ht1 : 0 < T.t 1 := by
      have h := (hT.state 1 le_rfl).1.t_mono (show (0 : ℕ) ∈ {i | i ≤ 1} by simp)
        (show 1 ∈ {i | i ≤ 1} by simp) (by omega)
      rwa [(hT.state 1 le_rfl).1.t_zero] at h
    have hrest := hT.base.rest.2
    have hgerm : derivWithin T.ψ (Icc 0 T₂) 0 = derivWithin T.ψ (Icc 0 (T.t 1)) 0 := by
      apply derivWithin_congr_set
      filter_upwards [Iio_mem_nhds (lt_min hT0 ht1)] with s hs
      show s ∈ Icc 0 T₂ ↔ s ∈ Icc 0 (T.t 1)
      have hs' := lt_min_iff.1 (mem_Iio.1 hs)
      exact ⟨fun h ↦ ⟨h.1, hs'.2.le⟩, fun h ↦ ⟨h.1, hs'.1.le⟩⟩
    rw [hgerm, hrest]
    by_cases hd : DifferentiableAt ℝ T.ψ 0
    · rw [← hd.derivWithin (uniqueDiffOn_Icc ht1 0 ⟨le_rfl, ht1.le⟩), hrest]
    · exact deriv_zero_of_not_differentiableAt hd
  · have hd : DifferentiableAt ℝ T.ψ s :=
      ((hψ.differentiableOn (by simp)) s ⟨hs.1, hs.2.le⟩).differentiableAt (Icc_mem_nhds hpos hs.2)
    exact (hd.derivWithin (hU s ⟨hs.1, hs.2.le⟩)).symm

/-- Each layer switched on at its entry time is jointly smooth up to `t k₂`. -/
theorem bg_coeff_smooth_aux_layer_cut (NStar Cg : ℝ → ℝ)
    (hNuni : ∀ β : ℝ, 0 < β → Layer.NthrUniform Pr β (Cg β) ≤ NStar β)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) (l : ℕ) (hl : 1 ≤ l) (k₂ : ℕ) (hk₂ : 2 ≤ k₂)
    (hlk : l ≤ k₂) :
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.tIn l ≤ z.1 then T.θL l z.1 z.2 else 0)
      (Iic (T.t k₂) ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.tIn l ≤ z.1 then T.omL l z.1 z.2 else 0)
      (Iic (T.t k₂) ×ˢ univ) ∧
    ∀ c : Fin 2, ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ if T.tIn l ≤ z.1 then T.uL l z.1 z.2 c else 0)
      (Iic (T.t k₂) ×ˢ univ) := by
  have hmono := theta_bounded_mono_aux NStar Cg T hT
  have hI : T.t k₂ ∈ T.I k₂ := ⟨le_rfl, hmono (by omega)⟩
  obtain ⟨-, -, ⟨R, hKin, hAmp, K, hS4, hG, -⟩, -⟩ := hT.older k₂ (by omega) (T.t k₂) hI l hl hlk
  obtain ⟨hD, hrun⟩ := hT.run (k₂ - 1) (by omega)
  have hk : k₂ - 1 + 1 = k₂ := by omega
  have hreal : ∀ s ∈ Icc (T.tIn l) (T.t k₂), ∀ x,
      T.θL l s x = thetaLayer Pr (T.P l) R (T.N (l - 1)) s x ∧
      T.omL l s x = omegaLayer Pr (T.P l) R (T.N (l - 1)) s x ∧
      T.uL l s x = uLayer Pr (T.P l) R (T.N (l - 1)) s x := by
    have h := hrun.realised l hl (by omega)
    rw [hk] at h
    exact h R hKin
  have hl0 : l ≠ 0 := by omega
  have hN : Layer.NthrUniform Pr (T.P l).β (Cg (T.P l).β) ≤ (T.P l).N := by
    have h := hT.thresholds l hl
    unfold TowerData.N at h; rw [ite_eq_right hl0] at h
    exact (hNuni _ (T.P l).β_pos).trans h
  obtain ⟨-, hθ, hω, hu⟩ :=
    nthrUniform_spec Pr (T.P l).β (Cg (T.P l).β) (T.P l) rfl hN R K (T.N (l - 1)) hG hS4 hAmp
  refine ⟨hθ.congr (fun z hz ↦ ?_), hω.congr (fun z hz ↦ ?_), fun c ↦ ?_⟩
  · change (if T.tIn l ≤ z.1 then T.θL l z.1 z.2 else 0) =
        (if T.tIn l ≤ z.1 then thetaLayer Pr (T.P l) R (T.N (l - 1)) z.1 z.2 else 0)
    split_ifs with h
    · exact (hreal z.1 ⟨h, hz.1⟩ z.2).1
    · rfl
  · change (if T.tIn l ≤ z.1 then T.omL l z.1 z.2 else 0) =
        (if T.tIn l ≤ z.1 then omegaLayer Pr (T.P l) R (T.N (l - 1)) z.1 z.2 else 0)
    split_ifs with h
    · exact (hreal z.1 ⟨h, hz.1⟩ z.2).2.1
    · rfl
  · refine (hu c).congr (fun z hz ↦ ?_)
    change (if T.tIn l ≤ z.1 then T.uL l z.1 z.2 c else 0) =
        (if T.tIn l ≤ z.1 then uLayer Pr (T.P l) R (T.N (l - 1)) z.1 z.2 c else 0)
    split_ifs with h
    · rw [(hreal z.1 ⟨h, hz.1⟩ z.2).2.2]
    · rfl

/-- The parking times strictly increase. -/
theorem bg_coeff_smooth_aux_tlt (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T) (j : ℕ) :
    T.t j < T.t (j + 1) :=
  (hT.state (j + 1) (by omega)).1.t_mono (show j ∈ {i | i ≤ j + 1} from Nat.le_succ j)
    (show j + 1 ∈ {i | i ≤ j + 1} from le_refl (j + 1)) (Nat.lt_succ_self j)

end SolutionConstruction
end BoussinesqBlowup
