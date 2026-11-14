/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.OverTiltCertF
public import BoussinesqBlowup.Original.Num.CheckP
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Calculus.Deriv.Prod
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
# The dressed over-tilt field

The over-tilt window with the dressing: `C' = Φ + η`, `Φ' = (1 + ε₁) G W` and
`r' = -(1 + ε₃)(β - 1) W - (1 + ε₂) r² / (e + C²)`, with the four perturbations after the
auxiliaries. `otOmOK` checks that a perturbation box contains the additive box `|η| ≤ ηbar`,
`|εᵢ| ≤ εbar`, and `overTilt_solvesP` says that a dressed over-tilt trajectory solves the dressed
field while `Θ` and `C` stay positive. `theta_C_pos_of_barrier` proves that positivity from barriers
by continuation. The dressed chunks of the HB and HS families are checked against this field.
-/

public section

noncomputable section

open Real Set Filter Topology

namespace BoussinesqBlowup.Num

open ReducedSystem

/-- The dressed factored window field in `(C, Φ, r)`, with `η`, `ε₁`, `ε₂`, `ε₃` in slots 10 to 13.
-/
@[expose] def otRhs3P : Fin 3 → Expr := fun i ↦
  [Expr.add (Expr.var 1) (Expr.var 10),
   Expr.mul (Expr.add (Expr.const 1) (Expr.var 11)) (Expr.mul otGE otWE),
   Expr.sub (Expr.neg (Expr.mul (Expr.add (Expr.const 1) (Expr.var 13)) (Expr.mul (Expr.add
        (Expr.mul (Expr.sub (Expr.mul (Expr.var 0) (Expr.var 4)) (Expr.const 1))
          (Expr.sub (Expr.const 1) (Expr.var 8)))
        (Expr.mul otBtE (Expr.var 8))) otWE)))
     (Expr.mul (Expr.add (Expr.const 1) (Expr.var 12))
       (Expr.div (Expr.sqr (Expr.var 2)) (Expr.add (Expr.var 3) (Expr.sqr (Expr.var 0)))))].getD
         i.val (Expr.const 0)

/-- The dressed window field as `PFieldData`, with four perturbations. -/
abbrev otField3P (tab : List HCell) : PFieldData :=
  { toFieldData := ⟨3, 4, 3, otRhs3P, otAux tab⟩, nPert := 4 }

/-- The real meaning of `otField3P`, with parameter condition `0 < e ≤ 1/10000` and `D > 0`. -/
@[expose]
def otSem3P (tab : List HCell) (hs : TableSound tab) : FieldSem (otField3P tab).toFieldData where
  pOK p := 0 < p 0 ∧ p 0 ≤ 1 / 10000 ∧ 0 < p 3
  auxR u p k := otAuxR u (p 3) k.val
  auxR' u p k := otAuxR' u (p 3) k.val
  aux_hasDeriv p _ k u := otAuxR_hasDerivAt (p 3) k.val u
  aux_sound p P _ hP U arr harr u hu k :=
    otAux_sound tab hs (p 3) P (hP 3) U arr harr u hu k.val k.isLt

/-- The perturbations of a dressing along a window trajectory: `η` at `(s_v + u, C)`, then `ε₁`,
`ε₂`, `ε₃`. -/
def otOmega (d : Dressing) (y : ℝ → St) (sv u : ℝ) : Fin 4 → ℝ := fun j ↦
  [d.η (sv + u) (y (sv + u)).C, d.ε₁ (sv + u), d.ε₂ (sv + u), d.ε₃ (sv + u)].getD j.val 0

/-- A four-entry perturbation box contains `[-ηbar, ηbar]` and three times `[-εbar, εbar]`. -/
@[expose] def otOmOK (Om : Array FixedInterval) (εbar ηbar : ℚ) : Bool :=
  decide (Om.size = 4 ∧
    (Om.getD 0 ⟨0, 0⟩).lo ≤ (FixedInterval.const (-ηbar)).lo ∧ (FixedInterval.const ηbar).hi ≤
      (Om.getD 0 ⟨0, 0⟩).hi ∧
    (Om.getD 1 ⟨0, 0⟩).lo ≤ (FixedInterval.const (-εbar)).lo ∧ (FixedInterval.const εbar).hi ≤
      (Om.getD 1 ⟨0, 0⟩).hi ∧
    (Om.getD 2 ⟨0, 0⟩).lo ≤ (FixedInterval.const (-εbar)).lo ∧ (FixedInterval.const εbar).hi ≤
      (Om.getD 2 ⟨0, 0⟩).hi ∧
    (Om.getD 3 ⟨0, 0⟩).lo ≤ (FixedInterval.const (-εbar)).lo ∧ (FixedInterval.const εbar).hi ≤
      (Om.getD 3 ⟨0, 0⟩).hi)

/-- An interval whose ends lie beyond `FixedInterval.const (-q)` and `FixedInterval.const q`
contains every `x` with `|x| ≤ q`. -/
private theorem otOmOK_sound_aux {x : ℝ} {q : ℚ} {I : FixedInterval} (hx : |x| ≤ (q : ℝ))
    (hlo : I.lo ≤ (FixedInterval.const (-q)).lo) (hhi : (FixedInterval.const q).hi ≤ I.hi) :
      FixedInterval.mem x I := by
  have h1 := FixedInterval.mem_const (-q)
  have h2 := FixedInterval.mem_const q
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  unfold FixedInterval.mem at h1 h2 ⊢
  push_cast at h1 h2
  have hlo' : ((I.lo : ℤ) : ℝ) ≤ (((FixedInterval.const (-q)).lo : ℤ) : ℝ) := by exact_mod_cast hlo
  have hhi' : ((((FixedInterval.const q).hi) : ℤ) : ℝ) ≤ ((I.hi : ℤ) : ℝ) := by exact_mod_cast hhi
  constructor
  · nlinarith [h1.1]
  · nlinarith [h2.2]
/-- Soundness of `otOmOK`: for a dressing in the additive box, the perturbations along any
trajectory lie in the box at every time. -/
theorem otOmOK_sound (Om : Array FixedInterval) (εbar ηbar : ℚ) (hOm : otOmOK Om εbar ηbar = true)
    {d : Dressing} (hd : d.InAdditiveBox (εbar : ℝ) (ηbar : ℝ)) (y : ℝ → St) (sv u : ℝ) :
    ∀ j : Fin 4, FixedInterval.mem (otOmega d y sv u j) (Om.getD j ⟨0, 0⟩) := by
  simp only [otOmOK, decide_eq_true_eq] at hOm
  obtain ⟨-, h0l, h0h, h1l, h1h, h2l, h2h, h3l, h3h⟩ := hOm
  have hη : |d.η (sv + u) (y (sv + u)).C| ≤ (ηbar : ℝ) := by
    rw [Dressing.η, hd.lam]
    simpa using hd.eta (sv + u)
  intro j
  fin_cases j
  · exact otOmOK_sound_aux (by simpa [otOmega] using hη) h0l h0h
  · exact otOmOK_sound_aux (by simpa [otOmega] using hd.eps1 (sv + u)) h1l h1h
  · exact otOmOK_sound_aux (by simpa [otOmega] using hd.eps2 (sv + u)) h2l h2h
  · exact otOmOK_sound_aux (by simpa [otOmega] using hd.eps3 (sv + u)) h3l h3h

/-- A dressed over-tilt trajectory solves the dressed window field in local time on `(0, b - s_v)`,
as long as `Θ` and `C` stay positive on `[s_v, b]`. -/
theorem overTilt_solvesP (tab : List HCell) (hs : TableSound tab) {ψ₀ σv D sv b : ℝ}
    {xv : St} {y : ℝ → St}
    {d : Dressing} (hy : IsFlatOverTiltTrajectory ψ₀ σv D sv d xv y)
    (hb : b ∈ Ioc sv (sv + D)) (hΘ : ∀ s ∈ Icc sv b, 0 < (y s).Θ)
    (hC : ∀ s ∈ Icc sv b, 0 < (y s).C) :
    (∀ i, ContinuousOn (yB y sv i) (Icc 0 (b - sv))) ∧
    (∀ i, ∀ u ∈ Ioo 0 (b - sv), HasDerivAt (yB y sv i)
      (prhsR (otSem3P tab hs) i u (fun j ↦ yB y sv j u) (otParams ψ₀ σv D) (otOmega d y sv u))
        u) := by
  obtain ⟨_, hyc, hyd⟩ := hy
  have hIcc : Icc sv b ⊆ Icc sv (sv + D) := Icc_subset_Icc le_rfl hb.2
  have hIoo : Ioo sv b ⊆ Ioo sv (sv + D) := Ioo_subset_Ioo le_rfl hb.2
  have hCc : ContinuousOn (fun s ↦ (y s).C) (Icc sv b) :=
    ((continuous_apply 0).comp_continuousOn hyc).mono hIcc
  have hΦc : ContinuousOn (fun s ↦ (y s).Φ) (Icc sv b) :=
    ((continuous_apply 1).comp_continuousOn hyc).mono hIcc
  have hΘc : ContinuousOn (fun s ↦ (y s).Θ) (Icc sv b) :=
    ((continuous_apply 2).comp_continuousOn hyc).mono hIcc
  have hVc : ContinuousOn (fun s ↦ (y s).V) (Icc sv b) :=
    ((continuous_apply 3).comp_continuousOn hyc).mono hIcc
  have hrc : ContinuousOn (fun s ↦ (y s).V / (y s).Θ) (Icc sv b) :=
    hVc.div hΘc fun s hs ↦ (hΘ s hs).ne'
  have hCd : ∀ t ∈ Ioo sv b, HasDerivAt (fun s ↦ (y s).C) ((y t).Φ + d.η t (y t).C) t := by
    intro t ht
    have := (hasDerivAt_pi.1 (hyd t (hIoo ht))) 0
    simpa [flatOverTiltField, St.C] using this
  have hΦd : ∀ t ∈ Ioo sv b, HasDerivAt (fun s ↦ (y s).Φ)
      ((1 + d.ε₁ t) * (flatBeta ψ₀ σv D (t - sv) (y t).C /
        otDen ψ₀ (flatBeta ψ₀ σv D (t - sv) (y t).C - 1) (y t).C)) t := by
    intro t ht
    have := (hasDerivAt_pi.1 (hyd t (hIoo ht))) 1
    simpa [flatOverTiltField, St.Φ] using this
  have hΘd : ∀ t ∈ Ioo sv b,
      HasDerivAt (fun s ↦ (y s).Θ) ((1 + d.ε₂ t) * ((y t).V / feedDen ψ₀ (y t).C)) t := by
    intro t ht
    have := (hasDerivAt_pi.1 (hyd t (hIoo ht))) 2
    simpa [flatOverTiltField, St.Θ] using this
  have hVd : ∀ t ∈ Ioo sv b, HasDerivAt (fun s ↦ (y s).V)
      ((1 + d.ε₃ t) * ((y t).C * (1 - flatBeta ψ₀ σv D (t - sv) (y t).C) /
        otDen ψ₀ (flatBeta ψ₀ σv D (t - sv) (y t).C - 1) (y t).C * (y t).Θ)) t := by
    intro t ht
    have := (hasDerivAt_pi.1 (hyd t (hIoo ht))) 3
    simpa [flatOverTiltField, St.V] using this
  have hrd : ∀ t ∈ Ioo sv b, HasDerivAt (fun s ↦ (y s).V / (y s).Θ)
      ((1 + d.ε₃ t) * ((y t).C * (1 - flatBeta ψ₀ σv D (t - sv) (y t).C) /
        otDen ψ₀ (flatBeta ψ₀ σv D (t - sv) (y t).C - 1) (y t).C)
        - (1 + d.ε₂ t) * (((y t).V / (y t).Θ) ^ 2 / feedDen ψ₀ (y t).C)) t := by
    intro t ht
    have hΘne := (hΘ t (Ioo_subset_Icc_self ht)).ne'
    have hm : feedDen ψ₀ (y t).C ≠ 0 := by
      unfold feedDen
      have := hC t (Ioo_subset_Icc_self ht)
      positivity
    refine ((hVd t ht).div (hΘd t ht) hΘne).congr_deriv ?_
    field_simp
  have hmap : MapsTo (fun u : ℝ ↦ sv + u) (Icc 0 (b - sv)) (Icc sv b) :=
    fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hmap' : ∀ u ∈ Ioo (0 : ℝ) (b - sv), sv + u ∈ Ioo sv b :=
    fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hcont : ContinuousOn (fun u : ℝ ↦ sv + u) (Icc 0 (b - sv)) :=
    (continuous_const.add continuous_id).continuousOn
  constructor
  · intro i
    fin_cases i
    · exact hCc.comp hcont hmap
    · exact hΦc.comp hcont hmap
    · exact hrc.comp hcont hmap
  · intro i u hu
    have hs := hmap' u hu
    have e0 : sv + u - sv = u := add_sub_cancel_left sv u
    have hCpos : 0 < (y (sv + u)).C := hC _ (Ioo_subset_Icc_self hs)
    have hβ : flatBeta ψ₀ σv D u (y (sv + u)).C =
        otBeta (tan ψ₀ / ψ₀) σv D u (y (sv + u)).C (otH1 u) (otH2 D u) :=
          flatBeta_eq_otBeta _ _ _ _ _
    have hden : otDen ψ₀ (otBeta (tan ψ₀ / ψ₀) σv D u (y (sv + u)).C (otH1 u) (otH2 D u) - 1)
        (y (sv + u)).C =
        otDenNF (ψ₀ ^ 2) (y (sv + u)).C
          (otBeta (tan ψ₀ / ψ₀) σv D u (y (sv + u)).C (otH1 u) (otH2 D u)) :=
      otDen_flat _ _ _
    obtain ⟨f1, f2⟩ := ot_factored_eq (ψ₀ ^ 2) (tan ψ₀ / ψ₀) σv D u (y (sv + u)).C
      ((y (sv + u)).V / (y (sv + u)).Θ) (otH1 u) (otH2 D u) hCpos
    unfold otPhiDot at f1
    unfold otRDot at f2
    have f2' := sub_left_injective f2
    fin_cases i
    · refine ((hCd _ hs).comp_const_add sv u).congr_deriv ?_
      simp [prhsR, penv, FieldSem.env, otRhs3P, evalR, yB, otOmega, PFieldData.pBase]
    · refine ((hΦd _ hs).comp_const_add sv u).congr_deriv ?_
      rw [e0, hβ, hden, f1]
      simp [prhsR, penv, FieldSem.env, otRhs3P, otGE, otWE, otBtE, evalR, yB, otSem3P,
          otAuxR, otParams,
        otOmega, PFieldData.pBase]
    · refine ((hrd _ hs).comp_const_add sv u).congr_deriv ?_
      rw [e0, hβ, hden, f2']
      simp [prhsR, penv, FieldSem.env, otRhs3P, otGE, otWE, otBtE, evalR, yB, otSem3P,
          otAuxR, otParams,
        otOmega, PFieldData.pBase, feedDen]

/-- If on every initial part of the window where `Θ` and `C` are positive the barriers
`C ≥ Cmin > 0` and `r ≥ -K` hold, then `Θ` and `C` are positive on the whole window, for a dressing
with `εbar < 1`. -/
theorem theta_C_pos_of_barrier {ψ₀ σv D sv εbar ηbar Cmin K : ℝ} {xv : St}
    {y : ℝ → St} {d : Dressing}
    (hd : d.InAdditiveBox εbar ηbar) (hε : εbar < 1) (hxC : 0 < xv.C) (hxΘ : 0 < xv.Θ)
    (hCmin : 0 < Cmin) (hK : 0 ≤ K) (hy : IsFlatOverTiltTrajectory ψ₀ σv D sv d xv y)
    (hbar : ∀ b ∈ Ioc sv (sv + D), (∀ s ∈ Icc sv b, 0 < (y s).Θ ∧ 0 < (y s).C) →
      ∀ s ∈ Icc sv b, Cmin ≤ (y s).C ∧ -K ≤ (y s).V / (y s).Θ) :
    ∀ s ∈ Icc sv (sv + D), 0 < (y s).Θ ∧ 0 < (y s).C := by
  obtain ⟨hy0, hyc, hyd⟩ := hy
  have hΘc : ContinuousOn (fun s ↦ (y s).Θ) (Icc sv (sv + D)) :=
    (continuous_apply 2).comp_continuousOn hyc
  have hCc : ContinuousOn (fun s ↦ (y s).C) (Icc sv (sv + D)) :=
    (continuous_apply 0).comp_continuousOn hyc
  have hΘd : ∀ t ∈ Ioo sv (sv + D),
      HasDerivAt (fun s ↦ (y s).Θ) ((1 + d.ε₂ t) * ((y t).V / feedDen ψ₀ (y t).C)) t := by
    intro t ht
    have h := (hasDerivAt_pi.1 (hyd t ht)) 2
    rw [(flatOverTiltField_lipschitz_apply_aux ψ₀ σv D sv d t (y t)).2.2.1] at h
    exact h
  have hCmin2 : 0 < Cmin ^ 2 := by positivity
  have hε2 : ∀ t, 0 ≤ 1 + d.ε₂ t ∧ 1 + d.ε₂ t ≤ 2 := by
    intro t
    have h := hd.eps2 t
    rw [abs_le] at h
    constructor <;> linarith [h.1, h.2]
  have hgron : ∀ b ∈ Ioc sv (sv + D), (∀ s ∈ Icc sv b, 0 < (y s).Θ ∧ 0 < (y s).C) →
      ∀ s ∈ Icc sv b, xv.Θ * Real.exp (-(2 * K * (s - sv) / Cmin ^ 2)) ≤ (y s).Θ := by
    intro b hb hgood
    have hbarb := hbar b hb hgood
    have hbI : Icc sv b ⊆ Icc sv (sv + D) := Icc_subset_Icc le_rfl hb.2
    have hE : ∀ s, HasDerivAt (fun s ↦ Real.exp (2 * K * (s - sv) / Cmin ^ 2))
        (Real.exp (2 * K * (s - sv) / Cmin ^ 2) * (2 * K / Cmin ^ 2)) s := by
      intro s
      have h1 : HasDerivAt (fun s ↦ 2 * K * (s - sv) / Cmin ^ 2) (2 * K / Cmin ^ 2) s := by
        have := (((hasDerivAt_id s).sub_const sv).const_mul (2 * K)).div_const (Cmin ^ 2)
        simpa using this
      exact h1.exp
    have hfc : ContinuousOn (fun s ↦ (y s).Θ * Real.exp (2 * K * (s - sv) / Cmin ^ 2)) (Icc sv b) :=
      (hΘc.mono hbI).mul (fun s _ ↦ (hE s).continuousAt.continuousWithinAt)
    have hfmono : MonotoneOn (fun s ↦ (y s).Θ * Real.exp (2 * K * (s - sv) / Cmin ^ 2))
        (Icc sv b) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc sv b) hfc
        (f' := fun s ↦ (1 + d.ε₂ s) * ((y s).V / feedDen ψ₀ (y s).C) *
          Real.exp (2 * K * (s - sv) / Cmin ^ 2)
          + (y s).Θ * (Real.exp (2 * K * (s - sv) / Cmin ^ 2) * (2 * K / Cmin ^ 2))) ?_ ?_
      · intro s hs
        rw [interior_Icc] at hs
        have hs' : s ∈ Ioo sv (sv + D) := ⟨hs.1, lt_of_lt_of_le hs.2 hb.2⟩
        exact ((hΘd s hs').mul (hE s)).hasDerivWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hsI : s ∈ Icc sv b := Ioo_subset_Icc_self hs
        obtain ⟨hΘs, hCs⟩ := hgood s hsI
        obtain ⟨hCm, hrs⟩ := hbarb s hsI
        have hm : Cmin ^ 2 ≤ feedDen ψ₀ (y s).C := by
          unfold feedDen
          nlinarith [sq_nonneg ψ₀, hCmin]
        have hmpos : 0 < feedDen ψ₀ (y s).C := lt_of_lt_of_le hCmin2 hm
        have hV : -(K * (y s).Θ) ≤ (y s).V := by
          have := (le_div_iff₀ hΘs).mp hrs
          linarith
        have hEpos : 0 < Real.exp (2 * K * (s - sv) / Cmin ^ 2) := Real.exp_pos _
        have hq : -(K * (y s).Θ) / Cmin ^ 2 ≤ (y s).V / feedDen ψ₀ (y s).C := by
          have h1 : -(K * (y s).Θ) / feedDen ψ₀ (y s).C ≤ (y s).V / feedDen ψ₀ (y s).C :=
            div_le_div_of_nonneg_right hV hmpos.le
          have h2 : K * (y s).Θ / feedDen ψ₀ (y s).C ≤ K * (y s).Θ / Cmin ^ 2 :=
            div_le_div_of_nonneg_left (mul_nonneg hK hΘs.le) hCmin2 hm
          rw [neg_div] at h1 ⊢
          linarith
        obtain ⟨he0, he2⟩ := hε2 s
        have hKΘ : 0 ≤ K * (y s).Θ / Cmin ^ 2 := div_nonneg (mul_nonneg hK hΘs.le) hCmin2.le
        have h3 : (1 + d.ε₂ s) * (-(K * (y s).Θ) / Cmin ^ 2) ≤
            (1 + d.ε₂ s) * ((y s).V / feedDen ψ₀ (y s).C) :=
          mul_le_mul_of_nonneg_left hq he0
        have h4 : -(2 * (K * (y s).Θ / Cmin ^ 2)) ≤ (1 + d.ε₂ s) * (-(K * (y s).Θ) / Cmin ^ 2) := by
          rw [neg_div]
          nlinarith
        have : 0 ≤ (1 + d.ε₂ s) * ((y s).V / feedDen ψ₀ (y s).C) +
            (y s).Θ * (2 * K / Cmin ^ 2) := by
          have e : (y s).Θ * (2 * K / Cmin ^ 2) = 2 * (K * (y s).Θ / Cmin ^ 2) := by ring
          rw [e]
          linarith
        have := mul_nonneg this hEpos.le
        nlinarith
    intro s hs
    have h := hfmono (left_mem_Icc.2 hb.1.le) hs hs.1
    simp only [sub_self, mul_zero, zero_div, Real.exp_zero, mul_one] at h
    rw [hy0] at h
    have hEpos : 0 < Real.exp (2 * K * (s - sv) / Cmin ^ 2) := Real.exp_pos _
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hEpos]
    exact h
  set L := xv.Θ * Real.exp (-(2 * K * D / Cmin ^ 2))
  have hLpos : 0 < L := mul_pos hxΘ (Real.exp_pos _)
  have hgoodΘ : ∀ b ∈ Ioc sv (sv + D), (∀ s ∈ Icc sv b, 0 < (y s).Θ ∧ 0 < (y s).C) →
      L ≤ (y b).Θ := by
    intro b hb hgood
    have h := hgron b hb hgood b (right_mem_Icc.2 hb.1.le)
    refine le_trans ?_ h
    apply mul_le_mul_of_nonneg_left _ hxΘ.le
    apply Real.exp_le_exp.mpr
    have : 2 * K * (b - sv) / Cmin ^ 2 ≤ 2 * K * D / Cmin ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith [hb.2]) (by linarith))
        hCmin2.le
    linarith
  have hgoodC : ∀ b ∈ Ioc sv (sv + D), (∀ s ∈ Icc sv b, 0 < (y s).Θ ∧ 0 < (y s).C) →
      Cmin ≤ (y b).C :=
    fun b hb hgood ↦ (hbar b hb hgood b (right_mem_Icc.2 hb.1.le)).1
  by_contra hcon
  push Not at hcon
  obtain ⟨s₀, hs₀, hbad₀⟩ := hcon
  set S := (Icc sv (sv + D) ∩ (fun s ↦ (y s).Θ) ⁻¹' (Iic 0)) ∪
      (Icc sv (sv + D) ∩ (fun s ↦ (y s).C) ⁻¹' (Iic 0))
  have hSc : IsClosed S :=
    (hΘc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).union
      (hCc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
  have hSne : S.Nonempty := by
    by_cases h : (y s₀).Θ ≤ 0
    · exact ⟨s₀, Or.inl ⟨hs₀, h⟩⟩
    · exact ⟨s₀, Or.inr ⟨hs₀, hbad₀ (lt_of_not_ge h)⟩⟩
  have hSsub : S ⊆ Icc sv (sv + D) := by
    rintro s (hs | hs) <;> exact hs.1
  have hSbdd : BddBelow S := ⟨sv, fun s hs ↦ (hSsub hs).1⟩
  set t := sInf S
  have htS : t ∈ S := hSc.csInf_mem hSne hSbdd
  have htI : t ∈ Icc sv (sv + D) := hSsub htS
  have hbadt : (y t).Θ ≤ 0 ∨ (y t).C ≤ 0 := by
    rcases htS with h | h
    · exact Or.inl h.2
    · exact Or.inr h.2
  have hsvt : sv < t := by
    rcases eq_or_lt_of_le htI.1 with h | h
    · exfalso
      rw [← h, hy0] at hbadt
      rcases hbadt with h1 | h1 <;> linarith
    · exact h
  have hbefore : ∀ s ∈ Ico sv t, 0 < (y s).Θ ∧ 0 < (y s).C := by
    intro s hs
    by_contra hneg
    have hsI : s ∈ Icc sv (sv + D) := ⟨hs.1, le_trans hs.2.le htI.2⟩
    have hsS : s ∈ S := by
      by_cases h : (y s).Θ ≤ 0
      · exact Or.inl ⟨hsI, h⟩
      · push Not at h
        have hC : (y s).C ≤ 0 := by
          by_contra hC'
          exact hneg ⟨h, lt_of_not_ge hC'⟩
        exact Or.inr ⟨hsI, hC⟩
    have := csInf_le hSbdd hsS
    linarith [hs.2]
  have hevΘ : ∀ᶠ b in 𝓝[<] t, L ≤ (y b).Θ := by
    filter_upwards [Ioo_mem_nhdsLT hsvt] with b hb
    exact hgoodΘ b ⟨hb.1, le_trans hb.2.le htI.2⟩ (fun s hs ↦
        hbefore s ⟨hs.1, lt_of_le_of_lt hs.2 hb.2⟩)
  have hevC : ∀ᶠ b in 𝓝[<] t, Cmin ≤ (y b).C := by
    filter_upwards [Ioo_mem_nhdsLT hsvt] with b hb
    exact hgoodC b ⟨hb.1, le_trans hb.2.le htI.2⟩ (fun s hs ↦
        hbefore s ⟨hs.1, lt_of_le_of_lt hs.2 hb.2⟩)
  have hsubI : Ioo sv t ⊆ Icc sv (sv + D) := fun s hs ↦ ⟨hs.1.le, le_trans hs.2.le htI.2⟩
  have htendΘ : Tendsto (fun s ↦ (y s).Θ) (𝓝[<] t) (𝓝 ((y t).Θ)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hsvt]
    exact (hΘc t htI).tendsto.mono_left (nhdsWithin_mono _ hsubI)
  have htendC : Tendsto (fun s ↦ (y s).C) (𝓝[<] t) (𝓝 ((y t).C)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hsvt]
    exact (hCc t htI).tendsto.mono_left (nhdsWithin_mono _ hsubI)
  have h1 := ge_of_tendsto htendΘ hevΘ
  have h2 := ge_of_tendsto htendC hevC
  rcases hbadt with h | h <;> linarith

end BoussinesqBlowup.Num
