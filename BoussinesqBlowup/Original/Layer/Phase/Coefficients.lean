/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Analysis.PolynomialTransport.Bounds
import BoussinesqBlowup.Original.Basic

public import BoussinesqBlowup.Original.Layer.Objects
import BoussinesqBlowup.Analysis.PolynomialTransport.Truncation
import BoussinesqBlowup.Analysis.Kit
public import BoussinesqBlowup.Analysis.PolynomialTransport.Bounds.MovingFrame
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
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
import Mathlib.RingTheory.SimpleRing.Principal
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
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.Sheaves.Presheaf
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Oddness, wave vector and coefficients of the transported phase

Under the hypotheses `KinBoundsHyp` of Lemma 4.3, the transported phase `R.X t` of a layer is odd
(`X_neg`), since the background velocity and the initial phase `phaseDatum B M` are. Its wave
vector obeys `ξ' = -(B.D t)ᵀ ξ` (`hasDerivWithinAt_xiN`) and so equals `Φ(t_in, t)ᵀ seedDir`
(`xiN_eq_adjoint_propagator`). Its coefficients grow at most polynomially in the deformation bound,
the length of the stage and the Taylor bounds of the background (`exists_abs_Xt_coeff_le`),
measured with the disc norms `hnorm` and `hnormV`. Derivative bounds for monomials and for the part
of an odd polynomial of degree at least 2 (`abs_mixedPartial_nonlin_part_le`) prepare the phase
hypotheses. The stage hypotheses `S4Hyp` of Proposition 4.9 imply `KinBoundsHyp`
(`S4Hyp.kinBoundsHyp`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Layer

open PDE

/-- The sup of `|p|` over the closed unit disc, for a polynomial `p` in the coefficient format
`Analysis.Poly M`. -/
@[expose] def hnorm {M : ℕ} (p : Analysis.Poly M) : ℝ :=
  sSup ((fun x ↦ |Analysis.Poly.eval p x|) '' Metric.closedBall (0 : R2) 1)

/-- The sup over the closed unit disc of the two components of the degree `i` homogeneous part of
the Taylor expansion of `U` at the origin, the larger of the two. -/
@[expose] def hnormV (i : ℕ) (U : R2 → R2) : ℝ :=
  max (sSup ((fun x ↦ |Analysis.velHomog i U x 0|) '' Metric.closedBall (0 : R2) 1))
    (sSup ((fun x ↦ |Analysis.velHomog i U x 1|) '' Metric.closedBall (0 : R2) 1))

/-- A `C^i` bound `P` on a component of `U` on the ball of radius 2 bounds each of its Taylor
coefficients `vjet U m p q` of total order at most `i` by `P`. First step of
`hnormV_le_of_cnormOn`. -/
theorem hnormV_le_of_cnormOn_aux1 (i : ℕ) (U : R2 → R2) (P : ℝ) (hP : 0 ≤ P) (m : Fin 2)
    (h : Analysis.cnormOn (Metric.ball (0 : R2) 2) i (fun x ↦ U x m) ≤ ENNReal.ofReal P)
    (p q : ℕ) (hpq : p + q ≤ i) : |Analysis.vjet U m p q| ≤ P := by
  unfold Analysis.vjet Analysis.mixedPartial
  set w := List.replicate p (0 : Fin 2) ++ List.replicate q (1 : Fin 2)
  have hw : w.length ≤ i := by simp [w, hpq]
  have h0 : (0 : R2) ∈ Metric.ball (0 : R2) 2 := Metric.mem_ball_self (by norm_num)
  have h1 : (‖iteratedPartialDeriv w (fun x ↦ U x m) 0‖₊ : ℝ≥0∞)
      ≤ Analysis.cnormOn (Metric.ball (0 : R2) 2) i (fun x ↦ U x m) := by
    unfold Analysis.cnormOn
    exact le_iSup₂_of_le w hw (le_iSup₂_of_le 0 h0 le_rfl)
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (h1.trans h)
  rw [ENNReal.toReal_ofReal hP] at h2
  simpa only [ENNReal.coe_toReal, coe_nnNorm, Real.norm_eq_abs] using h2

/-- Under the same `C^i` bound, the degree `i` homogeneous Taylor part of a component of `U` is at
most `(i + 1) P` on the closed unit disc. Second step of `hnormV_le_of_cnormOn`. -/
private theorem hnormV_le_of_cnormOn_aux2 (i : ℕ) (U : R2 → R2) (P : ℝ) (hP : 0 ≤ P) (m : Fin 2)
    (h : Analysis.cnormOn (Metric.ball (0 : R2) 2) i (fun x ↦ U x m) ≤ ENNReal.ofReal P)
    (x : R2) (hx : x ∈ Metric.closedBall (0 : R2) 1) :
    |∑ p ∈ Finset.range (i + 1), Analysis.vjet U m p (i - p) * (x 0) ^ p * (x 1) ^ (i - p) /
        ((Nat.factorial p : ℝ) * (Nat.factorial (i - p) : ℝ))| ≤ (i + 1) * P := by
  have hxn : ‖x‖ ≤ 1 := by simpa using hx
  have hx0 : |x 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x 0).trans hxn
  have hx1 : |x 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x 1).trans hxn
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ p ∈ Finset.range (i + 1),
      |Analysis.vjet U m p (i - p) * (x 0) ^ p * (x 1) ^ (i - p) /
        ((Nat.factorial p : ℝ) * (Nat.factorial (i - p) : ℝ))| ≤ P := by
    intro p hp
    have hpi : p + (i - p) ≤ i := by grind
    have hv := hnormV_le_of_cnormOn_aux1 i U P hP m h p (i - p) hpi
    have hf : (1 : ℝ) ≤ (Nat.factorial p : ℝ) * (Nat.factorial (i - p) : ℝ) := by
      have h1 : (1 : ℝ) ≤ Nat.factorial p := by exact_mod_cast Nat.factorial_pos p
      have h2 : (1 : ℝ) ≤ Nat.factorial (i - p) := by exact_mod_cast Nat.factorial_pos (i - p)
      nlinarith
    have hfpos : (0 : ℝ) < (Nat.factorial p : ℝ) * (Nat.factorial (i - p) : ℝ) := by linarith
    rw [abs_div, abs_of_pos hfpos, div_le_iff₀ hfpos, abs_mul, abs_mul, abs_pow, abs_pow]
    have ha : |x 0| ^ p ≤ 1 := pow_le_one₀ (abs_nonneg _) hx0
    have hb : |x 1| ^ (i - p) ≤ 1 := pow_le_one₀ (abs_nonneg _) hx1
    calc |Analysis.vjet U m p (i - p)| * |x 0| ^ p * |x 1| ^ (i - p) ≤ P * 1 * 1 := by
          gcongr
      _ ≤ P * ((Nat.factorial p : ℝ) * (Nat.factorial (i - p) : ℝ)) := by nlinarith
  calc ∑ p ∈ Finset.range (i + 1), |Analysis.vjet U m p (i - p) * (x 0) ^ p * (x 1) ^ (i - p) /
        ((Nat.factorial p : ℝ) * (Nat.factorial (i - p) : ℝ))|
      ≤ ∑ _ ∈ Finset.range (i + 1), P := Finset.sum_le_sum hterm
    _ = (i + 1) * P := by simp

/-- A bound `P` on the `C^i` norm of both components of `U` on the ball of radius 2 gives
`hnormV i U ≤ (i + 1) P`. -/
theorem hnormV_le_of_cnormOn (i : ℕ) (U : R2 → R2) (P : ℝ) (hP : 0 ≤ P)
    (h : ∀ m : Fin 2, Analysis.cnormOn (Metric.ball (0 : R2) 2) i
      (fun x ↦ U x m) ≤ ENNReal.ofReal P) :
    hnormV i U ≤ (i + 1) * P := by
  have hiP : 0 ≤ ((i : ℝ) + 1) * P := by positivity
  unfold hnormV
  refine max_le ?_ ?_
  · refine Real.sSup_le ?_ hiP
    rintro _ ⟨x, hx, rfl⟩
    have := hnormV_le_of_cnormOn_aux2 i U P hP 0 (h 0) x hx
    simpa [Analysis.velHomog] using this
  · refine Real.sSup_le ?_ hiP
    rintro _ ⟨x, hx, rfl⟩
    have := hnormV_le_of_cnormOn_aux2 i U P hP 1 (h 1) x hx
    simpa [Analysis.velHomog] using this

/-- The hypotheses of Lemma 4.3 for the kinematics `R` of a layer: the background is well formed,
the flow propagator is bounded by `γ ≥ 1`, the Taylor data of the background velocity of degrees 2
to `M` are bounded by `P ≥ 1`, and the stage lasts at most `T`. -/
structure KinBoundsHyp {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B)
    (γ P T : ℝ) : Prop where
  /-- The background is well formed (`Background.WellFormed`). -/
  wf : B.WellFormed
  /-- The flow propagator `Φ(t, s)` of the linearised background has norm at most `γ` on the
  stage. -/
  deform : ∀ s ∈ Icc B.tIn B.τ, ∀ t ∈ Icc B.tIn B.τ, ‖R.Phi t s‖ ≤ γ
  /-- The deformation bound `γ` is at least 1. -/
  one_le_γ : 1 ≤ γ
  /-- For degrees `2 ≤ i ≤ M`, the homogeneous Taylor parts of the background velocity satisfy
  `hnormV i (B.U t) ≤ P`. -/
  gauge : ∀ t ∈ Icc B.tIn B.τ, ∀ i : ℕ, 2 ≤ i → i ≤ M → hnormV i (B.U t) ≤ P
  /-- Every Taylor coefficient of the background velocity of total order between 2 and `M` is at
  most `P` in absolute value. -/
  gaugeJet : ∀ t ∈ Icc B.tIn B.τ, ∀ (m : Fin 2) (p q : ℕ), 2 ≤ p + q → p + q ≤ M →
    |Analysis.vjet (B.U t) m p q| ≤ P
  /-- The Taylor bound `P` is at least 1. -/
  one_le_P : 1 ≤ P
  /-- The stage `[t_in, τ]` has length at most `T`. -/
  era : B.τ - B.tIn ≤ T

/-- The stage hypotheses give the hypotheses `KinBoundsHyp` of Lemma 4.3 with `γ = γ*`,
`P = (M + 1) K.P ^ (M + 1)` and era `K.Tera`. -/
theorem S4Hyp.kinBoundsHyp {κ : ℝ} {B : Background} {p : LayerParams} {R : RecipeKin κ p.M B}
    {K : S4Const} (hS : S4Hyp R p K) :
    KinBoundsHyp R p.gammaStar (((p.M : ℝ) + 1) * K.P ^ (p.M + 1)) K.Tera := by
  have hwf := hS.wf
  have htIn : B.tIn ∈ Icc B.tIn B.τ := left_mem_Icc.2 hwf.tIn_lt.le
  have hγ1 : 1 ≤ p.gammaStar := by
    have h1 := hS.deform B.tIn htIn B.tIn htIn
    rwa [R.flow.init B.tIn htIn, ContinuousLinearMap.norm_id] at h1
  have hP1 : 1 ≤ K.P := K.P_one
  have hPM1 : 1 ≤ K.P ^ (p.M + 1) := one_le_pow₀ hP1
  have hMk : ∀ k ≤ p.M, k ≤ p.m0 + 2 + (p.M + 1) * (2 * p.M + 2) := by grind
  have hPk : ∀ k ≤ p.M, K.P ^ (k + 1) ≤ K.P ^ (p.M + 1) :=
    fun k hk ↦ pow_le_pow_right₀ hP1 (by omega)
  refine ⟨hwf, hS.deform, hγ1, ?_, ?_, ?_, hS.eraLength⟩
  · intro t ht i _h2i hiM
    have hcomp : ∀ m : Fin 2, Analysis.cnormOn (Metric.ball (0 : R2) 2) i (fun x ↦ B.U t x m) ≤
        ENNReal.ofReal (K.P ^ (p.M + 1)) := fun m ↦
      (hS.taylorU t ht m i (hMk i hiM)).trans (ENNReal.ofReal_le_ofReal (hPk i hiM))
    have hiR : (i : ℝ) ≤ p.M := by exact_mod_cast hiM
    calc hnormV i (B.U t) ≤ ((i : ℝ) + 1) * K.P ^ (p.M + 1) :=
          hnormV_le_of_cnormOn i (B.U t) _ (by positivity) hcomp
      _ ≤ ((p.M : ℝ) + 1) * K.P ^ (p.M + 1) := by gcongr
  · intro t ht m a b _h2 hM
    have h := hnormV_le_of_cnormOn_aux1 (a + b) (B.U t) (K.P ^ (a + b + 1)) (by positivity) m
      (hS.taylorU t ht m (a + b) (hMk _ hM)) a b le_rfl
    calc |Analysis.vjet (B.U t) m a b| ≤ K.P ^ (a + b + 1) := h
      _ ≤ K.P ^ (p.M + 1) := hPk _ hM
      _ = 1 * K.P ^ (p.M + 1) := (one_mul _).symm
      _ ≤ ((p.M : ℝ) + 1) * K.P ^ (p.M + 1) := by gcongr; linarith
  · calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ ((p.M : ℝ) + 1) * K.P ^ (p.M + 1) :=
        mul_le_mul (by linarith) hPM1 zero_le_one (by positivity)

/-- For a function `G` of time and space differentiable within `S × ℝ²`, the spatial partial
derivative `∂ᵢ G(t, ·)` at `x` is the derivative within `S × ℝ²` of `G` in the direction `(0, eᵢ)`.
Used by `phase_exists_aux2`. -/
private theorem phase_exists_aux1 {S : Set ℝ} {G : ℝ × R2 → ℝ} {t : ℝ} {x : R2}
    (hG : DifferentiableWithinAt ℝ G (S ×ˢ (univ : Set R2)) (t, x)) (ht : t ∈ S) (i : Fin 2) :
    ∂[i] (fun y ↦ G (t, y)) x =
      fderivWithin ℝ G (S ×ˢ (univ : Set R2)) (t, x) ((0 : ℝ),
        EuclideanSpace.single i (1 : ℝ)) := by
  have hF := hG.hasFDerivWithinAt
  have hmaps : MapsTo (fun y : R2 ↦ (t, y)) (univ : Set R2) (S ×ˢ (univ : Set R2)) :=
    fun y _ ↦ ⟨ht, mem_univ y⟩
  have h := hF.comp x ((hasFDerivAt_prodMk_right t x).hasFDerivWithinAt (s := univ)) hmaps
  rw [hasFDerivWithinAt_univ] at h
  have h2 : HasFDerivAt (fun y ↦ G (t, y))
      ((fderivWithin ℝ G (S ×ˢ (univ : Set R2)) (t, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ R2)) x := h
  unfold PDE.partialDeriv
  rw [h2.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]

/-- Spatial partial derivatives of every order of a function smooth on `S × ℝ²` are again smooth on
`S × ℝ²`, when `S` has unique derivatives. Used by `phase_exists_aux3`. -/
private theorem phase_exists_aux2 {S : Set ℝ} (hS : UniqueDiffOn ℝ S) :
    ∀ (w : List (Fin 2)) (F : ℝ × R2 → ℝ), ContDiffOn ℝ ∞ F (S ×ˢ (univ : Set R2)) →
      ContDiffOn ℝ ∞ (fun q : ℝ × R2 ↦ iteratedPartialDeriv w (fun y ↦ F (q.1, y)) q.2)
        (S ×ˢ (univ : Set R2))
  | [], _, hF => hF
  | i :: w, F, hF => by
      have hU : UniqueDiffOn ℝ (S ×ˢ (univ : Set R2)) := hS.prod uniqueDiffOn_univ
      have ih : ContDiffOn ℝ ∞ (fun q : ℝ × R2 ↦ iteratedPartialDeriv w (fun y ↦ F (q.1, y)) q.2)
          (S ×ˢ (univ : Set R2)) := phase_exists_aux2 hS w F hF
      have hG' := ((contDiffOn_infty_iff_fderivWithin hU).1 ih).2
      have hGa : ContDiffOn ℝ ∞ (fun q : ℝ × R2 ↦
          fderivWithin ℝ (fun q : ℝ × R2 ↦ iteratedPartialDeriv w (fun y ↦ F (q.1, y)) q.2)
            (S ×ˢ (univ : Set R2)) q ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))) (S ×ˢ
              (univ : Set R2)) :=
        hG'.clm_apply contDiffOn_const
      refine hGa.congr ?_
      rintro ⟨t, x⟩ hq
      have ht : t ∈ S := (mem_prod.1 hq).1
      have hd : DifferentiableWithinAt ℝ
          (fun q : ℝ × R2 ↦ iteratedPartialDeriv w (fun y ↦ F (q.1, y)) q.2)
          (S ×ˢ (univ : Set R2)) (t, x) := (ih.differentiableOn (by simp)) (t, x) hq
      exact phase_exists_aux1 hd ht i

/-- The Taylor coefficients of every order `k` of the velocity of a well formed background depend
continuously on time on the stage (`Analysis.JetsContinuousOn`), the regularity the truncated
transport equation needs. -/
theorem phase_exists_aux3 (B : Background) (hB : B.WellFormed) (k : ℕ) :
    Analysis.JetsContinuousOn k B.U (Icc B.tIn B.τ) := by
  intro m p q _
  have hS : UniqueDiffOn ℝ (Icc B.tIn B.τ) := uniqueDiffOn_Icc hB.tIn_lt
  have hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2 m) (Icc B.tIn B.τ ×ˢ (univ : Set R2)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) m).contDiff.comp_contDiffOn hB.smoothU).congr
      (fun z _ ↦ rfl)
  have h := (phase_exists_aux2 hS
    (List.replicate p (0 : Fin 2) ++ List.replicate q (1 : Fin 2)) _ hF).continuousOn
  have hmaps : MapsTo (fun t : ℝ ↦ (t, (0 : R2))) (Icc B.tIn B.τ)
      (Icc B.tIn B.τ ×ˢ (univ : Set R2)) :=
    fun t ht ↦ ⟨ht, mem_univ _⟩
  exact h.comp (continuousOn_id.prodMk continuousOn_const) hmaps

/-- At each time of the stage, each component of the velocity of a well formed background is `C^n`
in space for every `n`. -/
theorem contDiff_U_component (B : Background) (hB : B.WellFormed) (t : ℝ) (ht : t ∈ Icc B.tIn B.τ)
    (m : Fin 2) (n : ℕ) : ContDiff ℝ n (fun x ↦ B.U t x m) := by
  have hF : ContDiffOn ℝ ∞ (fun z : ℝ × R2 ↦ B.U z.1 z.2 m) (Icc B.tIn B.τ ×ˢ (univ : Set R2)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) m).contDiff.comp_contDiffOn hB.smoothU).congr
      (fun z _ ↦ rfl)
  have hmaps : MapsTo (fun x : R2 ↦ (t, x)) (univ : Set R2) (Icc B.tIn B.τ ×ˢ (univ : Set R2)) :=
    fun x _ ↦ ⟨ht, mem_univ _⟩
  have h2 : ContDiffOn ℝ ∞ (fun x : R2 ↦ B.U t x m) (univ : Set R2) :=
    hF.comp (contDiffOn_const.prodMk contDiffOn_id) hmaps
  exact (contDiffOn_univ.1 h2).of_le (by exact_mod_cast le_top)

/-- The initial phase `phaseDatum B M`, the linear form `⟨seedDir, x⟩`, has no homogeneous part of
even degree. -/
theorem phaseDatum_homog_even_eq_zero (B : Background) (M : ℕ) :
    ∀ n : ℕ, Even n → (phaseDatum B M).homog n = 0 := by
  intro n hn
  unfold phaseDatum
  refine Analysis.D3_1_odd_even_jets M _ ?_ ?_ n hn
  · unfold Analysis.linForm
    exact ((contDiff_const.mul (Analysis.contDiff_coord 0)).add
      (contDiff_const.mul (Analysis.contDiff_coord 1)))
  · intro x
    simp only [Analysis.linForm, PiLp.neg_apply]
    ring

/-- The transported phase `R.Xt t` has no homogeneous part of even degree at any time of the stage,
because the background velocity is odd and the initial phase is linear. Part of Lemma 4.3. -/
theorem Xt_homog_even_eq_zero {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B)
    (hB : B.WellFormed) :
    ∀ t ∈ Icc B.tIn B.τ, ∀ n : ℕ, Even n → (R.Xt t).homog n = 0 := by
  have ht0 : B.tIn ∈ Icc B.tIn B.τ := ⟨le_rfl, hB.tIn_lt.le⟩
  have hodd : Analysis.OddVelocity B.U (Icc B.tIn B.τ) := by
    intro t ht m x
    change B.U t (-x) m = -(B.U t x m)
    rw [hB.oddU t ht x, PiLp.neg_apply]
  have hs : ∀ t ∈ Icc B.tIn B.τ, ∀ m : Fin 2, ContDiff ℝ M (fun x ↦ B.U t x m) :=
    fun t ht m ↦ contDiff_U_component B hB t ht m M
  have hu : Analysis.JetsContinuousOn (min M M) B.U (Icc B.tIn B.τ) := by
    simpa using phase_exists_aux3 B hB M
  have hdat : ∀ n : ℕ, Even n → (R.Xt B.tIn).homog n = 0 := by
    rw [R.phase.datum]
    exact phaseDatum_homog_even_eq_zero B M
  exact Analysis.LA5_c M M B.U B.tIn B.τ B.tIn ht0 hodd hs hu R.Xt R.phase.solves hdat

/-- The transported phase `R.X t` is an odd function of `x` at every time of the stage. Part of
Lemma 4.3. -/
theorem X_neg {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B) (hB : B.WellFormed) :
    ∀ t ∈ Icc B.tIn B.τ, ∀ x : R2, R.X t (-x) = -R.X t x := by
  intro t ht x
  exact Analysis.LA5_c_eval_odd M (R.Xt t) (Xt_homog_even_eq_zero R hB t ht) x

/-- At the start time the wave vector `xiN Xt t_in` of a transported phase of degree `M ≥ 1` is
`seedDir`. -/
theorem xiN_tIn_eq_seedDir (B : Background) (M : ℕ) (hM : 1 ≤ M) (Xt : ℝ → Analysis.Poly M)
    (hX : IsTransportedPhase B M Xt) :
    xiN Xt B.tIn = B.seedDir := by
  unfold xiN
  rw [hX.datum]
  unfold phaseDatum Analysis.Poly.linVec
  ext i
  fin_cases i <;> simp [Analysis.jet_linForm, hM]

/-- At each time of the stage the velocity of a well formed background is smooth in space. -/
theorem contDiff_U (B : Background) (hB : B.WellFormed) (t : ℝ) (ht : t ∈ Icc B.tIn B.τ) :
    ContDiff ℝ ∞ (B.U t) := by
  have hmaps : MapsTo (fun x : R2 ↦ (t, x)) (univ : Set R2) (Icc B.tIn B.τ ×ˢ (univ : Set R2)) :=
    fun x _ ↦ ⟨ht, mem_univ _⟩
  have h2 : ContDiffOn ℝ ∞ (fun x : R2 ↦ B.U t x) (univ : Set R2) :=
    hB.smoothU.comp (contDiffOn_const.prodMk contDiffOn_id) hmaps
  exact contDiffOn_univ.1 h2

/-- The linear field of the Jacobian of `B.U t` at the origin is minus the adjoint of `B.D t`. -/
theorem linField_jacobianAtZero_eq_neg_adjoint (B : Background) (t : ℝ)
    (hd : DifferentiableAt ℝ (B.U t) 0)
    (ξ : R2) : Analysis.linField (Analysis.jacobianAtZero (B.U t)) ξ =
      -(ContinuousLinearMap.adjoint (B.D t) ξ) := by
  have hJ : ∀ i j : Fin 2, Analysis.jacobianAtZero (B.U t) i j = (B.D t (e j)) i := by
    intro i j
    have hcomp : (fun y ↦ B.U t y i) =
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i) ∘ (B.U t) := rfl
    unfold Analysis.jacobianAtZero PDE.partialDeriv Background.D
    rw [hcomp, fderiv_comp _ (ContinuousLinearMap.differentiableAt _) hd,
        ContinuousLinearMap.fderiv]
    rfl
  have hc : ∀ i : Fin 2, (ContinuousLinearMap.adjoint (B.D t) ξ) i = inner ℝ (B.D t (e i)) ξ := by
    intro i
    have h1 := EuclideanSpace.inner_single_left (𝕜 := ℝ) i (1 : ℝ)
        (ContinuousLinearMap.adjoint (B.D t) ξ)
    simp only [map_one, one_mul] at h1
    rw [← h1, ContinuousLinearMap.adjoint_inner_right]
    rfl
  ext i
  fin_cases i <;>
    simp [Analysis.linField, hJ, hc, PiLp.inner_apply, Fin.sum_univ_two, PiLp.neg_apply] <;> ring

/-- The linear part of the transport field, read from the Jacobian of `B.U t` at the origin, sends
`ξ` to `-(B.D t)ᵀ ξ`. -/
theorem linField_jacobianAtZero_U (B : Background) (hB : B.WellFormed) (t : ℝ)
    (ht : t ∈ Icc B.tIn B.τ) (ξ : R2) :
    Analysis.linField (Analysis.jacobianAtZero (B.U t)) ξ =
      -(ContinuousLinearMap.adjoint (B.D t) ξ) :=
  linField_jacobianAtZero_eq_neg_adjoint B t
    ((contDiff_U B hB t ht).differentiable (by simp)).differentiableAt ξ

/-- The wave vector of a transported phase of degree `M ≥ 1` obeys `ξ' = -(B.D t)ᵀ ξ` on the stage,
the law of a plane wave in a linear flow. Part of Lemma 4.3. -/
theorem hasDerivWithinAt_xiN (B : Background) (hB : B.WellFormed) (M : ℕ) (hM : 1 ≤ M)
    (Xt : ℝ → Analysis.Poly M)
    (hX : IsTransportedPhase B M Xt) :
    ∀ t ∈ Icc B.tIn B.τ, HasDerivWithinAt (fun s ↦ xiN Xt s)
      (-(ContinuousLinearMap.adjoint (B.D t) (xiN Xt t))) (Icc B.tIn B.τ) t := by
  intro t ht
  have h0 : ∀ s ∈ Icc B.tIn B.τ, B.U s 0 = 0 := by
    intro s hs
    have h := hB.oddU s hs 0
    rw [neg_zero] at h
    have h2 : (2 : ℝ) • B.U s 0 = 0 := by rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel _
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have h := Analysis.LA6_linVec M M hM hM B.U (Icc B.tIn B.τ) h0 Xt hX.solves t ht
  rw [linField_jacobianAtZero_U B hB t ht] at h
  exact h

/-- The velocity gradient `B.D t` at the origin of a well formed background is continuous in time on
the stage. -/
theorem continuousOn_D (B : Background) (hB : B.WellFormed) :
    ContinuousOn (fun t ↦ B.D t) (Icc B.tIn B.τ) := by
  have hU : UniqueDiffOn ℝ (Icc B.tIn B.τ ×ˢ (univ : Set R2)) :=
    (uniqueDiffOn_Icc hB.tIn_lt).prod uniqueDiffOn_univ
  have hF := hB.smoothU
  have hc :
      ContinuousOn (fderivWithin ℝ (fun z : ℝ × R2 ↦ B.U z.1 z.2)
        (Icc B.tIn B.τ ×ˢ (univ : Set R2)))
      (Icc B.tIn B.τ ×ˢ (univ : Set R2)) :=
    ((contDiffOn_infty_iff_fderivWithin hU).1 hF).2.continuousOn
  have heq : ∀ t ∈ Icc B.tIn B.τ, (fderivWithin ℝ (fun z : ℝ × R2 ↦ B.U z.1 z.2)
      (Icc B.tIn B.τ ×ˢ (univ : Set R2)) (t, 0)).comp (ContinuousLinearMap.inr ℝ ℝ R2) = B.D t := by
    intro t ht
    have hd : DifferentiableWithinAt ℝ (fun z : ℝ × R2 ↦ B.U z.1 z.2)
        (Icc B.tIn B.τ ×ˢ (univ : Set R2)) (t, 0) :=
      (hF.differentiableOn (by simp)) (t, 0) ⟨ht, mem_univ _⟩
    have h := hd.hasFDerivWithinAt.comp (0 : R2)
      ((hasFDerivAt_prodMk_right t (0 : R2)).hasFDerivWithinAt (s := univ))
      (fun y _ ↦ ⟨ht, mem_univ y⟩)
    rw [hasFDerivWithinAt_univ] at h
    have h2 : HasFDerivAt (B.U t) ((fderivWithin ℝ (fun z : ℝ × R2 ↦ B.U z.1 z.2)
      (Icc B.tIn B.τ ×ˢ (univ : Set R2)) (t, 0)).comp (ContinuousLinearMap.inr ℝ ℝ R2)) 0 := h
    exact h2.fderiv.symm
  refine ContinuousOn.congr ?_ (fun t ht ↦ (heq t ht).symm)
  exact (hc.comp (continuousOn_id.prodMk continuousOn_const) (fun t ht ↦ ⟨ht, mem_univ _⟩)).clm_comp
    continuousOn_const

/-- For a propagator `Φ` of the linearised flow, `s ↦ Φ(t_in, s)ᵀ θ` solves the same linear equation
as the wave vector. Used by `xiN_eq_adjoint_propagator`. -/
theorem hasDerivWithinAt_adjoint_propagator (B : Background) (hB : B.WellFormed)
    (Phi : ℝ → ℝ → (R2 →L[ℝ] R2))
    (hΦ : IsLinPropagator (fun t ↦ B.D t) (Icc B.tIn B.τ) Phi) (θ : R2) :
    ∀ t ∈ Icc B.tIn B.τ, HasDerivWithinAt (fun s ↦ ContinuousLinearMap.adjoint (Phi B.tIn s) θ)
      (Analysis.linField (Analysis.jacobianAtZero (B.U t))
        (ContinuousLinearMap.adjoint (Phi B.tIn t) θ))
      (Icc B.tIn B.τ) t := by
  intro t ht
  have ht0 : B.tIn ∈ Icc B.tIn B.τ := ⟨le_rfl, hB.tIn_lt.le⟩
  have hd := linPropagator_deriv_snd (fun t ↦ B.D t) B.tIn B.τ
      (continuousOn_D B hB) Phi hΦ
    B.tIn ht0 t ht
  rw [linField_jacobianAtZero_U B hB t ht, Analysis.hasDerivWithinAt_euclidean]
  intro i
  have hcoord : ∀ (L : R2 →L[ℝ] R2) (v : R2), (ContinuousLinearMap.adjoint L v) i =
      inner ℝ (L (e i)) v := by
    intro L v
    have h1 := EuclideanSpace.inner_single_left (𝕜 := ℝ) i (1 : ℝ) (ContinuousLinearMap.adjoint L v)
    simp only [map_one, one_mul] at h1
    rw [← h1, ContinuousLinearMap.adjoint_inner_right]
    rfl
  have hfun : (fun s ↦ (ContinuousLinearMap.adjoint (Phi B.tIn s) θ) i) =
      fun s ↦ inner ℝ (Phi B.tIn s (e i)) θ := funext fun s ↦ hcoord _ _
  rw [hfun]
  have h1 : HasDerivWithinAt (fun s ↦ Phi B.tIn s (e i)) ((-((Phi B.tIn t).comp (B.D t))) (e i))
      (Icc B.tIn B.τ) t := by
    have := hd.clm_apply (hasDerivWithinAt_const t (Icc B.tIn B.τ) (e i))
    simpa using this
  have h2 := h1.inner (𝕜 := ℝ) (hasDerivWithinAt_const t (Icc B.tIn B.τ) θ)
  have hval :
      (-(ContinuousLinearMap.adjoint (B.D t)) (ContinuousLinearMap.adjoint (Phi B.tIn t) θ)) i =
      inner ℝ ((-((Phi B.tIn t).comp (B.D t))) (e i)) θ := by
    have hc := hcoord (B.D t) (ContinuousLinearMap.adjoint (Phi B.tIn t) θ)
    simp [hc, ContinuousLinearMap.adjoint_inner_right, inner_neg_left]
  rw [hval]
  simpa using h2

/-- Lemma 4.3 in closed form: on the stage the wave vector of a transported phase is
`Φ(t_in, t)ᵀ seedDir`, with `Φ` the propagator of `x' = D(t) x`. The two sides solve the same linear
equation with the same initial value. -/
theorem xiN_eq_adjoint_propagator (B : Background) (hB : B.WellFormed) (M : ℕ) (hM : 1 ≤ M)
    (Xt : ℝ → Analysis.Poly M) (hX : IsTransportedPhase B M Xt) (Phi : ℝ → ℝ → (R2 →L[ℝ] R2))
    (hΦ : IsLinPropagator (fun t ↦ B.D t) (Icc B.tIn B.τ) Phi) :
    ∀ t ∈ Icc B.tIn B.τ, xiN Xt t = ContinuousLinearMap.adjoint (Phi B.tIn t) B.seedDir := by
  have ht0 : B.tIn ∈ Icc B.tIn B.τ := ⟨le_rfl, hB.tIn_lt.le⟩
  have h0 : ∀ s ∈ Icc B.tIn B.τ, B.U s 0 = 0 := by
    intro s hs
    have h := hB.oddU s hs 0
    rw [neg_zero] at h
    have h2 : (2 : ℝ) • B.U s 0 = 0 := by rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel _
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hu : Analysis.JetsContinuousOn 1 B.U (Icc B.tIn B.τ) := phase_exists_aux3 B hB 1
  have hθ := Analysis.LA6_linVec M M hM hM B.U (Icc B.tIn B.τ) h0 Xt hX.solves
  have hη := hasDerivWithinAt_adjoint_propagator B hB Phi hΦ B.seedDir
  have hinit : xiN Xt B.tIn = ContinuousLinearMap.adjoint (Phi B.tIn B.tIn) B.seedDir := by
    rw [xiN_tIn_eq_seedDir B M hM Xt hX, hΦ.init B.tIn ht0, ContinuousLinearMap.adjoint_id]
    rfl
  exact Analysis.E26_unique B.U B.tIn B.τ B.tIn ht0 hu (fun s ↦ xiN Xt s)
    (fun s ↦ ContinuousLinearMap.adjoint (Phi B.tIn s) B.seedDir) hθ hη hinit

/-- The Jacobian at the origin of the background velocity has entries `(B.D t eⱼ)ᵢ`. -/
theorem jacobianAtZero_U_eq (B : Background) (hB : B.WellFormed) (t : ℝ) (ht : t ∈ Icc B.tIn B.τ)
    (i j : Fin 2) : Analysis.jacobianAtZero (B.U t) i j = (B.D t (e j)) i := by
  have hd : DifferentiableAt ℝ (B.U t) 0 :=
    ((contDiff_U B hB t ht).differentiable (by simp)).differentiableAt
  have hcomp : (fun y ↦ B.U t y i) = (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) i) ∘ (B.U t) := rfl
  unfold Analysis.jacobianAtZero PDE.partialDeriv Background.D
  rw [hcomp, fderiv_comp _ (ContinuousLinearMap.differentiableAt _) hd, ContinuousLinearMap.fderiv]
  rfl

/-- Each matrix entry `(L eⱼ)ᵢ` of a linear map of the plane is bounded by its operator norm. -/
theorem abs_apply_e_le_opNorm (L : R2 →L[ℝ] R2) (i j : Fin 2) : |L (e j) i| ≤ ‖L‖ := by
  calc |L (e j) i| = ‖L (e j) i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖L (e j)‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖L‖ * ‖e j‖ := L.le_opNorm _
    _ = ‖L‖ := by simp [e]

/-- The matrix of `Φ(s, t_in)` is a fundamental matrix, on the stage, of the linear system whose
matrix is the Jacobian of the background velocity at the origin. -/
theorem isFundamental_phi_matrix {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B)
    (hB : B.WellFormed) :
    Analysis.IsFundamental (fun s ↦ Analysis.jacobianAtZero (B.U s)) B.tIn
      (fun s ↦ Matrix.of fun i j : Fin 2 ↦ R.Phi s B.tIn (e j) i) (uIcc B.τ B.tIn) := by
  have ht0 : B.tIn ∈ Icc B.tIn B.τ := ⟨le_rfl, hB.tIn_lt.le⟩
  have hI : uIcc B.τ B.tIn = Icc B.tIn B.τ := Set.uIcc_of_ge hB.tIn_lt.le
  constructor
  · ext i j
    dsimp only
    rw [Matrix.of_apply, R.flow.init B.tIn ht0]
    fin_cases i <;> fin_cases j <;> simp [e]
  · intro t ht i j
    rw [hI] at ht ⊢
    have hd :=
      (R.flow.eqn B.tIn ht0 t ht).clm_apply (hasDerivWithinAt_const t (Icc B.tIn B.τ) (e j))
    simp only [ContinuousLinearMap.comp_apply, map_zero, add_zero] at hd
    have hdi := (Analysis.hasDerivWithinAt_euclidean.mp hd) i
    simp only [Matrix.of_apply]
    convert hdi using 1
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.of_apply, jacobianAtZero_U_eq B hB t ht]
    have hv := eq_smul_e_add_smul_e (R.Phi t B.tIn (e j))
    conv_rhs => rw [hv]
    rw [map_add, map_smul, map_smul]
    simp [PiLp.add_apply, PiLp.smul_apply]
    ring

/-- The degree 1 Taylor polynomial of any function of the plane is `C^n` for every `n`. -/
private theorem contDiff_taylorTrunc_one (g : R2 → ℝ) (n : ℕ) :
    ContDiff ℝ n (Analysis.taylorTrunc 1 g) := by
  rw [Analysis.taylorTrunc_eq_sum_monom]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    (Analysis.const_mul_monom_contDiff _ _ _).of_le (by exact_mod_cast le_top)

/-- Componentwise, `U - jet₁ U` is `U` plus `(-1)` times the degree 1 Taylor polynomial of the
component. -/
private theorem sub_taylorTruncVec_one_apply (U : R2 → R2) (m : Fin 2) :
    (fun x ↦ (U x - Analysis.taylorTruncVec 1 U x) m) =
      fun x ↦ U x m + (-1) * Analysis.taylorTrunc 1 (fun y ↦ U y m) x := by
  funext x
  fin_cases m <;> simp [Analysis.taylorTruncVec] <;> ring

/-- For an odd field `U`, each component of `U - jet₁ U` is odd. -/
private theorem isOdd_sub_taylorTruncVec_one (U : R2 → R2) (hU : ∀ x, U (-x) = -U x) (m : Fin 2) :
    Analysis.IsOdd (fun x ↦ (U x - Analysis.taylorTruncVec 1 U x) m) := by
  rw [sub_taylorTruncVec_one_apply]
  have ho : Analysis.IsOdd (fun x ↦ U x m) := by
    intro x; change U (-x) m = -(U x m); rw [hU x, PiLp.neg_apply]
  have h2 := Analysis.LA9_ii_aux1 _ ho
  intro x
  have h1 := ho x
  have h3 := h2 x
  simp only at h1 h3 ⊢
  rw [h1, h3]
  ring

/-- If the components of `U` are `C^n`, so are those of `U - jet₁ U`. -/
private theorem contDiff_sub_taylorTruncVec_one (U : R2 → R2) (n : ℕ)
    (hU : ∀ m : Fin 2, ContDiff ℝ n (fun x ↦ U x m))
    (m : Fin 2) : ContDiff ℝ n (fun x ↦ (U x - Analysis.taylorTruncVec 1 U x) m) := by
  rw [sub_taylorTruncVec_one_apply]
  exact (hU m).add (contDiff_const.mul (contDiff_taylorTrunc_one _ n))

/-- The Taylor coefficients of `U - jet₁ U` vanish in total order at most 1 and agree with those of
`U` above. -/
private theorem vjet_sub_taylorTruncVec_one (U : R2 → R2) (n : ℕ)
    (hU : ∀ m : Fin 2, ContDiff ℝ n (fun x ↦ U x m))
    (m : Fin 2) (p q : ℕ) (hpq : p + q ≤ n) :
    Analysis.vjet (fun x ↦ U x - Analysis.taylorTruncVec 1 U x) m p q =
      if p + q ≤ 1 then 0 else Analysis.vjet U m p q := by
  unfold Analysis.vjet Analysis.mixedPartial
  rw [sub_taylorTruncVec_one_apply U m]
  rw [Analysis.iterPartial_add (hU m) (contDiff_const.mul (contDiff_taylorTrunc_one _ n)) _
    (by simp; omega)]
  simp only [Analysis.iterPartial_const_mul]
  have hj := Analysis.D3_1_jet 1 (fun y ↦ U y m) p q
  unfold Analysis.mixedPartial at hj
  rw [hj]
  split_ifs <;> ring

/-- If the Taylor coefficients of `U` of total order between 2 and `n` are at most `P`, the jet norm
of `U - jet₁ U` of order `n` is at most `P`. -/
private theorem jetNorm_sub_taylorTruncVec_one_le (U : R2 → R2) (n : ℕ) (P : ℝ) (hP : 0 ≤ P)
    (hU : ∀ m : Fin 2, ContDiff ℝ n (fun x ↦ U x m))
    (hg : ∀ (m : Fin 2) (p q : ℕ), 2 ≤ p + q → p + q ≤ n → |Analysis.vjet U m p q| ≤ P) :
    Analysis.jetNorm n (fun x ↦ U x - Analysis.taylorTruncVec 1 U x) ≤ P := by
  unfold Analysis.jetNorm
  have : Nonempty (Fin 2 × Analysis.Idx n) := ⟨(0, ⟨(0, 0), by simp⟩)⟩
  refine ciSup_le fun mij ↦ ?_
  rw [vjet_sub_taylorTruncVec_one U n hU _ _ _ mij.2.2]
  split_ifs with h1
  · simpa using hP
  · exact hg _ _ _ (by omega) mij.2.2

/-- The degree `i` homogeneous Taylor part of a component of `U - jet₁ U` is zero for `i ≤ 1` and
equals that of `U` for `i ≥ 2`. -/
private theorem homog_sub_taylorTruncVec_one (U : R2 → R2) (n : ℕ)
    (hU : ∀ m : Fin 2, ContDiff ℝ n (fun x ↦ U x m))
    (m : Fin 2) (y : R2) (i : ℕ) (hi : i ≤ n) :
    ∑ j ∈ Finset.range (i + 1), (y 0) ^ j * (y 1) ^ (i - j) /
        ((Nat.factorial j : ℝ) * (Nat.factorial (i - j) : ℝ)) *
        Analysis.mixedPartial j (i - j) (fun x ↦ (U x - Analysis.taylorTruncVec 1 U x) m) 0 =
      if i ≤ 1 then 0 else
        ∑ j ∈ Finset.range (i + 1), (y 0) ^ j * (y 1) ^ (i - j) /
          ((Nat.factorial j : ℝ) * (Nat.factorial (i - j) : ℝ)) * Analysis.mixedPartial j (i - j)
            (fun x ↦ U x m) 0 := by
  have hv : ∀ j ∈ Finset.range (i + 1),
      Analysis.mixedPartial j (i - j) (fun x ↦ (U x - Analysis.taylorTruncVec 1 U x) m) 0 =
        if i ≤ 1 then 0 else Analysis.mixedPartial j (i - j) (fun x ↦ U x m) 0 := by
    intro j hj
    have hj' : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have := vjet_sub_taylorTruncVec_one U n hU m j (i - j) (by omega)
    unfold Analysis.vjet at this
    rw [this, show j + (i - j) = i by omega]
  split_ifs with h1
  · exact Finset.sum_eq_zero fun j hj ↦ by rw [hv j hj, ite_eq_left h1, mul_zero]
  · exact Finset.sum_congr rfl fun j hj ↦ by rw [hv j hj, ite_eq_right h1]

/-- The nonlinear transport field `Analysis.wField k` does not change when `U` is replaced by
`U - jet₁ U`, so only the Taylor data of degree at least 2 enter it. -/
private theorem wField_eq_wField_sub_taylorTruncVec_one (k : ℕ) (hk : 1 ≤ k) (U : ℝ → R2 → R2)
    (s : ℝ) (hU : ∀ m : Fin 2, ContDiff ℝ k (fun x ↦ U s x m)) (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ) :
    Analysis.wField k U Φ s =
      Analysis.wField k (fun s x ↦ U s x - Analysis.taylorTruncVec 1 (U s) x) Φ s := by
  funext x
  unfold Analysis.wField
  congr 1
  set y := Analysis.linMap (Φ s) x
  have comp : ∀ (k' : ℕ) (v : R2 → R2) (m : Fin 2),
      Analysis.taylorTruncVec k' v y m = Analysis.taylorTrunc k' (fun z ↦ v z m) y := by
    intro k' v m; fin_cases m <;> simp [Analysis.taylorTruncVec]
  ext m
  rw [PiLp.sub_apply, PiLp.sub_apply, comp, comp, comp, comp]
  unfold Analysis.taylorTrunc
  have h2k : 2 ≤ k + 1 := by omega
  rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le 2) h2k,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le 2) h2k]
  have hlow : ∑ i ∈ Finset.Ico 0 2, ∑ j ∈ Finset.range (i + 1), (y 0) ^ j * (y 1) ^ (i - j) /
        ((Nat.factorial j : ℝ) * (Nat.factorial (i - j) : ℝ)) *
        Analysis.mixedPartial j (i - j) (fun x ↦
          (U s x - Analysis.taylorTruncVec 1 (U s) x) m) 0 = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi2 : i ≤ 1 := by simp at hi; omega
    rw [homog_sub_taylorTruncVec_one (U s) k hU m y i (by omega), ite_eq_left hi2]
  have hhigh : ∑ i ∈ Finset.Ico 2 (k + 1), ∑ j ∈ Finset.range (i + 1), (y 0) ^ j * (y 1) ^ (i - j) /
        ((Nat.factorial j : ℝ) * (Nat.factorial (i - j) : ℝ)) *
        Analysis.mixedPartial j (i - j) (fun x ↦ (U s x - Analysis.taylorTruncVec 1 (U s) x) m) 0 =
      ∑ i ∈ Finset.Ico 2 (k + 1), ∑ j ∈ Finset.range (i + 1), (y 0) ^ j * (y 1) ^ (i - j) /
        ((Nat.factorial j : ℝ) * (Nat.factorial (i - j) : ℝ)) *
        Analysis.mixedPartial j (i - j) (fun x ↦ U s x m) 0 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi2 : 2 ≤ i ∧ i ≤ k := by simp at hi; omega
    rw [homog_sub_taylorTruncVec_one (U s) k hU m y i hi2.2, ite_eq_right (by omega)]
  rw [← Finset.range_eq_Ico] at hlow ⊢
  rw [hlow, hhigh]
  ring

/-- Coefficient bound for the conjugated jet of a truncated transport solution. For an odd velocity
whose nonlinear part has jet norm at most `U`, a solution of the truncated transport equation that
is linear at time `T`, and a fundamental matrix bounded entrywise by `M` with its inverse, the
coefficients of degree `n = i + j ≥ 1` of `conjJet l G Φ s` are at most
`C n M ^ (2(n - 1)) (1 + |T - s|) ^ (n - 1) max 1 U ^ (n - 1)` for some constants `C` depending only
on the degree. -/
theorem exists_conjJet_coeff_le : ∃ C : ℕ → ℝ, ∀ (k l : ℕ), 1 ≤ k →
    ∀ (u ut : ℝ → R2 → R2) (t T : ℝ),
    Analysis.OddVelocity u (uIcc t T) →
    (∀ s ∈ uIcc t T, ∀ m : Fin 2, ContDiff ℝ k (fun x ↦ u s x m)) →
    Analysis.JetsContinuousOn k u (uIcc t T) →
    (∀ s ∈ uIcc t T, ∀ m : Fin 2, Analysis.IsOdd (fun x ↦ ut s x m)) →
    (∀ s ∈ uIcc t T, ∀ m : Fin 2, ContDiff ℝ k (fun x ↦ ut s x m)) →
    (∀ (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ), ∀ s ∈ uIcc t T, Analysis.wField k u Φ s =
      Analysis.wField k ut Φ s) →
    ∀ (U : ℝ), (∀ s ∈ uIcc t T, Analysis.jetNorm k (ut s) ≤ U) →
    ∀ (G : ℝ → Analysis.Poly l), Analysis.SolvesTrunc k l u (uIcc t T) G → ∀ (θ : R2), |θ 0| ≤
      2 ∧ |θ 1| ≤ 2 →
    G T = Analysis.jet l (Analysis.linForm θ) →
    ∀ (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      Analysis.IsFundamental (fun s ↦ Analysis.jacobianAtZero (u s)) T Φ (uIcc t T) →
    ∀ (M : ℝ), (∀ s ∈ uIcc t T, ∀ i j : Fin 2, |Φ s i j| ≤ M ∧ |(Φ s)⁻¹ i j| ≤ M) →
    ∀ s ∈ uIcc t T, ∀ i j : ℕ, 1 ≤ i + j → i + j ≤ l →
      |(Analysis.conjJet l G Φ s).coeff i j| ≤
        C (i + j) * M ^ (2 * (i + j - 1)) * (1 + |T - s|) ^ (i + j - 1) * max 1 U ^
          (i + j - 1) := by
  obtain ⟨Cw, hCw⟩ := Analysis.LA9_iv
  set B : ℕ → ℝ := fun n ↦ 2 ^ (n + 2) * ((n : ℝ) + 2) ^ 2 *
      (1 + ∑ m ∈ Finset.range (n + 1), |Cw m|)
  refine ⟨fun n ↦ B n ^ n, ?_⟩
  intro k l hk u ut t T hodd hCk hcont hoddt hCkt hw U hU G hG θ hθ hdat Φ hΦ M hMM s₀
      hs₀ i₀ j₀ h1₀ hl₀
  dsimp only
  have hW0 : ∀ n : ℕ, 0 ≤ ∑ m ∈ Finset.range (n + 1), |Cw m| :=
    fun n ↦ Finset.sum_nonneg fun m _ ↦ abs_nonneg _
  have hWmono : ∀ n n' : ℕ, n ≤ n' → ∑ m ∈ Finset.range (n + 1), |Cw m| ≤
      ∑ m ∈ Finset.range (n' + 1), |Cw m| := fun n n' h ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun m _ _ ↦ abs_nonneg _)
  have hWge : ∀ n d : ℕ, d ≤ n → Cw d ≤ ∑ m ∈ Finset.range (n + 1), |Cw m| := fun n d h ↦
    (le_abs_self _).trans (Finset.single_le_sum (f := fun m ↦ |Cw m|) (fun m _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (by omega)))
  have hB1 : ∀ n : ℕ, 1 ≤ B n := by
    intro n
    have h1 : (1 : ℝ) ≤ 2 ^ (n + 2) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 :=
      one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have h3 : (1 : ℝ) ≤ 1 + ∑ m ∈ Finset.range (n + 1), |Cw m| := by linarith [hW0 n]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have hB2 : 2 ≤ B 1 := by grind
  have hBmono : ∀ n n' : ℕ, n ≤ n' → B n ≤ B n' := by
    intro n n' h
    have h1 : (2 : ℝ) ^ (n + 2) ≤ 2 ^ (n' + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : ((n : ℝ) + 2) ^ 2 ≤ ((n' : ℝ) + 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity)
        (by have h' : (n : ℝ) ≤ n' := (by exact_mod_cast h); linarith) 2
    have h3 : 1 + ∑ m ∈ Finset.range (n + 1), |Cw m| ≤ 1 + ∑ m ∈ Finset.range (n' + 1), |Cw m| := by
      linarith [hWmono n n' h]
    exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (by linarith [hW0 n])
      (by positivity)
  have hCmono : ∀ m n : ℕ, m ≤ n → B m ^ m ≤ B n ^ n := fun m n hmn ↦
    (pow_le_pow_left₀ (le_trans zero_le_one (hB1 m)) (hBmono m n hmn) m).trans
      (pow_le_pow_right₀ (hB1 n) hmn)
  have hT : T ∈ uIcc t T := right_mem_uIcc
  have hM1 : 1 ≤ M := by
    have h := (hMM T hT 0 0).1
    rw [hΦ.1, Matrix.one_apply_eq, abs_one] at h
    exact h
  obtain ⟨-, hdet, -⟩ := Analysis.fundamental_hasDeriv_det_pos k hk u t T hodd hcont Φ hΦ M
      (fun s hs i j ↦ (hMM s hs i j).1)
  obtain ⟨hFw, hdatw⟩ := Analysis.conjJet_solvesTrunc k l hk u t T hodd hCk hcont G hG θ hdat Φ hΦ
  have hP1w : Analysis.P1Vanishes (Analysis.wField k u Φ) (uIcc t T) :=
    Analysis.LA9_iii k hk u Φ (uIcc t T) hodd hCk
  have hv0 : ∀ s ∈ uIcc t T, ∀ (m : Fin 2) (a b : ℕ), a + b ≤ 2 →
      Analysis.truncJet k (Analysis.wField k u Φ s) m a b = 0 := by
    intro s hs m a b hab
    unfold Analysis.truncJet
    split_ifs
    · exact (Analysis.LA9_i k hk u Φ s (hodd s hs) (hCk s hs)).2.2 m a b hab
    · rfl
  have hU0 : 0 ≤ U :=
    le_trans (le_trans (abs_nonneg _) (Analysis.abs_vjet_le_jetNorm k (ut T) 0 0 0 (by omega)))
      (hU T hT)
  have hvb : ∀ (N : ℕ), ∀ s ∈ uIcc t T, ∀ (m : Fin 2) (a b : ℕ), 3 ≤ a + b → a + b ≤ N →
      |Analysis.truncJet k (Analysis.wField k u Φ s) m a b| ≤
          (∑ m ∈ Finset.range (N + 1), |Cw m|) * M ^
          (a + b + 1) * max 1 U := by
    intro N s hs m a b h3 hN
    have hnn : (0 : ℝ) ≤ (∑ m ∈ Finset.range (N + 1), |Cw m|) * M ^ (a + b + 1) * max 1 U := by
      positivity
    unfold Analysis.truncJet
    split_ifs with habk
    · rcases Nat.even_or_odd (a + b) with he | ho
      · rw [(Analysis.LA9_ii k u Φ s (hodd s hs) (hCk s hs)).2 m a b he habk, abs_zero]; exact hnn
      · calc |Analysis.vjet (Analysis.wField k u Φ s) m a b| ≤
              Cw (a + b) * M ^ (a + b + 1) * U := by
              rw [hw Φ s hs]
              exact (hCw k ut Φ s (hoddt s hs) (hCkt s hs) M U hM1 (hMM s hs)
                  (hdet s hs).ne' (hU s hs)).1
                m a b ho h3 habk
          _ ≤ (∑ m ∈ Finset.range (N + 1), |Cw m|) * M ^ (a + b + 1) * max 1 U :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hWge N (a + b) hN) (by positivity))
                (le_max_right _ _) hU0 (by have := hW0 N; positivity)
    · rw [abs_zero]; exact hnn
  have main : ∀ n : ℕ, 1 ≤ n → n ≤ l → ∀ s ∈ uIcc t T, ∀ i j : ℕ, 1 ≤ i + j → i + j ≤ n →
      |(Analysis.conjJet l G Φ s).coeff i j| ≤
        B (i + j) ^ (i + j) * M ^ (2 * (i + j - 1)) * (1 + |T - s|) ^ (i + j - 1) * max 1 U ^
          (i + j - 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
        intro hl s hs i j h1 h2
        obtain ⟨h10, h01⟩ := Analysis.linearCoeff_eq_of_p1Vanishes k l hl (Analysis.wField k u Φ) t
            T hP1w (Analysis.conjJet l G Φ)
            hFw θ hdatw s hs
        rcases (show (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [h10]; simpa using hθ.1.trans hB2
        · rw [h01]; simpa using hθ.2.trans hB2
    | succ n hn ih =>
        intro hl s hs i j h1 h2
        rcases (show i + j ≤ n ∨ i + j = n + 1 by omega) with h | h
        · exact ih (by omega) s hs i j h1 h
        · have ih' : ∀ s ∈ uIcc t T, ∀ i j : ℕ, 1 ≤ i + j → i + j ≤ n →
              |(Analysis.conjJet l G Φ s).coeff i j| ≤ B n ^ n * M ^ (2 * (i + j - 1)) *
                (1 + |T - s|) ^ (i + j - 1) * max 1 U ^ (i + j - 1) := by
            intro s hs i j h1 h2
            refine (ih (by omega) s hs i j h1 h2).trans ?_
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_right (hCmono _ _ h2) (by positivity)
          have hstep : 2 ^ (n + 2) * ((n : ℝ) + 2) ^ 2 *
              (∑ m ∈ Finset.range ((n + 1) + 1), |Cw m|) * B n ^ n ≤
              B (n + 1) ^ (n + 1) := by
            rw [show B (n + 1) ^ (n + 1) = B (n + 1) * B (n + 1) ^ n from pow_succ' _ _]
            have hfac : 2 ^ (n + 2) * ((n : ℝ) + 2) ^ 2 *
                (∑ m ∈ Finset.range ((n + 1) + 1), |Cw m|) ≤ B (n + 1) := by
              have h1 : (2 : ℝ) ^ (n + 2) ≤ 2 ^ (n + 1 + 2) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              have h2 : ((n : ℝ) + 2) ^ 2 ≤ ((↑(n + 1) : ℝ) + 2) ^ 2 :=
                pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 2
              have h3 : ∑ m ∈ Finset.range ((n + 1) + 1), |Cw m| ≤
                  1 + ∑ m ∈ Finset.range ((n + 1) + 1), |Cw m| := by linarith
              exact mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity)) h3 (hW0 _)
                  (by positivity)
            exact mul_le_mul hfac (pow_le_pow_left₀ (le_trans zero_le_one (hB1 n))
                (hBmono n (n + 1) (by omega)) n)
              (by positivity) (le_trans zero_le_one (hB1 _))
          have hres := Analysis.abs_coeff_le_succ_degree k l (Analysis.wField k u Φ) t T
              (∑ m ∈ Finset.range ((n + 1) + 1), |Cw m|) (B n ^ n) (B (n + 1) ^ (n + 1))
            M U n hn hl hM1 (hW0 _) (by positivity) hv0 (hvb (n + 1)) (Analysis.conjJet l G Φ) hFw θ
              hdatw ih' hstep
            s hs i j h
          rw [h]
          simpa using hres
  exact main l (by omega) le_rfl s₀ hs₀ i₀ j₀ h1₀ hl₀

/-- Under the hypotheses of `exists_conjJet_coeff_le`, the coefficients of degree `n ≥ 1` of the
solution `G s` itself are at most `C n M ^ (3n - 2) (1 + |T - s|) ^ (n - 1) max 1 U ^ (n - 1)`,
along with the bound on the conjugated jet. Undoing the conjugation by `Φ` costs the extra powers of
`M`. -/
private theorem exists_coeff_le_of_solvesTrunc : ∃ C : ℕ → ℝ, ∀ (k l : ℕ), 1 ≤ k →
    ∀ (u ut : ℝ → R2 → R2) (t T : ℝ),
    Analysis.OddVelocity u (uIcc t T) →
    (∀ s ∈ uIcc t T, ∀ m : Fin 2, ContDiff ℝ k (fun x ↦ u s x m)) →
    Analysis.JetsContinuousOn k u (uIcc t T) →
    (∀ s ∈ uIcc t T, ∀ m : Fin 2, Analysis.IsOdd (fun x ↦ ut s x m)) →
    (∀ s ∈ uIcc t T, ∀ m : Fin 2, ContDiff ℝ k (fun x ↦ ut s x m)) →
    (∀ (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ), ∀ s ∈ uIcc t T, Analysis.wField k u Φ s =
      Analysis.wField k ut Φ s) →
    ∀ (U : ℝ), (∀ s ∈ uIcc t T, Analysis.jetNorm k (ut s) ≤ U) →
    ∀ (G : ℝ → Analysis.Poly l), Analysis.SolvesTrunc k l u (uIcc t T) G → ∀ (θ : R2), |θ 0| ≤
      2 ∧ |θ 1| ≤ 2 →
    G T = Analysis.jet l (Analysis.linForm θ) →
    ∀ (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      Analysis.IsFundamental (fun s ↦ Analysis.jacobianAtZero (u s)) T Φ (uIcc t T) →
    ∀ (M : ℝ), (∀ s ∈ uIcc t T, ∀ i j : Fin 2, |Φ s i j| ≤ M ∧ |(Φ s)⁻¹ i j| ≤ M) →
    ∀ s ∈ uIcc t T, ∀ i j : ℕ, 1 ≤ i + j → i + j ≤ l →
      |(G s).coeff i j| ≤
          C (i + j) * M ^ (3 * (i + j) - 2) * (1 + |T - s|) ^ (i + j - 1) * max 1 U ^ (i + j - 1) ∧
      |(Analysis.conjJet l G Φ s).coeff i j| ≤
          C (i + j) * M ^ (2 * (i + j - 1)) * (1 + |T - s|) ^ (i + j - 1) * max 1 U ^
            (i + j - 1) := by
  obtain ⟨Cd, hCd⟩ := exists_conjJet_coeff_le
  obtain ⟨Ce, hCe⟩ := Analysis.exists_jet_comp_coeff_le
  refine ⟨fun n ↦ |Ce n| * |Cd n| + |Cd n|, ?_⟩
  intro k l hk u ut t T hodd hCk hcont hoddt hCkt hw U hU G hG θ hθ hdat Φ hΦ M hMM s hs i j h1 hl
  dsimp only
  have hT : T ∈ uIcc t T := right_mem_uIcc
  have hM1 : 1 ≤ M := by
    have h := (hMM T hT 0 0).1
    rw [hΦ.1, Matrix.one_apply_eq, abs_one] at h
    exact h
  have hM0 : 0 ≤ M := le_trans zero_le_one hM1
  obtain ⟨-, hdet, -⟩ := Analysis.fundamental_hasDeriv_det_pos k hk u t T hodd hcont Φ hΦ M
      (fun s hs i j ↦ (hMM s hs i j).1)
  have hf : ∀ i' j' : ℕ, 1 ≤ i' + j' → i' + j' ≤ l → |(Analysis.conjJet l G Φ s).coeff i' j'| ≤
      Cd (i' + j') * M ^ (2 * (i' + j' - 1)) * (1 + |T - s|) ^ (i' + j' - 1) * max 1 U ^
        (i' + j' - 1) :=
    fun i' j' h1' hl' ↦ hCd k l hk u ut t T hodd hCk hcont hoddt hCkt hw U hU G hG θ hθ hdat Φ hΦ M
      hMM s hs i' j' h1' hl'
  have hCdY : 0 ≤ Cd (i + j) * M ^ (2 * (i + j - 1)) * (1 + |T - s|) ^ (i + j - 1) * max 1 U ^
      (i + j - 1) := by
    grind
  have hCle : Cd (i + j) ≤ |Ce (i + j)| * |Cd (i + j)| + |Cd (i + j)| := by
    nlinarith [le_abs_self (Cd (i + j)), abs_nonneg (Ce (i + j)), abs_nonneg (Cd (i + j))]
  refine ⟨?_, ?_⟩
  swap
  · refine (hf i j h1 hl).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right hCle (by positivity)
  · have hid := Analysis.eq_jet_conjJet_comp_inv l G Φ s (hdet s hs).ne'
    have he := hCe l l (Analysis.conjJet l G Φ s) (Φ s)⁻¹ M (fun i j ↦ (hMM s hs i j).2) hM0 i j hl
    rw [← hid] at he
    have hS0 : 0 ≤ ⨆ ij' : Analysis.Idx (i + j), (if (ij'.1.1 : ℕ) + (ij'.1.2 : ℕ) = i + j
        then |(Analysis.conjJet l G Φ s).coeff ij'.1.1 ij'.1.2| else 0) :=
      Real.iSup_nonneg fun ij' ↦ by positivity
    have hS : (⨆ ij' : Analysis.Idx (i + j), (if (ij'.1.1 : ℕ) + (ij'.1.2 : ℕ) = i + j
        then |(Analysis.conjJet l G Φ s).coeff ij'.1.1 ij'.1.2| else 0)) ≤
          Cd (i + j) * M ^ (2 * (i +
          j - 1)) * (1 + |T - s|) ^ (i + j - 1) * max 1 U ^ (i + j - 1) := by
      have : Nonempty (Analysis.Idx (i + j)) := ⟨⟨(0, 0), by simp⟩⟩
      refine ciSup_le fun ij' ↦ ?_
      split_ifs with h
      · have := hf ij'.1.1 ij'.1.2 (by omega) (by omega)
        rw [h] at this
        exact this
      · exact hCdY
    calc |(G s).coeff i j| ≤ _ := he
      _ ≤ |Ce (i + j)| * M ^ (i + j) * ⨆ ij' : Analysis.Idx (i + j),
          (if (ij'.1.1 : ℕ) + (ij'.1.2 : ℕ) = i + j
          then |(Analysis.conjJet l G Φ s).coeff ij'.1.1 ij'.1.2| else 0) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hM0 _)) hS0
      _ ≤ |Ce (i + j)| * M ^ (i + j) *
          (Cd (i + j) * M ^ (2 * (i + j - 1)) * (1 + |T - s|) ^ (i + j - 1) *
            max 1 U ^ (i + j - 1)) :=
          mul_le_mul_of_nonneg_left hS (by positivity)
      _ ≤ |Ce (i + j)| * M ^ (i + j) *
          (|Cd (i + j)| * M ^ (2 * (i + j - 1)) * (1 + |T - s|) ^ (i + j - 1) *
            max 1 U ^ (i + j - 1)) :=
          by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ = (|Ce (i + j)| * |Cd (i + j)|) * (M ^ (i + j) * M ^ (2 * (i + j - 1))) *
          (1 + |T - s|) ^ (i + j - 1) *
            max 1 U ^ (i + j - 1) := by ring
      _ ≤ (|Ce (i + j)| * |Cd (i + j)| + |Cd (i + j)|) * (M ^ (i + j) * M ^ (2 * (i + j - 1))) *
            (1 + |T - s|) ^ (i + j - 1) * max 1 U ^ (i + j - 1) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (Cd (i + j))]) (by positivity)
      _ = (|Ce (i + j)| * |Cd (i + j)| + |Cd (i + j)|) * M ^ (3 * (i + j) - 2) *
            (1 + |T - s|) ^ (i + j - 1) * max 1 U ^ (i + j - 1) := by
          rw [← pow_add, show i + j + 2 * (i + j - 1) = 3 * (i + j) - 2 by omega]

/-- Under `KinBoundsHyp`, the matrix of `Φ(s, t_in)` and its inverse have entries at most `γ` on the
stage. -/
theorem abs_phi_matrix_le {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B) (γ P T : ℝ)
    (h : KinBoundsHyp R γ P T) :
    ∀ s ∈ uIcc B.τ B.tIn, ∀ i j : Fin 2,
      |(Matrix.of fun i j : Fin 2 ↦ R.Phi s B.tIn (e j) i) i j| ≤ γ ∧
      |(Matrix.of fun i j : Fin 2 ↦ R.Phi s B.tIn (e j) i)⁻¹ i j| ≤ γ := by
  have hB := h.wf
  have ht0 : B.tIn ∈ Icc B.tIn B.τ := ⟨le_rfl, hB.tIn_lt.le⟩
  have hI : uIcc B.τ B.tIn = Icc B.tIn B.τ := Set.uIcc_of_ge hB.tIn_lt.le
  intro s hs i j
  rw [hI] at hs
  have hinv : (Matrix.of fun i j : Fin 2 ↦ R.Phi s B.tIn (e j) i)⁻¹ =
      Matrix.of fun i j : Fin 2 ↦ R.Phi B.tIn s (e j) i := by
    apply Matrix.inv_eq_right_inv
    have hc := linPropagator_inv (fun t ↦ B.D t) B.tIn B.τ (continuousOn_D B hB) R.Phi
      R.flow B.tIn ht0 s hs
    ext a b
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.of_apply]
    have hv := eq_smul_e_add_smul_e (R.Phi B.tIn s (e b))
    have h2 : R.Phi s B.tIn (R.Phi B.tIn s (e b)) = e b := by
      have := congrArg (fun (L : R2 →L[ℝ] R2) ↦ L (e b)) hc
      simpa using this
    have h3 := congrArg (fun v : R2 ↦ v a) h2
    simp only at h3
    rw [hv, map_add, map_smul, map_smul] at h3
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h3
    calc _ = ((R.Phi B.tIn s) (e b)) 0 * ((R.Phi s B.tIn) (e 0)) a +
          ((R.Phi B.tIn s) (e b)) 1 * ((R.Phi s B.tIn) (e 1)) a := by ring
      _ = (e b) a := h3
      _ = (1 : Matrix (Fin 2) (Fin 2) ℝ) a b := by
          fin_cases a <;> fin_cases b <;> simp [e]
  rw [hinv]
  simp only [Matrix.of_apply]
  exact ⟨(abs_apply_e_le_opNorm _ i j).trans (h.deform B.tIn ht0 s hs),
    (abs_apply_e_le_opNorm _ i j).trans (h.deform s hs B.tIn ht0)⟩

/-- A polynomial of degree `M` whose coefficients are at most `Bd` has `hnorm` at most
`(M + 1)² Bd`. -/
theorem hnorm_le_of_abs_coeff_le {M : ℕ} (H : Analysis.Poly M) (Bd : ℝ) (hBd : 0 ≤ Bd)
    (hH : ∀ ij : Analysis.Idx M, |H ij| ≤ Bd) : hnorm H ≤ ((M : ℝ) + 1) ^ 2 * Bd := by
  unfold hnorm
  refine Real.sSup_le ?_ (by positivity)
  rintro _ ⟨x, hx, rfl⟩
  have hxn : ‖x‖ ≤ 1 := by simpa using hx
  have hx0 : |x 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x 0).trans hxn
  have hx1 : |x 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x 1).trans hxn
  unfold Analysis.Poly.eval
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ ij : Analysis.Idx M, |H ij * (x 0) ^ (ij.1.1 : ℕ) * (x 1) ^ (ij.1.2 : ℕ) /
      ((Nat.factorial ij.1.1 : ℝ) * (Nat.factorial ij.1.2 : ℝ))| ≤ Bd := by
    intro ij
    have hf : (1 : ℝ) ≤ (Nat.factorial ij.1.1 : ℝ) * (Nat.factorial ij.1.2 : ℝ) := by
      have h1 : (1 : ℝ) ≤ Nat.factorial ij.1.1 := by exact_mod_cast Nat.factorial_pos _
      have h2 : (1 : ℝ) ≤ Nat.factorial ij.1.2 := by exact_mod_cast Nat.factorial_pos _
      nlinarith
    have hfpos : (0 : ℝ) < (Nat.factorial ij.1.1 : ℝ) * (Nat.factorial ij.1.2 : ℝ) := by linarith
    rw [abs_div, abs_of_pos hfpos, div_le_iff₀ hfpos, abs_mul, abs_mul, abs_pow, abs_pow]
    have ha : |x 0| ^ (ij.1.1 : ℕ) ≤ 1 := pow_le_one₀ (abs_nonneg _) hx0
    have hb : |x 1| ^ (ij.1.2 : ℕ) ≤ 1 := pow_le_one₀ (abs_nonneg _) hx1
    calc |H ij| * |x 0| ^ (ij.1.1 : ℕ) * |x 1| ^ (ij.1.2 : ℕ) ≤ Bd * 1 * 1 := by
          gcongr
          exact hH ij
      _ ≤ Bd * ((Nat.factorial ij.1.1 : ℝ) * (Nat.factorial ij.1.2 : ℝ)) := by nlinarith
  have hcard : (Fintype.card (Analysis.Idx M) : ℝ) ≤ ((M : ℝ) + 1) ^ 2 := by
    have h1 : Fintype.card (Analysis.Idx M) ≤ (M + 1) ^ 2 := by
      calc Fintype.card (Analysis.Idx M) ≤ Fintype.card (Fin (M + 1) × Fin (M + 1)) :=
            Fintype.card_subtype_le _
        _ = (M + 1) ^ 2 := by simp [pow_two]
    exact_mod_cast h1
  calc ∑ ij : Analysis.Idx M, |H ij * (x 0) ^ (ij.1.1 : ℕ) * (x 1) ^ (ij.1.2 : ℕ) /
        ((Nat.factorial ij.1.1 : ℝ) * (Nat.factorial ij.1.2 : ℝ))|
      ≤ ∑ _ : Analysis.Idx M, Bd := Finset.sum_le_sum fun ij _ ↦ hterm ij
    _ = Fintype.card (Analysis.Idx M) * Bd := by simp
    _ ≤ ((M : ℝ) + 1) ^ 2 * Bd := by gcongr

/-- The arithmetic `3k - 2 ≤ k²` in the natural numbers. -/
theorem three_mul_sub_two_le_sq (k : ℕ) : 3 * k - 2 ≤ k ^ 2 := by
  rw [pow_two]
  rcases Nat.lt_or_ge k 3 with h | h
  · interval_cases k <;> norm_num
  · calc 3 * k - 2 ≤ 3 * k := Nat.sub_le _ _
      _ ≤ k * k := Nat.mul_le_mul_right k h

/-- Coefficient bound of Lemma 4.3. Under `KinBoundsHyp`, each coefficient of degree `n ≥ 1` of the
transported phase `R.Xt t` is at most
`Cg n γ ^ (3n - 2) (1 + |t_in - t|) ^ (n - 1) max 1 P ^ (n - 1)`, for constants `Cg` that depend
only on `M` and the degree. -/
theorem exists_abs_Xt_coeff_le (M : ℕ) : ∃ Cg : ℕ → ℝ,
    ∀ (κ : ℝ) (B : Background) (R : RecipeKin κ M B) (γ P T : ℝ), KinBoundsHyp R γ P T →
    ∀ t ∈ Icc B.tIn B.τ, ∀ ij : Analysis.Idx M, 1 ≤ (ij.1.1 : ℕ) + ij.1.2 →
      |(R.Xt t) ij| ≤ Cg (ij.1.1 + ij.1.2) * γ ^ (3 * ((ij.1.1 : ℕ) + ij.1.2) - 2) *
        (1 + |B.tIn - t|) ^ ((ij.1.1 : ℕ) + ij.1.2 - 1) * max 1 P ^
          ((ij.1.1 : ℕ) + ij.1.2 - 1) := by
  obtain ⟨Cg, hCg⟩ := exists_coeff_le_of_solvesTrunc
  refine ⟨Cg, ?_⟩
  intro κ B R γ P T hL t ht ij h1
  have hB := hL.wf
  have hP1 := hL.one_le_P
  have hM1 : 1 ≤ M := le_trans h1 ij.2
  have hI : uIcc B.τ B.tIn = Icc B.tIn B.τ := Set.uIcc_of_ge hB.tIn_lt.le
  have ht' : t ∈ uIcc B.τ B.tIn := by rw [hI]; exact ht
  have hodd : Analysis.OddVelocity B.U (uIcc B.τ B.tIn) := by
    rw [hI]; intro s hs m x
    change B.U s (-x) m = -(B.U s x m)
    rw [hB.oddU s hs x, PiLp.neg_apply]
  have hCk : ∀ s ∈ uIcc B.τ B.tIn, ∀ m : Fin 2, ContDiff ℝ M (fun x ↦ B.U s x m) := by
    rw [hI]; exact fun s hs m ↦ contDiff_U_component B hB s hs m M
  have hcont : Analysis.JetsContinuousOn M B.U (uIcc B.τ B.tIn) := by
    rw [hI]; exact phase_exists_aux3 B hB M
  have hoddt : ∀ s ∈ uIcc B.τ B.tIn, ∀ m : Fin 2,
      Analysis.IsOdd (fun x ↦ (fun s x ↦ B.U s x - Analysis.taylorTruncVec 1 (B.U s) x) s x m) := by
    rw [hI]; intro s hs m
    exact isOdd_sub_taylorTruncVec_one (B.U s) (hB.oddU s hs) m
  have hCkt : ∀ s ∈ uIcc B.τ B.tIn, ∀ m : Fin 2,
      ContDiff ℝ M (fun x ↦ (fun s x ↦ B.U s x - Analysis.taylorTruncVec 1 (B.U s) x) s x m) :=
    fun s hs m ↦ contDiff_sub_taylorTruncVec_one (B.U s) M (hCk s hs) m
  have hw : ∀ (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ), ∀ s ∈ uIcc B.τ B.tIn, Analysis.wField M B.U Φ s =
      Analysis.wField M (fun s x ↦ B.U s x - Analysis.taylorTruncVec 1 (B.U s) x) Φ s :=
    fun Φ s hs ↦ wField_eq_wField_sub_taylorTruncVec_one M hM1 B.U s (hCk s hs) Φ
  have hU : ∀ s ∈ uIcc B.τ B.tIn,
      Analysis.jetNorm M ((fun s x ↦ B.U s x - Analysis.taylorTruncVec 1 (B.U s) x) s) ≤ P := by
    intro s hs
    have hs' : s ∈ Icc B.tIn B.τ := by rw [hI] at hs; exact hs
    exact jetNorm_sub_taylorTruncVec_one_le (B.U s) M P (by linarith) (hCk s hs) (hL.gaugeJet s hs')
  have hG : Analysis.SolvesTrunc M M B.U (uIcc B.τ B.tIn) R.Xt := by rw [hI]; exact R.phase.solves
  have hθ := B.abs_seedDir_le
  have hdat : R.Xt B.tIn = Analysis.jet M (Analysis.linForm B.seedDir) := R.phase.datum
  have hMM := abs_phi_matrix_le R γ P T hL
  have hmain := hCg M M hM1 B.U (fun s x ↦ B.U s x - Analysis.taylorTruncVec 1 (B.U s) x) B.τ B.tIn
    hodd hCk hcont hoddt hCkt hw P hU R.Xt hG B.seedDir hθ hdat _
    (isFundamental_phi_matrix R hB) γ hMM t ht' ij.1.1 ij.1.2 h1 ij.2
  have hc : (R.Xt t) ij = (R.Xt t).coeff ij.1.1 ij.1.2 := by
    obtain ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hij'⟩ := ij
    simp [Analysis.Poly.coeff, hij']
  rw [hc]
  exact hmain.1

/-- The `q`-th partial derivative in `x₁` of the monomial `x₀^i x₁^j` is the falling factorial
`j (j - 1) ⋯ (j - q + 1)` times `x₀^i x₁^(j - q)`. -/
private theorem iteratedPartialDeriv_replicate_one_monom (i j : ℕ) : ∀ q : ℕ,
    iteratedPartialDeriv (List.replicate q (1 : Fin 2)) (Analysis.monom i j) =
      fun x ↦ (j.descFactorial q : ℝ) * Analysis.monom i (j - q) x
  | 0 => by funext x; simp [iteratedPartialDeriv_word]
  | q + 1 => by
      rw [List.replicate_succ]
      change ∂[1] (iteratedPartialDeriv (List.replicate q 1) (Analysis.monom i j)) = _
      rw [iteratedPartialDeriv_replicate_one_monom i j q, Analysis.partialDeriv_const_mul,
          Analysis.partialDeriv_one_monom]
      funext x
      rw [Nat.descFactorial_succ, show j - (q + 1) = j - q - 1 by omega]
      push_cast
      ring

/-- The `p`-th partial derivative in `x₀` of the monomial `x₀^i x₁^j` is the falling factorial
`i (i - 1) ⋯ (i - p + 1)` times `x₀^(i - p) x₁^j`. -/
private theorem iteratedPartialDeriv_replicate_zero_monom (i j : ℕ) : ∀ p : ℕ,
    iteratedPartialDeriv (List.replicate p (0 : Fin 2)) (Analysis.monom i j) =
      fun x ↦ (i.descFactorial p : ℝ) * Analysis.monom (i - p) j x
  | 0 => by funext x; simp [iteratedPartialDeriv_word]
  | p + 1 => by
      rw [List.replicate_succ]
      change ∂[0] (iteratedPartialDeriv (List.replicate p 0) (Analysis.monom i j)) = _
      rw [iteratedPartialDeriv_replicate_zero_monom i j p, Analysis.partialDeriv_const_mul,
          Analysis.partialDeriv_zero_monom]
      funext x
      rw [Nat.descFactorial_succ, show i - (p + 1) = i - p - 1 by omega]
      push_cast
      ring

/-- The mixed partial derivative of order `(p, q)` of the monomial `x₀^i x₁^j` is the product of the
two falling factorials times `x₀^(i - p) x₁^(j - q)`. -/
private theorem mixedPartial_monom (i j p q : ℕ) :
    Analysis.mixedPartial p q (Analysis.monom i j) =
      fun x ↦ ((i.descFactorial p : ℝ) * (j.descFactorial q : ℝ)) *
        Analysis.monom (i - p) (j - q) x := by
  unfold Analysis.mixedPartial
  rw [Analysis.iterPartial_append, iteratedPartialDeriv_replicate_one_monom,
      Analysis.iterPartial_const_mul, iteratedPartialDeriv_replicate_zero_monom]
  funext x
  ring

/-- A monomial of total degree `a + b` is at most `‖x‖ ^ (a + b)` in absolute value. -/
theorem abs_monom_le_norm_pow (a b : ℕ) (x : R2) : |Analysis.monom a b x| ≤ ‖x‖ ^ (a + b) := by
  unfold Analysis.monom
  rw [abs_mul, abs_pow, abs_pow, pow_add]
  have h0 : |x 0| ≤ ‖x‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x 0
  have h1 : |x 1| ≤ ‖x‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x 1
  gcongr

/-- A polynomial minus its degree 1 Taylor polynomial is the sum of its monomials of degree at least
2, with the coefficients divided by the factorials. -/
theorem poly_eval_sub_taylorTrunc_one {M : ℕ} (G : Analysis.Poly M) (x : R2) :
    Analysis.Poly.eval G x - Analysis.taylorTrunc 1 (Analysis.Poly.eval G) x =
      ∑ ij : Analysis.Idx M, (if (ij.1.1 : ℕ) + ij.1.2 ≤ 1 then 0 else
        G ij / ((Nat.factorial ij.1.1 : ℝ) * (Nat.factorial ij.1.2 : ℝ))) *
            Analysis.monom ij.1.1 ij.1.2 x := by
  have he : Analysis.Poly.eval G = fun y ↦ ∑ ij : Analysis.Idx M,
      (G ij / ((Nat.factorial ij.1.1 : ℝ) * (Nat.factorial ij.1.2 : ℝ))) *
        Analysis.monom ij.1.1 ij.1.2 y := by
    funext y; unfold Analysis.Poly.eval Analysis.monom
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [he, Analysis.LA8_aux1 1 _ _ (fun _ _ ↦ Analysis.const_mul_monom_contDiff _ _ _)]
  simp only [Analysis.LA8_aux2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  split_ifs <;> ring

/-- Mixed partial derivatives of a finite sum of monomials indexed by any finite type, term by
term. -/
theorem mixedPartial_sum_monom {ι : Type*} [Fintype ι] (c : ι → ℝ) (Pf Qf : ι → ℕ)
    (p q : ℕ) (x : R2) :
    Analysis.mixedPartial p q (fun y ↦ ∑ k, c k * Analysis.monom (Pf k) (Qf k) y) x =
      ∑ k, c k * (((Pf k).descFactorial p : ℝ) * ((Qf k).descFactorial q : ℝ)) *
        Analysis.monom (Pf k - p) (Qf k - q) x := by
  rw [Analysis.mixedPartial_finset_sum _ _ (fun _ _ ↦ Analysis.const_mul_monom_contDiff _ _ _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  unfold Analysis.mixedPartial
  rw [Analysis.iterPartial_const_mul]
  have := mixedPartial_monom (Pf k) (Qf k) p q
  unfold Analysis.mixedPartial at this
  rw [this]
  ring

/-- Mixed partial derivatives of a finite sum of monomials, term by term. -/
theorem mixedPartial_sum_monom_idx {M : ℕ} (c : Analysis.Idx M → ℝ) (p q : ℕ) (x : R2) :
    Analysis.mixedPartial p q (fun y ↦ ∑ ij : Analysis.Idx M,
      c ij * Analysis.monom ij.1.1 ij.1.2 y) x =
      ∑ ij : Analysis.Idx M, c ij *
        (((ij.1.1 : ℕ).descFactorial p : ℝ) * ((ij.1.2 : ℕ).descFactorial q : ℝ)) *
        Analysis.monom (ij.1.1 - p) (ij.1.2 - q) x :=
  mixedPartial_sum_monom c (fun ij ↦ ij.1.1) (fun ij ↦ ij.1.2) p q x

/-- A falling factorial `i (i - 1) ⋯ (i - p + 1)` with `i ≤ M` and `p ≤ M + 2` is at most
`(M + 1) ^ (M + 2)`. -/
theorem descFactorial_le_succ_pow (M : ℕ) (i p : ℕ) (hi : i ≤ M) (hp : p ≤ M + 2) :
    ((i.descFactorial p : ℕ) : ℝ) ≤ ((M : ℝ) + 1) ^ (M + 2) := by
  have h1 : i.descFactorial p ≤ (M + 1) ^ (M + 2) :=
    calc i.descFactorial p ≤ i ^ p := Nat.descFactorial_le_pow _ _
      _ ≤ (M + 1) ^ p := Nat.pow_le_pow_left (by omega) _
      _ ≤ (M + 1) ^ (M + 2) := Nat.pow_le_pow_right (by omega) hp
  exact_mod_cast h1

/-- Derivative bound for the part of a phase polynomial of degree at least `dmin` on the ball of
radius `2 * ℓ'`. -/
theorem abs_mixedPartial_high_part_le {M : ℕ} (G : Analysis.Poly M) (A ℓ' : ℝ) (hA : 0 ≤ A)
    (hℓ : 0 < ℓ') (hℓ1 : ℓ' ≤ 1)
    (dmin : ℕ) (hG : ∀ ij : Analysis.Idx M, dmin ≤ (ij.1.1 : ℕ) + ij.1.2 → |G ij| ≤ A)
    (p q : ℕ) (x : R2) (hx : ‖x‖ ≤ 2 * ℓ') :
    |Analysis.mixedPartial p q (fun y ↦ ∑ ij : Analysis.Idx M,
        (if (ij.1.1 : ℕ) + ij.1.2 < dmin then 0 else
        G ij / ((Nat.factorial ij.1.1 : ℝ) * (Nat.factorial ij.1.2 : ℝ))) *
            Analysis.monom ij.1.1 ij.1.2 y) x| ≤
      ((M : ℝ) + 1) ^ 2 * (A * ((M : ℝ) + 1) ^ (M + 2) * ((M : ℝ) + 1) ^ (M + 2) * 2 ^ M) *
        ℓ' ^ (max (dmin - (p + q)) 0) := by
  rw [mixedPartial_sum_monom_idx]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  set K : ℝ := A * ((M : ℝ) + 1) ^ (M + 2) * ((M : ℝ) + 1) ^ (M + 2) * 2 ^ M with hK
  have hterm : ∀ ij : Analysis.Idx M, |(if (ij.1.1 : ℕ) + ij.1.2 < dmin then 0 else
      G ij / ((Nat.factorial ij.1.1 : ℝ) * (Nat.factorial ij.1.2 : ℝ))) *
      (((ij.1.1 : ℕ).descFactorial p : ℝ) * ((ij.1.2 : ℕ).descFactorial q : ℝ)) *
      Analysis.monom (ij.1.1 - p) (ij.1.2 - q) x| ≤ K * ℓ' ^ (max (dmin - (p + q)) 0) := by
    intro ij
    have hnn : 0 ≤ K * ℓ' ^ (max (dmin - (p + q)) 0) := by positivity
    split_ifs with h1
    · simpa using hnn
    push Not at h1
    have hiM : (ij.1.1 : ℕ) ≤ M := by have := ij.2; omega
    have hjM : (ij.1.2 : ℕ) ≤ M := by have := ij.2; omega
    by_cases hp : p ≤ (ij.1.1 : ℕ)
    swap
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (show (ij.1.1 : ℕ) < p by omega)]; simpa using hnn
    by_cases hq : q ≤ (ij.1.2 : ℕ)
    swap
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (show (ij.1.2 : ℕ) < q by omega)]; simpa using hnn
    have hfac : (1 : ℝ) ≤ (Nat.factorial ij.1.1 : ℝ) * (Nat.factorial ij.1.2 : ℝ) := by
      have h1 : (1 : ℝ) ≤ Nat.factorial ij.1.1 := by exact_mod_cast Nat.factorial_pos _
      have h2 : (1 : ℝ) ≤ Nat.factorial ij.1.2 := by exact_mod_cast Nat.factorial_pos _
      nlinarith
    have hc : |G ij / ((Nat.factorial ij.1.1 : ℝ) * (Nat.factorial ij.1.2 : ℝ))| ≤ A := by
      rw [abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hfac)]
      exact (div_le_self (abs_nonneg _) hfac).trans (hG ij h1)
    have hd1 := descFactorial_le_succ_pow M ij.1.1 p hiM (by omega)
    have hd2 := descFactorial_le_succ_pow M ij.1.2 q hjM (by omega)
    set d : ℕ := (ij.1.1 - p) + (ij.1.2 - q) with hd
    have hdM : d ≤ M := by omega
    have hd3 : max (dmin - (p + q)) 0 ≤ d := by omega
    have hmon : |Analysis.monom (ij.1.1 - p) (ij.1.2 - q) x| ≤
        2 ^ M * ℓ' ^ (max (dmin - (p + q)) 0) := by
      refine (abs_monom_le_norm_pow _ _ x).trans ?_
      rw [← hd]
      calc ‖x‖ ^ d ≤ (2 * ℓ') ^ d := pow_le_pow_left₀ (norm_nonneg _) hx d
        _ = 2 ^ d * ℓ' ^ d := mul_pow _ _ _
        _ ≤ 2 ^ M * ℓ' ^ (max (dmin - (p + q)) 0) :=
            mul_le_mul (pow_le_pow_right₀ (by norm_num) hdM) (pow_le_pow_of_le_one hℓ.le hℓ1 hd3)
              (by positivity) (by positivity)
    rw [abs_mul, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
    calc |G ij / ((Nat.factorial ij.1.1 : ℝ) * (Nat.factorial ij.1.2 : ℝ))| *
          ((((ij.1.1 : ℕ).descFactorial p : ℕ) : ℝ) * (((ij.1.2 : ℕ).descFactorial q : ℕ) : ℝ)) *
          |Analysis.monom (ij.1.1 - p) (ij.1.2 - q) x|
        ≤ A * (((M : ℝ) + 1) ^ (M + 2) * ((M : ℝ) + 1) ^ (M + 2)) *
          (2 ^ M * ℓ' ^ (max (dmin - (p + q)) 0)) := by gcongr
      _ = K * ℓ' ^ (max (dmin - (p + q)) 0) := by rw [hK]; ring
  have hcard : (Fintype.card (Analysis.Idx M) : ℝ) ≤ ((M : ℝ) + 1) ^ 2 := by
    have h1 : Fintype.card (Analysis.Idx M) ≤ (M + 1) ^ 2 := by
      calc Fintype.card (Analysis.Idx M) ≤ Fintype.card (Fin (M + 1) × Fin (M + 1)) :=
            Fintype.card_subtype_le _
        _ = (M + 1) ^ 2 := by simp [pow_two]
    exact_mod_cast h1
  calc ∑ ij : Analysis.Idx M, |(if (ij.1.1 : ℕ) + ij.1.2 < dmin then 0 else
      G ij / ((Nat.factorial ij.1.1 : ℝ) * (Nat.factorial ij.1.2 : ℝ))) *
      (((ij.1.1 : ℕ).descFactorial p : ℝ) * ((ij.1.2 : ℕ).descFactorial q : ℝ)) *
      Analysis.monom (ij.1.1 - p) (ij.1.2 - q) x|
      ≤ ∑ _ : Analysis.Idx M, K * ℓ' ^ (max (dmin - (p + q)) 0) :=
        Finset.sum_le_sum fun ij _ ↦ hterm ij
    _ = Fintype.card (Analysis.Idx M) * (K * ℓ' ^ (max (dmin - (p + q)) 0)) := by simp
    _ ≤ ((M : ℝ) + 1) ^ 2 * (K * ℓ' ^ (max (dmin - (p + q)) 0)) := by gcongr
    _ = ((M : ℝ) + 1) ^ 2 * K * ℓ' ^ (max (dmin - (p + q)) 0) := by ring

/-- For an odd polynomial `G` with coefficients at most `A`, every mixed partial derivative of its
part of degree at least 2 is bounded on the ball of radius `2ℓ'` by an explicit constant times
`ℓ' ^ max (3 - (p + q)) 0`. The oddness removes the degree 2 terms, which gives the third order of
smallness. -/
theorem abs_mixedPartial_nonlin_part_le {M : ℕ} (G : Analysis.Poly M) (A ℓ' : ℝ) (hA : 0 ≤ A)
    (hℓ : 0 < ℓ') (hℓ1 : ℓ' ≤ 1)
    (hG : ∀ ij : Analysis.Idx M, 1 ≤ (ij.1.1 : ℕ) + ij.1.2 → |G ij| ≤ A)
    (hGe : ∀ ij : Analysis.Idx M, Even ((ij.1.1 : ℕ) + ij.1.2) → G ij = 0)
    (p q : ℕ) (x : R2) (hx : ‖x‖ ≤ 2 * ℓ') :
    |Analysis.mixedPartial p q (fun y ↦ ∑ ij : Analysis.Idx M,
        (if (ij.1.1 : ℕ) + ij.1.2 ≤ 1 then 0 else
        G ij / ((Nat.factorial ij.1.1 : ℝ) * (Nat.factorial ij.1.2 : ℝ))) *
            Analysis.monom ij.1.1 ij.1.2 y) x| ≤
      ((M : ℝ) + 1) ^ 2 * (A * ((M : ℝ) + 1) ^ (M + 2) * ((M : ℝ) + 1) ^ (M + 2) * 2 ^ M) *
        ℓ' ^ (max (3 - (p + q)) 0) := by
  have hfun : (fun y ↦ ∑ ij : Analysis.Idx M, (if (ij.1.1 : ℕ) + ij.1.2 ≤ 1 then 0 else
      G ij / ((Nat.factorial ij.1.1 : ℝ) * (Nat.factorial ij.1.2 : ℝ))) *
          Analysis.monom ij.1.1 ij.1.2 y) =
      fun y ↦ ∑ ij : Analysis.Idx M, (if (ij.1.1 : ℕ) + ij.1.2 < 3 then 0 else
        G ij / ((Nat.factorial ij.1.1 : ℝ) * (Nat.factorial ij.1.2 : ℝ))) *
            Analysis.monom ij.1.1 ij.1.2 y := by
    grind
  rw [hfun]
  exact abs_mixedPartial_high_part_le G A ℓ' hA hℓ hℓ1 3 (fun ij h ↦ hG ij (by omega)) p q x hx

/-- The derivative of the degree 1 Taylor polynomial of a polynomial is constant, equal to the
derivative of the polynomial at the origin. -/
theorem fderiv_taylorTrunc_one_poly {M : ℕ} (G : Analysis.Poly M) :
    ∀ x : R2, fderiv ℝ (Analysis.taylorTrunc 1 (Analysis.Poly.eval G)) x =
      fderiv ℝ (Analysis.Poly.eval G) 0 := by
  intro x
  have hT : Analysis.taylorTrunc 1 (Analysis.Poly.eval G) = fun y ↦
      Analysis.mixedPartial 0 0 (Analysis.Poly.eval G) 0 +
        (Analysis.mixedPartial 0 1 (Analysis.Poly.eval G) 0 * y 1 +
          Analysis.mixedPartial 1 0 (Analysis.Poly.eval G) 0 * y 0) := by
    funext y
    simp [Analysis.taylorTrunc, Finset.sum_range_succ]
    ring
  have hd : HasFDerivAt (Analysis.taylorTrunc 1 (Analysis.Poly.eval G))
      (Analysis.mixedPartial 0 1 (Analysis.Poly.eval G) 0 • EuclideanSpace.proj (𝕜 := ℝ)
        (ι := Fin 2) 1 +
        Analysis.mixedPartial 1 0 (Analysis.Poly.eval G) 0 • EuclideanSpace.proj (𝕜 := ℝ)
        (ι := Fin 2) 0) x := by
    rw [hT]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt.const_mul
      (Analysis.mixedPartial 0 1 (Analysis.Poly.eval G) 0)).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt.const_mul
      (Analysis.mixedPartial 1 0 (Analysis.Poly.eval G) 0))).const_add _
  rw [hd.fderiv]
  ext v
  have hv : v = v 0 • e 0 + v 1 • e 1 := by ext j; fin_cases j <;> simp [e]
  conv_rhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  have h10 : fderiv ℝ (Analysis.Poly.eval G) 0 (e 0) =
      Analysis.mixedPartial 1 0 (Analysis.Poly.eval G) 0 := rfl
  have h01 : fderiv ℝ (Analysis.Poly.eval G) 0 (e 1) =
      Analysis.mixedPartial 0 1 (Analysis.Poly.eval G) 0 := rfl
  rw [h10, h01]
  simp [smul_eq_mul]
  ring

end Layer
end BoussinesqBlowup
