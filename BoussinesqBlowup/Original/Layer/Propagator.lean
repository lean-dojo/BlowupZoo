/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Basic

public import BoussinesqBlowup.Original.Layer.Objects
import BoussinesqBlowup.Elementary
import CAS.CEGA
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Analysis.Complex.ExponentialBounds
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

/-!
# The amplitude propagator, Lemma 4.4

The amplitudes of a layer evolve by the two by two system `Y' = σ ampGen (a t) (b t) Y`, whose
propagator `R̂(t, s)` is part of a `RecipeKin`. Lemma 4.4 of the paper says that this propagator
never outgrows the growth of the layer: after the burn-in time `t_in + 2/σ`,
`‖R̂(t, s)‖ growth(s) ≤ 30/ψ₀² growth(t)` and `growth(s) ≤ 2 growth(t)` for `s ≤ t`.

The proof works with the abstract data `AmpKin` and the hypotheses `HabK` and `HabDipK`, which
follow the four phases of a stage: growth while `a` and `b` are positive
(`AmpKin.propagator_growth_le_before_tv`), the
over-tilt window (`AmpKin.overtilt`), the hold where `b = 0` (`AmpKin.hold`) and the late phase
(`AmpKin.later`), each controlled with the Grönwall bound `linProp_gronwall`. The statement for the
kinematics of a layer is `propagator_growth_le`, transferred through `RecipeKin.ampKin`, `Hab.toK`
and `HabSel.toK`. The book states the lemma in the chapter "A layer on a background".
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace Layer

/-- The max norm `max |Y₀| |Y₁|` of a plane vector. -/
@[expose] def supNorm2 (Y : R2) : ℝ := max |Y 0| |Y 1|

/-- The generator `ampGen a b` sends `v` to `(a v₁, b v₀)`. -/
theorem ampGen_opNorm_apply_aux (a b : ℝ) (v : R2) :
    ampGen a b v 0 = a * v 1 ∧ ampGen a b v 1 = b * v 0 := by
  constructor <;> simp [ampGen, e] <;> ring

/-- The Euclidean norm of a plane vector in coordinates, `‖v‖ = √(v₀² + v₁²)`. -/
theorem ampGen_opNorm_norm2_aux (v : R2) : ‖v‖ = Real.sqrt (v 0 ^ 2 + v 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

/-- The operator norm of the generator `ampGen a b` is `max |a| |b|`. -/
theorem ampGen_opNorm (a b : ℝ) : ‖ampGen a b‖ = max |a| |b| := by
  set M := max |a| |b|
  have hM0 : 0 ≤ M := le_max_of_le_left (abs_nonneg a)
  have ha : |a| ≤ M := le_max_left _ _
  have hb : |b| ≤ M := le_max_right _ _
  apply ContinuousLinearMap.opNorm_eq_of_bounds hM0
  · intro v
    obtain ⟨f0, f1⟩ := ampGen_opNorm_apply_aux a b v
    rw [ampGen_opNorm_norm2_aux (ampGen a b v), ampGen_opNorm_norm2_aux v, f0, f1,
      ← Real.sqrt_sq hM0, ← Real.sqrt_mul (sq_nonneg M)]
    apply Real.sqrt_le_sqrt
    have ha2 : a ^ 2 ≤ M ^ 2 := by rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg a) ha 2
    have hb2 : b ^ 2 ≤ M ^ 2 := by rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg b) hb 2
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), mul_le_mul_of_nonneg_right ha2 (sq_nonneg (v 1)),
      mul_le_mul_of_nonneg_right hb2 (sq_nonneg (v 0))]
  · intro N _ h
    have h1 := h (e 1)
    have h0 := h (e 0)
    obtain ⟨f0, f1⟩ := ampGen_opNorm_apply_aux a b (e 1)
    obtain ⟨g0, g1⟩ := ampGen_opNorm_apply_aux a b (e 0)
    have ne1 : ‖(e 1 : R2)‖ = 1 := by simp [e]
    have ne0 : ‖(e 0 : R2)‖ = 1 := by simp [e]
    have n1 : ‖ampGen a b (e 1)‖ = |a| := by
      rw [ampGen_opNorm_norm2_aux, f0, f1]; simp [e, Real.sqrt_sq_eq_abs]
    have n0 : ‖ampGen a b (e 0)‖ = |b| := by
      rw [ampGen_opNorm_norm2_aux, g0, g1]; simp [e, Real.sqrt_sq_eq_abs]
    rw [n1, ne1, mul_one] at h1
    rw [n0, ne0, mul_one] at h0
    exact max_le h1 h0

/-- The integral `u ↦ ∫ s..u, m` of a continuous function has derivative `m τ` within `[t₀, t₁]` at
every point. -/
theorem linProp_gronwall_prim_aux {t0 t1 s : ℝ} {m : ℝ → ℝ} (hm : ContinuousOn m (Icc t0 t1))
    (hs : s ∈ Icc t0 t1) :
    ∀ τ ∈ Icc t0 t1, HasDerivWithinAt (fun u ↦ ∫ x in s..u, m x) (m τ) (Icc t0 t1) τ := by
  intro τ hτ
  have : Fact (τ ∈ Icc t0 t1) := ⟨hτ⟩
  have hint : IntervalIntegrable m volume s τ :=
    (hm.mono (uIcc_subset_Icc hs hτ)).intervalIntegrable
  exact intervalIntegral.integral_hasDerivWithinAt_right hint
    (hm.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc τ) (hm τ hτ)

/-- Grönwall's bound for a linear system on `[t₀, t₁]`: if `Y' = A(τ) Y` and `‖A τ‖ ≤ m τ` with `m`
continuous, then `‖Y t‖ ≤ exp (∫ s..t, m) ‖Y s‖` for `s ≤ t`. -/
theorem linProp_gronwall (A : ℝ → (R2 →L[ℝ] R2)) (t0 t1 : ℝ) (Y : ℝ → R2)
    (hY : ∀ τ ∈ Icc t0 t1, HasDerivWithinAt Y (A τ (Y τ)) (Icc t0 t1) τ) (m : ℝ → ℝ)
    (hm : ContinuousOn m (Icc t0 t1)) (hAm : ∀ τ ∈ Icc t0 t1, ‖A τ‖ ≤ m τ) :
    ∀ s ∈ Icc t0 t1, ∀ t ∈ Icc t0 t1, s ≤ t → ‖Y t‖ ≤ Real.exp (∫ τ in s..t, m τ) * ‖Y s‖ := by
  intro s hs t ht hst
  set Λ : ℝ → ℝ := fun u ↦ ∫ x in s..u, m x with hΛ
  have hΛd := linProp_gronwall_prim_aux hm hs
  set G : ℝ → ℝ := fun u ↦ Real.exp (-2 * Λ u) * ‖Y u‖ ^ 2 with hG
  have hGd : ∀ τ ∈ Icc t0 t1, HasDerivWithinAt G
      (Real.exp (-2 * Λ τ) * (-2 * m τ) * ‖Y τ‖ ^ 2 +
        Real.exp (-2 * Λ τ) * (2 * inner ℝ (Y τ) (A τ (Y τ)))) (Icc t0 t1) τ := by
    intro τ hτ
    have h1 : HasDerivWithinAt (fun u ↦ Real.exp (-2 * Λ u)) (Real.exp (-2 * Λ τ) * (-2 * m τ))
        (Icc t0 t1) τ := ((hΛd τ hτ).const_mul (-2)).exp
    have h2 := (hY τ hτ).norm_sq
    exact h1.mul h2
  have hGle : ∀ τ ∈ Icc t0 t1,
      Real.exp (-2 * Λ τ) * (-2 * m τ) * ‖Y τ‖ ^ 2 +
        Real.exp (-2 * Λ τ) * (2 * inner ℝ (Y τ) (A τ (Y τ))) ≤ 0 := by
    intro τ hτ
    have hex := Real.exp_pos (-2 * Λ τ)
    have hin : inner ℝ (Y τ) (A τ (Y τ)) ≤ m τ * ‖Y τ‖ ^ 2 := by
      calc inner ℝ (Y τ) (A τ (Y τ)) ≤ ‖Y τ‖ * ‖A τ (Y τ)‖ := real_inner_le_norm _ _
        _ ≤ ‖Y τ‖ * (‖A τ‖ * ‖Y τ‖) := by gcongr; exact (A τ).le_opNorm _
        _ ≤ ‖Y τ‖ * (m τ * ‖Y τ‖) := by gcongr; exact hAm τ hτ
        _ = m τ * ‖Y τ‖ ^ 2 := by ring
    nlinarith [mul_le_mul_of_nonneg_left hin hex.le]
  have hconv : Convex ℝ (Icc s t) := convex_Icc s t
  have hsub : Icc s t ⊆ Icc t0 t1 := Icc_subset_Icc hs.1 ht.2
  have hint : interior (Icc s t) = Ioo s t := interior_Icc
  have hGc : ContinuousOn G (Icc s t) := fun τ hτ ↦ ((hGd τ (hsub hτ)).continuousWithinAt).mono hsub
  have hanti : AntitoneOn G (Icc s t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos hconv hGc
    · rw [hint]; intro τ hτ
      exact (hGd τ (hsub ⟨hτ.1.le, hτ.2.le⟩)).mono (Ioo_subset_Icc_self.trans hsub)
    · rw [hint]; intro τ hτ; exact hGle τ (hsub ⟨hτ.1.le, hτ.2.le⟩)
  have h1 := hanti ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  have hΛs : Λ s = 0 := by simp [hΛ]
  simp only [hG, hΛs, mul_zero, Real.exp_zero, one_mul] at h1
  have hmul : Real.exp (-2 * Λ t) * Real.exp (2 * Λ t) = 1 := by cas
  have h2 : ‖Y t‖ ^ 2 ≤ (Real.exp (Λ t) * ‖Y s‖) ^ 2 := by
    calc ‖Y t‖ ^ 2 = Real.exp (-2 * Λ t) * ‖Y t‖ ^ 2 * Real.exp (2 * Λ t) := by nlinarith
      _ ≤ ‖Y s‖ ^ 2 * Real.exp (2 * Λ t) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = (Real.exp (Λ t) * ‖Y s‖) ^ 2 := by
          rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  have hpos : 0 ≤ Real.exp (Λ t) * ‖Y s‖ := by positivity
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hpos two_ne_zero).1 h2

/-- The generator is linear in its coefficients: `ampGen a b = a ampGen 1 0 + b ampGen 0 1`. -/
theorem ampGen_eq_smul_add_smul (a b : ℝ) : ampGen a b = a • ampGen 1 0 + b • ampGen 0 1 := by
  refine ContinuousLinearMap.ext fun v ↦ PiLp.ext fun i ↦ ?_
  simp only [add_apply, smul_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  fin_cases i
  · simp only [Fin.zero_eta, (ampGen_opNorm_apply_aux _ _ v).1]; ring
  · simp only [Fin.mk_one, (ampGen_opNorm_apply_aux _ _ v).2]; ring

/-- Comparison of the max norm and the Euclidean norm: `supNorm2 v ≤ ‖v‖ ≤ √2 supNorm2 v`. -/
theorem supNorm2_le_norm_le_sqrt_two_mul (v : R2) : supNorm2 v ≤ ‖v‖ ∧
    ‖v‖ ≤ Real.sqrt 2 * supNorm2 v := by
  have hn := ampGen_opNorm_norm2_aux v
  have hM0 : 0 ≤ supNorm2 v := le_max_of_le_left (abs_nonneg _)
  constructor
  · rw [hn]
    apply max_le
    · rw [show |v 0| = Real.sqrt (v 0 ^ 2) by rw [Real.sqrt_sq_eq_abs]]
      exact Real.sqrt_le_sqrt (by nlinarith)
    · rw [show |v 1| = Real.sqrt (v 1 ^ 2) by rw [Real.sqrt_sq_eq_abs]]
      exact Real.sqrt_le_sqrt (by nlinarith)
  · rw [hn, show Real.sqrt 2 * supNorm2 v = Real.sqrt (2 * supNorm2 v ^ 2) by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hM0]]
    apply Real.sqrt_le_sqrt
    have h0 : v 0 ^ 2 ≤ supNorm2 v ^ 2 := by
      rw [← sq_abs (v 0)]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
    have h1 : v 1 ^ 2 ≤ supNorm2 v ^ 2 := by
      rw [← sq_abs (v 1)]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
    linarith

/-- The generator `σ • ampGen (a t) (b t)` is continuous where `a` and `b` are. -/
theorem continuousOn_smul_ampGen (σ : ℝ) {a b : ℝ → ℝ} {s : Set ℝ} (hac : ContinuousOn a s)
    (hbc : ContinuousOn b s) : ContinuousOn (fun t ↦ σ • ampGen (a t) (b t)) s := by
  have e1 : (fun t ↦ σ • ampGen (a t) (b t)) = fun t ↦
      σ • (a t • ampGen 1 0 + b t • ampGen 0 1) := by
    funext t; rw [ampGen_eq_smul_add_smul]
  rw [e1]
  exact ((hac.smul (continuousOn_const (c := ampGen 1 0))).add
    (hbc.smul (continuousOn_const (c := ampGen 0 1)))).const_smul σ

/-- The data of Lemma 4.4: a propagator `Rh` of `σ • ampGen (a t) (b t)` on `[tIn, τ]` whose first
column is `(growth, whatD)`. -/
structure AmpKin where
  /-- Start time of the stage. -/
  tIn : ℝ
  /-- End time of the stage. -/
  τ : ℝ
  /-- The rate `σ` in front of the generator. -/
  σ : ℝ
  /-- The coefficient `a` in the upper right of the generator, which feeds the temperature
  amplitude. -/
  a : ℝ → ℝ
  /-- The coefficient `b` in the lower left of the generator, which feeds the vorticity
  amplitude. -/
  b : ℝ → ℝ
  /-- The growth, the first entry of `Rh t tIn e₀`. -/
  growth : ℝ → ℝ
  /-- The scaled vorticity amplitude, the second entry of `Rh t tIn e₀`. -/
  whatD : ℝ → ℝ
  /-- The propagator `Rh t s` of the amplitude system. -/
  Rh : ℝ → ℝ → (R2 →L[ℝ] R2)
  /-- `Rh` is the propagator of `σ ampGen (a t) (b t)` on `[tIn, τ]`. -/
  prop : IsLinPropagator (fun t ↦ σ • ampGen (a t) (b t)) (Icc tIn τ) Rh
  /-- The growth is the first entry of the first column of `Rh`. -/
  growth_eq : ∀ t, Rh t tIn (e 0) 0 = growth t
  /-- `whatD` is the second entry of the first column of `Rh`. -/
  whatD_eq : ∀ t, Rh t tIn (e 0) 1 = whatD t

/-- The first column of `Rh t tIn` is `(growth t, whatD t)`. -/
private theorem AmpKin.design (K : AmpKin) (t : ℝ) :
    K.Rh t K.tIn (e 0) 0 = K.growth t ∧ K.Rh t K.tIn (e 0) 1 = K.whatD t :=
  ⟨K.growth_eq t, K.whatD_eq t⟩

/-- The hypotheses of Lemma 4.4 on the coefficients and the first column of an `AmpKin`. -/
structure HabK (K : AmpKin) (ψ0 ρnext tv T th : ℝ) : Prop where
  /-- The phase times are ordered, `tIn < tv < T ≤ th ≤ τ`. -/
  times : K.tIn < tv ∧ tv < T ∧ T ≤ th ∧ th ≤ K.τ
  /-- The burn-in `[tIn, tIn + 2/σ]` ends before `tv`. -/
  burnin_le : K.tIn + 2 / K.σ ≤ tv
  /-- The tilt satisfies `0 < ψ₀ ≤ 0.01`. -/
  psi0_range : 0 < ψ0 ∧ ψ0 ≤ 0.01
  /-- The rate `σ` is positive. -/
  sigma_pos : 0 < K.σ
  /-- The ratio to the next step satisfies `ρnext ≥ 42`. -/
  rho_ge : 42 ≤ ρnext
  /-- The late phase costs at most a factor `√2`: `36 ρnext^(-1/2)/ψ₀ + 0.018 ψ₀ ≤ log 2 / 2`. -/
  smallness : 36 * ρnext ^ (-(1 / 2 : ℝ)) / ψ0 + 0.018 * ψ0 ≤ Real.log 2 / 2
  /-- The coefficients `a` and `b` are continuous on the stage. -/
  cont : ContinuousOn K.a (Icc K.tIn K.τ) ∧ ContinuousOn K.b (Icc K.tIn K.τ)
  /-- On the whole stage `a > 0`. -/
  a_pos : ∀ t ∈ Icc K.tIn K.τ, 0 < K.a t
  /-- On the whole stage `a ≤ 1.32`. -/
  a_le : ∀ t ∈ Icc K.tIn K.τ, K.a t ≤ 1.32
  /-- On the whole stage the growth is positive. -/
  growth_pos : ∀ t ∈ Icc K.tIn K.τ, 0 < K.growth t
  /-- Growth phase: `a > 0` on `[tIn, tv]`. -/
  h1_a : ∀ t ∈ Icc K.tIn tv, 0 < K.a t
  /-- Growth phase: `b > 0` on `[tIn, tv)` and `b tv = 0`. -/
  h1_b : (∀ t ∈ Ico K.tIn tv, 0 < K.b t) ∧ K.b tv = 0
  /-- Growth phase: `whatD ≤ (0.32/ψ₀) growth`. -/
  h1_sup : ∀ t ∈ Icc K.tIn tv, K.whatD t ≤ (0.32 / ψ0) * K.growth t
  /-- After burn-in and up to `tv`: `whatD ≥ 0.619 growth`. -/
  h1_inf : ∀ t ∈ Icc (K.tIn + 2 / K.σ) tv, 0.619 * K.growth t ≤ K.whatD t
  /-- During burn-in both coefficients are at most `3/2` in size. -/
  h1' : ∀ t ∈ Icc K.tIn (K.tIn + 2 / K.σ), K.a t ≤ 3 / 2 ∧ |K.b t| ≤ 3 / 2
  /-- Over-tilt window `[tv, T]`: `b ≤ 0`. -/
  h2_sign : ∀ t ∈ Icc tv T, K.b t ≤ 0
  /-- Over-tilt window `[tv, T]`: `a ≤ 1.3 ψ₀²` and `|b| ≤ 0.36`. -/
  h2_size : ∀ t ∈ Icc tv T, K.a t ≤ 1.3 * ψ0 ^ 2 ∧ |K.b t| ≤ 0.36
  /-- The over-tilt window lasts at most `1.60` in slow time, `σ ψ₀ (T - tv) ≤ 1.60`. -/
  h2_dur : K.σ * ψ0 * (T - tv) ≤ 1.60
  /-- Hold `[T, th]`: `b = 0`, so the vorticity amplitude is frozen. -/
  h3_b : ∀ t ∈ Icc T th, K.b t = 0
  /-- Hold: `σ ∫ a ≤ 0.107 ψ₀²` over `[T, th]`. -/
  h3_a : K.σ * ∫ t in T..th, K.a t ≤ 0.107 * ψ0 ^ 2
  /-- Late phase `[th, τ]`: `σ ∫ |b| ≤ 36 ρnext^(-1/2)/ψ₀`. -/
  h4_b : K.σ * ∫ t in th..K.τ, |K.b t| ≤ 36 * ρnext ^ (-(1 / 2 : ℝ)) / ψ0
  /-- Late phase: `σ ∫ √(a |b|) ≤ 2.5 ρnext^(-1/4)`. -/
  h4_ab : K.σ * ∫ t in th..K.τ, Real.sqrt (K.a t * |K.b t|) ≤ 2.5 * ρnext ^ (-(1 / 4 : ℝ))
  /-- From `T` on: `σ ∫ a ≤ 0.018 ψ₀`. -/
  h4_a : K.σ * ∫ t in T..K.τ, K.a t ≤ 0.018 * ψ0
  /-- Late phase: the feed `σ ∫ a |whatD|/|growth|` is at most `0.08 ψ₀ ρnext^(-1/2)`. -/
  h4_feed : K.σ * ∫ t in th..K.τ, K.a t * (|K.whatD t| / |K.growth t|) ≤
    0.08 * ψ0 * ρnext ^ (-(1 / 2 : ℝ))

/-- The selection hypothesis of Lemma 4.4 in the form that allows the growth to dip by a factor
`1 - δ`. -/
structure HabDipK (K : AmpKin) (tv T δ : ℝ) : Prop where
  /-- The dip satisfies `0 ≤ δ < 1/2`. -/
  delta_range : 0 ≤ δ ∧ δ < 1 / 2
  /-- On `[tv, T]` the growth never drops below `1 - δ` times an earlier value. -/
  dip : ∀ s t : ℝ, tv ≤ s → s ≤ t → t ≤ T → (1 - δ) * K.growth s ≤ K.growth t
  /-- The vorticity amplitude vanishes at the landing time, `whatD T = 0`. -/
  parks : K.whatD T = 0

namespace AmpKin

/-- While `a` and `b` are nonnegative the propagator has nonnegative entries. -/
theorem coop_nonneg (K : AmpKin) (tv : ℝ) (htv : tv ≤ K.τ) (hσ : 0 ≤ K.σ)
    (ha : ∀ t ∈ Icc K.tIn tv, 0 ≤ K.a t) (hb : ∀ t ∈ Icc K.tIn tv, 0 ≤ K.b t)
    (hac : ContinuousOn K.a (Icc K.tIn tv)) (hbc : ContinuousOn K.b (Icc K.tIn tv)) :
    ∀ s t : ℝ, K.tIn ≤ s → s ≤ t → t ≤ tv → ∀ i j : Fin 2, 0 ≤ K.Rh t s (e j) i := by
  intro s t hs hst htv' i j
  have hsI : s ∈ Icc K.tIn K.τ := ⟨hs, hst.trans (htv'.trans htv)⟩
  obtain ⟨Ma, hMa⟩ := isCompact_Icc.exists_bound_of_continuousOn hac
  obtain ⟨Mb, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn hbc
  set Kc := K.σ * (|Ma| + |Mb|) with hKc
  set Y : ℝ → R2 := fun τ ↦ K.Rh τ s (e j) with hY
  have hYd : ∀ τ ∈ Icc K.tIn K.τ,
      HasDerivWithinAt Y ((K.σ • ampGen (K.a τ) (K.b τ)) (Y τ)) (Icc K.tIn K.τ) τ := by
    intro τ hτ
    have h := K.prop.eqn s hsI τ hτ
    exact ((ContinuousLinearMap.apply ℝ R2 (e j)).hasFDerivAt.comp_hasDerivWithinAt τ h)
  set Θ : ℝ → ℝ := fun τ ↦ Y τ 0 with hΘ
  set W : ℝ → ℝ := fun τ ↦ Y τ 1 with hW
  have hΘd : ∀ τ ∈ Icc K.tIn K.τ, HasDerivWithinAt Θ (K.σ * (K.a τ * W τ)) (Icc K.tIn K.τ) τ := by
    intro τ hτ
    have h := (EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt τ (hYd τ hτ)
    have e1 : (EuclideanSpace.proj (0 : Fin 2)) ((K.σ • ampGen (K.a τ) (K.b τ)) (Y τ)) =
        K.σ * (K.a τ * W τ) := by
      rw [smul_apply, EuclideanSpace.coe_proj]
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [(ampGen_opNorm_apply_aux (K.a τ) (K.b τ) (Y τ)).1]
    rw [e1] at h; exact h
  have hWd : ∀ τ ∈ Icc K.tIn K.τ, HasDerivWithinAt W (K.σ * (K.b τ * Θ τ)) (Icc K.tIn K.τ) τ := by
    intro τ hτ
    have h := (EuclideanSpace.proj (1 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt τ (hYd τ hτ)
    have e1 : (EuclideanSpace.proj (1 : Fin 2)) ((K.σ • ampGen (K.a τ) (K.b τ)) (Y τ)) =
        K.σ * (K.b τ * Θ τ) := by
      rw [smul_apply, EuclideanSpace.coe_proj]
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [(ampGen_opNorm_apply_aux (K.a τ) (K.b τ) (Y τ)).2]
    rw [e1] at h; exact h
  set n : ℝ → ℝ := fun τ ↦ (min (Θ τ) 0) ^ 2 + (min (W τ) 0) ^ 2 with hn
  have hnd : ∀ τ ∈ Icc K.tIn K.τ, HasDerivWithinAt n
      (2 * min (Θ τ) 0 * (K.σ * (K.a τ * W τ)) + 2 * min (W τ) 0 * (K.σ * (K.b τ * Θ τ)))
      (Icc K.tIn K.τ) τ := by
    intro τ hτ
    exact ((hasDerivAt_min_zero_sq (Θ τ)).comp_hasDerivWithinAt τ (hΘd τ hτ)).add
      ((hasDerivAt_min_zero_sq (W τ)).comp_hasDerivWithinAt τ (hWd τ hτ))
  have hn0 : ∀ τ, 0 ≤ n τ := fun τ ↦ by simp only [hn]; positivity
  have hnle : ∀ τ ∈ Icc K.tIn tv,
      2 * min (Θ τ) 0 * (K.σ * (K.a τ * W τ)) + 2 * min (W τ) 0 * (K.σ * (K.b τ * Θ τ))
        ≤ Kc * n τ := by
    intro τ hτ
    have a0 := ha τ hτ; have b0 := hb τ hτ
    have aM : K.a τ ≤ |Ma| :=
      (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hMa τ hτ).trans (le_abs_self _))
    have bM : K.b τ ≤ |Mb| :=
      (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hMb τ hτ).trans (le_abs_self _))
    have h1 := two_mul_min_zero_mul_le_add_sq (Θ τ) (W τ)
    have h2 := two_mul_min_zero_mul_le_add_sq (W τ) (Θ τ)
    have e1 : 2 * min (Θ τ) 0 * (K.σ * (K.a τ * W τ)) + 2 * min (W τ) 0 * (K.σ * (K.b τ * Θ τ))
        = K.σ * K.a τ * (2 * min (Θ τ) 0 * W τ) + K.σ * K.b τ * (2 * min (W τ) 0 * Θ τ) := by
      linarith
    rw [e1]
    have hn' : n τ = (min (Θ τ) 0) ^ 2 + (min (W τ) 0) ^ 2 := rfl
    calc _ ≤ K.σ * K.a τ * ((min (Θ τ) 0) ^ 2 + (min (W τ) 0) ^ 2) +
          K.σ * K.b τ * ((min (W τ) 0) ^ 2 + (min (Θ τ) 0) ^ 2) := by
          gcongr
      _ = K.σ * (K.a τ + K.b τ) * n τ := by rw [hn']; ring
      _ ≤ K.σ * (|Ma| + |Mb|) * n τ := by gcongr
      _ = Kc * n τ := by rw [hKc]
  set G : ℝ → ℝ := fun τ ↦ Real.exp (-Kc * (τ - s)) * n τ with hG
  have hGd : ∀ τ ∈ Icc K.tIn K.τ, HasDerivWithinAt G
      (Real.exp (-Kc * (τ - s)) * (-Kc) * n τ + Real.exp (-Kc * (τ - s)) *
        (2 * min (Θ τ) 0 * (K.σ * (K.a τ * W τ)) + 2 * min (W τ) 0 * (K.σ * (K.b τ * Θ τ))))
      (Icc K.tIn K.τ) τ := by
    intro τ hτ
    have he : HasDerivWithinAt (fun τ ↦ Real.exp (-Kc * (τ - s))) (Real.exp (-Kc * (τ - s)) * (-Kc))
        (Icc K.tIn K.τ) τ := by cas
    exact he.mul (hnd τ hτ)
  have hsub : Icc s t ⊆ Icc K.tIn K.τ := Icc_subset_Icc hs (htv'.trans htv)
  have hsub' : Icc s t ⊆ Icc K.tIn tv := Icc_subset_Icc hs htv'
  have hGc : ContinuousOn G (Icc s t) := fun τ hτ ↦ ((hGd τ (hsub hτ)).continuousWithinAt).mono hsub
  have hanti : AntitoneOn G (Icc s t) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s t) hGc
    · rw [interior_Icc]; intro τ hτ
      exact (hGd τ (hsub ⟨hτ.1.le, hτ.2.le⟩)).mono (Ioo_subset_Icc_self.trans hsub)
    · rw [interior_Icc]; intro τ hτ
      have hex := Real.exp_pos (-Kc * (τ - s))
      have h1 := hnle τ (hsub' ⟨hτ.1.le, hτ.2.le⟩)
      nlinarith [mul_le_mul_of_nonneg_left h1 hex.le, hn0 τ]
  have hns : n s = 0 := by
    have hYs : Y s = e j := by
      simp only [hY]; rw [K.prop.init s hsI]; rfl
    simp only [hn, hΘ, hW, hYs, e, PiLp.single_apply]
    split_ifs <;> simp
  have h1 := hanti ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  simp only [hG, sub_self, mul_zero, Real.exp_zero, hns] at h1
  have hnt : n t = 0 := by
    have hex := Real.exp_pos (-Kc * (t - s))
    have : n t ≤ 0 := by nlinarith
    exact le_antisymm this (hn0 t)
  have hΘt : 0 ≤ Θ t := by
    have h0 : (min (Θ t) 0) ^ 2 = 0 := by
      simp only [hn] at hnt; nlinarith [sq_nonneg (min (W t) 0), sq_nonneg (min (Θ t) 0)]
    have h1 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
    rcases le_total (Θ t) 0 with h | h
    · rw [min_eq_left h] at h1; linarith
    · exact h
  have hWt : 0 ≤ W t := by
    have h0 : (min (W t) 0) ^ 2 = 0 := by
      simp only [hn] at hnt; nlinarith [sq_nonneg (min (W t) 0), sq_nonneg (min (Θ t) 0)]
    have h1 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0
    rcases le_total (W t) 0 with h | h
    · rw [min_eq_left h] at h1; linarith
    · exact h
  fin_cases i
  · exact hΘt
  · exact hWt

/-- The propagator restricted to `[tIn, tv]`. -/
private theorem coop_bound_restrict (K : AmpKin) (tv : ℝ) (htv : tv ≤ K.τ) :
    IsLinPropagator (fun t ↦ K.σ • ampGen (K.a t) (K.b t)) (Icc K.tIn tv) K.Rh :=
  { init := fun s hs ↦ K.prop.init s ⟨hs.1, hs.2.trans htv⟩
    eqn := fun s hs t ht ↦
      (K.prop.eqn s ⟨hs.1, hs.2.trans htv⟩ t ⟨ht.1, ht.2.trans htv⟩).mono
        (Icc_subset_Icc le_rfl htv) }

/-- While `a` and `b` are nonnegative each entry of `Rh t s Y` is bounded by the first column at
`t`. -/
theorem coop_bound (K : AmpKin) (tv : ℝ) (htv : tv ≤ K.τ) (hσ : 0 ≤ K.σ)
    (ha : ∀ t ∈ Icc K.tIn tv, 0 ≤ K.a t) (hb : ∀ t ∈ Icc K.tIn tv, 0 ≤ K.b t)
    (hac : ContinuousOn K.a (Icc K.tIn tv)) (hbc : ContinuousOn K.b (Icc K.tIn tv)) :
    ∀ s t : ℝ, K.tIn ≤ s → s ≤ t → t ≤ tv → 0 < K.growth s → 0 < K.whatD s → ∀ Y : R2,
      |K.Rh t s Y 0| ≤ supNorm2 Y / min (K.growth s) (K.whatD s) * K.growth t ∧
      |K.Rh t s Y 1| ≤ supNorm2 Y / min (K.growth s) (K.whatD s) * K.whatD t := by
  intro s t hs hst htv' hg hw Y
  have hnn := K.coop_nonneg tv htv hσ ha hb hac hbc s t hs hst htv'
  set Rij : Fin 2 → Fin 2 → ℝ := fun i j ↦ K.Rh t s (e j) i
  have hR0 : ∀ i j, 0 ≤ Rij i j := fun i j ↦ hnn i j
  have hcoc := linPropagator_cocycle _ K.tIn tv (continuousOn_smul_ampGen K.σ hac hbc) K.Rh
    (K.coop_bound_restrict tv htv) K.tIn ⟨le_rfl, hs.trans (hst.trans htv')⟩
    s ⟨hs, hst.trans htv'⟩ t ⟨hs.trans hst, htv'⟩
  have hYd : K.Rh t s (K.Rh s K.tIn (e 0)) = K.Rh t K.tIn (e 0) := by grind
  set g' := K.growth s with hgdef
  set w := K.whatD s with hwdef
  set mn := min g' w
  have hmn0 : 0 < mn := lt_min hg hw
  have hYds : K.Rh s K.tIn (e 0) = g' • e 0 + w • e 1 := by
    have h := eq_smul_e_add_smul_e (K.Rh s K.tIn (e 0))
    rw [(K.design s).1, (K.design s).2] at h
    rw [hgdef, hwdef]; exact h
  have hYdt : ∀ i, K.Rh t K.tIn (e 0) i = g' * Rij i 0 + w * Rij i 1 := by
    intro i
    rw [← hYd, hYds, map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      smul_eq_mul, smul_eq_mul]
  have hsum : ∀ i, Rij i 0 + Rij i 1 ≤ K.Rh t K.tIn (e 0) i / mn := by
    intro i
    rw [le_div_iff₀ hmn0, hYdt]
    have := hR0 i 0; have := hR0 i 1
    nlinarith [min_le_left g' w, min_le_right g' w, hR0 i 0, hR0 i 1]
  have hRY : ∀ i, K.Rh t s Y i = Y 0 * Rij i 0 + Y 1 * Rij i 1 := by
    intro i
    conv_lhs => rw [eq_smul_e_add_smul_e Y]
    rw [map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
      smul_eq_mul, smul_eq_mul]
  have hY0 : |Y 0| ≤ supNorm2 Y := le_max_left _ _
  have hY1 : |Y 1| ≤ supNorm2 Y := le_max_right _ _
  have hsN : 0 ≤ supNorm2 Y := le_max_of_le_left (abs_nonneg _)
  have key : ∀ i, |K.Rh t s Y i| ≤ supNorm2 Y / mn * K.Rh t K.tIn (e 0) i := by
    intro i
    rw [hRY]
    calc |Y 0 * Rij i 0 + Y 1 * Rij i 1| ≤ |Y 0 * Rij i 0| + |Y 1 * Rij i 1| := abs_add_le _ _
      _ = |Y 0| * Rij i 0 + |Y 1| * Rij i 1 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (hR0 i 0), abs_of_nonneg (hR0 i 1)]
      _ ≤ supNorm2 Y * Rij i 0 + supNorm2 Y * Rij i 1 :=
          add_le_add (mul_le_mul_of_nonneg_right hY0 (hR0 i 0))
            (mul_le_mul_of_nonneg_right hY1 (hR0 i 1))
      _ = supNorm2 Y * (Rij i 0 + Rij i 1) := by ring
      _ ≤ supNorm2 Y * (K.Rh t K.tIn (e 0) i / mn) := mul_le_mul_of_nonneg_left (hsum i) hsN
      _ = supNorm2 Y / mn * K.Rh t K.tIn (e 0) i := by ring
  have k0 := key 0
  have k1 := key 1
  rw [(K.design t).1] at k0
  rw [(K.design t).2] at k1
  exact ⟨k0, k1⟩

/-- The growth solves `growth' = σ * a * whatD`. -/
private theorem growth_deriv (K : AmpKin) :
    ∀ τ ∈ Icc K.tIn K.τ,
      HasDerivWithinAt K.growth (K.σ * (K.a τ * K.whatD τ)) (Icc K.tIn K.τ) τ := by
  intro τ hτ
  have hsI : K.tIn ∈ Icc K.tIn K.τ := ⟨le_rfl, hτ.1.trans hτ.2⟩
  have h := K.prop.eqn K.tIn hsI τ hτ
  have hY := (ContinuousLinearMap.apply ℝ R2 (e 0)).hasFDerivAt.comp_hasDerivWithinAt τ h
  have hΘ := (EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt τ hY
  have e1 : (EuclideanSpace.proj (0 : Fin 2))
      ((ContinuousLinearMap.apply ℝ R2 (e 0))
        (((fun t ↦ K.σ • ampGen (K.a t) (K.b t)) τ).comp (K.Rh τ K.tIn))) =
      K.σ * (K.a τ * K.whatD τ) := by
    rw [EuclideanSpace.coe_proj]
    simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply,
      smul_apply, PiLp.smul_apply, smul_eq_mul]
    rw [(ampGen_opNorm_apply_aux _ _ _).1, (K.design τ).2]
  have e2 : K.growth = fun t ↦ K.Rh t K.tIn (e 0) 0 := by
    funext t; exact ((K.design t).1).symm
  rw [e1] at hΘ
  rw [e2]
  exact hΘ

/-- Lemma 4.4(a): after burn-in the propagator is controlled by the growth, which is monotone up to
`tv`. -/
theorem propagator_growth_le_before_tv (K : AmpKin) (ψ0 ρnext tv T th : ℝ)
    (hab : HabK K ψ0 ρnext tv T th) :
    (∀ s t : ℝ, K.tIn + 2 / K.σ ≤ s → s ≤ t → t ≤ tv →
        ‖K.Rh t s‖ * K.growth s ≤ Real.sqrt 2 * (0.32 / 0.619) / ψ0 * K.growth t) ∧
      MonotoneOn K.growth (Icc K.tIn tv) ∧
      (∀ t ∈ Icc K.tIn tv, 1 ≤ K.growth t ∧ 0 ≤ K.whatD t) := by
  obtain ⟨htimes1, htimes2, htimes3, htimes4⟩ := hab.times
  have htv : tv ≤ K.τ := by linarith
  have hσ := hab.sigma_pos
  obtain ⟨hψ0, hψ1⟩ := hab.psi0_range
  have hsubτ : Icc K.tIn tv ⊆ Icc K.tIn K.τ := Icc_subset_Icc le_rfl htv
  have ha : ∀ t ∈ Icc K.tIn tv, 0 ≤ K.a t := fun t ht ↦ (hab.h1_a t ht).le
  have hb : ∀ t ∈ Icc K.tIn tv, 0 ≤ K.b t := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with h | h
    · rw [h, hab.h1_b.2]
    · exact (hab.h1_b.1 t ⟨ht.1, h⟩).le
  have hac : ContinuousOn K.a (Icc K.tIn tv) := hab.cont.1.mono hsubτ
  have hbc : ContinuousOn K.b (Icc K.tIn tv) := hab.cont.2.mono hsubτ
  have hnn := K.coop_nonneg tv htv hσ.le ha hb hac hbc
  have hW0 : ∀ t ∈ Icc K.tIn tv, 0 ≤ K.whatD t := fun t ht ↦ by
    rw [← (K.design t).2]; exact hnn K.tIn t le_rfl ht.1 ht.2 1 0
  have hgd := K.growth_deriv
  have hgc : ContinuousOn K.growth (Icc K.tIn tv) := fun t ht ↦
    ((hgd t (hsubτ ht)).continuousWithinAt).mono hsubτ
  have hmono : MonotoneOn K.growth (Icc K.tIn tv) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hgc
    · rw [interior_Icc]; intro t ht
      exact (hgd t (hsubτ ⟨ht.1.le, ht.2.le⟩)).mono (Ioo_subset_Icc_self.trans hsubτ)
    · rw [interior_Icc]; intro t ht
      have := ha t ⟨ht.1.le, ht.2.le⟩; have := hW0 t ⟨ht.1.le, ht.2.le⟩
      positivity
  have hg1 : K.growth K.tIn = 1 := by
    rw [← (K.design K.tIn).1, K.prop.init K.tIn ⟨le_rfl, htimes1.le.trans htv⟩]
    simp [e]
  have hge1 : ∀ t ∈ Icc K.tIn tv, 1 ≤ K.growth t := fun t ht ↦ by
    rw [← hg1]; exact hmono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  refine ⟨?_, hmono, fun t ht ↦ ⟨hge1 t ht, hW0 t ht⟩⟩
  intro s t hs hst htv'
  have h2σ : 0 < 2 / K.σ := by positivity
  have hsIn : K.tIn ≤ s := by linarith
  have hgs : 1 ≤ K.growth s := hge1 s ⟨hsIn, hst.trans htv'⟩
  have hgs0 : 0 < K.growth s := by linarith
  have hws : 0.619 * K.growth s ≤ K.whatD s := hab.h1_inf s ⟨hs, hst.trans htv'⟩
  have hws0 : 0 < K.whatD s := by nlinarith
  have hmn : 0.619 * K.growth s ≤ min (K.growth s) (K.whatD s) := le_min (by nlinarith) hws
  have hmn0 : 0 < 0.619 * K.growth s := by positivity
  have hgt : 0 ≤ K.growth t := by linarith [hge1 t ⟨hsIn.trans hst, htv'⟩]
  have hwt : K.whatD t ≤ 0.32 / ψ0 * K.growth t := hab.h1_sup t ⟨hsIn.trans hst, htv'⟩
  have hcψ : (1 : ℝ) ≤ 0.32 / ψ0 := by rw [le_div_iff₀ hψ0]; linarith
  have hgt' : K.growth t ≤ 0.32 / ψ0 * K.growth t := by nlinarith
  have hcb := K.coop_bound tv htv hσ.le ha hb hac hbc s t hsIn hst htv' hgs0 hws0
  set C := Real.sqrt 2 * (0.32 / ψ0) / (0.619 * K.growth s) * K.growth t with hC
  have hC0 : 0 ≤ C := by positivity
  have hop : ‖K.Rh t s‖ ≤ C := by
    apply ContinuousLinearMap.opNorm_le_bound _ hC0
    intro Y
    obtain ⟨c0, c1⟩ := hcb Y
    have hsNY : supNorm2 Y ≤ ‖Y‖ := (supNorm2_le_norm_le_sqrt_two_mul Y).1
    have hq : supNorm2 Y / min (K.growth s) (K.whatD s) ≤ ‖Y‖ / (0.619 * K.growth s) :=
      div_le_div₀ (norm_nonneg _) hsNY hmn0 hmn
    have hq0 : 0 ≤ ‖Y‖ / (0.619 * K.growth s) := by positivity
    have b0 : |K.Rh t s Y 0| ≤ ‖Y‖ / (0.619 * K.growth s) * (0.32 / ψ0 * K.growth t) :=
      c0.trans (mul_le_mul hq hgt' hgt hq0)
    have b1 : |K.Rh t s Y 1| ≤ ‖Y‖ / (0.619 * K.growth s) * (0.32 / ψ0 * K.growth t) :=
      c1.trans (mul_le_mul hq hwt (hW0 t ⟨hsIn.trans hst, htv'⟩) hq0)
    have hsup : supNorm2 (K.Rh t s Y) ≤ ‖Y‖ / (0.619 * K.growth s) * (0.32 / ψ0 * K.growth t) :=
      max_le b0 b1
    calc ‖K.Rh t s Y‖ ≤ Real.sqrt 2 *
          supNorm2 (K.Rh t s Y) := (supNorm2_le_norm_le_sqrt_two_mul _).2
      _ ≤ Real.sqrt 2 * (‖Y‖ / (0.619 * K.growth s) * (0.32 / ψ0 * K.growth t)) := by gcongr
      _ = C * ‖Y‖ := by rw [hC]; ring
  calc ‖K.Rh t s‖ * K.growth s ≤ C * K.growth s := mul_le_mul_of_nonneg_right hop hgs0.le
    _ = Real.sqrt 2 * (0.32 / 0.619) / ψ0 * K.growth t := by rw [hC]; field_simp

/-- During burn-in the propagator has norm at most `exp 3`. -/
theorem burnin (K : AmpKin) (ψ0 ρnext tv T th : ℝ) (hab : HabK K ψ0 ρnext tv T th) :
    ∀ s t : ℝ, K.tIn ≤ s → s ≤ t → t ≤ K.tIn + 2 / K.σ → t ≤ K.τ →
      ‖K.Rh t s‖ ≤ Real.exp 3 := by
  intro s t hs hst ht2 htτ
  have hσ := hab.sigma_pos
  have hsI : s ∈ Icc K.tIn K.τ := ⟨hs, hst.trans htτ⟩
  have hsub : Icc K.tIn t ⊆ Icc K.tIn K.τ := Icc_subset_Icc le_rfl htτ
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos 3).le
  intro y
  set Y : ℝ → R2 := fun τ ↦ K.Rh τ s y with hY
  have hYd : ∀ τ ∈ Icc K.tIn t, HasDerivWithinAt Y
      ((fun τ ↦ K.σ • ampGen (K.a τ) (K.b τ)) τ (Y τ)) (Icc K.tIn t) τ := by
    intro τ hτ
    have h := K.prop.eqn s hsI τ (hsub hτ)
    exact ((ContinuousLinearMap.apply ℝ R2 y).hasFDerivAt.comp_hasDerivWithinAt τ h).mono hsub
  have hAm : ∀ τ ∈ Icc K.tIn t, ‖(fun τ ↦ K.σ • ampGen (K.a τ) (K.b τ)) τ‖ ≤
      (fun _ ↦ K.σ * (3 / 2)) τ := by
    intro τ hτ
    have hτ' : τ ∈ Icc K.tIn (K.tIn + 2 / K.σ) := ⟨hτ.1, hτ.2.trans ht2⟩
    obtain ⟨ha, hb⟩ := hab.h1' τ hτ'
    have ha0 := (hab.a_pos τ (hsub hτ)).le
    change ‖K.σ • ampGen (K.a τ) (K.b τ)‖ ≤ K.σ * (3 / 2)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ, ampGen_opNorm]
    gcongr
    exact max_le (by rwa [abs_of_nonneg ha0]) hb
  have hg := linProp_gronwall (fun τ ↦ K.σ • ampGen (K.a τ) (K.b τ)) K.tIn t Y hYd
    (fun _ ↦ K.σ * (3 / 2)) continuousOn_const hAm s ⟨hs, hst⟩ t ⟨hs.trans hst, le_rfl⟩ hst
  have hYs : Y s = y := by simp only [hY]; rw [K.prop.init s hsI]; rfl
  rw [intervalIntegral.integral_const, smul_eq_mul, hYs] at hg
  have h3 : (t - s) * (K.σ * (3 / 2)) ≤ 3 := by
    have h1 : t - s ≤ 2 / K.σ := by linarith
    calc (t - s) * (K.σ * (3 / 2)) ≤ 2 / K.σ * (K.σ * (3 / 2)) := by gcongr
      _ = 3 := by field_simp
  calc ‖K.Rh t s y‖ = ‖Y t‖ := rfl
    _ ≤ Real.exp ((t - s) * (K.σ * (3 / 2))) * ‖y‖ := hg
    _ ≤ Real.exp 3 * ‖y‖ := by gcongr

/-- On `[tv, T]` the propagator has norm at most `exp (1.3 * 1.60) / ψ0`. -/
private theorem overtilt (K : AmpKin) (ψ0 ρnext tv T th : ℝ) (hab : HabK K ψ0 ρnext tv T th) :
    ∀ v u : ℝ, tv ≤ v → v ≤ u → u ≤ T → ‖K.Rh u v‖ ≤ Real.exp (1.3 * 1.60) / ψ0 := by
  intro v u hv hvu huT
  obtain ⟨ht1, _, ht3, ht4⟩ := hab.times
  obtain ⟨hψ0, hψ1⟩ := hab.psi0_range
  have hσ := hab.sigma_pos
  have hvI : v ∈ Icc K.tIn K.τ := ⟨by linarith, by linarith⟩
  have hsub : Icc v u ⊆ Icc K.tIn K.τ := Icc_subset_Icc (by linarith) (by linarith)
  have hsubT : Icc v u ⊆ Icc tv T := Icc_subset_Icc hv huT
  have hC0 : 0 ≤ Real.exp (1.3 * 1.60) / ψ0 := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hC0
  intro y
  set Y : ℝ → R2 := fun τ ↦ K.Rh τ v y with hY
  have hYd : ∀ τ ∈ Icc v u, HasDerivWithinAt Y
      ((K.σ • ampGen (K.a τ) (K.b τ)) (Y τ)) (Icc v u) τ := by
    intro τ hτ
    have h := K.prop.eqn v hvI τ (hsub hτ)
    exact ((ContinuousLinearMap.apply ℝ R2 y).hasFDerivAt.comp_hasDerivWithinAt τ h).mono hsub
  have hY0d : ∀ τ ∈ Icc v u,
      HasDerivWithinAt (fun τ ↦ Y τ 0) (K.σ * (K.a τ * Y τ 1)) (Icc v u) τ := by
    intro τ hτ
    have h := (EuclideanSpace.proj (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt τ (hYd τ hτ)
    have e1 : (EuclideanSpace.proj (0 : Fin 2)) ((K.σ • ampGen (K.a τ) (K.b τ)) (Y τ)) =
        K.σ * (K.a τ * Y τ 1) := by
      rw [smul_apply, EuclideanSpace.coe_proj]
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [(ampGen_opNorm_apply_aux (K.a τ) (K.b τ) (Y τ)).1]
    rw [e1] at h; exact h
  have hY1d : ∀ τ ∈ Icc v u,
      HasDerivWithinAt (fun τ ↦ Y τ 1) (K.σ * (K.b τ * Y τ 0)) (Icc v u) τ := by
    intro τ hτ
    have h := (EuclideanSpace.proj (1 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt τ (hYd τ hτ)
    have e1 : (EuclideanSpace.proj (1 : Fin 2)) ((K.σ • ampGen (K.a τ) (K.b τ)) (Y τ)) =
        K.σ * (K.b τ * Y τ 0) := by
      rw [smul_apply, EuclideanSpace.coe_proj]
      simp only [PiLp.smul_apply, smul_eq_mul]
      rw [(ampGen_opNorm_apply_aux (K.a τ) (K.b τ) (Y τ)).2]
    rw [e1] at h; exact h
  set Z : ℝ → R2 := fun τ ↦ (Y τ 0) • e 0 + (ψ0 * Y τ 1) • e 1 with hZ
  have hZc : ∀ τ, Z τ 0 = Y τ 0 ∧ Z τ 1 = ψ0 * Y τ 1 := fun τ ↦ by
    simp [hZ, e]
  set A' : ℝ → (R2 →L[ℝ] R2) := fun τ ↦ K.σ • ampGen (K.a τ / ψ0) (ψ0 * K.b τ) with hA'
  have hZd : ∀ τ ∈ Icc v u, HasDerivWithinAt Z (A' τ (Z τ)) (Icc v u) τ := by
    intro τ hτ
    have h := ((hY0d τ hτ).smul_const (e 0)).add (((hY1d τ hτ).const_mul ψ0).smul_const (e 1))
    have e1 : (K.σ * (K.a τ * Y τ 1)) • e 0 + (ψ0 * (K.σ * (K.b τ * Y τ 0))) • e 1 =
        A' τ (Z τ) := by
      obtain ⟨z0, z1⟩ := hZc τ
      have r0 : A' τ (Z τ) 0 = K.σ * (K.a τ / ψ0 * (ψ0 * Y τ 1)) := by
        simp only [hA', smul_apply, PiLp.smul_apply, smul_eq_mul,
          (ampGen_opNorm_apply_aux _ _ (Z τ)).1, z1]
      have r1 : A' τ (Z τ) 1 = K.σ * (ψ0 * K.b τ * Y τ 0) := by
        simp only [hA', smul_apply, PiLp.smul_apply, smul_eq_mul,
          (ampGen_opNorm_apply_aux _ _ (Z τ)).2, z0]
      refine PiLp.ext fun i ↦ ?_
      fin_cases i
      · rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl, r0]
        have hc : K.a τ / ψ0 * (ψ0 * Y τ 1) = K.a τ * Y τ 1 := by field_simp
        simp [e, hc]
      · rw [show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl, r1]
        simp [e]; ring
    rw [e1] at h; exact h
  have hAm : ∀ τ ∈ Icc v u, ‖A' τ‖ ≤ (fun _ ↦ K.σ * ψ0 * 1.3) τ := by
    intro τ hτ
    obtain ⟨ha, hb⟩ := hab.h2_size τ (hsubT hτ)
    have ha0 := (hab.a_pos τ (hsub hτ)).le
    change ‖K.σ • ampGen (K.a τ / ψ0) (ψ0 * K.b τ)‖ ≤ K.σ * ψ0 * 1.3
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ, ampGen_opNorm, mul_assoc]
    gcongr
    apply max_le
    · rw [abs_of_nonneg (by positivity), div_le_iff₀ hψ0]; nlinarith
    · rw [abs_mul, abs_of_pos hψ0]; nlinarith
  have hg := linProp_gronwall A' v u Z hZd (fun _ ↦ K.σ * ψ0 * 1.3) continuousOn_const hAm
    v ⟨le_rfl, hvu⟩ u ⟨hvu, le_rfl⟩ hvu
  rw [intervalIntegral.integral_const, smul_eq_mul] at hg
  have hexp : (u - v) * (K.σ * ψ0 * 1.3) ≤ 1.3 * 1.60 := by
    have h1 : K.σ * ψ0 * (u - v) ≤ 1.60 := by
      have := hab.h2_dur
      have h2 : K.σ * ψ0 * (u - v) ≤ K.σ * ψ0 * (T - tv) := by cas
      linarith
    nlinarith
  have hYv : Y v = y := by simp only [hY]; rw [K.prop.init v hvI]; rfl
  have hZv : ‖Z v‖ ≤ ‖y‖ := by
    rw [ampGen_opNorm_norm2_aux (Z v), ampGen_opNorm_norm2_aux y, (hZc v).1, (hZc v).2, hYv]
    apply Real.sqrt_le_sqrt
    have : ψ0 ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (y 1), mul_le_mul_of_nonneg_right this (sq_nonneg (y 1))]
  have hYu : ‖Y u‖ ≤ ‖Z u‖ / ψ0 := by
    rw [le_div_iff₀ hψ0, ampGen_opNorm_norm2_aux (Z u), ampGen_opNorm_norm2_aux (Y u),
        (hZc u).1, (hZc u).2]
    rw [Real.le_sqrt (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    have : ψ0 ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (Y u 0), mul_le_mul_of_nonneg_right this (sq_nonneg (Y u 0))]
  calc ‖K.Rh u v y‖ = ‖Y u‖ := rfl
    _ ≤ ‖Z u‖ / ψ0 := hYu
    _ ≤ Real.exp ((u - v) * (K.σ * ψ0 * 1.3)) * ‖Z v‖ / ψ0 := by gcongr
    _ ≤ Real.exp (1.3 * 1.60) * ‖y‖ / ψ0 := by gcongr
    _ = Real.exp (1.3 * 1.60) / ψ0 * ‖y‖ := by ring

/-- On `[T, th]` the propagator is a shear and the growth is frozen. -/
theorem hold (K : AmpKin) (ψ0 ρnext tv T th δ : ℝ) (hab : HabK K ψ0 ρnext tv T th)
    (hsel : HabDipK K tv T δ) :
    ∀ s t : ℝ, T ≤ s → s ≤ t → t ≤ th →
      (∀ Y : R2, K.Rh t s Y = Y + ((K.σ * ∫ τ in s..t, K.a τ) * Y 1) • e 0) ∧
      ‖K.Rh t s‖ ≤ 1 + 0.107 * ψ0 ^ 2 ∧
      K.whatD t = 0 ∧ K.growth t = K.growth T := by
  obtain ⟨ht1, ht2, ht3, ht4⟩ := hab.times
  obtain ⟨hψ0, _⟩ := hab.psi0_range
  have hσ := hab.sigma_pos
  set A : ℝ → (R2 →L[ℝ] R2) := fun t ↦ K.σ • ampGen (K.a t) (K.b t) with hA
  have formula : ∀ s t : ℝ, T ≤ s → s ≤ t → t ≤ th → ∀ Y : R2,
      K.Rh t s Y = Y + ((K.σ * ∫ τ in s..t, K.a τ) * Y 1) • e 0 := by
    intro s t hs hst hth Y
    have hsI : s ∈ Icc K.tIn K.τ := ⟨by linarith, by linarith⟩
    have hsub : Icc s th ⊆ Icc K.tIn K.τ := Icc_subset_Icc (by linarith) ht4
    have hac : ContinuousOn K.a (Icc s th) := hab.cont.1.mono hsub
    have hbc : ContinuousOn K.b (Icc s th) := hab.cont.2.mono hsub
    have hAc : ContinuousOn A (Icc s th) := continuousOn_smul_ampGen K.σ hac hbc
    set Ψ : ℝ → R2 := fun u ↦ Y + ((K.σ * ∫ x in s..u, K.a x) * Y 1) • e 0 with hΨ
    set D : ℝ → R2 := fun u ↦ K.Rh u s Y - Ψ u with hD
    have hprim := linProp_gronwall_prim_aux hac (s := s) ⟨le_rfl, hst.trans hth⟩
    have hDd : ∀ τ ∈ Icc s th, HasDerivWithinAt D (A τ (D τ)) (Icc s th) τ := by
      intro τ hτ
      have hW : HasDerivWithinAt (fun u ↦ K.Rh u s Y) (A τ (K.Rh τ s Y)) (Icc s th) τ :=
        ((ContinuousLinearMap.apply ℝ R2 Y).hasFDerivAt.comp_hasDerivWithinAt τ
          (K.prop.eqn s hsI τ (hsub hτ))).mono hsub
      have hΨd : HasDerivWithinAt Ψ (((K.σ * K.a τ) * Y 1) • e 0) (Icc s th) τ := by
        have h1 := (((hprim τ hτ).const_mul (K.σ)).mul_const (Y 1)).smul_const (e 0)
        exact h1.const_add Y
      have hb0 : K.b τ = 0 := hab.h3_b τ ⟨hs.trans hτ.1, hτ.2⟩
      have hAΨ : A τ (Ψ τ) = ((K.σ * K.a τ) * Y 1) • e 0 := by
        refine PiLp.ext fun i ↦ ?_
        have hΨ1 : Ψ τ 1 = Y 1 := by simp [hΨ, e]
        simp only [hA, smul_apply, PiLp.smul_apply, smul_eq_mul]
        fin_cases i
        · rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl,
              (ampGen_opNorm_apply_aux _ _ (Ψ τ)).1, hΨ1]
          simp [e]; ring
        · rw [show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl,
              (ampGen_opNorm_apply_aux _ _ (Ψ τ)).2, hb0]
          simp [e]
      have := hW.sub hΨd
      rw [← hAΨ, ← map_sub] at this
      exact this
    have hg := linProp_gronwall A s th D hDd (fun τ ↦ ‖A τ‖)
      (continuous_norm.comp_continuousOn hAc) (fun _ _ ↦ le_rfl) s ⟨le_rfl, hst.trans hth⟩
        t ⟨hst, hth⟩ hst
    have hDs : D s = 0 := by
      simp only [hD, hΨ]
      rw [K.prop.init s hsI, intervalIntegral.integral_same]
      simp
    rw [hDs, norm_zero, mul_zero] at hg
    have hDt : D t = 0 := norm_le_zero_iff.1 hg
    simp only [hD] at hDt
    exact sub_eq_zero.1 hDt
  intro s t hs hst hth
  refine ⟨formula s t hs hst hth, ?_, ?_, ?_⟩
  · set c := K.σ * ∫ τ in s..t, K.a τ
    have hapos : ∀ x ∈ Icc T th, 0 ≤ K.a x :=
      fun x hx ↦ (hab.a_pos x ⟨by linarith [hx.1], hx.2.trans ht4⟩).le
    have hint_le : ∫ τ in s..t, K.a τ ≤ ∫ τ in T..th, K.a τ := by
      apply intervalIntegral.integral_mono_interval hs hst hth
      · exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ hapos x ⟨hx.1.le, hx.2⟩
      · exact (hab.cont.1.mono (uIcc_subset_Icc ⟨by linarith, by linarith⟩
            ⟨by linarith, by linarith⟩)).intervalIntegrable
    have hint0 : 0 ≤ ∫ τ in s..t, K.a τ :=
      intervalIntegral.integral_nonneg hst fun x hx ↦ hapos x ⟨hs.trans hx.1, hx.2.trans hth⟩
    have hc0 : 0 ≤ c := by positivity
    have hc1 : c ≤ 0.107 * ψ0 ^ 2 := by
      calc c ≤ K.σ * ∫ τ in T..th, K.a τ := mul_le_mul_of_nonneg_left hint_le hσ.le
        _ ≤ 0.107 * ψ0 ^ 2 := hab.h3_a
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro Y
    rw [formula s t hs hst hth Y]
    have hY1 : |Y 1| ≤ ‖Y‖ := (le_max_right _ _).trans (supNorm2_le_norm_le_sqrt_two_mul Y).1
    have he0 : ‖(e 0 : R2)‖ = 1 := by simp [e]
    calc ‖Y + (c * Y 1) • e 0‖ ≤ ‖Y‖ + ‖(c * Y 1) • e 0‖ := norm_add_le _ _
      _ = ‖Y‖ + |c| * |Y 1| := by rw [norm_smul, he0, mul_one, Real.norm_eq_abs, abs_mul]
      _ ≤ ‖Y‖ + c * ‖Y‖ := by rw [abs_of_nonneg hc0]; gcongr
      _ = (1 + c) * ‖Y‖ := by ring
      _ ≤ (1 + 0.107 * ψ0 ^ 2) * ‖Y‖ := by gcongr
  · have hcoc := linPropagator_cocycle _ K.tIn K.τ
        (continuousOn_smul_ampGen K.σ hab.cont.1 hab.cont.2) K.Rh
      K.prop K.tIn ⟨le_rfl, by linarith⟩ T ⟨by linarith, by linarith⟩ t ⟨by linarith, by linarith⟩
    have hYd : K.Rh t K.tIn (e 0) = K.Rh t T (K.Rh T K.tIn (e 0)) := by grind
    have hpark : K.Rh T K.tIn (e 0) 1 = 0 := by rw [(K.design T).2]; exact hsel.parks
    rw [← (K.design t).2]
    rw [hYd, formula T t le_rfl (hs.trans hst) hth, hpark, mul_zero, zero_smul, add_zero]
    exact hpark
  · have hcoc := linPropagator_cocycle _ K.tIn K.τ
        (continuousOn_smul_ampGen K.σ hab.cont.1 hab.cont.2) K.Rh
      K.prop K.tIn ⟨le_rfl, by linarith⟩ T ⟨by linarith, by linarith⟩ t ⟨by linarith, by linarith⟩
    have hYd : K.Rh t K.tIn (e 0) = K.Rh t T (K.Rh T K.tIn (e 0)) := by grind
    have hpark : K.Rh T K.tIn (e 0) 1 = 0 := by rw [(K.design T).2]; exact hsel.parks
    rw [← (K.design t).1, ← (K.design T).1]
    rw [hYd, formula T t le_rfl (hs.trans hst) hth, hpark, mul_zero, zero_smul, add_zero]

/-- The growth and `whatD` are continuous. -/
theorem later_cont (K : AmpKin) :
    ContinuousOn K.growth (Icc K.tIn K.τ) ∧ ContinuousOn K.whatD (Icc K.tIn K.τ) := by
  have hc : ContinuousOn (fun τ ↦ K.Rh τ K.tIn (e 0)) (Icc K.tIn K.τ) := by
    intro τ hτ
    have hsI : K.tIn ∈ Icc K.tIn K.τ := ⟨le_rfl, hτ.1.trans hτ.2⟩
    exact ((ContinuousLinearMap.apply ℝ R2 (e 0)).hasFDerivAt.comp_hasDerivWithinAt τ
      (K.prop.eqn K.tIn hsI τ hτ)).continuousWithinAt
  have e0 : K.growth = fun τ ↦ K.Rh τ K.tIn (e 0) 0 := by
    funext τ; exact ((K.design τ).1).symm
  have e1 : K.whatD = fun τ ↦ K.Rh τ K.tIn (e 0) 1 := by
    funext τ; exact ((K.design τ).2).symm
  constructor
  · rw [e0]; exact (EuclideanSpace.proj (0 : Fin 2)).continuous.comp_continuousOn hc
  · rw [e1]; exact (EuclideanSpace.proj (1 : Fin 2)).continuous.comp_continuousOn hc

/-- After `th` the propagator has norm at most 2 and the growth changes by at most a factor 2. -/
private theorem later (K : AmpKin) (ψ0 ρnext tv T th : ℝ) (hab : HabK K ψ0 ρnext tv T th) :
    ∀ s t : ℝ, th ≤ s → s ≤ t → t ≤ K.τ →
      ‖K.Rh t s‖ ≤ 2 ∧ K.growth s ≤ 2 * K.growth t ∧ K.growth t ≤ 2 * K.growth s := by
  intro s t hs hst htτ
  obtain ⟨ht1, ht2, ht3, _⟩ := hab.times
  obtain ⟨hψ0, hψ1⟩ := hab.psi0_range
  have hσ := hab.sigma_pos
  have hρ : (1 : ℝ) ≤ ρnext := by linarith [hab.rho_ge]
  have hρ' : ρnext ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hρ (by norm_num)
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hsI : s ∈ Icc K.tIn K.τ := ⟨by linarith, by linarith⟩
  have hsub : Icc s t ⊆ Icc K.tIn K.τ := Icc_subset_Icc (by linarith) htτ
  have hac : ContinuousOn K.a (Icc s t) := hab.cont.1.mono hsub
  have hbc : ContinuousOn K.b (Icc s t) := hab.cont.2.mono hsub
  have hapos : ∀ x ∈ Icc K.tIn K.τ, 0 ≤ K.a x := fun x hx ↦ (hab.a_pos x hx).le
  set A : ℝ → (R2 →L[ℝ] R2) := fun τ ↦ K.σ • ampGen (K.a τ) (K.b τ)
  have hai : IntervalIntegrable K.a volume s t :=
    (hab.cont.1.mono (uIcc_subset_Icc hsI ⟨by linarith, htτ⟩)).intervalIntegrable
  have hbi : IntervalIntegrable (fun τ ↦ |K.b τ|) volume s t :=
    ((continuous_abs.comp_continuousOn hab.cont.2).mono
      (uIcc_subset_Icc hsI ⟨by linarith, htτ⟩)).intervalIntegrable
  have hint_a : ∫ τ in s..t, K.a τ ≤ ∫ τ in T..K.τ, K.a τ := by
    apply intervalIntegral.integral_mono_interval (by linarith) hst htτ
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ hapos x ⟨by linarith [hx.1], hx.2⟩
    · exact (hab.cont.1.mono (uIcc_subset_Icc ⟨by linarith, by linarith⟩
          ⟨by linarith, le_rfl⟩)).intervalIntegrable
  have hint_b : ∫ τ in s..t, |K.b τ| ≤ ∫ τ in th..K.τ, |K.b τ| := by
    apply intervalIntegral.integral_mono_interval hs hst htτ
    · exact (ae_restrict_mem measurableSet_Ioc).mono fun x _ ↦ abs_nonneg _
    · exact ((continuous_abs.comp_continuousOn hab.cont.2).mono
        (uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩)).intervalIntegrable
  have hnorm : ‖K.Rh t s‖ ≤ 2 := by
    set m : ℝ → ℝ := fun τ ↦ K.σ * (K.a τ + |K.b τ|) with hm
    have hmc : ContinuousOn m (Icc s t) :=
      continuousOn_const.mul (hac.add (continuous_abs.comp_continuousOn hbc))
    have hAm : ∀ τ ∈ Icc s t, ‖A τ‖ ≤ m τ := by
      intro τ hτ
      have ha0 := hapos τ (hsub hτ)
      change ‖K.σ • ampGen (K.a τ) (K.b τ)‖ ≤ K.σ * (K.a τ + |K.b τ|)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hσ, ampGen_opNorm]
      gcongr
      exact max_le (by rw [abs_of_nonneg ha0]; linarith [abs_nonneg (K.b τ)]) (by linarith)
    have hexp : Real.exp (∫ τ in s..t, m τ) ≤ 2 := by
      have e1 : ∫ τ in s..t, m τ = K.σ * (∫ τ in s..t, K.a τ) + K.σ * (∫ τ in s..t, |K.b τ|) := by
        simp only [hm]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hai hbi, mul_add]
      have h1 : ∫ τ in s..t, m τ ≤ Real.log 2 / 2 := by
        rw [e1]
        have ha' : K.σ * (∫ τ in s..t, K.a τ) ≤ K.σ * (∫ τ in T..K.τ, K.a τ) :=
          mul_le_mul_of_nonneg_left hint_a hσ.le
        have hb' : K.σ * (∫ τ in s..t, |K.b τ|) ≤ K.σ * (∫ τ in th..K.τ, |K.b τ|) :=
          mul_le_mul_of_nonneg_left hint_b hσ.le
        have h4a := hab.h4_a
        have h4b := hab.h4_b
        linarith [hab.smallness]
      calc Real.exp (∫ τ in s..t, m τ) ≤ Real.exp (Real.log 2) := by
            apply Real.exp_le_exp.2; linarith
        _ = 2 := Real.exp_log (by norm_num)
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro y
    set Y : ℝ → R2 := fun τ ↦ K.Rh τ s y with hY
    have hYd : ∀ τ ∈ Icc s t, HasDerivWithinAt Y (A τ (Y τ)) (Icc s t) τ := by
      intro τ hτ
      exact ((ContinuousLinearMap.apply ℝ R2 y).hasFDerivAt.comp_hasDerivWithinAt τ
        (K.prop.eqn s hsI τ (hsub hτ))).mono hsub
    have hg := linProp_gronwall A s t Y hYd m hmc hAm s ⟨le_rfl, hst⟩ t ⟨hst, le_rfl⟩ hst
    have hYs : Y s = y := by simp only [hY]; rw [K.prop.init s hsI]; rfl
    rw [hYs] at hg
    calc ‖K.Rh t s y‖ = ‖Y t‖ := rfl
      _ ≤ Real.exp (∫ τ in s..t, m τ) * ‖y‖ := hg
      _ ≤ 2 * ‖y‖ := by gcongr
  obtain ⟨hgc, hwc⟩ := K.later_cont
  have hgpos : ∀ τ ∈ Icc K.tIn K.τ, 0 < K.growth τ := hab.growth_pos
  have hgd := K.growth_deriv
  set g0 : ℝ → ℝ := fun τ ↦ K.a τ * (|K.whatD τ| / |K.growth τ|) with hg0
  have hg0c : ContinuousOn g0 (Icc K.tIn K.τ) := by
    apply hab.cont.1.mul
    apply (continuous_abs.comp_continuousOn hwc).div (continuous_abs.comp_continuousOn hgc)
    intro x hx; exact (abs_pos.2 (hgpos x hx).ne').ne'
  have hg0nn : ∀ τ ∈ Icc K.tIn K.τ, 0 ≤ g0 τ := fun τ hτ ↦ by
    simp only [hg0]; exact mul_nonneg (hapos τ hτ) (by positivity)
  have hprim := linProp_gronwall_prim_aux (hg0c.mono hsub) (s := s) ⟨le_rfl, hst⟩
  set L : ℝ → ℝ := fun τ ↦ Real.log (K.growth τ)
  have hLd : ∀ τ ∈ Icc s t, HasDerivWithinAt L
      (K.σ * (K.a τ * K.whatD τ) / K.growth τ) (Icc s t) τ := fun τ hτ ↦
    ((hgd τ (hsub hτ)).log (hgpos τ (hsub hτ)).ne').mono hsub
  have hLle : ∀ τ ∈ Icc s t, |K.σ * (K.a τ * K.whatD τ) / K.growth τ| ≤ K.σ * g0 τ := by
    intro τ hτ
    have hg := hgpos τ (hsub hτ)
    simp only [hg0]
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hσ, abs_of_nonneg (hapos τ (hsub hτ)), abs_of_pos hg]
    apply le_of_eq; field_simp
  have hint_g : K.σ * ∫ τ in s..t, g0 τ ≤ Real.log 2 := by
    have h1 : ∫ τ in s..t, g0 τ ≤ ∫ τ in th..K.τ, g0 τ := by
      apply intervalIntegral.integral_mono_interval hs hst htτ
      · exact (ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ hg0nn x ⟨by linarith [hx.1], hx.2⟩
      · exact (hg0c.mono (uIcc_subset_Icc ⟨by linarith, by linarith⟩
            ⟨by linarith, le_rfl⟩)).intervalIntegrable
    calc K.σ * ∫ τ in s..t, g0 τ ≤ K.σ * ∫ τ in th..K.τ, g0 τ := by gcongr
      _ ≤ 0.08 * ψ0 * ρnext ^ (-(1 / 2 : ℝ)) := hab.h4_feed
      _ ≤ 0.08 * 0.01 * 1 := by gcongr
      _ ≤ Real.log 2 := by linarith
  have hPQ : L t - L s ≤ K.σ * ∫ τ in s..t, g0 τ ∧ L s - L t ≤ K.σ * ∫ τ in s..t, g0 τ := by
    set P : ℝ → ℝ := fun u ↦ K.σ * (∫ x in s..u, g0 x) - (L u - L s) with hP
    set Q : ℝ → ℝ := fun u ↦ K.σ * (∫ x in s..u, g0 x) + (L u - L s) with hQ
    have hPd : ∀ τ ∈ Icc s t, HasDerivWithinAt P
        (K.σ * g0 τ - K.σ * (K.a τ * K.whatD τ) / K.growth τ) (Icc s t) τ := fun τ hτ ↦
      ((hprim τ hτ).const_mul _).sub ((hLd τ hτ).sub_const _)
    have hQd : ∀ τ ∈ Icc s t, HasDerivWithinAt Q
        (K.σ * g0 τ + K.σ * (K.a τ * K.whatD τ) / K.growth τ) (Icc s t) τ := fun τ hτ ↦
      ((hprim τ hτ).const_mul _).add ((hLd τ hτ).sub_const _)
    have hPm : MonotoneOn P (Icc s t) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s t)
        (fun τ hτ ↦ (hPd τ hτ).continuousWithinAt)
      · rw [interior_Icc]; exact fun τ hτ ↦ (hPd τ ⟨hτ.1.le, hτ.2.le⟩).mono Ioo_subset_Icc_self
      · rw [interior_Icc]; intro τ hτ
        have := hLle τ ⟨hτ.1.le, hτ.2.le⟩
        linarith [le_abs_self (K.σ * (K.a τ * K.whatD τ) / K.growth τ)]
    have hQm : MonotoneOn Q (Icc s t) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s t)
        (fun τ hτ ↦ (hQd τ hτ).continuousWithinAt)
      · rw [interior_Icc]; exact fun τ hτ ↦ (hQd τ ⟨hτ.1.le, hτ.2.le⟩).mono Ioo_subset_Icc_self
      · rw [interior_Icc]; intro τ hτ
        have := hLle τ ⟨hτ.1.le, hτ.2.le⟩
        linarith [neg_abs_le (K.σ * (K.a τ * K.whatD τ) / K.growth τ)]
    have hP0 : P s = 0 := by simp [hP]
    have hQ0 : Q s = 0 := by simp [hQ]
    have h1 := hPm ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
    have h2 := hQm ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
    rw [hP0] at h1; rw [hQ0] at h2
    simp only [hP, hQ] at h1 h2
    constructor <;> linarith
  have hgs := hgpos s hsI
  have hgt := hgpos t ⟨by linarith, htτ⟩
  have hLs : Real.exp (L s) = K.growth s := Real.exp_log hgs
  have hLt : Real.exp (L t) = K.growth t := Real.exp_log hgt
  refine ⟨hnorm, ?_, ?_⟩
  · have : L s ≤ L t + Real.log 2 := by linarith [hPQ.2, hint_g]
    calc K.growth s = Real.exp (L s) := hLs.symm
      _ ≤ Real.exp (L t + Real.log 2) := Real.exp_le_exp.2 this
      _ = 2 * K.growth t := by rw [Real.exp_add, hLt, Real.exp_log (by norm_num)]; ring
  · have : L t ≤ L s + Real.log 2 := by linarith [hPQ.1, hint_g]
    calc K.growth t = Real.exp (L t) := hLt.symm
      _ ≤ Real.exp (L s + Real.log 2) := Real.exp_le_exp.2 this
      _ = 2 * K.growth s := by rw [Real.exp_add, hLs, Real.exp_log (by norm_num)]; ring

end AmpKin

/-- The amplitude data `AmpKin` of the kinematics of a layer: rate `σ = B.sigma κ`, coefficients
`R.a`, `R.b`, propagator `R.Rhat`. -/
abbrev RecipeKin.ampKin {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B) : AmpKin :=
  ⟨B.tIn, B.τ, B.sigma κ, R.a, R.b, R.growth, R.whatD, R.Rhat, R.prop, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The stage hypothesis `Hab` of a layer gives `HabK` for its `AmpKin`. -/
theorem Hab.toK {κ : ℝ} {M : ℕ} {B : Background} {R : RecipeKin κ M B} {ψ0 ρnext tv T th : ℝ}
    (h : Hab R ψ0 ρnext tv T th) : HabK R.ampKin ψ0 ρnext tv T th :=
  ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10, h.11, h.12, h.13, h.14, h.15, h.16,
    h.17, h.18, h.19,
    h.20, h.21, h.22, h.23, h.24⟩

/-- The selection `HabSel` (monotone growth on `[tv, T]` and landing at `T`) gives `HabDipK` with no
dip, `δ = 0`. -/
theorem HabSel.toK {κ : ℝ} {M : ℕ} {B : Background} {R : RecipeKin κ M B} {tv T : ℝ}
    (h : HabSel R tv T) :
    HabDipK R.ampKin tv T 0 :=
  ⟨⟨le_rfl, by norm_num⟩, fun s t hs hst htT ↦ by
    rw [sub_zero, one_mul]; exact h.mono ⟨hs, hst.trans htT⟩ ⟨hs.trans hst, htT⟩ hst, h.parks⟩

/-- Lemma 4.4(a) for a layer: up to `tv` and after burn-in,
`‖R̂(t, s)‖ growth(s) ≤ √2 (0.32/0.619)/ψ₀ growth(t)`, the growth is monotone on `[tIn, tv]`, and
`growth ≥ 1`, `whatD ≥ 0` there. -/
theorem propagator_growth_le_before_tv {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B)
    (ψ0 ρnext tv T th : ℝ)
    (hab : Hab R ψ0 ρnext tv T th) :
    (∀ s t : ℝ, B.tIn + 2 / B.sigma κ ≤ s → s ≤ t → t ≤ tv →
        ‖R.Rhat t s‖ * R.growth s ≤ Real.sqrt 2 * (0.32 / 0.619) / ψ0 * R.growth t) ∧
      MonotoneOn R.growth (Icc B.tIn tv) ∧
      (∀ t ∈ Icc B.tIn tv, 1 ≤ R.growth t ∧ 0 ≤ R.whatD t) :=
  R.ampKin.propagator_growth_le_before_tv ψ0 ρnext tv T th hab.toK

/-- During the burn-in `[tIn, tIn + 2/σ]` the amplitude propagator of a layer has norm at most
`e³`. -/
theorem norm_rhat_le_burnin {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B)
    (ψ0 ρnext tv T th : ℝ)
    (hab : Hab R ψ0 ρnext tv T th) :
    ∀ s t : ℝ, B.tIn ≤ s → s ≤ t → t ≤ B.tIn + 2 / B.sigma κ → t ≤ B.τ →
      ‖R.Rhat t s‖ ≤ Real.exp 3 :=
  R.ampKin.burnin ψ0 ρnext tv T th hab.toK

/-- The growth and `whatD` of a layer are continuous on the stage. -/
theorem continuousOn_growth_whatD {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B) :
    ContinuousOn R.growth (Icc B.tIn B.τ) ∧ ContinuousOn R.whatD (Icc B.tIn B.τ) :=
  R.ampKin.later_cont

/-- The generator `σ ampGen (a t) (b t)` of a layer is continuous on any interval where `a` and `b`
are. -/
theorem continuousOn_sigma_ampGen {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B) {t0 t1 : ℝ}
    (hac : ContinuousOn R.a (Icc t0 t1)) (hbc : ContinuousOn R.b (Icc t0 t1)) :
    ContinuousOn (fun t ↦ B.sigma κ • ampGen (R.a t) (R.b t)) (Icc t0 t1) :=
  continuousOn_smul_ampGen (B.sigma κ) hac hbc

/-- The constants of the four phases of Lemma 4.4 multiply to at most `30/ψ₀²` when `0 < ψ₀ ≤ 0.01`,
and the first two are at least 1. -/
private theorem propagator_growth_constants {ψ0 : ℝ} (hψ0 : 0 < ψ0) (hψ1 : ψ0 ≤ 0.01) :
    1 ≤ Real.sqrt 2 * (0.32 / 0.619) / ψ0 ∧ 1 ≤ Real.exp (1.3 * 1.60) / ψ0 ∧
    (2 * (1 + 0.107 * ψ0 ^ 2) * (Real.exp (1.3 * 1.60) / ψ0)) *
      ((Real.sqrt 2 * (0.32 / 0.619) / ψ0) * 2) ≤ 30 / ψ0 ^ 2 := by
  have hsqrt2' : (1 : ℝ) ≤ Real.sqrt 2 := by norm_num
  have hexp1 : (1 : ℝ) ≤ Real.exp (1.3 * 1.60) := Real.one_le_exp (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hψ0]; nlinarith
  · rw [le_div_iff₀ hψ0]; nlinarith
  · have e : (2 * (1 + 0.107 * ψ0 ^ 2) * (Real.exp (1.3 * 1.60) / ψ0)) *
        ((Real.sqrt 2 * (0.32 / 0.619) / ψ0) * 2) =
        (4 * (1 + 0.107 * ψ0 ^ 2) * (Real.sqrt 2 * (0.32 / 0.619)) * Real.exp (1.3 * 1.60)) /
          ψ0 ^ 2 := by
      ring
    rw [e]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc 4 * (1 + 0.107 * ψ0 ^ 2) * (Real.sqrt 2 * (0.32 / 0.619)) * Real.exp (1.3 * 1.60)
        ≤ 4 * 1.0001 * 0.7313 * 8.1 := by cega
      _ ≤ 30 := by norm_num

namespace AmpKin

/-- The propagator from a time to itself has norm at most 1. -/
private theorem norm_Rh_self_le (K : AmpKin) (c : ℝ)
    (hc : c ∈ Icc K.tIn K.τ) : ‖K.Rh c c‖ ≤ 1 := by
  rw [K.prop.init c hc]; exact ContinuousLinearMap.norm_id_le

/-- The overtilt factor of Lemma 4.4. -/
private theorem F2_aux (K : AmpKin) (ψ0 ρnext tv T th δ : ℝ)
    (hab : HabK K ψ0 ρnext tv T th) (hsel : HabDipK K tv T δ) {s t : ℝ} (hst : s ≤ t)
    (hc1m : min t (max s tv) ∈ Icc K.tIn K.τ) :
    ‖K.Rh (min t (max s T)) (min t (max s tv))‖ ≤ Real.exp (1.3 * 1.60) / ψ0 ∧
      (1 - δ) * K.growth (min t (max s tv)) ≤ K.growth (min t (max s T)) := by
  obtain ⟨_, ht2, _, _⟩ := hab.times
  obtain ⟨hψ0, hψ1⟩ := hab.psi0_range
  have hK2_1 := (propagator_growth_constants hψ0 hψ1).2.1
  have hc12 : min t (max s tv) ≤ min t (max s T) := min_le_min_left _ (max_le_max_left _ ht2.le)
  rcases eq_or_lt_of_le hc12 with heq | hlt
  · rw [← heq]
    refine ⟨(K.norm_Rh_self_le _ hc1m).trans hK2_1, ?_⟩
    have hg := hab.growth_pos _ hc1m
    nlinarith [hsel.delta_range.1]
  · have hmax : max s tv < t := by grind
    have hc1e : min t (max s tv) = max s tv := min_eq_right hmax.le
    have htv1 : tv ≤ min t (max s tv) := by rw [hc1e]; exact le_max_right _ _
    have hc2T : min t (max s T) ≤ T := by
      by_cases hsT : s ≤ T
      · rw [max_eq_right hsT]; exact min_le_right _ _
      · push Not at hsT
        exfalso
        have h1 : min t (max s tv) = s := by rw [hc1e, max_eq_left (by linarith)]
        have h2 : min t (max s T) = s := by rw [max_eq_left hsT.le, min_eq_right hst]
        linarith
    exact ⟨K.overtilt ψ0 ρnext tv T th hab _ _ htv1 hlt.le hc2T,
      hsel.dip _ _ htv1 hlt.le hc2T⟩

/-- The hold factor of Lemma 4.4. -/
private theorem F3_aux (K : AmpKin) (ψ0 ρnext tv T th δ : ℝ)
    (hab : HabK K ψ0 ρnext tv T th) (hsel : HabDipK K tv T δ) {s t : ℝ} (hst : s ≤ t)
    (hc2m : min t (max s T) ∈ Icc K.tIn K.τ) :
    ‖K.Rh (min t (max s th)) (min t (max s T))‖ ≤ 1 + 0.107 * ψ0 ^ 2 ∧
      K.growth (min t (max s th)) = K.growth (min t (max s T)) := by
  obtain ⟨_, _, ht3, _⟩ := hab.times
  have hc23 : min t (max s T) ≤ min t (max s th) := min_le_min_left _ (max_le_max_left _ ht3)
  rcases eq_or_lt_of_le hc23 with heq | hlt
  · rw [← heq]; exact ⟨(K.norm_Rh_self_le _ hc2m).trans (by nlinarith), rfl⟩
  · have hmax : max s T < t := by grind
    have hc2e : min t (max s T) = max s T := min_eq_right hmax.le
    have hT2 : T ≤ min t (max s T) := by rw [hc2e]; exact le_max_right _ _
    have hc3th : min t (max s th) ≤ th := by grind
    obtain ⟨-, hn, -, hg3⟩ := K.hold ψ0 ρnext tv T th δ hab hsel _ _ hT2 hlt.le hc3th
    obtain ⟨-, -, -, hg2⟩ :=
      K.hold ψ0 ρnext tv T th δ hab hsel _ _ hT2 le_rfl (hlt.le.trans hc3th)
    exact ⟨hn, hg3.trans hg2.symm⟩

/-- The late factor of Lemma 4.4. -/
private theorem F4_aux (K : AmpKin) (ψ0 ρnext tv T th : ℝ)
    (hab : HabK K ψ0 ρnext tv T th) {s t : ℝ} (htτ : t ≤ K.τ) (htm : t ∈ Icc K.tIn K.τ) :
    ‖K.Rh t (min t (max s th))‖ ≤ 2 ∧ K.growth (min t (max s th)) ≤ 2 * K.growth t := by
  have hc3t : min t (max s th) ≤ t := min_le_left _ _
  rcases eq_or_lt_of_le hc3t with heq | hlt
  · rw [heq]
    exact ⟨(K.norm_Rh_self_le t htm).trans (by norm_num), by linarith [hab.growth_pos t htm]⟩
  · have hmax : max s th < t := by grind
    have hc3e : min t (max s th) = max s th := min_eq_right hmax.le
    have hth3 : th ≤ min t (max s th) := by rw [hc3e]; exact le_max_right _ _
    obtain ⟨hn, hg, -⟩ := K.later ψ0 ρnext tv T th hab _ t hth3 hlt.le htτ
    exact ⟨hn, hg⟩

/-- Lemma 4.4 for an `AmpKin` whose growth may dip by a factor `1 - δ` on `[tv, T]`. -/
theorem propagator_growth_le (K : AmpKin)
    (ψ0 ρnext tv T th δ : ℝ) (hab : HabK K ψ0 ρnext tv T th) (hsel : HabDipK K tv T δ) :
    ∀ s t : ℝ, K.tIn + 2 / K.σ ≤ s → s ≤ t → t ≤ K.τ →
      ‖K.Rh t s‖ * K.growth s ≤ 30 / ψ0 ^ 2 * (1 - δ)⁻¹ * K.growth t ∧
      (1 - δ) * K.growth s ≤ 2 * K.growth t ∧ 0 < K.growth t := by
  intro s t hs hst htτ
  obtain ⟨_, ht2, ht3, _⟩ := hab.times
  obtain ⟨hψ0, hψ1⟩ := hab.psi0_range
  obtain ⟨_, hδ1⟩ := hsel.delta_range
  have hσ := hab.sigma_pos
  have h2σ : 0 < 2 / K.σ := by positivity
  have hsIn : K.tIn ≤ s := by linarith
  have hmem : ∀ c, s ≤ c → c ≤ t → c ∈ Icc K.tIn K.τ := fun c h1 h2 ↦ ⟨hsIn.trans h1, h2.trans htτ⟩
  obtain ⟨hA1, hAmono, -⟩ := K.propagator_growth_le_before_tv ψ0 ρnext tv T th hab
  have hgpos := hab.growth_pos
  obtain ⟨hK1_1, hK2_1, hconst⟩ := propagator_growth_constants hψ0 hψ1
  set K1 := Real.sqrt 2 * (0.32 / 0.619) / ψ0
  set K2 := Real.exp (1.3 * 1.60) / ψ0
  set c1 := min t (max s tv) with hc1
  set c2 := min t (max s T)
  set c3 := min t (max s th)
  have hsc1 : s ≤ c1 := le_min hst (le_max_left _ _)
  have hc1t : c1 ≤ t := min_le_left _ _
  have hc12 : c1 ≤ c2 := min_le_min_left _ (max_le_max_left _ ht2.le)
  have hc23 : c2 ≤ c3 := min_le_min_left _ (max_le_max_left _ ht3)
  have hc3t : c3 ≤ t := min_le_left _ _
  have mc1 := hmem c1 hsc1 hc1t
  have mc2 := hmem c2 (hsc1.trans hc12) (hc23.trans hc3t)
  have mc3 := hmem c3 ((hsc1.trans hc12).trans hc23) hc3t
  have ms := hmem s le_rfl hst
  have mt := hmem t hst le_rfl
  have hAc := continuousOn_smul_ampGen K.σ hab.cont.1 hab.cont.2
  have hcoc :=
    fun a (ha : a ∈ Icc K.tIn K.τ) b (hb : b ∈ Icc K.tIn K.τ) c (hc : c ∈ Icc K.tIn K.τ) ↦
    linPropagator_cocycle _ K.tIn K.τ hAc K.Rh K.prop a ha b hb c hc
  have hsplit : K.Rh t s =
      (K.Rh t c3).comp ((K.Rh c3 c2).comp ((K.Rh c2 c1).comp (K.Rh c1 s))) := by grind
  have hnorm : ‖K.Rh t s‖ ≤ ‖K.Rh t c3‖ * ‖K.Rh c3 c2‖ * ‖K.Rh c2 c1‖ * ‖K.Rh c1 s‖ := by
    rw [hsplit]
    calc _ ≤ ‖K.Rh t c3‖ * ‖(K.Rh c3 c2).comp ((K.Rh c2 c1).comp (K.Rh c1 s))‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖K.Rh t c3‖ * (‖K.Rh c3 c2‖ * (‖K.Rh c2 c1‖ * ‖K.Rh c1 s‖)) := by
          gcongr
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
      _ = _ := by ring
  have F1 : ‖K.Rh c1 s‖ * K.growth s ≤ K1 * K.growth c1 ∧ K.growth s ≤ K.growth c1 := by
    by_cases hsv : s ≤ tv
    · have hc1v : c1 ≤ tv := (min_le_right _ _).trans (max_le hsv le_rfl)
      exact ⟨hA1 s c1 hs hsc1 hc1v, hAmono ⟨hsIn, hsv⟩ ⟨hsIn.trans hsc1, hc1v⟩ hsc1⟩
    · push Not at hsv
      have hc1s : c1 = s := by rw [hc1, max_eq_left hsv.le, min_eq_right hst]
      rw [hc1s]
      refine ⟨?_, le_rfl⟩
      calc ‖K.Rh s s‖ * K.growth s ≤ 1 * K.growth s :=
            mul_le_mul_of_nonneg_right (K.norm_Rh_self_le s ms) (hgpos s ms).le
        _ ≤ K1 * K.growth s := mul_le_mul_of_nonneg_right hK1_1 (hgpos s ms).le
  obtain ⟨f1, g1⟩ := F1
  obtain ⟨f2, g2⟩ := K.F2_aux ψ0 ρnext tv T th δ hab hsel hst mc1
  obtain ⟨f3, g3⟩ := K.F3_aux ψ0 ρnext tv T th δ hab hsel hst mc2
  obtain ⟨f4, g4⟩ := K.F4_aux ψ0 ρnext tv T th hab (s := s) htτ mt
  have hgt := hgpos t mt
  have h1δ : 0 < 1 - δ := by linarith
  have hchain : (1 - δ) * K.growth c1 ≤ 2 * K.growth t := by linarith
  refine ⟨?_, ?_, hgt⟩
  · have hn2 : 0 ≤ ‖K.Rh c3 c2‖ := norm_nonneg _
    have hn3 : 0 ≤ ‖K.Rh c2 c1‖ := norm_nonneg _
    have hgs := (hgpos s ms).le
    have hc1le : K.growth c1 ≤ (1 - δ)⁻¹ * (2 * K.growth t) := by
      rw [le_inv_mul_iff₀ h1δ]; exact hchain
    calc ‖K.Rh t s‖ * K.growth s
        ≤ (‖K.Rh t c3‖ * ‖K.Rh c3 c2‖ * ‖K.Rh c2 c1‖ * ‖K.Rh c1 s‖) * K.growth s :=
          mul_le_mul_of_nonneg_right hnorm hgs
      _ = (‖K.Rh t c3‖ * ‖K.Rh c3 c2‖ * ‖K.Rh c2 c1‖) * (‖K.Rh c1 s‖ * K.growth s) := by ring
      _ ≤ (2 * (1 + 0.107 * ψ0 ^ 2) * K2) * (K1 * K.growth c1) := by
          apply mul_le_mul _ f1 (by positivity) (by positivity)
          exact mul_le_mul (mul_le_mul f4 f3 hn2 (by norm_num)) f2 hn3 (by positivity)
      _ ≤ (2 * (1 + 0.107 * ψ0 ^ 2) * K2) * (K1 * ((1 - δ)⁻¹ * (2 * K.growth t))) := by
          gcongr
      _ = (2 * (1 + 0.107 * ψ0 ^ 2) * K2) * (K1 * 2) * ((1 - δ)⁻¹ * K.growth t) := by ring
      _ ≤ 30 / ψ0 ^ 2 * ((1 - δ)⁻¹ * K.growth t) :=
          mul_le_mul_of_nonneg_right hconst (by positivity)
      _ = 30 / ψ0 ^ 2 * (1 - δ)⁻¹ * K.growth t := by ring
  · have : (1 - δ) * K.growth s ≤ (1 - δ) * K.growth c1 := mul_le_mul_of_nonneg_left g1 h1δ.le
    linarith

end AmpKin

/-- Lemma 4.4 for the kinematics of a layer. Under `Hab` and `HabSel`, for `tIn + 2/σ ≤ s ≤ t ≤ τ`,
the amplitude propagator satisfies `‖R̂(t, s)‖ growth(s) ≤ 30/ψ₀² growth(t)`, and
`growth(s) ≤ 2 growth(t)` with `growth(t) > 0`. A disturbance injected at time `s` therefore grows
at most `30/ψ₀²` times faster than the layer. -/
theorem propagator_growth_le {κ : ℝ} {M : ℕ} {B : Background} (R : RecipeKin κ M B)
    (ψ0 ρnext tv T th : ℝ)
    (hab : Hab R ψ0 ρnext tv T th) (hsel : HabSel R tv T) :
    ∀ s t : ℝ, B.tIn + 2 / B.sigma κ ≤ s → s ≤ t → t ≤ B.τ →
      ‖R.Rhat t s‖ * R.growth s ≤ 30 / ψ0 ^ 2 * R.growth t ∧
      R.growth s ≤ 2 * R.growth t ∧ 0 < R.growth t := by
  intro s t hs hst htτ
  simpa using R.ampKin.propagator_growth_le ψ0 ρnext tv T th 0 hab.toK hsel.toK s t hs hst htτ

end Layer
end BoussinesqBlowup
