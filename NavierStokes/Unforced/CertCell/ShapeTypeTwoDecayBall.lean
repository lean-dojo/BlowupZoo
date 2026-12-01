/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertCell.ShapeStatements

/-!
# Decay at infinity measured on unit balls: definitions and rules

A spline field has no second derivative at its knots, so we measure its decay on unit balls, with a
Lipschitz constant of the derivative in place of the second derivative.
`Breakdown.CertCell.GivenShape.Internal.FarBound` of order `a` says that for `‖y‖ ≥ R`, on the unit
ball about `y`, `‖f‖ ≤ M / ‖y‖^a`, `‖Df‖ ≤ M / ‖y‖^(a+1)` and `Df` has the Lipschitz constant
`M / ‖y‖^(a+2)`. Sums keep the order and bilinear products add the orders
(`Breakdown.CertCell.GivenShape.Internal.FarBound.bilin`). The decay modules of type two use these
rules, among them `NavierStokes.Unforced.CertCell.ShapeTypeTwoDecayKey`.

## Motivation

To prove that a key field decays with its first two derivatives, one has to follow decay
rates through sums, products and compositions. A spline field has no second derivative at its
knots, so the second derivative is replaced by the Lipschitz constant of the first on a unit
ball. This module defines that notion and proves its rules. It serves the shape step of the
cell layer (question `unforced`), namely the decay of the key fields of type two.

## The idea

`BallBound f y v d l` says that on the unit ball about `y` the function `f` is
differentiable, `‖f‖ ≤ v`, `‖Df‖ ≤ d`, and `Df` is Lipschitz with the constant `l`.
`FarBound f a` says that there are `M ≥ 0` and `R ≥ 2` such that for every `y` with
`‖y‖ ≥ R` the bound holds with `v = M / ‖y‖^a`, `d = M / ‖y‖^(a+1)` and `l = M / ‖y‖^(a+2)`.
On a unit ball about a point with `‖y‖ ≥ 2` the norm stays between `‖y‖ / 2` and `2 ‖y‖`, so
the rates can be compared at the centre. A sum has the sums of the three bounds. A bilinear
map `B` with `‖B u v‖ ≤ ‖u‖ ‖v‖`, applied to two functions, has the bounds of the product
rule: `v₁ v₂`, `v₁ d₂ + d₁ v₂`, and `2 d₁ d₂ + v₁ l₂ + l₁ v₂`. A composition `g ∘ Φ` has the bounds
of the chain rule when `g` is differentiable with a Lipschitz derivative on a set that
contains the values of `Φ`. For the decay classes this gives: sums keep the order, bilinear
products add the orders, constants have order zero.

## Main results

* **definition** `Breakdown.CertCell.GivenShape.Internal.BallBound`,
  `Breakdown.CertCell.GivenShape.Internal.FarBound`, `Breakdown.SlopeBoundOn` (in
  `NavierStokes.Unforced.Space.Coord`): the two notions above, and the Lipschitz bound `‖f z - f w‖
  ≤ K ‖z - w‖` on a set.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.BallBound.add`,
  `Breakdown.CertCell.GivenShape.Internal.BallBound.bilin`,
  `Breakdown.CertCell.GivenShape.Internal.BallBound.comp`,
  `Breakdown.CertCell.GivenShape.Internal.BallBound.pair`: the rules for sums, bilinear
  products, compositions and pairs of real functions.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.FarBound.add`,
  `Breakdown.CertCell.GivenShape.Internal.FarBound.neg`,
  `Breakdown.CertCell.GivenShape.Internal.FarBound.bilin`,
  `Breakdown.CertCell.GivenShape.Internal.farBound_const`: sums and negatives keep the order,
  a bilinear product of orders `a` and `b` has the order `a + b`, a constant has order zero.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.FarBound.congr`: a function that agrees
  with one of order `a` outside a ball has the order `a`.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.FarBound.bounds_one`: order one gives
  `‖f y‖ ≤ M / ‖y‖`, `‖Df y‖ ≤ M / ‖y‖²` and `‖D²f y‖ ≤ M / ‖y‖³` for `‖y‖ ≥ R`, with `R ≥ 2`.
* **general lemma** `Breakdown.CertCell.GivenShape.Internal.slopeOn_of_fderiv`: a bound `K` of the
  derivative on a unit ball gives the Lipschitz constant `K` there.

And 4 further lemmas: monotonicity and congruence of `BallBound`, the rule for negatives of
`BallBound`, and the two inequalities for norms on a unit ball.

## Relations

The module uses Mathlib, the definitions of `NavierStokes.Unforced.CertCell.ShapeStatements`, and
the rules for slope bounds of `NavierStokes.Unforced.Space.Coord` (`Breakdown.SlopeBoundOn.mono`,
`Breakdown.SlopeBoundOn.add`, `Breakdown.SlopeBoundOn.congr`, `Breakdown.SlopeBoundOn.bilin`). The
rules are used by the other decay
modules of type two (`NavierStokes.Unforced.CertCell.ShapeTypeTwoDecayRadial`,
`NavierStokes.Unforced.CertCell.ShapeTypeTwoDecayChart`,
`NavierStokes.Unforced.CertCell.ShapeTypeTwoDecayPhase`,
`NavierStokes.Unforced.CertCell.ShapeTypeTwoDecayKey`) and by
`NavierStokes.Unforced.CellReduction.InstFieldDecayOrder` and
`NavierStokes.Unforced.CellReduction.InstMovedDecay`. The module
`NavierStokes.Unforced.CertCell.ShapeTypeOneDecay` has a parallel notion `FarDecay` for the
keys of type one.

## What stays open

Nothing: the rules are proved in full generality as stated.
-/

@[expose] public section

open scoped ContDiff

noncomputable section

namespace Breakdown

namespace CertCell

namespace GivenShape

namespace Internal

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A bound `K` of the derivative on a unit ball gives the Lipschitz constant `K` there. -/
theorem slopeOn_of_fderiv {f : Space → E} {y : Space} {K : ℝ}
    (hd : ∀ z ∈ Metric.ball y 1, DifferentiableAt ℝ f z) (hb : ∀ z ∈ Metric.ball y 1, ‖fderiv ℝ f z‖ ≤ K) :
    SlopeBoundOn f K (Metric.ball y 1) := fun _ hz _ hw =>
  (convex_ball y 1).norm_image_sub_le_of_norm_fderiv_le hd hb hw hz

structure BallBound (f : Space → E) (y : Space) (v d l : ℝ) : Prop where
  diff : ∀ z ∈ Metric.ball y 1, DifferentiableAt ℝ f z
  val : ∀ z ∈ Metric.ball y 1, ‖f z‖ ≤ v
  der : ∀ z ∈ Metric.ball y 1, ‖fderiv ℝ f z‖ ≤ d
  slope : SlopeBoundOn (fderiv ℝ f) l (Metric.ball y 1)

theorem BallBound.mono {f : Space → E} {y : Space} {v d l v' d' l' : ℝ} (h : BallBound f y v d l)
    (hv : v ≤ v') (hd : d ≤ d') (hl : l ≤ l') : BallBound f y v' d' l' :=
  ⟨h.diff, fun z hz => (h.val z hz).trans hv, fun z hz => (h.der z hz).trans hd, h.slope.mono hl⟩

theorem BallBound.add {f g : Space → E} {y : Space} {v1 d1 l1 v2 d2 l2 : ℝ} (hf : BallBound f y v1 d1 l1)
    (hg : BallBound g y v2 d2 l2) : BallBound (fun z => f z + g z) y (v1 + v2) (d1 + d2) (l1 + l2) := by
  have hD : ∀ z ∈ Metric.ball y 1, fderiv ℝ (fun z => f z + g z) z = fderiv ℝ f z + fderiv ℝ g z :=
    fun z hz => fderiv_add (hf.diff z hz) (hg.diff z hz)
  refine ⟨fun z hz => (hf.diff z hz).add (hg.diff z hz), fun z hz => (norm_add_le _ _).trans
    (add_le_add (hf.val z hz) (hg.val z hz)), fun z hz => ?_, (hf.slope.add hg.slope).congr hD⟩
  rw [hD z hz]
  exact (norm_add_le _ _).trans (add_le_add (hf.der z hz) (hg.der z hz))

theorem BallBound.neg {f : Space → E} {y : Space} {v d l : ℝ} (hf : BallBound f y v d l) :
    BallBound (fun z => -f z) y v d l := by
  have hD : ∀ z, fderiv ℝ (fun z => -f z) z = -fderiv ℝ f z := fun z => fderiv_neg
  refine ⟨fun z hz => (hf.diff z hz).neg, fun z hz => by rw [norm_neg]; exact hf.val z hz,
    fun z hz => by rw [hD, norm_neg]; exact hf.der z hz, fun z hz w hw => ?_⟩
  rw [hD, hD, neg_sub_neg, norm_sub_rev]
  exact hf.slope z hz w hw

theorem BallBound.bilin (B : E →L[ℝ] F →L[ℝ] G) (hB : ∀ u v, ‖B u v‖ ≤ ‖u‖ * ‖v‖) {f : Space → E}
    {g : Space → F} {y : Space} {v1 d1 l1 v2 d2 l2 : ℝ} (hf : BallBound f y v1 d1 l1)
    (hg : BallBound g y v2 d2 l2) :
    BallBound (fun z => B (f z) (g z)) y (v1 * v2) (v1 * d2 + d1 * v2)
      (d1 * d2 + v1 * l2 + (l1 * v2 + d1 * d2)) := by
  have hBu : ∀ u, ‖B u‖ ≤ ‖u‖ := fun u =>
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun v => hB u v
  have hR : ∀ u (T : Space →L[ℝ] F), ‖B.precompR Space u T‖ ≤ ‖u‖ * ‖T‖ := by
    intro u T
    rw [ContinuousLinearMap.precompR_apply, ContinuousLinearMap.compL_apply]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (hBu u) (norm_nonneg _))
  have hL : ∀ (T : Space →L[ℝ] E) v, ‖B.precompL Space T v‖ ≤ ‖T‖ * ‖v‖ := by
    intro T v
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
    rw [ContinuousLinearMap.precompL_apply]
    calc ‖B (T h) v‖ ≤ ‖T h‖ * ‖v‖ := hB _ _
      _ ≤ (‖T‖ * ‖h‖) * ‖v‖ := mul_le_mul_of_nonneg_right (T.le_opNorm h) (norm_nonneg _)
      _ = ‖T‖ * ‖v‖ * ‖h‖ := by ring
  have hD : ∀ z ∈ Metric.ball y 1, fderiv ℝ (fun z => B (f z) (g z)) z =
      B.precompR Space (f z) (fderiv ℝ g z) + B.precompL Space (fderiv ℝ f z) (g z) :=
    fun z hz => B.fderiv_of_bilinear (hf.diff z hz) (hg.diff z hz)
  refine ⟨fun z hz => (B.hasFDerivAt_of_bilinear (hf.diff z hz).hasFDerivAt
      (hg.diff z hz).hasFDerivAt).differentiableAt, fun z hz => ?_, fun z hz => ?_, ?_⟩
  · exact (hB _ _).trans (mul_le_mul (hf.val z hz) (hg.val z hz) (norm_nonneg _)
      ((norm_nonneg _).trans (hf.val z hz)))
  · rw [hD z hz]
    refine (norm_add_le _ _).trans (add_le_add ((hR _ _).trans ?_) ((hL _ _).trans ?_))
    · exact mul_le_mul (hf.val z hz) (hg.der z hz) (norm_nonneg _) ((norm_nonneg _).trans (hf.val z hz))
    · exact mul_le_mul (hf.der z hz) (hg.val z hz) (norm_nonneg _) ((norm_nonneg _).trans (hf.der z hz))
  · have s1 := SlopeBoundOn.bilin (B.precompR Space) hR (slopeOn_of_fderiv hf.diff hf.der) hg.slope hf.val hg.der
    have s2 := SlopeBoundOn.bilin (B.precompL Space) hL hf.slope (slopeOn_of_fderiv hg.diff hg.der) hf.der hg.val
    exact (s1.add s2).congr hD

theorem BallBound.pair {f g : Space → ℝ} {y : Space} {v1 d1 l1 v2 d2 l2 : ℝ} (hf : BallBound f y v1 d1 l1)
    (hg : BallBound g y v2 d2 l2) : BallBound (fun z => (f z, g z)) y (v1 + v2) (d1 + d2) (l1 + l2) := by
  have hD : ∀ z ∈ Metric.ball y 1, fderiv ℝ (fun z => (f z, g z)) z = (fderiv ℝ f z).prod (fderiv ℝ g z) :=
    fun z hz => ((hf.diff z hz).hasFDerivAt.prodMk (hg.diff z hz).hasFDerivAt).fderiv
  have pb : ∀ (a b : ℝ) (A B : ℝ), ‖a‖ ≤ A → ‖b‖ ≤ B → ‖(a, b)‖ ≤ A + B := fun a b A B ha hb => by
    rw [Prod.norm_def]
    exact max_le (ha.trans (le_add_of_nonneg_right ((norm_nonneg b).trans hb)))
      (hb.trans (le_add_of_nonneg_left ((norm_nonneg a).trans ha)))
  have pc : ∀ (P Q : Space →L[ℝ] ℝ) (A B : ℝ), ‖P‖ ≤ A → ‖Q‖ ≤ B → ‖P.prod Q‖ ≤ A + B :=
    fun P Q A B hP hQ => by
      rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def]
      exact max_le (hP.trans (le_add_of_nonneg_right ((norm_nonneg Q).trans hQ)))
        (hQ.trans (le_add_of_nonneg_left ((norm_nonneg P).trans hP)))
  refine ⟨fun z hz => (hf.diff z hz).prodMk (hg.diff z hz), fun z hz => pb _ _ _ _ (hf.val z hz) (hg.val z hz),
    fun z hz => by rw [hD z hz]; exact pc _ _ _ _ (hf.der z hz) (hg.der z hz), fun z hz w hw => ?_⟩
  rw [hD z hz, hD w hw]
  have e : (fderiv ℝ f z).prod (fderiv ℝ g z) - (fderiv ℝ f w).prod (fderiv ℝ g w) =
      (fderiv ℝ f z - fderiv ℝ f w).prod (fderiv ℝ g z - fderiv ℝ g w) := by
    ext h <;> simp
  rw [e, add_mul]
  exact pc _ _ _ _ (hf.slope z hz w hw) (hg.slope z hz w hw)

theorem BallBound.comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Φ : Space → V} {g : V → F}
    {K : Set V} {y : Space} {v d l c0 c1 c2 : ℝ} (hΦ : BallBound Φ y v d l) (hK : ∀ z ∈ Metric.ball y 1, Φ z ∈ K)
    (hgd : ∀ u ∈ K, DifferentiableAt ℝ g u) (hg0 : ∀ u ∈ K, ‖g u‖ ≤ c0) (hg1 : ∀ u ∈ K, ‖fderiv ℝ g u‖ ≤ c1)
    (hc2 : 0 ≤ c2) (hg2 : ∀ u ∈ K, ∀ u' ∈ K, ‖fderiv ℝ g u - fderiv ℝ g u'‖ ≤ c2 * ‖u - u'‖) :
    BallBound (fun z => g (Φ z)) y c0 (c1 * d) (c2 * d * d + c1 * l) := by
  have hD : ∀ z ∈ Metric.ball y 1, fderiv ℝ (fun z => g (Φ z)) z = (fderiv ℝ g (Φ z)).comp (fderiv ℝ Φ z) :=
    fun z hz => ((hgd _ (hK z hz)).hasFDerivAt.comp z (hΦ.diff z hz).hasFDerivAt).fderiv
  have hB : ∀ (P : V →L[ℝ] F) (Q : Space →L[ℝ] V),
      ‖ContinuousLinearMap.compL ℝ Space V F P Q‖ ≤ ‖P‖ * ‖Q‖ := fun P Q => by
    rw [ContinuousLinearMap.compL_apply]
    exact ContinuousLinearMap.opNorm_comp_le _ _
  have sΦ := slopeOn_of_fderiv hΦ.diff hΦ.der
  have s1 : SlopeBoundOn (fun z => fderiv ℝ g (Φ z)) (c2 * d) (Metric.ball y 1) := fun z hz w hw => by
    refine (hg2 _ (hK z hz) _ (hK w hw)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (sΦ z hz w hw) hc2
  have s := SlopeBoundOn.bilin (ContinuousLinearMap.compL ℝ Space V F) hB s1 hΦ.slope
    (fun z hz => hg1 _ (hK z hz)) hΦ.der
  refine ⟨fun z hz => ((hgd _ (hK z hz)).hasFDerivAt.comp z (hΦ.diff z hz).hasFDerivAt).differentiableAt,
    fun z hz => hg0 _ (hK z hz), fun z hz => ?_, s.congr fun z hz => by rw [hD z hz]; rfl⟩
  rw [hD z hz]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hg1 _ (hK z hz)) (hΦ.der z hz)
    (norm_nonneg _) ((norm_nonneg _).trans (hg1 _ (hK z hz))))

theorem BallBound.congr {f g : Space → E} {y : Space} {v d l : ℝ} (hg : BallBound g y v d l) {U : Set Space}
    (hU : IsOpen U) (hsub : Metric.ball y 1 ⊆ U) (he : ∀ z ∈ U, f z = g z) : BallBound f y v d l := by
  have hev : ∀ z ∈ Metric.ball y 1, f =ᶠ[nhds z] g := fun z hz =>
    Filter.eventually_of_mem (hU.mem_nhds (hsub hz)) fun w hw => he w hw
  have hD : ∀ z ∈ Metric.ball y 1, fderiv ℝ f z = fderiv ℝ g z := fun z hz => (hev z hz).fderiv_eq
  refine ⟨fun z hz => (hg.diff z hz).congr_of_eventuallyEq (hev z hz), fun z hz => ?_, fun z hz => ?_,
    hg.slope.congr hD⟩
  · rw [he z (hsub hz)]
    exact hg.val z hz
  · rw [hD z hz]
    exact hg.der z hz

def FarBound (f : Space → E) (a : ℕ) : Prop :=
  ∃ M R : ℝ, 0 ≤ M ∧ 2 ≤ R ∧ ∀ y : Space, R ≤ ‖y‖ →
    BallBound f y (M / ‖y‖ ^ a) (M / ‖y‖ ^ (a + 1)) (M / ‖y‖ ^ (a + 2))

theorem ball_norm_near {y z : Space} (hz : z ∈ Metric.ball y 1) : ‖y‖ - 1 < ‖z‖ ∧ ‖z‖ < ‖y‖ + 1 := by
  have hd : ‖z - y‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hz
  have h1 := norm_sub_norm_le y z
  have h2 := norm_sub_norm_le z y
  rw [norm_sub_rev] at h1
  constructor <;> linarith

theorem FarBound.add {f g : Space → E} {a : ℕ} (hf : FarBound f a) (hg : FarBound g a) :
    FarBound (fun z => f z + g z) a := by
  obtain ⟨M1, R1, hStrain, hR1, h1⟩ := hf
  obtain ⟨M2, R2, hM2, hR2, h2⟩ := hg
  refine ⟨M1 + M2, max R1 R2, by positivity, le_max_of_le_left hR1, fun y hy => ?_⟩
  refine ((h1 y (le_of_max_le_left hy)).add (h2 y (le_of_max_le_right hy))).mono ?_ ?_ ?_ <;>
    rw [add_div]

theorem FarBound.neg {f : Space → E} {a : ℕ} (hf : FarBound f a) : FarBound (fun z => -f z) a := by
  obtain ⟨M, R, hM, hR, h⟩ := hf
  exact ⟨M, R, hM, hR, fun y hy => (h y hy).neg⟩

theorem FarBound.bilin (B : E →L[ℝ] F →L[ℝ] G) (hB : ∀ u v, ‖B u v‖ ≤ ‖u‖ * ‖v‖) {f : Space → E}
    {g : Space → F} {a b : ℕ} (hf : FarBound f a) (hg : FarBound g b) :
    FarBound (fun z => B (f z) (g z)) (a + b) := by
  obtain ⟨M1, R1, hStrain, hR1, h1⟩ := hf
  obtain ⟨M2, R2, hM2, hR2, h2⟩ := hg
  refine ⟨4 * (M1 * M2), max R1 R2, by positivity, le_max_of_le_left hR1, fun y hy => ?_⟩
  have hr : 0 < ‖y‖ := by linarith [le_max_left R1 R2]
  set r := ‖y‖
  refine ((h1 y (le_of_max_le_left hy)).bilin B hB (h2 y (le_of_max_le_right hy))).mono ?_ ?_ ?_
  · rw [div_mul_div_comm, pow_add]
    have : 0 ≤ M1 * M2 / (r ^ a * r ^ b) := by positivity
    rw [show 4 * (M1 * M2) / (r ^ a * r ^ b) = 4 * (M1 * M2 / (r ^ a * r ^ b)) by ring]
    linarith
  · have e : M1 / r ^ a * (M2 / r ^ (b + 1)) + M1 / r ^ (a + 1) * (M2 / r ^ b) =
        2 * (M1 * M2 / r ^ (a + b + 1)) := by
      field_simp
      ring
    have : 0 ≤ M1 * M2 / r ^ (a + b + 1) := by positivity
    rw [e, show 4 * (M1 * M2) / r ^ (a + b + 1) = 4 * (M1 * M2 / r ^ (a + b + 1)) by ring]
    linarith
  · have e : M1 / r ^ (a + 1) * (M2 / r ^ (b + 1)) + M1 / r ^ a * (M2 / r ^ (b + 2)) +
        (M1 / r ^ (a + 2) * (M2 / r ^ b) + M1 / r ^ (a + 1) * (M2 / r ^ (b + 1))) =
        4 * (M1 * M2) / r ^ (a + b + 2) := by
      field_simp
      ring
    rw [e]

theorem farBound_const (c : E) : FarBound (fun _ : Space => c) 0 := by
  refine ⟨‖c‖, 2, norm_nonneg c, le_rfl, fun y hy => ⟨fun z _ => differentiableAt_const c,
    fun z _ => by simp, fun z _ => ?_, fun z _ w _ => ?_⟩⟩
  · rw [fderiv_const_apply, norm_zero]
    positivity
  · rw [fderiv_const_apply, fderiv_const_apply, sub_zero, norm_zero]
    have : 0 ≤ ‖c‖ / ‖y‖ ^ (0 + 2) := by positivity
    exact mul_nonneg this (norm_nonneg _)

/-- A function that agrees outside a ball with one of order `a` has the order `a`: if `FarBound g a`
and `f z = g z` whenever `R0 < ‖z‖`, then `FarBound f a`. -/
theorem FarBound.congr {f g : Space → E} {a : ℕ} (hg : FarBound g a) {R0 : ℝ}
    (he : ∀ z : Space, R0 < ‖z‖ → f z = g z) : FarBound f a := by
  obtain ⟨M, R, hM, hR, h⟩ := hg
  refine ⟨M, max R (R0 + 1), hM, le_max_of_le_left hR, fun y hy => (h y (le_of_max_le_left hy)).congr
    (isOpen_lt continuous_const continuous_norm) (fun z hz => ?_) he⟩
  have := (ball_norm_near hz).1
  have := le_of_max_le_right hy
  show R0 < ‖z‖
  linarith

/-- A function of order one, `FarBound f 1`, decays with its first two derivatives. There are
`M ≥ 0` and `R ≥ 2` such that for `R ≤ ‖y‖`, `‖f y‖ ≤ M / ‖y‖`, `‖fderiv ℝ f y‖ ≤ M / ‖y‖ ^ 2` and
`‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M / ‖y‖ ^ 3`. -/
theorem FarBound.bounds_one {f : Space → E} (hf : FarBound f 1) :
    ∃ M R : ℝ, 0 ≤ M ∧ 2 ≤ R ∧ ∀ y : Space, R ≤ ‖y‖ → ‖f y‖ ≤ M / ‖y‖ ∧
      ‖fderiv ℝ f y‖ ≤ M / ‖y‖ ^ 2 ∧ ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ M / ‖y‖ ^ 3 := by
  obtain ⟨M, R, hM, hR, h⟩ := hf
  refine ⟨M, R, hM, hR, fun y hy => ?_⟩
  have hb := h y hy
  have hy0 : y ∈ Metric.ball y 1 := Metric.mem_ball_self one_pos
  refine ⟨by simpa using hb.val y hy0, hb.der y hy0, ?_⟩
  have hl : LipschitzOnWith (Real.toNNReal (M / ‖y‖ ^ (1 + 2))) (fderiv ℝ f) (Metric.ball y 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun z hz w hw => ?_
    rw [dist_eq_norm, dist_eq_norm]
    exact (hb.slope z hz w hw).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))
  have := norm_fderiv_le_of_lipschitzOn ℝ (Metric.ball_mem_nhds y one_pos) hl
  rw [Real.coe_toNNReal _ (by positivity)] at this
  simpa using this

end Internal

end GivenShape

end CertCell

end Breakdown
