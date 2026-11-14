/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Analysis.Calculus.JetBounds
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Indexed weighted classes of stripped derivatives

These are the coefficient classes of Section 6.4 (Definitions 6.4 and 6.5). A family `f n` of
smooth functions on an open strip is indexed by a band `n`. It lies in `MemClass s w α f` when,
for every order `m`, all derivatives of order at most `m` are bounded by
`C εₙ^α (Sₙ max 1 δ⁻¹)^p wₙ` with `C` and `p` independent of the band and the point. Here `εₙ` is
the band scale, `Sₙ` the slow scale, `δ` the edge distance and `w` a weight. The band index is
discrete, so only spatial derivatives are taken, always with Mathlib's `iteratedFDeriv` on the open
domain. The mean, wave and unweighted classes use the weights `ζ`, `√ζ P` and `1`. The classes
have the closure properties used by the iteration, as in Proposition 6.6: sums, derivatives,
linear images, bilinear products (exponents add, as in (6.30)), multiplication by band scalars,
and explicit graph derivatives, which lose a fixed amount of the exponent per application.

## Main definitions

* `StripData`: the strip, the scales `εₙ`, `Sₙ`, the edge distance `δ` and the weight `ζ`.
* `MemClass`: the weighted class; `MeanClass`, `WaveClass` and `UnweightedClass` fix the weight.
* `BandBound`: a bound on band scalars.
* `graphDerivative`: the explicit graph derivative.

## Main results

* `norm_iteratedFDeriv_add_le_majorant`, `norm_iteratedFDeriv_map_le_majorant`,
  `norm_iteratedFDeriv_bilinear_le_majorant`: the sum, linear and Leibniz rules at one point,
  which the calculus of every weighted class uses.
* `MemClass.add`, `MemClass.fderiv`, `MemClass.map`, `MemClass.bilinear`, `MemClass.band_smul`:
  closure under sums, derivatives, linear images, bilinear products and band scalars.
* `MemClass.graphDerivative`: the exponent loss of a graph derivative.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 6.4: the bounds (6.24) and (6.29) of Definitions 6.4 and 6.5, and the closure rules of
  Proposition 6.6.
-/

public section

namespace NavierStokes.WeightedClasses

noncomputable section

open scoped BigOperators ContDiff

variable {D E F G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Geometry and positive indexed scales for a stripped coefficient family.
`epsilon` may in particular be `Q n ^ h`. -/
structure StripData (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] where
  /-- The open strip on which the family lives. -/
  domain : Set D
  /-- The strip domain is open. -/
  isOpen_domain : IsOpen domain
  /-- The band scale `εₙ`. -/
  epsilon : ℕ → ℝ
  /-- Every band scale is positive. -/
  epsilon_pos : ∀ n, 0 < epsilon n
  /-- Every band scale is at most one. -/
  epsilon_le_one : ∀ n, epsilon n ≤ 1
  /-- The slow scale `Sₙ`. -/
  slow : ℕ → ℝ
  /-- Every slow scale is at least one. -/
  one_le_slow : ∀ n, 1 ≤ slow n
  /-- The edge distance `δ`. -/
  delta : D → ℝ
  /-- The edge distance is positive on the strip domain. -/
  delta_pos : ∀ x ∈ domain, 0 < delta x
  /-- The radial weight `ζ` of the mean class. -/
  zeta : D → ℝ
  /-- The radial mean weight is smooth on the strip domain. -/
  zeta_smooth : ContDiffOn ℝ ∞ zeta domain
  /-- The radial mean weight is nonnegative on the strip domain. -/
  zeta_nonneg : ∀ x ∈ domain, 0 ≤ zeta x

/-- A common polynomial degree in `S` and the inverse edge distance is enough:
separate finite degrees can always be increased to their sum.  The maximum
permits arbitrary positive `delta`, agreeing with `delta⁻¹` when `delta ≤ 1`. -/
@[expose] def StripData.growth (s : StripData D) (n : ℕ) (x : D) : ℝ :=
  s.slow n * max 1 (s.delta x)⁻¹

/-- The growth factor is at least one. -/
theorem StripData.one_le_growth (s : StripData D) (n : ℕ) (x : D) :
    1 ≤ s.growth n x :=
  one_le_mul_of_one_le_of_one_le (s.one_le_slow n) (le_max_left _ _)

/-- The growth factor is nonnegative. -/
theorem StripData.growth_nonneg (s : StripData D) (n : ℕ) (x : D) :
    0 ≤ s.growth n x := le_trans zero_le_one (s.one_le_growth n x)

/-- The growth factor dominates the slow scale. -/
theorem StripData.slow_le_growth (s : StripData D) (n : ℕ) (x : D) :
    s.slow n ≤ s.growth n x :=
  le_mul_of_one_le_right ((zero_le_one.trans (s.one_le_slow n)))
    (le_max_left _ _)

/-- The majorant `C εₙ^α growthₙ(x)^p wₙ(x)` of the class bounds. -/
@[expose] def majorant (s : StripData D) (w : ℕ → D → ℝ) (α C : ℝ) (p n : ℕ) (x : D) : ℝ :=
  C * s.epsilon n ^ α * s.growth n x ^ p * w n x

/-- The majorant is nonnegative for a nonnegative constant and weight. -/
theorem majorant_nonneg (s : StripData D) (w : ℕ → D → ℝ) (α : ℝ)
    {C : ℝ} (hC : 0 ≤ C) (p n : ℕ) (x : D) (hw : 0 ≤ w n x) :
    0 ≤ majorant s w α C p n x := by
  unfold majorant
  exact mul_nonneg (mul_nonneg (mul_nonneg hC
    (Real.rpow_pos_of_pos (s.epsilon_pos n) α).le)
    (pow_nonneg (s.growth_nonneg n x) p)) hw

/-- The majorant increases with the polynomial degree `p`, because the growth factor is at least
one. -/
theorem majorant_mono_degree (s : StripData D) (w : ℕ → D → ℝ) (α : ℝ)
    {C : ℝ} (hC : 0 ≤ C) {p q : ℕ} (hpq : p ≤ q) (n : ℕ) (x : D)
    (hw : 0 ≤ w n x) :
    majorant s w α C p n x ≤ majorant s w α C q n x := by
  apply mul_le_mul_of_nonneg_right _ hw
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (s.one_le_growth n x) hpq)
    (mul_nonneg hC (Real.rpow_pos_of_pos (s.epsilon_pos n) α).le)

/-- Majorants multiply: constants, weights and degrees multiply or add, and the exponents add. -/
theorem majorant_mul (s : StripData D) (w v : ℕ → D → ℝ)
    (α β A B : ℝ) (p q n : ℕ) (x : D) :
    majorant s w α A p n x * majorant s v β B q n x =
      majorant s (fun n x ↦ w n x * v n x) (α + β) (A * B) (p + q) n x := by
  unfold majorant
  rw [Real.rpow_add (s.epsilon_pos n), pow_add]
  ring

/-- The majorant decreases as the exponent grows, because `εₙ ≤ 1`. -/
theorem majorant_anti_exponent {s : StripData D} {w : ℕ → D → ℝ} {α β C : ℝ} (hC : 0 ≤ C)
    (hβα : β ≤ α) (p n : ℕ) {x : D} (hw : 0 ≤ w n x) :
    majorant s w α C p n x ≤ majorant s w β C p n x := by
  apply mul_le_mul_of_nonneg_right _ hw
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (s.growth_nonneg n x) p)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge (s.epsilon_pos n) (s.epsilon_le_one n) hβα) hC

/-- The sum rule of the classes at one point: if the `j`-th jets of `f` and `g` at `x` are
bounded by the majorants with constants `A`, `B` and degrees `p`, `q`, then the `j`-th jet of
`f + g` is bounded by the majorant with constant `A + B` and degree `p + q`. -/
theorem norm_iteratedFDeriv_add_le_majorant {s : StripData D} {w : ℕ → D → ℝ} {α : ℝ}
    {f g : D → E} {x : D} {j : ℕ} (hf : ContDiffAt ℝ j f x) (hg : ContDiffAt ℝ j g x)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {p q n : ℕ} (hw : 0 ≤ w n x)
    (ha : ‖iteratedFDeriv ℝ j f x‖ ≤ majorant s w α A p n x)
    (hb : ‖iteratedFDeriv ℝ j g x‖ ≤ majorant s w α B q n x) :
    ‖iteratedFDeriv ℝ j (fun y ↦ f y + g y) x‖ ≤ majorant s w α (A + B) (p + q) n x := by
  rw [fun_iteratedFDeriv_add_apply hf hg]
  calc
    _ ≤ ‖iteratedFDeriv ℝ j f x‖ + ‖iteratedFDeriv ℝ j g x‖ := norm_add_le _ _
    _ ≤ majorant s w α A (p + q) n x + majorant s w α B (p + q) n x :=
      add_le_add (ha.trans (majorant_mono_degree s w α hA (Nat.le_add_right p q) n x hw))
        (hb.trans (majorant_mono_degree s w α hB (Nat.le_add_left q p) n x hw))
    _ = _ := by unfold majorant; ring

/-- The linear rule of the classes at one point: if the `j`-th jet of `f` at `x` is bounded by
the majorant with constant `C`, then the `j`-th jet of `L ∘ f` is bounded by the majorant with
constant `‖L‖ * C`. -/
theorem norm_iteratedFDeriv_map_le_majorant {s : StripData D} {w : ℕ → D → ℝ} {α : ℝ}
    (L : E →L[ℝ] F) {f : D → E} {x : D} {j : ℕ} (hf : ContDiffAt ℝ j f x) {C : ℝ} {p n : ℕ}
    (h : ‖iteratedFDeriv ℝ j f x‖ ≤ majorant s w α C p n x) :
    ‖iteratedFDeriv ℝ j (fun y ↦ L (f y)) x‖ ≤ majorant s w α (‖L‖ * C) p n x := by
  change ‖iteratedFDeriv ℝ j (L ∘ f) x‖ ≤ _
  calc
    _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ j f x‖ := L.norm_iteratedFDeriv_comp_left hf le_rfl
    _ ≤ ‖L‖ * majorant s w α C p n x := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = _ := by unfold majorant; ring

/-- The Leibniz rule of the classes at one point: if the jets of order at most `m` of `f` and
`u` at `x` are bounded by the majorants with weights `w`, `v`, exponents `α`, `β`, constants
`A`, `B` and degrees `p`, `q`, then for `j ≤ m` the `j`-th jet of `y ↦ L (f y) (u y)` is
bounded by the majorant with weight `w * v`, exponent `α + β`, constant `‖L‖ 2ᵐ A B` and degree
`p + q`. -/
theorem norm_iteratedFDeriv_bilinear_le_majorant {s : StripData D} {w v : ℕ → D → ℝ}
    {α β : ℝ} (L : E →L[ℝ] F →L[ℝ] G) {f : D → E} {u : D → F} {x : D} {N : WithTop ℕ∞}
    {j m : ℕ} (hf : ContDiffAt ℝ N f x) (hu : ContDiffAt ℝ N u x)
    (hjN : (j : WithTop ℕ∞) ≤ N) (hjm : j ≤ m) {A B : ℝ} {p q n : ℕ}
    (ha : ∀ k ≤ m, ‖iteratedFDeriv ℝ k f x‖ ≤ majorant s w α A p n x)
    (hb : ∀ k ≤ m, ‖iteratedFDeriv ℝ k u x‖ ≤ majorant s v β B q n x) :
    ‖iteratedFDeriv ℝ j (fun y ↦ L (f y) (u y)) x‖ ≤
      majorant s (fun n x ↦ w n x * v n x) (α + β) (‖L‖ * 2 ^ m * A * B) (p + q) n x :=
  calc
    _ ≤ ‖L‖ * 2 ^ m * majorant s w α A p n x * majorant s v β B q n x :=
      L.norm_iteratedFDeriv_le_of_bilinear_of_bounds hf hu hjN hjm ha hb
    _ = ‖L‖ * 2 ^ m * (majorant s w α A p n x * majorant s v β B q n x) := by ring
    _ = _ := by rw [majorant_mul]; unfold majorant; ring

/-- All-order bounds, uniform in band and point. The finite prefix in
the last quantifier is useful for the higher Leibniz inequality. -/
structure MemClass (s : StripData D) (w : ℕ → D → ℝ) (α : ℝ)
    (f : ℕ → D → E) : Prop where
  /-- The majorant weight is nonnegative on the strip domain. -/
  weight_nonneg : ∀ n x, x ∈ s.domain → 0 ≤ w n x
  /-- Each band field is smooth on the strip domain. -/
  smooth : ∀ n, ContDiffOn ℝ ∞ (f n) s.domain
  /-- Every finite set of derivative orders has a common weighted polynomial majorant. -/
  bounds : ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ p : ℕ,
    ∀ n x, x ∈ s.domain → ∀ j : ℕ, j ≤ m →
      ‖iteratedFDeriv ℝ j (f n) x‖ ≤ majorant s w α C p n x

/-- The mean class `M_α` of Definition 6.4, (6.24), with the radial weight `ζ`. -/
abbrev MeanClass (s : StripData D) (α : ℝ) (f : ℕ → D → E) : Prop :=
  MemClass s (fun _ x ↦ s.zeta x) α f

/-- The wave class `W_α` of Definition 6.5, (6.29), with the weight `√ζ · P`. -/
abbrev WaveClass (s : StripData D) (P : ℕ → D → ℝ) (α : ℝ)
    (f : ℕ → D → E) : Prop :=
  MemClass s (fun n x ↦ Real.sqrt (s.zeta x) * P n x) α f

/-- The class with weight one. -/
abbrev UnweightedClass (s : StripData D) (α : ℝ) (f : ℕ → D → E) : Prop :=
  MemClass s (fun _ _ ↦ 1) α f

/-- A bound on a band-dependent scalar. There is no spatial derivative of
the discrete band index. -/
@[expose] def BandBound (s : StripData D) (β : ℝ) (a : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ p : ℕ,
    ∀ n, ‖a n‖ ≤ C * s.epsilon n ^ β * s.slow n ^ p

namespace MemClass

variable {s : StripData D} {w v : ℕ → D → ℝ} {α β : ℝ}
  {f g : ℕ → D → E}

/-- Members of a class are `C^m` at every point of the domain, for every finite `m`. -/
theorem contDiffAt (hf : MemClass s w α f) (n : ℕ) {x : D}
    (hx : x ∈ s.domain) (m : ℕ) : ContDiffAt ℝ m (f n) x :=
  ((hf.smooth n).contDiffAt (s.isOpen_domain.mem_nhds hx)).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)

/-- A class is closed under agreement on the strip domain. -/
theorem congr (hf : MemClass s w α f) (hfg : ∀ n, Set.EqOn (f n) (g n) s.domain) :
    MemClass s w α g := by
  refine ⟨hf.weight_nonneg, fun n ↦ (hf.smooth n).congr (fun x hx ↦ (hfg n hx).symm), fun m ↦ ?_⟩
  obtain ⟨C, hC, p, hB⟩ := hf.bounds m
  refine ⟨C, hC, p, fun n x hx j hj ↦ ?_⟩
  rw [← (((hfg n).eventuallyEq_of_mem (s.isOpen_domain.mem_nhds hx)).iteratedFDeriv ℝ j).eq_of_nhds]
  exact hB n x hx j hj

/-- The zero family lies in every class with a nonnegative weight. -/
theorem zero (hw : ∀ n x, x ∈ s.domain → 0 ≤ w n x) :
    MemClass s w α (fun _ _ ↦ (0 : E)) :=
  ⟨hw, fun _ ↦ contDiffOn_const, fun _ ↦ ⟨0, le_rfl, 0, fun _ _ _ _ _ ↦ by simp [majorant]⟩⟩

/-- A class is monotone in the weight. -/
theorem mono_weight (hf : MemClass s w α f)
    (hv : ∀ n x, x ∈ s.domain → 0 ≤ v n x)
    (hwv : ∀ n x, x ∈ s.domain → w n x ≤ v n x) : MemClass s v α f := by
  refine ⟨hv, hf.smooth, fun m ↦ ?_⟩
  obtain ⟨C, hC, p, h⟩ := hf.bounds m
  refine ⟨C, hC, p, fun n x hx j hj ↦ ?_⟩
  apply (h n x hx j hj).trans
  apply mul_le_mul_of_nonneg_left (hwv n x hx)
  exact mul_nonneg (mul_nonneg hC (Real.rpow_pos_of_pos (s.epsilon_pos n) α).le)
    (pow_nonneg (s.growth_nonneg n x) p)

/-- A class is monotone in the exponent, because `εₙ ≤ 1`. -/
theorem mono_exponent (hf : MemClass s w α f) (hβα : β ≤ α) :
    MemClass s w β f := by
  refine ⟨hf.weight_nonneg, hf.smooth, fun m ↦ ?_⟩
  obtain ⟨C, hC, p, h⟩ := hf.bounds m
  exact ⟨C, hC, p, fun n x hx j hj ↦
    (h n x hx j hj).trans (majorant_anti_exponent hC hβα p n (hf.weight_nonneg n x hx))⟩

/-- A class is closed under addition. -/
theorem add (hf : MemClass s w α f) (hg : MemClass s w α g) :
    MemClass s w α (fun n x ↦ f n x + g n x) := by
  refine ⟨hf.weight_nonneg, fun n ↦ (hf.smooth n).add (hg.smooth n), fun m ↦ ?_⟩
  obtain ⟨A, hA, p, ha⟩ := hf.bounds m
  obtain ⟨B, hB, q, hb⟩ := hg.bounds m
  exact ⟨A + B, add_nonneg hA hB, p + q, fun n x hx j hj ↦
    norm_iteratedFDeriv_add_le_majorant (hf.contDiffAt n hx j) (hg.contDiffAt n hx j) hA hB
      (hf.weight_nonneg n x hx) (ha n x hx j hj) (hb n x hx j hj)⟩

/-- A class is closed under the spatial derivative. -/
theorem fderiv (hf : MemClass s w α f) :
    MemClass s w α (fun n ↦ _root_.fderiv ℝ (f n)) := by
  refine ⟨hf.weight_nonneg, ?_, ?_⟩
  · intro n
    exact (contDiffOn_infty_iff_fderiv_of_isOpen s.isOpen_domain).mp (hf.smooth n) |>.2
  · intro m
    obtain ⟨C, hC, p, h⟩ := hf.bounds (m + 1)
    refine ⟨C, hC, p, fun n x hx j hj ↦ ?_⟩
    rw [norm_iteratedFDeriv_fderiv]
    exact h n x hx (j + 1) (Nat.add_le_add_right hj 1)

/-- A class is closed under a fixed bounded linear map. -/
theorem map (hf : MemClass s w α f) (L : E →L[ℝ] F) :
    MemClass s w α (fun n x ↦ L (f n x)) := by
  refine ⟨hf.weight_nonneg, fun n ↦ (hf.smooth n).continuousLinearMap_comp L, fun m ↦ ?_⟩
  obtain ⟨C, hC, p, h⟩ := hf.bounds m
  exact ⟨‖L‖ * C, mul_nonneg (norm_nonneg _) hC, p, fun n x hx j hj ↦
    norm_iteratedFDeriv_map_le_majorant L (hf.contDiffAt n hx j) (h n x hx j hj)⟩

/-- A class is closed under a fixed directional derivative. -/
theorem directional (hf : MemClass s w α f) (v : D) :
    MemClass s w α (fun n x ↦ _root_.fderiv ℝ (f n) x v) :=
  hf.fderiv.map (ContinuousLinearMap.apply ℝ E v)

/-- Higher Leibniz estimates add the two decay exponents. -/
theorem bilinear {u : ℕ → D → F} (hf : MemClass s w α f)
    (hu : MemClass s v β u) (L : E →L[ℝ] F →L[ℝ] G) :
    MemClass s (fun n x ↦ w n x * v n x) (α + β)
      (fun n x ↦ L (f n x) (u n x)) := by
  refine ⟨fun n x hx ↦ mul_nonneg (hf.weight_nonneg n x hx) (hu.weight_nonneg n x hx),
    fun n ↦ (L.contDiff.comp_contDiffOn (hf.smooth n)).clm_apply (hu.smooth n), ?_⟩
  intro m
  obtain ⟨A, hA, p, ha⟩ := hf.bounds m
  obtain ⟨B, hB, q, hb⟩ := hu.bounds m
  exact ⟨‖L‖ * (2 : ℝ) ^ m * A * B, by positivity, p + q, fun n x hx j hj ↦
    norm_iteratedFDeriv_bilinear_le_majorant L (hf.contDiffAt n hx j) (hu.contDiffAt n hx j)
      le_rfl hj (fun i hi ↦ ha n x hx i hi) (fun i hi ↦ hb n x hx i hi)⟩

/-- Scalar multiplication multiplies the weights and adds the exponents. -/
theorem smul {a : ℕ → D → ℝ} (ha : MemClass s v β a)
    (hf : MemClass s w α f) :
    MemClass s (fun n x ↦ v n x * w n x) (β + α)
      (fun n x ↦ a n x • f n x) :=
  ha.bilinear hf (ContinuousLinearMap.lsmul ℝ ℝ)

/-- Products multiply the weights and add the exponents. -/
theorem mul {a b : ℕ → D → ℝ} (ha : MemClass s w α a)
    (hb : MemClass s v β b) :
    MemClass s (fun n x ↦ w n x * v n x) (α + β)
      (fun n x ↦ a n x * b n x) := by
  simpa only [smul_eq_mul] using ha.smul hb

/-- Multiplication by a band scalar bounded by `εₙ^β Sₙ^p` adds `β` to the exponent. -/
theorem band_smul {a : ℕ → ℝ} (hf : MemClass s w α f) (ha : BandBound s β a) :
    MemClass s w (α + β) (fun n x ↦ a n • f n x) := by
  obtain ⟨A, hA, p, ha⟩ := ha
  refine ⟨hf.weight_nonneg, fun n ↦ (hf.smooth n).const_smul (a n), fun m ↦ ?_⟩
  obtain ⟨B, hB, q, hb⟩ := hf.bounds m
  refine ⟨A * B, mul_nonneg hA hB, p + q, fun n x hx j hj ↦ ?_⟩
  have han : ‖a n‖ ≤ majorant s (fun _ _ ↦ 1) β A p n x := by
    apply (ha n).trans
    simp only [majorant, mul_one]
    apply mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans (s.one_le_slow n)) (s.slow_le_growth n x) p)
    exact mul_nonneg hA (Real.rpow_pos_of_pos (s.epsilon_pos n) β).le
  rw [iteratedFDeriv_const_smul_apply' (hf.contDiffAt n hx j)]
  rw [norm_smul (a n) (iteratedFDeriv ℝ j (f n) x)]
  calc
    _ ≤ majorant s (fun _ _ ↦ 1) β A p n x * majorant s w α B q n x :=
      mul_le_mul han (hb n x hx j hj) (norm_nonneg _)
        (majorant_nonneg s (fun _ _ ↦ 1) β hA p n x (by norm_num))
    _ = majorant s (fun n x ↦ 1 * w n x) (β + α) (A * B) (p + q) n x :=
      majorant_mul s (fun _ _ ↦ 1) w β α A B p q n x
    _ = _ := by simp only [majorant, one_mul, add_comm β α]

/-- A class is closed under finite sums. -/
theorem sum {ι : Type*} (t : Finset ι) (u : ι → ℕ → D → E)
    (hw : ∀ n x, x ∈ s.domain → 0 ≤ w n x)
    (hu : ∀ i ∈ t, MemClass s w α (u i)) :
    MemClass s w α (fun n x ↦ ∑ i ∈ t, u i n x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (zero (s := s) (α := α) (E := E) hw)
  | @insert i t hit ih =>
      simpa only [Finset.sum_insert hit] using (hu i (Finset.mem_insert_self i t)).add
        (ih fun j hj ↦ hu j (Finset.mem_insert_of_mem hj))

end MemClass

/-- Constant coefficients give nonzero examples of the unweighted class. -/
theorem unweighted_const (s : StripData D) (c : E) :
    UnweightedClass s 0 (fun _ _ ↦ c) := by
  refine ⟨fun _ _ _ ↦ zero_le_one, fun _ ↦ contDiffOn_const, fun m ↦ ?_⟩
  refine ⟨‖c‖, norm_nonneg c, 0, fun n x _ j hj ↦ ?_⟩
  by_cases hj0 : j = 0
  · subst j
    simp [majorant, norm_iteratedFDeriv_zero]
  · rw [iteratedFDeriv_const_of_ne hj0]
    simp [majorant]

/-- A fixed coefficient with uniform finite jet bounds is an order-zero
unweighted coefficient. This connects the class directly to `JetBounds`. -/
theorem unweighted_of_finiteJetBounds (s : StripData D) (a : D → E)
    (ha : ContDiffOn ℝ ∞ a s.domain)
    (hb : ∀ m : ℕ, ∃ C : ℝ, JetBounds.FiniteJetBound m a s.domain C) :
    UnweightedClass s 0 (fun _ ↦ a) := by
  refine ⟨fun _ _ _ ↦ zero_le_one, fun _ ↦ ha, fun m ↦ ?_⟩
  obtain ⟨C, hC⟩ := hb m
  refine ⟨max C 0, le_max_right _ _, 0, fun n x hx j hj ↦ ?_⟩
  simpa only [majorant, Real.rpow_zero, pow_zero, mul_one] using
    (hC j hj x hx).trans (le_max_left C 0)

/-- The band scale power `εₙ^β` satisfies its own band bound. -/
theorem bandBound_rpow (s : StripData D) (β : ℝ) :
    BandBound s β (fun n ↦ s.epsilon n ^ β) := by
  refine ⟨1, zero_le_one, 0, fun n ↦ ?_⟩
  simp [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (s.epsilon_pos n) β)]

/-- A normalized bounded radial weight makes the mean class an algebra. -/
theorem MeanClass.bilinear {s : StripData D} {α β : ℝ}
    {f : ℕ → D → E} {g : ℕ → D → F}
    (hf : MeanClass s α f) (hg : MeanClass s β g)
    (hζ : ∀ x ∈ s.domain, s.zeta x ≤ 1) (L : E →L[ℝ] F →L[ℝ] G) :
    MeanClass s (α + β) (fun n x ↦ L (f n x) (g n x)) := by
  apply (MemClass.bilinear hf hg L).mono_weight (fun _ x hx ↦ s.zeta_nonneg x hx)
  intro _ x hx
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (hζ x hx) (s.zeta_nonneg x hx)

/-- An explicit radial graph operator with a band coefficient `M` and a
spatial coefficient `a`. The two directions can be radial and auxiliary. -/
noncomputable def graphDerivative (M : ℕ → ℝ) (a : D → ℝ) (e v : D)
    (f : ℕ → D → E) : ℕ → D → E :=
  fun n x ↦ fderiv ℝ (f n) x e + M n • (a x • fderiv ℝ (f n) x v)

/-- One explicit graph derivative loses at most `κ` in the band exponent.
The coefficient hypothesis is an all-jet bound on `a`, not a claim
about the desired output. -/
theorem MemClass.graphDerivative {s : StripData D} {w : ℕ → D → ℝ}
    {α κ : ℝ} {f : ℕ → D → E} {M : ℕ → ℝ} {a : D → ℝ}
    (hf : MemClass s w α f) (ha : UnweightedClass s 0 (fun _ ↦ a))
    (hM : BandBound s (-κ) M) (hκ : 0 ≤ κ) (e v : D) :
    MemClass s w (α - κ) (graphDerivative M a e v f) := by
  have he : MemClass s w (α - κ) (fun n x ↦ _root_.fderiv ℝ (f n) x e) :=
    (hf.directional e).mono_exponent (sub_le_self α hκ)
  have hv : MemClass s w α (fun n x ↦ a x • _root_.fderiv ℝ (f n) x v) := by
    simpa only [zero_add, one_mul] using MemClass.smul ha (hf.directional v)
  have hmv : MemClass s w (α - κ)
      (fun n x ↦ M n • (a x • _root_.fderiv ℝ (f n) x v)) := by
    simpa only [sub_eq_add_neg] using hv.band_smul hM
  exact he.add hmv

end

end NavierStokes.WeightedClasses
