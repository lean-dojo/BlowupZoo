/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalTimeJetNorms.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.ActualNorms
public import Euler.Torus.Terminal.ProfileTimeDerivatives
public import Mathlib.Data.Nat.Choose.Cast

/-!
# The norms `J_q` that add the time derivatives with factorial weights

The time derivatives of a profile `f` on `[0, T]` are measured together by
`∑_{i≤q} (Tⁱ/i!) N(∂ₜ^i f)`, for a seminorm `N` on profiles.
`TorusEuler.HierarchyTwistedProfile.timeJetSeminorm` is this seminorm, and its weights `Tⁱ/i!` turn
the Leibniz rule in time into a convolution. By
`TorusEuler.HierarchyTwistedProfile.timeJetSeminorm_bilinear_le_of_jetwise_le`, if
`NG(∂ₜ^n v) ≤ C ∑_{i≤n} C(n,i) NE(∂ₜ^i f) NF(∂ₜ^(n-i) g)` for `n ≤ q`, then `J(v) ≤ C J(f) J(g)` for
the three seminorms, and `TorusEuler.HierarchyTwistedProfile.norm_timeJet_le` recovers `N(∂ₜ^i f)`
at the cost `i! T^(-i)`. More than twenty modules use these seminorms, among them
`Euler.Torus.Terminal.TransverseTime` and `Euler.Torus.Terminal.HierarchyLinearTime`.

## Motivation

In which norms are the time derivatives of the profiles of a step measured, so that the estimates
of the paper for products survive? The auxiliary note on terminal smoothness introduces, in the
paragraph on the two inverses in Section 2, the norms
`J_q(f) = ∑_{i ≤ q} Tⁱ ‖∂ₜ^i f‖ / i!`, built on the norms `‖·‖_[n]` and `‖·‖_[n],γ` of Appendix D of
the paper, with `T` the length of the time slab. It states two properties: a single time
derivative `∂ₜ^ℓ f` is recovered from `J_q(f)` at the cost `ℓ! T^(-ℓ)`, and the factors `1/i!` turn
the Leibniz rule in time into a convolution, so that the product estimate of Lemma D.1 holds for
`J_q` with the same constant. This module defines the norms on the profiles of the expansion and
proves both properties. The module serves the auxiliary theorem on terminal smoothness, not
Theorem 1.1.

## The idea

Put `w_i = Tⁱ / i!`. Then `w_n C(n, i) = w_i w_{n-i}` for `i ≤ n`. Suppose that at each time order
`n` the norm of the product is at most `C ∑_{i ≤ n} C(n, i) u_i v_{n-i}`, where `u_i` and `v_i` are
the norms of the time derivatives of order `i` of the two factors; this is what the Leibniz rule
and the product estimate at a fixed time order give. Multiply by `w_n` and sum over `n ≤ q`. The
right side becomes `C ∑_{i + j ≤ q} (w_i u_i)(w_j v_j)`, a part of the product of the two sums
`∑_{i ≤ q} w_i u_i` and `∑_{j ≤ q} w_j v_j`, and all terms are nonnegative. So
`J_q(f g) ≤ C J_q(f) J_q(g)` with the same constant `C` as without time derivatives.

The time derivative of a profile is taken at a fixed label and a fixed phase. When the norm
underneath has a weight in time, as `‖·‖_[n],γ` has, the weight is applied to each time
derivative after it is taken, so the time derivatives never fall on the weight.

## Main results

* **definition** `TorusEuler.terminalTimeJetWeight`: the weight `Tⁱ / i!` of the time derivative
  of order `i`.
* **lemma** `TorusEuler.terminalTimeConvolution_le`: for `T > 0` and nonnegative sequences `u`,
  `v`: `∑_{n ≤ q} w_n ∑_{i ≤ n} C(n, i) u_i v_{n-i} ≤ (∑_{i ≤ q} w_i u_i)(∑_{j ≤ q} w_j v_j)`.
* **definition** `TorusEuler.HierarchyTwistedProfile.timeJetSeminorm`: for `T > 0`, an order `q`
  and a seminorm `N` on the profiles on `[0, T]`, the seminorm
  `f ↦ ∑_{i ≤ q} (Tⁱ / i!) N(∂ₜ^i f)`. With `N` one of the two norms of Appendix D this is `J_q`.
* **lemma** `TorusEuler.HierarchyTwistedProfile.norm_timeJet_le`: for `i ≤ q`,
  `N(∂ₜ^i f) ≤ i! T^(-i) J_q(f)`.
* **lemma** `TorusEuler.HierarchyTwistedProfile.timeJetSeminorm_le_of_jetwise_le`: if
  `M(∂ₜ^i g) ≤ C N(∂ₜ^i f)` for all `i ≤ q`, then the same inequality holds between the norms `J_q`
  built on `M` and `N`.
* **lemma** `TorusEuler.HierarchyTwistedProfile.timeJetSeminorm_bilinear_le_of_jetwise_le`: if for
  every `n ≤ q` the norm of `∂ₜ^n v` is at most
  `C ∑_{i ≤ n} C(n, i) N_E(∂ₜ^i f) N_F(∂ₜ^(n-i) g)`, with `C ≥ 0`, then
  `J_q(v) ≤ C J_q(f) J_q(g)` for the norms `J_q` built on the three seminorms.

## Relations

The time derivative of a profile is `TorusEuler.HierarchyTwistedProfile.timeJet`
(`Euler.Torus.Terminal.ProfileTimeDerivatives`), and the norms underneath are
`TorusEuler.HierarchyTwistedProfile.unweightedSeminorm` and
`TorusEuler.HierarchyTwistedProfile.amplitudeSeminorm` (`Euler.Torus.Hierarchy.ActualNorms`).
`Euler.Torus.Terminal.TimeLeibniz` verifies the hypothesis of the bilinear lemma for the product
of a profile with a coefficient and for other bilinear operations. The norms `J_q` appear in the
statements of all time bounds for profiles in the folder, for example
`TorusEuler.ScheduledEulerConstruction.ScheduledMixedProfileBounds`, and `norm_timeJet_le` is
used where a single time derivative is read off, in the passage to Eulerian fields.

## What stays open

The module contains the norms and their algebra only. The hypotheses of the two transfer lemmas,
bounds at each time order, are proved for the operations of the expansion in the later modules
of the folder.
-/

@[expose] public section

open Finset Finset.HasAntidiagonal

namespace TorusEuler

noncomputable section

/-- The coefficient multiplying the norm of the (i)-th time derivative. It is `Tⁱ / i!`, the
weight of the time derivative of order `i` in the norm `J_q` of the auxiliary note, where `T` is
the length of the time slab. -/
def terminalTimeJetWeight (T : ℝ) (i : ℕ) : ℝ := T ^ i / i.factorial

/-- The weight of the time derivative of order zero is one. -/
@[simp] theorem terminalTimeJetWeight_zero (T : ℝ) : terminalTimeJetWeight T 0 = 1 := by
  simp [terminalTimeJetWeight]

/-- For `T > 0` the weights `Tⁱ / i!` are positive. -/
theorem terminalTimeJetWeight_pos {T : ℝ} (hT : 0 < T) (i : ℕ) :
    0 < terminalTimeJetWeight T i :=
  div_pos (pow_pos hT i) (Nat.cast_pos.mpr (Nat.factorial_pos i))

/-- For `i ≤ n`, the weight of the order `n` times the binomial coefficient `C(n, i)` is the
product of the weights of the orders `i` and `n - i`. This identity turns the Leibniz rule in
time into a convolution. -/
theorem terminalTimeJetWeight_mul_choose (T : ℝ) {n i : ℕ} (hi : i ≤ n) :
    terminalTimeJetWeight T n * (n.choose i : ℝ) =
      terminalTimeJetWeight T i * terminalTimeJetWeight T (n - i) := by
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hpow : T ^ n = T ^ i * T ^ (n - i) := by
    rw [← pow_add, Nat.add_sub_cancel' hi]
  unfold terminalTimeJetWeight
  rw [Nat.cast_choose ℝ hi, hpow]
  field_simp

private theorem terminalTimeAntidiagonal_le (q : ℕ) {u v : ℕ → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    (∑ n ∈ range (q + 1), ∑ p ∈ antidiagonal n, u p.1 * v p.2) ≤
      (∑ i ∈ range (q + 1), u i) * (∑ j ∈ range (q + 1), v j) := by
  let R := range (q + 1)
  let B := R ×ˢ R
  let order (p : ℕ × ℕ) := p.1 + p.2
  let term (p : ℕ × ℕ) := u p.1 * v p.2
  calc
    _ = ∑ n ∈ R, ∑ p ∈ B with order p = n, term p := by
      refine sum_congr rfl fun n hn => sum_congr ?_ (fun _ _ => rfl)
      ext p
      simp only [mem_antidiagonal, mem_filter, mem_product, mem_range, B, R, order]
      have hN : n < q + 1 := mem_range.mp hn
      omega
    _ = ∑ p ∈ B with order p ∈ R, term p := sum_fiberwise_eq_sum_filter B R order term
    _ ≤ ∑ p ∈ B, term p :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => mul_nonneg (hu p.1) (hv p.2))
    _ = _ := by simp only [B, term, sum_product, ← mul_sum, ← sum_mul, R]

/-- The factorial weights turn the time Leibniz coefficients into an ordinary
convolution. Summing the lower triangle costs at most the product of the sums.

Let `T > 0`, write `w_i = Tⁱ / i!`, and let `u` and `v` be sequences of nonnegative real numbers.
Then for every `q`,
`∑_{n ≤ q} w_n ∑_{i ≤ n} C(n, i) u_i v_{n-i} ≤ (∑_{i ≤ q} w_i u_i) (∑_{j ≤ q} w_j v_j)`.

With `u_i` and `v_i` the norms of the time derivatives of two factors, this shows that a product
estimate at each time order gives the same estimate in the norms `J_q`. The proof rewrites the
left side as the sum of `(w_i u_i)(w_j v_j)` over the pairs with `i + j ≤ q`, which is a part of
the product on the right, and all terms are nonnegative. -/
theorem terminalTimeConvolution_le {T : ℝ} (hT : 0 < T) (q : ℕ) {u v : ℕ → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    (∑ n ∈ range (q + 1), terminalTimeJetWeight T n *
      (∑ i ∈ range (n + 1), (n.choose i : ℝ) * (u i * v (n - i)))) ≤
      (∑ i ∈ range (q + 1), terminalTimeJetWeight T i * u i) *
        (∑ j ∈ range (q + 1), terminalTimeJetWeight T j * v j) := by
  let a (i : ℕ) := terminalTimeJetWeight T i * u i
  let b (i : ℕ) := terminalTimeJetWeight T i * v i
  calc
    _ = ∑ n ∈ range (q + 1), ∑ p ∈ antidiagonal n, a p.1 * b p.2 := by
      refine sum_congr rfl fun n _ => ?_
      rw [mul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine sum_congr rfl fun i hi => ?_
      have h : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
      rw [← mul_assoc, terminalTimeJetWeight_mul_choose T h]
      dsimp only [a, b]
      ring
    _ ≤ _ := terminalTimeAntidiagonal_le q
      (fun i => mul_nonneg (terminalTimeJetWeight_pos hT i).le (hu i))
      (fun i => mul_nonneg (terminalTimeJetWeight_pos hT i).le (hv i))

namespace HierarchyTwistedProfile

variable {T : ℝ} {k : Vec3} {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Apply the spatial seminorm to each time derivative and then sum.
In particular an amplitude seminorm weights each differentiated slice by the
reciprocal amplitude, so the time derivative never acts on that weight.

For `T > 0`, an order `q` and a seminorm `N` on the profiles on the slab `[0, T]`, this is the
seminorm `f ↦ ∑_{i ≤ q} (Tⁱ / i!) N(∂ₜ^i f)`, where `∂ₜ^i f` is the time derivative of order `i` of
the profile at a fixed label and a fixed phase. With `N` the unweighted or the weighted norm of
Appendix D of the paper it is the norm `J_q` of the auxiliary note. All bounds for the time
derivatives of the profiles of a step are stated in these seminorms. -/
def timeJetSeminorm (hT : 0 < T) (q : ℕ) (N : Seminorm ℝ (HierarchyTwistedProfile T k E)) :
    Seminorm ℝ (HierarchyTwistedProfile T k E) :=
  Seminorm.of (fun f => ∑ i ∈ range (q + 1), terminalTimeJetWeight T i * N (timeJet hT i f))
    (fun f g => by
      simp only [map_add, ← sum_add_distrib, ← mul_add]
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (map_add_le_add N _ _)
        (terminalTimeJetWeight_pos hT i).le)
    (fun c f => by
      simp only [map_smul, map_smul_eq_mul, mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_left_comm])

/-- The value of the seminorm `timeJetSeminorm hT q N` at a profile `f` is the sum over `i ≤ q` of
`Tⁱ / i!` times `N` of the time derivative of order `i` of `f`. -/
@[simp] theorem timeJetSeminorm_apply (hT : 0 < T) (q : ℕ)
    (N : Seminorm ℝ (HierarchyTwistedProfile T k E)) (f : HierarchyTwistedProfile T k E) :
    timeJetSeminorm hT q N f =
      ∑ i ∈ range (q + 1), terminalTimeJetWeight T i * N (timeJet hT i f) := rfl

/-- At the time order zero the seminorm `timeJetSeminorm hT 0 N` is `N` itself. -/
@[simp] theorem timeJetSeminorm_zero (hT : 0 < T)
    (N : Seminorm ℝ (HierarchyTwistedProfile T k E)) (f : HierarchyTwistedProfile T k E) :
    timeJetSeminorm hT 0 N f = N f := by simp

/-- The seminorms `timeJetSeminorm hT q N` increase with the time order: for `p ≤ q` the one of
order `p` is at most the one of order `q`. -/
theorem timeJetSeminorm_mono (hT : 0 < T) {p q : ℕ} (hpq : p ≤ q)
    (N : Seminorm ℝ (HierarchyTwistedProfile T k E)) (f : HierarchyTwistedProfile T k E) :
    timeJetSeminorm hT p N f ≤ timeJetSeminorm hT q N f := by
  simp only [timeJetSeminorm_apply]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hpq))
    (fun i _ _ => mul_nonneg (terminalTimeJetWeight_pos hT i).le (apply_nonneg N _))

/-- The construction is monotone in the seminorm underneath: if `N ≤ M` as seminorms on the
profiles, then `timeJetSeminorm hT q N f ≤ timeJetSeminorm hT q M f` for every profile `f`. -/
theorem timeJetSeminorm_mono_seminorm (hT : 0 < T) (q : ℕ)
    {N M : Seminorm ℝ (HierarchyTwistedProfile T k E)} (hNM : N ≤ M)
    (f : HierarchyTwistedProfile T k E) :
    timeJetSeminorm hT q N f ≤ timeJetSeminorm hT q M f := by
  simp only [timeJetSeminorm_apply]
  exact sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (Seminorm.le_def.mp hNM _) (terminalTimeJetWeight_pos hT i).le

/-- Recovering a single time derivative costs precisely (i!T^{-i}).

For `T > 0`, `i ≤ q`, a seminorm `N` on the profiles and a profile `f`:
`N(∂ₜ^i f) ≤ i! · T^(-i) · J_q(f)`, with `J_q = timeJetSeminorm hT q N`. The auxiliary note uses
this when it passes from the norms `J_q` to bounds for single time derivatives of the Eulerian
fields. The proof keeps the term of index `i` of the sum that defines `J_q` and divides by its
weight. -/
theorem norm_timeJet_le (hT : 0 < T) {i q : ℕ} (hi : i ≤ q)
    (N : Seminorm ℝ (HierarchyTwistedProfile T k E)) (f : HierarchyTwistedProfile T k E) :
    N (timeJet hT i f) ≤ (i.factorial : ℝ) * T⁻¹ ^ i * timeJetSeminorm hT q N f := by
  have hterm : terminalTimeJetWeight T i * N (timeJet hT i f) ≤ timeJetSeminorm hT q N f := by
    rw [timeJetSeminorm_apply]
    exact single_le_sum (fun j _ => mul_nonneg (terminalTimeJetWeight_pos hT j).le
      (apply_nonneg N (timeJet hT j f))) (mem_range.mpr (Nat.lt_succ_of_le hi))
  have hw := terminalTimeJetWeight_pos hT i
  calc
    _ = (terminalTimeJetWeight T i)⁻¹ *
          (terminalTimeJetWeight T i * N (timeJet hT i f)) := by
      rw [← mul_assoc, inv_mul_cancel₀ hw.ne', one_mul]
    _ ≤ (terminalTimeJetWeight T i)⁻¹ * timeJetSeminorm hT q N f :=
      mul_le_mul_of_nonneg_left hterm (inv_nonneg.mpr hw.le)
    _ = _ := by simp [terminalTimeJetWeight, div_eq_mul_inv, mul_comm]

/-- A jetwise bound for a linear operation gives the identical bound
in the factorial time norm.

Let `f` and `g` be profiles with values in two spaces, with seminorms `N` and `M`, and let `C` be
a real number. If `M(∂ₜ^i g) ≤ C · N(∂ₜ^i f)` for every `i ≤ q`, then
`timeJetSeminorm hT q M g ≤ C · timeJetSeminorm hT q N f`. It is used for operations that commute
with the time derivative, such as a phase primitive or a derivative in the label. The proof
multiplies the hypothesis by the weight of the order `i` and sums. -/
theorem timeJetSeminorm_le_of_jetwise_le
    (hT : 0 < T) (q : ℕ) (N : Seminorm ℝ (HierarchyTwistedProfile T k E))
    (M : Seminorm ℝ (HierarchyTwistedProfile T k F))
    (f : HierarchyTwistedProfile T k E) (g : HierarchyTwistedProfile T k F) (C : ℝ)
    (h : ∀ i ≤ q, M (timeJet hT i g) ≤ C * N (timeJet hT i f)) :
    timeJetSeminorm hT q M g ≤ C * timeJetSeminorm hT q N f := by
  simp only [timeJetSeminorm_apply, mul_sum]
  exact sum_le_sum fun i hi => by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h i (Nat.lt_succ_iff.mp (mem_range.mp hi)))
      (terminalTimeJetWeight_pos hT i).le

/-- The time extension of a spatial bilinear norm bound has the same
multiplicative cost once the pointwise jet convolution is available.

Let `f`, `g`, `v` be profiles with seminorms `NE`, `NF`, `NG`, and let `C ≥ 0`. If for every `n ≤ q`
`NG(∂ₜ^n v) ≤ C · ∑_{i ≤ n} C(n, i) NE(∂ₜ^i f) NF(∂ₜ^(n-i) g)`, then
`timeJetSeminorm hT q NG v ≤ C · timeJetSeminorm hT q NE f · timeJetSeminorm hT q NF g`.

This is the statement of the auxiliary note that the product estimates of Appendix D of the
paper hold in the norms `J_q` with the same constants. The hypothesis is what the Leibniz rule in
time and a product estimate at fixed time orders give. The proof multiplies by the weights,
sums over `n ≤ q` and applies `terminalTimeConvolution_le`. -/
theorem timeJetSeminorm_bilinear_le_of_jetwise_le
    (hT : 0 < T) (q : ℕ) (NE : Seminorm ℝ (HierarchyTwistedProfile T k E))
    (NF : Seminorm ℝ (HierarchyTwistedProfile T k F))
    (NG : Seminorm ℝ (HierarchyTwistedProfile T k G))
    (f : HierarchyTwistedProfile T k E) (g : HierarchyTwistedProfile T k F)
    (v : HierarchyTwistedProfile T k G) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n ≤ q, NG (timeJet hT n v) ≤ C *
      ∑ i ∈ range (n + 1), (n.choose i : ℝ) *
        (NE (timeJet hT i f) * NF (timeJet hT (n - i) g))) :
    timeJetSeminorm hT q NG v ≤ C * (timeJetSeminorm hT q NE f * timeJetSeminorm hT q NF g) := by
  simp only [timeJetSeminorm_apply]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (terminalTimeConvolution_le hT q (fun i => apply_nonneg NE (timeJet hT i f))
      (fun i => apply_nonneg NF (timeJet hT i g))) hC)
  rw [mul_sum]
  exact sum_le_sum fun i hi => by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h i (Nat.lt_succ_iff.mp (mem_range.mp hi)))
      (terminalTimeJetWeight_pos hT i).le

end HierarchyTwistedProfile

end

end TorusEuler
