/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Profiles.Axis.Coefficients.Space
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.Algebra
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.EReal.Inv
import Mathlib.Tactic.GCongr

/-!
# Evaluation of the complete axis coefficient space

An element of the space `Bρ` of Section B.2 is a sequence of coefficient functions `Fₙ(η)`. It is
evaluated as the profile `F(Y, η) = ∑ Yⁿ Fₙ(η)` on `|Y| < 20`, where the factor `20⁻ⁿ` in the weight
(B.4) gives geometric convergence. Every mixed derivative series is shown to converge before its
derivatives are identified, so the profile is smooth and its derivatives are the termwise series.
Evaluation at a point is a continuous linear functional.

## Main definitions

* `mixedSeries`: the series of `k` radial and `m` parameter derivatives of the profile.
* `profile`: the profile `F(Y, η) = ∑ Yⁿ Fₙ(η)` of an element of the axis space.

## Main results

* `mixedSeries_hasFDerivAt`: joint differentiation of every mixed derivative series.
* `profile_smooth`: the profile is smooth on the strip of radius `20`.
* `mixed_derivative_profile`: the mixed series is the mixed derivative of the profile.
* `mixedSeries_bound`, `mixedSeries_sub_bound`: the evaluated jets depend boundedly on the
  coefficient norm, uniformly on smaller radial intervals.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section B.2: the series `F = ∑ F_α(η) Y^α` and the norm (B.4); the proof of Proposition B.2: the
  evaluation of the series for `|Y| < 20`.
-/

public section

noncomputable section

open Set Filter
open scoped Topology ContDiff BigOperators
open NavierStokes.AxisCoefficientSpace NavierStokes.AxisWeightEstimates

namespace NavierStokes.AxisEvaluation

/-- The `k`-th derivative `n(n-1)⋯(n-k+1) Y^(n-k)` of `Yⁿ`. -/
@[expose] def polynomialJet (n k : ℕ) (Y : ℝ) : ℝ :=
  (n.descFactorial k : ℝ) * Y ^ (n - k)

/-- The `n`-th term of the `(k, m)` mixed derivative series: the polynomial jet times the parameter
jet. -/
@[expose] def term (I : Window) (ε : ℝ) (A : AxisSpace I ε) (k m n : ℕ) (p : ℝ × ℝ) : ℝ :=
  polynomialJet n k p.1 * jet I (weight ε) A.val n m p.2

/-- The `(k, m)` mixed derivative series, `k` radial and `m` parameter derivatives. -/
@[expose] def mixedSeries (I : Window) (ε : ℝ) (A : AxisSpace I ε) (k m : ℕ) (p : ℝ × ℝ) : ℝ :=
  ∑' n : ℕ, term I ε A k m n p

/-- The profile `F(Y, η) = ∑ Yⁿ Fₙ(η)` of an element of the axis space. -/
@[expose] def profile (I : Window) (ε : ℝ) (A : AxisSpace I ε) (p : ℝ × ℝ) : ℝ :=
  ∑' n : ℕ, p.1 ^ n * coefficient I (weight ε) A n p.2

/-- The zeroth mixed series is the profile. -/
theorem mixedSeries_zero (I : Window) (ε : ℝ) (A : AxisSpace I ε) :
    mixedSeries I ε A 0 0 = profile I ε A := by
  funext p
  simp [mixedSeries, profile, term, polynomialJet, coefficient]

/-- A deliberately simple polynomial-geometric majorant. -/
def majorant (ε C R : ℝ) (k m n : ℕ) : ℝ :=
  (C * (ε⁻¹) ^ m * (m.factorial : ℝ) * ((m : ℝ) + 1) ^ m) *
    (((n : ℝ) + 1) ^ (k + m) * (R / 20) ^ n)

/-- An explicit upper bound for the weight of (B.4). -/
private theorem weight_upper {ε : ℝ} (hε : 0 < ε) (n m : ℕ) :
    weight ε n m ≤ (1 / 20 : ℝ) ^ n * (ε⁻¹) ^ m * (m.factorial : ℝ) *
      (((m : ℝ) + 1) ^ m * ((n : ℝ) + 1) ^ m) := by
  have hchoose : ((n + m).choose m : ℝ) ≤ ((n : ℝ) + m) ^ m := by
    exact_mod_cast Nat.choose_le_pow (n + m) m
  have hnm : (n : ℝ) + m ≤ ((m : ℝ) + 1) * ((n : ℝ) + 1) := by nlinarith
  have hc : ((n + m).choose m : ℝ) ≤ ((m : ℝ) + 1) ^ m * ((n : ℝ) + 1) ^ m := by
    calc
      _ ≤ ((n : ℝ) + m) ^ m := hchoose
      _ ≤ (((m : ℝ) + 1) * ((n : ℝ) + 1)) ^ m := by gcongr
      _ = _ := mul_pow _ _ _
  have hden : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 * ((m : ℝ) + 1) ^ 2 := by
    have hn : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [show (0 : ℝ) ≤ n by positivity]
    have hm : (1 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith [show (0 : ℝ) ≤ m by positivity]
    nlinarith
  unfold weight
  calc
    _ ≤ (1 / 20 : ℝ) ^ n * (ε⁻¹) ^ m * (m.factorial : ℝ) * ((n + m).choose m : ℝ) := by
      apply (div_le_iff₀ (by positivity)).mpr
      have hn : 0 ≤ (1 / 20 : ℝ) ^ n * (ε⁻¹) ^ m * (m.factorial : ℝ) *
          ((n + m).choose m : ℝ) := by positivity
      nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)

/-- The polynomial jets are bounded by `(n + 1)^k Rⁿ` on `|Y| ≤ R`. -/
theorem polynomialJet_bound {R Y : ℝ} (hR : 1 ≤ R) (hY : |Y| ≤ R) (n k : ℕ) :
    |polynomialJet n k Y| ≤ ((n : ℝ) + 1) ^ k * R ^ n := by
  have hd : (n.descFactorial k : ℝ) ≤ ((n : ℝ) + 1) ^ k := by
    have hdn : (n.descFactorial k : ℝ) ≤ (n : ℝ) ^ k := by
      exact_mod_cast Nat.descFactorial_le_pow n k
    exact hdn.trans (by gcongr; linarith)
  have hp : |Y| ^ (n - k) ≤ R ^ n := by
    calc
      _ ≤ R ^ (n - k) := by gcongr
      _ ≤ R ^ n := pow_le_pow_right₀ hR (Nat.sub_le n k)
  simp only [polynomialJet, abs_mul,
    abs_of_nonneg (show (0 : ℝ) ≤ n.descFactorial k by positivity), abs_pow]
  exact mul_le_mul hd hp (by positivity) (by positivity)

/-- Each mixed series term is bounded by the majorant for `|Y| ≤ R`. -/
private theorem term_bound (I : Window) {ε R : ℝ} (hε : 0 < ε) (hR : 1 ≤ R)
    (A : AxisSpace I ε) (k m n : ℕ) {p : ℝ × ℝ} (hp : |p.1| ≤ R) :
    ‖term I ε A k m n p‖ ≤ majorant ε ‖A‖ R k m n := by
  have hj : |jet I (weight ε) A.val n m p.2| ≤ weight ε n m * ‖A‖ := by
    simpa only [abs_of_pos (weight_pos hε n m)] using abs_jet_le I (weight ε) A n m p.2
  rw [term, Real.norm_eq_abs, abs_mul]
  calc
    _ ≤ (((n : ℝ) + 1) ^ k * R ^ n) * (weight ε n m * ‖A‖) :=
      mul_le_mul (polynomialJet_bound hR hp n k) hj (abs_nonneg _)
        (mul_nonneg (by positivity) (pow_nonneg (by linarith) _))
    _ ≤ (((n : ℝ) + 1) ^ k * R ^ n) *
      (((1 / 20 : ℝ) ^ n * (ε⁻¹) ^ m * (m.factorial : ℝ) *
        (((m : ℝ) + 1) ^ m * ((n : ℝ) + 1) ^ m)) * ‖A‖) := by
      gcongr
      exact weight_upper hε n m
    _ = _ := by
      unfold majorant
      simp only [pow_add, div_pow, one_pow]
      ring

/-- The majorant is summable in the degree for `1 ≤ R < 20`. -/
private theorem summable_majorant {ε C R : ℝ} (hR : 1 ≤ R) (hR20 : R < 20) (k m : ℕ) :
    Summable (majorant ε C R k m) := by
  have hr : 0 < R / 20 := by positivity
  have hr1 : ‖R / 20‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hr]; linarith
  have hs : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (k + m) * (R / 20) ^ (n + 1)) :=
    (summable_pow_mul_geometric_of_norm_lt_one (k + m) hr1).comp_injective
      (show Function.Injective (fun n : ℕ ↦ n + 1) by intro n j hj; exact Nat.add_right_cancel hj)
  have ht : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (k + m) * (R / 20) ^ n) := by
    simpa only [Nat.cast_add, Nat.cast_one, pow_succ, mul_assoc,
      mul_inv_cancel₀ hr.ne', mul_one] using hs.mul_right (R / 20)⁻¹
  exact ht.mul_left _

/-- The mixed series terms are summable for `|Y| ≤ R < 20`. -/
private theorem summable_term (I : Window) {ε R : ℝ} (hε : 0 < ε)
    (hR : 1 ≤ R) (hR20 : R < 20) (A : AxisSpace I ε) (k m : ℕ)
    {p : ℝ × ℝ} (hp : |p.1| ≤ R) : Summable (fun n ↦ term I ε A k m n p) :=
  .of_norm_bounded (summable_majorant hR hR20 k m) (fun n ↦ term_bound I hε hR A k m n hp)

/-- The open region `|Y| < R` times the open parameter interval. -/
@[expose] def strip (I : Window) (R : ℝ) : Set (ℝ × ℝ) :=
  Ioo (-R) R ×ˢ Ioo I.left I.right

/-- The strip is open. -/
theorem strip_isOpen (I : Window) (R : ℝ) : IsOpen (strip I R) :=
  isOpen_Ioo.prod isOpen_Ioo

/-- The linear form `(a, b) ↦ ua + vb` on the plane. -/
def linearForm (u v : ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  u • ContinuousLinearMap.fst ℝ ℝ ℝ + v • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- Joint differentiation of every mixed derivative series. -/
private theorem mixedSeries_hasFDerivAt (I : Window) {ε : ℝ} (hε : 0 < ε)
    (A : AxisSpace I ε) (k m : ℕ) {p : ℝ × ℝ} (hp : p ∈ strip I 20) :
    HasFDerivAt (mixedSeries I ε A k m)
      (linearForm (mixedSeries I ε A (k + 1) m p) (mixedSeries I ε A k (m + 1) p)) p := by
  have hmax : max 1 |p.1| < 20 := max_lt (by norm_num) (abs_lt.mpr hp.1)
  obtain ⟨R, hRp, hR20⟩ := exists_between hmax
  have hR : 1 ≤ R := (le_max_left 1 |p.1|).trans hRp.le
  have hpR : |p.1| ≤ R := (le_max_right 1 |p.1|).trans hRp.le
  -- Each term has the two next terms as its partial derivatives.
  have hterm : ∀ n (x : ℝ × ℝ), x ∈ strip I R → HasFDerivAt (term I ε A k m n)
      (linearForm (term I ε A (k + 1) m n x) (term I ε A k (m + 1) n x)) x := by
    intro n x hx
    have hpoly : HasDerivAt (polynomialJet n k) (polynomialJet n (k + 1) x.1) x.1 := by
      change HasDerivAt (fun y : ℝ ↦ (n.descFactorial k : ℝ) * y ^ (n - k)) _ x.1
      convert! (hasDerivAt_pow (n - k) x.1).const_mul (n.descFactorial k : ℝ) using 1
      simp only [polynomialJet, Nat.descFactorial_succ, Nat.cast_mul]
      rw [show n - (k + 1) = n - k - 1 by omega]
      ring
    have hy := hpoly.comp_hasFDerivAt x (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have hη := (hasDerivAt_jet_interior I (weight ε) A n m hx.2).comp_hasFDerivAt x
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    change HasFDerivAt (fun x : ℝ × ℝ ↦ polynomialJet n k x.1 * jet I (weight ε) A.val n m x.2) _ x
    convert! hy.mul hη using 1
    apply ContinuousLinearMap.ext
    intro v
    simp [linearForm, term]
    ring
  -- The linear form `(a, b) ↦ ua + vb` has norm at most `|u| + |v|`.
  have hform : ∀ u v : ℝ, ‖linearForm u v‖ ≤ |u| + |v| := by
    intro u v
    apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (abs_nonneg _) (abs_nonneg _))
    intro x
    calc
      ‖linearForm u v x‖ = |u * x.1 + v * x.2| := rfl
      _ ≤ |u| * ‖x.1‖ + |v| * ‖x.2‖ := by
        simpa only [abs_mul, Real.norm_eq_abs] using abs_add_le (u * x.1) (v * x.2)
      _ ≤ |u| * ‖x‖ + |v| * ‖x‖ := by gcongr; exacts [norm_fst_le x, norm_snd_le x]
      _ = (|u| + |v|) * ‖x‖ := by ring
  have hu := (summable_majorant (ε := ε) (C := ‖A‖) hR hR20 (k + 1) m).add
    (summable_majorant (ε := ε) (C := ‖A‖) hR hR20 k (m + 1))
  have hd := hasFDerivAt_tsum_of_isPreconnected (f := fun n ↦ term I ε A k m n)
    (f' := fun n x ↦ linearForm (term I ε A (k + 1) m n x) (term I ε A k (m + 1) n x))
    hu (strip_isOpen I R) (isPreconnected_Ioo.prod isPreconnected_Ioo) hterm
    (fun n x hx ↦ (hform _ _).trans (add_le_add
      (term_bound I hε hR A (k + 1) m n (abs_lt.mpr hx.1).le)
      (term_bound I hε hR A k (m + 1) n (abs_lt.mpr hx.1).le)))
    (show p ∈ strip I R from ⟨abs_lt.mp ((le_max_right 1 |p.1|).trans_lt hRp), hp.2⟩)
    (summable_term I hε hR hR20 A k m hpR)
    (show p ∈ strip I R from ⟨abs_lt.mp ((le_max_right 1 |p.1|).trans_lt hRp), hp.2⟩)
  have hs₁ := summable_term I hε hR hR20 A (k + 1) m hpR
  have hs₂ := summable_term I hε hR hR20 A k (m + 1) hpR
  have hsum : (∑' n, linearForm (term I ε A (k + 1) m n p) (term I ε A k (m + 1) n p)) =
      linearForm (mixedSeries I ε A (k + 1) m p) (mixedSeries I ε A k (m + 1) p) := by
    unfold linearForm mixedSeries
    rw [Summable.tsum_add (hs₁.smul_const _) (hs₂.smul_const _),
      hs₁.tsum_smul_const, hs₂.tsum_smul_const]
  rwa [hsum] at hd

/-- The evaluated profile is jointly smooth. This is a consequence of the
proved derivative equations, not an assumed property of the infinite sum: by induction on `r`,
every mixed series is `C^r`, since its derivative is the linear form of the next two. -/
theorem mixedSeries_smooth (I : Window) {ε : ℝ} (hε : 0 < ε)
    (A : AxisSpace I ε) (k m : ℕ) {p : ℝ × ℝ} (hp : p ∈ strip I 20) :
    ContDiffAt ℝ ∞ (mixedSeries I ε A k m) p := by
  refine contDiffAt_infty.mpr fun r ↦ ?_
  induction r generalizing k m p with
  | zero =>
      refine contDiffAt_zero.mpr ⟨strip I 20, (strip_isOpen I 20).mem_nhds hp, ?_⟩
      intro x hx
      exact (mixedSeries_hasFDerivAt I hε A k m hx).continuousAt.continuousWithinAt
  | succ r ih =>
      apply contDiffAt_succ_iff_hasFDerivAt.mpr
      refine ⟨fun x ↦ linearForm (mixedSeries I ε A (k + 1) m x)
        (mixedSeries I ε A k (m + 1) x), ?_, ?_⟩
      · exact ⟨strip I 20, (strip_isOpen I 20).mem_nhds hp,
          fun x hx ↦ mixedSeries_hasFDerivAt I hε A k m hx⟩
      · exact ((ih (k + 1) m hp).smul contDiffAt_const).add
          ((ih k (m + 1) hp).smul contDiffAt_const)

/-- The profile is smooth on the strip of radius `20`. -/
theorem profile_smooth (I : Window) {ε : ℝ} (hε : 0 < ε)
    (A : AxisSpace I ε) : ContDiffOn ℝ ∞ (profile I ε A) (strip I 20) := by
  rw [← mixedSeries_zero]
  intro p hp
  exact (mixedSeries_smooth I hε A 0 0 hp).contDiffWithinAt

/-- The radial derivative of a mixed series is the next radial mixed series. -/
theorem mixedSeries_hasDerivAt_Y (I : Window) {ε : ℝ} (hε : 0 < ε)
    (A : AxisSpace I ε) (k m : ℕ) {Y η : ℝ}
    (hY : Y ∈ Ioo (-20 : ℝ) 20) (hη : η ∈ Ioo I.left I.right) :
    HasDerivAt (fun y ↦ mixedSeries I ε A k m (y, η))
      (mixedSeries I ε A (k + 1) m (Y, η)) Y := by
  have hd := mixedSeries_hasFDerivAt I hε A k m (p := (Y, η)) ⟨hY, hη⟩
  simpa [linearForm, Function.comp_def] using hd.comp_hasDerivAt Y
    ((hasDerivAt_id Y).prodMk (hasDerivAt_const Y η))

/-- The parameter derivative of a mixed series is the next parameter mixed series. -/
theorem mixedSeries_hasDerivAt_eta (I : Window) {ε : ℝ} (hε : 0 < ε)
    (A : AxisSpace I ε) (k m : ℕ) {Y η : ℝ}
    (hY : Y ∈ Ioo (-20 : ℝ) 20) (hη : η ∈ Ioo I.left I.right) :
    HasDerivAt (fun x ↦ mixedSeries I ε A k m (Y, x))
      (mixedSeries I ε A k (m + 1) (Y, η)) η := by
  have hd := mixedSeries_hasFDerivAt I hε A k m (p := (Y, η)) ⟨hY, hη⟩
  simpa [linearForm, Function.comp_def] using hd.comp_hasDerivAt η
    ((hasDerivAt_const η Y).prodMk (hasDerivAt_id η))

/-- Iterated radial derivatives of a mixed series shift its radial index. -/
theorem iteratedDeriv_Y (I : Window) {ε : ℝ} (hε : 0 < ε)
    (A : AxisSpace I ε) (k m r : ℕ) {Y η : ℝ}
    (hY : Y ∈ Ioo (-20 : ℝ) 20) (hη : η ∈ Ioo I.left I.right) :
    iteratedDeriv r (fun y ↦ mixedSeries I ε A k m (y, η)) Y =
      mixedSeries I ε A (k + r) m (Y, η) := by
  induction r generalizing Y with
  | zero => simp
  | succ r ih =>
      rw [iteratedDeriv_succ]
      have heq : (iteratedDeriv r (fun y ↦ mixedSeries I ε A k m (y, η))) =ᶠ[𝓝 Y]
          (fun y ↦ mixedSeries I ε A (k + r) m (y, η)) := by
        filter_upwards [Ioo_mem_nhds hY.1 hY.2] with y hy
        exact ih hy
      rw [heq.deriv_eq, (mixedSeries_hasDerivAt_Y I hε A (k + r) m hY hη).deriv]
      simp only [Nat.add_assoc]

/-- Iterated parameter derivatives of a mixed series shift its parameter index. -/
theorem iteratedDeriv_eta (I : Window) {ε : ℝ} (hε : 0 < ε)
    (A : AxisSpace I ε) (k m r : ℕ) {Y η : ℝ}
    (hY : Y ∈ Ioo (-20 : ℝ) 20) (hη : η ∈ Ioo I.left I.right) :
    iteratedDeriv r (fun x ↦ mixedSeries I ε A k m (Y, x)) η =
      mixedSeries I ε A k (m + r) (Y, η) := by
  induction r generalizing η with
  | zero => simp
  | succ r ih =>
      rw [iteratedDeriv_succ]
      have heq : (iteratedDeriv r (fun x ↦ mixedSeries I ε A k m (Y, x))) =ᶠ[𝓝 η]
          (fun x ↦ mixedSeries I ε A k (m + r) (Y, x)) := by
        filter_upwards [Ioo_mem_nhds hη.1 hη.2] with x hx
        exact ih hx
      rw [heq.deriv_eq, (mixedSeries_hasDerivAt_eta I hε A k (m + r) hY hη).deriv]
      simp only [Nat.add_assoc]

/-- The series is the mixed derivative of the evaluated profile. -/
theorem mixed_derivative_profile (I : Window) {ε : ℝ} (hε : 0 < ε)
    (A : AxisSpace I ε) (k m : ℕ) {Y η : ℝ}
    (hY : Y ∈ Ioo (-20 : ℝ) 20) (hη : η ∈ Ioo I.left I.right) :
    iteratedDeriv m (fun x ↦ iteratedDeriv k (fun y ↦ profile I ε A (y, x)) Y) η =
      ∑' n : ℕ, (n.descFactorial k : ℝ) * Y ^ (n - k) *
        jet I (weight ε) A.val n m η := by
  rw [← mixedSeries_zero]
  have heq :
      (fun x ↦ iteratedDeriv k (fun y ↦ mixedSeries I ε A 0 0 (y, x)) Y) =ᶠ[𝓝 η]
        (fun x ↦ mixedSeries I ε A k 0 (Y, x)) := by
    filter_upwards [Ioo_mem_nhds hη.1 hη.2] with x hx
    simpa only [Nat.zero_add] using iteratedDeriv_Y I hε A 0 0 k hY hx
  rw [heq.iteratedDeriv_eq m, iteratedDeriv_eta I hε A k 0 m hY hη]
  simp only [Nat.zero_add, mixedSeries, term, polynomialJet]

/-- The majorant series with unit norm, a uniform bound for the `(k, m)` jets on `|Y| ≤ R`. -/
def jetBound (ε R : ℝ) (k m : ℕ) : ℝ := ∑' n : ℕ, majorant ε 1 R k m n

/-- The jet bound is nonnegative. -/
theorem jetBound_nonneg {ε R : ℝ} (hε : 0 < ε) (hR : 1 ≤ R) (k m : ℕ) :
    0 ≤ jetBound ε R k m := by cas

/-- The evaluated mixed derivatives depend boundedly on the coefficient
space norm, uniformly on every smaller radial interval. -/
theorem mixedSeries_bound (I : Window) {ε R : ℝ} (hε : 0 < ε)
    (hR : 1 ≤ R) (hR20 : R < 20) (A : AxisSpace I ε) (k m : ℕ)
    {p : ℝ × ℝ} (hp : |p.1| ≤ R) :
    ‖mixedSeries I ε A k m p‖ ≤ jetBound ε R k m * ‖A‖ := by
  calc
    _ ≤ ∑' n : ℕ, majorant ε ‖A‖ R k m n :=
      tsum_of_norm_bounded (summable_majorant hR hR20 k m).hasSum
        (fun n ↦ term_bound I hε hR A k m n hp)
    _ = jetBound ε R k m * ‖A‖ := by
      have he : (fun n ↦ majorant ε ‖A‖ R k m n) =
          (fun n ↦ ‖A‖ * majorant ε 1 R k m n) := by
        funext n
        unfold majorant
        ring
      rw [he, tsum_mul_left, mul_comm]
      rfl

/-- Absolute convergence holds at every point of the radius-20 domain. -/
theorem mixedSeries_summable (I : Window) {ε : ℝ} (hε : 0 < ε)
    (A : AxisSpace I ε) (k m : ℕ) {p : ℝ × ℝ} (hp : |p.1| < 20) :
    Summable (fun n ↦ term I ε A k m n p) :=
  summable_term I hε (le_max_left 1 |p.1|) (max_lt (by norm_num) hp) A k m
    (le_max_right 1 |p.1|)

/-- The profile is the sum of its radial series for `|Y| < 20`. -/
theorem profile_hasSum (I : Window) {ε : ℝ} (hε : 0 < ε)
    (A : AxisSpace I ε) {p : ℝ × ℝ} (hp : |p.1| < 20) :
    HasSum (fun n : ℕ ↦ p.1 ^ n * coefficient I (weight ε) A n p.2) (profile I ε A p) := by
  simpa only [term, polynomialJet, Nat.descFactorial_zero, Nat.cast_one, Nat.sub_zero,
    one_mul, coefficient, mixedSeries, profile] using (mixedSeries_summable I hε A 0 0 hp).hasSum

/-- Mixed series are additive in the element for `|Y| < 20`. -/
theorem mixedSeries_add (I : Window) {ε : ℝ} (hε : 0 < ε)
    (A B : AxisSpace I ε) (k m : ℕ) {p : ℝ × ℝ} (hp : |p.1| < 20) :
    mixedSeries I ε (A + B) k m p = mixedSeries I ε A k m p + mixedSeries I ε B k m p := by
  simp only [mixedSeries, term, Submodule.coe_add, jet_add, mul_add]
  exact (mixedSeries_summable I hε A k m hp).tsum_add (mixedSeries_summable I hε B k m hp)

/-- Mixed series are homogeneous in the element. -/
theorem mixedSeries_smul (I : Window) (ε c : ℝ)
    (A : AxisSpace I ε) (k m : ℕ) (p : ℝ × ℝ) :
    mixedSeries I ε (c • A) k m p = c * mixedSeries I ε A k m p := by
  simp only [mixedSeries, term, Submodule.coe_smul, jet_smul, mul_left_comm _ c, tsum_mul_left]

/-- Mixed series commute with subtraction for `|Y| < 20`. -/
theorem mixedSeries_sub (I : Window) {ε : ℝ} (hε : 0 < ε)
    (A B : AxisSpace I ε) (k m : ℕ) {p : ℝ × ℝ} (hp : |p.1| < 20) :
    mixedSeries I ε (A - B) k m p = mixedSeries I ε A k m p - mixedSeries I ε B k m p := by
  simp only [mixedSeries, term, Submodule.coe_sub, jet_sub, mul_sub]
  exact (mixedSeries_summable I hε A k m hp).tsum_sub (mixedSeries_summable I hε B k m hp)

/-- Norm convergence in the coefficient space controls every evaluated jet
uniformly throughout a smaller radial interval. -/
theorem mixedSeries_sub_bound (I : Window) {ε R : ℝ} (hε : 0 < ε)
    (hR : 1 ≤ R) (hR20 : R < 20) (A B : AxisSpace I ε) (k m : ℕ)
    {p : ℝ × ℝ} (hp : |p.1| ≤ R) :
    ‖mixedSeries I ε A k m p - mixedSeries I ε B k m p‖ ≤
      jetBound ε R k m * ‖A - B‖ := by
  calc
    _ = ‖mixedSeries I ε (A - B) k m p‖ := by
      rw [mixedSeries_sub I hε A B k m (hp.trans_lt hR20)]
    _ ≤ _ := mixedSeries_bound I hε hR hR20 (A - B) k m hp

end NavierStokes.AxisEvaluation
