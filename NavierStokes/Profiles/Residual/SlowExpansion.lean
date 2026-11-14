/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Profiles.Axis.Regularity.Axisymmetric.Residual
import NavierStokes.Profiles.Similarity.Profile
import NavierStokes.Profiles.Radial.FluxResidual
import NavierStokes.Profiles.Axis.Regularity.Axisymmetric.LocalResidual
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CAS.ExactTactic
import CAS.CEGA

/-!
# Finite slow expansions and their physical residuals

The truncated slow expansion (5.1) of Section 5.1: velocity and pressure profiles are finite
sums `∑_{n ≤ N} q^(b + λ_n) f_n` with `λ_n = 2nh`. Products of finite sums are expanded order
by order. The terms of order above `N` and the last axial-viscosity term, which lands one order
up, are kept as explicit finite remainders. Setting the order-`n` coefficients to zero gives
the equations (5.3) to (5.6). SymLean's `cas` checks the angular and axial rows of the
radial-flux ansatz.

## Main definitions

* `SlowProfiles`: the coefficient sequences of (5.1).
* `slowVelocity`, `slowPressureField`: the truncated Cartesian fields.
* `angularCoefficient`, `axialCoefficient`, `pressureCoefficient`: the order-`n` rows.
* `truncationResidual`: the forcing left by truncation.

## Main results

* `angularCoefficient_eq_zero_iff`, `axialCoefficient_eq_zero_iff`: the rows (5.3) and (5.4).
* `navierStokesResidual_slowVelocity`: the Cartesian Navier–Stokes residual of the truncated
  field is a sum of the coefficient rows and `truncationResidual`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 5.1: the expansion (5.1) and the coefficient equations (5.3) to (5.6).
-/

noncomputable section

namespace NavierStokes.SlowExpansionResidual

open AxisymmetricFields
open SimilarityProfile (InnerProfile InnerPoint pullback partialX T Z)
open scoped BigOperators Topology ContDiff

/-- The paper's slow order `λ_n=2nh`. -/
def slowOrder (h : ℝ) (n : ℕ) : ℝ := 2 * (n : ℝ) * h

/-- `λ_0 = 0`. -/
@[simp] theorem slowOrder_zero (h : ℝ) : slowOrder h 0 = 0 := by simp [slowOrder]
/-- `λ_(i+j) = λ_i + λ_j`. -/
theorem slowOrder_add (h : ℝ) (i j : ℕ) :
    slowOrder h (i + j) = slowOrder h i + slowOrder h j := by cas
/-- `λ_(n+1) = λ_n + 2h`. -/
private theorem slowOrder_succ (h : ℝ) (n : ℕ) :
    slowOrder h (n + 1) = slowOrder h n + 2 * h := by cas

/-- The truncated series `∑_{n ≤ N} q^(b + λ_n) a_n`. -/
def finiteSeries (N : ℕ) (q h b : ℝ) (a : ℕ → ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), q ^ (b + slowOrder h n) * a n

/-- All index pairs `(i, j)` with `i, j ≤ N`. -/
noncomputable def pairs (N : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range (N + 1) ×ˢ Finset.range (N + 1)

/-- The Cauchy coefficient `∑_{i+j=n} K i j`. -/
def convolution (K : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ ij ∈ Finset.antidiagonal n, K ij.1 ij.2

/-- The weighted sum of pair interactions of total order above `N`. -/
def pairTail (N : ℕ) (w : ℕ → ℝ) (K : ℕ → ℕ → ℝ) : ℝ :=
  ∑ ij ∈ (pairs N).filter (fun ij ↦ N < ij.1 + ij.2), w (ij.1 + ij.2) * K ij.1 ij.2

/-- The shift `a_(n-1)`, with `a_(-1) = 0`. -/
noncomputable def previous (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => a n

/-- `previous a 0 = 0`. -/
@[simp] theorem previous_zero (a : ℕ → ℝ) : previous a 0 = 0 := rfl
/-- `previous a (n + 1) = a n`. -/
@[simp] theorem previous_succ (a : ℕ → ℝ) (n : ℕ) : previous a (n + 1) = a n := rfl

/-- Exact Cauchy product of two finite slow expansions. -/
private theorem finiteSeries_mul {q : ℝ} (hq : 0 < q) (N : ℕ) (h b c : ℝ) (a d : ℕ → ℝ) :
    finiteSeries N q h b a * finiteSeries N q h c d =
      ∑ ij ∈ pairs N, q ^ (b + c + slowOrder h (ij.1 + ij.2)) * (a ij.1 * d ij.2) := by
  unfold finiteSeries pairs
  rw [Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have he := Real.rpow_add hq (b + slowOrder h i) (c + slowOrder h j)
  rw [slowOrder_add, show b + c + (slowOrder h i + slowOrder h j) =
    (b + slowOrder h i) + (c + slowOrder h j) by ring, he]
  ring

/-- `finiteSeries` is additive in the coefficients. -/
private theorem finiteSeries_add (N : ℕ) (q h b : ℝ) (a d : ℕ → ℝ) :
    finiteSeries N q h b (fun n ↦ a n + d n) =
      finiteSeries N q h b a + finiteSeries N q h b d := by
  simp [finiteSeries, mul_add, Finset.sum_add_distrib]

/-- `finiteSeries` is homogeneous in the coefficients. -/
private theorem finiteSeries_scale (N : ℕ) (q h b c : ℝ) (a : ℕ → ℝ) :
    finiteSeries N q h b (fun n ↦ c * a n) = c * finiteSeries N q h b a := by
  unfold finiteSeries
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Multiplying by `q` raises the base exponent by one. -/
private theorem finiteSeries_mul_q {q : ℝ} (hq : 0 < q) (N : ℕ) (h b : ℝ) (a : ℕ → ℝ) :
    q * finiteSeries N q h b a = finiteSeries N q h (b + 1) a := by
  unfold finiteSeries
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show b + 1 + slowOrder h n = b + slowOrder h n + 1 by ring, Real.rpow_add_one hq.ne']
  ring

/-- The two radial diffusion terms combine into one series of exponent `b - 1`. -/
private theorem radialDiffusion_series {q : ℝ} (hq : 0 < q) (N : ℕ)
    (h b X m : ℝ) (a d : ℕ → ℝ) :
    2 * (q * X) * finiteSeries N q h (b - 2) d +
      2 * m * finiteSeries N q h (b - 1) a =
      finiteSeries N q h (b - 1) (fun n ↦ 2 * (X * d n + m * a n)) := by
  have hp := finiteSeries_mul_q hq N h (b - 2) d
  rw [show b - 2 + 1 = b - 1 by ring] at hp
  calc
    _ = 2 * X * (q * finiteSeries N q h (b - 2) d) +
        2 * m * finiteSeries N q h (b - 1) a := by ring
    _ = 2 * X * finiteSeries N q h (b - 1) d +
        2 * m * finiteSeries N q h (b - 1) a := by rw [hp]
    _ = _ := by
      rw [← finiteSeries_scale, ← finiteSeries_scale, ← finiteSeries_add]
      congr 1
      funext n
      ring

/-- Low convolution coefficients and the exact omitted pair interactions. -/
private theorem pair_sum_split (N : ℕ) (w : ℕ → ℝ) (K : ℕ → ℕ → ℝ) :
    (∑ ij ∈ pairs N, w (ij.1 + ij.2) * K ij.1 ij.2) =
      (∑ n ∈ Finset.range (N + 1), w n * convolution K n) + pairTail N w K := by
  have hlo : (∑ n ∈ Finset.range (N + 1), w n * convolution K n) =
      ∑ ij ∈ (pairs N).filter (fun ij ↦ ij.1 + ij.2 ≤ N), w (ij.1 + ij.2) * K ij.1 ij.2 := by
    calc
      _ = ∑ n ∈ Finset.range (N + 1),
          ∑ ij ∈ (pairs N).filter (fun ij ↦ ij.1 + ij.2 = n),
            w (ij.1 + ij.2) * K ij.1 ij.2 := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hs : (pairs N).filter (fun ij ↦ ij.1 + ij.2 = n) = Finset.antidiagonal n := by
          ext ij
          simp only [Finset.mem_filter, pairs, Finset.mem_product, Finset.mem_range,
            Finset.mem_antidiagonal]
          have := Finset.mem_range.mp hn
          omega
        rw [hs, convolution, Finset.mul_sum]
        exact Finset.sum_congr rfl fun ij hij ↦ by rw [Finset.mem_antidiagonal.mp hij]
      _ = _ := by
        rw [Finset.sum_fiberwise_eq_sum_filter]
        simp only [Finset.mem_range, Nat.lt_succ_iff]
  rw [hlo]
  unfold pairTail
  simpa only [not_le] using
    (Finset.sum_filter_add_sum_filter_not (pairs N) (fun ij ↦ ij.1 + ij.2 ≤ N)
      (fun ij ↦ w (ij.1 + ij.2) * K ij.1 ij.2)).symm

/-- An axial derivative raises slow order by one. The top-order term is kept as a
remainder. -/
private theorem shifted_sum (N : ℕ) (w a : ℕ → ℝ) :
    (∑ n ∈ Finset.range (N + 1), w (n + 1) * a n) =
      (∑ n ∈ Finset.range (N + 1), w n * previous a n) + w (N + 1) * a N := by
  induction N with
  | zero => simp
  | succ N ih =>
      simp only [Finset.sum_range_succ, previous_succ] at ih ⊢
      linarith

/-- The order-`n` coefficient `L_n + ∑_{i+j=n} K i j - A_(n-1)` of a truncated equation. -/
def recurrence (L : ℕ → ℝ) (K : ℕ → ℕ → ℝ) (A : ℕ → ℝ) (n : ℕ) : ℝ :=
  L n + convolution K n - previous A n

/-- Universal finite-order recurrence identity used by the angular, axial,
and radial-flux equations. -/
private theorem recurrence_truncation (N : ℕ) (w L A : ℕ → ℝ) (K : ℕ → ℕ → ℝ) :
    (∑ n ∈ Finset.range (N + 1), w n * L n) +
      (∑ ij ∈ pairs N, w (ij.1 + ij.2) * K ij.1 ij.2) -
      (∑ n ∈ Finset.range (N + 1), w (n + 1) * A n) =
    (∑ n ∈ Finset.range (N + 1), w n * recurrence L K A n) +
      pairTail N w K - w (N + 1) * A N := by
  rw [pair_sum_split, shifted_sum]
  simp only [recurrence, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- The linear part of the transport-diffusion coefficient: time derivative, radial diffusion
and source. -/
def transportLinear (X m : ℝ) (gt gx gxx source : ℕ → ℝ) (n : ℕ) : ℝ :=
  gt n - 2 * (X * gxx n + m * gx n) + source n

/-- The quadratic advection term of orders `i` and `j`. -/
def transportPair (X α : ℝ) (v u g gx gz : ℕ → ℝ) (i j : ℕ) : ℝ :=
  v i * (gx j + α * g j / X) + u i * gz j

/-- Scalar transport/diffusion for arbitrary finite jets, with all product
orders and the final shifted viscosity displayed exactly. -/
private theorem transport_series_identity {q X : ℝ} (hq : 0 < q) (hX : X ≠ 0)
    (N : ℕ) (h e α m : ℝ) (v u g gt gx gxx gz gzz source : ℕ → ℝ) :
    finiteSeries N q h (e - 1) gt +
      finiteSeries N q h 0 v * (finiteSeries N q h (e - 1) gx +
        α * (finiteSeries N q h e g / (q * X))) +
      finiteSeries N q h (-CoordinateAlgebra.A h) u *
        finiteSeries N q h (e - CoordinateAlgebra.D h) gz -
      (2 * (q * X) * finiteSeries N q h (e - 2) gxx +
        2 * m * finiteSeries N q h (e - 1) gx +
        finiteSeries N q h (e - 2 * CoordinateAlgebra.D h) gzz) +
      finiteSeries N q h (e - 1) source =
    finiteSeries N q h (e - 1)
      (recurrence (transportLinear X m gt gx gxx source) (transportPair X α v u g gx gz) gzz) +
      pairTail N (fun n ↦ q ^ (e - 1 + slowOrder h n)) (transportPair X α v u g gx gz) -
      q ^ (e - 1 + slowOrder h (N + 1)) * gzz N := by
  have hradial : finiteSeries N q h (e - 1) gx +
      α * (finiteSeries N q h e g / (q * X)) =
      finiteSeries N q h (e - 1) (fun n ↦ gx n + α * g n / X) := by
    unfold finiteSeries
    rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [show e + slowOrder h n = e - 1 + slowOrder h n + 1 by ring, Real.rpow_add_one hq.ne']
    field_simp
  have hv := finiteSeries_mul hq N h 0 (e - 1) v (fun n ↦ gx n + α * g n / X)
  simp only [zero_add] at hv
  have hu := finiteSeries_mul hq N h (-CoordinateAlgebra.A h)
    (e - CoordinateAlgebra.D h) u gz
  rw [show -CoordinateAlgebra.A h + (e - CoordinateAlgebra.D h) = e - 1 by
    unfold CoordinateAlgebra.A CoordinateAlgebra.D; ring] at hu
  have hzz : finiteSeries N q h (e - 2 * CoordinateAlgebra.D h) gzz =
      ∑ n ∈ Finset.range (N + 1), q ^ (e - 1 + slowOrder h (n + 1)) * gzz n :=
    Finset.sum_congr rfl fun n _ ↦ by
      rw [slowOrder_succ]
      congr 2
      unfold CoordinateAlgebra.D
      ring
  rw [hradial, hv, hu, radialDiffusion_series hq, hzz]
  change _ = (∑ n ∈ Finset.range (N + 1),
    q ^ (e - 1 + slowOrder h n) *
      recurrence (transportLinear X m gt gx gxx source) (transportPair X α v u g gx gz) gzz n) +
    _ - _
  rw [← recurrence_truncation]
  simp only [finiteSeries, transportLinear, transportPair, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- Ordinary directional derivative on physical profile space. -/
def derivativeAlong (v : ProfilePoint) (f : Profile) (p : ProfilePoint) : ℝ :=
  fderiv ℝ f p v

/-- Directional derivatives commute with finite sums. -/
theorem derivativeAlong_sum {ι : Type*} (s : Finset ι) (f : ι → Profile)
    (v p : ProfilePoint) (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) p) :
    derivativeAlong v (fun y ↦ ∑ i ∈ s, f i y) p =
      ∑ i ∈ s, derivativeAlong v (f i) p := by
  unfold derivativeAlong
  rw [fderiv_fun_sum hf, _root_.sum_apply]

/-- Finite sums commute with second directional derivatives under C² regularity. -/
private theorem secondAlong_sum {ι : Type*} (s : Finset ι) (f : ι → Profile)
    (v w p : ProfilePoint) (hf : ∀ i ∈ s, ContDiffAt ℝ 2 (f i) p) :
    derivativeAlong w (derivativeAlong v (fun y ↦ ∑ i ∈ s, f i y)) p =
      ∑ i ∈ s, derivativeAlong w (derivativeAlong v (f i)) p := by
  have hev : ∀ᶠ y in nhds p, ∀ i ∈ s, DifferentiableAt ℝ (f i) y := by
    rw [Finset.eventually_all]
    exact fun i hi ↦
      ((hf i hi).eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
  have he : derivativeAlong v (fun y ↦ ∑ i ∈ s, f i y) =ᶠ[nhds p]
      (fun y ↦ ∑ i ∈ s, derivativeAlong v (f i) y) :=
    hev.mono fun y hy ↦ derivativeAlong_sum s f v y hy
  change fderiv ℝ _ p w = _
  rw [he.fderiv_eq]
  exact derivativeAlong_sum s (fun i ↦ derivativeAlong v (f i)) w p
    (fun i hi ↦ (((hf i hi).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).differentiableAt (by norm_num))

/-- The truncated profile `∑_{n ≤ N} q^(b + λ_n) f_n(X, η)` in physical profile coordinates. -/
def finiteProfile (N : ℕ) (h b : ℝ) (f : ℕ → InnerProfile) : Profile :=
  fun p ↦ ∑ n ∈ Finset.range (N + 1), pullback h (b + slowOrder h n) (f n) p

/-- `finiteProfile` as a `finiteSeries` at the inner point. -/
theorem finiteProfile_value (N : ℕ) (h b : ℝ) (f : ℕ → InnerProfile) (p : ProfilePoint) :
    finiteProfile N h b f p = finiteSeries N (SimilarityProfile.q h p) h b
      (fun n ↦ f n (SimilarityProfile.inner h p)) := rfl

/-- A directional derivative acts termwise on a finite profile when it acts on each pullback
by an inner operator `D` that lowers the exponent by `k`. -/
private theorem derivativeAlong_finiteProfile (v : ProfilePoint) {h b k : ℝ} (hh : 0 < h)
    (hh1 : h < 1 / 2) (N : ℕ) (f : ℕ → InnerProfile) {p : ProfilePoint} (hp : p.1 < 1)
    (hf : ∀ n ≤ N, DifferentiableAt ℝ (f n) (SimilarityProfile.inner h p))
    (D : ℝ → InnerProfile → InnerProfile)
    (hD : ∀ c g, DifferentiableAt ℝ g (SimilarityProfile.inner h p) →
      derivativeAlong v (pullback h c g) p = pullback h (c - k) (D c g) p) :
    derivativeAlong v (finiteProfile N h b f) p =
      finiteProfile N h (b - k) (fun n ↦ D (b + slowOrder h n) (f n)) p := by
  have hf' (n) (hn : n ∈ Finset.range (N + 1)) := hf n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
  unfold finiteProfile
  rw [derivativeAlong_sum _ _ _ _ fun n hn ↦
    SimilarityProfile.pullback_differentiableAt hh hh1 hp (hf' n hn)]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [hD _ _ (hf' n hn), show b + slowOrder h n - k = b - k + slowOrder h n by ring]

/-- The second-order version of `derivativeAlong_finiteProfile`. -/
private theorem secondAlong_finiteProfile (v w : ProfilePoint) {h b k : ℝ} (hh : 0 < h)
    (hh1 : h < 1 / 2) (N : ℕ) (f : ℕ → InnerProfile) {p : ProfilePoint} (hp : p.1 < 1)
    (hf : ∀ n ≤ N, ContDiffAt ℝ 2 (f n) (SimilarityProfile.inner h p))
    (D : ℝ → InnerProfile → InnerProfile)
    (hD : ∀ c g, ContDiffAt ℝ 2 g (SimilarityProfile.inner h p) →
      derivativeAlong w (derivativeAlong v (pullback h c g)) p = pullback h (c - k) (D c g) p) :
    derivativeAlong w (derivativeAlong v (finiteProfile N h b f)) p =
      finiteProfile N h (b - k) (fun n ↦ D (b + slowOrder h n) (f n)) p := by
  have hf' (n) (hn : n ∈ Finset.range (N + 1)) := hf n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
  unfold finiteProfile
  rw [secondAlong_sum _ _ _ _ _ fun n hn ↦
    SimilarityProfile.pullback_smoothAt hh hh1 hp (hf' n hn)]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [hD _ _ (hf' n hn), show b + slowOrder h n - k = b - k + slowOrder h n by ring]

/-- The radial derivative of the finite profile, termwise through `∂_X`. -/
theorem partialS_finiteProfile {h b : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (N : ℕ) (f : ℕ → InnerProfile) {p : ProfilePoint} (hp : p.1 < 1)
    (hf : ∀ n ≤ N, DifferentiableAt ℝ (f n) (SimilarityProfile.inner h p)) :
    partialS (finiteProfile N h b f) p =
      finiteProfile N h (b - 1) (fun n ↦ partialX (f n)) p :=
  derivativeAlong_finiteProfile (0, (1, 0)) hh hh1 N f hp hf (fun _ ↦ partialX) fun _ _ hg ↦
    SimilarityProfile.partialS_pullback hh hh1 hp hg

/-- The axial derivative of the finite profile, termwise through `Z_(b+λ_n)`. -/
theorem partialZ_finiteProfile {h b : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (N : ℕ) (f : ℕ → InnerProfile) {p : ProfilePoint} (hp : p.1 < 1)
    (hf : ∀ n ≤ N, DifferentiableAt ℝ (f n) (SimilarityProfile.inner h p)) :
    partialZ (finiteProfile N h b f) p =
      finiteProfile N h (b - CoordinateAlgebra.D h)
        (fun n ↦ Z h (b + slowOrder h n) (f n)) p :=
  derivativeAlong_finiteProfile (0, (0, 1)) hh hh1 N f hp hf (Z h) fun _ _ hg ↦
    SimilarityProfile.partialZ_pullback hh hh1 hp hg

/-- The residual of a scalar transport-diffusion equation with advection `V`, `U`,
coefficient `α` of `G/s` and diffusion weight `m`. -/
def transportResidual (α m : ℝ) (V U G source : Profile) (p : ProfilePoint) : ℝ :=
  AxisymmetricResidual.partialT G p + V p * (partialS G p + α * (G p / p.2.1)) +
    U p * partialZ G p -
    (2 * p.2.1 * partialS (partialS G) p + 2 * m * partialS G p + partialZ (partialZ G) p) +
    source p

/-- The order-`n` recurrence coefficient of the transport residual of finite profiles. -/
def transportCoefficient (h e α m : ℝ) (v u f source : ℕ → InnerProfile)
    (n : ℕ) (w : InnerPoint) : ℝ :=
  recurrence
    (transportLinear w.1 m (fun j ↦ T h (e + slowOrder h j) (f j) w)
      (fun j ↦ partialX (f j) w) (fun j ↦ partialX (partialX (f j)) w) (fun j ↦ source j w))
    (transportPair w.1 α (fun j ↦ v j w) (fun j ↦ u j w) (fun j ↦ f j w)
      (fun j ↦ partialX (f j) w) (fun j ↦ Z h (e + slowOrder h j) (f j) w))
    (fun j ↦ Z2 h (e + slowOrder h j) (f j) w) n

/-- The remainder of the transport residual: pair interactions above order `N` and the
top axial-viscosity term. -/
def transportTail (N : ℕ) (q h e α : ℝ) (v u f : ℕ → InnerProfile) (w : InnerPoint) : ℝ :=
  pairTail N (fun n ↦ q ^ (e - 1 + slowOrder h n))
    (transportPair w.1 α (fun j ↦ v j w) (fun j ↦ u j w) (fun j ↦ f j w)
      (fun j ↦ partialX (f j) w) (fun j ↦ Z h (e + slowOrder h j) (f j) w)) -
    q ^ (e - 1 + slowOrder h (N + 1)) * Z2 h (e + slowOrder h N) (f N) w

/-- `q X = s`, the relation `X = s/q` of (4.1). -/
theorem q_mul_X {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : ProfilePoint} (hp : p.1 < 1) :
    SimilarityProfile.q h p * (SimilarityProfile.inner h p).1 = p.2.1 := by
  simp only [SimilarityProfile.inner, SimilarityProfile.X]
  field_simp [(SimilarityProfile.q_pos hh hh1 hp).ne']

/-- The transport residual of the finite profiles is the finite series of the recurrence
coefficients plus `transportTail`, computed from the derivatives of the profiles. -/
private theorem transport_finiteProfile {h e : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (N : ℕ) (α m : ℝ) (v u f source : ℕ → InnerProfile) {p : ProfilePoint}
    (hp : p.1 < 1) (hs : 0 < p.2.1)
    (hf : ∀ n ≤ N, ContDiffAt ℝ 2 (f n) (SimilarityProfile.inner h p)) :
    transportResidual α m (finiteProfile N h 0 v)
      (finiteProfile N h (-CoordinateAlgebra.A h) u) (finiteProfile N h e f)
      (finiteProfile N h (e - 1) source) p =
    finiteSeries N (SimilarityProfile.q h p) h (e - 1)
      (fun n ↦ transportCoefficient h e α m v u f source n (SimilarityProfile.inner h p)) +
    transportTail N (SimilarityProfile.q h p) h e α v u f (SimilarityProfile.inner h p) := by
  have hq := SimilarityProfile.q_pos hh hh1 hp
  have hX : (SimilarityProfile.inner h p).1 ≠ 0 := by
    change p.2.1 / SimilarityProfile.q h p ≠ 0
    exact div_ne_zero hs.ne' hq.ne'
  have hd : ∀ n ≤ N, DifferentiableAt ℝ (f n) (SimilarityProfile.inner h p) :=
    fun n hn ↦ (hf n hn).differentiableAt (by norm_num)
  have hSS : partialS (partialS (finiteProfile N h e f)) p =
      finiteProfile N h (e - 2) (fun n ↦ partialX (partialX (f n))) p :=
    secondAlong_finiteProfile (0, (1, 0)) (0, (1, 0)) hh hh1 N f hp hf
      (fun _ g ↦ partialX (partialX g))
      fun _ _ hg ↦ SimilarityProfile.partialS_partialS_pullback hh hh1 hp hg
  have hZZ : partialZ (partialZ (finiteProfile N h e f)) p =
      finiteProfile N h (e - 2 * CoordinateAlgebra.D h) (fun n ↦ Z2 h
        (e + slowOrder h n) (f n)) p :=
    secondAlong_finiteProfile (0, (0, 1)) (0, (0, 1)) hh hh1 N f hp hf (Z2 h)
      fun _ _ hg ↦ SimilarityProfile.partialZ_partialZ_pullback hh hh1 hp hg
  have hT : AxisymmetricResidual.partialT (finiteProfile N h e f) p =
      finiteProfile N h (e - 1) (fun n ↦ T h (e + slowOrder h n) (f n)) p :=
    derivativeAlong_finiteProfile (1, (0, 0)) hh hh1 N f hp hd (T h) fun _ _ hg ↦
      SimilarityProfile.partialT_pullback hh hh1 hp hg
  unfold transportResidual
  rw [hT, partialS_finiteProfile hh hh1 N f hp hd,
    partialZ_finiteProfile hh hh1 N f hp hd, hSS, hZZ]
  simp_rw [finiteProfile_value]
  rw [← q_mul_X hh hh1 hp]
  have hcalc := transport_series_identity hq hX N h e α m
    (fun n ↦ v n (SimilarityProfile.inner h p)) (fun n ↦ u n (SimilarityProfile.inner h p))
    (fun n ↦ f n (SimilarityProfile.inner h p))
    (fun n ↦ T h (e + slowOrder h n) (f n) (SimilarityProfile.inner h p))
    (fun n ↦ partialX (f n) (SimilarityProfile.inner h p))
    (fun n ↦ partialX (partialX (f n)) (SimilarityProfile.inner h p))
    (fun n ↦ Z h (e + slowOrder h n) (f n) (SimilarityProfile.inner h p))
    (fun n ↦ Z2 h (e + slowOrder h n) (f n) (SimilarityProfile.inner h p))
    (fun n ↦ source n (SimilarityProfile.inner h p))
  simpa only [transportCoefficient, transportTail, add_sub_assoc] using hcalc

/-- The finite profile is C² where its coefficients are. -/
private theorem finiteProfile_smoothAt {h e : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (N : ℕ) (f : ℕ → InnerProfile) {p : ProfilePoint} (hp : p.1 < 1)
    (hf : ∀ n ≤ N, ContDiffAt ℝ 2 (f n) (SimilarityProfile.inner h p)) :
    ContDiffAt ℝ 2 (finiteProfile N h e f) p :=
  ContDiffAt.sum fun n hn ↦ SimilarityProfile.pullback_smoothAt hh hh1 hp
    (hf n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)))

/-- Directional derivatives commute with scalar multiples. -/
private theorem derivativeAlong_scale (c : ℝ) {f : Profile} {p : ProfilePoint}
    (hf : DifferentiableAt ℝ f p) (v : ProfilePoint) :
    derivativeAlong v (fun y ↦ c * f y) p = c * derivativeAlong v f p := by
  unfold derivativeAlong
  rw [fderiv_const_mul hf]
  rfl

/-- Second directional derivatives commute with scalar multiples. -/
private theorem secondAlong_scale (c : ℝ) {f : Profile} {p : ProfilePoint}
    (hf : ContDiffAt ℝ 2 f p) (v w : ProfilePoint) :
    derivativeAlong w (derivativeAlong v (fun y ↦ c * f y)) p =
      c * derivativeAlong w (derivativeAlong v f) p := by
  have he : derivativeAlong v (fun y ↦ c * f y) =ᶠ[nhds p]
      (fun y ↦ c * derivativeAlong v f y) :=
    (hf.eventually (by simp)).mono fun y hy ↦ derivativeAlong_scale c (hy.differentiableAt
      (by norm_num)) v
  change fderiv ℝ _ p w = _
  rw [he.fderiv_eq]
  exact derivativeAlong_scale c
    (((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)) w

/-- The source-free transport residual is linear in the transported field. -/
private theorem transportResidual_scale (c α m : ℝ) (V U : Profile) {G : Profile} {p : ProfilePoint}
    (hG : ContDiffAt ℝ 2 G p) :
    transportResidual α m V U (fun y ↦ c * G y) (fun _ ↦ 0) p =
      c * transportResidual α m V U G (fun _ ↦ 0) p := by
  have hd := hG.differentiableAt (by norm_num)
  have h1 (v) := derivativeAlong_scale c hd v
  have h2 (v) := secondAlong_scale c hG v v
  unfold derivativeAlong at h1 h2
  unfold transportResidual AxisymmetricResidual.partialT partialS partialZ
  rw [h1, h1, h1, h2, h2]
  ring

/-- The angular exponent `b = -A - 1/2` of (5.3). -/
def angularExponent (h : ℝ) : ℝ := -CoordinateAlgebra.A h - 1 / 2
/-- The axial exponent `c = -A` of (5.4). -/
def axialExponent (h : ℝ) : ℝ := -CoordinateAlgebra.A h
/-- The pressure exponent `-2A` of (5.1). -/
def pressureExponent (h : ℝ) : ℝ := -2 * CoordinateAlgebra.A h

/-- The coefficient sequences `ϕ_n`, `U_n`, `V_n` and `Π_n` of (5.1). -/
structure SlowProfiles where
  /-- The angular coefficients `ϕ_n`. -/
  phi : ℕ → InnerProfile
  /-- The axial coefficients `U_n`. -/
  axial : ℕ → InnerProfile
  /-- The radial flux coefficients `V_n`. -/
  flux : ℕ → InnerProfile
  /-- The pressure coefficients `Π_n`. -/
  pressure : ℕ → InnerProfile

/-- The truncated radial flux `r u_r = ∑ q^(λ_n) V_n`. -/
def slowFlux (N : ℕ) (h : ℝ) (f : SlowProfiles) : Profile := finiteProfile N h 0 f.flux
/-- The truncated angular profile `C⁻¹ ∑ q^(-A-1/2+λ_n) ϕ_n`; the physical `u_θ` is `r` times
this. The factor `C⁻¹` is the inverse normalization of (5.1), so `C ≠ 0` is needed for
it to be meaningful. -/
def slowSwirl (N : ℕ) (h C : ℝ) (f : SlowProfiles) : Profile :=
  fun p ↦ C⁻¹ * finiteProfile N h (angularExponent h) f.phi p
/-- The truncated axial velocity `∑ q^(-A+λ_n) U_n`. -/
def slowAxial (N : ℕ) (h : ℝ) (f : SlowProfiles) : Profile :=
  finiteProfile N h (axialExponent h) f.axial
/-- The truncated pressure `∑ q^(-2A+λ_n) Π_n`. -/
def slowPressure (N : ℕ) (h : ℝ) (f : SlowProfiles) : Profile :=
  finiteProfile N h (pressureExponent h) f.pressure

/-- The pressure gradient term `Z_(-2A,n) Π_n` of (5.4). -/
def axialPressureSource (h : ℝ) (f : SlowProfiles) (n : ℕ) : InnerProfile :=
  Z h (pressureExponent h + slowOrder h n) (f.pressure n)

/-- The order-`n` coefficient of the angular equation (5.3). -/
def angularCoefficient (h : ℝ) (f : SlowProfiles) (n : ℕ) : InnerProfile :=
  transportCoefficient h (angularExponent h) 1 2 f.flux f.axial f.phi (fun _ _ ↦ 0) n
/-- The order-`n` coefficient of the axial equation (5.4). -/
def axialCoefficient (h : ℝ) (f : SlowProfiles) (n : ℕ) : InnerProfile :=
  transportCoefficient h (axialExponent h) 0 1 f.flux f.axial f.axial (axialPressureSource h f) n
/-- The radial acceleration coefficient `Ω_n` of (5.6). -/
def omegaCoefficient (h : ℝ) (f : SlowProfiles) (n : ℕ) : InnerProfile :=
  transportCoefficient h 0 (-(1 / 2)) 0 f.flux f.axial f.flux (fun _ _ ↦ 0) n
/-- The order-`n` coefficient of the pressure equation (5.5). It divides `Ω_(n-1)` by `2X`,
so it is meaningful for `X ≠ 0`. -/
def pressureCoefficient (h C : ℝ) (f : SlowProfiles) (n : ℕ) (w : InnerPoint) : ℝ :=
  partialX (f.pressure n) w - C⁻¹ ^ 2 * convolution (fun i j ↦ f.phi i w * f.phi j w) n +
    previous (fun j ↦ omegaCoefficient h f j w) n / (2 * w.1)

/-- The finite profile of the zero sequence is zero. -/
@[simp] private theorem finiteProfile_zero (N : ℕ) (h b : ℝ) :
    finiteProfile N h b (fun _ _ ↦ 0) = fun _ ↦ 0 := by
  funext p
  simp [finiteProfile, SimilarityProfile.pullback]

/-- The physical angular equation for the finite swirl expansion. -/
private theorem angular_finite_expansion {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (N : ℕ) (C : ℝ) (f : SlowProfiles) {p : ProfilePoint} (hp : p.1 < 1) (hs : 0 < p.2.1)
    (hf : ∀ n ≤ N, ContDiffAt ℝ 2 (f.phi n) (SimilarityProfile.inner h p)) :
    transportResidual 1 2 (slowFlux N h f) (slowAxial N h f) (slowSwirl N h C f) (fun _ ↦ 0) p =
      C⁻¹ * (finiteSeries N (SimilarityProfile.q h p) h (angularExponent h - 1)
        (fun n ↦ angularCoefficient h f n (SimilarityProfile.inner h p)) +
        transportTail N (SimilarityProfile.q h p) h (angularExponent h) 1
          f.flux f.axial f.phi (SimilarityProfile.inner h p)) := by
  unfold slowSwirl
  rw [transportResidual_scale C⁻¹ 1 2 _ _ (finiteProfile_smoothAt hh hh1 N f.phi hp hf)]
  have he := transport_finiteProfile (e := angularExponent h) hh hh1 N 1 2
    f.flux f.axial f.phi (fun _ _ ↦ 0) hp hs hf
  simpa only [finiteProfile_zero, slowFlux, slowAxial, axialExponent, angularCoefficient] using
    congrArg (fun z ↦ C⁻¹ * z) he

/-- The axial equation includes the complete axial pressure derivative. -/
private theorem axial_finite_expansion {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (N : ℕ) (f : SlowProfiles) {p : ProfilePoint} (hp : p.1 < 1) (hs : 0 < p.2.1)
    (hf : ∀ n ≤ N, ContDiffAt ℝ 2 (f.axial n) (SimilarityProfile.inner h p))
    (hπ : ∀ n ≤ N, DifferentiableAt ℝ (f.pressure n) (SimilarityProfile.inner h p)) :
    transportResidual 0 1 (slowFlux N h f) (slowAxial N h f) (slowAxial N h f)
      (partialZ (slowPressure N h f)) p =
    finiteSeries N (SimilarityProfile.q h p) h (axialExponent h - 1)
      (fun n ↦ axialCoefficient h f n (SimilarityProfile.inner h p)) +
      transportTail N (SimilarityProfile.q h p) h (axialExponent h) 0
        f.flux f.axial f.axial (SimilarityProfile.inner h p) := by
  have hpz := partialZ_finiteProfile (b := pressureExponent h) hh hh1 N f.pressure hp hπ
  rw [show pressureExponent h - CoordinateAlgebra.D h = axialExponent h - 1 by
    unfold pressureExponent axialExponent CoordinateAlgebra.A CoordinateAlgebra.D; ring] at hpz
  have he := transport_finiteProfile (e := axialExponent h) hh hh1 N 0 1
    f.flux f.axial f.axial (axialPressureSource h f) hp hs hf
  unfold transportResidual slowPressure
  rw [hpz]
  exact he

/-- The radial acceleration flux `Ω`, before centrifugal and pressure terms. -/
private theorem omega_finite_expansion {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (N : ℕ) (f : SlowProfiles) {p : ProfilePoint} (hp : p.1 < 1) (hs : 0 < p.2.1)
    (hf : ∀ n ≤ N, ContDiffAt ℝ 2 (f.flux n) (SimilarityProfile.inner h p)) :
    transportResidual (-(1 / 2)) 0 (slowFlux N h f) (slowAxial N h f) (slowFlux N h f)
      (fun _ ↦ 0) p =
    finiteSeries N (SimilarityProfile.q h p) h (-1)
      (fun n ↦ omegaCoefficient h f n (SimilarityProfile.inner h p)) +
      transportTail N (SimilarityProfile.q h p) h 0 (-(1 / 2))
        f.flux f.axial f.flux (SimilarityProfile.inner h p) := by
  simpa only [finiteProfile_zero, zero_sub, slowFlux, slowAxial, axialExponent,
    omegaCoefficient] using transport_finiteProfile (e := 0) hh hh1 N (-(1 / 2)) 0
      f.flux f.axial f.flux (fun _ _ ↦ 0) hp hs hf

/-- Scalar form of the pressure row: the radial balance splits into the order-`n` pressure
coefficients plus a finite remainder. -/
private theorem pressure_series_identity {q X : ℝ} (hq : 0 < q) (hX : X ≠ 0)
    (N : ℕ) (h C tail : ℝ) (phi px omega : ℕ → ℝ) :
    finiteSeries N q h (-1) omega + tail +
      2 * (q * X) * (finiteSeries N q h (pressureExponent h - 1) px -
        (C⁻¹ * finiteSeries N q h (angularExponent h) phi) ^ 2) =
    2 * X * finiteSeries N q h (pressureExponent h)
      (fun n ↦ px n - C⁻¹ ^ 2 * convolution (fun i j ↦ phi i * phi j) n +
        previous omega n / (2 * X)) +
      (tail + q ^ (pressureExponent h + slowOrder h (N + 1)) * omega N -
        2 * X * C⁻¹ ^ 2 * pairTail N (fun n ↦ q ^ (pressureExponent h + slowOrder h n))
          (fun i j ↦ phi i * phi j)) := by
  let conv := convolution (fun i j ↦ phi i * phi j)
  let ptail := pairTail N (fun n ↦ q ^ (pressureExponent h + slowOrder h n))
    (fun i j ↦ phi i * phi j)
  have hs : finiteSeries N q h (-1) omega =
      finiteSeries N q h (pressureExponent h) (previous omega) +
        q ^ (pressureExponent h + slowOrder h (N + 1)) * omega N := by
    have he : finiteSeries N q h (-1) omega =
        ∑ n ∈ Finset.range (N + 1), q ^ (pressureExponent h + slowOrder h (n + 1)) * omega n := by
      unfold finiteSeries
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [slowOrder_succ]
      congr 2
      unfold pressureExponent CoordinateAlgebra.A
      ring
    rw [he]
    exact shifted_sum N (fun n ↦ q ^ (pressureExponent h + slowOrder h n)) omega
  have hp := finiteSeries_mul_q hq N h (pressureExponent h - 1) px
  rw [show pressureExponent h - 1 + 1 = pressureExponent h by ring] at hp
  have hphi : q * (finiteSeries N q h (angularExponent h) phi) ^ 2 =
      finiteSeries N q h (pressureExponent h) conv + ptail := by
    rw [pow_two, finiteSeries_mul hq, Finset.mul_sum]
    have he : (∑ ij ∈ pairs N,
        q * (q ^ (angularExponent h + angularExponent h + slowOrder h (ij.1 + ij.2)) *
          (phi ij.1 * phi ij.2))) =
        ∑ ij ∈ pairs N, q ^ (pressureExponent h + slowOrder h (ij.1 + ij.2)) *
          (phi ij.1 * phi ij.2) := by
      refine Finset.sum_congr rfl fun ij _ ↦ ?_
      rw [show pressureExponent h + slowOrder h (ij.1 + ij.2) =
        angularExponent h + angularExponent h + slowOrder h (ij.1 + ij.2) + 1 by
          unfold angularExponent pressureExponent; ring, Real.rpow_add_one hq.ne']
      ring
    rw [he]
    exact pair_sum_split N (fun n ↦ q ^ (pressureExponent h + slowOrder h n))
      (fun i j ↦ phi i * phi j)
  have hlin : finiteSeries N q h (pressureExponent h)
      (fun n ↦ px n - C⁻¹ ^ 2 * conv n + previous omega n / (2 * X)) =
      finiteSeries N q h (pressureExponent h) px -
        C⁻¹ ^ 2 * finiteSeries N q h (pressureExponent h) conv +
        finiteSeries N q h (pressureExponent h) (previous omega) / (2 * X) := by
    simp only [finiteSeries, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  have key (A B : ℝ) :
      2 * (q * X) * (A - (C⁻¹ * B) ^ 2) = 2 * X * (q * A) - 2 * X * C⁻¹ ^ 2 * (q * B ^ 2) := by
    linarith
  change _ = 2 * X * finiteSeries N q h (pressureExponent h)
      (fun n ↦ px n - C⁻¹ ^ 2 * conv n + previous omega n / (2 * X)) +
      (tail + q ^ (pressureExponent h + slowOrder h (N + 1)) * omega N - 2 * X * C⁻¹ ^ 2 * ptail)
  rw [hs, key, hp, hphi, hlin]
  field_simp
  ring

/-- The finite remainder of the pressure row: the radial acceleration above order `N` and the
swirl pair interactions above order `N`. -/
def pressureTail (N : ℕ) (q h C : ℝ) (f : SlowProfiles) (w : InnerPoint) : ℝ :=
  transportTail N q h 0 (-(1 / 2)) f.flux f.axial f.flux w +
    q ^ (pressureExponent h + slowOrder h (N + 1)) * omegaCoefficient h f N w -
    2 * w.1 * C⁻¹ ^ 2 * pairTail N (fun n ↦ q ^ (pressureExponent h + slowOrder h n))
      (fun i j ↦ f.phi i w * f.phi j w)

/-- The pressure row (5.5), including the shifted radial acceleration (5.6) and
the finite pressure remainder. -/
private theorem pressure_finite_expansion {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (N : ℕ) (C : ℝ) (f : SlowProfiles) {p : ProfilePoint} (hp : p.1 < 1) (hs : 0 < p.2.1)
    (hv : ∀ n ≤ N, ContDiffAt ℝ 2 (f.flux n) (SimilarityProfile.inner h p))
    (hπ : ∀ n ≤ N, DifferentiableAt ℝ (f.pressure n) (SimilarityProfile.inner h p)) :
    RadialFluxResidual.fluxResidual (slowFlux N h f) (slowSwirl N h C f)
      (slowAxial N h f) (slowPressure N h f) p =
    2 * (SimilarityProfile.inner h p).1 *
      finiteSeries N (SimilarityProfile.q h p) h (pressureExponent h)
        (fun n ↦ pressureCoefficient h C f n (SimilarityProfile.inner h p)) +
      pressureTail N (SimilarityProfile.q h p) h C f (SimilarityProfile.inner h p) := by
  have hq := SimilarityProfile.q_pos hh hh1 hp
  have hX : (SimilarityProfile.inner h p).1 ≠ 0 := by
    change p.2.1 / SimilarityProfile.q h p ≠ 0
    exact div_ne_zero hs.ne' hq.ne'
  have hflux : RadialFluxResidual.fluxResidual (slowFlux N h f) (slowSwirl N h C f)
      (slowAxial N h f) (slowPressure N h f) p =
      transportResidual (-(1 / 2)) 0 (slowFlux N h f) (slowAxial N h f) (slowFlux N h f)
        (fun _ ↦ 0) p + 2 * p.2.1 *
        (partialS (slowPressure N h f) p - (slowSwirl N h C f p) ^ 2) := by
    unfold RadialFluxResidual.fluxResidual transportResidual
    ring
  rw [hflux, omega_finite_expansion hh hh1 N f hp hs hv]
  have hpS := partialS_finiteProfile (b := pressureExponent h) hh hh1 N f.pressure hp hπ
  change partialS (slowPressure N h f) p = _ at hpS
  rw [hpS]
  unfold slowSwirl
  simp_rw [finiteProfile_value]
  rw [← q_mul_X hh hh1 hp]
  exact pressure_series_identity hq hX N h C
    (transportTail N (SimilarityProfile.q h p) h 0 (-(1 / 2)) f.flux f.axial f.flux
      (SimilarityProfile.inner h p))
    (fun n ↦ f.phi n (SimilarityProfile.inner h p))
    (fun n ↦ partialX (f.pressure n) (SimilarityProfile.inner h p))
    (fun n ↦ omegaCoefficient h f n (SimilarityProfile.inner h p))

/-- The angular row (5.3). `previous` makes the missing order `-1` equal zero. -/
theorem angularCoefficient_eq_zero_iff (h : ℝ) (f : SlowProfiles)
    (n : ℕ) (w : InnerPoint) :
    angularCoefficient h f n w = 0 ↔
      2 * (w.1 * partialX (partialX (f.phi n)) w + 2 * partialX (f.phi n) w) =
        T h (angularExponent h + slowOrder h n) (f.phi n) w +
          convolution (fun i j ↦ f.flux i w *
              (partialX (f.phi j) w + f.phi j w / w.1) +
            f.axial i w * Z h (angularExponent h + slowOrder h j) (f.phi j) w) n -
          previous (fun j ↦ Z2 h (angularExponent h + slowOrder h j) (f.phi j) w) n := by
  unfold angularCoefficient transportCoefficient recurrence transportLinear transportPair
  simp only [one_mul, add_zero]
  constructor <;> intro he <;> linarith

/-- The axial row (5.4), including the pressure derivative and viscosity shift. -/
theorem axialCoefficient_eq_zero_iff (h : ℝ) (f : SlowProfiles)
    (n : ℕ) (w : InnerPoint) :
    axialCoefficient h f n w = 0 ↔
      2 * (w.1 * partialX (partialX (f.axial n)) w + partialX (f.axial n) w) =
        T h (axialExponent h + slowOrder h n) (f.axial n) w +
          convolution (fun i j ↦ f.flux i w * partialX (f.axial j) w +
            f.axial i w * Z h (axialExponent h + slowOrder h j) (f.axial j) w) n +
          Z h (pressureExponent h + slowOrder h n) (f.pressure n) w -
          previous (fun j ↦ Z2 h (axialExponent h + slowOrder h j) (f.axial j) w) n := by
  unfold axialCoefficient transportCoefficient recurrence transportLinear transportPair
    axialPressureSource
  simp only [zero_mul, zero_div, add_zero, one_mul]
  constructor <;> intro he <;> linarith

/-- The radial acceleration coefficient `Ω_n` of (5.6), which enters the pressure row (5.5). -/
theorem omegaCoefficient_eq (h : ℝ) (f : SlowProfiles) (n : ℕ) (w : InnerPoint) :
    omegaCoefficient h f n w =
      T h (slowOrder h n) (f.flux n) w +
        convolution (fun i j ↦ f.flux i w *
            (partialX (f.flux j) w - f.flux j w / (2 * w.1)) +
          f.axial i w * Z h (slowOrder h j) (f.flux j) w) n -
        2 * w.1 * partialX (partialX (f.flux n)) w -
        previous (fun j ↦ Z2 h (slowOrder h j) (f.flux j) w) n := by
  unfold omegaCoefficient transportCoefficient recurrence transportLinear transportPair
  simp only [zero_add, zero_mul, add_zero]
  have hk : (fun i j ↦ f.flux i w *
      (partialX (f.flux j) w + -(1 / 2 : ℝ) * f.flux j w / w.1) +
      f.axial i w * Z h (slowOrder h j) (f.flux j) w) =
      (fun i j ↦ f.flux i w *
        (partialX (f.flux j) w - f.flux j w / (2 * w.1)) +
        f.axial i w * Z h (slowOrder h j) (f.flux j) w) := by grind
  rw [hk]
  ring

/-- The angular coefficient in Cartesian coordinates has the opposite sign
because it multiplies `(y,-x,0)` in the residual formula. -/
private theorem residualAngular_radialB (V F U : Profile) {p : ProfilePoint} (hs : p.2.1 ≠ 0) :
    AxisymmetricResidual.residualAngular (RadialFluxResidual.radialB V) F U p =
      -transportResidual 1 2 V U F (fun _ ↦ 0) p := by
  cas [AxisymmetricResidual.residualAngular, AxisymmetricResidual.advectionAngular,
    AxisymmetricResidual.laplaceWeighted, RadialFluxResidual.radialB, transportResidual]

/-- The axial residual of the radial-flux ansatz is the axial transport residual. -/
private theorem residualAxial_radialB (V U P : Profile) {p : ProfilePoint} (hs : p.2.1 ≠ 0) :
    AxisymmetricResidual.residualAxial (RadialFluxResidual.radialB V) U P p =
      transportResidual 0 1 V U U (partialZ P) p := by
  cas [AxisymmetricResidual.residualAxial, AxisymmetricResidual.advectionAxial,
    AxisymmetricResidual.laplaceScalar, RadialFluxResidual.radialB, transportResidual]

/-- The truncated slow velocity field in Cartesian coordinates. -/
noncomputable def slowVelocity (N : ℕ) (h C : ℝ) (f : SlowProfiles) :
    ProblemStatement.VelocityField :=
  AxisymmetricResidual.velocity (RadialFluxResidual.radialB (slowFlux N h f))
    (slowSwirl N h C f) (slowAxial N h f)

/-- The truncated slow pressure field. -/
noncomputable def slowPressureField (N : ℕ) (h : ℝ) (f : SlowProfiles) :
    ProblemStatement.PressureField := AxisymmetricResidual.pressure (slowPressure N h f)

/-- Cartesian realization of the radial-flux and swirl ansatz. -/
theorem slowVelocity_components (N : ℕ) (h C : ℝ) (f : SlowProfiles)
    (t : ℝ) (x : ℝ^3) :
    slowVelocity N h C f (t, x) =
      AxisymmetricResidual.pack
        (x 0 * (slowFlux N h f (profilePoint t x) / (2 * radialEnergy x)) -
          x 1 * slowSwirl N h C f (profilePoint t x))
        (x 1 * (slowFlux N h f (profilePoint t x) / (2 * radialEnergy x)) +
          x 0 * slowSwirl N h C f (profilePoint t x))
        (slowAxial N h f (profilePoint t x)) := by
  ext i
  fin_cases i <;>
    simp [slowVelocity, AxisymmetricResidual.velocity, AxisymmetricResidual.componentX,
      AxisymmetricResidual.componentY, AxisymmetricResidual.lift, RadialFluxResidual.radialB,
      AxisymmetricResidual.pack, ProblemStatement.coordinateVector,
      profilePoint] <;> ring

/-- A series with vanishing coefficients up to order `N` is zero. -/
theorem finiteSeries_eq_zero (N : ℕ) (q h e : ℝ) (a : ℕ → ℝ)
    (ha : ∀ n ≤ N, a n = 0) : finiteSeries N q h e a = 0 := by
  unfold finiteSeries
  exact Finset.sum_eq_zero fun n hn ↦ by grind

/-- The expanded angular residual: coefficient series plus remainder. -/
noncomputable def angularExpansion (N : ℕ) (q h C : ℝ) (f : SlowProfiles)
    (w : InnerPoint) : ℝ :=
  C⁻¹ * (finiteSeries N q h (angularExponent h - 1) (fun n ↦ angularCoefficient h f n w) +
    transportTail N q h (angularExponent h) 1 f.flux f.axial f.phi w)

/-- The expanded axial residual: coefficient series plus remainder. -/
noncomputable def axialExpansion (N : ℕ) (q h : ℝ) (f : SlowProfiles)
    (w : InnerPoint) : ℝ :=
  finiteSeries N q h (axialExponent h - 1) (fun n ↦ axialCoefficient h f n w) +
    transportTail N q h (axialExponent h) 0 f.flux f.axial f.axial w

/-- The expanded radial-flux residual: pressure coefficient series plus remainder. -/
noncomputable def radialFluxExpansion (N : ℕ) (q h C : ℝ) (f : SlowProfiles)
    (w : InnerPoint) : ℝ :=
  2 * w.1 * finiteSeries N q h (pressureExponent h) (fun n ↦ pressureCoefficient h C f n w) +
    pressureTail N q h C f w

/-- Reconstruction of the full Cartesian Navier–Stokes residual of the
finite slow expansion. The derivatives on the left are the spatial and temporal
Fréchet derivatives of `ProblemStatement`. -/
theorem navierStokesResidual_slowVelocity {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (N : ℕ) (C : ℝ) (f : SlowProfiles) {t : ℝ} {x : ℝ^3}
    (ht : t < 1) (hs : 0 < radialEnergy x)
    (hv : ∀ n ≤ N, ContDiffAt ℝ 2 (f.flux n)
      (SimilarityProfile.inner h (profilePoint t x)))
    (hf : ∀ n ≤ N, ContDiffAt ℝ 2 (f.phi n)
      (SimilarityProfile.inner h (profilePoint t x)))
    (hu : ∀ n ≤ N, ContDiffAt ℝ 2 (f.axial n)
      (SimilarityProfile.inner h (profilePoint t x)))
    (hπ : ∀ n ≤ N, DifferentiableAt ℝ (f.pressure n)
      (SimilarityProfile.inner h (profilePoint t x))) :
    ProblemStatement.navierStokesResidual (slowVelocity N h C f) (slowPressureField N h f) t x =
      let q := SimilarityProfile.q h (profilePoint t x)
      let w := SimilarityProfile.inner h (profilePoint t x)
      AxisymmetricResidual.pack
        (x 0 * (radialFluxExpansion N q h C f w / (2 * radialEnergy x)) -
          x 1 * angularExpansion N q h C f w)
        (x 1 * (radialFluxExpansion N q h C f w / (2 * radialEnergy x)) +
          x 0 * angularExpansion N q h C f w)
        (axialExpansion N q h f w) := by
  have hV : ContDiffAt ℝ 2 (slowFlux N h f) (profilePoint t x) :=
    finiteProfile_smoothAt hh hh1 N f.flux ht hv
  have hF : ContDiffAt ℝ 2 (slowSwirl N h C f) (profilePoint t x) :=
    contDiffAt_const.mul (finiteProfile_smoothAt hh hh1 N f.phi ht hf)
  have hU : ContDiffAt ℝ 2 (slowAxial N h f) (profilePoint t x) :=
    finiteProfile_smoothAt hh hh1 N f.axial ht hu
  have hP : DifferentiableAt ℝ (slowPressure N h f) (profilePoint t x) :=
    DifferentiableAt.fun_sum fun n hn ↦ SimilarityProfile.pullback_differentiableAt hh hh1 ht
      (hπ n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)))
  have hB := RadialFluxResidual.contDiffAt_radialB hV hs.ne'
  have hR : AxisymmetricResidual.residualRadial (RadialFluxResidual.radialB (slowFlux N h f))
      (slowSwirl N h C f) (slowAxial N h f) (slowPressure N h f) (profilePoint t x) =
      radialFluxExpansion N (SimilarityProfile.q h (profilePoint t x)) h C f
        (SimilarityProfile.inner h (profilePoint t x)) / (2 * radialEnergy x) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) hs.ne')).2
    rw [mul_comm]
    exact (RadialFluxResidual.residualRadial_radialB _ _ _ hV hs).trans
      (pressure_finite_expansion hh hh1 N C f ht hs hv hπ)
  have hA : AxisymmetricResidual.residualAngular (RadialFluxResidual.radialB (slowFlux N h f))
      (slowSwirl N h C f) (slowAxial N h f) (profilePoint t x) =
      -angularExpansion N (SimilarityProfile.q h (profilePoint t x)) h C f
        (SimilarityProfile.inner h (profilePoint t x)) := by
    rw [residualAngular_radialB _ _ _ hs.ne']
    exact congrArg Neg.neg (angular_finite_expansion hh hh1 N C f ht hs hf)
  have hZ : AxisymmetricResidual.residualAxial (RadialFluxResidual.radialB (slowFlux N h f))
      (slowAxial N h f) (slowPressure N h f) (profilePoint t x) =
      axialExpansion N (SimilarityProfile.q h (profilePoint t x)) h f
        (SimilarityProfile.inner h (profilePoint t x)) := by
    rw [residualAxial_radialB _ _ _ hs.ne']
    exact axial_finite_expansion hh hh1 N f ht hs hu hπ
  have he := LocalAxisymmetricResidual.navierStokesResidual_velocity hB hF hU hP
  rw [hR, hA, hZ] at he
  unfold slowVelocity slowPressureField
  simpa only [mul_neg, sub_neg_eq_add, ← sub_eq_add_neg] using he

/-- The explicit forcing left by truncation once all retained coefficient
equations hold. This includes omitted quadratic interactions and the final
axial-viscosity and radial-acceleration terms. -/
noncomputable def truncationResidual (N : ℕ) (h C : ℝ) (f : SlowProfiles)
    (t : ℝ) (x : ℝ^3) : ℝ^3 :=
  let q := SimilarityProfile.q h (profilePoint t x)
  let w := SimilarityProfile.inner h (profilePoint t x)
  let R := pressureTail N q h C f w / (2 * radialEnergy x)
  let A := C⁻¹ * transportTail N q h (angularExponent h) 1 f.flux f.axial f.phi w
  let U := transportTail N q h (axialExponent h) 0 f.flux f.axial f.axial w
  AxisymmetricResidual.pack (x 0 * R - x 1 * A) (x 1 * R + x 0 * A) U

end NavierStokes.SlowExpansionResidual
