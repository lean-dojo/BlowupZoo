/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Construction.Scales.Recurrence

public import Euler.Construction.Parent.Renewal.Parameters
import Euler.Construction.Scales.Costs.PressureSeries

/-!
# Summable envelopes for geometric renewal

The coupling and tilt errors of each renewal are bounded by the fixed sequence
`renewalCost n = 3000/s_n + 3·10⁷ C_N C_F² · maximumError n`. The maximum error is the geometry
error cost for the constant coupling sequence `a = 2`, so its summability does not depend on the
couplings of later stages, which are not yet constructed. This envelope is a small series
(`renewal_series_small`), with any prescribed bound once the base scale `X` is large, and it bounds
the errors of a geometry at the present stage (`geometryErrors_le_renewalCost`). The activation cost
specification `activationCostSpec` controls the ratio `(C_F(1 + h_{n-1}) + e)/h_n`
(`activation_ratio_le`). In the paper this is the summability of the relative errors of `a` in §5.7,
bounded by a multiple of `x_j^(-4)`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.7.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 14 and 17.2.
-/

public section

noncomputable section

namespace Euler.ParentRenewalScale

open Set Real Filter Euler.Scale Euler.PacketMovingFrame Euler.PacketSourceScales
  Euler.PacketSourceScaleChoice Euler.PacketSourceScaleSequence Euler.PacketSourceScaleNormalForm
  Euler.PacketSourceScaleGuards Euler.PacketSourceScaleBounds Euler.PacketPressureScale
open scoped Topology

/-- The geometry error cost evaluated at the constant coupling sequence `2`. -/
def maximumError (J D : ℕ) (C c X : ℝ) : ℕ → ℝ :=
  geometryErrorCost J D C c X (fun _ ↦ 2)

/-- The constant `3·10⁷ · C_N · C_F²` in front of the maximum error. -/
def errorConstant (CF : ℝ) : ℝ := 30000000 * neighborStabilityConstant * CF ^ 2

/-- The renewal envelope `3000/s_n + errorConstant C_F · maximumError n`. -/
def renewalCost (J D : ℕ) (C c CF X : ℝ) (n : ℕ) : ℝ :=
  3000/scaleSequence J X n+errorConstant CF*maximumError J D C c X n

/-- The error constant is nonnegative. -/
theorem errorConstant_nonneg (CF : ℝ) : 0 ≤ errorConstant CF := by
  unfold errorConstant
  positivity [neighborStabilityConstant_pos]

/-- The maximum error is a small series with bound `δ`. -/
private theorem maximumError_series {J D : ℕ} {C c X δ : ℝ}
    (hb : NormalFormBounds J D C c X δ) : SmallSeries (maximumError J D C c X) δ :=
  hb.coefficient (fun _ ↦ 2) (fun _ ↦ by norm_num) (fun _ ↦ le_rfl)

/-- Consecutive scales at least double: `2 s_n ≤ s_{n+1}`. -/
private theorem scaleSequence_double (J : ℕ) (hJ : 2 ≤ J) (X : ℝ) (hX : 0 < X) (n : ℕ) :
    2*scaleSequence J X n ≤ scaleSequence J X (n+1) := by
  have hx := quadratic_growth_pos J (by omega) (scaleSequence J X) hX (scaleSequence_succ J X) n
  have hj : (2 : ℝ) ≤ (J+n : ℕ) := by exact_mod_cast (show 2 ≤ J+n by omega)
  have hs : (2 : ℝ) ≤ ((J+n : ℕ) : ℝ)^2 := by nlinarith only [hj]
  rw [scaleSequence_succ]
  exact mul_le_mul_of_nonneg_right hs hx.le

/-- The reciprocal scales decay geometrically: `1/s_n ≤ (1/X) 2^{-n}`. -/
private theorem reciprocal_geometric (J : ℕ) (hJ : 2 ≤ J) (X : ℝ) (hX : 0 < X) (n : ℕ) :
    1/scaleSequence J X n ≤ (1/X)*(1/2 : ℝ)^n := by
  have hx := quadratic_growth_pos J (by omega) (scaleSequence J X) hX (scaleSequence_succ J X)
  induction n with
  | zero => simp only [scaleSequence_zero,pow_zero,mul_one,le_refl]
  | succ n ih =>
    have hrec := one_div_le_one_div_of_le (by positivity [hx n] : 0 < 2*scaleSequence J X n)
      (scaleSequence_double J hJ X hX n)
    calc
      _ ≤ 1/(2*scaleSequence J X n) := hrec
      _ = (1/2)*(1/scaleSequence J X n) := by ring
      _ ≤ (1/2)*((1/X)*(1/2 : ℝ)^n) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by rw [pow_succ]; ring

/-- The reciprocal scales form a small series with bound `2/X`. -/
private theorem reciprocal_series (J : ℕ) (hJ : 2 ≤ J) (X : ℝ) (hX : 0 < X) :
    SmallSeries (fun n ↦ 1/scaleSequence J X n) (2/X) := by
  have hs : SmallSeries (fun n ↦ (1/X)*(1/2 : ℝ)^n) (2/X) := by
    refine ⟨fun n ↦ by positivity,summable_geometric_two.mul_left (1/X),?_⟩
    rw [tsum_mul_left,tsum_geometric_two]
    exact le_of_eq (by ring)
  apply hs.mono
  · intro n
    have hx := quadratic_growth_pos J (by omega) (scaleSequence J X) hX (scaleSequence_succ J X) n
    positivity
  · exact reciprocal_geometric J hJ X hX

/-- A nonnegative multiple of a small series is a small series. -/
private theorem scale_series {f : ℕ → ℝ} {δ : ℝ} (hf : SmallSeries f δ) (C : ℝ) (hC : 0 ≤ C) :
    SmallSeries (fun n ↦ C*f n) (C*δ) := by
  refine ⟨fun n ↦ mul_nonneg hC (hf.nonneg n),hf.summable.mul_left C,?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hf.total_le hC

/-- The renewal envelope is a small series with bound `6000/X + errorConstant C_F · δ`. -/
theorem renewal_series {J D : ℕ} (hJ : 2 ≤ J) {C c CF X δ : ℝ} (hX : 0 < X)
    (hb : NormalFormBounds J D C c X δ) :
    SmallSeries (renewalCost J D C c CF X) (6000/X+errorConstant CF*δ) := by
  have h := add_series (scale_series (reciprocal_series J hJ X hX) 3000 (by norm_num))
    (scale_series (maximumError_series hb) (errorConstant CF) (errorConstant_nonneg CF))
  convert h using 1
  · funext n
    unfold renewalCost
    ring
  · ring

/-- The renewal envelope is a small series with bound `η` once `12000/η ≤ X` and
`2(1 + errorConstant C_F) δ ≤ η`. Only the base scale is enlarged; the start index and the
cost specifications stay fixed. -/
theorem renewal_series_small {J D : ℕ} (hJ : 2 ≤ J) {C c CF X δ η : ℝ}
    (hX : 0 < X) (hδ : 0 ≤ δ) (hη : 0 < η) (hb : NormalFormBounds J D C c X δ)
    (hfloor : 12000 / η ≤ X) (hsmall : 2 * (1 + errorConstant CF) * δ ≤ η) :
    SmallSeries (renewalCost J D C c CF X) η := by
  have hf := (div_le_iff₀ hη).mp hfloor
  have hfirst : 6000/X ≤ η/2 := (div_le_iff₀ hX).mpr (by nlinarith only [hf])
  have hc : errorConstant CF*δ ≤ η/2 := by nlinarith only [hsmall,hδ]
  exact (renewal_series hJ hX hb).weaken (by linarith only [hfirst,hc])

/-- With the present coupling at most `2`, the geometry error satisfies
`error · Θ⁴⁰ ≤ C_F² · maximumError n`. -/
private theorem physical_error_le_maximum {ι : Type*} (G : PhysicalGeometryData ι)
    (J D : ℕ) (hJ : 1 ≤ J) (C c CF X a : ℝ) (hC : 1 ≤ C) (hCF : 1 ≤ CF)
    (hX : 1 ≤ X) (ha : a ≤ 2) (n : ℕ)
    (heps : G.ε = epsilon J X a n)
    (htheta : G.Θ ≤ sourceTheta J C (scaleSequence J X) n)
    (hG : G.G ≤ CF * (1 + olderShear J X n))
    (hd : G.d ≤ priorError J D X n + neighborError J D X c n) :
    G.error*G.Θ^40 ≤ CF^2*maximumError J D C c X n := by
  have hXp : 0 < X := zero_lt_one.trans_le hX
  have hx := quadratic_growth_one_le J hJ (scaleSequence J X) hX (scaleSequence_succ J X)
  have hthetaOne := (sourceTheta_bounds hJ hC hx n).1
  have htheta0 : 0 ≤ sourceTheta J C (scaleSequence J X) n := zero_le_one.trans hthetaOne
  have he : G.ε ≤ epsilon J X 2 n := by
    rw [heps]
    apply Real.sqrt_le_sqrt
    exact div_le_div_of_nonneg_right ha (previousShear_pos J hXp n).le
  have he0 : 0 ≤ epsilon J X 2 n := Real.sqrt_nonneg _
  have hmain : G.ε*G.Θ*(4*G.G)^2 ≤
      CF^2*(epsilon J X 2 n*sourceTheta J C (scaleSequence J X) n*
        (4*(1+olderShear J X n))^2) := by
    calc
      _ ≤ epsilon J X 2 n*sourceTheta J C (scaleSequence J X) n*
          (4*(CF*(1+olderShear J X n)))^2 :=
        mul_le_mul (mul_le_mul he htheta G.Theta_pos.le he0)
          (pow_le_pow_left₀ (by positivity [G.G_lower])
            (mul_le_mul_of_nonneg_left hG (by norm_num : (0 : ℝ) ≤ 4)) 2)
          (sq_nonneg _) (mul_nonneg he0 htheta0)
      _ = _ := by ring
  have hds : G.d ≤ CF^2*(priorError J D X n+neighborError J D X c n) :=
    hd.trans (le_mul_of_one_le_left (G.d_nonneg.trans hd) (one_le_pow₀ hCF))
  have herr : G.error ≤ CF^2*geometryError J D C c X (fun _ ↦ 2) n := by
    unfold PhysicalGeometryData.error geometryError
    dsimp only
    nlinarith only [hmain,hds]
  have hpow : G.Θ^40 ≤ sourceTheta J C (scaleSequence J X) n^60 :=
    (pow_le_pow_left₀ G.Theta_pos.le htheta 40).trans (pow_le_pow_right₀ hthetaOne (by omega))
  have hmax0 := geometryError_nonneg J D C c X (fun _ ↦ 2) n (zero_le_one.trans hC) hXp
  have hm := mul_le_mul herr hpow (pow_nonneg G.Theta_pos.le 40) (mul_nonneg (sq_nonneg CF) hmax0)
  simpa only [maximumError,geometryErrorCost,mul_assoc] using hm

/-- The polynomial part of the coupling error is at most `10 y`. -/
private theorem coupling_polynomial_le {ι : Type*} (G : PhysicalGeometryData ι) :
    G.y^4+G.σ^2*G.y^2+8*G.σ*G.y^3 ≤ 10*G.y := by
  have hy1 : G.y ≤ 1 := G.y_small.trans (by norm_num)
  have hs1 : G.σ ≤ 1 := G.sigma_small.trans (by norm_num)
  have hy2 : G.y^2 ≤ G.y := by nlinarith only [G.y_pos,hy1]
  have hy3 : G.y^3 ≤ G.y := by nlinarith
  have hy4 : G.y^4 ≤ G.y := by nlinarith
  have hs2 : G.σ^2 ≤ 1 := pow_le_one₀ G.sigma_pos.le hs1
  have h2 := mul_le_mul hs2 hy2 (sq_nonneg G.y) (by norm_num : (0 : ℝ) ≤ 1)
  have h3 := mul_le_mul hs1 hy3 (pow_nonneg G.y_pos.le 3) (by norm_num : (0 : ℝ) ≤ 1)
  nlinarith only [hy4,h2,h3]

/-- At the scheduled scales, the coupling and tilt errors of a geometry are at most the renewal
envelope. -/
theorem geometryErrors_le_renewalCost {ι : Type*} (G : PhysicalGeometryData ι)
    (J D : ℕ) (hJ : 2 ≤ J) (C c CF X a : ℝ) (hC : 1 ≤ C) (hCF : 1 ≤ CF)
    (hX : 1 ≤ X) (ha : a ≤ 2) (n : ℕ)
    (heps : G.ε = epsilon J X a n)
    (htheta : G.Θ ≤ sourceTheta J C (scaleSequence J X) n)
    (hG : G.G ≤ CF * (1 + olderShear J X n))
    (hd : G.d ≤ priorError J D X n + neighborError J D X c n)
    (hy : G.y = (scaleSequence J X (n + 1))⁻¹)
    (hsigma : G.σ * scaleSequence J X n ≤ 2) :
    G.couplingError ≤ renewalCost J D C c CF X n ∧
      G.tiltError ≤ renewalCost J D C c CF X n := by
  have hXp : 0 < X := zero_lt_one.trans_le hX
  have hx := quadratic_growth_pos J (by omega) (scaleSequence J X) hXp (scaleSequence_succ J X) n
  have hxx : scaleSequence J X n ≤ scaleSequence J X (n+1) :=
    (by linarith only [hx] : scaleSequence J X n ≤ 2*scaleSequence J X n).trans
      (scaleSequence_double J hJ X hXp n)
  have hy' : G.y ≤ 1/scaleSequence J X n := by
    rw [hy,← one_div]
    exact one_div_le_one_div_of_le hx hxx
  have hs : G.σ ≤ 2/scaleSequence J X n := (le_div_iff₀ hx).mpr hsigma
  have herr := physical_error_le_maximum G J D (by omega) C c CF X a hC hCF hX ha n
    heps htheta hG hd
  have hK : 0 ≤ 30000000 * neighborStabilityConstant := by
    positivity [neighborStabilityConstant_pos]
  have hm := mul_le_mul_of_nonneg_left herr hK
  have hnorm : 30000000 * neighborStabilityConstant * G.error * G.Θ ^ 40 ≤
      errorConstant CF*maximumError J D C c X n := by
    unfold errorConstant
    nlinarith only [hm]
  have hp := coupling_polynomial_le G
  have hyp := mul_le_mul_of_nonneg_left hy' (by norm_num : (0 : ℝ) ≤ 10)
  have hsp := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 1500)
  have hi : 0 ≤ 1/scaleSequence J X n := (one_div_pos.mpr hx).le
  constructor
  · unfold PhysicalGeometryData.couplingError renewalCost
    simp only [div_eq_mul_inv,one_mul] at hyp hi ⊢
    nlinarith only [hp,hyp,hnorm,hi]
  · unfold PhysicalGeometryData.tiltError renewalCost
    simp only [div_eq_mul_inv] at hsp ⊢
    nlinarith only [hsp,hnorm]

/-- An explicit cost specification for the next activation. The parent-square cost controls it
after multiplication by `2 C_F + 1`. -/
def activationCostSpec (CF : ℝ) (hCF : 1 ≤ CF) : CostSpec where
  d := 1
  B := 7
  N := 5
  a := 5
  b := 1
  c := 2
  C := 2*CF+1
  p := 0
  q := 0
  d_le_two := by norm_num
  a_lt_B := by norm_num
  a_le_N := by norm_num
  b_pos := zero_lt_one
  C_pos := by linarith

/-- The activation cost equals `(2 C_F + 1)` times the parent-square ratio. -/
private theorem activationCost_eq (J : ℕ) (CF : ℝ) (hCF : 1 ≤ CF) (x : ℕ → ℝ) (n : ℕ) :
    (activationCostSpec CF hCF).cost J x n=(2*CF+1)*parentSquareRatio J x n := by
  unfold parentSquareRatio
  rw [sourceParentSquareRatio_eq]
  simp only [activationCostSpec,CostSpec.cost,monomialCost,pow_zero,mul_one,one_mul]

/-- The ratio `(C_F(1 + h_{n-1}) + e)/h_n` is at most the activation cost for `e ≤ 1`. -/
private theorem activation_ratio_le {J D : ℕ} (hJ : 1 ≤ J) {C c CF X δ : ℝ}
    (hCF : 1 ≤ CF) (hX : 1 ≤ X) (hb : NormalFormBounds J D C c X δ)
    (e : ℝ) (he : e ≤ 1) (n : ℕ) :
    (CF*(1+previousShear J X n)+e)/shear J X n ≤
      (activationCostSpec CF hCF).cost J (scaleSequence J X) n := by
  have hp := one_le_previousShear J hJ X hX n
  have h1 : 1+previousShear J X n ≤ 2*(previousShear J X n)^2 := by nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 (zero_le_one.trans hCF)
  have he' : e ≤ (previousShear J X n)^2 := he.trans (one_le_pow₀ hp)
  have hn : CF*(1+previousShear J X n)+e ≤ (2*CF+1)*(previousShear J X n)^2 := by linarith
  have hd := div_le_div_of_nonneg_right hn (show 0 ≤ shear J X n from (Real.exp_pos _).le)
  have hb' := mul_le_mul_of_nonneg_left
    (parentRatio_le J hJ X (zero_lt_one.trans_le hX) hb.initial_shear n)
    (by positivity : 0 ≤ 2*CF+1)
  rw [activationCost_eq]
  have heq : (2*CF+1)*(previousShear J X n)^2/shear J X n=
      (2*CF+1)*((previousShear J X n)^2/shear J X n) := by ring
  rw [heq] at hd
  exact hd.trans hb'

/-- If the activation cost is a small series with bound `ζ`, then `C_F(1 + h_{n-1}) + e ≤ ζ h_n`. -/
theorem activation_smallness {J D : ℕ} (hJ : 1 ≤ J) {C c CF X δ ζ : ℝ}
    (hCF : 1 ≤ CF) (hX : 1 ≤ X) (hb : NormalFormBounds J D C c X δ)
    (hs : SmallSeries ((activationCostSpec CF hCF).cost J (scaleSequence J X)) ζ)
    (e : ℝ) (he : e ≤ 1) (n : ℕ) :
    CF*(1+previousShear J X n)+e ≤ ζ*shear J X n := by
  have h := (activation_ratio_le hJ hCF hX hb e he n).trans (hs.term_le n)
  exact (div_le_iff₀ (Real.exp_pos _)).mp h

end Euler.ParentRenewalScale
