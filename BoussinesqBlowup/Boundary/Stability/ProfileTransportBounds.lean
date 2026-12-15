module

public import BoussinesqBlowup.Boundary.Stability.NonlinearVanishing
public import BoussinesqBlowup.Boundary.FiniteRank.RemainderBound
public import BoussinesqBlowup.Boundary.Interfaces.Certificates
import PDE.Analysis.Calculus.HolderProduct
import PDE.Fluid.Boussinesq.VorticityStream.OriginJets
import PDE.Fluid.Incompressible.HalfPlane.StreamSize

/-!
# Qualitative bounds on the frozen transport

## Motivation
Why do the components of the transport grow at most linearly from the axis and wall?

## The idea
The second derivatives of the stream are bounded by decay. The velocity components vanish on the
respective boundaries. The mean value theorem bounds each component by its own coordinate.

## Main results
* `FrozenProfile.Spec.exists_numericalTransport_bounds` (all): the coordinate and gradient bounds.
* `FrozenProfile.Spec.exists_abs_numericalVelocityDeriv_le` (all): decay and Lipschitz bounds.

## Relations
`FrozenProfile.Spec.numericalStream_decay` supplies the derivative bounds. Both the one-point
damping floor and the Euler far-field Hölder estimates use the resulting transport estimates.

## What stays open
These finite bounds do not establish any quantitative stability margin.
-/

@[expose] public noncomputable section

open Set Filter Boussinesq PDE IncompressibleFlow
open scoped ENNReal Topology

namespace Boussinesq.BoundaryBlowup

private theorem toLp_eq_add (a b : ℝ) :
    (!₂[a, b] : ℝ^2) = a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp

/-- **The mean value theorem towards the vertical axis**: a function `C¹` on the closed upper
half-plane that vanishes at `(0, x₂)` is `x₁` times its horizontal derivative at a point
`(s x₁, x₂)` with `0 < s < 1`, for `x` in the open quadrant. -/
theorem exists_eq_mul_partialDerivWithin_zero {Φ : ℝ^2 → ℝ} (hΦ : ContDiffOn ℝ 1 Φ {y | 0 ≤ y 1})
    {x : ℝ^2} (hx : x ∈ quadrant) (h0 : Φ !₂[0, x 1] = 0) :
    ∃ s ∈ Ioo (0 : ℝ) 1, Φ x = x 0 * partialDerivWithin 0 Φ {y | 0 ≤ y 1} !₂[s * x 0, x 1] := by
  set γ : ℝ → ℝ^2 := fun s ↦ !₂[s, x 1] with hγ
  have hγ' : ∀ s, γ s = s • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1 :=
    fun s ↦ toLp_eq_add s (x 1)
  have hup : ∀ s, γ s ∈ upperHalfPlane := fun s ↦ by
    change 0 < (γ s) 1; simpa [γ] using hx.2
  have hmem : ∀ s, γ s ∈ {y : ℝ^2 | 0 ≤ y 1} := fun s ↦
    Boussinesq.upperHalfPlane_subset_closed (hup s)
  have hH : ∀ s, {y : ℝ^2 | 0 ≤ y 1} ∈ 𝓝 (γ s) := fun s ↦
    FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem (hup s)
  have hd : ∀ s, HasDerivAt (fun r ↦ Φ (γ r)) (partialDerivWithin 0 Φ {y | 0 ≤ y 1} (γ s)) s := by
    intro s
    have hdiff : DifferentiableAt ℝ Φ (γ s) :=
      ((hΦ.differentiableOn one_ne_zero) (γ s) (hmem s)).differentiableAt (hH s)
    have hg : HasDerivAt γ (EuclideanSpace.single 0 1) s := by
      have : γ = fun r ↦ r • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1 :=
        funext hγ'
      rw [this]
      simpa using ((hasDerivAt_id s).smul_const
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const
        (x 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    have := hdiff.hasFDerivAt.comp_hasDerivAt s hg
    rw [PDE.partialDerivWithin_of_mem_nhds 0 (hH s)]
    exact this
  have hc : Continuous (fun r ↦ Φ (γ r)) := by
    refine hΦ.continuousOn.comp_continuous ?_ hmem
    exact (continuous_id.smul continuous_const).add continuous_const |>.congr fun s ↦ (hγ' s).symm
  have hx0 := hx.1
  obtain ⟨c, hc', hcd⟩ := exists_hasDerivAt_eq_slope (fun r ↦ Φ (γ r))
    (fun r ↦ partialDerivWithin 0 Φ {y | 0 ≤ y 1} (γ r)) hx0 hc.continuousOn
    fun s _ ↦ hd s
  have hγx : γ (x 0) = x := by ext i; fin_cases i <;> simp [γ]
  have hγ0 : γ 0 = !₂[0, x 1] := rfl
  refine ⟨c / x 0, ⟨div_pos hc'.1 hx0, (div_lt_one hx0).2 hc'.2⟩, ?_⟩
  rw [div_mul_cancel₀ _ hx0.ne']
  change Φ x = x 0 * partialDerivWithin 0 Φ {y | 0 ≤ y 1} (γ c)
  rw [hcd, hγx, hγ0, h0, sub_zero, sub_zero, mul_div_cancel₀ _ hx0.ne']

/-- **The mean value theorem towards the boundary**: a function `C¹` on the closed upper
half-plane that vanishes at `(x₁, 0)` is `x₂` times its vertical derivative at a point
`(x₁, s x₂)` with `0 < s < 1`, for `x` in the open quadrant. -/
theorem exists_eq_mul_partialDerivWithin_one {Φ : ℝ^2 → ℝ} (hΦ : ContDiffOn ℝ 1 Φ {y | 0 ≤ y 1})
    {x : ℝ^2} (hx : x ∈ quadrant) (h0 : Φ !₂[x 0, 0] = 0) :
    ∃ s ∈ Ioo (0 : ℝ) 1, Φ x = x 1 * partialDerivWithin 1 Φ {y | 0 ≤ y 1} !₂[x 0, s * x 1] := by
  set γ : ℝ → ℝ^2 := fun s ↦ !₂[x 0, s] with hγ
  have hγ' : ∀ s, γ s = x 0 • EuclideanSpace.single 0 1 + s • EuclideanSpace.single 1 1 :=
    fun s ↦ toLp_eq_add (x 0) s
  have hup : ∀ s, 0 < s → γ s ∈ upperHalfPlane := fun s hs ↦ by
    change 0 < (γ s) 1; simpa [γ] using hs
  have hmem : ∀ s, 0 ≤ s → γ s ∈ {y : ℝ^2 | 0 ≤ y 1} := fun s hs ↦ by
    change 0 ≤ (γ s) 1; simpa [γ] using hs
  have hd : ∀ s, 0 < s →
      HasDerivAt (fun r ↦ Φ (γ r)) (partialDerivWithin 1 Φ {y | 0 ≤ y 1} (γ s)) s := by
    intro s hs
    have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem (hup s hs)
    have hdiff : DifferentiableAt ℝ Φ (γ s) :=
      ((hΦ.differentiableOn one_ne_zero) (γ s) (hmem s hs.le)).differentiableAt hH
    have hg : HasDerivAt γ (EuclideanSpace.single 1 1) s := by
      have : γ = fun r ↦ x 0 • EuclideanSpace.single 0 1 + r • EuclideanSpace.single 1 1 :=
        funext hγ'
      rw [this]
      simpa using ((hasDerivAt_id s).smul_const
        (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add
        (x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have := hdiff.hasFDerivAt.comp_hasDerivAt s hg
    rw [PDE.partialDerivWithin_of_mem_nhds 1 hH]
    exact this
  have hγc : Continuous γ :=
    (continuous_const.add (continuous_id.smul continuous_const)).congr fun s ↦ (hγ' s).symm
  have hc : ContinuousOn (fun r ↦ Φ (γ r)) (Icc 0 (x 1)) :=
    hΦ.continuousOn.comp hγc.continuousOn fun s hs ↦ hmem s hs.1
  have hx1 := hx.2
  obtain ⟨c, hc', hcd⟩ := exists_hasDerivAt_eq_slope (fun r ↦ Φ (γ r))
    (fun r ↦ partialDerivWithin 1 Φ {y | 0 ≤ y 1} (γ r)) hx1 hc fun s hs ↦ hd s hs.1
  have hγx : γ (x 1) = x := by ext i; fin_cases i <;> simp [γ]
  have hγ0 : γ 0 = !₂[x 0, 0] := rfl
  refine ⟨c / x 1, ⟨div_pos hc'.1 hx1, (div_lt_one hx1).2 hc'.2⟩, ?_⟩
  rw [div_mul_cancel₀ _ hx1.ne']
  change Φ x = x 1 * partialDerivWithin 1 Φ {y | 0 ≤ y 1} (γ c)
  rw [hcd, hγx, hγ0, h0, sub_zero, sub_zero, mul_div_cancel₀ _ hx1.ne']

namespace FrozenProfile.Spec

variable {P : FrozenProfile}

/-- `φ̄^N` vanishes on the vertical half-axis, by its oddness in `x₀`. -/
theorem numericalStream_axis (hP : P.Spec) {q : ℝ^2} (hq0 : q 0 = 0) (hq1 : 0 ≤ q 1) :
    P.numericalStream q = 0 := by
  have hr : PDE.Common.coordinateReflection (0 : Fin 2) q = q := by
    ext j
    fin_cases j
    · simp [PDE.Common.coordinateReflection_apply_same, hq0]
    · simp [PDE.Common.coordinateReflection_apply_of_ne]
  have h := hP.numericalStream_odd q hq1
  rw [hr] at h
  linarith

/-- The components of `ū^N = (-∂₁φ̄^N, ∂₀φ̄^N)` are `C¹` on the closed upper half-plane, since
`φ̄^N` is `C⁴` there. -/
theorem contDiffOn_numericalVelocity (hP : P.Spec) (l : Fin 2) :
    ContDiffOn ℝ 1 (fun y ↦ P.numericalVelocity y l) {y | 0 ≤ y 1} := by
  have hU : UniqueDiffOn ℝ {y : ℝ^2 | 0 ≤ y 1} := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1
  have hφ : ContDiffOn ℝ 4 P.numericalStream {y | 0 ≤ y 1} :=
    hP.numericalStream_regular.contDiffOn
  fin_cases l
  · have h := (hφ.partialDerivWithin (m := 1) 1 hU (by norm_num)).neg
    refine h.congr fun y _ ↦ ?_
    simp [FrozenProfile.numericalVelocity]
  · have h := hφ.partialDerivWithin (m := 1) 0 hU (by norm_num)
    refine h.congr fun y _ ↦ ?_
    simp [FrozenProfile.numericalVelocity]

/-- The horizontal component `ū^N₀ = -∂₁φ̄^N` vanishes on the open vertical half-axis: `φ̄^N`
vanishes on the axis (`numericalStream_axis`), so does its derivative along it. -/
theorem numericalVelocity_axis (hP : P.Spec) {t : ℝ} (ht : 0 < t) :
    P.numericalVelocity !₂[0, t] 0 = 0 := by
  have hφ : ContDiffOn ℝ 4 P.numericalStream {y | 0 ≤ y 1} :=
    hP.numericalStream_regular.contDiffOn
  have hp : (0 : ℝ) ≤ (!₂[0, t] : ℝ^2) 1 := by simpa using ht.le
  simp only [FrozenProfile.numericalVelocity, PiLp.toLp_apply, Matrix.cons_val_zero, neg_eq_zero]
  exact partialDerivWithin_eq_zero_of_ray 1 hp ((hφ.differentiableOn (by norm_num)) _ hp)
    fun s hs ↦ hP.numericalStream_axis (by simp) (by simp; linarith)

/-- **The second and third derivatives of `φ̄^N`** on the open upper half-plane, from (Decay):
`‖D²φ̄^N(y)‖ ≤ C ⟨y⟩^{ᾱ}` and `‖D³φ̄^N(y)‖ ≤ C`. -/
theorem exists_norm_iteratedFDeriv_numericalStream_le (hP : P.Spec) :
    ∃ C, 0 ≤ C ∧ ∀ y ∈ upperHalfPlane,
      ‖iteratedFDeriv ℝ 2 P.numericalStream y‖ ≤ C * (1 + ‖y‖) ^ P.farFieldExponent ∧
        ‖iteratedFDeriv ℝ 3 P.numericalStream y‖ ≤ C := by
  obtain ⟨C, hC⟩ := hP.numericalStream_decay
  have hα := hP.farFieldExponent_mem
  refine ⟨|C|, abs_nonneg C, fun y hy ↦ ⟨?_, ?_⟩⟩
  · have h := hC 2 (by norm_num) y hy
    have e : (2 : ℝ) + P.farFieldExponent - ((2 : ℕ) : ℝ) = P.farFieldExponent := by
      push_cast; ring
    rw [e] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  · have h := hC 3 (by norm_num) y hy
    have h1 : (1 + ‖y‖) ^ (2 + P.farFieldExponent - ((3 : ℕ) : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y])
        (by push_cast; linarith [hα.2])
    have h0 : (0 : ℝ) ≤ (1 + ‖y‖) ^ (2 + P.farFieldExponent - ((3 : ℕ) : ℝ)) := by positivity
    calc _ ≤ C * (1 + ‖y‖) ^ (2 + P.farFieldExponent - ((3 : ℕ) : ℝ)) := h
      _ ≤ |C| * (1 + ‖y‖) ^ (2 + P.farFieldExponent - ((3 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) h0
      _ ≤ |C| := mul_le_of_le_one_right (abs_nonneg C) h1

/-- On the open upper half-plane `∂ₖ ū^N_l` is a value of `D²φ̄^N` on two coordinate directions,
with the sign `(-1, 1)_l`: `ū^N = (-∂₁φ̄^N, ∂₀φ̄^N)`. -/
theorem numericalVelocityDeriv_eq_iteratedFDeriv (hP : P.Spec) {y : ℝ^2}
    (hy : y ∈ upperHalfPlane) (k l : Fin 2) :
    P.numericalVelocityDeriv k l y = (![-1, 1] l : ℝ) * iteratedFDeriv ℝ 2 P.numericalStream y
      ![EuclideanSpace.single k (1 : ℝ), EuclideanSpace.single (![1, 0] l) (1 : ℝ)] := by
  have hφ : ContDiffAt ℝ 2 P.numericalStream y :=
    (hP.numericalStream_regular.contDiffOn.contDiffAt
      (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy)).of_le (by norm_num)
  rw [P.numericalVelocityDeriv_eqOn k l hy]
  fin_cases l
  · have hfun : (fun z ↦ planarStreamVelocity P.numericalStream z 0) =
        -fun z ↦ (∂[(1 : Fin 2)] P.numericalStream) z := by funext z; simp
    change (∂[k] fun z ↦ planarStreamVelocity P.numericalStream z 0) y = (-1 : ℝ) *
      iteratedFDeriv ℝ 2 P.numericalStream y
        ![EuclideanSpace.single k (1 : ℝ), EuclideanSpace.single 1 (1 : ℝ)]
    rw [hfun, partialDeriv_neg, secondPartialDeriv_eq_iteratedFDeriv_apply k 1 hφ]
    simp
  · have hfun : (fun z ↦ planarStreamVelocity P.numericalStream z 1) =
        fun z ↦ (∂[(0 : Fin 2)] P.numericalStream) z := by funext z; simp
    change (∂[k] fun z ↦ planarStreamVelocity P.numericalStream z 1) y = (1 : ℝ) *
      iteratedFDeriv ℝ 2 P.numericalStream y
        ![EuclideanSpace.single k (1 : ℝ), EuclideanSpace.single 0 (1 : ℝ)]
    rw [hfun, secondPartialDeriv_eq_iteratedFDeriv_apply k 0 hφ, one_mul]

/-- **`D²φ̄^N` is Lipschitz** on the open upper half-plane with the bound of `D³φ̄^N`. -/
theorem norm_iteratedFDeriv_two_numericalStream_sub_le (hP : P.Spec) {C : ℝ}
    (hC : ∀ y ∈ upperHalfPlane, ‖iteratedFDeriv ℝ 3 P.numericalStream y‖ ≤ C) {x z : ℝ^2}
    (hx : x ∈ upperHalfPlane) (hz : z ∈ upperHalfPlane) :
    ‖iteratedFDeriv ℝ 2 P.numericalStream x - iteratedFDeriv ℝ 2 P.numericalStream z‖ ≤
      C * ‖x - z‖ := by
  have hU : IsOpen (upperHalfPlane : Set (ℝ^2)) := isOpen_upperHalfPlane
  have hF : ContDiffOn ℝ 4 P.numericalStream upperHalfPlane :=
    hP.numericalStream_regular.contDiffOn.mono
      Boussinesq.upperHalfPlane_subset_closed
  have h := PDE.Analysis.norm_iteratedFDerivWithin_sub_le_of_convex convex_upperHalfPlane
    hU.uniqueDiffOn hF
    (j := 2) (by norm_num) (M := C) (fun y hy ↦ by
      rw [iteratedFDerivWithin_of_isOpen 3 hU hy]; exact hC y hy) hx hz
  rwa [iteratedFDerivWithin_of_isOpen 2 hU hx, iteratedFDerivWithin_of_isOpen 2 hU hz] at h

/-- A value of a bilinear form on two coordinate directions is at most its norm. -/
private theorem abs_apply_single_le (A : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ ℝ^2) ℝ)
    (a b : Fin 2) :
    |A ![EuclideanSpace.single a (1 : ℝ), EuclideanSpace.single b (1 : ℝ)]| ≤ ‖A‖ := by
  have h := A.le_opNorm ![EuclideanSpace.single a (1 : ℝ), EuclideanSpace.single b (1 : ℝ)]
  simpa [Fin.prod_univ_two] using h

/-- **The gradient of the profile velocity** on the open upper half-plane:
`|∂ₖū^N_l(y)| ≤ C ⟨y⟩^{ᾱ}` and `|∂ₖū^N_l(x) - ∂ₖū^N_l(z)| ≤ C |x - z|`, with `1 + |y|` for `⟨y⟩`.
These are the decay and the Lipschitz bound of the coupling coefficient `-v̄^N_x` and of the rate
`ū^N_x` in the dampings, which the far estimates of this module need. Proof: `∂ₖū^N_l` is a value
of `D²φ̄^N` on two coordinate directions (`numericalVelocityDeriv_eq_iteratedFDeriv`); `D²φ̄^N`
decays by (Decay) and is Lipschitz with the bound of `D³φ̄^N`. -/
theorem exists_abs_numericalVelocityDeriv_le (hP : P.Spec) :
    ∃ C, 0 ≤ C ∧ ∀ k l : Fin 2, (∀ y ∈ upperHalfPlane,
      |P.numericalVelocityDeriv k l y| ≤ C * (1 + ‖y‖) ^ P.farFieldExponent) ∧
      ∀ x ∈ upperHalfPlane, ∀ z ∈ upperHalfPlane,
        |P.numericalVelocityDeriv k l x - P.numericalVelocityDeriv k l z| ≤ C * ‖x - z‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_numericalStream_le hP
  refine ⟨C, hC0, fun k l ↦ ⟨fun y hy ↦ ?_, fun x hx z hz ↦ ?_⟩⟩
  · rw [numericalVelocityDeriv_eq_iteratedFDeriv hP hy, abs_mul]
    have hs : |(![-1, 1] l : ℝ)| = 1 := by fin_cases l <;> simp
    rw [hs, one_mul]
    exact (abs_apply_single_le _ _ _).trans (hC y hy).1
  · rw [numericalVelocityDeriv_eq_iteratedFDeriv hP hx,
      numericalVelocityDeriv_eq_iteratedFDeriv hP hz, ← mul_sub, abs_mul]
    have hs : |(![-1, 1] l : ℝ)| = 1 := by fin_cases l <;> simp
    rw [hs, one_mul]
    have h := (abs_apply_single_le (iteratedFDeriv ℝ 2 P.numericalStream x -
      iteratedFDeriv ℝ 2 P.numericalStream z) k (![1, 0] l)).trans
      (norm_iteratedFDeriv_two_numericalStream_sub_le hP (fun y hy ↦ (hC y hy).2) hx hz)
    simpa using h

/-- **The numerical transport field `c̄_l x + ū^N`** is `C¹` on the open quadrant, grows at most
linearly from the axis and the wall, `|bₗ(y)| ≤ ε yₗ`, and has bounded coordinate derivatives,
`|∂ₖbₗ| ≤ ε`. A field with these three properties transports a Hölder weight at a rate that is
bounded and Lipschitz away from the origin (`abs_holderWeightTransport_le`,
`abs_holderWeightTransport_sub_le`); the bounds of the damping below follow from this. Proof:
`ū^N₀` vanishes on the axis and `ū^N₁` on the wall, so the mean value theorem applies on the
segment to the axis and on the segment to the wall, and `|∇ū^N| ≤ C` by (Decay). -/
theorem exists_numericalTransport_bounds (hP : P.Spec) :
    ∃ ε, 0 ≤ ε ∧ ∀ y ∈ quadrant, ContDiffAt ℝ 1 P.numericalTransport y ∧
      (|P.numericalTransport y 0| ≤ ε * y 0 ∧ |P.numericalTransport y 1| ≤ ε * y 1) ∧
      ∀ k l : Fin 2, |(∂[k] fun w ↦ P.numericalTransport w l) y| ≤ ε := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_numericalVelocityDeriv_le hP
  have hα := hP.farFieldExponent_mem
  -- `|∇ū^N| ≤ C` on the open upper half-plane, since the exponent `ᾱ` is negative
  have hCb : ∀ k l : Fin 2, ∀ y ∈ upperHalfPlane, |P.numericalVelocityDeriv k l y| ≤ C :=
    fun k l y hy ↦ ((hC k l).1 y hy).trans (mul_le_of_le_one_right hC0
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y]) (by linarith [hα.2])))
  set H : Set (ℝ^2) := {y | 0 ≤ y 1}
  have hφ : ContDiffOn ℝ 4 P.numericalStream H := hP.numericalStream_regular.contDiffOn
  -- the components of `ū^N = (-∂₁φ̄^N, ∂₀φ̄^N)` are `C¹` on the closed upper half-plane
  have hv : ∀ l : Fin 2, ContDiffOn ℝ 1 (fun y ↦ P.numericalVelocity y l) H :=
    fun l ↦ hP.contDiffOn_numericalVelocity l
  refine ⟨|P.spatialRate| + C, by positivity, fun y hy ↦ ⟨?_, ⟨?_, ?_⟩, fun k l ↦ ?_⟩⟩
  -- the field is `C¹` at `y`: near `y`, `ū^N = ∇^⊥φ̄^N` with `φ̄^N` of class `C²`
  · have hH :=
      FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem (show y ∈ upperHalfPlane from hy.2)
    have h2 : ContDiffAt ℝ (1 + 1) P.numericalStream y := (hφ.contDiffAt hH).of_le (by norm_num)
    have hu : ContDiffAt ℝ 1 P.numericalVelocity y :=
      (contDiffAt_planarStreamVelocity h2).congr_of_eventuallyEq
        (eventuallyEq_of_mem (isOpen_upperHalfPlane.mem_nhds hy.2) fun w hw ↦
          P.numericalVelocity_eqOn hw)
    exact (contDiffAt_id.const_smul P.spatialRate).add hu
  · -- `ū^N₀ = x₀ ∂₀ū^N₀` at a point of the horizontal segment to the axis
    have h0 : P.numericalVelocity !₂[0, y 1] 0 = 0 := hP.numericalVelocity_axis hy.2
    obtain ⟨s, hs, hEq⟩ := exists_eq_mul_partialDerivWithin_zero (hv 0) hy h0
    have hw : (!₂[s * y 0, y 1] : ℝ^2) ∈ upperHalfPlane := by
      change 0 < _; simpa using hy.2
    have hd := hCb 0 0 _ hw
    rw [FrozenProfile.numericalVelocityDeriv] at hd
    have e : P.numericalTransport y 0 = P.spatialRate * y 0 + P.numericalVelocity y 0 := by
      simp [FrozenProfile.numericalTransport]
    rw [e, hEq]
    calc |P.spatialRate * y 0 + y 0 * partialDerivWithin 0 (fun y ↦ P.numericalVelocity y 0) H
          !₂[s * y 0, y 1]| ≤ |P.spatialRate| * y 0 + y 0 * C := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_pos hy.1]
          · rw [abs_mul, abs_of_pos hy.1]
            exact mul_le_mul_of_nonneg_left hd hy.1.le
      _ = (|P.spatialRate| + C) * y 0 := by ring
  · -- `ū^N₁ = x₁ ∂₁ū^N₁` at a point of the vertical segment to the wall
    have h0 : P.numericalVelocity !₂[y 0, 0] 1 = 0 := by
      have hp : (0 : ℝ) ≤ (!₂[y 0, 0] : ℝ^2) 1 := by simp
      simp only [FrozenProfile.numericalVelocity, PiLp.toLp_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      refine partialDerivWithin_eq_zero_of_ray 0 hp ((hφ.differentiableOn (by norm_num)) _ hp)
        fun t ht ↦ ?_
      have hb := hP.numericalStream_boundary (y 0 + t)
      convert hb using 2
      ext i; fin_cases i <;> simp [horizontalBoundaryPoint]
    obtain ⟨s, hs, hEq⟩ := exists_eq_mul_partialDerivWithin_one (hv 1) hy h0
    have hw : (!₂[y 0, s * y 1] : ℝ^2) ∈ upperHalfPlane := by
      change 0 < _; simpa using mul_pos hs.1 hy.2
    have hd := hCb 1 1 _ hw
    rw [FrozenProfile.numericalVelocityDeriv] at hd
    have e : P.numericalTransport y 1 = P.spatialRate * y 1 + P.numericalVelocity y 1 := by
      simp [FrozenProfile.numericalTransport]
    rw [e, hEq]
    calc |P.spatialRate * y 1 + y 1 * partialDerivWithin 1 (fun y ↦ P.numericalVelocity y 1) H
          !₂[y 0, s * y 1]| ≤ |P.spatialRate| * y 1 + y 1 * C := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_pos hy.2]
          · rw [abs_mul, abs_of_pos hy.2]
            exact mul_le_mul_of_nonneg_left hd hy.2.le
      _ = (|P.spatialRate| + C) * y 1 := by ring
  -- the derivatives: `∂ₖbₗ = c̄_l δₖₗ + ∂ₖū^N_l`
  · have hH :=
      FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem (show y ∈ upperHalfPlane from hy.2)
    have hdv : DifferentiableAt ℝ (fun w ↦ P.numericalVelocity w l) y :=
      ((hv l).contDiffAt hH).differentiableAt one_ne_zero
    have hdl : DifferentiableAt ℝ (fun w : ℝ^2 ↦ P.spatialRate * w l) y :=
      ((EuclideanSpace.proj l : ℝ^2 →L[ℝ] ℝ).differentiableAt).const_mul _
    have e : (fun w ↦ P.numericalTransport w l) =
        fun w ↦ P.spatialRate * w l + P.numericalVelocity w l := by
      funext w; simp [FrozenProfile.numericalTransport]
    have hk : (∂[k] fun w ↦ P.numericalVelocity w l) y = P.numericalVelocityDeriv k l y := by
      rw [FrozenProfile.numericalVelocityDeriv, PDE.partialDerivWithin_of_mem_nhds k hH]
    have hc : (∂[k] fun w : ℝ^2 ↦ P.spatialRate * w l) y =
        P.spatialRate * (if k = l then 1 else 0) := by
      rw [← partialDeriv_coord k l y]
      exact partialDeriv_const_smul (f := fun w : ℝ^2 ↦ w l) P.spatialRate
    rw [e, partialDeriv_add hdl hdv, hc, hk]
    have hd := hCb k l y hy.2
    refine (abs_add_le _ _).trans (add_le_add ?_ hd)
    rw [abs_mul]
    split_ifs <;> simp

end FrozenProfile.Spec

end Boussinesq.BoundaryBlowup
