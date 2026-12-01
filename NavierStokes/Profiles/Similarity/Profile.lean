/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.Deriv.Prod
public import NavierStokes.Profiles.Similarity.Coordinates
public import NavierStokes.Profiles.Similarity.CoordinateAlgebra

/-!
# Physical derivatives of similarity profiles

Physical points are `(t, (s, z))` with `s = r²/2`, and profiles are functions of the similarity
variables `(X, η)` of (4.1). For `t < 1` the maps `q`, `η`, `X = s/q` are smooth, and the
pullback `q^b f(X, η)` satisfies Lemma 4.1: `∂_t(q^b f) = q^{b-1} T_b f`,
`∂_z(q^b f) = q^{b-D} Z_b f`, and `∂_s(q^b f) = q^{b-1} ∂_X f`. For `C²` profiles the second
derivatives `∂_s²` and `∂_z²`, which enter the viscous term, are also computed.

## Main definitions

* `q`, `eta`, `X`, `inner`: the similarity variables of a physical point.
* `T`, `Z`: the operators `T_b` and `Z_b` of (4.2).
* `pullback`: the physical field `q^b f(X, η)`.
* `partialT`, `partialS`, `partialZ`: physical partial derivatives.

## Main results

* `q_pos`, `L_pos`, `inner_smoothAt`, `pullback_smoothAt`: positivity and smoothness for
  `t < 1`.
* `partialT_pullback`, `partialS_pullback`, `partialZ_pullback`: Lemma 4.1.
* `partialS_partialS_pullback`, `partialZ_partialZ_pullback`: the second derivatives.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Lemma 4.1.
-/

public section

open NavierStokes.CoordinateAlgebra (D L)

noncomputable section

namespace NavierStokes.SimilarityProfile

open Set Filter
open scoped Topology ContDiff

/-- Physical points `(t, (s, z))`, `s = r²/2`. -/
abbrev PhysicalPoint := ℝ × (ℝ × ℝ)
/-- Similarity points `(X, η)`. -/
abbrev InnerPoint := ℝ × ℝ
/-- Profiles in the similarity variables. -/
abbrev InnerProfile := InnerPoint → ℝ
/-- Functions of the physical variables. -/
abbrev PhysicalProfile := PhysicalPoint → ℝ

/-- The similarity scale `q(t, z)`, the positive root of `q - z²q^{2h} = 1 - t`. -/
@[expose] def q (h : ℝ) (p : PhysicalPoint) : ℝ :=
  SimilarityCoordinates.coordinateQ (2 * h) (1 - p.1, p.2.2)

/-- Outside `0 < h < 1/2` the coordinate `q` takes its default value `1` everywhere. -/
theorem q_eq_one_of_not {h : ℝ} (hh : ¬ (0 < h ∧ h < 1 / 2)) : q h = fun _ ↦ 1 := by
  funext p
  unfold q SimilarityCoordinates.coordinateQ
  split_ifs with hp
  · exact absurd ⟨by linarith [hp.1], by linarith [hp.2.1]⟩ hh
  · rfl

/-- The axial similarity variable `η = z q^{-D}`. -/
@[expose] def eta (h : ℝ) (p : PhysicalPoint) : ℝ :=
  SimilarityCoordinates.coordinateEta (2 * h) (1 - p.1, p.2.2)

/-- The radial similarity variable `X = s/q`. -/
@[expose] def X (h : ℝ) (p : PhysicalPoint) : ℝ := p.2.1 / q h p

/-- The similarity coordinates `(X, η)` of a physical point. -/
@[expose] def inner (h : ℝ) (p : PhysicalPoint) : InnerPoint := (X h p, eta h p)

/-- `∂_X f`. -/
@[expose] def partialX (f : InnerProfile) (w : InnerPoint) : ℝ := fderiv ℝ f w (1, 0)
/-- `∂_η f`. -/
@[expose] def partialEta (f : InnerProfile) (w : InnerPoint) : ℝ := fderiv ℝ f w (0, 1)

/-- The operator `T_b` of (4.2). -/
@[expose] def T (h b : ℝ) (f : InnerProfile) (w : InnerPoint) : ℝ :=
  CoordinateAlgebra.timeCoeff b h w.2 w.1 (f w) (partialX f w) (partialEta f w)

/-- The operator `Z_b` of (4.2). -/
@[expose] def Z (h b : ℝ) (f : InnerProfile) (w : InnerPoint) : ℝ :=
  CoordinateAlgebra.axialCoeff b h w.2 w.1 (f w) (partialX f w) (partialEta f w)

/-- The second axial operator `Z^[2]_b = Z_(b-D) Z_b`. -/
@[expose]
def _root_.NavierStokes.SlowExpansionResidual.Z2 (h b : ℝ) (f : InnerProfile) : InnerProfile :=
  Z h (b - CoordinateAlgebra.D h) (Z h b f)

/-- The physical field `q^b f(X, η)`. -/
@[expose] def pullback (h b : ℝ) (f : InnerProfile) (p : PhysicalPoint) : ℝ :=
  q h p ^ b * f (inner h p)

/-- `∂_t` of a physical function. -/
def partialT (F : PhysicalProfile) (p : PhysicalPoint) : ℝ := fderiv ℝ F p (1, (0, 0))
/-- `∂_s` of a physical function. -/
def partialS (F : PhysicalProfile) (p : PhysicalPoint) : ℝ := fderiv ℝ F p (0, (1, 0))
/-- `∂_z` of a physical function. -/
def partialZ (F : PhysicalProfile) (p : PhysicalPoint) : ℝ := fderiv ℝ F p (0, (0, 1))

/-- `(1 - 2h)/2 = D`. -/
theorem D_eq (h : ℝ) : (1 - 2 * h) / 2 = D h := by unfold D; ring

/-- `q > 0` for `t < 1`. -/
theorem q_pos {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : PhysicalPoint} (hp : p.1 < 1) : 0 < q h p :=
  (SimilarityCoordinates.coordinateQ_spec (by linarith) (by linarith)
    (p := (1 - p.1, p.2.2)) (sub_pos.mpr hp)).1

/-- `η² < 1` for `t < 1`. -/
theorem eta_sq_lt_one {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : PhysicalPoint} (hp : p.1 < 1) : eta h p ^ 2 < 1 :=
  SimilarityCoordinates.coordinateEta_sq_lt_one (by linarith) (by linarith)
    (p := (1 - p.1, p.2.2)) (sub_pos.mpr hp)

/-- `L > 0` for `t < 1`. -/
theorem L_pos {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : PhysicalPoint} (hp : p.1 < 1) : 0 < L h (eta h p) :=
  CoordinateAlgebra.L_pos hh.le hh1 (eta_sq_lt_one hh hh1 hp).le

/-- `q` is smooth for `t < 1`. -/
theorem q_smoothAt {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : PhysicalPoint} (hp : p.1 < 1) : ContDiffAt ℝ ∞ (q h) p :=
  (SimilarityCoordinates.coordinateQ_smooth (by linarith) (by linarith)
    (p := (1 - p.1, p.2.2)) (sub_pos.mpr hp)).comp p
      ((contDiffAt_const.sub contDiffAt_fst).prodMk contDiffAt_snd.snd)

/-- `η` is smooth for `t < 1`. -/
theorem eta_smoothAt {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : PhysicalPoint} (hp : p.1 < 1) : ContDiffAt ℝ ∞ (eta h) p :=
  (SimilarityCoordinates.coordinateEta_smooth (by linarith) (by linarith)
    (p := (1 - p.1, p.2.2)) (sub_pos.mpr hp)).comp p
      ((contDiffAt_const.sub contDiffAt_fst).prodMk contDiffAt_snd.snd)

/-- `(X, η)` is smooth for `t < 1`. -/
theorem inner_smoothAt {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : PhysicalPoint} (hp : p.1 < 1) : ContDiffAt ℝ ∞ (inner h) p :=
  (contDiffAt_snd.fst.div (q_smoothAt hh hh1 hp) (q_pos hh hh1 hp).ne').prodMk
    (eta_smoothAt hh hh1 hp)

/-- The pullback of a `Cⁿ` profile is `Cⁿ` for `t < 1`. -/
theorem pullback_smoothAt {h b : ℝ} {f : InnerProfile} {n : ℕ∞}
    (hh : 0 < h) (hh1 : h < 1 / 2) {p : PhysicalPoint} (hp : p.1 < 1)
    (hf : ContDiffAt ℝ n f (inner h p)) : ContDiffAt ℝ n (pullback h b f) p := by
  have hn : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast (le_top : n ≤ (⊤ : ℕ∞))
  exact (((q_smoothAt hh hh1 hp).of_le hn).rpow_const_of_ne (q_pos hh hh1 hp).ne').mul
    (hf.comp p ((inner_smoothAt hh hh1 hp).of_le hn))

/-- The pullback of a differentiable profile is differentiable for `t < 1`. -/
theorem pullback_differentiableAt {h b : ℝ} {f : InnerProfile}
    (hh : 0 < h) (hh1 : h < 1 / 2) {p : PhysicalPoint} (hp : p.1 < 1)
    (hf : DifferentiableAt ℝ f (inner h p)) : DifferentiableAt ℝ (pullback h b f) p :=
  (((q_smoothAt hh hh1 hp).differentiableAt (by simp)).rpow_const
    (Or.inl (q_pos hh hh1 hp).ne')).mul
      (hf.comp p ((inner_smoothAt hh hh1 hp).differentiableAt (by simp)))

/-- `X_t = X/(qL)`. -/
theorem X_hasDerivAt_time {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : PhysicalPoint} (hp : p.1 < 1) :
    HasDerivAt (fun t ↦ X h (t, p.2))
      (CoordinateAlgebra.xTime (q h p) h (eta h p) (X h p)) p.1 := by
  simpa only [q, eta, X, CoordinateAlgebra.xTime, CoordinateAlgebra.L,
    SimilarityCoordinates.coordinateX] using
    SimilarityCoordinates.coordinateX_hasDerivAt_time (a := 2 * h)
      (s := p.2.1) (z := p.2.2) (by linarith) (by linarith) hp

/-- `q_z = 2ηq^{1-D}/L`. -/
theorem q_hasDerivAt_z {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : PhysicalPoint} (hp : p.1 < 1) :
    HasDerivAt (fun z ↦ q h (p.1, (p.2.1, z)))
      (CoordinateAlgebra.qAxial (q h p) h (eta h p)) p.2.2 := by
  rw [CoordinateAlgebra.qAxial_rpow (q_pos hh hh1 hp)]
  simpa only [q, eta, CoordinateAlgebra.L, D_eq] using
    SimilarityCoordinates.coordinateQ_hasDerivAt_z_L (a := 2 * h)
      (τ := 1 - p.1) (z := p.2.2) (by linarith) (by linarith) (sub_pos.mpr hp)

/-- `η_z = d/(q^D L)`. -/
theorem eta_hasDerivAt_z {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {p : PhysicalPoint} (hp : p.1 < 1) :
    HasDerivAt (fun z ↦ eta h (p.1, (p.2.1, z)))
      (CoordinateAlgebra.etaAxial (q h p) h (eta h p)) p.2.2 := by
  simpa only [q, eta, CoordinateAlgebra.etaAxial, CoordinateAlgebra.L,
    CoordinateAlgebra.d, D_eq] using
    SimilarityCoordinates.coordinateEta_hasDerivAt_z_L (a := 2 * h)
      (τ := 1 - p.1) (z := p.2.2) (by linarith) (by linarith) (sub_pos.mpr hp)

/-- A derivative on `(X, η)` in the partials `∂_X`, `∂_η`. -/
theorem fderiv_inner_apply (f : InnerProfile) (w v : InnerPoint) :
    fderiv ℝ f w v = partialX f w * v.1 + partialEta f w * v.2 := by
  have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by ext <;> simp
  conv_lhs => rw [hv]
  rw [map_add, map_smul, map_smul]
  simp only [smul_eq_mul, partialX, partialEta]
  ring

/-- `∂_z(q^b f) = q^{b-D} Z_b f`, the axial identity of (4.2). -/
theorem hasDerivAt_pullback_z {h b : ℝ} {f : InnerProfile}
    (hh : 0 < h) (hh1 : h < 1 / 2) {p : PhysicalPoint} (hp : p.1 < 1)
    (hf : DifferentiableAt ℝ f (inner h p)) :
    HasDerivAt (fun z ↦ pullback h b f (p.1, (p.2.1, z)))
      (pullback h (b - D h) (Z h b f) p) p.2.2 := by
  have hX : HasDerivAt (fun z ↦ X h (p.1, (p.2.1, z)))
      (CoordinateAlgebra.xAxial (q h p) h (eta h p) (X h p)) p.2.2 := by
    simpa only [q, eta, X, CoordinateAlgebra.xAxial, CoordinateAlgebra.L,
      SimilarityCoordinates.coordinateX, D_eq] using
      SimilarityCoordinates.coordinateX_hasDerivAt_z (a := 2 * h)
        (s := p.2.1) (τ := 1 - p.1) (z := p.2.2) (by linarith) (by linarith) (sub_pos.mpr hp)
  have hc := hf.hasFDerivAt.comp_hasDerivAt p.2.2 (hX.prodMk (eta_hasDerivAt_z hh hh1 hp))
  have hm := ((q_hasDerivAt_z hh hh1 hp).rpow_const
    (p := b) (Or.inl (q_pos hh hh1 hp).ne')).mul hc
  rw [fderiv_inner_apply] at hm
  have he := CoordinateAlgebra.axial_chain_coefficient (q_pos hh hh1 hp)
    b h (eta h p) (X h p) (f (inner h p)) (partialX f (inner h p)) (partialEta f (inner h p))
  have hr : CoordinateAlgebra.qAxial (q h p) h (eta h p) * b * q h p ^ (b - 1) * f (inner h p) +
      q h p ^ b * (partialX f (inner h p) * CoordinateAlgebra.xAxial (q h p) h (eta h p) (X h p) +
        partialEta f (inner h p) * CoordinateAlgebra.etaAxial (q h p) h (eta h p)) =
      pullback h (b - D h) (Z h b f) p := by
    simpa only [pullback, Z, inner, mul_comm, mul_left_comm, mul_assoc] using he
  exact hm.congr_deriv hr

/-- The partial `∂_t` of the pullback as a Fréchet derivative in `(t, s, z)`. -/
theorem partialT_pullback {h b : ℝ} {f : InnerProfile}
    (hh : 0 < h) (hh1 : h < 1 / 2) {p : PhysicalPoint} (hp : p.1 < 1)
    (hf : DifferentiableAt ℝ f (inner h p)) :
    partialT (pullback h b f) p = pullback h (b - 1) (T h b f) p := by
  have hc := (pullback_differentiableAt (b := b) hh hh1 hp hf).hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  refine hc.unique ?_
  have hq : HasDerivAt (fun t ↦ q h (t, p.2)) (CoordinateAlgebra.qTime h (eta h p)) p.1 := by
    simpa only [q, eta, CoordinateAlgebra.qTime, CoordinateAlgebra.L] using
      SimilarityCoordinates.coordinateQ_hasDerivAt_time_L (a := 2 * h)
        (z := p.2.2) (by linarith) (by linarith) hp
  have he : HasDerivAt (fun t ↦ eta h (t, p.2))
      (CoordinateAlgebra.etaTime (q h p) h (eta h p)) p.1 := by
    simpa only [q, eta, CoordinateAlgebra.etaTime, CoordinateAlgebra.L, D_eq] using
      SimilarityCoordinates.coordinateEta_hasDerivAt_time (a := 2 * h)
        (z := p.2.2) (by linarith) (by linarith) hp
  have hc := hf.hasFDerivAt.comp_hasDerivAt p.1 ((X_hasDerivAt_time hh hh1 hp).prodMk he)
  have hm := (hq.rpow_const (p := b) (Or.inl (q_pos hh hh1 hp).ne')).mul hc
  rw [fderiv_inner_apply] at hm
  have he := CoordinateAlgebra.time_chain_coefficient (q_pos hh hh1 hp)
    b h (eta h p) (X h p) (f (inner h p)) (partialX f (inner h p)) (partialEta f (inner h p))
  have hr : CoordinateAlgebra.qTime h (eta h p) * b * q h p ^ (b - 1) * f (inner h p) +
      q h p ^ b * (partialX f (inner h p) * CoordinateAlgebra.xTime (q h p) h (eta h p) (X h p) +
        partialEta f (inner h p) * CoordinateAlgebra.etaTime (q h p) h (eta h p)) =
      pullback h (b - 1) (T h b f) p := by
    simpa only [pullback, T, inner, mul_comm, mul_left_comm, mul_assoc] using he
  exact hm.congr_deriv hr

/-- The partial `∂_s` of the pullback. -/
theorem partialS_pullback {h b : ℝ} {f : InnerProfile}
    (hh : 0 < h) (hh1 : h < 1 / 2) {p : PhysicalPoint} (hp : p.1 < 1)
    (hf : DifferentiableAt ℝ f (inner h p)) :
    partialS (pullback h b f) p = pullback h (b - 1) (partialX f) p := by
  have hc := (pullback_differentiableAt (b := b) hh hh1 hp hf).hasFDerivAt.comp_hasDerivAt p.2.1
    ((hasDerivAt_const p.2.1 p.1).prodMk
      ((hasDerivAt_id p.2.1).prodMk (hasDerivAt_const p.2.1 p.2.2)))
  have hx : HasDerivAt (fun s ↦ s / q h p) (1 / q h p) p.2.1 :=
    (hasDerivAt_id p.2.1).div_const _
  have hm := (hf.hasFDerivAt.comp_hasDerivAt p.2.1
    (hx.prodMk (hasDerivAt_const p.2.1 (eta h p)))).const_mul (q h p ^ b)
  rw [fderiv_inner_apply] at hm
  refine hc.unique (hm.congr_deriv ?_)
  rw [pullback, Real.rpow_sub_one (q_pos hh hh1 hp).ne']
  ring

/-- The partial `∂_z` of the pullback. -/
theorem partialZ_pullback {h b : ℝ} {f : InnerProfile}
    (hh : 0 < h) (hh1 : h < 1 / 2) {p : PhysicalPoint} (hp : p.1 < 1)
    (hf : DifferentiableAt ℝ f (inner h p)) :
    partialZ (pullback h b f) p = pullback h (b - D h) (Z h b f) p := by
  have hc := (pullback_differentiableAt (b := b) hh hh1 hp hf).hasFDerivAt.comp_hasDerivAt p.2.2
    ((hasDerivAt_const p.2.2 p.1).prodMk
      ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2)))
  exact hc.unique (hasDerivAt_pullback_z hh hh1 hp hf)

/-- `∂_X f` is `Cᵐ` if `f` is `C^{m+1}`. -/
theorem partialX_smoothAt {f : InnerProfile} {w : InnerPoint} {m n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f w) (hmn : m + 1 ≤ n) : ContDiffAt ℝ m (partialX f) w :=
  (hf.fderiv_right hmn).clm_apply contDiffAt_const

/-- `∂_η f` is `Cᵐ` if `f` is `C^{m+1}`. -/
theorem partialEta_smoothAt {f : InnerProfile} {w : InnerPoint} {m n : WithTop ℕ∞}
    (hf : ContDiffAt ℝ n f w) (hmn : m + 1 ≤ n) : ContDiffAt ℝ m (partialEta f) w :=
  (hf.fderiv_right hmn).clm_apply contDiffAt_const

/-- If `f` is `C²` at `w` and `L ≠ 0`, then `Z_b f` is `C¹` at `w`. -/
theorem Z_smoothAt {h b : ℝ} {f : InnerProfile} {w : InnerPoint}
    (hf : ContDiffAt ℝ 2 f w) (hL : L h w.2 ≠ 0) :
    ContDiffAt ℝ 1 (Z h b f) w := by
  have hf₁ : ContDiffAt ℝ 1 f w := hf.of_le (by norm_num)
  have hx : ContDiffAt ℝ 1 (partialX f) w := partialX_smoothAt hf (by norm_num)
  have hη : ContDiffAt ℝ 1 (partialEta f) w := partialEta_smoothAt hf (by norm_num)
  exact ((((contDiffAt_const.mul contDiffAt_snd).mul contDiffAt_const).mul hf₁).add
    ((contDiffAt_const.sub (contDiffAt_snd.pow 2)).mul hη) |>.sub
    (((contDiffAt_const.mul contDiffAt_snd).mul contDiffAt_fst).mul hx)).div
    (contDiffAt_const.sub (contDiffAt_const.mul (contDiffAt_snd.pow 2))) hL

/-- A profile `C²` at `(X, η)(p)` is `C²` at `(X, η)(p')` for `p'` near `p`. -/
theorem eventually_C2_inner {h : ℝ} {f : InnerProfile}
    (hh : 0 < h) (hh1 : h < 1 / 2) {p : PhysicalPoint} (hp : p.1 < 1)
    (hf : ContDiffAt ℝ 2 f (inner h p)) :
    ∀ᶠ p' in 𝓝 p, ContDiffAt ℝ 2 f (inner h p') :=
  (inner_smoothAt hh hh1 hp).continuousAt.eventually (hf.eventually (by norm_num))

/-- `∂_s²(q^b f) = q^{b-2} ∂_X² f`. -/
theorem partialS_partialS_pullback {h b : ℝ} {f : InnerProfile}
    (hh : 0 < h) (hh1 : h < 1 / 2) {p : PhysicalPoint} (hp : p.1 < 1)
    (hf : ContDiffAt ℝ 2 f (inner h p)) :
    partialS (partialS (pullback h b f)) p =
      pullback h (b - 2) (partialX (partialX f)) p := by
  have heq : partialS (pullback h b f) =ᶠ[𝓝 p] pullback h (b - 1) (partialX f) := by
    filter_upwards [eventually_C2_inner hh hh1 hp hf,
      continuousAt_fst.eventually (Iio_mem_nhds hp)] with y hfy hyt
    exact partialS_pullback hh hh1 hyt (hfy.differentiableAt (by norm_num))
  change (fderiv ℝ (partialS (pullback h b f)) p) (0, (1, 0)) = _
  rw [heq.fderiv_eq]
  change partialS (pullback h (b - 1) (partialX f)) p = _
  rw [partialS_pullback hh hh1 hp
    ((partialX_smoothAt hf (m := 1) (by norm_num)).differentiableAt (by norm_num))]
  rw [show b - 1 - 1 = b - 2 by ring]

/-- `∂_z²(q^b f) = q^{b-2D} Z_{b-D} Z_b f`. -/
theorem partialZ_partialZ_pullback {h b : ℝ} {f : InnerProfile}
    (hh : 0 < h) (hh1 : h < 1 / 2) {p : PhysicalPoint} (hp : p.1 < 1)
    (hf : ContDiffAt ℝ 2 f (inner h p)) :
    partialZ (partialZ (pullback h b f)) p =
      pullback h (b - 2 * D h) (Z h (b - D h) (Z h b f)) p := by
  have heq : partialZ (pullback h b f) =ᶠ[𝓝 p] pullback h (b - D h) (Z h b f) := by
    filter_upwards [eventually_C2_inner hh hh1 hp hf,
      continuousAt_fst.eventually (Iio_mem_nhds hp)] with y hfy hyt
    exact partialZ_pullback hh hh1 hyt (hfy.differentiableAt (by norm_num))
  change (fderiv ℝ (partialZ (pullback h b f)) p) (0, (0, 1)) = _
  rw [heq.fderiv_eq]
  change partialZ (pullback h (b - D h) (Z h b f)) p = _
  rw [partialZ_pullback hh hh1 hp
    ((Z_smoothAt hf (L_pos hh hh1 hp).ne').differentiableAt (by norm_num))]
  rw [show b - D h - D h = b - 2 * D h by ring]

/-- The physical points with `t < 1` whose similarity coordinates lie in `U`. -/
def physicalDomain (h : ℝ) (U : Set InnerPoint) : Set PhysicalPoint :=
  {p | p.1 < 1 ∧ inner h p ∈ U}

/-- The physical domain of an open set is open. -/
theorem isOpen_physicalDomain {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {U : Set InnerPoint} (hU : IsOpen U) : IsOpen (physicalDomain h U) :=
  isOpen_iff_mem_nhds.mpr fun _ hp ↦ (continuousAt_fst.eventually (Iio_mem_nhds hp.1)).and
    ((inner_smoothAt hh hh1 hp.1).continuousAt.eventually (hU.mem_nhds hp.2))

end NavierStokes.SimilarityProfile
