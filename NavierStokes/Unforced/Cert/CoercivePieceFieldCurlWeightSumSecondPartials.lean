/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Cert.CoerciveNodes
public import NavierStokes.Unforced.Cert.CoerciveModeRotation
public import NavierStokes.Unforced.Cert.CoerciveRotation
public import NavierStokes.Unforced.Cert.CoercivePerturbationFactsProof

/-!
# The double curl of a mode is the mode of the Laplacian

For a divergence free field the second derivative, contracted twice with the alternating symbol `ε`,
is the Laplacian, and the modes of a perturbation inherit this.
`Breakdown.Coercive.CurlWeight.Internal.ae_modeSlice_sumSecondPartials` shows, under
`ModeDerivativeHolds`, that `Σ_{i,j,m,n} ε_{ijl} ε_{imn} H_ι(n, j, m) = (tr H)_ι(l)` for every mode
`ι`, at almost every time and point.
`Breakdown.Coercive.CurlWeight.Internal.curlWeightSlice_abs_le_proof` of
`NavierStokes.Unforced.Cert.CoercivePieceFieldCurlWeight` uses it to replace the curl of the curl of
a gradient mode by the mode of `tr H`.

## Motivation

The curl weight bound replaces the curl of the curl of a gradient mode of the perturbation by
the mode of the trace of the second derivative, that is, of the Laplacian of the velocity. This
module proves that identity for the modes of a perturbation, almost everywhere. It serves the
coercive estimate of a certificate (question `unforced`). The chains certificate, coercive and
cell reach it.

## The idea

For a smooth field, `Σ_{i,j,m,n} ε_{ijl} ε_{imn} ∂_j ∂_m v_n = Δv_l − ∂_l (div v)`, with the
alternating symbol `ε`. So for a divergence-free field the double contraction of the second
derivative is the Laplacian. A perturbation has only weak derivatives, so two facts are first
proved almost everywhere from the weak formulation: the second derivative is symmetric in its
two directions (second derivatives of test functions are symmetric), and
`Σ_j ∂_l ∂_j v_j = 0` (from the vanishing trace of the gradient). Both pass to the modes, and
the trace commutes with taking a mode because the rotation about the axis keeps the trace.

## Main results

* **all** `Breakdown.Coercive.CurlWeight.Internal.ae_modeSlice_sumSecondPartials`: if
  `ModeDerivativeHolds` holds, then for every perturbation `(v, G, H, g)` and every mode `ι`,
  for almost every time and almost every point,
  `Σ_{i,j,m,n} ε_{ijl} ε_{imn} H_ι(n, j, m) = (tr H)_ι(l)` for `l = 0, 1, 2`.
* **lemma**
  `Breakdown.Coercive.CurlWeight.Internal.SumSecondPartialsModes.modeSecondDeriv_trace_eq`: if
  `(τ, φ) ↦ H(σ + τ, R_φ y)` is integrable on the box `(0, 1] × (0, 2π]`, then
  `Σ_j H_ι(l, j, j) = (tr H)_ι(l)` at the point `(σ, y)`.
* **general lemma** `Breakdown.Coercive.CurlWeight.Internal.SumSecondPartialsModes.contraction_eq`:
  the algebraic identity for an array `h` that is symmetric in its last two indices, with
  `Σ_j h(j, l, j) = 0` and `Σ_j h(l, j, j) = w_l`.
* **general lemma** `Breakdown.Coercive.CurlWeight.Internal.SumSecondPartialsModes.real_parts`: for
  a field `u` with weak gradient `Du`, weak gradients of the columns of `Du`, and vanishing trace of
  `Du` almost everywhere: the second derivative is symmetric almost everywhere, and
  `Σ_j ∂_l ∂_j u_j = 0` almost everywhere for each `l`.
* **general lemma** `Breakdown.Coercive.CurlWeight.Internal.SumSecondPartialsModes.ae_symm`,
  `Breakdown.Coercive.CurlWeight.Internal.SumSecondPartialsModes.ae_trace`: the two facts for
  real component functions that satisfy the weak identities.

There are 7 further lemmas on local integrability, test functions and the rotation.

## Relations

The module uses `Breakdown.Coercive.ModeDerivativeHolds`, the local integrability of a
perturbation (`Breakdown.Coercive.perturbationLocalIntegrabilityHolds_proof`) and the
integrability along orbits of `NavierStokes.Unforced.Cert.CoerciveModeRotation`. The main
identity is used by `Breakdown.Coercive.CurlWeight.Internal.curlWeightSlice_abs_le_proof`. The
trace identity and the coordinate lemmas are used in
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsSumSecondPartialsField` and
`NavierStokes.Unforced.Cert.CoerciveSmoothPieceEpsSumSecondPartialsMode`.

The module uses the shared lemmas `Breakdown.Coercive.reVec_apply`,
`Breakdown.Coercive.imVec_apply`, `Breakdown.Coercive.reMat_coord` and
`Breakdown.Coercive.imMat_coord` of `NavierStokes.Unforced.Cert.CoerciveNodes`.

## What stays open

`ModeDerivativeHolds` is a hypothesis of the main identity. The identity holds almost
everywhere, not at every point.
-/

@[expose] public section

open scoped ContDiff ENNReal Topology
open MeasureTheory Filter

noncomputable section

namespace Breakdown

namespace Coercive

namespace CurlWeight.Internal.SumSecondPartialsModes

theorem locInt_apply {g : Space → (Space →L[ℝ] Space)} (hg : LocallyIntegrable g volume) (u : Space)
    (n : Fin 3) : LocallyIntegrable (fun y => g y u n) volume :=
  locallyIntegrable_iff.2 fun K hK =>
    (EuclideanSpace.proj (𝕜 := ℝ) n).integrable_comp
      ((locallyIntegrable_iff.1 hg K hK).apply_continuousLinearMap u)

theorem coord_weak {f : Space → Space} {g : Space → (Space →L[ℝ] Space)} (h : IsWeakGradient f g)
    {φ : Space → ℝ} (hφ : IsTestFunction φ) (a n : Fin 3) :
    ∫ y, φ y * g y (unitVector a) n = -∫ y, fderiv ℝ φ y (unitVector a) * f y n := by
  have hL : Integrable (fun y => φ y • g y (unitVector a)) volume :=
    (h.2.1.integrable_smul_left_of_hasCompactSupport hφ.1.continuous hφ.2).apply_continuousLinearMap
      (unitVector a)
  have hR : Integrable (fun y => fderiv ℝ φ y (unitVector a) • f y) volume :=
    h.1.integrable_smul_left_of_hasCompactSupport
      ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const) (hφ.2.fderiv_apply (𝕜 := ℝ) _)
  have e := congrArg (fun w : Space => w n) (h.2.2 φ hφ a)
  have c1 : (∫ y, φ y • g y (unitVector a)) n = ∫ y, φ y * g y (unitVector a) n := by
    simpa using ((EuclideanSpace.proj (𝕜 := ℝ) n).integral_comp_comm hL).symm
  have c2 : (∫ y, fderiv ℝ φ y (unitVector a) • f y) n = ∫ y, fderiv ℝ φ y (unitVector a) * f y n := by
    simpa using ((EuclideanSpace.proj (𝕜 := ℝ) n).integral_comp_comm hR).symm
  simp only at e
  rw [← c1, ← c2, e, PiLp.neg_apply]

theorem test_fderiv {φ : Space → ℝ} (hφ : IsTestFunction φ) (a : Fin 3) :
    IsTestFunction (fun y => fderiv ℝ φ y (unitVector a)) :=
  ⟨(hφ.1.fderiv_right (m := ∞) (by exact_mod_cast le_rfl)).clm_apply contDiff_const,
    hφ.2.fderiv_apply (𝕜 := ℝ) _⟩

theorem ae_symm {u : Fin 3 → Space → ℝ} {g : Fin 3 → Fin 3 → Space → ℝ}
    {h : Fin 3 → Fin 3 → Fin 3 → Space → ℝ}
    (hh : ∀ n a b, LocallyIntegrable (h n a b) volume)
    (F1 : ∀ φ, IsTestFunction φ → ∀ a n, ∫ y, φ y * g n a y = -∫ y, fderiv ℝ φ y (unitVector a) * u n y)
    (F2 : ∀ φ, IsTestFunction φ → ∀ a b n,
      ∫ y, φ y * h n a b y = -∫ y, fderiv ℝ φ y (unitVector a) * g n b y)
    (n a b : Fin 3) : ∀ᵐ y, h n a b y = h n b a y := by
  have hd : LocallyIntegrable (fun y => h n a b y - h n b a y) volume := (hh n a b).sub (hh n b a)
  have key := ae_eq_zero_of_integral_contDiff_smul_eq_zero hd (fun φ hφ hc => ?_)
  · filter_upwards [key] with y hy
    exact sub_eq_zero.1 hy
  · have ht : IsTestFunction φ := ⟨hφ, hc⟩
    have i1 : Integrable (fun y => φ y * h n a b y) volume := by
      simpa [smul_eq_mul] using (hh n a b).integrable_smul_left_of_hasCompactSupport hφ.continuous hc
    have i2 : Integrable (fun y => φ y * h n b a y) volume := by
      simpa [smul_eq_mul] using (hh n b a).integrable_smul_left_of_hasCompactSupport hφ.continuous hc
    show ∫ y, φ y • (h n a b y - h n b a y) = 0
    simp only [smul_eq_mul, mul_sub]
    rw [integral_sub i1 i2, F2 φ ht a b n, F2 φ ht b a n]
    have e1 := F1 _ (test_fderiv ht a) b n
    have e2 := F1 _ (test_fderiv ht b) a n
    rw [e1, e2]
    simp only [Breakdown.Coercive.Internal.PerturbationFacts.second_symm ht.1 a b]
    ring

theorem ae_trace {g : Fin 3 → Fin 3 → Space → ℝ}
    {h : Fin 3 → Fin 3 → Fin 3 → Space → ℝ}
    (hg : ∀ n b, LocallyIntegrable (g n b) volume)
    (hh : ∀ n a b, LocallyIntegrable (h n a b) volume)
    (F2 : ∀ φ, IsTestFunction φ → ∀ a b n,
      ∫ y, φ y * h n a b y = -∫ y, fderiv ℝ φ y (unitVector a) * g n b y)
    (hdiv : ∀ᵐ y, ∑ j : Fin 3, g j j y = 0) (l : Fin 3) : ∀ᵐ y, ∑ j : Fin 3, h j l j y = 0 := by
  have hd : LocallyIntegrable (fun y => ∑ j : Fin 3, h j l j y) volume := by
    simpa using locallyIntegrable_finsetSum Finset.univ (fun j _ => hh j l j)
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hd (fun φ hφ hc => ?_)
  have ht : IsTestFunction φ := ⟨hφ, hc⟩
  have i1 : ∀ j : Fin 3, Integrable (fun y => φ y * h j l j y) volume := fun j => by
    simpa [smul_eq_mul] using (hh j l j).integrable_smul_left_of_hasCompactSupport hφ.continuous hc
  have hcd : Continuous (fun y => fderiv ℝ φ y (unitVector l)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have i2 : ∀ j : Fin 3, Integrable (fun y => fderiv ℝ φ y (unitVector l) * g j j y) volume := fun j => by
    simpa [smul_eq_mul] using (hg j j).integrable_smul_left_of_hasCompactSupport hcd
      (hc.fderiv_apply (𝕜 := ℝ) _)
  simp only [smul_eq_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _ => i1 j)]
  rw [Finset.sum_congr rfl fun j _ => F2 φ ht l j j]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun j _ => i2 j)]
  have h0 : (fun y => ∑ j : Fin 3, fderiv ℝ φ y (unitVector l) * g j j y) =ᵐ[volume] fun _ => (0 : ℝ) := by
    filter_upwards [hdiv] with y hy
    rw [← Finset.mul_sum, hy, mul_zero]
  rw [integral_congr_ae h0]
  simp

theorem sum_rot_diag (φ : ℝ) (B : Space →L[ℝ] Space →L[ℝ] Space) (l : Fin 3) :
    ∑ j : Fin 3, axialRot (-φ) (B (axialRot φ (unitVector j)) (axialRot φ (unitVector j))) l =
      axialRot (-φ) (secondDerivTrace B) l := by
  have e0 : axialRot φ (unitVector 0) = Real.cos φ • unitVector 0 + Real.sin φ • unitVector 1 := by
    ext i; fin_cases i <;> simp [axialRot, unitVector]
  have e1 : axialRot φ (unitVector 1) = (-Real.sin φ) • unitVector 0 + Real.cos φ • unitVector 1 := by
    ext i; fin_cases i <;> simp [axialRot, unitVector]
  have e2 : axialRot φ (unitVector 2) = unitVector 2 := by
    ext i; fin_cases i <;> simp [axialRot, unitVector]
  have h := Real.sin_sq_add_cos_sq φ
  rw [Fin.sum_univ_three, e0, e1, e2]
  unfold secondDerivTrace
  rw [Fin.sum_univ_three]
  simp only [map_add, map_smul, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    Pi.smul_apply]
  generalize B (unitVector 0) (unitVector 0) = B00
  generalize B (unitVector 0) (unitVector 1) = B01
  generalize B (unitVector 1) (unitVector 0) = B10
  generalize B (unitVector 1) (unitVector 1) = B11
  generalize B (unitVector 2) (unitVector 2) = B22
  fin_cases l <;> simp [axialRot, unitVector, Real.cos_neg, Real.sin_neg] <;> ring_nf
  · linear_combination (Real.cos φ * (B00 0 + B11 0) + Real.sin φ * (B00 1 + B11 1)) * h
  · linear_combination (-Real.sin φ * (B00 0 + B11 0) + Real.cos φ * (B00 1 + B11 1)) * h
  · linear_combination (B00 2 + B11 2) * h

theorem integrable_secondDerivDiag {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} {z : ℝ × Space}
    (hz : Integrable (fun p : ℝ × ℝ => H (z.1 + p.1) (axialRot p.2 z.2)) Internal.ModeRotation.boxMeasure)
    (l j : Fin 3) :
    Integrable (fun p : ℝ × ℝ => axialRot (-p.2) (H (z.1 + p.1) (axialRot p.2 z.2)
      (axialRot p.2 (unitVector j)) (axialRot p.2 (unitVector j))) l) Internal.ModeRotation.boxMeasure := by
  refine hz.norm.mono' ?_ (Eventually.of_forall fun p => ?_)
  · have hr : Continuous (fun q : (ℝ × ℝ) × (Space →L[ℝ] Space →L[ℝ] Space) =>
        axialRot q.1.2 (unitVector j)) :=
      continuous_axialRot_of (continuous_snd.comp continuous_fst) continuous_const
    have hb : Continuous (fun q : (ℝ × ℝ) × (Space →L[ℝ] Space →L[ℝ] Space) =>
        q.2 (axialRot q.1.2 (unitVector j)) (axialRot q.1.2 (unitVector j))) :=
      (continuous_snd.clm_apply hr).clm_apply hr
    have hc : Continuous (fun q : (ℝ × ℝ) × (Space →L[ℝ] Space →L[ℝ] Space) =>
        axialRot (-q.1.2) (q.2 (axialRot q.1.2 (unitVector j)) (axialRot q.1.2 (unitVector j))) l) :=
      (PiLp.continuous_apply 2 _ l).comp (continuous_axialRot_of (continuous_snd.comp continuous_fst).neg hb)
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => (p, H (z.1 + p.1) (axialRot p.2 z.2)))
        Internal.ModeRotation.boxMeasure := aestronglyMeasurable_id.prodMk hz.1
    have h2 := hc.comp_aestronglyMeasurable hm
    exact h2
  · refine (PiLp.norm_apply_le _ l).trans ?_
    rw [rot_norm]
    refine ((H (z.1 + p.1) (axialRot p.2 z.2)).le_opNorm₂ _ _).trans ?_
    rw [rot_norm, unitVector, PiLp.norm_single, norm_one, mul_one, mul_one]

/-- If `(τ, φ) ↦ H(σ + τ, R_φ y)` is integrable on the box `(0, 1] × (0, 2π]`, then
`Σ_j H_ι(l, j, j) = (tr H)_ι(l)` at the point `(σ, y)`. Here `R_φ` is `axialRot φ`, `H_ι` is
`modeSecondDeriv ι H` and `(tr H)_ι` is the mode `modeVel ι` of `secondDerivTrace (H σ y)`. -/
theorem modeSecondDeriv_trace_eq {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)} (ι : ℤ × ℤ) {z : ℝ × Space}
    (hz : Integrable (fun p : ℝ × ℝ => H (z.1 + p.1) (axialRot p.2 z.2)) Internal.ModeRotation.boxMeasure)
    (l : Fin 3) :
    ∑ j : Fin 3, modeSecondDeriv ι H z.1 z.2 (l, j, j) =
      modeVel ι (fun σ y => secondDerivTrace (H σ y)) z.1 z.2 l := by
  have e := Internal.ModeRotation.modeAverage_sum ι (fun _ : Fin 3 => (1 : ℝ))
    (fun j τ φ => axialRot (-φ) (H (z.1 + τ) (axialRot φ z.2) (axialRot φ (unitVector j))
      (axialRot φ (unitVector j))) l)
    (fun j => integrable_secondDerivDiag hz l j)
  have hR : modeVel ι (fun σ y => secondDerivTrace (H σ y)) z.1 z.2 l =
      (1 / (2 * Real.pi) : ℂ) * ∫ τ in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Internal.ModeRotation.expFactor ι τ φ * ((∑ j : Fin 3, (1 : ℝ) * axialRot (-φ) (H (z.1 + τ)
          (axialRot φ z.2) (axialRot φ (unitVector j)) (axialRot φ (unitVector j))) l : ℝ) : ℂ) := by
    unfold modeVel
    rw [Internal.ModeRotation.modeAverage_eq]
    simp only [one_mul, sum_rot_diag]
  rw [hR, e]
  unfold modeSecondDeriv
  simp only [Internal.ModeRotation.modeAverage_eq, Complex.ofReal_one, one_mul]
  rw [Finset.mul_sum]

/-- For a field `u` with weak gradient `Du` of zero trace, the weak second derivative is symmetric
and `Σ_j ∂_l ∂_j u_j = 0` for each `l`, almost everywhere. Here the trace of `Du` vanishes almost
everywhere and the columns `c b` of `Du` have the weak gradients `Dc b`. The symmetry is
`Dc b y (e_a) = Dc a y (e_b)`, and the second identity is `Σ_j Dc j y (e_l) j = 0`. -/
theorem real_parts {u : Space → Space} {Du : Space → (Space →L[ℝ] Space)} {c : Fin 3 → Space → Space}
    {Dc : Fin 3 → Space → (Space →L[ℝ] Space)} (h1 : IsWeakGradient u Du)
    (h2 : ∀ b, IsWeakGradient (c b) (Dc b)) (hcol : ∀ b y n, c b y n = Du y (unitVector b) n)
    (hdiv : ∀ᵐ y, ∑ j : Fin 3, Du y (unitVector j) j = 0) :
    (∀ᵐ y, ∀ n a b : Fin 3, Dc b y (unitVector a) n = Dc a y (unitVector b) n) ∧
      ∀ᵐ y, ∀ l : Fin 3, ∑ j : Fin 3, Dc j y (unitVector l) j = 0 := by
  have hh : ∀ n a b : Fin 3, LocallyIntegrable (fun y => Dc b y (unitVector a) n) volume :=
    fun n a b => locInt_apply (h2 b).2.1 _ n
  have hg : ∀ n b : Fin 3, LocallyIntegrable (fun y => Du y (unitVector b) n) volume :=
    fun n b => locInt_apply h1.2.1 _ n
  have F1 : ∀ φ, IsTestFunction φ → ∀ a n : Fin 3,
      ∫ y, φ y * Du y (unitVector a) n = -∫ y, fderiv ℝ φ y (unitVector a) * u y n :=
    fun φ hφ a n => coord_weak h1 hφ a n
  have F2 : ∀ φ, IsTestFunction φ → ∀ a b n : Fin 3,
      ∫ y, φ y * Dc b y (unitVector a) n = -∫ y, fderiv ℝ φ y (unitVector a) * Du y (unitVector b) n := by
    intro φ hφ a b n
    rw [coord_weak (h2 b) hφ a n]
    simp only [hcol]
  refine ⟨?_, ?_⟩
  · refine ae_all_iff.2 fun n => ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
    exact ae_symm (u := fun n y => u y n) (g := fun n b y => Du y (unitVector b) n)
      (h := fun n a b y => Dc b y (unitVector a) n) hh F1 F2 n a b
  · refine ae_all_iff.2 fun l => ?_
    exact ae_trace (g := fun n b y => Du y (unitVector b) n)
      (h := fun n a b y => Dc b y (unitVector a) n) hg hh F2 hdiv l

/-- For an array `h` symmetric in its last two indices, with `Σ_j h(j, l, j) = 0` and
`Σ_j h(l, j, j) = w_l`, `Σ_{i,j,m,n} ε_{ijl} ε_{imn} h(n, j, m) = w_l`. Here `ε` is the alternating
symbol. -/
theorem contraction_eq (h : Fin 3 × Fin 3 × Fin 3 → ℂ) (w : Fin 3 → ℂ)
    (S : ∀ n a b, h (n, a, b) = h (n, b, a)) (T0 : ∀ l, ∑ j : Fin 3, h (j, l, j) = 0)
    (T1 : ∀ l, ∑ j : Fin 3, h (l, j, j) = w l) (l : Fin 3) :
    ∑ i : Fin 3, ∑ j : Fin 3, ∑ m : Fin 3, ∑ n : Fin 3,
      (alternatingSymbol i j l : ℂ) * (alternatingSymbol i m n : ℂ) * h (n, j, m) = w l := by
  have t1 := T1 l
  have t0 := T0 l
  have s0 := S 0 0 l
  have s1 := S 1 1 l
  have s2 := S 2 2 l
  simp only [Fin.sum_univ_three] at t1 t0 ⊢
  fin_cases l <;> simp [alternatingSymbol] at t1 t0 s0 s1 s2 ⊢ <;> linear_combination t1 - t0 - s0 - s1 - s2

end CurlWeight.Internal.SumSecondPartialsModes

open CurlWeight.Internal.SumSecondPartialsModes in
/-- If `ModeDerivativeHolds` holds, the double contraction of a second derivative mode of a
perturbation is the mode of the trace, almost everywhere. For every perturbation `(v, G, H, g)` and
every mode `ι`, for almost every time and almost every point,
`Σ_{i,j,m,n} ε_{ijl} ε_{imn} H_ι(n, j, m) = (tr H)_ι(l)` for `l = 0, 1, 2`. Here `H_ι` is
`modeSecondDeriv ι H`, `(tr H)_ι` is the mode `modeVel ι` of `secondDerivTrace (H σ y)` and `ε` is
`alternatingSymbol`. -/
theorem CurlWeight.Internal.ae_modeSlice_sumSecondPartials (hD : ModeDerivativeHolds) {Γ : Set Symmetry} {P : ℝ}
    {v : ℝ → Space → Space} {G : ℝ → Space → (Space →L[ℝ] Space)}
    {H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    {g : ℝ → Space → Space} (hv : IsPerturbation Γ P v G H g) (ι : ℤ × ℤ) :
    ∀ᵐ σ, ∀ᵐ y, ∀ l : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, ∑ m : Fin 3, ∑ n : Fin 3,
      (alternatingSymbol i j l : ℂ) * (alternatingSymbol i m n : ℂ) * modeSecondDeriv ι H σ y (n, j, m)
        = modeVel ι (fun σ y => secondDerivTrace (H σ y)) σ y l := by
  obtain ⟨c1, c2, c3⟩ := hD Γ P v G H g hv ι
  obtain ⟨-, -, hlH⟩ := perturbationLocalIntegrabilityHolds_proof Γ P v G H g hv
  have horb := Internal.ModeRotation.ae_integrable_orbit axialRotationHolds_proof hlH
  have horb' : ∀ᵐ σ, ∀ᵐ y, Integrable (fun p : ℝ × ℝ => H (σ + p.1) (axialRot p.2 y))
      Internal.ModeRotation.boxMeasure :=
    Measure.ae_ae_of_ae_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure Space)) horb
  have c3' : ∀ᵐ σ, ∀ᵐ y, ∑ i : Fin 3, modeGrad ι G σ y (i, i) = 0 :=
    Measure.ae_ae_of_ae_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure Space)) c3
  filter_upwards [c1, c2, c3', horb'] with σ h1 h2 h3 h4
  have hre := real_parts h1.1 (fun b => (h2 b).1)
    (fun b y n => by rw [reVec_apply, reMat_coord])
    (by
      filter_upwards [h3] with y hy
      simp only [reMat_coord]
      rw [← Complex.re_sum, hy, Complex.zero_re])
  have him := real_parts h1.2 (fun b => (h2 b).2)
    (fun b y n => by rw [imVec_apply, imMat_coord])
    (by
      filter_upwards [h3] with y hy
      simp only [imMat_coord]
      rw [← Complex.im_sum, hy, Complex.zero_im])
  filter_upwards [hre.1, hre.2, him.1, him.2, h4] with y r1 r2 i1 i2 hy
  refine contraction_eq (modeSecondDeriv ι H σ y) _ ?_ ?_ (fun l => modeSecondDeriv_trace_eq ι (z := (σ, y)) hy l)
  · intro n a b
    have e1 := r1 n a b
    have e2 := i1 n a b
    simp only [reMat_coord, imMat_coord] at e1 e2
    exact Complex.ext e1 e2
  · intro l
    have e1 := r2 l
    have e2 := i2 l
    simp only [reMat_coord, imMat_coord] at e1 e2
    exact Complex.ext (by rw [Complex.re_sum, e1, Complex.zero_re])
      (by rw [Complex.im_sum, e2, Complex.zero_im])

end Coercive

end Breakdown
