/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FreqTr.StatementsExport
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Complex.Numbers

/-!
# For smooth fields of class `H¹` the symbol gives back the field and its derivatives

A smooth divergence-free field `f` with `f` and `∇f` in `L²` (`IsH1Field`) can be read back from its
symbol: `ofGrad f` lies in `Sig`, and almost everywhere `velocity (embedX f) = f` and
`partialX j (embedX f) = ∂ⱼf`. This is `Breakdown.Freq.h1Consistency`, which proves `H1Consistency`
from `FieldOpRealized`, `FreqTrConjSym` and `VelocityInvertsHalfSsp`.
`NavierStokes.Unforced.FreqTr.Realization` closes it as `Breakdown.Freq.h1Consistency_holds` and
passes it to `Breakdown.Freq.bilinH1Formula`.

## Motivation

A smooth solution of the equations at a positive time is a smooth divergence-free field with
`f` and `∇f` in `L²`. Is its symbol in `X`, and do the velocity and the derivatives read off
from the symbol agree with `f` and `∂ⱼf`? The proof that a mild solution from a test field is
a smooth solution needs this (`Breakdown.MildRegular`, step 3 of the chain;
question `unforced`). Every headline chain reaches the module.

## The idea

For such a field the Fourier transform `f̂` exists in `L²`. The derivative of `f` in the sense
of tempered distributions is its classical derivative, so `F(∂ₖf) = 2πi ξₖ f̂` almost
everywhere. Then `ofGrad f = 2π|ξ| f̂`. The transform `f̂` is conjugate symmetric because `f` is
real, and `ξ · f̂ = 0` because `div f = 0`; so `f̂`, and with it `ofGrad f`, lies in `Sig`. The
symbol `embedX f` is `2π|ξ|` times the element `f̂` of `X`. The statement
`VelocityInvertsHalfSsp` says that in this situation the velocity of the symbol is the inverse
transform of `f̂`, which is `f`. The derivative `partialX j` multiplies the symbol by
`i ξⱼ/|ξ|`, which gives `2πi ξⱼ f̂`, the transform of `∂ⱼf`.

## Main results

* **all** `Breakdown.Freq.h1Consistency`: let `f` be smooth and divergence free with `f` and
  its first partial derivatives in `L²` (`IsH1Field`). Then `ofGrad f` lies in `Sig`, and
  almost everywhere `velocity (embedX f) = f` and `partialX j (embedX f) = ∂ⱼf`. Hypotheses:
  `FieldOpRealized`, `FreqTrConjSym` and `VelocityInvertsHalfSsp`.
* **all** `Breakdown.Freq.Internal.H1Consistency.hat_mem_sig`: the Fourier transform of such a
  field lies in `Sig`.
* **all** `Breakdown.Freq.Internal.H1Consistency.ofGrad_ae`: almost everywhere,
  `ofGrad f (ξ) = 2π|ξ| f̂(ξ)`.
* **all** `Breakdown.Freq.Internal.H1Consistency.freqTr_partial_ae`: almost everywhere,
  `F(∂ₖf)(ξ) = 2πi ξₖ f̂(ξ)`.
* **all** `Breakdown.Freq.Internal.H1Consistency.lineDeriv_eq`: the distributional derivative
  of `f` in the direction `eₖ` is the distribution of `∂ₖf`.
* **general lemma** `Breakdown.Freq.Internal.H1Consistency.mem_sig_iff`: `h` lies in `Sig` exactly
  when `reflConj h = h` and the component of `h` along `ξ` is zero.
* **general lemma** `Breakdown.Freq.Internal.H1Consistency.mem_sig_of_ae`: the product of an element
  of `Sig` with an even real function, if it is in `L²`, lies in `Sig`.
* **general lemma** `Breakdown.Freq.Internal.H1Consistency.ae_zero_of_rapid`: a locally integrable
  function whose integral against every Schwartz function is zero vanishes almost everywhere.

There are 28 further lemmas on symbols and multipliers.

## Relations

The statement `Breakdown.Freq.H1Consistency` and the class `Breakdown.Freq.IsH1Field` are
defined in `NavierStokes.Unforced.FreqTr.StatementsExport`.
`NavierStokes.Unforced.FreqTr.Realization` closes the theorem as
`Breakdown.Freq.h1Consistency_holds` and uses it for `Breakdown.Freq.bilinH1Formula`;
`NavierStokes.Unforced.Uniqueness.Space` passes it to `Breakdown.SmoothFlow.mildRegular_of_freq`.
Its lemmas are reused in `Cert` (`NavierStokes.Unforced.Cert.ProjectionSpec`,
`NavierStokes.Unforced.Cert.TestDense`), `CertTorus`, `Torus`, `FracCell` and `FracCert`.

The module uses the shared lemma `Breakdown.Freq.toPhys_freqTr_complexify` of
`NavierStokes.Unforced.FreqTr.Basic`.

## What stays open

Nothing inside the folder: `NavierStokes.Unforced.FreqTr.Realization` proves the hypotheses.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff FourierTransform

noncomputable section

namespace Breakdown.Freq

namespace Internal.H1Consistency

open SchwartzMap LineDeriv

theorem coord_div_norm_le (ξ : Space) (k : Fin 3) : ‖((ξ k : ℝ) : ℂ) / ((‖ξ‖ : ℝ) : ℂ)‖ ≤ 1 := by
  have hk : |ξ k| ≤ ‖ξ‖ := by
    have := PiLp.norm_apply_le ξ k
    simpa [Real.norm_eq_abs] using this
  rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, norm_norm]
  exact div_le_one_of_le₀ hk (norm_nonneg _)

theorem derivSymbol_ae (h1 : FieldOpRealized) (k : Fin 3) (g : L2C) :
    (fieldOp id (fun ξ => cmul (derivSymbol k ξ)) g : Space → Coef) =ᵐ[volume]
      fun ξ => derivSymbol k ξ • g ξ :=
  symbol_ae h1 _ (by unfold derivSymbol; fun_prop) (fun ξ => by
    unfold derivSymbol
    rw [mul_div_assoc, norm_mul, Complex.norm_I, one_mul]
    exact coord_div_norm_le ξ k) g

theorem integrable_rapid_smul (g : 𝓢(Space, ℂ)) {w : Space → Coef} (hw : MemLp w 2 volume) :
    Integrable (fun x => g x • w x) volume := by
  have h : MemLp ((g : Space → ℂ) • w) 1 volume := (g.memLp 2 two_ne_zero volume).smul hw
  exact memLp_one_iff_integrable.1 h

theorem memLp_complexify {f : Space → Space} (hf : MemLp f 2 volume) :
    MemLp (fun x => complexifyVec (f x)) 2 volume :=
  complexifyVec.comp_memLp' hf

/-- For `f` with `IsH1Field f`, the derivative of `f` in the direction `eₖ` as a tempered
distribution is the distribution of `∂ₖf`. `IsH1Field f` says that `f` is smooth and divergence free
with `f` and its first partial derivatives in `L²`. -/
theorem lineDeriv_eq {f : Space → Space} (hf : IsH1Field f) (k : Fin 3) :
    ∂_{unitVector k} (Lp.toTemperedDistribution (complexify (toLpOrZero 2 f))) =
      Lp.toTemperedDistribution (complexify (toLpOrZero 2 (partialField f k))) := by
  obtain ⟨hs, -, hf2, hd2⟩ := hf
  ext1 g
  rw [TemperedDistribution.lineDerivOp_apply_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply]
  have e1 : ∫ x, (-∂_{unitVector k} g) x • (complexify (toLpOrZero 2 f) : Space → Coef) x =
      ∫ x, (-∂_{unitVector k} g) x • complexifyVec (f x) := by
    apply integral_congr_ae
    filter_upwards [ae_complexify _ hf2] with x hx
    rw [hx]
  have e2 : ∫ x, g x • (complexify (toLpOrZero 2 (partialField f k)) : Space → Coef) x =
      ∫ x, g x • complexifyVec (partialField f k x) := by
    apply integral_congr_ae
    filter_upwards [ae_complexify _ (hd2 k)] with x hx
    rw [hx]
  rw [e1, e2]
  have hdiff : Differentiable ℝ f := hs.differentiable (by simp)
  have key := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := volume) (v := unitVector k)
    (B := (ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] Coef →L[ℝ] Coef))
    (f := fun x => g x) (f' := fun x => ∂_{unitVector k} g x)
    (g := fun x => complexifyVec (f x)) (g' := fun x => complexifyVec (partialField f k x))
    (integrable_rapid_smul _ (memLp_complexify hf2))
    (integrable_rapid_smul _ (memLp_complexify (hd2 k)))
    (integrable_rapid_smul _ (memLp_complexify hf2))
    (fun x _ => by
      rw [SchwartzMap.lineDerivOp_apply]
      exact (g.differentiableAt).lineDifferentiableAt.hasLineDerivAt)
    (fun x _ => ((complexifyVec.hasFDerivAt.comp x (hdiff x).hasFDerivAt).hasLineDerivAt (unitVector k)))
  simp only [ContinuousLinearMap.lsmul_apply] at key
  rw [key]
  simp [integral_neg]

/-- A locally integrable function whose integral against every Schwartz function is zero vanishes
almost everywhere. -/
theorem ae_zero_of_rapid {w : Space → Coef} (hw : LocallyIntegrable w volume)
    (h : ∀ g : 𝓢(Space, ℂ), ∫ x, g x • w x = 0) : ∀ᵐ x ∂volume, w x = 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hw
  intro g g_smooth g_cpt
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := g_cpt.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  rw [← h (hg₁.toSchwartzMap hg₂)]
  congr 1

/-- For `f` with `IsH1Field f`, the Fourier transform of `∂ₖf` is `2πi ξₖ f̂(ξ)` for almost every
`ξ`. Here `f̂` is the transform `freqTrR` of the class of `f` in `L²`. -/
theorem freqTr_partial_ae {f : Space → Space} (hf : IsH1Field f) (k : Fin 3) :
    (freqTrR (complexify (toLpOrZero 2 (partialField f k))) : Space → Coef) =ᵐ[volume]
      fun ξ => ((2 * π * Complex.I) * ((ξ k : ℝ) : ℂ)) •
        (freqTrR (complexify (toLpOrZero 2 f)) : Space → Coef) ξ := by
  set U := complexify (toLpOrZero 2 f) with hU
  set V := complexify (toLpOrZero 2 (partialField f k)) with hV
  have hD := congrArg (fun T => 𝓕 T) (lineDeriv_eq hf k)
  rw [TemperedDistribution.fourier_lineDerivOp_eq, Lp.fourier_toTemperedDistribution_eq,
    Lp.fourier_toTemperedDistribution_eq] at hD
  have hc : Continuous (fun ξ : Space => (2 * π * Complex.I) * ((ξ k : ℝ) : ℂ)) := by fun_prop
  have hloc : LocallyIntegrable (fun ξ => ((𝓕 V : L2C) : Space → Coef) ξ -
      ((2 * π * Complex.I) * ((ξ k : ℝ) : ℂ)) • ((𝓕 U : L2C) : Space → Coef) ξ) volume :=
    ((Lp.memLp _).locallyIntegrable (by norm_num)).sub
      (((Lp.memLp _).locallyIntegrable (by norm_num)).continuous_smul hc)
  have hz := ae_zero_of_rapid hloc (fun g => ?_)
  · filter_upwards [hz] with ξ hξ
    exact sub_eq_zero.1 hξ
  have hg := congrArg (fun T => T g) hD
  simp only [smul_apply, TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply] at hg
  rw [SchwartzMap.smulLeftCLM_apply (by fun_prop)] at hg
  rw [← hU, ← hV] at hg
  have hin : ∀ x : Space, inner ℝ x (unitVector k) = x k := fun x => by
    rw [unitVector, EuclideanSpace.inner_single_right]
    simp
  simp only [hin] at hg
  have hi1 : Integrable (fun x => g x • ((𝓕 V : L2C) : Space → Coef) x) :=
    integrable_rapid_smul g (Lp.memLp _)
  have hi2 : Integrable (fun x => (((x k : ℝ) : ℂ) • g x) • ((𝓕 U : L2C) : Space → Coef) x) := by
    have := integrable_rapid_smul
      (SchwartzMap.smulLeftCLM ℂ (fun x : Space => ((inner ℝ x (unitVector k) : ℝ) : ℂ)) g)
      (Lp.memLp (𝓕 U : L2C))
    rw [SchwartzMap.smulLeftCLM_apply (by fun_prop)] at this
    simpa only [hin] using this
  have hpt : ∀ x, g x • (((𝓕 V : L2C) : Space → Coef) x -
      (2 * π * Complex.I * ((x k : ℝ) : ℂ)) • ((𝓕 U : L2C) : Space → Coef) x) =
      g x • ((𝓕 V : L2C) : Space → Coef) x -
        (2 * π * Complex.I) • ((((x k : ℝ) : ℂ) • g x) • ((𝓕 U : L2C) : Space → Coef) x) := fun x => by
    simp only [smul_sub, smul_smul, smul_eq_mul]
    congr 2
    ring
  have hi3 : Integrable (fun x => (2 * π * Complex.I) •
      ((((x k : ℝ) : ℂ) • g x) • ((𝓕 U : L2C) : Space → Coef) x)) := by
    convert hi2.smul (2 * π * Complex.I) using 1
  simp_rw [hpt]
  rw [integral_sub hi1 hi3, integral_smul, hg, sub_self]

theorem ae_zero_of_rapid_scalar {w : Space → ℂ} (hw : LocallyIntegrable w volume)
    (h : ∀ g : 𝓢(Space, ℂ), ∫ x, g x • w x = 0) : ∀ᵐ x ∂volume, w x = 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hw
  intro g g_smooth g_cpt
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := g_cpt.comp_left rfl
  have hg₂ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  rw [← h (hg₁.toSchwartzMap hg₂)]
  congr 1

theorem integral_freqTr_swap (V : L2C) (g : 𝓢(Space, ℂ)) :
    ∫ x, g x • ((𝓕 V : L2C) : Space → Coef) x = ∫ x, (𝓕 g) x • (V : Space → Coef) x := by
  have h := congrArg (fun T => T g) (Lp.fourier_toTemperedDistribution_eq V)
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at h
  exact h.symm

theorem integral_coord (h : Space → Coef) (hh : Integrable h volume) (i : Fin 3) :
    ∫ x, (h x) i = (∫ x, h x) i :=
  (EuclideanSpace.proj i : Coef →L[ℂ] ℂ).integral_comp_comm hh

theorem div_freqTr_ae {f : Space → Space} (hf : IsH1Field f) :
    ∀ᵐ ξ ∂volume, ∑ i : Fin 3,
      (freqTrR (complexify (toLpOrZero 2 (partialField f i))) : Space → Coef) ξ i = 0 := by
  obtain ⟨-, hdiv, -, hd2⟩ := hf
  set V : Fin 3 → L2C := fun i => complexify (toLpOrZero 2 (partialField f i)) with hVdef
  have hloc : ∀ i : Fin 3, LocallyIntegrable (fun ξ => ((𝓕 (V i) : L2C) : Space → Coef) ξ i) volume :=
    fun i => (((EuclideanSpace.proj i : Coef →L[ℂ] ℂ).comp_memLp' (Lp.memLp (𝓕 (V i) : L2C))).locallyIntegrable
      (by norm_num))
  apply ae_zero_of_rapid_scalar (locallyIntegrable_finsetSum _ (fun i _ => hloc i))
  intro g
  have step : ∀ i : Fin 3, ∫ ξ, g ξ • ((𝓕 (V i) : L2C) : Space → Coef) ξ i =
      ∫ x, (𝓕 g) x • (V i : Space → Coef) x i := by
    intro i
    have e1 := integral_coord (fun ξ => g ξ • ((𝓕 (V i) : L2C) : Space → Coef) ξ)
      (integrable_rapid_smul g (Lp.memLp _)) i
    have e2 := integral_coord (fun x => (𝓕 g) x • (V i : Space → Coef) x)
      (integrable_rapid_smul _ (Lp.memLp _)) i
    simp only [PiLp.smul_apply] at e1 e2
    rw [e1, e2, integral_freqTr_swap]
  have hint : ∀ i : Fin 3, Integrable (fun x => (𝓕 g) x • (V i : Space → Coef) x i) volume := by
    intro i
    have := (EuclideanSpace.proj i : Coef →L[ℂ] ℂ).integrable_comp
      (integrable_rapid_smul (𝓕 g) (Lp.memLp (V i)))
    exact this
  have hint2 : ∀ i : Fin 3, Integrable (fun ξ => g ξ • ((𝓕 (V i) : L2C) : Space → Coef) ξ i) volume := by
    intro i
    exact (EuclideanSpace.proj i : Coef →L[ℂ] ℂ).integrable_comp
      (integrable_rapid_smul g (Lp.memLp (𝓕 (V i) : L2C)))
  simp_rw [Finset.smul_sum]
  rw [integral_finsetSum _ (fun i _ => hint2 i), Finset.sum_congr rfl (fun i _ => step i),
    ← integral_finsetSum _ (fun i _ => hint i)]
  have hae : ∀ i : Fin 3, (V i : Space → Coef) =ᵐ[volume] fun x => complexifyVec (partialField f i x) :=
    fun i => ae_complexify _ (hd2 i)
  rw [integral_eq_zero_of_ae]
  filter_upwards [ae_all_iff.2 hae] with x hx
  simp only [Pi.zero_apply]
  rw [← Finset.smul_sum]
  simp only [hx]
  have hd := hdiv x
  unfold divergenceAt at hd
  have : ∑ i : Fin 3, (complexifyVec (partialField f i x)) i = ((∑ i : Fin 3, (fderiv ℝ f x (unitVector i)) i : ℝ) : ℂ) := by
    simp [complexifyVec, partialField]
  rw [this, hd]
  simp

/-- `h` in `L²(ℝ³; ℂ³)` lies in `Sig` exactly when `reflConj h = h` and
`fieldOp id longitudinal h = 0`. The second condition stands for a zero component of `h` along `ξ`.
-/
theorem mem_sig_iff (h : L2C) : h ∈ Sig ↔ reflConj h = h ∧ fieldOp id longitudinal h = 0 := by
  simp only [Sig, Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    sub_apply, ContinuousLinearMap.id_apply, sub_eq_zero]

/-- If `FieldOpRealized` holds, the product of an element `s` of `Sig` with an even real function
`ρ` lies in `Sig`, if it is in `L²`. Precisely, `h` in `L²(ℝ³; ℂ³)` with `h ξ = ρ ξ • s ξ` for
almost every `ξ` lies in `Sig`. -/
theorem mem_sig_of_ae (h1 : FieldOpRealized) {s h : L2C} (hs : s ∈ Sig) (ρ : Space → ℝ)
    (hρ : ∀ ξ, ρ (-ξ) = ρ ξ) (hh : (h : Space → Coef) =ᵐ[volume] fun ξ => ρ ξ • s ξ) : h ∈ Sig := by
  rw [mem_sig_iff] at hs ⊢
  obtain ⟨hs1, hs2⟩ := hs
  constructor
  · apply Lp.ext
    have hsr := reflConj_ae h1 s
    rw [hs1] at hsr
    filter_upwards [reflConj_ae h1 h, ae_comp_neg hh, hsr, hh] with ξ e1 e2 e3 e4
    rw [e1, e2, e4, hρ, map_smul, e3]
  · apply Lp.ext
    have hsl := longitudinal_ae h1 s
    rw [hs2] at hsl
    filter_upwards [longitudinal_ae h1 h, hh, hsl, Lp.coeFn_zero Coef 2 (volume : Measure Space)]
      with ξ e1 e2 e3 e4
    rw [e1, e2, map_smul, ← e3, e4]
    simp

theorem grad_sum (ξ : Space) (hξ : ξ ≠ 0) :
    ∑ k : Fin 3, gradSymbol k ξ * (2 * π * Complex.I * ((ξ k : ℝ) : ℂ)) =
      (((2 * π * ‖ξ‖ : ℝ)) : ℂ) := by
  have hn : ((‖ξ‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hξ)
  have hn2 : ((‖ξ‖ : ℝ) : ℂ) ^ 2 = ∑ k, ((ξ k : ℝ) : ℂ) ^ 2 := by exact_mod_cast EuclideanSpace.real_norm_sq_eq ξ
  unfold gradSymbol
  simp_rw [neg_I_div_mul_two_pi_I]
  rw [← Finset.sum_div, ← Finset.mul_sum, ← hn2]
  push_cast
  field_simp

theorem deriv_mul (j : Fin 3) (ξ : Space) (hξ : ξ ≠ 0) :
    derivSymbol j ξ * (((2 * π * ‖ξ‖ : ℝ)) : ℂ) = 2 * π * Complex.I * ((ξ j : ℝ) : ℂ) := by
  have hn : ((‖ξ‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hξ)
  unfold derivSymbol
  push_cast
  field_simp

/-- If `FieldOpRealized` holds, then for `f` with `IsH1Field f`, `ofGrad f (ξ) = 2π|ξ| f̂(ξ)` for
almost every `ξ`. Here `f̂` is the transform `freqTrR` of the class of `f` in `L²`. -/
theorem ofGrad_ae (h1 : FieldOpRealized) {f : Space → Space} (hf : IsH1Field f) :
    (ofGrad f : Space → Coef) =ᵐ[volume]
      fun ξ => (2 * π * ‖ξ‖) • (freqTrR (complexify (toLpOrZero 2 f)) : Space → Coef) ξ := by
  filter_upwards [coeFn_sum3 (fun k => fieldOp id (fun ξ => cmul (gradSymbol k ξ))
      (freqTrR (complexify (toLpOrZero 2 (partialField f k))))),
    ae_all_iff.2 (fun k => gradOp_ae h1 k (freqTrR (complexify (toLpOrZero 2 (partialField f k))))),
    ae_all_iff.2 (fun k => freqTr_partial_ae hf k), Measure.ae_ne volume 0] with ξ e1 e2 e3 hξ
  rw [ofGrad, e1]
  simp_rw [e2, e3, smul_smul, ← Finset.sum_smul, grad_sum ξ hξ, Complex.coe_smul]

/-- If `FieldOpRealized` and `FreqTrConjSym` hold, the Fourier transform of a field `f` with
`IsH1Field f` lies in `Sig`. The transform is `freqTrR` of the class of `f` in `L²`, and
`IsH1Field f` says that `f` is smooth and divergence free with `f` and its first partial derivatives
in `L²`. -/
theorem hat_mem_sig (h1 : FieldOpRealized) (h2 : FreqTrConjSym) {f : Space → Space}
    (hf : IsH1Field f) : freqTrR (complexify (toLpOrZero 2 f)) ∈ Sig := by
  rw [mem_sig_iff]
  refine ⟨h2 _, ?_⟩
  apply Lp.ext
  filter_upwards [longitudinal_ae h1 (freqTrR (complexify (toLpOrZero 2 f))),
    Lp.coeFn_zero Coef 2 (volume : Measure Space), div_freqTr_ae hf,
    ae_all_iff.2 (fun k => freqTr_partial_ae hf k)] with ξ e1 e2 e3 e4
  rw [e1, e2, longitudinal_eq]
  simp only [e4, PiLp.smul_apply, smul_eq_mul] at e3
  have hsum : ∑ i : Fin 3, ((ξ i : ℝ) : ℂ) *
      (freqTrR (complexify (toLpOrZero 2 f)) : Space → Coef) ξ i = 0 := by
    have h' : (2 * π * Complex.I) * ∑ i : Fin 3, ((ξ i : ℝ) : ℂ) *
        (freqTrR (complexify (toLpOrZero 2 f)) : Space → Coef) ξ i = 0 := by
      rw [← e3, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    exact (mul_eq_zero.1 h').resolve_left (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
  have hinner : inner ℂ (freqVec ξ) ((freqTrR (complexify (toLpOrZero 2 f)) : Space → Coef) ξ) = 0 := by
    rw [← hsum, PiLp.inner_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [freqVec, complexifyVec, mul_comm]
  rw [hinner]
  simp

end Internal.H1Consistency

open Internal.H1Consistency in
/-- If `FieldOpRealized`, `FreqTrConjSym` and `VelocityInvertsHalfSsp` hold, then `H1Consistency`
holds. It says that, for `f` smooth and divergence free with `f` and its first partial derivatives
in `L²` (`IsH1Field`), `ofGrad f` lies in `Sig`, and almost everywhere `velocity (embedX f) = f` and
`partialX j (embedX f) = ∂ⱼf`. -/
theorem h1Consistency (h1 : FieldOpRealized) (h2 : FreqTrConjSym) (h3 : VelocityInvertsHalfSsp) :
    H1Consistency := by
  intro f hf
  have hs := hat_mem_sig h1 h2 hf
  have hog := ofGrad_ae h1 hf
  have hmem : ofGrad f ∈ Sig := mem_sig_of_ae h1 hs (fun ξ => 2 * π * ‖ξ‖) (fun ξ => by simp) hog
  have hemb : (embedX f : L2C) = ofGrad f := by rw [embedX, dite_eq_left hmem]
  refine ⟨hmem, ?_, fun j => ?_⟩
  · have hhalf : IsHalfSspOf ⟨_, hs⟩ (embedX f) := by
      unfold IsHalfSspOf
      rw [hemb]
      exact hog
    filter_upwards [h3 _ _ hhalf, toPhys_freqTr_complexify (toLpOrZero 2 f), toLpOrZero_coe hf.2.2.1]
      with x e1 e2 e3
    exact e1.trans (e2.trans e3)
  · have heq : fieldOp id (fun ξ => cmul (derivSymbol j ξ)) (ofGrad f) =
        freqTrR (complexify (toLpOrZero 2 (partialField f j))) := by
      apply Lp.ext
      filter_upwards [derivSymbol_ae h1 j (ofGrad f), hog, freqTr_partial_ae hf j, Measure.ae_ne volume 0]
        with ξ e1 e2 e3 hξ
      rw [e1, e2, e3, ← Complex.coe_smul, smul_smul, deriv_mul j ξ hξ]
    have hp : partialX j (embedX f) = toPhys (freqTrR (complexify (toLpOrZero 2 (partialField f j)))) := by
      show toPhys (fieldOp id (fun ξ => cmul (derivSymbol j ξ)) (embedX f : L2C)) = _
      rw [hemb, heq]
    rw [hp]
    exact (toPhys_freqTr_complexify _).trans (toLpOrZero_coe (hf.2.2.2 j))

end Breakdown.Freq
