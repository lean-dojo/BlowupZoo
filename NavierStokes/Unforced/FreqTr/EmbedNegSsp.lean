/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FreqTr.Statements
public import PDE.Analysis.Complex.Definitions

/-!
# The symbol of minus the Laplacian of a test field

For a test field `φ`, the symbol of `-Δφ` is the symbol of `φ` multiplied by `4π²|ξ|²`. The main
result is `Breakdown.Freq.embedNegSsp`: if `FieldOpRealized` and `EmbedMem` hold, then
`IsSspOf (embedX φ) (embedX (negSsp φ))` for every test field `φ`, that is
`embedX (negSsp φ) (ξ) = 4π²|ξ|² • embedX φ (ξ)` almost everywhere.
`NavierStokes.Unforced.FreqTr.Realization` closes it as `Breakdown.Freq.embedNegSsp_holds` and
passes it to `Breakdown.Freq.mildOfWeak`.

## Motivation

The weak form of the equations pairs a solution with `-Δφ` for a test field `φ`. On the Fourier
side this should be the multiplication of the symbol by `4π²|ξ|²`. The module proves it; the
density of test fields and the passage from weak to mild solutions use it. It serves the
realization of the equations on the Fourier side (step 1 of the chain; question `unforced`).
Every headline chain reaches it.

## The idea

A test field `φ` is smooth with compact support, so its complexification is a Schwartz
function, and so are its derivatives. For Schwartz functions the Fourier transform of `∂ₖS` is
`2πi ξₖ Ŝ`. Hence the transform of `∂ₖ(-Δφ)` is `4π²|ξ|²` times the transform of `∂ₖφ`, and the
same factor appears in the symbols `ofGrad`. The field `-Δφ` is again a test field: it is
smooth, has compact support, and its divergence is `-Δ(div φ) = 0`, because partial derivatives
of a smooth field commute. A test field is a decay field, so both symbols lie in `Sig`.

## Main results

* **all** `Breakdown.Freq.embedNegSsp`: for every test field `φ`, almost everywhere
  `embedX (negSsp φ) (ξ) = 4π²|ξ|² • embedX φ (ξ)`, that is, `IsSspOf (embedX φ)
  (embedX (negSsp φ))`. Hypotheses: `FieldOpRealized` and `EmbedMem`.
* **all** `Breakdown.Freq.Internal.EmbedNegSsp.ofGrad_negSsp_ae`: the same identity for the
  symbols `ofGrad` in `L²`.
* **definition** `Breakdown.Freq.Internal.EmbedNegSsp.pd`: the partial derivative of a map on
  `ℝ³` in the direction of the `k`-th unit vector.
* **general lemma** `Breakdown.Freq.Internal.EmbedNegSsp.sumSecondPartialsAt_eq`: for a smooth field
  the sum of the second partial derivatives is `∑ᵢ ∂ᵢ∂ᵢf`.
* **general lemma** `Breakdown.Freq.Internal.EmbedNegSsp.freqTr_pd_apply`: for a Schwartz function
  `S`, `F(∂ₖS)(ξ) = 2πi ξₖ F(S)(ξ)`.
* **general lemma** `Breakdown.Freq.Internal.EmbedNegSsp.complexify_toLpOrZero`,
  `Breakdown.Freq.freqTrR_toLp` (in `NavierStokes.Unforced.FreqTr.Basic`): for a field whose
  complexification is a Schwartz function, the class in `L²` and its Fourier transform are those of
  the Schwartz function.

There are 22 further lemmas and definitions on partial derivatives.

* **general lemma** `Breakdown.Freq.Internal.EmbedNegSsp.pd_add`,
  `Breakdown.Freq.Internal.EmbedNegSsp.pd_pd_eq_zero`,
  `Breakdown.Freq.Internal.EmbedNegSsp.pd_scale`, in the last section of the file: basic facts that
  several modules use. Each has its own docstring.

## Relations

The hypotheses are statements of `NavierStokes.Unforced.FreqTr.Statements`.
`NavierStokes.Unforced.FreqTr.Realization` closes the theorem as
`Breakdown.Freq.embedNegSsp_holds` and uses it for `Breakdown.Freq.niceApprox` and
`Breakdown.Freq.mildOfWeak`. Lemmas of the module are reused in
`NavierStokes.Unforced.Cert.SupBoundTestField`, `NavierStokes.Unforced.Cert.FreeTransportRescaled`,
`NavierStokes.Unforced.Frac.SpaceGradient`, `NavierStokes.Unforced.Torus.ShellR3` and in modules
of `CellReduction`, `CertTorus` and `FracCell`.

The module uses the shared lemmas `Breakdown.Freq.negSsp_isTestField` of
`NavierStokes.Unforced.FreqTr.Basic`, and `Breakdown.isDecayField_of_isTestField` of
`NavierStokes.Unforced.Base.Realization`.

## What stays open

Nothing inside the folder: `NavierStokes.Unforced.FreqTr.Realization` proves the hypotheses.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real
open scoped ENNReal ContDiff

noncomputable section

namespace Breakdown.Freq

open LineDeriv FourierTransform SchwartzMap

namespace Internal.EmbedNegSsp

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The partial derivative of a map on `ℝ³` in the direction of the `k`-th unit vector. -/
def pd (f : Space → F) (k : Fin 3) : Space → F := fun x => fderiv ℝ f x (unitVector k)

theorem contDiff_pd {f : Space → F} (hf : ContDiff ℝ ∞ f) (k : Fin 3) : ContDiff ℝ ∞ (pd f k) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem pd_neg (f : Space → F) (k : Fin 3) : pd (fun x => -f x) k = fun x => -pd f k x := by
  funext x
  simp [pd]

theorem pd_sum {ι : Type*} (s : Finset ι) (g : ι → Space → F) (hg : ∀ i, Differentiable ℝ (g i))
    (k : Fin 3) : pd (fun x => ∑ i ∈ s, g i x) k = fun x => ∑ i ∈ s, pd (g i) k x := by
  funext x
  simp only [pd]
  rw [fderiv_fun_sum (fun i _ => (hg i) x)]
  simp

theorem pd_clm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G)
    {g : Space → F} (hg : Differentiable ℝ g) (k : Fin 3) :
    pd (fun x => L (g x)) k = fun x => L (pd g k x) := by
  funext x
  show fderiv ℝ (L ∘ g) x (unitVector k) = _
  rw [((L.hasFDerivAt).comp x (hg x).hasFDerivAt).fderiv]
  rfl

theorem pd_pd {f : Space → F} (hf : ContDiff ℝ ∞ f) (i j : Fin 3) (x : Space) :
    pd (pd f i) j x = fderiv ℝ (fderiv ℝ f) x (unitVector j) (unitVector i) := by
  show fderiv ℝ (fun y => fderiv ℝ f y (unitVector i)) x (unitVector j) = _
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x
  rw [fderiv_clm_apply h1 (differentiableAt_const _)]
  simp

/-- For a smooth field `f`, `sumSecondPartialsAt f x = ∑ᵢ ∂ᵢ∂ᵢf (x)`, with the partial derivatives
`pd`. -/
theorem sumSecondPartialsAt_eq {f : Space → Space} (hf : ContDiff ℝ ∞ f) (x : Space) :
    sumSecondPartialsAt f x = ∑ i, pd (pd f i) i x := by
  simp only [sumSecondPartialsAt, iteratedFDeriv_two_apply, pd_pd hf]
  rfl

theorem negSsp_eq {f : Space → Space} (hf : ContDiff ℝ ∞ f) :
    negSsp f = fun x => -∑ j, pd (pd f j) j x := by
  funext x
  simp [negSsp, sumSecondPartialsAt_eq hf]

end Internal.EmbedNegSsp

namespace Internal.EmbedNegSsp

theorem hasCompactSupport_pd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Space → F}
    (hf : HasCompactSupport f) (k : Fin 3) : HasCompactSupport (pd f k) :=
  hf.fderiv_apply ℝ _

end Internal.EmbedNegSsp

namespace Internal.EmbedNegSsp

/-- For a Schwartz function `S`, the Fourier transform satisfies `𝓕(∂ₖS)(ξ) = 2πi ξₖ 𝓕(S)(ξ)`. -/
theorem freqTr_pd_apply (S : 𝓢(Space, Coef)) (k : Fin 3) (ξ : Space) :
    𝓕 (∂_{unitVector k} S) ξ = ((2 * π * Complex.I) * ((ξ k : ℝ) : ℂ)) • 𝓕 S ξ := by
  have : (inner ℝ · (unitVector k)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (unitVector k)).hasTemperateGrowth
  rw [fourier_lineDerivOp_eq, _root_.smul_apply, smulLeftCLM_apply_apply this,
    ← Complex.coe_smul, smul_smul]
  simp [unitVector, EuclideanSpace.inner_single_right]

theorem coe_lineDeriv_eq {S : 𝓢(Space, Coef)} {g : Space → Space} (hg : Differentiable ℝ g)
    (hS : ⇑S = fun x => complexifyVec (g x)) (k : Fin 3) :
    ⇑(∂_{unitVector k} S : 𝓢(Space, Coef)) = fun x => complexifyVec (pd g k x) := by
  funext x
  rw [lineDerivOp_apply_eq_fderiv, hS]
  exact congrFun (pd_clm complexifyVec hg k) x

theorem complexify_toLpOrZero {S : 𝓢(Space, Coef)} {h : Space → Space}
    (hS : ⇑S = fun x => complexifyVec (h x)) : complexify (toLpOrZero 2 h) = S.toLp 2 := by
  have hm : MemLp h 2 volume := by
    have e : h = ⇑realVec ∘ ⇑S := by
      funext x
      simp [hS, realVec_complexifyVec]
    rw [e]
    exact realVec.comp_memLp' (S.memLp 2 two_ne_zero)
  unfold toLpOrZero
  rw [dite_eq_left hm]
  apply Lp.ext
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := volume) complexifyVec (hm.toLp h),
    hm.coeFn_toLp, S.coeFn_toLp (p := 2) two_ne_zero] with x h1 h2 h3
  change (ContinuousLinearMap.compLpL 2 volume complexifyVec (hm.toLp h) : Space → Coef) x = _
  rw [h1, h2, h3, hS]

theorem ofGrad_ae (h1 : FieldOpRealized) {f : Space → Space} {T : Fin 3 → 𝓢(Space, Coef)}
    (hT : ∀ k, ⇑(T k) = fun x => complexifyVec (pd f k x)) :
    (ofGrad f : Space → Coef) =ᵐ[volume] fun ξ => ∑ k, cmul (gradSymbol k ξ) (𝓕 (T k) ξ) := by
  have e : ofGrad f = ∑ k, fieldOp id (fun ξ => cmul (gradSymbol k ξ)) ((𝓕 (T k)).toLp 2) := by
    unfold ofGrad
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show partialField f k = pd f k from rfl, complexify_toLpOrZero (hT k), freqTrR_toLp]
  have hr : ∀ᵐ ξ ∂volume, ∀ k, (fieldOp id (fun ξ => cmul (gradSymbol k ξ))
      ((𝓕 (T k)).toLp 2) : Space → Coef) ξ = cmul (gradSymbol k ξ) (𝓕 (T k) ξ) := by
    refine ae_all_iff.2 fun k => ?_
    filter_upwards [ofgrad_fieldOp_ae h1 k ((𝓕 (T k)).toLp 2), (𝓕 (T k)).coeFn_toLp (p := 2) two_ne_zero] with ξ a b
    rw [a, b]
  rw [e]
  filter_upwards [coeFn_sum3 _, hr] with ξ hs hk
  rw [hs]
  exact Finset.sum_congr rfl fun k _ => hk k

end Internal.EmbedNegSsp

namespace Internal.EmbedNegSsp

theorem ssp_scalar (ξ : Space) (k : Fin 3) :
    -∑ j, ((2 * π * Complex.I) * ((ξ k : ℝ) : ℂ)) *
      (((2 * π * Complex.I) * ((ξ j : ℝ) : ℂ)) * ((2 * π * Complex.I) * ((ξ j : ℝ) : ℂ))) =
      ((sspFactor ξ : ℝ) : ℂ) * ((2 * π * Complex.I) * ((ξ k : ℝ) : ℂ)) := by
  have hn : ‖ξ‖ ^ 2 = ∑ j, ξ j ^ 2 := EuclideanSpace.real_norm_sq_eq ξ
  simp only [sspFactor, hn, Fin.sum_univ_three]
  push_cast
  linear_combination (-8 * (π : ℂ) ^ 3 * Complex.I * ((ξ k : ℝ) : ℂ) *
    (((ξ 0 : ℝ) : ℂ) ^ 2 + ((ξ 1 : ℝ) : ℂ) ^ 2 + ((ξ 2 : ℝ) : ℂ) ^ 2)) * Complex.I_sq

/-- If `FieldOpRealized` holds, then for a test field `φ`,
`ofGrad (negSsp φ) (ξ) = 4π²|ξ|² • ofGrad φ (ξ)` for almost every `ξ`. Here `negSsp φ` is `-Δφ`. -/
theorem ofGrad_negSsp_ae (h1 : FieldOpRealized) {φ : Space → Space} (hφ : IsTestField φ) :
    ∀ᵐ ξ ∂volume, (ofGrad (negSsp φ) : Space → Coef) ξ =
      sspFactor ξ • (ofGrad φ : Space → Coef) ξ := by
  have hsm : ContDiff ℝ ∞ (fun x => complexifyVec (φ x)) := complexifyVec.contDiff.comp hφ.1
  have hcs : HasCompactSupport (fun x => complexifyVec (φ x)) :=
    hφ.2.1.comp_left (map_zero complexifyVec)
  set Φ : 𝓢(Space, Coef) := hcs.toSchwartzMap hsm
  have hΦ : ⇑Φ = fun x => complexifyVec (φ x) := rfl
  have d0 := differentiable_of hφ.1
  have d1 : ∀ j, Differentiable ℝ (pd φ j) := fun j => differentiable_of (contDiff_pd hφ.1 j)
  have d2 : ∀ j, Differentiable ℝ (pd (pd φ j) j) := fun j =>
    differentiable_of (contDiff_pd (contDiff_pd hφ.1 j) j)
  have c1 : ∀ j, ⇑(∂_{unitVector j} Φ : 𝓢(Space, Coef)) = fun x => complexifyVec (pd φ j x) :=
    coe_lineDeriv_eq d0 hΦ
  have c2 : ∀ j, ⇑(∂_{unitVector j} (∂_{unitVector j} Φ) : 𝓢(Space, Coef)) =
      fun x => complexifyVec (pd (pd φ j) j x) := fun j => coe_lineDeriv_eq (d1 j) (c1 j) j
  have c3 : ∀ j k, ⇑(∂_{unitVector k} (∂_{unitVector j} (∂_{unitVector j} Φ)) : 𝓢(Space, Coef)) =
      fun x => complexifyVec (pd (pd (pd φ j) j) k x) := fun j k => coe_lineDeriv_eq (d2 j) (c2 j) k
  let T : Fin 3 → 𝓢(Space, Coef) := fun k => ∂_{unitVector k} Φ
  let U : Fin 3 → 𝓢(Space, Coef) := fun k =>
    -∑ j, (∂_{unitVector k} (∂_{unitVector j} (∂_{unitVector j} Φ)) : 𝓢(Space, Coef))
  have hU : ∀ k, ⇑(U k) = fun x => complexifyVec (pd (negSsp φ) k x) := by
    intro k
    funext x
    rw [negSsp_eq hφ.1, pd_neg, pd_sum _ _ d2]
    simp [U, c3]
  have hF : ∀ k ξ, 𝓕 (U k) ξ = sspFactor ξ • 𝓕 (T k) ξ := by
    intro k ξ
    simp only [U, T, FourierTransform.fourier_neg, fourier_sum, _root_.neg_apply, _root_.sum_apply,
      freqTr_pd_apply, smul_smul]
    rw [← Complex.coe_smul, smul_smul, ← Finset.sum_smul, ← neg_smul, ssp_scalar]
  filter_upwards [ofGrad_ae h1 (T := U) hU, ofGrad_ae h1 (T := T) c1] with ξ a b
  rw [a, b, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hF, ContinuousLinearMap.map_smul]

end Internal.EmbedNegSsp

/-- If `FieldOpRealized` and `EmbedMem` hold, then `EmbedNegSsp` holds:
`IsSspOf (embedX φ) (embedX (negSsp φ))` for every test field `φ`. That is,
`embedX (negSsp φ) (ξ) = 4π²|ξ|² • embedX φ (ξ)` almost everywhere, where `negSsp φ` is `-Δφ`. -/
theorem embedNegSsp (h1 : FieldOpRealized) (h2 : EmbedMem) :
    EmbedNegSsp := by
  intro φ hφ
  have a := h2 _ (isDecayField_of_isTestField hφ)
  have b := h2 _ (isDecayField_of_isTestField (negSsp_isTestField hφ))
  unfold IsSspOf embedX
  rw [dite_eq_left a, dite_eq_left b]
  exact Internal.EmbedNegSsp.ofGrad_negSsp_ae h1 hφ

end Breakdown.Freq

/-! ### Lemmas shared by several modules -/

namespace Breakdown.Freq.Internal.EmbedNegSsp

section

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

/-- If `g : ℝ³ → ℝ` is differentiable, then for all reals `k`, `c` and every index `i`, the partial
derivative of `y ↦ k * g (c • y)` in direction `i` is `y ↦ k * c * pd g i (c • y)`, where
`pd g i x = fderiv ℝ g x (unitVector i)`. By the chain rule. -/
theorem pd_scale {g : Breakdown.Space → ℝ} (hg : Differentiable ℝ g) (k c : ℝ) (i : Fin 3) :
    pd (fun y => k * g (c • y)) i = fun y => k * c * pd g i (c • y) := by
  funext y
  have hl : HasFDerivAt (fun y : Breakdown.Space => c • y) (c • ContinuousLinearMap.id ℝ Breakdown.Space) y :=
    (hasFDerivAt_id y).const_smul c
  have h : HasFDerivAt (fun y => k * g (c • y))
      (k • ((fderiv ℝ g (c • y)).comp (c • ContinuousLinearMap.id ℝ Breakdown.Space))) y :=
    ((hg (c • y)).hasFDerivAt.comp y hl).const_mul k
  simp only [pd]
  rw [h.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
  ring

/-- If `f`, `g : ℝ³ → ℝ³` are differentiable, then for every index `i`,
`pd (fun y => f y + g y) i = fun y => pd f i y + pd g i y`, where `pd f i` is the partial
derivative `x ↦ fderiv ℝ f x (unitVector i)`. -/
theorem pd_add {f g : Space → Space} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (i : Fin 3) : pd (fun y => f y + g y) i = fun y => pd f i y + pd g i y := by
  funext y
  simp only [pd]
  rw [fderiv_fun_add (hf y) (hg y)]
  rfl

/-- If `a : ℝ³ → ℝ` equals a constant `c` on a neighbourhood of `z`, then for all indices `i`, `j`
the second partial derivative `pd (pd a i) j` vanishes at `z`. The first partial derivative
`pd a i` is zero on a neighbourhood of `z`. -/
theorem pd_pd_eq_zero {a : Space → ℝ} {z : Space} {c : ℝ}
    (h : a =ᶠ[𝓝 z] fun _ => c) (i j : Fin 3) : EmbedNegSsp.pd (EmbedNegSsp.pd a i) j z = 0 := by
  have h1 : EmbedNegSsp.pd a i =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
    filter_upwards [h.eventually_nhds] with y hy
    show fderiv ℝ a y (unitVector i) = 0
    rw [Filter.EventuallyEq.fderiv_eq (show a =ᶠ[𝓝 y] fun _ => c from hy)]
    simp
  show fderiv ℝ (EmbedNegSsp.pd a i) z (unitVector j) = 0
  rw [h1.fderiv_eq]
  simp

end

end Breakdown.Freq.Internal.EmbedNegSsp
