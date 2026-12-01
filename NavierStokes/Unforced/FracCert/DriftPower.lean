/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.FracCert.StFree
public import NavierStokes.Unforced.FreqTr.VelocityInjective
public import PDE.Analysis.Complex.Definitions

/-!
# The pairing of the drift term with the weak fractional power, reduced to the Fourier side

## Motivation

The uniqueness of the free linear problem `D(v) + P = F` and the uniform bounds of held
solutions need the pairing of the drift field `D(v)` with the weak fractional power `P` of
`v`. This module states its value and reduces it to two statements on the Fourier side. It
serves the analogue with fractional dissipation of the step "a certificate gives a weak
profile" (question `unforced`); the cell layer of the unforced equations also reaches it.

## The idea

Let `S` be the Fourier transform of `-Δv` (`secondSymbol H`) and `h = (2π|ξ|)⁻² S`, the
transform of `v`. The transform of `P` is `(2π|ξ|)^(2α-2) S = (2π|ξ|)^(2α) h`. By
Plancherel's identity `⟨D(v), P⟩` is the integral of the transform of `D(v)` against
`(2π|ξ|)^(2α) h`. The claim is the value `(3/2 - 5/(4α)) ∫ (2π|ξ|)^(2α) |h|²`: the factor is
`1 - 1/(2α)` from the term `v`, minus `(3 - 2α)/(4α)` from `(y·∇)v`, and the rotation
contributes nothing. It follows from two statements. First, the transform of `D(v)` is
given weakly by `h` and the adjoint operator `flowAdjoint α a`, tested against smooth
symbols with compact support away from zero. Second, a weak identity of this form implies
the value of the pairing.

## Main results

* **all** `Breakdown.SteadyCert.driftPower_of`: the proposition `DriftPowerStatement`: for
  `1 < α < 5/4`, a second order field `(v, G, H)` with a weak fractional power `P` and with
  `driftField α a v G` in `L²`, the function `(2π|ξ|)^(2α-4) |S|²` is integrable and
  `l2Pair (driftField α a v G) P = (3/2 - 5/(4α)) ∫ (2π|ξ|)^(2α-4) |S|²`. Hypotheses:
  `SecondSymbolEnergyStatement`, `WeakPowerSymbolStatement`, `DriftPairSymbolStatement`.
* **all** `Breakdown.SteadyCert.driftPairSymbol_of`: `DriftPairSymbolStatement` from
  `SecondSymbolEnergyStatement`, `DriftSymbolWeakStatement` and `FlowPairingStatement`.
* **definition** `Breakdown.SteadyCert.DriftPairSymbolStatement`: the same value for the
  integral of the transform of `D(v)` against `(2π|ξ|)^(2α-2) S`, when this function is in
  `L²`.
* **definition** `Breakdown.SteadyCert.DriftSymbolWeakStatement`: for every test symbol
  `ψ`, the integral of the transform of `D(v)` against `ψ` equals the integral of `h`
  against `flowAdjoint α a ψ`.
* **definition** `Breakdown.SteadyCert.FlowPairingStatement`: if `D`, `(2π|ξ|) h` and
  `(2π|ξ|)^(2α) h` are in `L²` and `∫ D·ψ = ∫ h·flowAdjoint α a ψ` for every test symbol
  `ψ`, then `∫ D·(2π|ξ|)^(2α) h = (3/2 - 5/(4α)) ∫ (2π|ξ|)^(2α) |h|²`.
* **definition** `Breakdown.SteadyCert.flowAdjoint`, `Breakdown.SteadyCert.IsFreqTest`,
  `Breakdown.SteadyCert.freqTurn`: the operator
  `(1 - 1/(2α)) ψ + (1/(2α)) (ξ·∇)ψ - a ((e₃×ξ)·∇)ψ + a e₃×ψ` on symbols; the test symbols
  (smooth, of compact support, zero near the origin); the axial turn of a complex vector.
* **general lemma** `Breakdown.SteadyCert.Internal.DriftPower.l2Pair_eq`: for `F`, `E` in `L²`,
  `l2Pair F E` is the integral of the real inner product of their transforms.
* and 8 further lemmas, most of them on the powers `freqPow s ξ = (2π|ξ|)^s`.
* **general lemma** `Breakdown.SteadyCert.flowAdjoint_eq_zero`, in the last section of the file:
  basic facts that several modules use. Each has its own docstring.

## Relations

`Breakdown.SteadyCert.DriftPowerStatement`, `Breakdown.SteadyCert.secondSymbol` and
`Breakdown.SteadyCert.freqPow` are defined in `NavierStokes.Unforced.FracCert.StFree`. The
two statements on the Fourier side are proved by `Breakdown.SteadyCert.driftSymbolWeak` and
`Breakdown.SteadyCert.flowPairing_of_integral`. `NavierStokes.Unforced.FracCert.Main` closes
the hypotheses (`Breakdown.SteadyCert.ChainInternal.driftPower_holds`) and passes the result
to `Breakdown.SteadyCert.freeUnique_of`;
`NavierStokes.Unforced.FracCert.HeldStateLimitBBound` also uses both theorems.

## What stays open

Nothing inside the module. The two statements on the Fourier side are hypotheses here; the
modules `NavierStokes.Unforced.FracCert.DriftSymbolWeak` and
`NavierStokes.Unforced.FracCert.FlowPairing` prove them.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Real

noncomputable section

namespace Breakdown

namespace SteadyCert

def DriftPairSymbolStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsSecondOrderField m v G H →
    MemLp (driftField α a v G) 2 volume →
    MemLp (fun ξ => freqPow (2 * α - 2) ξ • (secondSymbol H : Space → Coef) ξ) 2 volume →
    ∫ ξ, inner ℝ ((fieldSymbol (driftField α a v G) : Space → Coef) ξ)
        (freqPow (2 * α - 2) ξ • (secondSymbol H : Space → Coef) ξ) =
      (3 / 2 - 5 / (4 * α)) * ∫ ξ, freqPow (2 * α - 4) ξ * ‖(secondSymbol H : Space → Coef) ξ‖ ^ 2

namespace Internal.DriftPower

theorem freqPow_le {α : ℝ} (h1 : 1 ≤ α) (h2 : α < 2) (ξ : Space) :
    freqPow (2 * α - 4) ξ ≤ (freqPow 2 ξ)⁻¹ + 1 := by
  unfold freqPow
  set k : ℝ := 2 * π * ‖ξ‖ with hk
  have k0 : 0 ≤ k := by positivity
  rcases k0.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by linarith)]
    positivity
  · rcases le_total k 1 with hk1 | hk1
    · have : k ^ (2 * α - 4) ≤ k ^ (-2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge h hk1 (by linarith)
      rw [Real.rpow_neg h.le] at this
      have : 0 ≤ (1 : ℝ) := zero_le_one
      linarith
    · have : k ^ (2 * α - 4) ≤ k ^ (0 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
      rw [Real.rpow_zero] at this
      have : 0 ≤ (k ^ (2 : ℝ))⁻¹ := by positivity
      linarith

theorem measurable_freqPow (s : ℝ) : Measurable (freqPow s) := by
  unfold freqPow
  exact (measurable_const.mul measurable_norm).pow_const s

theorem integrable_weighted {α : ℝ} (h1 : 1 ≤ α) (h2 : α < 2) (S : Freq.L2C)
    (hS : Integrable (fun ξ => ‖(S : Space → Coef) ξ‖ ^ 2 / freqPow 2 ξ)) :
    Integrable (fun ξ => freqPow (2 * α - 4) ξ * ‖(S : Space → Coef) ξ‖ ^ 2) := by
  have hS2 : Integrable (fun ξ => ‖(S : Space → Coef) ξ‖ ^ 2) :=
    (Lp.memLp S).integrable_norm_pow two_ne_zero
  refine Integrable.mono' (hS.add hS2) ?_ (Filter.Eventually.of_forall fun ξ => ?_)
  · exact (measurable_freqPow _).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable S).norm.pow 2)
  · have h0 : 0 ≤ freqPow (2 * α - 4) ξ := by unfold freqPow; positivity
    have hs : 0 ≤ ‖(S : Space → Coef) ξ‖ ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 hs)]
    have := mul_le_mul_of_nonneg_right (freqPow_le h1 h2 ξ) hs
    simp only [Pi.add_apply]
    rw [div_eq_mul_inv]
    nlinarith

theorem l2Pair_eq {F E : Space → Space} (hF : MemLp F 2 volume) (hE : MemLp E 2 volume) :
    l2Pair F E = ∫ ξ, inner ℝ ((fieldSymbol F : Space → Coef) ξ) ((fieldSymbol E : Space → Coef) ξ) := by
  rw [← L2.inner_def]
  unfold fieldSymbol
  rw [Freq.Internal.VelocityInjective.freqTrR_inner, Freq.Internal.VelocityInjective.complexify_inner,
    L2.inner_def]
  unfold l2Pair
  apply integral_congr_ae
  filter_upwards [Freq.toLpOrZero_coe hF, Freq.toLpOrZero_coe hE] with y h1 h2
  rw [h1, h2]

end Internal.DriftPower

open Internal.DriftPower in
theorem driftPower_of (h1 : SecondSymbolEnergyStatement) (h2 : WeakPowerSymbolStatement)
    (h3 : DriftPairSymbolStatement) : DriftPowerStatement := by
  intro α hα1 hα2 a m v G H P hv hP hD
  have hint := integrable_weighted hα1.le (by linarith) (secondSymbol H) (h1 m v G H hv).1
  refine ⟨hint, ?_⟩
  have hPS := h2 α hα1 (by linarith) m v G H P hv hP
  have hmem : MemLp (fun ξ => freqPow (2 * α - 2) ξ • (secondSymbol H : Space → Coef) ξ) 2 volume :=
    (Lp.memLp (fieldSymbol P)).ae_eq hPS
  rw [l2Pair_eq hD hP.1, ← h3 α hα1 hα2 a m v G H hv hD hmem]
  apply integral_congr_ae
  filter_upwards [hPS] with ξ hξ
  rw [hξ]


def freqTurn (z : Coef) : Coef :=
  EuclideanSpace.single 0 (-(z 1)) + EuclideanSpace.single 1 (z 0)

def IsFreqTest (ψ : Space → Coef) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ (0 : Space) ∉ tsupport ψ

def flowAdjoint (α a : ℝ) (ψ : Space → Coef) (ξ : Space) : Coef :=
  (1 - 1 / (2 * α)) • ψ ξ + (1 / (2 * α)) • fderiv ℝ ψ ξ ξ - a • fderiv ℝ ψ ξ (axialTurn ξ)
    + a • freqTurn (ψ ξ)

def DriftSymbolWeakStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (m : ℕ) (v : Space → Space) (G : Space → (Space →L[ℝ] Space))
    (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)), IsSecondOrderField m v G H →
    MemLp (driftField α a v G) 2 volume → ∀ ψ : Space → Coef, IsFreqTest ψ →
    ∫ ξ, inner ℝ ((fieldSymbol (driftField α a v G) : Space → Coef) ξ) (ψ ξ) =
      ∫ ξ, inner ℝ ((freqPow 2 ξ)⁻¹ • (secondSymbol H : Space → Coef) ξ) (flowAdjoint α a ψ ξ)

def FlowPairingStatement : Prop :=
  ∀ α : ℝ, 1 < α → α < 5 / 4 → ∀ (a : ℝ) (D h : Space → Coef), MemLp D 2 volume →
    MemLp (fun ξ => freqPow 1 ξ • h ξ) 2 volume → MemLp (fun ξ => freqPow (2 * α) ξ • h ξ) 2 volume →
    (∀ ψ : Space → Coef, IsFreqTest ψ →
      ∫ ξ, inner ℝ (D ξ) (ψ ξ) = ∫ ξ, inner ℝ (h ξ) (flowAdjoint α a ψ ξ)) →
    ∫ ξ, inner ℝ (D ξ) (freqPow (2 * α) ξ • h ξ) =
      (3 / 2 - 5 / (4 * α)) * ∫ ξ, freqPow (2 * α) ξ * ‖h ξ‖ ^ 2

namespace Internal.DriftPower

theorem freqPow_mul {ξ : Space} (hξ : ξ ≠ 0) (s t : ℝ) :
    freqPow s ξ * freqPow t ξ = freqPow (s + t) ξ := by
  unfold freqPow
  rw [Real.rpow_add (by positivity)]

theorem freqPow_inv (ξ : Space) (s : ℝ) : (freqPow s ξ)⁻¹ = freqPow (-s) ξ := by
  unfold freqPow
  rw [Real.rpow_neg (by positivity)]

theorem freqPow_nonneg (ξ : Space) (s : ℝ) : 0 ≤ freqPow s ξ := by
  unfold freqPow; positivity

end Internal.DriftPower

open Internal.DriftPower in
theorem driftPairSymbol_of (h1 : SecondSymbolEnergyStatement) (hA : DriftSymbolWeakStatement)
    (hB : FlowPairingStatement) : DriftPairSymbolStatement := by
  intro α hα1 hα2 a m v G H hv hD hmem
  set S : Space → Coef := (secondSymbol H : Space → Coef) with hSdef
  set h : Space → Coef := fun ξ => (freqPow 2 ξ)⁻¹ • S ξ with hhdef
  have hSm : AEStronglyMeasurable S volume := Lp.aestronglyMeasurable _
  have hhm : AEStronglyMeasurable h volume :=
    ((measurable_freqPow 2).inv.aestronglyMeasurable).smul hSm
  have hm1 : MemLp (fun ξ => freqPow 1 ξ • h ξ) 2 volume := by
    have hmeas : AEStronglyMeasurable (fun ξ => freqPow 1 ξ • h ξ) volume :=
      (measurable_freqPow 1).aestronglyMeasurable.smul hhm
    rw [memLp_two_iff_integrable_sq_norm hmeas]
    refine (h1 m v G H hv).1.congr ?_
    filter_upwards [Measure.ae_ne volume 0] with ξ hξ
    simp only [hhdef, smul_smul, norm_smul, Real.norm_eq_abs]
    have hc : freqPow 1 ξ * (freqPow 2 ξ)⁻¹ = freqPow (-1) ξ := by
      rw [freqPow_inv, freqPow_mul hξ]; norm_num
    have hsq : freqPow (-1) ξ ^ 2 = (freqPow 2 ξ)⁻¹ := by
      rw [sq, freqPow_mul hξ, freqPow_inv]; norm_num
    rw [abs_of_nonneg (mul_nonneg (freqPow_nonneg _ _) (inv_nonneg.2 (freqPow_nonneg _ _))),
      mul_pow, hc, hsq, div_eq_mul_inv, mul_comm]
  have hm2 : MemLp (fun ξ => freqPow (2 * α) ξ • h ξ) 2 volume := by
    refine hmem.ae_eq ?_
    filter_upwards [Measure.ae_ne volume 0] with ξ hξ
    simp only [hhdef, smul_smul]
    rw [freqPow_inv, freqPow_mul hξ]
    congr 2
  have key := hB α hα1 hα2 a _ h (Lp.memLp _) hm1 hm2 (hA α hα1 hα2 a m v G H hv hD)
  have e1 : ∫ ξ, inner ℝ ((fieldSymbol (driftField α a v G) : Space → Coef) ξ)
        (freqPow (2 * α - 2) ξ • S ξ) =
      ∫ ξ, inner ℝ ((fieldSymbol (driftField α a v G) : Space → Coef) ξ)
        (freqPow (2 * α) ξ • h ξ) := by
    apply integral_congr_ae
    filter_upwards [Measure.ae_ne volume 0] with ξ hξ
    simp only [hhdef, smul_smul]
    rw [freqPow_inv, freqPow_mul hξ]
    congr 3
  have e2 : ∫ ξ, freqPow (2 * α) ξ * ‖h ξ‖ ^ 2 = ∫ ξ, freqPow (2 * α - 4) ξ * ‖S ξ‖ ^ 2 := by
    apply integral_congr_ae
    filter_upwards [Measure.ae_ne volume 0] with ξ hξ
    simp only [hhdef, norm_smul, Real.norm_eq_abs]
    rw [abs_of_nonneg (inv_nonneg.2 (freqPow_nonneg _ _)), freqPow_inv, mul_pow, ← mul_assoc, sq,
      freqPow_mul hξ, freqPow_mul hξ]
    congr 2
    ring
  rw [e1, key, e2]

end SteadyCert

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown.SteadyCert

open MeasureTheory Real Filter in
open scoped ContDiff ENNReal Topology in
/-- For `φ : ℝ³ → ℂ³`, reals `α`, `a` and a point `ξ` outside the closed support `tsupport φ`,
`flowAdjoint α a φ ξ = 0`. Both `φ ξ` and the derivative of `φ` at `ξ` vanish, and each term of
`flowAdjoint α a φ ξ` is linear in one of them. -/
theorem flowAdjoint_eq_zero (α a : ℝ) {φ : Space → Coef} {ξ : Space}
    (hξ : ξ ∉ tsupport φ) : flowAdjoint α a φ ξ = 0 := by
  have h0 := image_eq_zero_of_notMem_tsupport hξ
  have h1 : fderiv ℝ φ ξ = 0 :=
    Function.notMem_support.1 (fun hm => hξ (support_fderiv_subset ℝ hm))
  have h2 : SteadyCert.freqTurn 0 = 0 := by ext i; fin_cases i <;> simp [SteadyCert.freqTurn]
  simp [flowAdjoint, h0, h1, h2]

end Breakdown.SteadyCert
