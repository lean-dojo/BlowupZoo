/-
Authors: Levent Alpöge, Tristan Buckmaster

The lemmas of this file come from modules of the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419), where each was proved in
several modules. They are included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Cert.Statement
public import NavierStokes.Unforced.Space.Measure
public import NavierStokes.Unforced.Space.Calculus
public import PDE.Analysis.MeasureTheory.Lintegral

/-!
# Basic lemmas on the definitions of `Cert/Statement.lean`

The definitions of the certificate, such as `matSq`, `periodLIntegral` and `secondDerivTrace`, come
with basic facts that the proofs use again and again, and each of them is proved once here. The one
used most is `Breakdown.matSq_nonneg`: for every continuous linear map `M` of `ℝ³`, the number
`matSq M = ∑ i, ‖M (unitVector i)‖ ^ 2` is nonnegative. It is used in 54 other modules, and 136
modules use at least one of the 40 declarations, among them
`NavierStokes.Unforced.Cert.CoercivePieceField`.

## Motivation

Which basic facts about the definitions of `NavierStokes.Unforced.Cert.Statement` (The certificate
in its first form: data, conditions and the hypothesis) do the proofs of the library use again and
again? This module proves each of them once. The statement module holds its definitions in the order
of the statement file and has no lemma of this kind, so they are collected here (question
`unforced`).

## The idea

Each lemma is a short consequence of a definition: it unfolds the definition and closes the goal by
`simp`, `positivity`, `fun_prop` or a measurability argument, or by a computation of a few lines.
The definitions that occur most often in the statements are `Breakdown.matSq`,
`Breakdown.periodLIntegral`, `Breakdown.secondDerivTrace`, `Breakdown.matInner`,
`Breakdown.IsTimePeriodic` and `Breakdown.CertificateData`.

## Main results

* **general lemma** `Breakdown.matSq_nonneg`: for every continuous linear map `M` of `ℝ³`, the
  number `matSq M = ∑ i, ‖M (unitVector i)‖ ^ 2` is nonnegative (used in 54 modules).
* **general lemma** `Breakdown.continuous_entrySq`: the function `matSq`, which sends a continuous
  linear map `M` of `ℝ³` to `∑ i, ‖M (unitVector i)‖ ^ 2`, is continuous (used in 31 modules).
* **general lemma** `Breakdown.matNorm_le`: for every continuous linear map `G` of `ℝ³`,
  `matSq G ≤ 3 * ‖G‖ ^ 2`, with the operator norm on the right (used in 24 modules).
* **general lemma** `Breakdown.opNorm_sq_le_matSq`: for every continuous linear map `A` of `ℝ³`,
  `‖A‖ ^ 2 ≤ 3 * matSq A` (used in 17 modules).
* **general lemma** `Breakdown.continuous_matNorm`: the map `M ↦ matSq M` is continuous on the space
  of continuous linear maps of `ℝ³` (used in 15 modules).
* **general lemma** `Breakdown.continuous_secondDerivTrace`: the trace `secondDerivTrace`, which
  sends a continuous bilinear map `H` on `ℝ³` with values in `ℝ³` to
  `∑ j, H (unitVector j) (unitVector j)`, is continuous (used in 15 modules).
* **general lemma** `Breakdown.secondDerivTrace_continuous`: the map `A ↦ secondDerivTrace A` is
  continuous on the space of continuous bilinear maps on `ℝ³` with values in `ℝ³` (used in 13
  modules).
* **general lemma** `Breakdown.lt_top_of_le`: if `0 ≤ c`, `f σ y ≤ c * g σ y` for all `σ` and `y`,
  and `periodLIntegral g < ⊤`, then `periodLIntegral f < ⊤` (used in 11 modules).

There are 28 further lemmas of the same kind. Each has its own docstring.
* **definition** `Breakdown.gradientNorm`; **general lemma**
  `Breakdown.integrable_inner_of_periodic`, `Breakdown.locallyIntegrable_of_periodic_sq`,
  `Breakdown.actuator_integrable`, in the last section of the file: definitions and basic facts that
  several modules use. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.Cert.Statement`, `NavierStokes.Unforced.Space.Measure` and
`NavierStokes.Unforced.Space.Calculus`. 128 modules of the library use at least one of its lemmas;
those that use the most are `NavierStokes.Unforced.CellReduction.AdjointRepresentation`,
`NavierStokes.Unforced.Cert.CoercivePieceField` and
`NavierStokes.Unforced.CellReduction.AdjointPinCharge`.

## What stays open

Nothing is left unproved. The lemmas are specific to the definitions of the statement module and
have no use outside this library.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown

open MeasureTheory in
/-- For every continuous linear map `A` of `ℝ³`, `‖A‖ ^ 2 ≤ 3 * matSq A`. The operator norm is at
most the sum of the three norms `‖A (unitVector i)‖`, and the square of a sum of three numbers
is at most three times the sum of their squares. -/
theorem opNorm_sq_le_matSq (A : Space →L[ℝ] Space) : ‖A‖ ^ 2 ≤ 3 * matSq A := by
  have hle : ‖A‖ ≤ ‖A (Breakdown.unitVector 0)‖ + ‖A (Breakdown.unitVector 1)‖ + ‖A (Breakdown.unitVector 2)‖ := by
    refine A.opNorm_le_bound (by positivity) (fun x => ?_)
    have hx : x = x 0 • Breakdown.unitVector 0 + x 1 • Breakdown.unitVector 1 + x 2 • Breakdown.unitVector 2 := by
      ext i
      fin_cases i <;> simp [Breakdown.unitVector]
    have h0 : ‖x 0‖ ≤ ‖x‖ := PiLp.norm_apply_le x 0
    have h1 : ‖x 1‖ ≤ ‖x‖ := PiLp.norm_apply_le x 1
    have h2 : ‖x 2‖ ≤ ‖x‖ := PiLp.norm_apply_le x 2
    conv_lhs => rw [hx, map_add, map_add, map_smul, map_smul, map_smul]
    refine (norm_add₃_le).trans ?_
    rw [norm_smul, norm_smul, norm_smul]
    have := norm_nonneg (A (Breakdown.unitVector 0))
    have := norm_nonneg (A (Breakdown.unitVector 1))
    have := norm_nonneg (A (Breakdown.unitVector 2))
    nlinarith [mul_le_mul_of_nonneg_right h0 (norm_nonneg (A (Breakdown.unitVector 0))),
      mul_le_mul_of_nonneg_right h1 (norm_nonneg (A (Breakdown.unitVector 1))),
      mul_le_mul_of_nonneg_right h2 (norm_nonneg (A (Breakdown.unitVector 2)))]
  have hA0 := norm_nonneg A
  simp only [matSq, Fin.sum_univ_three]
  nlinarith [sq_nonneg (‖A (Breakdown.unitVector 0)‖ - ‖A (Breakdown.unitVector 1)‖),
    sq_nonneg (‖A (Breakdown.unitVector 1)‖ - ‖A (Breakdown.unitVector 2)‖), sq_nonneg (‖A (Breakdown.unitVector 0)‖ - ‖A (Breakdown.unitVector 2)‖),
    norm_nonneg (A (Breakdown.unitVector 0)), norm_nonneg (A (Breakdown.unitVector 1)), norm_nonneg (A (Breakdown.unitVector 2))]

section

open MeasureTheory
open scoped ContDiff ENNReal

/-- The pairing `(G, K) ↦ matInner G K` is continuous on pairs of continuous linear maps of `ℝ³`. -/
theorem continuous_matInner :
    Continuous (fun p : (Space →L[ℝ] Space) × (Space →L[ℝ] Space) => matInner p.1 p.2) :=
  continuous_finsetSum _ fun _ _ =>
    (continuous_fst.clm_apply continuous_const).inner (continuous_snd.clm_apply continuous_const)

/-- The function `matSq`, which sends a continuous linear map `M` of `ℝ³` to
`∑ i, ‖M (unitVector i)‖ ^ 2`, is continuous. -/
theorem continuous_entrySq : Continuous matSq :=
  continuous_finsetSum _ fun _ _ => (continuous_id.clm_apply continuous_const).norm.pow 2

/-- Let `H` be a field of continuous bilinear maps on `ℝ³`. If for each `j` the field
`y ↦ (H y).flip (unitVector j)` is almost everywhere strongly measurable, then so is
`y ↦ secondDerivTrace (H y)`. Each term `H y (unitVector j) (unitVector j)` of the trace is the
flipped map applied to `unitVector j`. -/
theorem formShift_trace_measurable {H : Space → (Space →L[ℝ] Space →L[ℝ] Space)}
    (hH : ∀ j : Fin 3, AEStronglyMeasurable (fun y => (H y).flip (unitVector j)) volume) :
    AEStronglyMeasurable (fun y => secondDerivTrace (H y)) volume := by
  have h : ∀ j : Fin 3,
      AEStronglyMeasurable (fun y => H y (unitVector j) (unitVector j)) volume := by
    intro j
    have h' := (hH j).apply_continuousLinearMap (unitVector j)
    simpa only [ContinuousLinearMap.flip_apply] using h'
  unfold secondDerivTrace
  exact Finset.aestronglyMeasurable_fun_sum _ (fun j _ => h j)

/-- For every continuous linear map `G` of `ℝ³`, `matSq G ≤ 3 * ‖G‖ ^ 2`, with the operator norm on
the right. Each of the three terms `‖G (unitVector i)‖ ^ 2` is at most `‖G‖ ^ 2`. -/
theorem matNorm_le (G : Space →L[ℝ] Space) : matSq G ≤ 3 * ‖G‖ ^ 2 := by
  unfold matSq
  have h : ∀ i : Fin 3, ‖G (Breakdown.unitVector i)‖ ^ 2 ≤ ‖G‖ ^ 2 := fun i => by
    have h1 : ‖G (Breakdown.unitVector i)‖ ≤ ‖G‖ := by
      calc ‖G (Breakdown.unitVector i)‖ ≤ ‖G‖ * ‖Breakdown.unitVector i‖ := G.le_opNorm _
        _ = ‖G‖ := by rw [show ‖Breakdown.unitVector i‖ = 1 by simp [Breakdown.unitVector], mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  calc ∑ i : Fin 3, ‖G (Breakdown.unitVector i)‖ ^ 2 ≤ ∑ _i : Fin 3, ‖G‖ ^ 2 := Finset.sum_le_sum fun i _ => h i
    _ = 3 * ‖G‖ ^ 2 := by simp

/-- If `0 ≤ c`, `f σ y ≤ c * g σ y` for all `σ` and `y`, and `periodLIntegral g < ⊤`, then
`periodLIntegral f < ⊤`. The integral of `f` is at most `ENNReal.ofReal c` times that of `g`. -/
theorem lt_top_of_le {f g : ℝ → Space → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hfg : ∀ σ y, f σ y ≤ c * g σ y) (hg : periodLIntegral g < ⊤) : periodLIntegral f < ⊤ := by
  unfold periodLIntegral at hg ⊢
  calc ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (f σ y)
      ≤ ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal c * ENNReal.ofReal (g σ y) := by
        refine lintegral_mono fun σ => lintegral_mono fun y => ?_
        rw [← ENNReal.ofReal_mul hc]
        exact ENNReal.ofReal_le_ofReal (hfg σ y)
    _ = ENNReal.ofReal c * ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (g σ y) := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg

/-- For `0 ≤ c` and every `a : ℝ → ℝ³ → ℝ`,
`periodLIntegral (fun σ y => c * a σ y) = ENNReal.ofReal c * periodLIntegral a`. -/
theorem periodLIntegral_const_mul {c : ℝ} (hc : 0 ≤ c) (a : ℝ → Space → ℝ) :
    periodLIntegral (fun σ y => c * a σ y) = ENNReal.ofReal c * periodLIntegral a := by
  unfold periodLIntegral
  simp_rw [ENNReal.ofReal_mul hc]
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- For continuous linear maps `X`, `Y` of `ℝ³`, `matSq (X + Y) ≤ 2 * matSq X + 2 * matSq Y`. For
each basis vector, `‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2` by the triangle inequality. -/
theorem colSq_add_le (X Y : Breakdown.Space →L[ℝ] Breakdown.Space) : matSq (X + Y) ≤ 2 * matSq X + 2 * matSq Y := by
  have key : ∀ a b : Breakdown.Space, ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b => by
    nlinarith [norm_add_le a b, norm_nonneg (a + b), norm_nonneg a, norm_nonneg b, sq_nonneg (‖a‖ - ‖b‖)]
  simp only [matSq, add_apply, Fin.sum_univ_three]
  linarith [key (X (unitVector 0)) (Y (unitVector 0)), key (X (unitVector 1)) (Y (unitVector 1)),
    key (X (unitVector 2)) (Y (unitVector 2))]

/-- For a continuous linear map `A` of `ℝ³` and a vector `w`, `‖A w‖ ≤ ‖w‖ * Real.sqrt (matSq A)`.
By Cauchy-Schwarz on the expansion `A w = ∑ k, w k • A (unitVector k)`. -/
theorem norm_apply_le_root (A : Space →L[ℝ] Space) (w : Space) :
    ‖A w‖ ≤ ‖w‖ * Real.sqrt (matSq A) := by
  rw [clm_apply_eq_sum A w, EuclideanSpace.norm_eq w]
  calc ‖∑ k : Fin 3, w k • A (unitVector k)‖ ≤ ∑ k : Fin 3, ‖w k‖ * ‖A (unitVector k)‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        simp only [norm_smul]
    _ ≤ Real.sqrt (∑ k : Fin 3, ‖w k‖ ^ 2) * Real.sqrt (∑ k : Fin 3, ‖A (unitVector k)‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = Real.sqrt (∑ k : Fin 3, ‖w k‖ ^ 2) * Real.sqrt (matSq A) := rfl

end

open MeasureTheory in
open scoped ENNReal in
/-- For continuous linear maps `A`, `B` of `ℝ³`, `matSq (A - B) ≤ 2 * matSq A + 2 * matSq B`. For
each basis vector, `‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2` by the parallelogram identity. -/
theorem matSq_sub_le (A B : Space →L[ℝ] Space) :
    matSq (A - B) ≤ 2 * matSq A + 2 * matSq B := by
  unfold matSq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sub_apply]
  nlinarith [norm_sub_sq_real (A (unitVector i)) (B (unitVector i)),
    norm_add_sq_real (A (unitVector i)) (B (unitVector i)), sq_nonneg ‖A (unitVector i) + B (unitVector i)‖]

section

open MeasureTheory Filter
open scoped ContDiff ENNReal

/-- If `IsCertificate d` holds, then for every parameter `p` and every time `σ` the map
`y ↦ d.profile p σ y` is twice continuously differentiable on `ℝ³`. -/
theorem profile_contDiff {k : ℕ} {d : CertificateData k} (hd : IsCertificate d) (p : Fin k → ℝ) (σ : ℝ) : ContDiff ℝ 2 (d.profile p σ) :=
  hd.profile_smooth.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

/-- The trace `secondDerivTrace`, which sends a continuous bilinear map `H` on `ℝ³` with values in
`ℝ³` to `∑ j, H (unitVector j) (unitVector j)`, is continuous. -/
theorem continuous_secondDerivTrace : Continuous secondDerivTrace :=
  continuous_finsetSum _ fun _ _ => (continuous_id.clm_apply continuous_const).clm_apply continuous_const

end

section

open MeasureTheory Filter
open scoped ContDiff ENNReal Topology

/-- For continuous linear maps `A`, `B` of `ℝ³` and a real `c`,
`matInner A (c • B) = c * matInner A B`, where `matInner A B` is the sum over `i` of the inner
products of `A (unitVector i)` and `B (unitVector i)`. -/
theorem matrixPairing_smul (A B : Space →L[ℝ] Space) (c : ℝ) : matInner A (c • B) = c * matInner A B := by
  simp [matInner, inner_smul_right, Finset.mul_sum]

/-- If `a σ y ≤ b σ y` for all `σ` and `y`, then `periodLIntegral a ≤ periodLIntegral b`, where
`periodLIntegral f` is the integral `∫⁻ σ in [0, 1], ∫⁻ y` of `ENNReal.ofReal (f σ y)`. -/
theorem periodLIntegral_mono {a b : ℝ → Space → ℝ} (h : ∀ σ y, a σ y ≤ b σ y) :
    periodLIntegral a ≤ periodLIntegral b :=
  lintegral_mono fun σ => lintegral_mono fun y => ENNReal.ofReal_le_ofReal (h σ y)

/-- If `V`, `Q` and each `b i` have period one in the time (`IsTimePeriodic`), then so has
`defectField P V Q b lam`. The time derivative of `V` is periodic because `V` is. -/
theorem defectField_periodic {k : ℕ} {P : ℝ} {V : ℝ → Space → Space} {Q : ℝ → Space → ℝ}
    {b : Fin k → ℝ → Space → Space} (lam : Fin k → ℝ) (hV : IsTimePeriodic V)
    (hQ : IsTimePeriodic Q) (hb : ∀ i, IsTimePeriodic (b i)) :
    IsTimePeriodic (defectField P V Q b lam) := by
  intro σ y
  have e1 : V (σ + 1) = V σ := funext (hV σ)
  have e2 : Q (σ + 1) = Q σ := funext (hQ σ)
  have e3 : deriv (fun s => V s y) (σ + 1) = deriv (fun s => V s y) σ := by
    rw [← deriv_comp_add_const]
    exact congrArg (fun g : ℝ → Space => deriv g σ) (funext fun s => hV s y)
  have e4 : ∀ i, b i (σ + 1) y = b i σ y := fun i => hb i σ y
  simp only [defectField, e1, e2, e3, e4]

/-- If `0 ≤ b` and `periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) ≤ ENNReal.ofReal (b ^ 2)`, then
`periodNorm F ≤ b`, where `periodNorm F` is the square root of the real value of that integral. -/
theorem periodNorm_le_of {F : ℝ → Space → Space} {b : ℝ} (hb : 0 ≤ b)
    (h : periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) ≤ ENNReal.ofReal (b ^ 2)) : periodNorm F ≤ b := by
  unfold periodNorm
  calc Real.sqrt (periodLIntegral (fun σ y => ‖F σ y‖ ^ 2)).toReal ≤ Real.sqrt (b ^ 2) :=
        Real.sqrt_le_sqrt (ENNReal.toReal_le_of_le_ofReal (sq_nonneg b) h)
    _ = b := Real.sqrt_sq hb

end

section

open MeasureTheory Filter
open scoped ENNReal Topology

/-- Let `A`, `B : ℝ → ℝ³ → ℝ³` be almost everywhere strongly measurable in `(σ, y)`, with
`periodLIntegral` of `‖A σ y‖ ^ 2` and of `‖B σ y‖ ^ 2` finite. Then the inner product of
`A σ y` and `B σ y` is integrable for the product of Lebesgue measure on `[0, 1]` and on `ℝ³`.
Its absolute value is at most `(‖A σ y‖ ^ 2 + ‖B σ y‖ ^ 2) / 2`. -/
theorem integrable_inner_prod {A B : ℝ → Breakdown.Space → Breakdown.Space}
    (hA : AEStronglyMeasurable (fun z : ℝ × Breakdown.Space => A z.1 z.2) volume)
    (hB : AEStronglyMeasurable (fun z : ℝ × Breakdown.Space => B z.1 z.2) volume)
    (hA2 : periodLIntegral (fun σ y => ‖A σ y‖ ^ 2) < ⊤)
    (hB2 : periodLIntegral (fun σ y => ‖B σ y‖ ^ 2) < ⊤) :
    Integrable (fun z : ℝ × Breakdown.Space => inner ℝ (A z.1 z.2) (B z.1 z.2))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume) := by
  set μ : Measure (ℝ × Breakdown.Space) := (volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume with hμ
  have hμ' : μ = (volume : Measure (ℝ × Breakdown.Space)).restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) := by
    rw [hμ, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hAμ : AEStronglyMeasurable (fun z : ℝ × Breakdown.Space => A z.1 z.2) μ := by rw [hμ']; exact hA.restrict
  have hBμ : AEStronglyMeasurable (fun z : ℝ × Breakdown.Space => B z.1 z.2) μ := by rw [hμ']; exact hB.restrict
  have hsq : ∀ (u : ℝ × Breakdown.Space → Breakdown.Space), AEStronglyMeasurable u μ →
      (∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (‖u (σ, y)‖ ^ 2)) < ⊤ →
      Integrable (fun z => ‖u z‖ ^ 2) μ := by
    intro u hu hfin
    have e : ∫⁻ σ in Set.Icc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (‖u (σ, y)‖ ^ 2)
        = ∫⁻ z, ENNReal.ofReal (‖u z‖ ^ 2) ∂μ := by
      rw [hμ]
      exact (lintegral_prod (fun z => ENNReal.ofReal (‖u z‖ ^ 2))
        ((hu.norm.aemeasurable.pow_const 2).ennreal_ofReal)).symm
    rw [e] at hfin
    refine (integrable_toReal_of_lintegral_ne_top (hu.norm.pow 2).aemeasurable.ennreal_ofReal
      hfin.ne).congr ?_
    exact ae_of_all _ (fun z => ENNReal.toReal_ofReal (sq_nonneg _))
  have hAi := hsq _ hAμ hA2
  have hBi := hsq _ hBμ hB2
  refine Integrable.mono' ((hAi.add hBi).div_const 2) (hAμ.inner hBμ) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans ?_
  show ‖A z.1 z.2‖ * ‖B z.1 z.2‖ ≤ (‖A z.1 z.2‖ ^ 2 + ‖B z.1 z.2‖ ^ 2) / 2
  nlinarith [sq_nonneg (‖A z.1 z.2‖ - ‖B z.1 z.2‖)]

/-- The map `K ↦ ‖secondDerivTrace K‖ ^ 2` is continuous on the space of continuous bilinear maps
on `ℝ³` with values in `ℝ³`. -/
theorem continuous_traceSq :
    Continuous (fun K : Space →L[ℝ] Space →L[ℝ] Space => ‖secondDerivTrace K‖ ^ 2) := by
  unfold secondDerivTrace
  fun_prop

/-- If `(σ, y) ↦ ENNReal.ofReal (f σ y)` is almost everywhere measurable on `ℝ × ℝ³`, then
`periodLIntegral f` is the lower integral of `ENNReal.ofReal (f σ y)` for the product of
Lebesgue measure on `[0, 1]` and on `ℝ³`. By Tonelli's theorem. -/
theorem gapSup_period_eq_window {f : ℝ → Space → ℝ}
    (hf : AEMeasurable (fun z : ℝ × Space => ENNReal.ofReal (f z.1 z.2)) volume) :
    periodLIntegral f = ∫⁻ z, ENNReal.ofReal (f z.1 z.2) ∂((volume.restrict (Set.Icc (0 : ℝ) 1)).prod volume) := by
  rw [lintegral_prod _ (by rw [← restrict_eq_prod]; exact hf.restrict)]
  rfl

end

section

open MeasureTheory Filter
open scoped ENNReal Topology Convolution

/-- If `0 ≤ c` and `f σ y ≤ c * g σ y` for all `σ` and `y`, then
`periodLIntegral f ≤ ENNReal.ofReal c * periodLIntegral g`. -/
theorem periodLIntegral_le_mul {f g : ℝ → Space → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ σ y, f σ y ≤ c * g σ y) :
    periodLIntegral f ≤ ENNReal.ofReal c * periodLIntegral g := by
  unfold periodLIntegral
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun σ => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  rw [← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal (h σ y)

/-- The trace `secondDerivTrace` of a difference of continuous bilinear maps on `ℝ³` is the
difference of the traces: `secondDerivTrace (A - B) = secondDerivTrace A - secondDerivTrace B`. -/
theorem secondDerivTrace_sub (A B : Space →L[ℝ] Space →L[ℝ] Space) :
    secondDerivTrace (A - B) = secondDerivTrace A - secondDerivTrace B := by
  simp [secondDerivTrace, Finset.sum_sub_distrib]

end

open MeasureTheory Filter in
open scoped ENNReal Topology NNReal in
/-- For every `κ : Fin k → ℝ`, the supremum norm `‖κ‖` is at most the Euclidean norm
`vecNorm κ = Real.sqrt (∑ i, κ i ^ 2)`. Each `|κ i|` is at most the square root of the sum. -/
theorem norm_le_vecNorm {k : ℕ} (κ : Fin k → ℝ) : ‖κ‖ ≤ vecNorm κ :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (f := fun j => κ j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))

section

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

/-- The map `A ↦ secondDerivTrace A` is continuous on the space of continuous bilinear maps on `ℝ³`
with values in `ℝ³`. -/
theorem secondDerivTrace_continuous : Continuous (fun A : Space →L[ℝ] Space →L[ℝ] Space => secondDerivTrace A) := by
  unfold secondDerivTrace
  exact continuous_finsetSum _ fun j _ => (continuous_id.clm_apply continuous_const).clm_apply continuous_const

/-- For continuous linear maps `A`, `B` of `ℝ³`,
`|matInner A B| ≤ Real.sqrt (matSq A) * Real.sqrt (matSq B)`. By Cauchy-Schwarz, first in `ℝ³`
for each basis vector and then for the sum over the three vectors. -/
theorem abs_pairSum_le (A B : Space →L[ℝ] Space) :
    |matInner A B| ≤ Real.sqrt (matSq A) * Real.sqrt (matSq B) := by
  unfold matInner matSq
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => abs_real_inner_le_norm (A (unitVector i)) (B (unitVector i))).trans ?_
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

end

section

open MeasureTheory Filter Topology
open scoped ENNReal ContDiff

/-- For every continuous linear map `M` of `ℝ³`, the number `matSq M = ∑ i, ‖M (unitVector i)‖ ^ 2`
is nonnegative. -/
theorem matSq_nonneg (M : Space →L[ℝ] Space) : 0 ≤ matSq M :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Let `M : ℝ → ℝ³ → E`, with values in a normed group, be continuous in `(σ, y)`, of period one in
`σ`, and zero whenever `R < ‖y‖`. Then there is `B ≥ 0` with `‖M σ y‖ ≤ B` for all `σ` and `y`.
By periodicity it suffices to bound `M` on the compact set `[0, 1] × closedBall 0 R`. -/
theorem bounded_of_periodic {E : Type*} [NormedAddCommGroup E] {M : ℝ → Space → E}
    (hc : Continuous (fun z : ℝ × Space => M z.1 z.2)) (hp : IsTimePeriodic M)
    {R : ℝ} (hs : ∀ σ y, R < ‖y‖ → M σ y = 0) : ∃ B, 0 ≤ B ∧ ∀ σ y, ‖M σ y‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Space) R)).exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (0 : Space) R) hc.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun σ y => ?_⟩
  rcases lt_or_ge R ‖y‖ with hy | hy
  · rw [hs σ y hy, norm_zero]
    exact le_max_right _ _
  · have hper : Function.Periodic (fun s => M s y) 1 := fun s => hp s y
    have e : M σ y = M (Int.fract σ) y := by
      have h := hper.sub_int_mul_eq (x := σ) ⌊σ⌋
      rw [mul_one] at h
      exact h.symm
    rw [e]
    refine (hB (Int.fract σ, y) ⟨⟨Int.fract_nonneg σ, (Int.fract_lt_one σ).le⟩, ?_⟩).trans (le_max_left _ _)
    simpa [Metric.mem_closedBall, dist_zero_right] using hy

/-- The map `M ↦ matSq M` is continuous on the space of continuous linear maps of `ℝ³`. -/
theorem continuous_matNorm : Continuous (fun M : Space →L[ℝ] Space => matSq M) := by
  unfold matSq
  fun_prop

/-- For continuous linear maps `G`, `M`, `N` of `ℝ³`,
`matInner G (M - N) = matInner G M - matInner G N`. -/
theorem pairMatrix_sub (G M N : Space →L[ℝ] Space) : matInner G (M - N) = matInner G M - matInner G N := by
  unfold matInner
  simp only [sub_apply, inner_sub_right, Finset.sum_sub_distrib]

end

open MeasureTheory Set Filter in
open scoped ContDiff ENNReal in
/-- If `(σ, y) ↦ V σ y` is twice and `(σ, y) ↦ Q σ y` once continuously differentiable on
`ℝ × ℝ³`, and each `b i` is almost everywhere strongly measurable in `(σ, y)`, then so is
`(σ, y) ↦ defectField P V Q b lam σ y`. The terms in `V` and in `Q` are continuous. -/
theorem aestronglyMeasurable_defect {k : ℕ} {P : ℝ} {V : ℝ → Breakdown.Space → Breakdown.Space} {Q : ℝ → Breakdown.Space → ℝ}
    {b : Fin k → ℝ → Breakdown.Space → Breakdown.Space} (lam : Fin k → ℝ)
    (hV : ContDiff ℝ 2 (fun z : ℝ × Breakdown.Space => V z.1 z.2))
    (hQ : ContDiff ℝ 1 (fun z : ℝ × Breakdown.Space => Q z.1 z.2))
    (hb : ∀ i, AEStronglyMeasurable (fun z : ℝ × Breakdown.Space => b i z.1 z.2) volume) :
    AEStronglyMeasurable (fun z : ℝ × Breakdown.Space => defectField P V Q b lam z.1 z.2) volume := by
  obtain ⟨hC, hG⟩ := continuous_defect_smooth (P := P) hV hQ
  have hS : AEStronglyMeasurable (fun z : ℝ × Breakdown.Space => ∑ i, lam i • b i z.1 z.2) volume :=
    Finset.aestronglyMeasurable_fun_sum _ fun i _ => (hb i).const_smul (lam i)
  exact (hC.aestronglyMeasurable.add hS).add hG.aestronglyMeasurable

section

open MeasureTheory Set Filter
open scoped ContDiff ENNReal Topology

/-- If `IsCertificate d` holds and `p ∈ d.box`, then for every time `σ` and point `y`,
`‖fderiv ℝ (d.profile p σ) y‖ ^ 2 ≤ d.decay ^ 2 * (1 + ‖y‖) ^ (-(4 : ℝ))`. This is the square
of the decay bound of the certificate for the first derivative, `d.decay / (1 + ‖y‖) ^ 2`. -/
theorem profile_grad_sq {k : ℕ} {d : CertificateData k} (hd : IsCertificate d) {p : Fin k → ℝ} (hp : p ∈ d.box) (σ : ℝ) (y : Space) :
    ‖fderiv ℝ (d.profile p σ) y‖ ^ 2 ≤ d.decay ^ 2 * (1 + ‖y‖) ^ (-(4 : ℝ)) := by
  have h := hd.profile_decay p hp σ y 1 (by norm_num)
  rw [norm_iteratedFDeriv_one] at h
  have hy : 0 < 1 + ‖y‖ := by positivity
  have h0 := norm_nonneg (fderiv ℝ (d.profile p σ) y)
  have e : (1 + ‖y‖) ^ (-(4 : ℝ)) = 1 / (1 + ‖y‖) ^ 4 := by
    rw [Real.rpow_neg hy.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
  rw [e]
  calc ‖fderiv ℝ (d.profile p σ) y‖ ^ 2 ≤ (d.decay / (1 + ‖y‖) ^ (1 + 1)) ^ 2 :=
        pow_le_pow_left₀ h0 h 2
    _ = d.decay ^ 2 * (1 / (1 + ‖y‖) ^ 4) := by
      generalize 1 + ‖y‖ = t
      ring

/-- For every bilinear map `H : Space →L[ℝ] Space →L[ℝ] Space`, `‖secondDerivTrace H‖ ≤ 3 * ‖H‖`,
where `secondDerivTrace H = ∑ j, H (unitVector j) (unitVector j)`. Each of the three terms has
norm at most `‖H‖`. -/
theorem norm_trace_le (H : Space →L[ℝ] Space →L[ℝ] Space) :
    ‖secondDerivTrace H‖ ≤ 3 * ‖H‖ := by
  have hj : ∀ j : Fin 3, ‖H (Breakdown.unitVector j) (Breakdown.unitVector j)‖ ≤ ‖H‖ := fun j => by
    have h := H.le_opNorm₂ (Breakdown.unitVector j) (Breakdown.unitVector j)
    simpa [Breakdown.unitVector] using h
  unfold secondDerivTrace
  calc ‖∑ j : Fin 3, H (Breakdown.unitVector j) (Breakdown.unitVector j)‖
      ≤ ∑ j : Fin 3, ‖H (Breakdown.unitVector j) (Breakdown.unitVector j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 3, ‖H‖ := Finset.sum_le_sum fun j _ => hj j
    _ = 3 * ‖H‖ := by simp

/-- For continuous linear maps `G`, `K` of `ℝ³`, `|matInner G K| ≤ (3 * ‖G‖ ^ 2 + matSq K) / 2`.
The absolute value of each of the three inner products is at most
`(‖G‖ ^ 2 + ‖K (unitVector i)‖ ^ 2) / 2`. -/
theorem matNorm_bound (G K : Space →L[ℝ] Space) : |matInner G K| ≤ (3 * ‖G‖ ^ 2 + matSq K) / 2 := by
  have hu : ∀ i, ‖Breakdown.unitVector i‖ = 1 := fun i => by simp [Breakdown.unitVector]
  have hG : ∀ i, ‖G (Breakdown.unitVector i)‖ ≤ ‖G‖ := fun i => by
    simpa [hu i] using G.le_opNorm (Breakdown.unitVector i)
  have hi : ∀ i, |inner ℝ (G (Breakdown.unitVector i)) (K (Breakdown.unitVector i))| ≤
      (‖G‖ ^ 2 + ‖K (Breakdown.unitVector i)‖ ^ 2) / 2 := by
    intro i
    have h1 := abs_real_inner_le_norm (G (Breakdown.unitVector i)) (K (Breakdown.unitVector i))
    have h2 := mul_le_mul_of_nonneg_right (hG i) (norm_nonneg (K (Breakdown.unitVector i)))
    nlinarith [sq_nonneg (‖G‖ - ‖K (Breakdown.unitVector i)‖)]
  unfold matInner matSq
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  linarith [abs_add_three (inner ℝ (G (Breakdown.unitVector 0)) (K (Breakdown.unitVector 0)))
    (inner ℝ (G (Breakdown.unitVector 1)) (K (Breakdown.unitVector 1))) (inner ℝ (G (Breakdown.unitVector 2)) (K (Breakdown.unitVector 2))),
    hi 0, hi 1, hi 2]

end

section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Interval

/-- For a continuous linear map `L` of `ℝ³` and a vector `y`, `‖L y‖ ^ 2 ≤ matSq L * ‖y‖ ^ 2`. By
Cauchy-Schwarz on the expansion `L y = ∑ i, y i • L (unitVector i)`. -/
theorem norm_apply_sq_le_matSq (L : Space →L[ℝ] Space) (y : Space) : ‖L y‖ ^ 2 ≤ matSq L * ‖y‖ ^ 2 := by
  have hLy : L y = ∑ i : Fin 3, y i • L (Breakdown.unitVector i) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr y]
    simp [Breakdown.unitVector, EuclideanSpace.basisFun_apply, map_sum, map_smul]
  have h1 : ‖L y‖ ≤ ∑ i : Fin 3, |y i| * ‖L (Breakdown.unitVector i)‖ := by
    rw [hLy]
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    rw [norm_smul, Real.norm_eq_abs]
  have h2 : (∑ i : Fin 3, |y i| * ‖L (Breakdown.unitVector i)‖) ^ 2 ≤
      (∑ i : Fin 3, |y i| ^ 2) * ∑ i : Fin 3, ‖L (Breakdown.unitVector i)‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h3 : ‖y‖ ^ 2 = ∑ i : Fin 3, |y i| ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    simp
  calc ‖L y‖ ^ 2 ≤ (∑ i : Fin 3, |y i| * ‖L (Breakdown.unitVector i)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2
    _ = matSq L * ‖y‖ ^ 2 := by rw [h3, mul_comm]; rfl

/-- For every `f : ℝ → ℝ³ → ℝ` and every `R`, the integral `∫⁻ σ in [0, 1], ∫⁻ y` of
`ENNReal.ofReal (f σ y)` with `y` restricted to the closed ball of radius `R` about `0` is at
most `periodLIntegral f`, the same integral over all `y` in `ℝ³`. -/
theorem slab_le_period {f : ℝ → Space → ℝ} (R : ℝ) :
    ∫⁻ σ in Icc (0 : ℝ) 1, ∫⁻ y in Metric.closedBall (0 : Space) R, ENNReal.ofReal (f σ y) ≤
      periodLIntegral f :=
  lintegral_mono fun _ => setLIntegral_le_lintegral _ _

end

end Breakdown

namespace Breakdown.Coercive

open MeasureTheory in
open scoped ContDiff ENNReal in
/-- For every bilinear map `H : Space →L[ℝ] Space →L[ℝ] Space`,
`‖secondDerivTrace H‖ ^ 2 ≤ 9 * ‖H‖ ^ 2`. Each of the three terms of the trace
`∑ j, H (unitVector j) (unitVector j)` has norm at most `‖H‖`. -/
theorem trace_sq_le (H : Space →L[ℝ] Space →L[ℝ] Space) : ‖Breakdown.secondDerivTrace H‖ ^ 2 ≤ 9 * ‖H‖ ^ 2 := by
  have h2 : ∀ j : Fin 3, ‖Breakdown.unitVector j‖ = 1 := fun j => by simp [Breakdown.unitVector]
  have h : ∀ j : Fin 3, ‖H (Breakdown.unitVector j) (Breakdown.unitVector j)‖ ≤ ‖H‖ := by
    intro j
    calc ‖H (Breakdown.unitVector j) (Breakdown.unitVector j)‖ ≤ ‖H (Breakdown.unitVector j)‖ * ‖Breakdown.unitVector j‖ :=
          (H (Breakdown.unitVector j)).le_opNorm _
      _ ≤ ‖H‖ * ‖Breakdown.unitVector j‖ * ‖Breakdown.unitVector j‖ := by
          gcongr
          exact H.le_opNorm _
      _ = ‖H‖ := by rw [h2, mul_one, mul_one]
  have ht : ‖Breakdown.secondDerivTrace H‖ ≤ 3 * ‖H‖ := by
    unfold Breakdown.secondDerivTrace
    calc ‖∑ j : Fin 3, H (Breakdown.unitVector j) (Breakdown.unitVector j)‖
        ≤ ∑ j : Fin 3, ‖H (Breakdown.unitVector j) (Breakdown.unitVector j)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin 3, ‖H‖ := Finset.sum_le_sum fun j _ => h j
      _ = 3 * ‖H‖ := by simp
  calc ‖Breakdown.secondDerivTrace H‖ ^ 2 ≤ (3 * ‖H‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ht 2
    _ = 9 * ‖H‖ ^ 2 := by ring

end Breakdown.Coercive

namespace Breakdown

open MeasureTheory in
open scoped ContDiff ENNReal in
/-- If `IsPerturbation Γ P v G H g` holds and `0 ≤ w₀`, then
`periodLIntegral (fun σ y => ‖secondDerivTrace (H σ y)‖ ^ 2 + w₀ * matSq (G σ y)) < ⊤`. The
integral is at most the sum of the integrals of the two terms, which are finite by the
definition of a perturbation. -/
theorem energy_lt_top {Γ : Set Symmetry} {P w₀ : ℝ} {v : ℝ → Breakdown.Space → Breakdown.Space}
    {G : ℝ → Breakdown.Space → (Breakdown.Space →L[ℝ] Breakdown.Space)} {H : ℝ → Breakdown.Space → (Breakdown.Space →L[ℝ] Breakdown.Space →L[ℝ] Breakdown.Space)}
    {g : ℝ → Breakdown.Space → Breakdown.Space} (hw : 0 ≤ w₀) (hp : IsPerturbation Γ P v G H g) :
    Breakdown.periodLIntegral (fun σ y => ‖secondDerivTrace (H σ y)‖ ^ 2 + w₀ * matSq (G σ y)) < ⊤ := by
  have hj : AEStronglyMeasurable (fun p : ℝ × Breakdown.Space => ‖secondDerivTrace (H p.1 p.2)‖ ^ 2) volume :=
    (continuous_secondDerivTrace.norm.pow 2).comp_aestronglyMeasurable hp.measurable_secondDeriv
  have hσm : AEMeasurable (fun σ => ∫⁻ y, ENNReal.ofReal (‖secondDerivTrace (H σ y)‖ ^ 2))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    (hj.aemeasurable.ennreal_ofReal.lintegral_prod_right').restrict
  have hs : ∀ᵐ σ, AEMeasurable (fun y => ENNReal.ofReal (‖secondDerivTrace (H σ y)‖ ^ 2)) volume := by
    filter_upwards [hj.prodMk_left] with σ hσ
    exact hσ.aemeasurable.ennreal_ofReal
  have hle : Breakdown.periodLIntegral (fun σ y => ‖secondDerivTrace (H σ y)‖ ^ 2 + w₀ * matSq (G σ y)) ≤
      Breakdown.periodLIntegral (fun σ y => ‖secondDerivTrace (H σ y)‖ ^ 2) +
        ENNReal.ofReal w₀ * Breakdown.periodLIntegral (fun σ y => matSq (G σ y)) := by
    unfold Breakdown.periodLIntegral
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left' hσm]
    refine lintegral_mono_ae (ae_restrict_of_ae ?_)
    filter_upwards [hs] with σ hσ
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_add_left' hσ]
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_mul hw]
    exact ENNReal.ofReal_add_le
  refine lt_of_le_of_lt hle (ENNReal.add_lt_top.2 ⟨hp.sumSecondPartials_finite, ?_⟩)
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hp.gradient_finite

end Breakdown

/-! ### Lemmas shared by several modules -/

namespace Breakdown

open MeasureTheory in
open scoped ContDiff ENNReal in
/-- The norm of a gradient field over a period, the square root of the integral of the squared entries:
`gradientNorm G = √(periodLIntegral (fun σ y => matSq (G σ y))).toReal`. -/
def gradientNorm (G : ℝ → Space → (Space →L[ℝ] Space)) : ℝ :=
  Real.sqrt (periodLIntegral (fun σ y => matSq (G σ y))).toReal

open MeasureTheory Filter in
open scoped ContDiff ENNReal Topology in
/-- A real function `a` on `ℝ × ℝ³` that is measurable, periodic in time and whose square has a finite
integral over one period (`periodLIntegral (fun σ y => a σ y ^ 2) < ⊤`) is locally integrable. -/
theorem locallyIntegrable_of_periodic_sq (a : ℝ → Breakdown.Space → ℝ)
    (hm : AEStronglyMeasurable (fun z : ℝ × Breakdown.Space => a z.1 z.2) volume) (hp : IsTimePeriodic a)
    (hf : periodLIntegral (fun σ y => a σ y ^ 2) < ⊤) :
    LocallyIntegrable (fun z : ℝ × Breakdown.Space => a z.1 z.2) volume := by
  intro x
  refine ⟨Set.Ioo (x.1 - 1 / 2) (x.1 - 1 / 2 + 1) ×ˢ Metric.ball x.2 1,
    prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)) (Metric.ball_mem_nhds _ one_pos), ?_⟩
  have hsfin : volume (Set.Ioo (x.1 - 1 / 2) (x.1 - 1 / 2 + 1) ×ˢ Metric.ball x.2 (1 : ℝ)) < ⊤ :=
    ((Metric.isBounded_Ioo _ _).prod Metric.isBounded_ball).measure_lt_top
  have : IsFiniteMeasure (volume.restrict
      (Set.Ioo (x.1 - 1 / 2) (x.1 - 1 / 2 + 1) ×ˢ Metric.ball x.2 (1 : ℝ))) :=
    ⟨by simpa using hsfin⟩
  have hsq : Integrable (fun z : ℝ × Breakdown.Space => a z.1 z.2 ^ 2)
      (volume.restrict (Set.Ioo (x.1 - 1 / 2) (x.1 - 1 / 2 + 1) ×ˢ Metric.ball x.2 (1 : ℝ))) := by
    refine ⟨(hm.pow 2).restrict, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => sq_nonneg _)]
    have hper : Function.Periodic (fun σ => ∫⁻ y, ENNReal.ofReal (a σ y ^ 2)) 1 :=
      fun σ => by simp only [hp σ]
    calc ∫⁻ z in Set.Ioo (x.1 - 1 / 2) (x.1 - 1 / 2 + 1) ×ˢ Metric.ball x.2 (1 : ℝ),
          ENNReal.ofReal (a z.1 z.2 ^ 2)
        ≤ ∫⁻ z in Set.Ioc (x.1 - 1 / 2) (x.1 - 1 / 2 + 1) ×ˢ (Set.univ : Set Breakdown.Space),
          ENNReal.ofReal (a z.1 z.2 ^ 2) :=
          lintegral_mono_set (Set.prod_mono Set.Ioo_subset_Ioc_self (Set.subset_univ _))
      _ = ∫⁻ σ in Set.Ioc (x.1 - 1 / 2) (x.1 - 1 / 2 + 1), ∫⁻ y in (Set.univ : Set Breakdown.Space),
          ENNReal.ofReal (a σ y ^ 2) := by
          rw [Measure.volume_eq_prod, setLIntegral_prod (fun z : ℝ × Breakdown.Space => ENNReal.ofReal (a z.1 z.2 ^ 2))
            (hm.pow 2).aemeasurable.ennreal_ofReal.restrict]
      _ = ∫⁻ σ in Set.Ioc (x.1 - 1 / 2) (x.1 - 1 / 2 + 1), ∫⁻ y, ENNReal.ofReal (a σ y ^ 2) := by
          simp only [Measure.restrict_univ]
      _ = periodLIntegral (fun σ y => a σ y ^ 2) := lintegral_Ioc_periodic _ hper _
      _ < ⊤ := hf
  refine (hsq.add (integrable_const (1 : ℝ))).mono' hm.restrict (Eventually.of_forall fun z => ?_)
  show ‖a z.1 z.2‖ ≤ a z.1 z.2 ^ 2 + 1
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs (a z.1 z.2), abs_nonneg (a z.1 z.2), sq_nonneg (|a z.1 z.2| - 1)]

open MeasureTheory Filter in
open scoped ContDiff ENNReal Topology in
/-- Let `F : ℝ → ℝ³ → ℝ³` be measurable on `ℝ × ℝ³`, periodic in time, with
`periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤`. Then for every continuous `ψ : ℝ × ℝ³ → ℝ³` with
compact support the pairing `⟨F σ y, ψ (σ, y)⟩` is integrable over `ℝ × ℝ³`. -/
theorem integrable_inner_of_periodic {F : ℝ → Space → Space}
    (hm : AEStronglyMeasurable (fun z : ℝ × Space => F z.1 z.2) volume) (hp : IsTimePeriodic F)
    (hf : periodLIntegral (fun σ y => ‖F σ y‖ ^ 2) < ⊤) {ψ : ℝ × Space → Space}
    (hψ : Continuous ψ) (hψs : HasCompactSupport ψ) :
    Integrable (fun z : ℝ × Space => inner ℝ (F z.1 z.2) (ψ z)) volume := by
  have ha := locallyIntegrable_of_periodic_sq (fun σ y => ‖F σ y‖) hm.norm
    (fun σ y => by simp only [hp σ y]) hf
  refine integrable_of_le (hm.inner hψ.aestronglyMeasurable) ha hψ.norm hψs.norm fun z => ?_
  rw [Real.norm_eq_abs]
  exact abs_real_inner_le_norm _ _

open MeasureTheory Filter in
open scoped ContDiff ENNReal Topology in
/-- For a certificate `d`, real coefficients `κ` and a space-time test field `φ`, the pairing
`⟨∑ i, κ i • d.actuator i σ y, φ σ y⟩` is integrable over `ℝ × ℝ³`. -/
theorem actuator_integrable {k : ℕ} {d : CertificateData k} (hd : IsCertificate d)
    (κ : Fin k → ℝ) {φ : ℝ → Space → Space} (hφ : IsSpaceTimeTestField φ) :
    Integrable (fun z : ℝ × Space => inner ℝ (∑ i, κ i • d.actuator i z.1 z.2) (φ z.1 z.2)) volume := by
  simp_rw [sum_inner, inner_smul_left]
  refine integrable_finsetSum _ fun i _ => ?_
  refine Integrable.const_mul ?_ _
  have hfin : Breakdown.periodLIntegral (fun σ y => ‖d.actuator i σ y‖ ^ 2) < ⊤ := by
    have h := hd.actuator_norm
    have hle : Breakdown.periodLIntegral (fun σ y => ‖d.actuator i σ y‖ ^ 2) ≤
        ∑ j, Breakdown.periodLIntegral (fun σ y => ‖d.actuator j σ y‖ ^ 2) :=
      Finset.single_le_sum (f := fun j => Breakdown.periodLIntegral (fun σ y => ‖d.actuator j σ y‖ ^ 2))
        (fun j _ => bot_le) (Finset.mem_univ i)
    exact lt_of_le_of_lt (hle.trans h) ENNReal.ofReal_lt_top
  exact integrable_inner_of_periodic (hd.actuator_measurable i) (hd.actuator_periodic i) hfin
    (continuous_test hφ) hφ.2.1

end Breakdown
