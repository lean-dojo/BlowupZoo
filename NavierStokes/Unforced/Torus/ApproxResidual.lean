/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.StatementsApproxSteps
public import NavierStokes.Unforced.Torus.Forced
public import NavierStokes.Unforced.Torus.ForceSmoothing
public import NavierStokes.Unforced.Transfer.Exports
import Core.Integration.ParameterIntegral
public import PDE.Analysis.Complex.Definitions
public import PDE.Analysis.Scalar.Discrete
public import PDE.Analysis.Scalar.Powers

/-!
# The approximate solution on the torus solves the mild equation up to a small residual

The pieces of the approximate solution on the torus solve the mild equation up to a defect that
decays geometrically with the step. The main result is `Breakdown.Periodic.approxResidualSmall`: if
`ApproxFieldProperties`, `ApproxResidualBound` and `ApproxLinks` hold, then for `θ > λ^(1/4)` there
is `K ≥ 0` such that the defect on step `n` is at most `θⁿ K T^(1/4)`, for `0 < T ≤ 1` and all `n`.
`Breakdown.Periodic.breakdownOnTorus_of_profile` in `NavierStokes.Unforced.Torus.Main` supplies it
to `Breakdown.Periodic.torusBlowup_of_parts`.

## Motivation

How far are the pieces of the approximate solution from solving the mild equation of the
torus? The perturbation step of the torus chain (question `unforced`) needs a defect that
decays geometrically in the step index and is small with `T`. This module proves that bound,
the proposition `Breakdown.Periodic.ApproxResidualSmall`.

## The idea

The periodic approximate field with its pressure solves the Navier–Stokes equations with
viscosity one and a force `F`, the residual `approxResidual` extended periodically. The force
vanishes outside the shell `1/16 ≤ |x - c| ≤ 1/8` and `|F(t, x)| ≤ K (T - t)^(-1/2)`
(`ApproxResidualBound`). A smooth periodic solution with a force is a mild solution with a
force (`ForcedPeriodicIsMild`), so the defect of the mild equation on a step is the Duhamel
integral of the force. The smoothing bound `‖e^{τΔ} P G‖_V ≤ C τ^(-1/2) ‖G‖_{L²}`
(`ForceSmoothing`) and the integral of `(t - r)^(-1/2)` bound this integral on step `n` by a
constant times `λ^(-1/2)`. In the rescaled variables of the step the defect carries the factor
`μₙ^(1/4)` with `μₙ = T λⁿ`, and `μₙ^(1/4) ≤ θⁿ T^(1/4)` when `λ^(1/4) < θ`.

## Main results

* **all** `Breakdown.Periodic.approxResidualSmall`: for every profile, `0 < λ < 1` and
  `θ > λ^(1/4)` there is `K ≥ 0` such that for all `0 < T ≤ 1` and all `n` the piece
  `aₙ = approxPiece W T λ n` satisfies `‖aₙ - G aₙ(0) - B(aₙ, aₙ)‖ ≤ θⁿ K T^(1/4)`. Here `G`
  and `B` are the free and the bilinear piece operators of the step frame of scale `T λⁿ`.
  Hypotheses: `KernelSharpBound`, `ApproxFieldProperties`, `ApproxResidualBound`,
  `ApproxLinks`.
* **all** `Breakdown.Periodic.ApproxResidual.Internal.forced_solution`: for `0 ≤ a` and
  `b < T ≤ 1` the periodic approximate field, its pressure and the periodic residual form a
  forced periodic solution on `[a, b]`.
* **all** `Breakdown.Periodic.ApproxResidual.Internal.step_identity`: for a forced mild
  solution `u` on `[a, a + μ L]` the rescaled piece `P(s) = μ^(1/4) u(a + μ s)` satisfies
  `P(s) - G(s) P(0) - ∫₀ˢ K(s - σ)(P(σ), P(σ)) dσ = μ^(1/4) ∫ forceV(a + μ s - r)(F(r)) dr`.
* **all** `Breakdown.Periodic.ApproxResidual.Internal.force_bound`: the Duhamel integral of a
  continuous periodic force bounded by `M` on an interval of length at most one is at most
  `2 C₀ M √(vol cell) (t - a)^(1/2)`, given the smoothing bound with constant `C₀`.
* **general lemma** `Breakdown.Periodic.ApproxResidual.Internal.fderiv_wrap`,
  `Breakdown.Periodic.ApproxResidual.Internal.iteratedFDeriv_wrap`: if `f` is supported within
  distance `1/8` of the centre, the derivatives of `f ∘ wrap` at `x` are those of `f` at
  `wrap x`.
* **all** `Breakdown.Periodic.ApproxResidual.Internal.continuousOn_residual`: the residual is
  continuous on `t < T`.
* and 19 further lemmas and one auxiliary definition.

## Relations

The proof uses `Breakdown.Periodic.forcedPeriodicIsMild`, `Breakdown.Periodic.forceSmoothing`
and `Breakdown.pieceOperator`. The bound on the residual is
`Breakdown.Periodic.approxResidualBound` of `NavierStokes.Unforced.Torus.Residual`. The result
is the hypothesis `hRes` of `Breakdown.Periodic.torusBlowup_of_parts`, supplied in
`NavierStokes.Unforced.Torus.Main`. The fractional analogue
`NavierStokes.Unforced.Frac.TorusApproxResidual` reuses the internal lemmas.

## What stays open

Nothing inside the module. The theorem is stated for a profile and takes four propositions as
hypotheses, which other modules prove; that a profile exists is a hypothesis of the chain.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Set Real Filter Topology
open scoped ContDiff

noncomputable section

namespace Breakdown.Periodic

namespace ApproxResidual.Internal

def shift (x : Space) : Space := ∑ i, (round (x i - center i) : ℝ) • unitVector i

theorem wrap_eq_sub_shift (x : Space) : wrap x = x - shift x := rfl

theorem shift_apply (x : Space) (j : Fin 3) : shift x j = round (x j - 1 / 2) := by
  simp [shift, unitVector, Pi.single_apply, center_coord]

theorem shift_eq_of_close {x y : Space}
    (h : ∀ j, |(round (y j - 1 / 2) : ℝ) - round (x j - 1 / 2)| < 1) : shift y = shift x := by
  ext j
  rw [shift_apply, shift_apply, eq_of_abs_intCast_sub_lt_one (h j)]

theorem wrap_local {E : Type*} [Zero E] {f : Space → E} (hf : ∀ v, f v ≠ 0 → dist v center ≤ 1 / 8)
    (x y : Space) (hy : dist y x < 1 / 4) : f (wrap y) = f (y - shift x) := by
  have key : (∀ j, |(round (y j - 1 / 2) : ℝ) - round (x j - 1 / 2)| < 1) → f (wrap y) = f (y - shift x) := by
    intro h
    rw [wrap_eq_sub_shift, shift_eq_of_close h]
  by_cases h1 : f (wrap y) = 0
  · by_cases h2 : f (y - shift x) = 0
    · rw [h1, h2]
    · refine key fun j => ?_
      have a1 := (coord_le_dist _ _ j).trans (hf _ h2)
      rw [PiLp.sub_apply, shift_apply, center_coord] at a1
      have a2 := abs_sub_round (y j - 1 / 2)
      rw [abs_le] at a1 a2
      rw [abs_lt]
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  · refine key fun j => ?_
    have a1 := (coord_le_dist _ _ j).trans (hf _ h1)
    rw [wrap_eq_sub_shift, PiLp.sub_apply, shift_apply, center_coord] at a1
    have a2 := (coord_le_dist y x j).trans hy.le
    have a3 := abs_sub_round (x j - 1 / 2)
    rw [abs_le] at a1 a2 a3
    rw [abs_lt]
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

theorem wrap_eventually {E : Type*} [Zero E] {f : Space → E}
    (hf : ∀ v, f v ≠ 0 → dist v center ≤ 1 / 8) (x : Space) :
    (fun y => f (wrap y)) =ᶠ[𝓝 x] fun y => f (y - shift x) := by
  filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 4)] with y hy
  exact wrap_local hf x y hy

theorem fderiv_wrap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Space → E}
    (hf : ∀ v, f v ≠ 0 → dist v center ≤ 1 / 8) (x : Space) :
    fderiv ℝ (fun y => f (wrap y)) x = fderiv ℝ f (wrap x) := by
  rw [(wrap_eventually hf x).fderiv_eq, fderiv_comp_sub, wrap_eq_sub_shift]

theorem iteratedFDeriv_wrap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Space → E}
    (hf : ∀ v, f v ≠ 0 → dist v center ≤ 1 / 8) (n : ℕ) (x : Space) :
    iteratedFDeriv ℝ n (fun y => f (wrap y)) x = iteratedFDeriv ℝ n f (wrap x) := by
  rw [((wrap_eventually hf x).iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_comp_sub, wrap_eq_sub_shift]

theorem contDiffOn_wrap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set ℝ}
    {Φ : ℝ × Space → E} (hΦ : ContDiffOn ℝ ∞ Φ (S ×ˢ univ))
    (hsupp : ∀ t ∈ S, ∀ v, Φ (t, v) ≠ 0 → dist v center ≤ 1 / 8) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Space => Φ (z.1, wrap z.2)) (S ×ˢ univ) := by
  apply contDiffOn_of_locally_contDiffOn
  rintro ⟨t, x⟩ -
  refine ⟨univ ×ˢ Metric.ball x (1 / 4), isOpen_univ.prod Metric.isOpen_ball,
    ⟨mem_univ _, Metric.mem_ball_self (by norm_num)⟩, ?_⟩
  have hc : ContDiffOn ℝ ∞ (fun z : ℝ × Space => Φ (z.1, z.2 - shift x)) (S ×ˢ univ) :=
    hΦ.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn
      (fun z hz => ⟨hz.1, mem_univ _⟩)
  refine (hc.mono inter_subset_left).congr fun z hz => ?_
  exact wrap_local (f := fun v => Φ (z.1, v)) (hsupp z.1 hz.1.1) x z.2 hz.2.2

theorem continuousOn_wrap {E : Type*} [NormedAddCommGroup E] {S : Set ℝ}
    {Φ : ℝ × Space → E} (hΦ : ContinuousOn Φ (S ×ˢ univ))
    (hsupp : ∀ t ∈ S, ∀ v, Φ (t, v) ≠ 0 → dist v center ≤ 1 / 8) :
    ContinuousOn (fun z : ℝ × Space => Φ (z.1, wrap z.2)) (S ×ˢ univ) := by
  apply continuousOn_of_locally_continuousOn
  rintro ⟨t, x⟩ -
  refine ⟨univ ×ˢ Metric.ball x (1 / 4), isOpen_univ.prod Metric.isOpen_ball,
    ⟨mem_univ _, Metric.mem_ball_self (by norm_num)⟩, ?_⟩
  have hc : ContinuousOn (fun z : ℝ × Space => Φ (z.1, z.2 - shift x)) (S ×ˢ univ) :=
    hΦ.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
      (fun z hz => ⟨hz.1, mem_univ _⟩)
  refine (hc.mono inter_subset_left).congr fun z hz => ?_
  exact wrap_local (f := fun v => Φ (z.1, v)) (hsupp z.1 hz.1.1) x z.2 hz.2.2

theorem isPeriodic_wrap {E : Type*} (f : Space → E) : IsPeriodic (fun x => f (wrap x)) := by
  intro i x
  simp only [wrap_add_unit]

theorem slice_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → Space → E}
    {O : Set (ℝ × Space)} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ (fun z : ℝ × Space => f z.1 z.2) O)
    {t : ℝ} {v : Space} (hz : (t, v) ∈ O) (w : Space) :
    fderiv ℝ (f t) v w = fderiv ℝ (fun z : ℝ × Space => f z.1 z.2) (t, v) (0, w) := by
  have hd : DifferentiableAt ℝ (fun z : ℝ × Space => f z.1 z.2) (t, v) :=
    (hf.differentiableOn (by simp)).differentiableAt (hO.mem_nhds hz)
  have h : HasFDerivAt (f t) ((fderiv ℝ (fun z : ℝ × Space => f z.1 z.2) (t, v)).comp
      (ContinuousLinearMap.inr ℝ ℝ Space)) v :=
    hd.hasFDerivAt.comp v (hasFDerivAt_prodMk_right t v)
  rw [h.fderiv]
  rfl

theorem ssp_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → Space → E}
    {O : Set (ℝ × Space)} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ (fun z : ℝ × Space => f z.1 z.2) O)
    {t : ℝ} {v : Space} (ht : ∀ y, (t, y) ∈ O) (e : Space) :
    iteratedFDeriv ℝ 2 (f t) v ![e, e] =
      fderiv ℝ (fun z : ℝ × Space => fderiv ℝ (fun z : ℝ × Space => f z.1 z.2) (z.1, z.2) (0, e))
        (t, v) (0, e) := by
  have hs : ContDiff ℝ ∞ (f t) :=
    contDiffOn_univ.mp (hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y _ => ht y))
  have hc : DifferentiableAt ℝ (fderiv ℝ (f t)) v :=
    ((hs.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) v
  have hg : ContDiffOn ℝ ∞
      (fun z : ℝ × Space => fderiv ℝ (fun z : ℝ × Space => f z.1 z.2) (z.1, z.2) (0, e)) O :=
    (hf.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_apply contDiffOn_const
  have e1 : (fun y => fderiv ℝ (f t) y e) =
      (fun y => fderiv ℝ (fun z : ℝ × Space => f z.1 z.2) (t, y) (0, e)) :=
    funext fun y => slice_fderiv_apply hO hf (ht y) e
  rw [iteratedFDeriv_two_apply]
  have e2 : fderiv ℝ (fderiv ℝ (f t)) v e e = fderiv ℝ (fun y => fderiv ℝ (f t) y e) v e := by
    rw [fderiv_clm_apply hc (differentiableAt_const e)]
    simp
  change fderiv ℝ (fderiv ℝ (f t)) v e e = _
  rw [e2, e1]
  exact slice_fderiv_apply (f := fun τ y => fderiv ℝ (fun z : ℝ × Space => f z.1 z.2) (τ, y) (0, e))
    hO hg (ht v) e

/-- If `ApproxFieldProperties` holds, then for a similarity profile `(W, q)` and `T > 0`,
`(t, x) ↦ approxResidual W q T t x` is continuous on `{t < T} × ℝ³`. -/
theorem continuousOn_residual (hA : ApproxFieldProperties) {W : ℝ → Space → Space}
    {q : ℝ → Space → ℝ} {C T : ℝ} (hW : IsSimilarityProfile W q C) (hT : 0 < T) :
    ContinuousOn (fun z : ℝ × Space => approxResidual W q T z.1 z.2) (Iio T ×ˢ univ) := by
  obtain ⟨hu, hp, -⟩ := hA W q C T hW hT
  have hO : IsOpen (Iio T ×ˢ (univ : Set Space)) := isOpen_Iio.prod isOpen_univ
  have hD := hu.continuousOn_fderiv_of_isOpen hO (by simp)
  have hDp := hp.continuousOn_fderiv_of_isOpen hO (by simp)
  have hL : ∀ i : Fin 3, ContinuousOn (fun z : ℝ × Space => fderiv ℝ (fun z : ℝ × Space =>
      fderiv ℝ (fun z : ℝ × Space => approxField W T z.1 z.2) (z.1, z.2) (0, unitVector i)) z
        (0, unitVector i)) (Iio T ×ˢ univ) := fun i =>
    (((hu.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn_fderiv_of_isOpen
      hO (by simp)).clm_apply continuousOn_const
  have hRc : ContinuousOn (fun z : ℝ × Space =>
      fderiv ℝ (fun z : ℝ × Space => approxField W T z.1 z.2) z (1, 0) +
        fderiv ℝ (fun z : ℝ × Space => approxField W T z.1 z.2) z (0, approxField W T z.1 z.2) -
        ∑ i : Fin 3, fderiv ℝ (fun z : ℝ × Space =>
          fderiv ℝ (fun z : ℝ × Space => approxField W T z.1 z.2) (z.1, z.2) (0, unitVector i)) z
            (0, unitVector i) +
        ∑ i : Fin 3, fderiv ℝ (fun z : ℝ × Space => approxPressure q T z.1 z.2) z (0, unitVector i) •
          unitVector i) (Iio T ×ˢ univ) :=
    (((hD.clm_apply continuousOn_const).add (hD.clm_apply (continuousOn_const.prodMk hu.continuousOn))).sub
      (continuousOn_finsetSum _ fun i _ => hL i)).add
      (continuousOn_finsetSum _ fun i _ => (hDp.clm_apply continuousOn_const).smul continuousOn_const)
  refine hRc.congr ?_
  rintro ⟨t, v⟩ hz
  have hz' : ∀ y, (t, y) ∈ Iio T ×ˢ (univ : Set Space) := fun y => ⟨hz.1, mem_univ y⟩
  simp only [approxResidual, advectionAt, sumSecondPartialsAt, gradientAt]
  rw [time_deriv hO hu (hz' v), slice_fderiv_apply hO hu (hz' v)]
  simp only [ssp_eq hO hu hz', slice_fderiv_apply hO hp (hz' v)]

/-- The periodic approximate field, its pressure and the periodic residual form a forced periodic
solution on `[a, b]`. The hypotheses are `ApproxFieldProperties`, `ApproxResidualBound`, a
similarity profile, `0 < T ≤ 1`, `0 ≤ a` and `b < T`. The proof uses that the three functions vanish
at distance more than `1/8` from the centre of the cell, so that their periodic extensions are
smooth or continuous (`contDiffOn_wrap`, `continuousOn_wrap`) and have at `x` the derivatives of the
original functions at `wrap x` (`fderiv_wrap`, `iteratedFDeriv_wrap`). -/
theorem forced_solution (hA : ApproxFieldProperties) (hR : ApproxResidualBound)
    {W : ℝ → Space → Space} {q : ℝ → Space → ℝ} {C T : ℝ} (hW : IsSimilarityProfile W q C) (hT : 0 < T)
    (hT1 : T ≤ 1) {a b : ℝ} (ha : 0 ≤ a) (hb : b < T) :
    IsForcedPeriodicSolution (approxPeriodic W T) (fun t x => approxPressure q T t (wrap x))
      (fun t x => approxResidual W q T t (wrap x)) a b := by
  obtain ⟨hu, hp, hrest⟩ := hA W q C T hW hT
  obtain ⟨K, hK⟩ := hR W q C hW
  have hsub : Icc a b ⊆ Iio T := fun t ht => ht.2.trans_lt hb
  have hsubI : Icc a b ⊆ Ico 0 T := fun t ht => ⟨ha.trans ht.1, ht.2.trans_lt hb⟩
  have hsu : ∀ t ∈ Iio T, ∀ v, approxField W T t v ≠ 0 → dist v center ≤ 1 / 8 := by
    intro t ht v hv
    by_contra h
    exact hv ((hrest t ht v).2.1 (by rw [centralRadius]; linarith)).1
  have hsp : ∀ t ∈ Iio T, ∀ v, approxPressure q T t v ≠ 0 → dist v center ≤ 1 / 8 := by
    intro t ht v hv
    by_contra h
    exact hv ((hrest t ht v).2.1 (by rw [centralRadius]; linarith)).2
  have hsr : ∀ t ∈ Ico 0 T, ∀ v, approxResidual W q T t v ≠ 0 → dist v center ≤ 1 / 8 := by
    intro t ht v hv
    have := ((hK T t hT hT1 ht.1 ht.2 v).2 hv).2
    rw [centralRadius] at this
    linarith
  refine ⟨(contDiffOn_wrap hu hsu).mono (prod_mono hsub subset_rfl),
    (contDiffOn_wrap hp hsp).mono (prod_mono hsub subset_rfl),
    (continuousOn_wrap ((continuousOn_residual hA hW hT).mono (prod_mono Ico_subset_Iio_self subset_rfl))
      hsr).mono (prod_mono hsubI subset_rfl),
    fun t _ => ⟨isPeriodic_wrap _, isPeriodic_wrap _, isPeriodic_wrap _⟩,
    fun t ht x => ?_, fun t ht x => ?_⟩
  · have htT : t ∈ Iio T := hsub ht
    change ∑ i : Fin 3, (fderiv ℝ (fun y => approxField W T t (wrap y)) x (unitVector i)) i = 0
    rw [fderiv_wrap (hsu t htT)]
    exact (hrest t htT (wrap x)).1
  · have htT : t ∈ Iio T := hsub (Ioo_subset_Icc_self ht)
    change deriv (fun τ => approxField W T τ (wrap x)) t +
      fderiv ℝ (fun y => approxField W T t (wrap y)) x (approxField W T t (wrap x)) -
      ∑ i : Fin 3, iteratedFDeriv ℝ 2 (fun y => approxField W T t (wrap y)) x ![unitVector i, unitVector i] +
      ∑ i : Fin 3, fderiv ℝ (fun y => approxPressure q T t (wrap y)) x (unitVector i) • unitVector i = _
    rw [fderiv_wrap (hsu t htT), iteratedFDeriv_wrap (hsu t htT), fderiv_wrap (hsp t htT)]
    rfl

theorem forceV_zero (G : Space → Space) : forceV 0 G = 0 := by
  apply Subtype.ext
  apply lp.ext
  funext k
  show forceSeq 0 G k = 0
  simp [forceSeq]

theorem sqrt_integral_le {G : Space → Space} {M : ℝ} (hM : 0 ≤ M) (hG : ∀ x, ‖G x‖ ≤ M) :
    Real.sqrt (∫ x in cell, ‖G x‖ ^ 2) ≤ M * Real.sqrt (volume.real cell) := by
  have h0 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := cell)
    (f := fun x => ‖G x‖ ^ 2) (C := M ^ 2) isCompact_cell.measure_lt_top
    (fun x _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hG x) 2)
  have h1 : ∫ x in cell, ‖G x‖ ^ 2 ≤ M ^ 2 * volume.real cell :=
    (le_abs_self _).trans (by rwa [← Real.norm_eq_abs])
  calc Real.sqrt (∫ x in cell, ‖G x‖ ^ 2) ≤ Real.sqrt (M ^ 2 * volume.real cell) := Real.sqrt_le_sqrt h1
    _ = M * Real.sqrt (volume.real cell) := by rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM]

/-- Given the smoothing bound with the constant `C0`, the Duhamel integral of a force bounded by `M`
has norm at most `2 C0 M √(vol cell) (t - a)^(1/2)`. The integral is
`∫ r in a..t, forceV (t - r) (F r)`, where `F r` is continuous, periodic and bounded by `M ≥ 0` for
`r` in `[a, b]`, `b - a ≤ 1` and `t` is in `[a, b]`. The smoothing bound is the hypothesis
`‖forceV τ G‖ ≤ C0 τ^(-1/2) (∫ x in cell, ‖G x‖²)^(1/2)` for `0 < τ ≤ 1` and continuous periodic
`G`, with `C0 ≥ 0`. -/
theorem force_bound {F : ℝ → Space → Space} {a b t M C0 : ℝ} (hC0 : 0 ≤ C0) (hM : 0 ≤ M)
    (hCst : ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∀ G : Space → Space, Continuous G → IsPeriodic G →
      ‖forceV τ G‖ ≤ C0 * τ ^ (-(1 / 2 : ℝ)) * Real.sqrt (∫ x in cell, ‖G x‖ ^ 2))
    (hF : ∀ r ∈ Icc a b, Continuous (F r) ∧ IsPeriodic (F r) ∧ ∀ x, ‖F r x‖ ≤ M)
    (hba : b - a ≤ 1) (ht : t ∈ Icc a b) :
    ‖∫ r in a..t, forceV (t - r) (F r)‖ ≤
      C0 * (M * Real.sqrt (volume.real cell)) * (2 * (t - a) ^ (1 / 2 : ℝ)) := by
  obtain ⟨hta, htb⟩ := ht
  have hv := Real.sqrt_nonneg (volume.real cell)
  set B := C0 * (M * Real.sqrt (volume.real cell)) with hBdef
  have hB : 0 ≤ B := by positivity
  have hg : IntervalIntegrable (fun r => B * (t - r) ^ (-(1 / 2 : ℝ))) volume a t := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := t - a) (b := 0)
      (by norm_num : (-1 : ℝ) < -(1 / 2))).comp_sub_left t
    simp only [sub_sub_cancel, sub_zero] at h
    exact h.const_mul B
  have hbound : ∀ᵐ r ∂volume, r ∈ Ioc a t → ‖forceV (t - r) (F r)‖ ≤ B * (t - r) ^ (-(1 / 2 : ℝ)) := by
    refine Eventually.of_forall fun r hr => ?_
    rcases eq_or_lt_of_le hr.2 with h | h
    · rw [h, sub_self, forceV_zero, norm_zero]
      exact mul_nonneg hB (rpow_nonneg le_rfl _)
    · have hr' : r ∈ Icc a b := ⟨hr.1.le, h.le.trans htb⟩
      obtain ⟨hc, hp, hbd⟩ := hF r hr'
      have hτ : 0 < t - r := by linarith
      have hτ1 : t - r ≤ 1 := by linarith [hr.1]
      have hq : 0 ≤ C0 * (t - r) ^ (-(1 / 2 : ℝ)) := mul_nonneg hC0 (rpow_nonneg hτ.le _)
      calc ‖forceV (t - r) (F r)‖ ≤ C0 * (t - r) ^ (-(1 / 2 : ℝ)) * Real.sqrt (∫ x in cell, ‖F r x‖ ^ 2) :=
            hCst _ hτ hτ1 _ hc hp
        _ ≤ C0 * (t - r) ^ (-(1 / 2 : ℝ)) * (M * Real.sqrt (volume.real cell)) :=
            mul_le_mul_of_nonneg_left (sqrt_integral_le hM hbd) hq
        _ = B * (t - r) ^ (-(1 / 2 : ℝ)) := by rw [hBdef]; ring
  refine (intervalIntegral.norm_integral_le_of_norm_le hta hbound hg).trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) t, sub_self,
    integral_rpow (Or.inl (by norm_num)), show (-(1 / 2 : ℝ)) + 1 = 1 / 2 by norm_num,
    Real.zero_rpow (by norm_num)]
  ring

set_option maxHeartbeats 2000000 in
/-- If `KernelSharpBound` holds, a forced mild solution rescaled by `μ` satisfies the mild equation
of the step frame up to a rescaled integral of the force. For `0 < μ ≤ 1`, `L ≥ 0`, `u` with
`IsForcedMildOnIcc u F a (a + μ L)` and the piece `P(s) = μ^(1/4) u(a + μ s)` on `[0, L]`, `P(s) -
G(s) P(0) - ∫ σ in 0..s, K(s - σ)(P(σ), P(σ)) = μ^(1/4) ∫ r in a..a + μ s, forceV (a + μ s - r) (F
r)`, with `G` and `K` those of `stepFrame hK μ`. -/
theorem step_identity (hK : KernelSharpBound) {u : ℝ → V} {F : ℝ → Space → Space} {a μ L : ℝ}
    (hμ : 0 < μ) (hμ1 : μ ≤ 1) (hL : 0 ≤ L) (hm : IsForcedMildOnIcc u F a (a + μ * L)) (P : Piece V L)
    (hP : ∀ s : Icc (0 : ℝ) L, P s = μ ^ (1 / 4 : ℝ) • u (a + μ * s)) (s : Icc (0 : ℝ) L) :
    P s - (stepFrame hK μ hμ hμ1).G s (extendPiece P 0) -
      ∫ σ in (0 : ℝ)..s, (stepFrame hK μ hμ hμ1).K (s - σ) (extendPiece P σ) (extendPiece P σ) =
      μ ^ (1 / 4 : ℝ) • ∫ r in a..a + μ * s, forceV (a + μ * s - r) (F r) := by
  obtain ⟨s, hs⟩ := s
  have hs0 : 0 ≤ s := hs.1
  have hs1 : s ≤ L := hs.2
  have ht : a + μ * s ∈ Icc a (a + μ * L) := ⟨by nlinarith, by nlinarith⟩
  obtain ⟨-, -, heq⟩ := hm.2 _ ht
  have hE : ∀ σ ∈ Icc (0 : ℝ) L, extendPiece P σ = μ ^ (1 / 4 : ℝ) • u (a + μ * σ) := by
    intro σ hσ
    rw [extendPiece, dite_eq_left hL, Set.IccExtend_of_mem hL P hσ, hP]
  have e34 : μ ^ (3 / 4 : ℝ) * μ ^ (1 / 4 : ℝ) = μ := by
    rw [← rpow_add hμ]; norm_num
  have hK' : EqOn (fun σ => (stepFrame hK μ hμ hμ1).K (s - σ) (extendPiece P σ) (extendPiece P σ))
      (fun σ => μ • (μ ^ (1 / 4 : ℝ) • kernel (a + μ * s - (a + μ * σ)) (u (a + μ * σ)) (u (a + μ * σ))))
      (uIcc (0 : ℝ) s) := by
    intro σ hσ
    dsimp only
    rw [uIcc_of_le hs0] at hσ
    rw [hE σ ⟨hσ.1, hσ.2.trans hs1⟩]
    show ((μ ^ (3 / 4 : ℝ)) • kernel (μ * (s - σ))) _ _ = _
    rw [show a + μ * s - (a + μ * σ) = μ * (s - σ) by ring]
    simp only [smul_apply, map_smul, smul_smul]
    congr 1
    linear_combination μ ^ (1 / 4 : ℝ) * e34
  have hc : ∫ σ in (0 : ℝ)..s, kernel (a + μ * s - (a + μ * σ)) (u (a + μ * σ)) (u (a + μ * σ)) =
      μ⁻¹ • ∫ r in a + μ * 0..a + μ * s, kernel (a + μ * s - r) (u r) (u r) :=
    intervalIntegral.integral_comp_add_mul (fun r => kernel (a + μ * s - r) (u r) (u r)) hμ.ne' a
  have hint : ∫ σ in (0 : ℝ)..s, (stepFrame hK μ hμ hμ1).K (s - σ) (extendPiece P σ) (extendPiece P σ) =
      μ ^ (1 / 4 : ℝ) • ∫ r in a..a + μ * s, kernel (a + μ * s - r) (u r) (u r) := by
    rw [intervalIntegral.integral_congr hK']
    rw [intervalIntegral.integral_smul]
    rw [intervalIntegral.integral_smul]
    rw [hc]
    rw [mul_zero, add_zero]
    generalize (∫ r in a..a + μ * s, kernel (a + μ * s - r) (u r) (u r)) = I
    rw [smul_smul, smul_smul]
    congr 1
    field_simp
  rw [hint, hP, hE 0 ⟨le_rfl, hL⟩, mul_zero, add_zero]
  change μ ^ (1 / 4 : ℝ) • u (a + μ * s) - heat (μ * s) (μ ^ (1 / 4 : ℝ) • u a) - _ = _
  rw [heq, add_sub_cancel_left, map_smul, smul_add, smul_add]
  abel

theorem scale_le {T lam θ : ℝ} (hT : 0 < T) (hl : 0 < lam) (hθ : lam ^ (1 / 4 : ℝ) < θ) (n : ℕ) :
    (stepScale T lam n) ^ (1 / 4 : ℝ) ≤ θ ^ n * T ^ (1 / 4 : ℝ) := by
  unfold stepScale
  rw [Real.mul_rpow hT.le (pow_nonneg hl.le n), ← Real.rpow_natCast lam n, ← Real.rpow_mul hl.le,
    mul_comm (n : ℝ), Real.rpow_mul hl.le, Real.rpow_natCast, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (rpow_nonneg hl.le _) hθ.le n) (rpow_nonneg hT.le _)

end ApproxResidual.Internal

open ApproxResidual.Internal

set_option maxHeartbeats 2000000 in
/-- The pieces of the approximate solution on the torus solve the mild equation up to
`θⁿ K T^(1/4)`. If `ApproxFieldProperties`, `ApproxResidualBound` and `ApproxLinks` hold, for
`θ > λ^(1/4)` there is `K ≥ 0` with `‖aₙ - G aₙ(0) - B(aₙ, aₙ)‖ ≤ θⁿ K T^(1/4)` for all `0 < T ≤ 1`
and `n`, with `aₙ = approxPiece W T λ n` and `G`, `B` the piece operators of the step frame from
`KernelSharpBound`; `TransplantSmooth` is not used. The proof gets a forced mild solution from
`forced_solution` and `forcedPeriodicIsMild`, writes the defect as `(T λⁿ)^(1/4)` times the Duhamel
integral of the force (`step_identity`), and bounds it with `force_bound` and `scale_le`. -/
theorem approxResidualSmall (hA : ApproxFieldProperties) (hR : ApproxResidualBound) (hL : ApproxLinks)
    (_hT : TransplantSmooth) : ApproxResidualSmall := by
  intro hK W q C lam θ hl hl1 hW hθ
  obtain ⟨K, hKb⟩ := hR W q C hW
  obtain ⟨C0, hC0, hCst⟩ := forceSmoothing
  have hv := Real.sqrt_nonneg (volume.real cell)
  have hK0 : 0 ≤ max K 0 := le_max_right _ _
  have hlr : 0 ≤ lam ^ (-(1 / 2 : ℝ)) := rpow_nonneg hl.le _
  have hc0 : 0 ≤ 2 * C0 * (max K 0 * Real.sqrt (volume.real cell)) * lam ^ (-(1 / 2 : ℝ)) := by positivity
  have hθ0 : 0 ≤ θ := (rpow_nonneg hl.le _).trans hθ.le
  refine ⟨2 * C0 * (max K 0 * Real.sqrt (volume.real cell)) * lam ^ (-(1 / 2 : ℝ)), hc0,
    fun T hT hT1 n => ?_⟩
  have hμ := stepScale_pos hT hl n
  have hμ1 := stepScale_le_one hT1 hl hl1.le n
  have hμT : stepScale T lam n ≤ T := mul_le_of_le_one_right hT.le (pow_le_one₀ hl.le hl1.le)
  have hLm : 0 < 1 - lam := by linarith
  have ha : 0 ≤ stepStart T lam n := by unfold stepStart; linarith
  have hb : stepStart T lam n + stepScale T lam n * (1 - lam) < T := by
    unfold stepStart; nlinarith [mul_pos hμ hl]
  have hab : stepStart T lam n < stepStart T lam n + stepScale T lam n * (1 - lam) := by
    nlinarith [mul_pos hμ hLm]
  have hsol := forced_solution hA hR hW hT hT1 ha hb
  have hmild := forcedPeriodicIsMild hK _ _ _ _ _ hab hsol
  obtain ⟨hPB, -, hPF, -⟩ := pieceOperator V (stepFrame hK (stepScale T lam n) hμ hμ1) (1 - lam) hLm
  rw [ContinuousMap.norm_le _ (mul_nonneg (pow_nonneg hθ0 n) (mul_nonneg hc0 (rpow_nonneg hT.le _)))]
  intro s
  rw [ContinuousMap.sub_apply, ContinuousMap.sub_apply, hPB, hPF,
    step_identity hK hμ hμ1 hLm.le hmild _ (hL W q C T lam hW hT hT1 hl hl1 n).1 s,
    norm_smul, Real.norm_of_nonneg (rpow_nonneg hμ.le _)]
  have hs0 : 0 ≤ (s : ℝ) := s.2.1
  have hs1 : (s : ℝ) ≤ 1 - lam := s.2.2
  have hF : ∀ r ∈ Icc (stepStart T lam n) (stepStart T lam n + stepScale T lam n * (1 - lam)),
      Continuous (fun x => approxResidual W q T r (wrap x)) ∧
        IsPeriodic (fun x => approxResidual W q T r (wrap x)) ∧
        ∀ x, ‖approxResidual W q T r (wrap x)‖ ≤ max K 0 * (stepScale T lam n * lam) ^ (-(1 / 2 : ℝ)) := by
    intro r hr
    refine ⟨Core.ParameterIntegral.continuous_slice hsol.2.2.1 hr, (hsol.2.2.2.1 r hr).2.2, fun x => ?_⟩
    have h1 := (hKb T r hT hT1 (ha.trans hr.1) (hr.2.trans_lt hb) (wrap x)).1
    have hTr : stepScale T lam n * lam ≤ T - r := by
      have := hr.2; unfold stepStart at this; nlinarith
    have h2 : (T - r) ^ (-(1 / 2 : ℝ)) ≤ (stepScale T lam n * lam) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hμ hl) hTr (by norm_num)
    have h3 : 0 ≤ (T - r) ^ (-(1 / 2 : ℝ)) := rpow_nonneg (by linarith [hr.2]) _
    calc ‖approxResidual W q T r (wrap x)‖ ≤ K * (T - r) ^ (-(1 / 2 : ℝ)) := h1
      _ ≤ max K 0 * (T - r) ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right (le_max_left _ _) h3
      _ ≤ max K 0 * (stepScale T lam n * lam) ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left h2 hK0
  have hM : 0 ≤ max K 0 * (stepScale T lam n * lam) ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg hK0 (rpow_nonneg (mul_pos hμ hl).le _)
  have hbd := force_bound hC0.le hM hCst hF (by nlinarith) (t := stepStart T lam n + stepScale T lam n * s)
    ⟨by nlinarith, by nlinarith⟩
  rw [add_sub_cancel_left] at hbd
  have hrate := rpow_neg_half_mul_rpow_half_le hμ hl hs0 (by linarith)
  have hsc := scale_le hT hl hθ n
  have hμq : 0 ≤ stepScale T lam n ^ (1 / 4 : ℝ) := rpow_nonneg hμ.le _
  calc stepScale T lam n ^ (1 / 4 : ℝ) *
        ‖∫ r in stepStart T lam n..stepStart T lam n + stepScale T lam n * s,
          forceV (stepStart T lam n + stepScale T lam n * s - r) (fun x => approxResidual W q T r (wrap x))‖
      ≤ stepScale T lam n ^ (1 / 4 : ℝ) * (C0 * (max K 0 * (stepScale T lam n * lam) ^ (-(1 / 2 : ℝ)) *
          Real.sqrt (volume.real cell)) * (2 * (stepScale T lam n * s) ^ (1 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hbd hμq
    _ = stepScale T lam n ^ (1 / 4 : ℝ) * (2 * C0 * (max K 0 * Real.sqrt (volume.real cell))) *
          ((stepScale T lam n * lam) ^ (-(1 / 2 : ℝ)) * (stepScale T lam n * s) ^ (1 / 2 : ℝ)) := by ring
    _ ≤ stepScale T lam n ^ (1 / 4 : ℝ) * (2 * C0 * (max K 0 * Real.sqrt (volume.real cell))) *
          lam ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hrate (by positivity)
    _ = (2 * C0 * (max K 0 * Real.sqrt (volume.real cell)) * lam ^ (-(1 / 2 : ℝ))) *
          stepScale T lam n ^ (1 / 4 : ℝ) := by ring
    _ ≤ (2 * C0 * (max K 0 * Real.sqrt (volume.real cell)) * lam ^ (-(1 / 2 : ℝ))) *
          (θ ^ n * T ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hsc hc0
    _ = θ ^ n * ((2 * C0 * (max K 0 * Real.sqrt (volume.real cell)) * lam ^ (-(1 / 2 : ℝ))) *
          T ^ (1 / 4 : ℝ)) := by ring

end Breakdown.Periodic
