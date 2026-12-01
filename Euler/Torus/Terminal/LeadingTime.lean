/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalLeadingTime.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Hierarchy.SeedDerivativeBudgets
public import Euler.Torus.Induction.LaterStageAssembly
public import Euler.Torus.Launch.LaterWaveDerivativeBudgets
public import Euler.Torus.Terminal.CoefficientTimeBase
public import Euler.Torus.Terminal.PhaseTime
public import Euler.Torus.Terminal.TimeGraphCalculus
public import Euler.Torus.Terminal.TimeJetNorms

/-!
# Time derivatives of the leading wave of a step: the estimate for a seed

At a fixed label and phase the leading wave depends on time only through its amplitude, which solves
a linear equation in time.
`TorusEuler.LocalizedAmplitude.SeedOn.exists_activeScaledLeading_timeJetBounds` bounds the time
derivatives up to order `q` of `χ` times the wave, for a smooth `χ(t)`, by `γ(t) λ^(-5/4)` times an
explicit product of bounds. Here `λ` is the frequency, `γ(t)` is `λ^(3/4)` times the size of the
seed at the origin, and the bounds for the coefficients, `χ` and the amplitude at `t` are
hypotheses. `Euler.Torus.Terminal.InductiveTerminalLeadingTime` uses it.

## Motivation

Level one of the expansion of a step is the switched wave `V₁ = χ̃ g 𝐚 F_h` of (3.7) of the
paper, with its pressure and the switching term `χ̃' g 𝐚 F_h`. Section 2 of the auxiliary note
remarks that the wave solves the transverse equation without a source, so that the induction
on the time order bounds its time derivatives, and those of its pressure and of the switching
term, in the norms `J_q` weighted by the size `γ` of the seed, by a power of the frequency of
the parent times `λ^(-5/4)`. How large is a time derivative of the wave at a fixed label and
phase, relative to the seed at the origin at the same time? This module proves the estimate
for a general seed and transfers it to the norms of the profiles. It serves the auxiliary
theorem on terminal smoothness.

## The idea

At a fixed label and phase only the amplitude of the wave depends on time, and the amplitude
with its envelope solves a linear equation `∂ₜ(g 𝐚) = 𝒜 (g 𝐚)` at each label, where
`𝒜 = -(Id - 2 P_κ) M` is built from the coefficients of the parent. So the time derivative of
order `i + 1` of `g 𝐚` is the time derivative of order `i` of `𝒜 (g 𝐚)`, and by the Leibniz
rule and induction each time derivative costs one factor `1 + 2^q 2ⁿ B`, where `B` bounds the
time derivatives of `𝒜`. All bounds are taken at one time `t` and are relative to the size
`|𝐚(t, 0)|` of the seed at the origin, so the weight `1/γ(t)` is never differentiated. The
switch contributes its derivatives through the Leibniz rule. The profile `F_h` and its
derivatives in the phase multiplied by `h` are at most a constant times `h`, and
`h |𝐚(t, 0)| = γ(t) λ^(-5/4)` because `h = λ^(-1/2)` and `γ = λ^(3/4) |𝐚(t, 0)|`. The pressure
is treated in the same way, with one more coefficient. Labels are measured in units of the
radius of the envelope, so that a bound with a fixed cost for each label derivative becomes a
bound without cost. Finally the profile on all labels is the periodic extension of the
localized wave, the two agree on the centered cell of labels, and the profile norms are
computed from the cell.

## Main results

* **definition** `TorusEuler.activeTimeJet`: the time derivative of order `i` of a field at a
  fixed point, within a closed time interval.
* **lemma** `TorusEuler.activeTimeJet_bilinear_phaseJetBound`: the Leibniz rule in time for a
  product, with bounds at one time: constants `A` and `C` for the factors give `2ⁱ 2ⁿ A C`.
* **lemma** `TorusEuler.activeTimeJet_homogeneous_phaseJetBound`: for a solution of
  `∂ₜ f = 𝒜 f`, a bound `C` for `f` at a time and a bound `B` for the time derivatives up to the
  order `q` of `𝒜` at that time give the bound `C (1 + 2^q 2ⁿ B)ⁱ` for the time derivative of
  order `i ≤ q` of `f`.
* **family** `LocalizedAmplitude.SeedOn.exists_activeScaledLeading_timeJetBounds`: for every
  seed with the regularity of a later wave and every smooth multiplier `χ(t)`, the time
  derivatives up to the order `q` of `χ g 𝐚 F_h` and of `λ χ` times the pressure of the wave,
  in scaled label and phase, are at most `γ(t) λ^(-5/4)` times an explicit product of the bounds
  for the seed, for the two coefficients and for `χ`.
* **lemma** `HierarchyTwistedProfile.timeJetSeminorm_le_of_activeCellJets` and **family**
  `LocalizedAmplitude.SeedOn.twistedLeading_timeJetSeminorm_bounds`: such pointwise bounds on
  the cell give the bounds for the three profiles of the leading wave in the weighted norms
  `J_q`.
* **lemma** `TerminalMixedJetBound.scaledActiveTimeJet_phaseJetBound`: a coefficient with a bound
  of slope `p` and amplitude `D^e`, read in the label scaled by `ℓ` with `ℓ D^p ≤ 1`, has all
  its scaled label derivatives up to the order `n` bounded by a constant times `D^e`.
* **family** `InductiveEulerTip.SelectedLaterInput.exists_scaledEnvelopedAmplitudeCost`: for the
  wave selected at every later step, the amplitude with its envelope in the scaled label is at
  most `|𝐚(t, 0)|` times a constant times `D¹³`, `D = μ⁹`, with all its derivatives.

## Relations

The module uses the seed `LocalizedAmplitude.SeedOn` and its profiles
(`Euler.Torus.Amplification.LocalizedSeed`, `Euler.Torus.Launch.LaterWaveHierarchyInput`), the
bounds for the phase profile and for the seed of the main theorem
(`TorusEuler.exists_scaled_wavePhaseJetBounds`,
`LocalizedAmplitude.exists_parent_seed_leadingAndSlowJetBounds`), the Leibniz rule in time
`TorusEuler.iteratedDerivWithin_bilinear` and the time norms of
`Euler.Torus.Terminal.TimeJetNorms`. Its results are combined in
`InductiveEulerTip.SelectedLaterInput.exists_leadingTimeJetBudget`
(`Euler.Torus.Terminal.InductiveTerminalLeadingTime`).

## What stays open

The bounds for the time derivatives of the two coefficients and of the multiplier `χ` are
hypotheses of the estimate for a seed. They are supplied for the selected wave in
`Euler.Torus.Terminal.InductiveTerminalLeadingTime` and in the modules on the coefficients. The
constant of the estimate is explicit in these bounds but grows with the orders.
-/

@[expose] public section

open Set Filter
open scoped ContDiff

namespace TorusEuler

noncomputable section

variable {X E F G : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Differentiate in time while keeping the scaled label and phase fixed: the derivative of
order `i` of `u ↦ f u x` within the closed interval `[a, b]`, at the time `t`. The point `x`
may be a label or a pair of a label and a phase. The estimates for the leading wave are stated
for these derivatives on the interval from the activation time to the end of the slab. -/
abbrev activeTimeJet (a b : ℝ) (i : ℕ) (f : ℝ → X → E) (t : ℝ) (x : X) : E :=
  iteratedDerivWithin i (fun u => f u x) (Icc a b) t

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- The time derivative of order zero is the field itself. -/
@[simp] theorem activeTimeJet_zero (a b : ℝ) (f : ℝ → X → E) : activeTimeJet a b 0 f = f := by
  funext t x
  exact congrFun iteratedDerivWithin_zero t

private theorem activeTimeJet_smooth {a b : ℝ} (hab : a < b) {f : ℝ → X → E}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc a b ×ˢ (univ : Set X))) (i : ℕ) :
    ContDiffOn ℝ ∞ (Function.uncurry (activeTimeJet a b i f)) (Icc a b ×ˢ (univ : Set X)) := by
  induction i with
  | zero => simpa only [activeTimeJet_zero] using hf
  | succ i ih =>
    let S : Set (ℝ × X) := Icc a b ×ˢ univ
    let L : ((ℝ × X) →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E (1, 0)
    let f' := Function.uncurry (activeTimeJet a b i f)
    have hd : ContDiffOn ℝ ∞ (fderivWithin ℝ f' S) S :=
      ih.fderivWithin ((uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ) (by simp)
    refine (L.contDiff.comp_contDiffOn hd).congr ?_
    rintro ⟨t, x⟩ ⟨ht, _⟩
    have hx : (t, x) ∈ S := ⟨ht, mem_univ x⟩
    have hd' := (ih.differentiableOn (by simp) (t, x) hx).hasFDerivWithinAt
    have hs := hd'.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t x).hasFDerivWithinAt
      (fun r hr => show (r, x) ∈ S from ⟨hr, mem_univ x⟩)
    have hs' : HasDerivWithinAt (fun r => activeTimeJet a b i f r x)
        (fderivWithin ℝ f' S (t, x) (1, 0)) (Icc a b) t := by
      simpa only [Function.comp_def, Function.uncurry_apply_pair,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] using hs.hasDerivWithinAt
    change iteratedDerivWithin (i + 1) (fun u => f u x) (Icc a b) t =
      fderivWithin ℝ f' S (t,x) (1,0)
    rw [iteratedDerivWithin_succ]
    exact hs'.derivWithin (uniqueDiffOn_Icc hab t ht)

private theorem activeTimeJet_sliceSmooth {a b : ℝ} (hab : a < b) {f : ℝ → X → E}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc a b ×ˢ (univ : Set X))) (i : ℕ)
    {t : ℝ} (ht : t ∈ Icc a b) : ContDiff ℝ ∞ (activeTimeJet a b i f t) :=
  contDiffOn_univ.mp <| (activeTimeJet_smooth hab hf i).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨ht, mem_univ x⟩)

private theorem activeTimeJet_eq_of_subset {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (hsub : Icc c d ⊆ Icc a b) {f : ℝ → X → E}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc a b ×ˢ (univ : Set X))) (i : ℕ)
    {t : ℝ} (ht : t ∈ Icc c d) (x : X) :
    activeTimeJet c d i f t x = activeTimeJet a b i f t x := by
  induction i generalizing t with
  | zero => rw [activeTimeJet_zero, activeTimeJet_zero]
  | succ i ih =>
    simp only [iteratedDerivWithin_succ, activeTimeJet]
    refine (derivWithin_congr (fun r hr => ih hr) (ih ht)).trans ?_
    have h := (contDiffOn_timeSlice (activeTimeJet_smooth hab hf i) x).differentiableOn
      (by simp) t (hsub ht)
    exact (h.hasDerivWithinAt.mono hsub).derivWithin (uniqueDiffOn_Icc hcd t ht)

/-- Binomial time Leibniz and the radius-scaled spatial product bound. The
constants can depend on the time slice, so a weight on one input survives
untouched after differentiation. Let `B` be a bilinear map of norm at most one and let `f` and
`g` be smooth on `[a, b] × X`, `a < b`. Fix a time `t` of `[a, b]`. If for every `j ≤ i` the
time derivative of order `j` of `f` at `t` has all its derivatives in `x` up to the order `n`
bounded by `A`, and likewise for `g` with `C`, then the time derivative of order `i` of
`B (f, g)` at `t` has all its derivatives in `x` up to the order `n` bounded by
`2 ^ i * (2 ^ n * (A * C))`. It is the product rule used for the switch times the amplitude and
for the pressure coefficient applied to the amplitude. The proof is the Leibniz rule in time
followed by the product rule in `x` for each term. -/
theorem activeTimeJet_bilinear_phaseJetBound (B : E →L[ℝ] F →L[ℝ] G) (hB : ‖B‖ ≤ 1)
    {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b) {f : ℝ → X → E} {g : ℝ → X → F}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc a b ×ˢ (univ : Set X)))
    (hg : ContDiffOn ℝ ∞ (Function.uncurry g) (Icc a b ×ˢ (univ : Set X)))
    (i n : ℕ) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hF : ∀ j ≤ i, PhaseJetBound n A (activeTimeJet a b j f t))
    (hG : ∀ j ≤ i, PhaseJetBound n C (activeTimeJet a b j g t)) :
    PhaseJetBound n ((2 : ℝ) ^ i * ((2 : ℝ) ^ n * (A * C)))
      (activeTimeJet a b i (fun u x => B (f u x) (g u x)) t) := by
  intro m hm x
  let term (j : ℕ) (y : X) := B (activeTimeJet a b j f t y) (activeTimeJet a b (i - j) g t y)
  have hEq : activeTimeJet a b i (fun u x => B (f u x) (g u x)) t =
      fun y => ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) • term j y := by
    funext y
    simp only [term, Nat.cast_smul_eq_nsmul]
    exact iteratedDerivWithin_bilinear B (uniqueDiffOn_Icc hab) ht
      (contDiffOn_timeSlice hf y) (contDiffOn_timeSlice hg y) i
  have hreg (j : ℕ) : ContDiff ℝ ∞ (term j) :=
    (B.contDiff.comp (activeTimeJet_sliceSmooth hab hf j ht)).clm_apply
      (activeTimeJet_sliceSmooth hab hg (i-j) ht)
  have hnorm (j : ℕ) (hj : j ∈ Finset.range (i + 1)) :
      ‖iteratedFDeriv ℝ m (term j) x‖ ≤ (2 : ℝ) ^ n * (A * C) :=
    phaseJetBound_bilinear_product B hB (activeTimeJet_sliceSmooth hab hf j ht)
      (activeTimeJet_sliceSmooth hab hg (i-j) ht) hA hC
      (hF j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (hG (i-j) (Nat.sub_le _ _)) m hm x
  rw [hEq, iteratedFDeriv_fun_sum_apply fun j _ =>
    ((hreg j).const_smul _).contDiffAt.of_le (by simp)]
  calc
    _ ≤ ∑ j ∈ Finset.range (i + 1),
        ‖iteratedFDeriv ℝ m (fun y => (i.choose j : ℝ) • term j y) x‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * ((2 : ℝ) ^ n * (A * C)) := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [iteratedFDeriv_const_smul_apply' ((hreg j).contDiffAt.of_le (by simp)),
        norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hnorm j hj) (Nat.cast_nonneg _)
    _ = _ := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast Nat.sum_range_choose i

private theorem norm_applyField_bilinear_le :
    ‖(ContinuousLinearMap.apply ℝ E : E →L[ℝ] (E →L[ℝ] E) →L[ℝ] E).flip‖ ≤ (1 : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => ?_
  rw [one_mul]
  exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) (fun x => A.le_opNorm x)

/-- A homogeneous amplitude equation gives all prescribed time jets
from its zeroth time bounds and the coefficient jets. Let `f` and the coefficient `A`, with
values in linear maps, be smooth on `[a, b] × X`, `a < b`, with `∂ₜ f = A f` at every point. Fix
a time `t` of `[a, b]`. If the time derivatives of order `j ≤ q` of `A` at `t` have their
derivatives in `x` up to the order `n` bounded by `B`, and `f` at the time `t` has them bounded
by `C`, then for every `i ≤ q` the time derivative of order `i` of `f` at `t` has its
derivatives in `x` up to the order `n` bounded by `C * (1 + 2 ^ q * 2 ^ n * B) ^ i`. Applied to
the amplitude of the wave with its envelope, this gives all its time derivatives from its size
at the same time, so a bound relative to the seed at the origin is preserved. The proof is an
induction on `i`: the derivative of order `i + 1` of `f` is the derivative of order `i` of
`A f`, which the product rule bounds. -/
theorem activeTimeJet_homogeneous_phaseJetBound {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    {f : ℝ → X → E} {A : ℝ → X → E →L[ℝ] E}
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc a b ×ˢ (univ : Set X)))
    (hA : ContDiffOn ℝ ∞ (Function.uncurry A) (Icc a b ×ˢ (univ : Set X)))
    (hODE : ∀ u ∈ Icc a b, ∀ x, HasDerivWithinAt (fun r => f r x) (A u x (f u x)) (Icc a b) u)
    (q n : ℕ) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hAc : ∀ j ≤ q, PhaseJetBound n B (activeTimeJet a b j A t))
    (hfc : PhaseJetBound n C (f t)) :
    ∀ i ≤ q, PhaseJetBound n (C * (1 + (2 : ℝ) ^ q * (2 : ℝ) ^ n * B) ^ i)
      (activeTimeJet a b i f t) := by
  let growth := 1 + (2 : ℝ) ^ q * (2 : ℝ) ^ n * B
  have hGrowth : 1 ≤ growth := by dsimp only [growth]; linarith only [show 0 ≤ (2 : ℝ) ^ q * (2 : ℝ) ^ n * B by positivity]
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    cases i with
    | zero => simpa only [activeTimeJet_zero, pow_zero, mul_one] using hfc
    | succ i =>
      -- the time derivative of order `i + 1` of `f` is that of order `i` of the product `A f`
      have hEq : activeTimeJet a b (i + 1) f t =
          activeTimeJet a b i (fun u x => A u x (f u x)) t := by
        funext x
        rw [activeTimeJet, iteratedDerivWithin_succ']
        exact iteratedDerivWithin_congr (fun u hu => (hODE u hu x).derivWithin
          (uniqueDiffOn_Icc hab u hu)) ht
      rw [hEq]
      -- the product rule in time, with the bound `B` for `A` and the induction bound for `f`
      have hprod := activeTimeJet_bilinear_phaseJetBound (ContinuousLinearMap.apply ℝ E).flip
        norm_applyField_bilinear_le hab ht hA hf i n hB (show 0 ≤ C * growth ^ i by positivity)
        (fun j hj => hAc j (hj.trans (Nat.le_of_succ_le hi))) ?_
      -- the constant of the product is at most one more factor `1 + 2 ^ q * 2 ^ n * B`
      · intro m hm x
        refine (hprod m hm x).trans ?_
        change (2 : ℝ) ^ i * ((2 : ℝ) ^ n * (B * (C * growth ^ i))) ≤ C * growth ^ (i+1)
        rw [pow_succ]
        calc
          _ = (C * growth ^ i) * ((2 : ℝ) ^ i * (2 : ℝ) ^ n * B) := by ring
          _ ≤ (C * growth ^ i) * ((2 : ℝ) ^ q * (2 : ℝ) ^ n * B) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ (by norm_num) (Nat.le_of_succ_le hi)) (by positivity)) hB)
              (by positivity)
          _ ≤ (C * growth ^ i) * growth :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
          _ = _ := mul_assoc _ _ _
      -- the induction hypothesis for the time derivatives of `f` of the orders `j ≤ i`
      · intro j hj m hm x
        exact (ih j (Nat.lt_succ_iff.mpr hj) (hj.trans (Nat.le_of_succ_le hi)) m hm x).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hGrowth hj) hC)

end

namespace HierarchyTwistedProfile

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T t₀ ell h : ℝ} {k : Vec3}

/-- Transfer fixed-label active-slab time jets through the exact wrapping
on the centered cell, then sum with the factorial time weights. Let `f` be a profile on
`[0, T]` and `raw` a smooth function of time, label and phase on `[t₀, T]`, `0 ≤ t₀ < T`, such
that `f` equals `raw` at the times of `[t₀, T]` and the labels of the centered cell. Let `γ` be
continuous and positive on `[t₀, T]`, `ell ≠ 0`, `h ≠ 0` and `B ≥ 0`. If for every `i ≤ q` and
every `t ∈ [t₀, T]` the time derivative of order `i` of `raw`, in the label scaled by `ell` and
the phase scaled by `h`, has its derivatives up to the order `n` bounded by `γ t * B`, then the
time norm of order `q` of `f`, built on the norm of order `n` weighted by `1/γ`, is at most the
sum of the weights `T ^ i / i!` for `i ≤ q`, times the number of derivative words of order at
most `n`, times `B`. This is how pointwise bounds for the localized wave become bounds for its
periodic extension in the norms of the expansion. The proof bounds each time derivative of the
profile by the bound on the cell and sums. -/
theorem timeJetSeminorm_le_of_activeCellJets (hT : 0 < T) (ht₀ : 0 ≤ t₀) (htT : t₀ < T)
    (hell : ell ≠ 0) (hh : h ≠ 0) (f : HierarchyTwistedProfile T k E)
    (raw : ℝ → Vec3 → ℝ → E)
    (hRaw : ContDiffOn ℝ ∞ (fun z : HierarchyProfilePoint => raw z.1 z.2.1 z.2.2)
      (Icc t₀ T ×ˢ (univ : Set (Vec3 × ℝ))))
    (hCell : ∀ t ∈ Icc t₀ T, ∀ a ∈ centeredCell, ∀ s,
      f.val.val.val (t, a, s) = raw t a s)
    (n q : ℕ) {γ : ℝ → ℝ} (hγ : ContinuousOn γ (Icc t₀ T))
    (hpos : ∀ t ∈ Icc t₀ T, 0 < γ t) {B : ℝ} (hB : 0 ≤ B)
    (hJets : ∀ i ≤ q, ∀ t ∈ Icc t₀ T,
      PhaseJetBound n (γ t * B) (activeTimeJet t₀ T i (fun u => scaledPhaseProfile ell h (raw u)) t)) :
    timeJetSeminorm hT q (amplitudeSeminorm False ell h n hT ht₀ htT.le γ hγ hpos) f ≤
      (∑ i ∈ Finset.range (q + 1), terminalTimeJetWeight T i) *
        ((hierarchyAdmissibleWords (Fin 4) n).card : ℝ) * B := by
  let F (t : ℝ) (x : Vec3 × ℝ) := f.val.val.val (t, x)
  let R (t : ℝ) (x : Vec3 × ℝ) := raw t x.1 x.2
  have hF : ContDiffOn ℝ ∞ (Function.uncurry F) (Icc 0 T ×ˢ (univ : Set (Vec3 × ℝ))) :=
    HierarchySmoothProfile.smooth f.val.val
  have hsmall : Icc t₀ T ⊆ Icc 0 T := Icc_subset_Icc_left ht₀
  have hC (i : ℕ) (hi : i ≤ q) :
      amplitudeSeminorm False ell h n hT ht₀ htT.le γ hγ hpos (timeJet hT i f) ≤
        ((hierarchyAdmissibleWords (Fin 4) n).card : ℝ) * B := by
    apply amplitudeSeminorm_le_of_scaledJetBound hT ht₀ htT.le hγ hpos hell hh hB
    intro t ht
    let g (a : Vec3) (s : ℝ) := activeTimeJet t₀ T i R t (a,s)
    have hreg : ContDiff ℝ ∞ (Function.uncurry g) := activeTimeJet_sliceSmooth htT hRaw i ht
    have heq (a : Vec3) (ha : a ∈ centeredCell) (s : ℝ) :
        (timeJet hT i f).val.val.val (t, a, s) = g a s := by
      rw [timeJet_apply hT i f (hsmall ht) (a,s)]
      change activeTimeJet 0 T i F t (a,s) = activeTimeJet t₀ T i R t (a,s)
      rw [← activeTimeJet_eq_of_subset hT htT hsmall hF i ht (a,s)]
      exact iteratedDerivWithin_congr (fun u hu => hCell u hu a ha s) ht
    exact phaseJetBound_of_centeredCell (hsmall ht) hell hh hreg heq (hJets i hi t ht)
  rw [timeJetSeminorm_apply, mul_assoc, Finset.sum_mul]
  exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (hC i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) (terminalTimeJetWeight_pos hT i).le

end HierarchyTwistedProfile

section Leading

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem activeTimeJet_phaseProduct {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    {f : ℝ → Vec3 → E} (hf : ContDiffOn ℝ ∞ (Function.uncurry f)
      (Icc a b ×ˢ (univ : Set Vec3))) {φ : Vec3 × ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (i n : ℕ) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hfJ : PhaseJetBound n A (activeTimeJet a b i f t)) (hφJ : PhaseJetBound n C φ) :
    PhaseJetBound n ((2 : ℝ) ^ n * (C * A))
      (activeTimeJet a b i (fun u p => φ p • f u p.1) t) := by
  let L : Vec3 × ℝ →L[ℝ] Vec3 := ContinuousLinearMap.fst ℝ Vec3 ℝ
  have hEq : activeTimeJet a b i (fun u p => φ p • f u p.1) t =
      fun p => φ p • activeTimeJet a b i f t (L p) := by
    funext p
    exact iteratedDerivWithin_fun_const_smul_field (φ p) (fun u => f u p.1)
  have hReg := activeTimeJet_sliceSmooth hab hf i ht
  have hLift : PhaseJetBound n A (activeTimeJet a b i f t ∘ L) := by
    intro j hj p
    rw [L.iteratedFDeriv_comp_right hReg p (by simp)]
    calc
      _ ≤ ‖iteratedFDeriv ℝ j (activeTimeJet a b i f t) (L p)‖ * ‖L‖ ^ j := by
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
          (iteratedFDeriv ℝ j (activeTimeJet a b i f t) (L p)).norm_compContinuousLinearMap_le
            (fun _ => L)
      _ ≤ _ := (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..))).trans (hfJ j hj (L p))
  rw [hEq]
  exact phaseJetBound_bilinear_product (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)
    ContinuousLinearMap.opNorm_lsmul_le hφ (hReg.comp L.contDiff) hC hA hφJ hLift

private theorem phaseJetBound_constant_of_norm_le {A : ℝ} {c : E} (hc : ‖c‖ ≤ A) (n : ℕ) :
    PhaseJetBound n A (fun _ : Vec3 => c) := by
  intro m _ x
  cases m with
  | zero => simpa using hc
  | succ m =>
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
    simpa using (norm_nonneg c).trans hc

end Leading

namespace LocalizedAmplitude.SeedOn

noncomputable section

variable {M : ℝ → Vec3 → Vec3 →L[ℝ] Vec3} {κ : ℝ → Vec3 → Vec3}
  {center : ℝ → Vec3} {t₀ T ell D C r h : ℝ}

/-- The actual radius-scaled slow amplitude. Its time equation has the
same generator as the physical amplitude because the envelope is fixed. In formulas it is
`x ↦ g(ell x) 𝐚(t, ell x)`: the amplitude of the seed times the envelope `g` of radius `ell`,
as a function of the label measured in units of `ell`. It is the factor of the leading wave
that depends on time and label, and its bound relative to the seed at the origin is the
starting point of the estimate for the time derivatives of the wave. -/
def scaledEnvelopedAmplitude (w : SeedOn M κ center t₀ T ell D C) (t : ℝ) (x : Vec3) : Vec3 :=
  radialEnvelope ell (ell • x) • w.amplitude t (ell • x)

private theorem scaledEnvelopedAmplitude_smooth {w : SeedOn M κ center t₀ T ell D C}
    (d : w.HierarchyRegularity r h) :
    ContDiffOn ℝ ∞ (Function.uncurry w.scaledEnvelopedAmplitude)
      (Icc t₀ T ×ˢ (univ : Set Vec3)) := by
  let F (z : ℝ × Vec3) := (z.1, ell • z.2)
  have hF : ContDiff ℝ ∞ F := contDiff_fst.prodMk (contDiff_snd.const_smul ell)
  have hMaps : MapsTo F (Icc t₀ T ×ˢ (univ : Set Vec3)) (Icc t₀ T ×ˢ (univ : Set Vec3)) :=
    fun z hz => ⟨hz.1, mem_univ (ell • z.2)⟩
  have hA := d.amplitude_smooth.comp hF.contDiffOn hMaps
  exact ((contDiff_radialEnvelope d.envelope_pos).comp (contDiff_snd.const_smul ell)).contDiffOn.smul hA

private theorem scaledEnvelopedAmplitude_ode (w : SeedOn M κ center t₀ T ell D C)
    {t : ℝ} (ht : t ∈ Icc t₀ T) (x : Vec3) :
    HasDerivWithinAt (fun u => w.scaledEnvelopedAmplitude u x)
      (affineWaveAmplitudeOperator (M t (ell • x)) (κ t (ell • x)) (w.scaledEnvelopedAmplitude t x))
      (Icc t₀ T) t := by
  have hs := (w.equation (ell • x) t ht).const_smul (radialEnvelope ell (ell • x))
  change HasDerivWithinAt (fun u => radialEnvelope ell (ell • x) • w.amplitude u (ell • x)) _ _ _ at hs
  change HasDerivWithinAt (fun u => radialEnvelope ell (ell • x) • w.amplitude u (ell • x)) _ _ _
  rw [scaledEnvelopedAmplitude, map_smul]
  exact hs

/-- The weighted radius and phase jets of the exact unwrapped leading
velocity and carrier-normalized pressure, with any smooth time multiplier.
Taking the multiplier to be the switch or its derivative recovers the
later leading wave and its activation source. Precisely: for every `n` there is a constant
`Eφ ≥ 1` such that the following holds for every seed `w` on `[t₀, T]` with the regularity of a
later wave at the phase length `freq ^ (-1 / 2)`, `freq ≥ 1`, every smooth function `χ` of
time, every `q` and every time `t` of `[t₀, T]`. Let `gen` be the generator of the amplitude
equation and `pre` the coefficient of the pressure, in the label scaled by `ell`. Suppose that
they are smooth on the slab, that their time derivatives up to the order `q` at `t` have
derivatives up to the order `n` bounded by `Bgen` and `Bpre`, that the derivatives up to the
order `q` of `χ` at `t` are bounded by `Bχ`, and that the amplitude with its envelope at the
time `t` is bounded with its derivatives up to the order `n` by `‖center t‖ * Bamp`. Then for
every `i ≤ q` the time derivative of order `i` of `χ` times the leading wave, and of `freq * χ`
times its pressure, in scaled label and phase, have their derivatives up to the order `n`
bounded by `γ * (V * freq ^ (-5 / 4))` and `γ * (P * freq ^ (-5 / 4))`, where
`γ = freq ^ (3 / 4) * ‖center t‖` is the size of the seed,
`V = Eφ * 2 ^ (q + 2 * n) * Bχ * Bamp * (1 + 2 ^ q * 2 ^ n * Bgen) ^ q` and
`P = 2 ^ (q + n) * Bpre * V`. This is the estimate (5.22) of the paper for the time derivatives
of the leading wave, before the bounds of the parent are inserted.

The proof bounds the time derivatives of the amplitude by
`activeTimeJet_homogeneous_phaseJetBound`, multiplies by `χ` and by the pressure coefficient
with `activeTimeJet_bilinear_phaseJetBound`, and multiplies by the phase profile, whose bound
carries the factor `freq ^ (-1 / 2)`. -/
theorem exists_activeScaledLeading_timeJetBounds (n : ℕ) :
    ∃ Eφ : ℝ, 1 ≤ Eφ ∧
    ∀ {t₀ T ell D C r freq : ℝ} {M : ℝ → Vec3 → Vec3 →L[ℝ] Vec3} {κ : ℝ → Vec3 → Vec3}
      {center : ℝ → Vec3} {w : SeedOn M κ center t₀ T ell D C}
      (_hf : 1 ≤ freq) (_d : w.HierarchyRegularity r (freq ^ (-1 / 2 : ℝ)))
      (q : ℕ) {t : ℝ} (_ht : t ∈ Icc t₀ T) {χ : ℝ → ℝ} (_hχ : ContDiff ℝ ∞ χ)
      {Bamp Bgen Bpre Bχ : ℝ} (_hAmp : 0 ≤ Bamp) (_hGen : 0 ≤ Bgen) (_hPre : 0 ≤ Bpre)
      (_hBχ : 0 ≤ Bχ),
      let gen (u : ℝ) (x : Vec3) := affineWaveAmplitudeOperator (M u (ell • x)) (κ u (ell • x))
      let pre (u : ℝ) (x : Vec3) :=
        hierarchyRelayPressureAmplitudeCoefficient (M u (ell • x)) (freq⁻¹ • κ u (ell • x))
      let hh := freq ^ (-1 / 2 : ℝ)
      let γ := freq ^ (3 / 4 : ℝ) * ‖center t‖
      let V := Eφ * (2 : ℝ) ^ (q + 2*n) * Bχ * Bamp * (1 + (2 : ℝ) ^ q * (2 : ℝ) ^ n * Bgen) ^ q
      let P := (2 : ℝ) ^ (q+n) * Bpre * V
      ContDiffOn ℝ ∞ (Function.uncurry gen) (Icc t₀ T ×ˢ (univ : Set Vec3)) →
      ContDiffOn ℝ ∞ (Function.uncurry pre) (Icc t₀ T ×ˢ (univ : Set Vec3)) →
      (∀ i ≤ q, PhaseJetBound n Bgen (activeTimeJet t₀ T i gen t)) →
      (∀ i ≤ q, PhaseJetBound n Bpre (activeTimeJet t₀ T i pre t)) →
      (∀ i ≤ q, ‖iteratedDeriv i χ t‖ ≤ Bχ) →
      PhaseJetBound n (‖center t‖ * Bamp) (w.scaledEnvelopedAmplitude t) →
      ∀ i ≤ q, PhaseJetBound n (γ * (V * freq ^ (-5 / 4 : ℝ)))
        (activeTimeJet t₀ T i (fun u =>
          scaledPhaseProfile ell hh (fun a s => χ u • w.leading hh u a s)) t) ∧
      PhaseJetBound n (γ * (P * freq ^ (-5 / 4 : ℝ)))
        (activeTimeJet t₀ T i (fun u =>
          scaledPhaseProfile ell hh (fun a s => freq * (χ u * w.leadingPressure hh u a s))) t) := by
  obtain ⟨Eφ, hEφ, hPhase⟩ := exists_scaled_wavePhaseJetBounds n
  refine ⟨Eφ, hEφ, ?_⟩
  intro t₀ T ell D C r freq M κ center w hf d q t ht χ hχ Bamp Bgen Bpre Bχ hAmp hGen hPre hBχ
    gen pre hh γ V P hGens hPres hGensJ hPresJ hχJ hAmpJ i hi
  let A := w.scaledEnvelopedAmplitude
  let Amp := ‖center t‖ * Bamp * (1 + (2 : ℝ) ^ q * (2 : ℝ) ^ n * Bgen) ^ q
  let switched (u : ℝ) (x : Vec3) := χ u • A u x
  let press (u : ℝ) (x : Vec3) := pre u x (switched u x)
  let Vlabel := (2 : ℝ) ^ q * ((2 : ℝ) ^ n * (Bχ * Amp))
  let Plabel := (2 : ℝ) ^ q * ((2 : ℝ) ^ n * (Bpre * Vlabel))
  let I := Icc t₀ T
  let J := I ×ˢ (univ : Set Vec3)
  have hAreg : ContDiffOn ℝ ∞ (Function.uncurry A) J := scaledEnvelopedAmplitude_smooth d
  have hχreg : ContDiffOn ℝ ∞ (fun z : ℝ × Vec3 => χ z.1) J := (hχ.comp contDiff_fst).contDiffOn
  have hVreg : ContDiffOn ℝ ∞ (Function.uncurry switched) J := hχreg.smul hAreg
  have hPreg : ContDiffOn ℝ ∞ (Function.uncurry press) J := hPres.clm_apply hVreg
  have hAmp₀ : 0 ≤ Amp := by dsimp only [Amp]; positivity
  have hVlabel : 0 ≤ Vlabel := by dsimp only [Vlabel]; positivity
  have hPlabel : 0 ≤ Plabel := by dsimp only [Plabel]; positivity
  -- the time derivatives of the amplitude with its envelope, from its linear equation
  have hF : ∀ j ≤ q, PhaseJetBound n Amp (activeTimeJet t₀ T j A t) := by
    intro j hj m hm x
    have base := activeTimeJet_homogeneous_phaseJetBound d.start_lt_end ht hAreg hGens
      (fun _ hu x => scaledEnvelopedAmplitude_ode w hu x) q n hGen (mul_nonneg (norm_nonneg _) hAmp)
      hGensJ hAmpJ j hj m hm x
    refine base.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ?_ hj) (by positivity))
    exact le_add_of_nonneg_right (by positivity)
  -- the multiplier `χ` does not depend on the label
  have hS : ∀ j ≤ q, PhaseJetBound n Bχ (activeTimeJet t₀ T j (fun u (_ : Vec3) => χ u) t) := by
    intro j hj
    have heq : activeTimeJet t₀ T j (fun u (_ : Vec3) => χ u) t =
        fun _ => iteratedDeriv j χ t := by
      funext _x
      exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc d.start_lt_end)
        (hχ.contDiffAt.of_le (by simp)) ht
    rw [heq]
    exact phaseJetBound_constant_of_norm_le (hχJ j hj) n
  -- the amplitude times `χ`, and the pressure coefficient applied to it
  have hVJ (j : ℕ) (hj : j ≤ q) : PhaseJetBound n Vlabel (activeTimeJet t₀ T j switched t) := by
    intro m hm x
    have h := activeTimeJet_bilinear_phaseJetBound (ContinuousLinearMap.lsmul ℝ ℝ :
      ℝ →L[ℝ] Vec3 →L[ℝ] Vec3) ContinuousLinearMap.opNorm_lsmul_le d.start_lt_end ht
      hχreg hAreg j n hBχ hAmp₀ (fun p hp => hS p (hp.trans hj)) (fun p hp => hF p (hp.trans hj))
    exact (h m hm x).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hj) (by positivity))
  have hPJ : PhaseJetBound n Plabel (activeTimeJet t₀ T i press t) := by
    intro m hm x
    have h := activeTimeJet_bilinear_phaseJetBound
      (ContinuousLinearMap.apply ℝ ℝ : Vec3 →L[ℝ] (Vec3 →L[ℝ] ℝ) →L[ℝ] ℝ).flip
      (by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => ?_
        rw [one_mul]
        exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg L) (fun x => L.le_opNorm x))
      d.start_lt_end ht hPres hVreg i n hPre hVlabel
      (fun j hj => hPresJ j (hj.trans hi)) (fun j hj => hVJ j (hj.trans hi))
    exact (h m hm x).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hi) (by positivity))
  -- the phase profile and its primitive in the scaled phase, each at most `Eφ * h`
  obtain ⟨hW, hQ⟩ := hPhase hh d.phase_pos d.phase_le_one
  let wave (p : Vec3 × ℝ) := waveProfile hh (hh * p.2)
  let primitive (p : Vec3 × ℝ) := wavePressurePrimitive hh (hh * p.2)
  have hWreg : ContDiff ℝ ∞ wave := (contDiff_waveProfile d.phase_pos d.phase_le_one).comp
    (contDiff_const.mul contDiff_snd)
  have hQreg : ContDiff ℝ ∞ primitive := (contDiff_wavePressurePrimitive d.phase_pos d.phase_le_one).comp
    (contDiff_const.mul contDiff_snd)
  -- the wave and its pressure are products of a function of the phase and a function of the label
  have heV : (fun u => scaledPhaseProfile ell hh (fun a s => χ u • w.leading hh u a s)) =
      (fun u p => wave p • switched u p.1) := by
    funext u p
    simp only [scaledPhaseProfile, Function.comp_def, labelPhaseScale_apply, Function.uncurry_apply_pair,
      SeedOn.leading, scaledEnvelopedAmplitude, switched, A, wave, smul_smul]
    congr 1
    ring
  have heP : (fun u => scaledPhaseProfile ell hh (fun a s => freq * (χ u * w.leadingPressure hh u a s))) =
      (fun u p => primitive p • press u p.1) := by
    funext u p
    simp only [scaledPhaseProfile, Function.comp_def, labelPhaseScale_apply, Function.uncurry_apply_pair,
      SeedOn.leadingPressure, scaledEnvelopedAmplitude, press, pre, switched, A, primitive,
      map_smul, smul_eq_mul]
    have hcoef := normalizedPressureAmplitudeCoefficient_apply_leading (zero_lt_one.trans_le hf)
      (M u (ell • p.1)) (κ u (ell • p.1)) (w.amplitude u (ell • p.1)) 1
    rw [one_smul] at hcoef
    rw [hcoef]
    simp only [wavePressureCoefficient, mul_one, div_eq_mul_inv]
    ring
  -- the phase length times the seed at the origin is `γ * freq ^ (-5 / 4)`
  have hGain : hh * ‖center t‖ = γ * freq ^ (-5 / 4 : ℝ) := by
    have h := (profileWidth_and_seedScale hf).2
    dsimp only [γ]
    calc
      _ = (freq ^ (-3 / 4 : ℝ) * hh) * (freq ^ (3 / 4 : ℝ) * ‖center t‖) := by
        have hprod : freq ^ (-3 / 4 : ℝ) * freq ^ (3 / 4 : ℝ) = 1 := by
          rw [← Real.rpow_add (zero_lt_one.trans_le hf)]
          norm_num
        calc
          _ = (freq ^ (-3 / 4 : ℝ) * freq ^ (3 / 4 : ℝ)) * (hh * ‖center t‖) := by rw [hprod, one_mul]
          _ = _ := by ring
      _ = _ := by rw [h]; ring
  have hEV : (2 : ℝ) ^ n * ((Eφ * hh) * Vlabel) = γ * (V * freq ^ (-5 / 4 : ℝ)) := by
    dsimp only [Vlabel, Amp, V]
    rw [pow_add, pow_mul]
    calc
      _ = (hh * ‖center t‖) * (Eφ * (2 : ℝ) ^ q * ((2 : ℝ) ^ 2) ^ n * Bχ * Bamp *
          (1 + (2 : ℝ) ^ q * (2 : ℝ) ^ n * Bgen) ^ q) := by rw [← pow_mul, Nat.mul_comm, pow_mul]; ring
      _ = _ := by rw [hGain]; ring
  have hEP : (2 : ℝ) ^ n * ((Eφ * hh) * Plabel) = γ * (P * freq ^ (-5 / 4 : ℝ)) := by
    dsimp only [Plabel, P]
    rw [pow_add]
    calc
      _ = ((2 : ℝ) ^ n * ((Eφ * hh) * Vlabel)) * ((2 : ℝ) ^ q * (2 : ℝ) ^ n * Bpre) := by ring
      _ = _ := by rw [hEV]; ring
  rw [heV, heP, ← hEV, ← hEP]
  exact ⟨activeTimeJet_phaseProduct d.start_lt_end ht hVreg hWreg i n hVlabel
      (mul_nonneg (zero_le_one.trans hEφ) d.phase_pos.le) (hVJ i hi) hW,
    activeTimeJet_phaseProduct d.start_lt_end ht hPreg hQreg i n hPlabel
      (mul_nonneg (zero_le_one.trans hEφ) d.phase_pos.le) hPJ hQ⟩

open HierarchyTwistedProfile

/-- The weighted time bounds for the three selected leading profiles are
the radius-scaled active-cell bounds of their exact raw time derivatives. Let `w` be a seed
with the regularity of a later wave, `k` a label wave vector, `γ` continuous and positive on
`[t₀, T]` and `freq ≥ 0`. Suppose that for every `i ≤ q` and every time `t` of `[t₀, T]` the
time derivatives of order `i` of the switched leading wave, of `freq` times the switched
pressure, and of the switching term of the leading wave, in scaled label and phase, have their
derivatives up to the order `n` bounded by `γ t * BV`, `γ t * BP` and `γ t * BS`. Then the time
norms of order `q`, built on the norm of order `n` weighted by `1/γ`, of the three profiles
`w.twistedLeading d k`, `w.twistedPressure d k` and `w.twistedLeadingSwitch d k` satisfy
`V ≤ c * BV`, `freq * P ≤ c * BP` and `S ≤ c * BS`, where `c` is the sum of the weights
`T ^ i / i!` for `i ≤ q` times the number of derivative words of order at most `n`. These are
the norms in which the bound for the leading wave of a step is stated
(`InductiveEulerTip.SelectedLaterInput.exists_leadingTimeJetBudget`). The proof applies
`timeJetSeminorm_le_of_activeCellJets` to each profile, which agrees with the localized wave on
the centered cell of labels. -/
theorem twistedLeading_timeJetSeminorm_bounds {w : SeedOn M κ center t₀ T ell D C}
    (d : w.HierarchyRegularity r h) (k : Vec3) (q n : ℕ) {freq : ℝ} (hf : 0 ≤ freq)
    {γ : ℝ → ℝ} (hγ : ContinuousOn γ (Icc t₀ T)) (hpos : ∀ t ∈ Icc t₀ T, 0 < γ t)
    {BV BP BS : ℝ} (hBV : 0 ≤ BV) (hBP : 0 ≤ BP) (hBS : 0 ≤ BS)
    (hV : ∀ i ≤ q, ∀ t ∈ Icc t₀ T, PhaseJetBound n (γ t * BV)
      (activeTimeJet t₀ T i (fun u => scaledPhaseProfile ell h (w.switchedLeading r h u)) t))
    (hP : ∀ i ≤ q, ∀ t ∈ Icc t₀ T, PhaseJetBound n (γ t * BP)
      (activeTimeJet t₀ T i (fun u =>
        scaledPhaseProfile ell h (fun a s => freq * w.switchedPressure r h u a s)) t))
    (hS : ∀ i ≤ q, ∀ t ∈ Icc t₀ T, PhaseJetBound n (γ t * BS)
      (activeTimeJet t₀ T i (fun u => scaledPhaseProfile ell h (w.leadingSwitchProfile r h u)) t)) :
    let V := timeJetSeminorm d.end_pos q (amplitudeSeminorm False ell h n d.end_pos
      d.nonneg_start d.start_lt_end.le γ hγ hpos) (w.twistedLeading d k)
    let P := timeJetSeminorm d.end_pos q (amplitudeSeminorm False ell h n d.end_pos
      d.nonneg_start d.start_lt_end.le γ hγ hpos) (w.twistedPressure d k)
    let S := timeJetSeminorm d.end_pos q (amplitudeSeminorm False ell h n d.end_pos
      d.nonneg_start d.start_lt_end.le γ hγ hpos) (w.twistedLeadingSwitch d k)
    let C := (∑ i ∈ Finset.range (q + 1), terminalTimeJetWeight T i) *
      ((hierarchyAdmissibleWords (Fin 4) n).card : ℝ)
    V ≤ C * BV ∧ freq * P ≤ C * BP ∧ S ≤ C * BS := by
  intro V P S C
  let I := Icc t₀ T
  let J := I ×ˢ (univ : Set (Vec3 × ℝ))
  have hsub : J ⊆ Iic T ×ˢ (univ : Set (Vec3 × ℝ)) :=
    prod_mono (fun _ ht => ht.2) subset_rfl
  -- the three localized fields are smooth from the activation time on
  have hVreg := (w.contDiffOn_switchedLeading d.start_lt_end d.rate_nonneg d.envelope_pos
    d.phase_pos d.phase_le_one d.amplitude_smooth).mono hsub
  have hPreg := (w.contDiffOn_switchedPressure d.start_lt_end d.rate_nonneg d.envelope_pos
    d.phase_pos d.phase_le_one d.strain_smooth d.covector_smooth d.covector_nonzero d.amplitude_smooth).mono hsub
  have hSwitch : ContDiff ℝ ∞ (deriv (waveSwitch t₀ r)) := by
    apply ContDiff.deriv'
    simpa using contDiff_waveSwitch t₀ r
  have hSreg : ContDiffOn ℝ ∞ (fun z : HierarchyProfilePoint =>
      w.leadingSwitchProfile r h z.1 z.2.1 z.2.2) J :=
    (hSwitch.comp contDiff_fst).contDiffOn.smul
      (w.contDiffOn_leading d.envelope_pos d.phase_pos d.phase_le_one d.amplitude_smooth)
  -- on the centered cell of labels the three profiles are the localized fields
  have hCellV (t : ℝ) (ht : t ∈ I) (a : Vec3) (ha : a ∈ centeredCell) (s : ℝ) :
      (w.twistedLeading d k).val.val.val (t,a,s) = w.switchedLeading r h t a s :=
    w.twistedLeading_cell_eval d k ⟨d.nonneg_start.trans ht.1, ht.2⟩ ha s
  have hCellP (t : ℝ) (ht : t ∈ I) (a : Vec3) (ha : a ∈ centeredCell) (s : ℝ) :
      (freq • w.twistedPressure d k).val.val.val (t,a,s) = freq * w.switchedPressure r h t a s := by
    change freq * (w.twistedPressure d k).val.val.val (t,a,s) = _
    rw [w.twistedPressure_cell_eval d k ⟨d.nonneg_start.trans ht.1, ht.2⟩ ha s]
  have hCellS (t : ℝ) (ht : t ∈ I) (a : Vec3) (ha : a ∈ centeredCell) (s : ℝ) :
      (w.twistedLeadingSwitch d k).val.val.val (t,a,s) = w.leadingSwitchProfile r h t a s :=
    w.twistedLeadingSwitch_cell_eval d k ⟨d.nonneg_start.trans ht.1, ht.2⟩ ha s
  -- so the pointwise bounds on the cell give the three bounds in the weighted time norms
  have hVP := timeJetSeminorm_le_of_activeCellJets d.end_pos d.nonneg_start d.start_lt_end
    d.envelope_pos.ne' d.phase_pos.ne' (w.twistedLeading d k) (w.switchedLeading r h)
    hVreg hCellV n q hγ hpos hBV hV
  have hPP := timeJetSeminorm_le_of_activeCellJets d.end_pos d.nonneg_start d.start_lt_end
    d.envelope_pos.ne' d.phase_pos.ne' (freq • w.twistedPressure d k)
    (fun t a s => freq * w.switchedPressure r h t a s) (contDiffOn_const.mul hPreg)
    hCellP n q hγ hpos hBP hP
  have hSP := timeJetSeminorm_le_of_activeCellJets d.end_pos d.nonneg_start d.start_lt_end
    d.envelope_pos.ne' d.phase_pos.ne' (w.twistedLeadingSwitch d k) (w.leadingSwitchProfile r h)
    hSreg hCellS n q hγ hpos hBS hS
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hf] at hPP
  exact ⟨hVP, hPP, hSP⟩

end

end LocalizedAmplitude.SeedOn

namespace TerminalMixedJetBound

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The fixed spatial slope of a mixed jet estimate is absorbed by the
localized radius, with the time-order prefactor unchanged. Let `f` be smooth on `[0, T] × ℝ³`
and satisfy `TerminalMixedJetBound 0 T q p D (D ^ e) C` with `D ≥ 1`, and let `0 ≤ ell` with
`ell * D ^ p ≤ 1`. Then for `0 ≤ t₀ < T`, every `i ≤ q` and every time `t` of `[t₀, T]`, the time
derivative of order `i` of `(t, y) ↦ f t (ell • y)` within `[t₀, T]` has all its derivatives in
`y` up to the order `n` bounded by `(C 0 + ... + C n) * D ^ e`. So a coefficient of the parent,
whose label derivatives cost powers of `D`, is bounded with all its derivatives once the label
is measured in units of the radius of the envelope. The proof uses that each derivative in `y`
brings a factor `ell`, which cancels the factor `D ^ p` of the bound. -/
theorem scaledActiveTimeJet_phaseJetBound {T t₀ : ℝ} {q p e : ℕ} {D ell : ℝ}
    {C : ℕ → ℝ} {f : ℝ → Vec3 → E}
    (hT : 0 < T) (ht₀ : 0 ≤ t₀) (htT : t₀ < T) (hD : 1 ≤ D) (hEll : 0 ≤ ell)
    (hscale : ell * D ^ p ≤ 1) (hC : ∀ n, 0 ≤ C n)
    (hf : ContDiffOn ℝ ∞ (Function.uncurry f) (Icc 0 T ×ˢ (univ : Set Vec3)))
    (H : TerminalMixedJetBound 0 T q p D (D ^ e) C f) (n : ℕ)
    {i : ℕ} (hi : i ≤ q) {t : ℝ} (ht : t ∈ Icc t₀ T) :
    PhaseJetBound n ((∑ m ∈ Finset.range (n + 1), C m) * D ^ e)
      (activeTimeJet t₀ T i (fun t y => f t (ell • y)) t) := by
  have hs : Icc t₀ T ⊆ Icc 0 T := Icc_subset_Icc_left ht₀
  have hderiv : activeTimeJet t₀ T i (fun u y => f u (ell • y)) t =
      fun y => slabTimeJet 0 T i f t (ell • y) :=
    funext fun y => activeTimeJet_eq_of_subset hT htT hs hf i ht (ell • y)
  intro m hm x
  rw [hderiv]
  have hjet : ‖iteratedFDeriv ℝ m (slabTimeJet 0 T i f t) (ell • x)‖ ≤
      C m * D ^ (p * m + e) := by
    simpa only [pow_add, mul_assoc, mul_comm (D ^ e)] using H i hi m t (hs ht) (ell • x)
  refine ((norm_iteratedFDeriv_scaledLabel_power_le
    (slabTimeJet_slice_smooth hT hf i (hs ht)) hD hEll hscale (hC m) m x hjet).1).trans ?_
  exact mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := C) (fun j _ => hC j)
    (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hm))) (pow_nonneg (zero_le_one.trans hD) _)

end TerminalMixedJetBound

namespace InductiveEulerTip.SelectedLaterInput

open LocalizedAmplitude

/-- The actual future wave has the required zeroth-time weight after
rescaling the envelope label. The radius threshold works at all orders. Precisely: there are a
floor `A ≥ 30` for the radius exponent and constants `cost m ≥ 1` such that for every selected
later wave `d` at a tip of the construction with radius exponent `a ≥ A`, every `m` and every
time `t` from the activation time to the end of the slab, the amplitude of the seed with its
envelope in the scaled label, `d.seed.scaledEnvelopedAmplitude t`, has all its derivatives up
to the order `m` bounded by the size of the seed at the origin at the time `t` times
`cost m * D ^ 13`, where `D` is the ninth power of the frequency of the parent. This is the
input without time derivatives of the estimate for the leading wave. The proof takes it from
the bounds for the seed of a later wave that the main theorem uses
(`exists_parent_seed_leadingAndSlowJetBounds`), with the bounds for the flow and the velocity
of the parent stage. -/
theorem exists_scaledEnvelopedAmplitudeCost :
    ∃ (A : ℕ) (cost : ℕ → ℝ), 30 ≤ A ∧ (∀ m, 1 ≤ cost m) ∧
      ∀ {P : InductiveEulerParameters} {n : ℕ} {tip : InductiveEulerTip P n}
        {Cenv : ℝ} {a : ℕ} (d : tip.SelectedLaterInput Cenv a), A ≤ a → ∀ m : ℕ,
        ∀ t ∈ Icc tip.nextActivation (P.slab (n + 2) tip.nextActivation),
          PhaseJetBound m (‖d.selection.crossing.amplitude t‖ *
            (cost m * (P.frequency (n + 1) ^ (9 : ℕ)) ^ (13 : ℕ))) (d.seed.scaledEnvelopedAmplitude t) := by
  obtain ⟨W, hW, hJets⟩ := InductiveEulerStage.exists_velocity_jet_bounds
  obtain ⟨A, hA, hSeedAll⟩ := exists_parent_seed_leadingAndSlowJetBounds W hW
  choose K cost L hK hCost hL hSeed using hSeedAll
  refine ⟨A, cost, hA, hCost, ?_⟩
  intro P n tip Cenv a d ha m t ht
  let T := P.slab (n + 2) tip.nextActivation
  let D := P.frequency (n + 1) ^ (9 : ℕ)
  have hParentOne : 1 ≤ P.frequency (n + 1) := one_le_two.trans d.parent_frequency_ge_two
  have hF (u : ℝ) (hu : u ∈ Icc 0 T) (x : Vec3) : ‖fderiv ℝ (tip.parent.flow 0 u) x‖ ≤ D :=
    ((d.parent.deformationOn.bounds u hu).2.1 x).2.trans d.parent_frequency_le_scale
  have hG (u : ℝ) (hu : u ∈ Icc 0 T) (x : Vec3) :
      ‖fderiv ℝ (tip.parent.flow u 0) (tip.parent.flow 0 u x)‖ ≤ D :=
    ((d.parent.deformationOn.bounds u hu).2.2 (tip.parent.flow 0 u x)).2.trans d.parent_frequency_le_scale
  have h := hSeed m tip.next_activation_nonnegative d.regularity.start_lt_end d.time_le_one
    d.parent_scale_ge_two d.regularity.envelope_pos (d.radius_le_inverse_power ha)
    d.child_frequency_ge_one d.label_launch_covector_norm d.parent.deformationOn.flow
    d.parent.smooth_velocity (fun u _ => tip.parent.periodic_velocity u) hF hG
    (fun q j hj hq u hu x => hJets tip.parent hParentOne q j hj hq u (d.parent.subset hu) x)
    d.centerWaveOn_labels d.seed (χ := 1) (by norm_num) t ht
  change PhaseJetBound m (‖d.selection.crossing.amplitude t‖ * (cost m * D ^ (13 : ℕ)))
    (fun x => radialEnvelope d.radius (d.radius • x) • d.seed.amplitude t (d.radius • x))
  simpa only [mul_comm ‖d.selection.crossing.amplitude t‖] using h.2.1

open HierarchyTwistedProfile

variable {P : InductiveEulerParameters} {j : ℕ} {tip : InductiveEulerTip P j}
  {Cenv : ℝ} {a : ℕ}

end InductiveEulerTip.SelectedLaterInput

end TorusEuler
