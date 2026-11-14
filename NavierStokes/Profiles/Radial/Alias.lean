/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The translated radial integral and repeated integration by parts

Sources of the correction steps are integrated along the translated line `u ↦ (u, Y + M u v)` in the
radial variable and an auxiliary variable, which may be the universal cover of a torus.
`aliasIntegral` is this integral over the radial support interval and `wholeAlias` is the same
integral over the whole line; they agree for radially supported sources.
`wholeAlias_directionalDeriv` trades an auxiliary directional derivative for the factor `-1/M` and a
slow derivative, and `wholeAlias_sourceJet` iterates this `p` times using a directional primitive
supplied separately. The integrals are Bochner integrals and the derivatives are Fréchet
derivatives.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 8.2, Step 3: the full-line integral `J g` and its repeated integration by
  parts along the shifted path.
-/

public section

noncomputable section

open Set Function MeasureTheory
open scoped ContDiff Interval

namespace NavierStokes.RadialAlias

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The line along which the auxiliary variable is translated. -/
@[expose] def shift (M : ℝ) (v Y : E) (u : ℝ) : ℝ × E := (u, Y + (M * u) • v)

/-- The translated integral over the radial support interval. -/
@[expose] def aliasIntegral (a b M : ℝ) (v Y : E) (f : ℝ × E → F) : F :=
  ∫ u in a..b, f (shift M v Y u)

/-- The same integral over the whole radial line. -/
def wholeAlias (M : ℝ) (v Y : E) (f : ℝ × E → F) : F :=
  ∫ u : ℝ, f (shift M v Y u)

/-- Support in a fixed radial interval, uniformly in the auxiliary variable. -/
@[expose] def RadiallySupported (a b : ℝ) (f : ℝ × E → F) : Prop :=
  support f ⊆ Prod.fst ⁻¹' Icc a b

/-- The derivative in the slow radial coordinate, holding the auxiliary variable fixed. -/
@[expose] def slowDeriv (f : ℝ × E → F) (z : ℝ × E) : F :=
  fderiv ℝ f z (1, 0)

/-- The auxiliary directional derivative. -/
@[expose] def directionalDeriv (v : E) (f : ℝ × E → F) (z : ℝ × E) : F :=
  fderiv ℝ f z (0, v)

/-- The translated line has velocity `(1, M • v)`. -/
theorem shift_hasDerivAt (M : ℝ) (v Y : E) (u : ℝ) :
    HasDerivAt (shift M v Y) (1, M • v) u := by
  unfold shift
  have h := (hasDerivAt_id u).prodMk
    ((hasDerivAt_const u Y).add (((hasDerivAt_id u).const_mul M).smul_const v))
  simpa only [shift, Pi.add_apply, id_eq, mul_one, zero_add] using h

/-- The translated line is continuous. -/
private theorem shift_continuous (M : ℝ) (v Y : E) : Continuous (shift M v Y) :=
  continuous_iff_continuousAt.mpr fun u ↦ (shift_hasDerivAt M v Y u).continuousAt

/-- This is the chain rule `d/du = ∂u + M L_v` on the translated source. -/
theorem shifted_hasDerivAt {g : ℝ × E → F} {M u : ℝ} {v Y : E}
    (hg : DifferentiableAt ℝ g (shift M v Y u)) :
    HasDerivAt (fun s ↦ g (shift M v Y s))
      (slowDeriv g (shift M v Y u) + M • directionalDeriv v g (shift M v Y u)) u := by
  have h : HasDerivAt (g ∘ shift M v Y)
      (fderiv ℝ g (shift M v Y u) (1, M • v)) u :=
    hg.hasFDerivAt.comp_hasDerivAt u (shift_hasDerivAt M v Y u)
  have hv : ((1 : ℝ), M • v) = (1, (0 : E)) + M • ((0 : ℝ), v) := by norm_num
  rwa [hv, map_add, map_smul] at h

/-- The slow derivative of a `C¹` function is continuous. -/
private theorem slowDeriv_continuous {g : ℝ × E → F} (hg : ContDiff ℝ 1 g) :
    Continuous (slowDeriv g) :=
  (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const

/-- The directional derivative of a `C¹` function is continuous. -/
private theorem directionalDeriv_continuous {g : ℝ × E → F} (hg : ContDiff ℝ 1 g) (v : E) :
    Continuous (directionalDeriv v g) :=
  (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const

omit [NormedSpace ℝ F] in
/-- Restricted to a translated line, a radially supported function vanishes outside `[a, b]`. -/
theorem shifted_support_subset {a b : ℝ} {g : ℝ × E → F}
    (hg : RadiallySupported a b g) (M : ℝ) (v Y : E) :
    support (fun u ↦ g (shift M v Y u)) ⊆ Icc a b := by
  intro u hu
  exact hg hu

/-- Every directional derivative of a radially supported function is radially supported. -/
theorem radialSupport_fderiv_apply {a b : ℝ} {g : ℝ × E → F}
    (hg : RadiallySupported a b g) (w : ℝ × E) :
    RadiallySupported a b (fun z ↦ fderiv ℝ g z w) := by
  have hts : tsupport g ⊆ Prod.fst ⁻¹' Icc a b :=
    closure_minimal hg (isClosed_Icc.preimage continuous_fst)
  intro z hz
  by_contra hn
  have hnot : z ∉ tsupport g := fun h ↦ hn (hts h)
  have hzero := fderiv_of_notMem_tsupport ℝ hnot
  change fderiv ℝ g z w ≠ 0 at hz
  exact hz (by rw [hzero]; rfl)

/-- The slow derivative preserves radial support. -/
theorem radialSupport_slowDeriv {a b : ℝ} {g : ℝ × E → F}
    (hg : RadiallySupported a b g) : RadiallySupported a b (slowDeriv g) :=
  radialSupport_fderiv_apply hg (1, 0)

/-- Compact radial support makes the finite interval integral the whole-line integral. -/
theorem aliasIntegral_eq_wholeAlias {a b M : ℝ} {v Y : E} {g : ℝ × E → F}
    (hc : Continuous g) (hs : RadiallySupported a b g) :
    aliasIntegral a b M v Y g = wholeAlias M v Y g := by
  apply intervalIntegral.integral_eq_integral_of_support_subset
  have hopen : support (fun u ↦ g (shift M v Y u)) ⊆ Ioo a b := by
    simpa only [Function.comp_def, interior_Icc] using
      (hc.comp (shift_continuous M v Y)).isOpen_support.subset_interior_iff.mpr
        (shifted_support_subset hs M v Y)
  exact hopen.trans Ioo_subset_Ioc_self

/-- One integration by parts, including the minus sign and the inverse factor. -/
private theorem aliasIntegral_directionalDeriv [CompleteSpace F]
    {a b M : ℝ} {v Y : E} {g : ℝ × E → F}
    (hM : M ≠ 0) (hg : ContDiff ℝ 1 g) (hs : RadiallySupported a b g) :
    aliasIntegral a b M v Y (directionalDeriv v g) =
      (-M⁻¹) • aliasIntegral a b M v Y (slowDeriv g) := by
  have endpoint_zero_of_support {a b : ℝ} {g : ℝ → F}
      (hc : Continuous g) (hs : support g ⊆ Icc a b) : g a = 0 ∧ g b = 0 := by
    have hopen : support g ⊆ Ioo a b := by
      simpa only [Function.comp_def, interior_Icc] using hc.isOpen_support.subset_interior_iff.mpr
          hs
    exact ⟨notMem_support.mp fun h ↦ lt_irrefl a (hopen h).1,
      notMem_support.mp fun h ↦ lt_irrefl b (hopen h).2⟩
  have hslow : Continuous (fun u ↦ slowDeriv g (shift M v Y u)) :=
    (slowDeriv_continuous hg).comp (shift_continuous M v Y)
  have hdir : Continuous (fun u ↦ directionalDeriv v g (shift M v Y u)) :=
    (directionalDeriv_continuous hg v).comp (shift_continuous M v Y)
  have hscaled : Continuous (fun u ↦ M • directionalDeriv v g (shift M v Y u)) :=
    continuous_const.smul hdir
  have hboundary := endpoint_zero_of_support (hg.continuous.comp (shift_continuous M v Y))
    (shifted_support_subset hs M v Y)
  dsimp only [Function.comp_apply] at hboundary
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ shifted_hasDerivAt ((hg.differentiable (by norm_num)) (shift M v Y u)))
    ((hslow.add hscaled).intervalIntegrable a b)
  rw [hboundary.1, hboundary.2, sub_self,
    intervalIntegral.integral_add (hslow.intervalIntegrable a b)
      (hscaled.intervalIntegrable a b), intervalIntegral.integral_smul] at hFTC
  have hsum : aliasIntegral a b M v Y (slowDeriv g) +
      M • aliasIntegral a b M v Y (directionalDeriv v g) = 0 := hFTC
  rw [neg_smul, ← smul_neg]
  exact (eq_inv_smul_iff₀ hM).mpr (eq_neg_of_add_eq_zero_right hsum)

/-- One integration by parts for the whole-line integral: a directional derivative costs the factor
`-1/M` and a slow derivative. -/
private theorem wholeAlias_directionalDeriv [CompleteSpace F]
    {a b M : ℝ} {v Y : E} {g : ℝ × E → F}
    (hM : M ≠ 0) (hg : ContDiff ℝ 1 g) (hs : RadiallySupported a b g) :
    wholeAlias M v Y (directionalDeriv v g) =
      (-M⁻¹) • wholeAlias M v Y (slowDeriv g) := by
  have radialSupport_directionalDeriv {a b : ℝ} {g : ℝ × E → F}
      (hg : RadiallySupported a b g) (v : E) :
      RadiallySupported a b (directionalDeriv v g) :=
    radialSupport_fderiv_apply hg (0, v)
  rw [← aliasIntegral_eq_wholeAlias (directionalDeriv_continuous hg v)
      (radialSupport_directionalDeriv hs v),
    ← aliasIntegral_eq_wholeAlias (slowDeriv_continuous hg) (radialSupport_slowDeriv hs)]
  exact aliasIntegral_directionalDeriv hM hg hs

/-- Successive slow derivatives of directional primitives. -/
@[expose] def sourceJet (J : (ℝ × E → F) → (ℝ × E → F)) (f : ℝ × E → F) (p : ℕ) :
    ℝ × E → F := (slowDeriv ∘ J)^[p] f

/-- The zeroth source jet is the source. -/
@[simp] theorem sourceJet_zero (J : (ℝ × E → F) → (ℝ × E → F)) (f : ℝ × E → F) :
    sourceJet J f 0 = f := by rfl

/-- Each source jet is the slow derivative of the directional primitive of the previous one. -/
theorem sourceJet_succ (J : (ℝ × E → F) → (ℝ × E → F)) (f : ℝ × E → F) (p : ℕ) :
    sourceJet J f (p + 1) = slowDeriv (J (sourceJet J f p)) := by
  simp only [sourceJet, Function.iterate_succ_apply', Function.comp_apply]

/-- Arbitrarily many integrations by parts: the whole-line integral of the source equals `(-1/M)^p`
times the integral of its `p`-th source jet. -/
theorem wholeAlias_sourceJet [CompleteSpace F] {a b M : ℝ} {v Y : E}
    (J : (ℝ × E → F) → (ℝ × E → F)) (f : ℝ × E → F) (p : ℕ) (hM : M ≠ 0)
    (hJ : ∀ n < p, ContDiff ℝ 1 (J (sourceJet J f n)))
    (hs : ∀ n < p, RadiallySupported a b (J (sourceJet J f n)))
    (hr : ∀ n < p, directionalDeriv v (J (sourceJet J f n)) = sourceJet J f n) :
    wholeAlias M v Y f = (-M⁻¹) ^ p • wholeAlias M v Y (sourceJet J f p) := by
  revert hJ hs hr
  induction p with
  | zero =>
      intro _ _ _
      simp only [sourceJet_zero, pow_zero, one_smul]
  | succ p ih =>
      intro hJ hs hr
      have hp := ih (fun n hn ↦ hJ n (Nat.lt_trans hn (Nat.lt_succ_self p)))
        (fun n hn ↦ hs n (Nat.lt_trans hn (Nat.lt_succ_self p)))
        (fun n hn ↦ hr n (Nat.lt_trans hn (Nat.lt_succ_self p)))
      have hstep := wholeAlias_directionalDeriv hM (hJ p (Nat.lt_succ_self p))
        (hs p (Nat.lt_succ_self p)) (v := v) (Y := Y)
      rw [hr p (Nat.lt_succ_self p), ← sourceJet_succ] at hstep
      rw [hp, hstep, smul_smul, ← pow_succ]

end NavierStokes.RadialAlias
