/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Topology.ExtendFrom
public import NavierStokes.Analysis.Extensions.SpatialBorelExtension
import Core.Calculus.IteratedDeriv

/-!
# A smooth extension of a bounded-jet open strip in any dimension

The time extension of Lemmas 10.2 and 10.3 of the paper continues the force, defined for `t < 1`,
smoothly past the terminal time. The spatial factor is any finite-dimensional space, so the same
argument serves every set of slow and torus variables.

The first part glues a closed-past field to a closed-future field along a time hyperplane. Only the
normal time jets are required to match: Schwarz's theorem on a regular closed domain derives the
tangential and mixed derivative equalities, and induction on the order gives joint smoothness.
Joining the past to the Taylor-Borel realization of its normal traces then gives a global smooth
extension that vanishes one unit after the join.

The second part produces the boundary values themselves. Uniform bounds on the joint Fréchet
derivatives on the open strip `(-1, 1) × X` make every derivative tensor uniformly continuous, so
completeness gives limits on the closed strip, and the mean-value theorem identifies their
derivatives, as in the proof of Lemma 10.2. A smooth clamp and a reflection then extend the
closed-strip field to all times, with compact time support and every spatial period preserved.

## Main definitions

* `glue`: the gluing of a past and a future field along a time hyperplane.
* `smoothExtension`: the join of a closed-past field with the Taylor-Borel realization of its
  normal traces.
* `closureJet`, `closedField`: the continuous completion of the derivative tensors and of the
  values on the closure.
* `extension`: the global extension of a bounded-jet open-strip field.

## Main results

* `contDiff_glue`: joint smoothness of the glued field from matching normal jets.
* `smoothExtension_contDiff`, `smoothExtension_zero_from`: the join is smooth and vanishes one
  unit after the join.
* `closedField_contDiffOn`: uniform jet bounds give smoothness on the closure.
* `extension_contDiff`, `extension_eq`: the extension is smooth and equals the field on the open
  strip.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 10.2: derivative limits as `t ↑ 1` from uniform bounds; the proof of
  Lemma 10.3: the continuation past `t = 1` by the series (10.11), with compact time support.
-/

public section

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NavierStokes.GenericEndpointExtension.Gluing

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X]

/-- The unit time direction in space-time. -/
noncomputable def timeVector : (ℝ × X) := (1, 0)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative within `s` in the fixed direction `v`. -/
noncomputable def directional (s : Set (ℝ × X)) (f : (ℝ × X) → V) (v : (ℝ × X))
    (z : (ℝ × X)) : V := fderivWithin ℝ f s z v

/-- The `n`-th derivative within `s` in the time direction. -/
noncomputable def normalIter (s : Set (ℝ × X)) (f : (ℝ × X) → V) : ℕ → (ℝ × X) → V
  | 0 => f
  | n + 1 => directional s (normalIter s f n) timeVector

omit [FiniteDimensional ℝ X] in
/-- A directional derivative within a uniquely differentiable set preserves smoothness on it. -/
private theorem directional_contDiffOn {s : Set (ℝ × X)} {f : (ℝ × X) → V}
    (hf : ContDiffOn ℝ ∞ f s) (hs : UniqueDiffOn ℝ s) (v : (ℝ × X)) :
    ContDiffOn ℝ ∞ (directional s f v) s :=
  (hf.fderivWithin hs (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply contDiffOn_const

omit [FiniteDimensional ℝ X] in
/-- Iterated normal derivatives preserve smoothness on the set. -/
private theorem normalIter_contDiffOn {s : Set (ℝ × X)} {f : (ℝ × X) → V}
    (hf : ContDiffOn ℝ ∞ f s) (hs : UniqueDiffOn ℝ s) (n : ℕ) :
    ContDiffOn ℝ ∞ (normalIter s f n) s := by
  induction n with
  | zero => exact hf
  | succ n ih => exact directional_contDiffOn ih hs timeVector

omit [FiniteDimensional ℝ X] in
/-- Schwarz's theorem commutes two fixed directional derivatives on a
regular closed domain; no symmetry of full higher tensors is assumed. -/
private theorem directional_commute {s : Set (ℝ × X)} {f : (ℝ × X) → V}
    (hf : ContDiffOn ℝ ∞ f s) (hs : UniqueDiffOn ℝ s)
    (hregular : s ⊆ closure (interior s)) {z : (ℝ × X)} (hz : z ∈ s)
    (v w : (ℝ × X)) :
    directional s (directional s f v) w z =
      directional s (directional s f w) v z := by
  have hd :=
    ((hf.fderivWithin hs (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).differentiableOn (by simp)) z hz
  have hv := fderivWithin_clm_apply (c := fderivWithin ℝ f s) (u := fun _ ↦ v)
    (hs z hz) hd (differentiableWithinAt_const v)
  have hw := fderivWithin_clm_apply (c := fderivWithin ℝ f s) (u := fun _ ↦ w)
    (hs z hz) hd (differentiableWithinAt_const w)
  unfold directional
  rw [hv, hw]
  simp only [fderivWithin_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply]
  exact ((hf z hz).isSymmSndFDerivWithinAt
    (by simp [minSmoothness_of_isRCLikeNormedField])
    hs (hregular hz) hz).eq w v

omit [FiniteDimensional ℝ X] in
/-- Any fixed directional derivative commutes with every normal iterate. -/
private theorem normalIter_directional {s : Set (ℝ × X)} {f : (ℝ × X) → V}
    (hf : ContDiffOn ℝ ∞ f s) (hs : UniqueDiffOn ℝ s)
    (hregular : s ⊆ closure (interior s)) (v : (ℝ × X)) (n : ℕ) :
    EqOn (normalIter s (directional s f v) n)
      (directional s (normalIter s f n) v) s := by
  induction n with
  | zero => intro z _; rfl
  | succ n ih =>
    intro z hz
    change directional s (normalIter s (directional s f v) n) timeVector z =
      directional s (directional s (normalIter s f n) timeVector) v z
    have heq := fderivWithin_congr' (𝕜 := ℝ) ih hz
    change fderivWithin ℝ (normalIter s (directional s f v) n) s z timeVector = _
    rw [heq]
    exact directional_commute (normalIter_contDiffOn hf hs n) hs hregular hz v timeVector

omit [FiniteDimensional ℝ X] in
/-- The joint normal iterates equal the one-dimensional derivatives
of the time slice, including at a one-sided boundary. -/
private theorem time_slice_iteratedDerivWithin {I : Set ℝ} {f : (ℝ × X) → V}
    (hI : UniqueDiffOn ℝ I) (hf : ContDiffOn ℝ ∞ f (I ×ˢ univ))
    (x : X) (n : ℕ) :
    EqOn (iteratedDerivWithin n (fun t ↦ f (t, x)) I)
      (fun t ↦ normalIter (I ×ˢ univ) f n (t, x)) I := by
  induction n with
  | zero => simp only [iteratedDerivWithin_zero, normalIter, eqOn_refl]
  | succ n ih =>
    intro t ht
    rw [iteratedDerivWithin_succ, derivWithin_congr ih (ih ht)]
    have hsmooth := normalIter_contDiffOn hf (hI.prod uniqueDiffOn_univ) n
    have hdiff := hsmooth.differentiableOn (by simp) (t, x) ⟨ht, mem_univ x⟩
    have hcurve := hdiff.hasFDerivWithinAt.comp t
      (hasFDerivAt_prodMk_left t x).hasFDerivWithinAt
      (fun y hy ↦ show (y, x) ∈ I ×ˢ univ from ⟨hy, mem_univ x⟩)
    have hderiv : HasDerivWithinAt (fun y ↦ normalIter (I ×ˢ univ) f n (y, x))
        (normalIter (I ×ˢ univ) f (n + 1) (t, x)) I t := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply, normalIter, directional, timeVector] using
        hcurve.hasDerivWithinAt
    exact hderiv.derivWithin (hI t ht)

omit [FiniteDimensional ℝ X] in
/-- Matching boundary values gives matching tangential derivatives; together
with the first normal derivative this determines the full Fréchet derivative. -/
private theorem boundary_fderiv_eq {s t : Set (ℝ × X)} {f g : (ℝ × X) → V} {T : ℝ}
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g t)
    (hBs : ∀ x : X, (T, x) ∈ s) (hBt : ∀ x : X, (T, x) ∈ t)
    (hvalue : ∀ x : X, f (T, x) = g (T, x))
    (hnormal : ∀ x : X, directional s f timeVector (T, x) =
      directional t g timeVector (T, x)) (x : X) :
    fderivWithin ℝ f s (T, x) = fderivWithin ℝ g t (T, x) := by
  have trace {s : Set (ℝ × X)} {f : ℝ × X → V} (hf : ContDiffOn ℝ ∞ f s)
      (hB : ∀ x : X, (T, x) ∈ s) : HasFDerivAt (fun y : X ↦ f (T, y))
        ((fderivWithin ℝ f s (T, x)).comp (ContinuousLinearMap.inr ℝ ℝ X)) x := by
    simpa only [Function.comp_def, hasFDerivWithinAt_univ] using
      (hf.differentiableOn (by simp) (T, x) (hB x)).hasFDerivWithinAt.comp x (s := univ)
        (hasFDerivAt_prodMk_right T x).hasFDerivWithinAt fun y _ ↦ hB y
  have htan := (trace hf hBs).unique
    ((trace hg hBt).congr_of_eventuallyEq (Eventually.of_forall hvalue))
  apply ContinuousLinearMap.ext
  intro v
  have hspatial := congrArg (fun A : X →L[ℝ] V ↦ A v.2) htan
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at hspatial
  have htime : fderivWithin ℝ f s (T, x) timeVector =
      fderivWithin ℝ g t (T, x) timeVector := hnormal x
  have hv : v = v.1 • timeVector + (0, v.2) := by
    ext <;> simp [timeVector]
  rw [hv, map_add, map_add, map_smul, map_smul, htime, hspatial]

omit [FiniteDimensional ℝ X] in
/-- Matching normal trace functions implies matching normal traces after
any directional derivative. The proof derives, rather than assumes, the
necessary tangential and mixed derivative equalities. -/
private theorem normal_match_directional {s t : Set (ℝ × X)} {f g : (ℝ × X) → V} {T : ℝ}
    (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g t)
    (hs : UniqueDiffOn ℝ s) (ht : UniqueDiffOn ℝ t)
    (hregularS : s ⊆ closure (interior s)) (hregularT : t ⊆ closure (interior t))
    (hBs : ∀ x : X, (T, x) ∈ s) (hBt : ∀ x : X, (T, x) ∈ t)
    (hmatch : ∀ n : ℕ, ∀ x : X, normalIter s f n (T, x) = normalIter t g n (T, x))
    (v : (ℝ × X)) (n : ℕ) (x : X) :
    normalIter s (directional s f v) n (T, x) =
      normalIter t (directional t g v) n (T, x) := by
  rw [normalIter_directional hf hs hregularS v n (hBs x),
    normalIter_directional hg ht hregularT v n (hBt x)]
  have hD := boundary_fderiv_eq (normalIter_contDiffOn hf hs n)
    (normalIter_contDiffOn hg ht n) hBs hBt (hmatch n) (hmatch (n + 1)) x
  exact congrArg (fun A : (ℝ × X) →L[ℝ] V ↦ A v) hD

/-- The closed past `t ≤ T`. -/
noncomputable def past (T : ℝ) : Set (ℝ × X) := Iic T ×ˢ univ
/-- The closed future `t ≥ T`. -/
noncomputable def future (T : ℝ) : Set (ℝ × X) := Ici T ×ˢ univ

omit [FiniteDimensional ℝ X] in
/-- The closed past is a set of unique differentiability. -/
private theorem past_uniqueDiff (T : ℝ) : UniqueDiffOn ℝ (past (X := X) T) :=
  (uniqueDiffOn_Iic T).prod uniqueDiffOn_univ

omit [FiniteDimensional ℝ X] in
/-- The closed future is a set of unique differentiability. -/
theorem future_uniqueDiff (T : ℝ) : UniqueDiffOn ℝ (future (X := X) T) :=
  (uniqueDiffOn_Ici T).prod uniqueDiffOn_univ

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
/-- The closed past is contained in the closure of its interior. -/
private theorem past_regular (T : ℝ) : past (X := X) T ⊆ closure (interior (past T)) := by
  simp only [past, interior_prod_eq, interior_Iic,
    interior_univ, closure_prod_eq, closure_Iio, closure_univ]
  exact Subset.rfl

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
/-- The closed future is contained in the closure of its interior. -/
private theorem future_regular (T : ℝ) : future (X := X) T ⊆ closure (interior (future T)) := by
  simp only [future, interior_prod_eq, interior_Ici, interior_univ, closure_prod_eq,
    closure_Ioi, closure_univ]
  exact Subset.rfl

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
/-- Past and future cover space-time. -/
private theorem past_union_future (T : ℝ) : past (X := X) T ∪ future T = univ := by
  ext z
  simp only [past, future, mem_union, mem_prod,
    mem_Iic, mem_Ici, mem_univ, and_true, iff_true]
  exact le_total z.1 T

/-- Glue along the time hyperplane, using the past branch at the join. -/
noncomputable def glue {W : Type*} (T : ℝ) (f g : (ℝ × X) → W) (z : (ℝ × X)) : W :=
  if z.1 ≤ T then f z else g z

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
/-- The glued field agrees with the past branch on the closed past. -/
private theorem glue_eqOn_past {W : Type*} (T : ℝ) (f g : (ℝ × X) → W) :
    EqOn (glue T f g) f (past T) := by
  intro z hz
  exact ite_eq_left hz.1

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
/-- With matching values on the hyperplane, the glued field agrees with the future branch on the
closed future. -/
private theorem glue_eqOn_future {W : Type*} {T : ℝ} {f g : (ℝ × X) → W}
    (hvalue : ∀ x : X, f (T, x) = g (T, x)) :
    EqOn (glue T f g) g (future T) := by
  rintro ⟨t, x⟩ ht
  rcases (show T ≤ t from ht.1).eq_or_lt with rfl | h
  · exact (ite_eq_left le_rfl).trans (hvalue x)
  · exact ite_eq_right h.not_ge

omit [FiniteDimensional ℝ X] in
/-- Full Fréchet derivatives glue when their boundary values match. -/
private theorem hasFDerivAt_glue {T : ℝ} {f g : (ℝ × X) → V}
    {df dg : (ℝ × X) → (ℝ × X) →L[ℝ] V}
    (hf : ∀ z ∈ past T, HasFDerivWithinAt f (df z) (past T) z)
    (hg : ∀ z ∈ future T, HasFDerivWithinAt g (dg z) (future T) z)
    (hvalue : ∀ x : X, f (T, x) = g (T, x))
    (hderiv : ∀ x : X, df (T, x) = dg (T, x)) (z : (ℝ × X)) :
    HasFDerivAt (glue T f g) (glue T df dg z) z := by
  have hL (y : (ℝ × X)) (hy : y ∈ past T) :
      HasFDerivWithinAt (glue T f g) (df y) (past T) y :=
    (hf y hy).congr' (glue_eqOn_past T f g) hy
  have hR (y : (ℝ × X)) (hy : y ∈ future T) :
      HasFDerivWithinAt (glue T f g) (dg y) (future T) y :=
    (hg y hy).congr' (glue_eqOn_future hvalue) hy
  rcases z with ⟨t, x⟩
  rcases lt_trichotomy t T with hlt | heq | hgt
  · have hmem : past T ∈ 𝓝 (t, x) :=
      prod_mem_nhds (Iic_mem_nhds hlt) Filter.univ_mem
    simpa only [glue, ite_eq_left hlt.le] using
      (hL (t, x) ⟨hlt.le, mem_univ x⟩).hasFDerivAt hmem
  · subst t
    have hright : HasFDerivWithinAt (glue T f g) (df (T, x))
        (future T) (T, x) := by
      rw [hderiv x]
      exact hR (T, x) ⟨self_mem_Ici, mem_univ x⟩
    have h := (hL (T, x) ⟨self_mem_Iic, mem_univ x⟩).union hright
    simpa only [past_union_future, hasFDerivWithinAt_univ, glue, ite_eq_left le_rfl] using h
  · have hmem : future T ∈ 𝓝 (t, x) :=
      prod_mem_nhds (Ici_mem_nhds hgt) Filter.univ_mem
    simpa only [glue, ite_eq_right (not_le_of_gt hgt)] using
      (hR (t, x) ⟨hgt.le, mem_univ x⟩).hasFDerivAt hmem

omit [FiniteDimensional ℝ X] in
/-- First-order joint gluing needs only value and first normal-derivative
matching; spatial derivative matching is a consequence. -/
private theorem hasFDerivAt_glue_of_normal {T : ℝ} {f g : (ℝ × X) → V}
    (hf : ContDiffOn ℝ ∞ f (past T)) (hg : ContDiffOn ℝ ∞ g (future T))
    (hvalue : ∀ x : X, f (T, x) = g (T, x))
    (hnormal : ∀ x : X, directional (past T) f timeVector (T, x) =
      directional (future T) g timeVector (T, x)) (z : (ℝ × X)) :
    HasFDerivAt (glue T f g)
      (glue T (fderivWithin ℝ f (past T)) (fderivWithin ℝ g (future T)) z) z :=
  hasFDerivAt_glue (fun y hy ↦ (hf.differentiableOn (by simp) y hy).hasFDerivWithinAt)
    (fun y hy ↦ (hg.differentiableOn (by simp) y hy).hasFDerivWithinAt) hvalue
    (boundary_fderiv_eq hf hg (fun x ↦ ⟨self_mem_Iic, mem_univ x⟩)
      (fun x ↦ ⟨self_mem_Ici, mem_univ x⟩) hvalue hnormal) z

/-- Finite-order induction from all matching normal jets. The induction
keeps the codomain fixed and differentiates in each spacetime direction. -/
private theorem contDiff_glue_finite {T : ℝ} {f g : (ℝ × X) → V}
    (hf : ContDiffOn ℝ ∞ f (past T)) (hg : ContDiffOn ℝ ∞ g (future T))
    (hmatch : ∀ n : ℕ, ∀ x : X,
      normalIter (past T) f n (T, x) = normalIter (future T) g n (T, x))
    (m : ℕ) : ContDiff ℝ m (glue T f g) := by
  induction m generalizing f g with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr (fun z ↦
      (hasFDerivAt_glue_of_normal hf hg (hmatch 0) (hmatch 1) z).continuousAt))
  | succ m ih =>
    have hD := hasFDerivAt_glue_of_normal hf hg (hmatch 0) (hmatch 1)
    have hsucc : ContDiff ℝ ((m : WithTop ℕ∞) + 1) (glue T f g) := by
      apply contDiff_succ_iff_fderiv_apply.mpr
      refine ⟨fun z ↦ (hD z).differentiableAt, by simp, fun v ↦ ?_⟩
      have hdirection : (fun z ↦ fderiv ℝ (glue T f g) z v) =
          glue T (directional (past T) f v) (directional (future T) g v) := by
        funext z
        rw [(hD z).fderiv]
        by_cases hz : z.1 ≤ T <;> simp only [glue, directional, hz, ite_true, ite_false]
      rw [hdirection]
      apply ih (directional_contDiffOn hf (past_uniqueDiff T) v)
        (directional_contDiffOn hg (future_uniqueDiff T) v)
      exact normal_match_directional hf hg (past_uniqueDiff T) (future_uniqueDiff T)
        (past_regular T) (future_regular T)
        (fun x ↦ ⟨self_mem_Iic, mem_univ x⟩) (fun x ↦ ⟨self_mem_Ici, mem_univ x⟩) hmatch v
    simpa only [Nat.cast_add, Nat.cast_one] using hsucc

/-- Joint `C∞` gluing, expressed in one-sided time-slice jets.
No matching of mixed Fréchet tensors is assumed: it is derived from the
normal trace functions and Schwarz's theorem. -/
private theorem contDiff_glue {T : ℝ} {f g : (ℝ × X) → V}
    (hf : ContDiffOn ℝ ∞ f (past T)) (hg : ContDiffOn ℝ ∞ g (future T))
    (hmatch : ∀ n : ℕ, ∀ x : X,
      iteratedDerivWithin n (fun t ↦ f (t, x)) (Iic T) T =
        iteratedDerivWithin n (fun t ↦ g (t, x)) (Ici T) T) :
    ContDiff ℝ ∞ (glue T f g) :=
  contDiff_infty.mpr <| contDiff_glue_finite hf hg fun n x ↦
    (time_slice_iteratedDerivWithin (uniqueDiffOn_Iic T) hf x n self_mem_Iic).symm.trans
      ((hmatch n x).trans (time_slice_iteratedDerivWithin (uniqueDiffOn_Ici T) hg x n self_mem_Ici))

/-- The normal jet of a closed-past field, viewed as a spatial
coefficient for the Taylor-Borel construction. -/
noncomputable def normalTrace (T : ℝ) (f : (ℝ × X) → V) (n : ℕ) (x : X) : V :=
  normalIter (past T) f n (T, x)

omit [FiniteDimensional ℝ X] in
/-- Each normal trace of a smooth closed-past field is smooth in space. -/
theorem normalTrace_contDiff {T : ℝ} {f : (ℝ × X) → V}
    (hf : ContDiffOn ℝ ∞ f (past T)) (n : ℕ) :
    ContDiff ℝ ∞ (normalTrace T f n) :=
  (normalIter_contDiffOn hf (past_uniqueDiff T) n).comp_contDiff
    (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞ (fun x : X ↦ (T, x)))
    (fun x ↦ show (T, x) ∈ past T from ⟨le_refl T, mem_univ x⟩)

omit [FiniteDimensional ℝ X] in
/-- The normal trace is the one-sided time derivative of the slice at `T`. -/
private theorem normalTrace_eq_time_jet {T : ℝ} {f : (ℝ × X) → V}
    (hf : ContDiffOn ℝ ∞ f (past T)) (n : ℕ) (x : X) :
    normalTrace T f n x = iteratedDerivWithin n (fun t ↦ f (t, x)) (Iic T) T :=
  (time_slice_iteratedDerivWithin (uniqueDiffOn_Iic T) hf x n
    self_mem_Iic).symm

omit [FiniteDimensional ℝ X] in
/-- Spatial periods of the field pass to its normal traces. -/
private theorem normalTrace_add_period {T : ℝ} {f : (ℝ × X) → V}
    (hf : ContDiffOn ℝ ∞ f (past T)) (p : X)
    (hperiod : ∀ t ≤ T, ∀ x : X, f (t, x + p) = f (t, x)) (n : ℕ) (x : X) :
    normalTrace T f n (x + p) = normalTrace T f n x := by
  rw [normalTrace_eq_time_jet hf, normalTrace_eq_time_jet hf]
  exact iteratedDerivWithin_congr (fun t ht ↦ hperiod t ht x) self_mem_Iic

section Complete

variable [CompleteSpace V]

/-- A constructed global extension: join the closed-past field to the
Taylor-Borel realization of its normal jets. -/
noncomputable def smoothExtension (T : ℝ) (f : (ℝ × X) → V) (hf : ContDiffOn ℝ ∞ f (past T)) :
    (ℝ × X) → V :=
  glue T f (SpatialBorelExtension.rightExtension (normalTrace T f)
    (normalTrace_contDiff hf) T)

/-- The extension of a smooth closed-past field is smooth on all of space-time. -/
theorem smoothExtension_contDiff {T : ℝ} {f : (ℝ × X) → V}
    (hf : ContDiffOn ℝ ∞ f (past T)) : ContDiff ℝ ∞ (smoothExtension T f hf) := by
  apply contDiff_glue hf
    (SpatialBorelExtension.rightExtension_contDiff (normalTrace T f)
      (normalTrace_contDiff hf) T).contDiffOn
  intro n x
  rw [SpatialBorelExtension.rightExtension_right_jets]
  exact (normalTrace_eq_time_jet hf n x).symm

omit [CompleteSpace V] in
/-- The extension agrees with the field on the closed past. -/
theorem smoothExtension_eqOn_past {T : ℝ} {f : (ℝ × X) → V}
    (hf : ContDiffOn ℝ ∞ f (past T)) : EqOn (smoothExtension T f hf) f (past T) :=
  glue_eqOn_past T f _

omit [CompleteSpace V] in
/-- The extension vanishes from time `T + 1` on. -/
theorem smoothExtension_zero_from {T : ℝ} {f : (ℝ × X) → V}
    (hf : ContDiffOn ℝ ∞ f (past T)) {t : ℝ} (ht : T + 1 ≤ t) (x : X) :
    smoothExtension T f hf (t, x) = 0 := by
  have hnot : ¬t ≤ T := by linarith
  simp only [smoothExtension, glue, ite_eq_right hnot]
  exact SpatialBorelExtension.rightExtension_zero_from (normalTrace T f)
    (normalTrace_contDiff hf) T ht x

/-- Every full mixed jet on the past, including the boundary, is preserved. -/
theorem smoothExtension_iteratedFDeriv {T : ℝ} {f : (ℝ × X) → V}
    (hf : ContDiffOn ℝ ∞ f (past T)) (n : ℕ) {z : (ℝ × X)} (hz : z ∈ past T) :
    iteratedFDeriv ℝ n (smoothExtension T f hf) z = iteratedFDerivWithin ℝ n f (past T) z := by
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv (past_uniqueDiff T)
    ((smoothExtension_contDiff hf).of_le (by simp)).contDiffAt hz]
  exact iteratedFDerivWithin_congr (smoothExtension_eqOn_past hf) hz n

omit [CompleteSpace V] in
/-- Spatial periods of the field pass to its extension. -/
theorem smoothExtension_add_period {T : ℝ} {f : (ℝ × X) → V}
    (hf : ContDiffOn ℝ ∞ f (past T)) (p : X)
    (hperiod : ∀ t ≤ T, ∀ x : X, f (t, x + p) = f (t, x)) (t : ℝ) (x : X) :
    smoothExtension T f hf (t, x + p) = smoothExtension T f hf (t, x) := by
  by_cases ht : t ≤ T
  · simp only [smoothExtension, glue, ite_eq_left ht]
    exact hperiod t ht x
  · simp only [smoothExtension, glue, ite_eq_right ht]
    exact SpatialBorelExtension.rightExtension_add_period (normalTrace T f)
      (normalTrace_contDiff hf) T p (normalTrace_add_period hf p hperiod) t x

end Complete

end NavierStokes.GenericEndpointExtension.Gluing

namespace NavierStokes.GenericEndpointExtension

open Set Filter
open scoped Topology ContDiff

section Closure

variable {Y V : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

omit [NormedSpace ℝ Y] [NormedSpace ℝ V] in
/-- Uniform continuity makes the values Cauchy at every point of the
closure. Completeness supplies a limit; it is not an input assumption. -/
private theorem exists_limit_of_uniformContinuousOn {s : Set Y} {f : Y → V}
    (hf : UniformContinuousOn f s) {x : Y} (hx : x ∈ closure s) :
    ∃ v : V, Tendsto f (𝓝[s] x) (𝓝 v) := by
  have : (𝓝[s] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  apply cauchy_map_iff_exists_tendsto.mp
  apply cauchy_map_iff'.mpr
  apply hf.mono_left
  refine le_inf (cauchy_nhds.mono nhdsWithin_le_nhds).2 ?_
  have hp : 𝓝[s] x ≤ 𝓟 s := inf_le_right
  simpa only [Filter.prod_principal_principal] using Filter.prod_mono hp hp

omit [CompleteSpace V] in
/-- A bound for derivative `n+1` controls differences of the `n`-th
joint derivative on the convex set. -/
private theorem jet_uniformContinuousOn {s : Set Y} {f : Y → V}
    (hs : IsOpen s) (hc : Convex ℝ s) (hf : ContDiffOn ℝ ∞ f s)
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ x ∈ s, ‖iteratedFDeriv ℝ n f x‖ ≤ C)
    (n : ℕ) : UniformContinuousOn (iteratedFDeriv ℝ n f) s := by
  obtain ⟨C, hC⟩ := hb (n + 1)
  let K : NNReal := ⟨max C 0, le_max_right _ _⟩
  have hLip : LipschitzOnWith K (iteratedFDeriv ℝ n f) s := by
    apply hc.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun x hx ↦
        (Core.hasFDerivAt_iteratedFDeriv (hf.contDiffAt (hs.mem_nhds hx)) n).hasFDerivWithinAt)
    intro x hx
    change ‖(iteratedFDeriv ℝ (n + 1) f x).curryLeft‖₊ ≤ K
    apply NNReal.coe_le_coe.mp
    change ‖(iteratedFDeriv ℝ (n + 1) f x).curryLeft‖ ≤ max C 0
    rw [ContinuousMultilinearMap.curryLeft_norm]
    exact (hC x hx).trans (le_max_left _ _)
  exact hLip.uniformContinuousOn

/-- The continuous completion of a joint derivative tensor. -/
noncomputable def closureJet (s : Set Y) (f : Y → V) (n : ℕ) :
    Y → (Y[×n]→L[ℝ] V) := extendFrom s (iteratedFDeriv ℝ n f)

/-- Each derivative tensor converges to its completion at every point of the closure. -/
private theorem closureJet_limit {s : Set Y} {f : Y → V}
    (hs : IsOpen s) (hc : Convex ℝ s) (hf : ContDiffOn ℝ ∞ f s)
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ x ∈ s, ‖iteratedFDeriv ℝ n f x‖ ≤ C)
    (n : ℕ) {x : Y} (hx : x ∈ closure s) :
    Tendsto (iteratedFDeriv ℝ n f) (𝓝[s] x) (𝓝 (closureJet s f n x)) :=
  tendsto_extendFrom (exists_limit_of_uniformContinuousOn
    (jet_uniformContinuousOn hs hc hf hb n) hx)

/-- The completed derivative tensors are continuous on the closure. -/
private theorem closureJet_continuousOn {s : Set Y} {f : Y → V}
    (hs : IsOpen s) (hc : Convex ℝ s) (hf : ContDiffOn ℝ ∞ f s)
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ x ∈ s, ‖iteratedFDeriv ℝ n f x‖ ≤ C)
    (n : ℕ) : ContinuousOn (closureJet s f n) (closure s) :=
  continuousOn_extendFrom Subset.rfl (fun _ hx ↦ exists_limit_of_uniformContinuousOn
    (jet_uniformContinuousOn hs hc hf hb n) hx)

omit [CompleteSpace V] in
/-- On the open set the completed tensor is the derivative tensor. -/
private theorem closureJet_eq {s : Set Y} {f : Y → V}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    (n : ℕ) {x : Y} (hx : x ∈ s) : closureJet s f n x = iteratedFDeriv ℝ n f x :=
  extendFrom_extends
    (fun _ hy ↦ (Core.hasFDerivAt_iteratedFDeriv (hf.contDiffAt (hs.mem_nhds hy)) n)
      |>.continuousAt.continuousWithinAt) x hx

omit [CompleteSpace V] in
/-- Near a point of the open set the completed tensor equals the derivative tensor. -/
private theorem closureJet_eventuallyEq {s : Set Y} {f : Y → V}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s)
    (n : ℕ) {x : Y} (hx : x ∈ s) :
    closureJet s f n =ᶠ[𝓝 x] iteratedFDeriv ℝ n f := by
  filter_upwards [hs.mem_nhds hx] with y hy
  exact closureJet_eq hs hf n hy

/-- The mean-value theorem identifies the derivatives of the completed
tensors on the boundary, including all mixed derivative directions. -/
private theorem closureJet_hasFDerivWithinAt {s : Set Y} {f : Y → V}
    (hs : IsOpen s) (hc : Convex ℝ s) (hf : ContDiffOn ℝ ∞ f s)
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ x ∈ s, ‖iteratedFDeriv ℝ n f x‖ ≤ C)
    (n : ℕ) {x : Y} (hx : x ∈ closure s) :
    HasFDerivWithinAt (closureJet s f n)
      (closureJet s f (n + 1) x).curryLeft (closure s) x := by
  have hD (y : Y) (hy : y ∈ s) : HasFDerivAt (closureJet s f n)
      (iteratedFDeriv ℝ (n + 1) f y).curryLeft y :=
    (Core.hasFDerivAt_iteratedFDeriv (hf.contDiffAt (hs.mem_nhds hy)) n).congr_of_eventuallyEq
      (closureJet_eventuallyEq hs hf n hy)
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy ↦ (hD y hy).differentiableAt.differentiableWithinAt) hc hs
    (fun y hy ↦ (closureJet_continuousOn hs hc hf hb n y hy).mono subset_closure)
  let A : (Y[×(n + 1)]→L[ℝ] V) →L[ℝ] (Y →L[ℝ] (Y[×n]→L[ℝ] V)) :=
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ Y) V)
      |>.toContinuousLinearEquiv.toContinuousLinearMap
  have hlim := A.continuous.continuousAt.tendsto.comp (closureJet_limit hs hc hf hb (n + 1) hx)
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (hD y hy).fderiv.symm

/-- Complete the values using the zeroth tensor. -/
noncomputable def closedField (s : Set Y) (f : Y → V) (x : Y) : V :=
  (closureJet s f 0 x).curry0

omit [CompleteSpace V] in
/-- On the open set the completed field is the original field. -/
private theorem closedField_eq {s : Set Y} {f : Y → V}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {x : Y} (hx : x ∈ s) :
    closedField s f x = f x := by
  rw [closedField, closureJet_eq hs hf 0 hx]
  rfl

/-- Uniform joint derivative bounds give joint smoothness on the
closure. In particular no one-sided trace regularity is assumed. -/
private theorem closedField_contDiffOn {s : Set Y} {f : Y → V}
    (hs : IsOpen s) (hc : Convex ℝ s) (hf : ContDiffOn ℝ ∞ f s)
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ x ∈ s, ‖iteratedFDeriv ℝ n f x‖ ≤ C) :
    ContDiffOn ℝ ∞ (closedField s f) (closure s) :=
  HasFTaylorSeriesUpToOn.contDiffOn (f' := fun x n ↦ closureJet s f n x)
    ⟨fun _ _ ↦ rfl, fun n _ _ hx ↦ closureJet_hasFDerivWithinAt hs hc hf hb n hx,
      fun n _ ↦ closureJet_continuousOn hs hc hf hb n⟩

end Closure

section Strip

variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- The open strip `(-1, 1) × X`. -/
def openStrip : Set (ℝ × X) := Ioo (-1 : ℝ) 1 ×ˢ univ
/-- The closed strip `[-1, 1] × X`. -/
def closedStrip : Set (ℝ × X) := Icc (-1 : ℝ) 1 ×ˢ univ

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
/-- The open strip is open. -/
private theorem openStrip_isOpen : IsOpen (openStrip (X := X)) := isOpen_Ioo.prod isOpen_univ

omit [FiniteDimensional ℝ X] in
/-- The open strip is convex. -/
private theorem openStrip_convex : Convex ℝ (openStrip (X := X)) :=
  (convex_Ioo (-1 : ℝ) 1).prod convex_univ

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
/-- The closure of the open strip is the closed strip. -/
private theorem closure_openStrip : closure (openStrip (X := X)) = closedStrip := by
  simp only [openStrip, closedStrip, closure_prod_eq,
    closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1), closure_univ]

omit [FiniteDimensional ℝ X] in
/-- With uniform joint derivative bounds, the completed field is smooth on the closed strip. -/
theorem stripClosedField_contDiffOn {f : ℝ × X → V}
    (hf : ContDiffOn ℝ ∞ f openStrip)
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ z ∈ openStrip, ‖iteratedFDeriv ℝ n f z‖ ≤ C) :
    ContDiffOn ℝ ∞ (closedField openStrip f) closedStrip := by
  simpa only [closure_openStrip] using
    closedField_contDiffOn openStrip_isOpen openStrip_convex hf hb

/-- A fixed smooth retraction of the past into the closed strip, equal to
the identity for `t ≥ -1/2`. -/
noncomputable def lowerClamp (t : ℝ) : ℝ := t * Real.smoothTransition (2 * t + 2)

/-- The clamp is smooth. -/
private theorem lowerClamp_contDiff : ContDiff ℝ ∞ lowerClamp :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).add contDiff_const))

/-- The clamp is the identity for `t ≥ -1/2`. -/
private theorem lowerClamp_eq {t : ℝ} (ht : -1 / 2 ≤ t) : lowerClamp t = t := by
  rw [lowerClamp, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- For `t ≤ 1` the clamp takes values in `[-1, 1]`. -/
private theorem lowerClamp_mem {t : ℝ} (ht : t ≤ 1) : lowerClamp t ∈ Icc (-1 : ℝ) 1 := by
  by_cases hlow : t ≤ -1
  · rw [lowerClamp, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
    norm_num
  · have hgt : -1 < t := lt_of_not_ge hlow
    by_cases hneg : t ≤ 0
    · have ha := Real.smoothTransition.nonneg (2 * t + 2)
      have hb := Real.smoothTransition.le_one (2 * t + 2)
      have hupper := mul_nonpos_of_nonpos_of_nonneg hneg ha
      dsimp only [lowerClamp]
      constructor <;> nlinarith
    · rw [lowerClamp_eq (by linarith)]
      exact ⟨hgt.le, ht⟩

/-- The field precomposed with the clamp in time. -/
noncomputable def clamped (f : ℝ × X → V) (z : ℝ × X) : V :=
  f (lowerClamp z.1, z.2)

omit [FiniteDimensional ℝ X] [CompleteSpace V] in
/-- The clamped field is smooth on the past `t ≤ 1`. -/
theorem clamped_contDiffOn {f : ℝ × X → V} (hf : ContDiffOn ℝ ∞ f closedStrip) :
    ContDiffOn ℝ ∞ (clamped f) (Gluing.past 1) :=
  hf.comp ((lowerClamp_contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
    (fun z hz ↦ ⟨lowerClamp_mem hz.1, mem_univ z.2⟩)

/-- The extension past `t = 1` of the clamped field. -/
noncomputable def upperClosed (f : ℝ × X → V) (hf : ContDiffOn ℝ ∞ f closedStrip) :
    ℝ × X → V := Gluing.smoothExtension 1 (clamped f) (clamped_contDiffOn hf)

/-- The upper extension is smooth. -/
private theorem upperClosed_contDiff {f : ℝ × X → V} (hf : ContDiffOn ℝ ∞ f closedStrip) :
    ContDiff ℝ ∞ (upperClosed f hf) := Gluing.smoothExtension_contDiff (clamped_contDiffOn hf)

omit [CompleteSpace V] in
/-- The upper extension equals the field for `-1/2 ≤ t ≤ 1`. -/
private theorem upperClosed_eq {f : ℝ × X → V} (hf : ContDiffOn ℝ ∞ f closedStrip)
    {t : ℝ} (hlo : -1 / 2 ≤ t) (hhi : t ≤ 1) (x : X) : upperClosed f hf (t, x) = f (t, x) := by
  rw [upperClosed, Gluing.smoothExtension_eqOn_past (clamped_contDiffOn hf)
    (show (t, x) ∈ Gluing.past 1 from ⟨hhi, mem_univ x⟩)]
  simp only [clamped, lowerClamp_eq hlo]

/-- Time reflection `t ↦ -t`. -/
noncomputable def reflect (f : ℝ × X → V) (z : ℝ × X) : V := f (-z.1, z.2)

omit [FiniteDimensional ℝ X] [CompleteSpace V] in
/-- Time reflection preserves smoothness. -/
private theorem reflect_contDiff {f : ℝ × X → V} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (reflect f) := hf.comp (contDiff_fst.neg.prodMk contDiff_snd)

omit [FiniteDimensional ℝ X] [CompleteSpace V] in
/-- Time reflection preserves smoothness on the closed strip. -/
theorem reflect_contDiffOn {f : ℝ × X → V} (hf : ContDiffOn ℝ ∞ f closedStrip) :
    ContDiffOn ℝ ∞ (reflect f) closedStrip :=
  hf.comp (contDiff_fst.neg.prodMk contDiff_snd).contDiffOn fun z hz ↦
    ⟨⟨neg_le_neg hz.1.2, neg_le.mp hz.1.1⟩, mem_univ z.2⟩

/-- The extension below `t = -1`, obtained by reflecting the upper extension of the reflected
field. -/
noncomputable def lowerClosed (f : ℝ × X → V) (hf : ContDiffOn ℝ ∞ f closedStrip) :
    ℝ × X → V := reflect (upperClosed (reflect f) (reflect_contDiffOn hf))

/-- The lower extension is smooth. -/
private theorem lowerClosed_contDiff {f : ℝ × X → V} (hf : ContDiffOn ℝ ∞ f closedStrip) :
    ContDiff ℝ ∞ (lowerClosed f hf) :=
  reflect_contDiff (upperClosed_contDiff (reflect_contDiffOn hf))

omit [CompleteSpace V] in
/-- The lower extension equals the field for `-1 ≤ t ≤ 1/2`. -/
private theorem lowerClosed_eq {f : ℝ × X → V} (hf : ContDiffOn ℝ ∞ f closedStrip)
    {t : ℝ} (hlo : -1 ≤ t) (hhi : t ≤ 1 / 2) (x : X) : lowerClosed f hf (t, x) = f (t, x) := by
  change upperClosed (reflect f) (reflect_contDiffOn hf) (-t, x) = f (t, x)
  rw [upperClosed_eq (reflect_contDiffOn hf) (by linarith) (by linarith)]
  simp only [reflect, neg_neg]

/-- Use the lower continuation for negative parameters and the upper
continuation for positive ones. They agree on a whole central strip. -/
noncomputable def closedStripExtension (f : ℝ × X → V)
    (hf : ContDiffOn ℝ ∞ f closedStrip) (z : ℝ × X) : V :=
  if z.1 ≤ 0 then lowerClosed f hf z else upperClosed f hf z

omit [CompleteSpace V] in
/-- The two-sided extension equals the field on the closed strip. -/
private theorem closedStripExtension_eq {f : ℝ × X → V} (hf : ContDiffOn ℝ ∞ f closedStrip)
    {z : ℝ × X} (hz : z ∈ closedStrip) : closedStripExtension f hf z = f z := by
  rcases z with ⟨t, x⟩
  by_cases ht : t ≤ 0
  · rw [closedStripExtension, ite_eq_left ht]
    exact lowerClosed_eq hf hz.1.1 (by linarith) x
  · rw [closedStripExtension, ite_eq_right ht]
    exact upperClosed_eq hf (by linarith) hz.1.2 x

/-- The two-sided extension is smooth. -/
private theorem closedStripExtension_contDiff {f : ℝ × X → V}
    (hf : ContDiffOn ℝ ∞ f closedStrip) : ContDiff ℝ ∞ (closedStripExtension f hf) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  rcases lt_trichotomy z.1 0 with hneg | hzero | hpos
  · apply (lowerClosed_contDiff hf).contDiffAt.congr_of_eventuallyEq
    filter_upwards [(continuous_fst.tendsto z).eventually (Iio_mem_nhds hneg)] with y hy
    exact ite_eq_left hy.le
  · apply (upperClosed_contDiff hf).contDiffAt.congr_of_eventuallyEq
    have hband : z.1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by rw [hzero]; norm_num
    filter_upwards [(continuous_fst.tendsto z).eventually (isOpen_Ioo.mem_nhds hband)] with y hy
    rw [closedStripExtension_eq hf ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, mem_univ y.2⟩,
      upperClosed_eq hf hy.1.le (by linarith [hy.2]) y.2]
  · apply (upperClosed_contDiff hf).contDiffAt.congr_of_eventuallyEq
    filter_upwards [(continuous_fst.tendsto z).eventually (Ioi_mem_nhds hpos)] with y hy
    exact ite_eq_right (not_le_of_gt hy)

/-- The constructed extension takes only interior smoothness and bounds on
the joint derivatives as inputs. -/
noncomputable def extension (f : ℝ × X → V) (hf : ContDiffOn ℝ ∞ f openStrip)
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ z ∈ openStrip, ‖iteratedFDeriv ℝ n f z‖ ≤ C) :
    ℝ × X → V := closedStripExtension (closedField openStrip f) (stripClosedField_contDiffOn hf hb)

/-- The extension of a bounded-jet open-strip field is smooth. -/
theorem extension_contDiff {f : ℝ × X → V} (hf : ContDiffOn ℝ ∞ f openStrip)
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ z ∈ openStrip, ‖iteratedFDeriv ℝ n f z‖ ≤ C) :
    ContDiff ℝ ∞ (extension f hf hb) :=
  closedStripExtension_contDiff (stripClosedField_contDiffOn hf hb)

/-- The extension equals the field on the open strip. -/
theorem extension_eq {f : ℝ × X → V} (hf : ContDiffOn ℝ ∞ f openStrip)
    (hb : ∀ n : ℕ, ∃ C : ℝ, ∀ z ∈ openStrip, ‖iteratedFDeriv ℝ n f z‖ ≤ C)
    {z : ℝ × X} (hz : z ∈ openStrip) : extension f hf hb z = f z := by
  rw [extension, closedStripExtension_eq (stripClosedField_contDiffOn hf hb)
    ⟨⟨hz.1.1.le, hz.1.2.le⟩, hz.2⟩]
  exact closedField_eq openStrip_isOpen hf hz

end Strip

end NavierStokes.GenericEndpointExtension
