/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/LocalizedPhaseBounds.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.TangentCone.Prod
public import Mathlib.Analysis.Calculus.TangentCone.Real

/-!
# A wave switched on by a flat time cutoff extends smoothly by zero

A profile that is smooth only from the activation time on becomes smooth on the whole time slab once
it is multiplied by a smooth cutoff that vanishes before that time.
`TorusEuler.contDiffOn_flatActivation_smul` says: if `a < b`, `χ` is smooth with `χ t = 0` for
`t ≤ a`, and `g` is smooth on `[a, b] × V` for a real normed space `V`, then
`(t, x) ↦ χ t • g (t, x)` is smooth on `(-∞, b] × V`.
`Euler.Torus.Amplification.LocalizedSeedRegularity` applies it to a switched wave.

## Motivation

A wave after the first is multiplied by a time cutoff `χ̃` that vanishes before the activation time
`t₀`: `V₁ = χ̃ A₁`, `p₁ = χ̃ p[A₁]`, `C₁ = χ̃ C[A₁]`, equation (3.7) of the paper. The profiles
`A₁`, `p[A₁]` and `C[A₁]` are defined and jointly smooth only on the active time interval `[t₀, T]`,
because the seed solves its equation from `t₀` on. Subsection 3.1 states that the products extend
smoothly by zero across `t₀` because the cutoff is flat there. This module proves that statement
about the flat activation. It is needed for the joint smoothness of the expansion on the whole time
slab in Proposition 5.4.

## The idea

For `t ≤ t₀` the product is zero, and on `[t₀, T]` it is a product of two smooth functions. The two
pieces are smooth on closed sets that meet in the time slice `t = t₀`. They glue to a smooth
function on the union if all their derivatives agree on that slice. The derivatives of the zero
piece vanish. By Leibniz' rule, every derivative of the product on the active piece is a sum of
terms that each contain a derivative of the cutoff at `t₀`. These vanish, because the cutoff is
smooth and vanishes for `t ≤ t₀`.

## Main results

* **lemma** `TorusEuler.contDiffOn_flatActivation_smul`: let `a < b`, let `χ` be a smooth real
  function with `χ(t) = 0` for `t ≤ a`, and let `g(t, x)`, with `x` in a real normed space `V`, be
  smooth on `[a, b] × V`. Then `(t, x) ↦ χ(t) g(t, x)` is smooth on `(-∞, b] × V`.

## Relations

The module imports only Mathlib. The arguments for the matching of the derivatives and for the
cutoff are adapted from the files `ChainPlanar/Kit/Bootstrap.lean` and
`CCPoint/Lib/R03/ZeroExtendJoint.lean` of the Lean developments ChainPlanar and CCPoint.
`Euler.Torus.Amplification.LocalizedSeedRegularity` applies the theorem to the profiles of a wave
that is switched on at its activation time.

## What stays open

The profile `g` needs to be smooth only on the closed active slab, and its values for `t < a` play
no role. The theorem is qualitative: it gives no bound for the derivatives of the product. The
bounds for the switched wave, and the term `χ̃'(A₁ + C[A₁])` of (3.8) that the switch leaves in the
residual, are treated in the folders `Launch` and `Hierarchy`. The cutoff is required to vanish for
all `t ≤ a`.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Topology

namespace TorusEuler

section Gluing

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem contDiffOn_union_of_matching_jets {f : V → F} {s t : Set V}
    (hs : IsClosed s) (ht : IsClosed t) (hUs : UniqueDiffOn ℝ s) (hUt : UniqueDiffOn ℝ t)
    (hfs : ContDiffOn ℝ ∞ f s) (hft : ContDiffOn ℝ ∞ f t)
    (hmatch : ∀ x ∈ s ∩ t, ∀ k : ℕ,
      iteratedFDerivWithin ℝ k f s x = iteratedFDerivWithin ℝ k f t x) :
    ContDiffOn ℝ ∞ f (s ∪ t) := by
  classical
  let p := s.piecewise (ftaylorSeriesWithin ℝ f s) (ftaylorSeriesWithin ℝ f t)
  have hps : ∀ k : ℕ, EqOn (fun x => p x k) (fun x => ftaylorSeriesWithin ℝ f s x k) s := by
    intro k x hx
    simp [p, hx]
  have hpt : ∀ k : ℕ, EqOn (fun x => p x k) (fun x => ftaylorSeriesWithin ℝ f t x k) t := by
    intro k x hx
    by_cases hxs : x ∈ s
    · simpa [p, hxs, ftaylorSeriesWithin] using
        hmatch x ⟨hxs, hx⟩ k
    · simp [p, hxs]
  have hleft := (hfs.ftaylorSeriesWithin hUs).congr_series (fun k _ => (hps k).symm)
  have hright := (hft.ftaylorSeriesWithin hUt).congr_series (fun k _ => (hpt k).symm)
  refine HasFTaylorSeriesUpToOn.contDiffOn (f' := p) ⟨?_, ?_, ?_⟩
  · intro x hx
    exact hx.elim (hleft.zero_eq x) (hright.zero_eq x)
  · intro k hk x hx
    rcases hx with hxs | hxt
    · by_cases hxt : x ∈ t
      · exact (hleft.fderivWithin k hk x hxs).union (hright.fderivWithin k hk x hxt)
      · refine (hleft.fderivWithin k hk x hxs).mono_of_mem_nhdsWithin ?_
        rw [mem_nhdsWithin]
        exact ⟨tᶜ, ht.isOpen_compl, hxt, fun _ hy => hy.2.resolve_right hy.1⟩
    · by_cases hxs : x ∈ s
      · exact (hleft.fderivWithin k hk x hxs).union (hright.fderivWithin k hk x hxt)
      · refine (hright.fderivWithin k hk x hxt).mono_of_mem_nhdsWithin ?_
        rw [mem_nhdsWithin]
        exact ⟨sᶜ, hs.isOpen_compl, hxs, fun _ hy => hy.2.resolve_left hy.1⟩
  · intro k hk
    exact (hleft.cont k hk).union_of_isClosed (hright.cont k hk) hs ht

private theorem flat_cutoff_jet_at_activation {χ : ℝ → ℝ} {a : ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hflat : ∀ t ≤ a, χ t = 0) (x : V) (k : ℕ) :
    iteratedFDeriv ℝ k (fun z : ℝ × V => χ z.1) (a, x) = 0 := by
  let w : ℝ × V → ℝ := χ ∘ Prod.fst
  have hw : ContDiff ℝ ∞ w := hχ.comp contDiff_fst
  have hclosed : IsClosed {z | iteratedFDeriv ℝ k w z = 0} :=
    isClosed_eq (hw.continuous_iteratedFDeriv (by simp)) continuous_const
  have hsub : Iio a ×ˢ (univ : Set V) ⊆ {z | iteratedFDeriv ℝ k w z = 0} := by
    intro z hz
    have hzero : w =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_Iio.prod isOpen_univ).mem_nhds hz] with p hp
      exact hflat p.1 (le_of_lt hp.1)
    change iteratedFDeriv ℝ k w z = 0
    rw [(hzero.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply]
  apply closure_minimal hsub hclosed
  rw [closure_prod_eq, closure_Iio, closure_univ]
  exact ⟨mem_Iic.2 le_rfl, mem_univ x⟩

/-- A time cutoff that vanishes up to activation gives joint smoothness on the full pre-terminal
slab. The unweighted profile only needs to be smooth on the closed active slab. Precisely: let
`a < b`, let `χ` be smooth on `ℝ` with `χ t = 0` for all `t ≤ a`, and let `g` be smooth on
`[a, b] × V`, where `V` is a real normed space. Then `(t, x) ↦ χ t • g (t, x)` is smooth on
`(-∞, b] × V`.

This is the statement after (3.7) in the paper that the switched profiles extend smoothly by zero
across the activation time. `Euler.Torus.Amplification.LocalizedSeedRegularity` applies it to the
profiles of a later wave. The product vanishes for `t ≤ a`. At `t = a` all derivatives of the
product within the active slab vanish by Leibniz' rule, since every derivative of the cutoff
vanishes there. Two smooth pieces on closed sets whose derivatives agree on the common part glue to
a smooth function. -/
theorem contDiffOn_flatActivation_smul {a b : ℝ} {χ : ℝ → ℝ} {g : ℝ × V → F}
    (hab : a < b) (hχ : ContDiff ℝ ∞ χ) (hflat : ∀ t ≤ a, χ t = 0)
    (hg : ContDiffOn ℝ ∞ g (Icc a b ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × V => χ z.1 • g z) (Iic b ×ˢ univ) := by
  let w : ℝ × V → ℝ := χ ∘ Prod.fst
  let f : ℝ × V → F := fun z => w z • g z
  let s : Set (ℝ × V) := Iic a ×ˢ univ
  let t : Set (ℝ × V) := Icc a b ×ˢ univ
  have hst : s ∪ t = Iic b ×ˢ univ := by
    change (Iic a ×ˢ (univ : Set V)) ∪ (Icc a b ×ˢ univ) = Iic b ×ˢ univ
    rw [← union_prod, Iic_union_Icc_eq_Iic hab.le]
  have hUs : UniqueDiffOn ℝ s := (uniqueDiffOn_Iic a).prod uniqueDiffOn_univ
  have hUt : UniqueDiffOn ℝ t := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  -- the product vanishes on the slab before the activation
  have hzero : EqOn f (fun _ => (0 : F)) s := by
    intro z hz
    exact (congrArg (fun c : ℝ => c • g z) (hflat z.1 hz.1)).trans (zero_smul ℝ _)
  have hw : ContDiff ℝ ∞ w := hχ.comp contDiff_fst
  have hfs : ContDiffOn ℝ ∞ f s := contDiffOn_const.congr hzero
  have hft : ContDiffOn ℝ ∞ f t := hw.contDiffOn.smul hg
  rw [← hst]
  -- glue the two pieces: their derivatives agree on the common slice `t = a`
  refine contDiffOn_union_of_matching_jets (isClosed_Iic.prod isClosed_univ)
    (isClosed_Icc.prod isClosed_univ) hUs hUt hfs hft ?_
  rintro ⟨r, x⟩ hz k
  have hr : r = a := le_antisymm hz.1.1 hz.2.1.1
  subst r
  change iteratedFDerivWithin ℝ k f s (a, x) = iteratedFDerivWithin ℝ k f t (a, x)
  rw [iteratedFDerivWithin_congr hzero hz.1, iteratedFDerivWithin_fun_zero, Pi.zero_apply]
  symm
  apply norm_le_zero_iff.mp
  -- by Leibniz' rule every term of a derivative of the product at `t = a` has a derivative of the
  -- cutoff as a factor, and these vanish
  refine (norm_iteratedFDerivWithin_smul_le hw.contDiffOn hg hUt hz.2
    (n := k) (by simp)).trans (le_of_eq (Finset.sum_eq_zero fun i _ => ?_))
  have hi : iteratedFDeriv ℝ i w (a, x) = 0 := flat_cutoff_jet_at_activation hχ hflat x i
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hUt
    (hw.of_le (by simp : (i : ℕ∞ω) ≤ ∞)).contDiffAt hz.2,
    hi, norm_zero, mul_zero, zero_mul]

end Gluing

end TorusEuler
