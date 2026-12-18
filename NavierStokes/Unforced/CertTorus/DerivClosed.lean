/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.RegularStatements
public import PDE.Analysis.Complex.Definitions

/-!
# A limit of elements with bounded derivatives has the derivative, with the same bound

The existence of a derivative in `X` with a bound survives a limit: if `xₘ → x` in `X` and
`yₘ = ∂^α xₘ` with `‖yₘ‖ ≤ B` for all `m`, then `x` has a derivative `y = ∂^α x` with `‖y‖ ≤ B`.
This is `Breakdown.FarField.derivClosed_holds`, the proposition `DerivClosed`, proved with the lemma
of Fatou applied to the symbols along a subsequence that converges almost everywhere.
`NavierStokes.Unforced.CertTorus.SmoothFieldClosed` uses it as a hypothesis of
`Breakdown.FarField.LocalGainOfPicard`.

## Motivation

The bounds for derivatives of a mild solution are first proved for its Picard iterates. To
pass to the solution one needs that the existence of a derivative with a bound survives a
limit in `X`. This is the proposition `DerivClosed`. It serves the regularity of an orbit in
the proof that a weak profile gives a profile, on the way from a cell system to the statement
on the torus (question `unforced`).

## The idea

Let `xₘ → x` in `X` and let `yₘ = ∂^α xₘ` with `‖yₘ‖ ≤ B`. A subsequence of the symbols of `xₘ`
converges almost everywhere to the symbol of `x`, so the symbols of the `yₘ`, which are the
monomial times the symbols of the `xₘ`, converge almost everywhere to the monomial times the
symbol of `x`. By the lemma of Fatou this limit is square integrable with norm at most `B`.
It defines an element of `L²`, and this element lies in the subspace of `X`, because the two
conditions that define the subspace pass to limits almost everywhere.

## Main results

* **all** `Breakdown.FarField.derivClosed_holds`: the proposition `DerivClosed`. If `xₘ → x`
  in `X`, `IsDerivX α (xₘ) (yₘ)` and `‖yₘ‖ ≤ B` for all `m`, then there is `y` with
  `IsDerivX α x y` and `‖y‖ ≤ B`.
* **general lemma** `Breakdown.FarField.Internal.DerivClosedProof.mem_sig_of_ae_tendsto`: if
  elements of the subspace `Sig` of `L²` converge almost everywhere to a function `G`, then an
  element of `L²` that equals `G` almost everywhere lies in `Sig`.
* **general lemma** `Breakdown.FarField.Internal.DerivClosedProof.tendsto_coe_of_tendsto`:
  convergence in `X` gives convergence in `L²`.

## Relations

`Breakdown.FarField.DerivClosed` and `Breakdown.FarField.IsDerivX` are defined in
`NavierStokes.Unforced.CertTorus.RegularStatements`. The theorem is used in
`NavierStokes.Unforced.CertTorus.SmoothFieldClosed`, as a hypothesis of
`Breakdown.FarField.LocalGainOfPicard`.

## What stays open

Nothing: the statement is proved for every convergent sequence of `X`.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory Filter
open scoped Topology ENNReal

noncomputable section

namespace Breakdown.FarField

open Freq Freq.Internal.H1Consistency

namespace Internal.DerivClosedProof

/-- Convergence in `X` gives convergence in `L²`. -/
theorem tendsto_coe_of_tendsto {xs : ℕ → X} {x : X} (h : Tendsto xs atTop (𝓝 x)) :
    Tendsto (fun m => ((xs m : X) : L2C)) atTop (𝓝 (x : L2C)) :=
  (continuous_subtype_val.tendsto x).comp h

/-- If a sequence in the subspace `Sig` of `L²` converges almost everywhere to a function `G`, an
element of `L²` that equals `G` almost everywhere lies in `Sig`. -/
theorem mem_sig_of_ae_tendsto {g : ℕ → L2C} (hg : ∀ i, g i ∈ Sig) {G : Space → Coef}
    (hlim : ∀ᵐ ξ ∂volume, Tendsto (fun i => (g i : Space → Coef) ξ) atTop (𝓝 (G ξ)))
    {h : L2C} (hh : (h : Space → Coef) =ᵐ[volume] G) : h ∈ Sig := by
  have h1 := Breakdown.Freq.fieldOpRealized
  have hS : ∀ i, reflConj (g i) = g i ∧ fieldOp id longitudinal (g i) = 0 :=
    fun i => (mem_sig_iff _).1 (hg i)
  have hR : ∀ᵐ ξ ∂volume, ∀ i,
      conjVec ((g i : Space → Coef) (-ξ)) = (g i : Space → Coef) ξ := by
    rw [ae_all_iff]
    intro i
    have e0 := Freq.reflConj_ae h1 (g i)
    rw [(hS i).1] at e0
    filter_upwards [e0] with ξ e
    exact e.symm
  have hL : ∀ᵐ ξ ∂volume, ∀ i, longitudinal ξ ((g i : Space → Coef) ξ) = 0 := by
    rw [ae_all_iff]
    intro i
    have e0 := Freq.longitudinal_ae h1 (g i)
    rw [(hS i).2] at e0
    filter_upwards [e0, Lp.coeFn_zero Coef 2 (volume : Measure Space)] with ξ e z
    rw [← e, z, Pi.zero_apply]
  have hlimneg : ∀ᵐ ξ ∂volume,
      Tendsto (fun i => (g i : Space → Coef) (-ξ)) atTop (𝓝 (G (-ξ))) :=
    (Measure.measurePreserving_neg (volume : Measure Space)).quasiMeasurePreserving.ae hlim
  rw [mem_sig_iff]
  constructor
  · apply Lp.ext
    filter_upwards [Freq.reflConj_ae h1 h, ae_comp_neg hh, hh, hR, hlim, hlimneg]
      with ξ e1 e2 e3 e4 e5 e6
    rw [e1, e2, e3]
    have t1 : Tendsto (fun i => conjVec ((g i : Space → Coef) (-ξ))) atTop
        (𝓝 (conjVec (G (-ξ)))) :=
      (conjVec.continuous.tendsto _).comp e6
    simp only [e4] at t1
    exact tendsto_nhds_unique t1 e5
  · apply Lp.ext
    filter_upwards [Freq.longitudinal_ae h1 h, hh, hL, hlim,
      Lp.coeFn_zero Coef 2 (volume : Measure Space)] with ξ e1 e2 e3 e4 z
    rw [e1, e2, z, Pi.zero_apply]
    have t1 : Tendsto (fun i => longitudinal ξ ((g i : Space → Coef) ξ)) atTop
        (𝓝 (longitudinal ξ (G ξ))) :=
      ((longitudinal ξ).continuous.tendsto _).comp e4
    simp only [e3] at t1
    exact tendsto_nhds_unique t1 tendsto_const_nhds

end Internal.DerivClosedProof

open Internal.DerivClosedProof

/-- The proposition `DerivClosed`. If `xₘ → x` in `X`, `IsDerivX α (xₘ) (yₘ)` and `‖yₘ‖ ≤ B` for all
`m`, then there is `y` with `IsDerivX α x y` and `‖y‖ ≤ B`. -/
theorem derivClosed_holds : DerivClosed := by
  intro n α x xs ys B hx hder hB
  obtain ⟨ns, -, hns⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (tendsto_coe_of_tendsto hx)).exists_seq_tendsto_ae
  have hall : ∀ᵐ ξ ∂volume, ∀ m, symX (ys m) ξ = monoSymbol α ξ • symX (xs m) ξ :=
    ae_all_iff.2 hder
  have hlim : ∀ᵐ ξ ∂volume, Tendsto (fun i => symX (ys (ns i)) ξ) atTop
      (𝓝 (monoSymbol α ξ • symX x ξ)) := by
    filter_upwards [hns, hall] with ξ e1 e2
    simp only [e2]
    exact e1.const_smul (monoSymbol α ξ)
  have hmeas : ∀ i, AEStronglyMeasurable (fun ξ => symX (ys (ns i)) ξ) volume :=
    fun i => Lp.aestronglyMeasurable _
  have hGm : AEStronglyMeasurable (fun ξ => monoSymbol α ξ • symX x ξ) volume :=
    aestronglyMeasurable_of_tendsto_ae atTop hmeas hlim
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hle : eLpNorm (fun ξ => monoSymbol α ξ • symX x ξ) 2 volume ≤ ENNReal.ofReal B := by
    refine (Lp.eLpNorm_lim_le_liminf_eLpNorm hmeas _ hGm hlim).trans ?_
    refine Filter.liminf_le_of_frequently_le (Frequently.of_forall fun i => ?_)
    show eLpNorm ((ys (ns i) : L2C) : Space → Coef) 2 volume ≤ ENNReal.ofReal B
    rw [← Lp.eNorm_def, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hB _)
  have hm : MemLp (fun ξ => monoSymbol α ξ • symX x ξ) 2 volume :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_of_le_of_lt hle ENNReal.ofReal_lt_top)
  have hsig : hm.toLp _ ∈ Sig :=
    mem_sig_of_ae_tendsto (fun i => (ys (ns i)).2) hlim hm.coeFn_toLp
  refine ⟨⟨hm.toLp _, hsig⟩, ?_, ?_⟩
  · show ∀ᵐ ξ ∂volume, ((hm.toLp _ : L2C) : Space → Coef) ξ = monoSymbol α ξ • symX x ξ
    exact hm.coeFn_toLp
  · show ‖hm.toLp _‖ ≤ B
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal hB0 hle

end Breakdown.FarField
