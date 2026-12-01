/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Transfer.StatementsLocal

/-!
# The end value of the linearized Duhamel term is compact for a piece `φ(t) y`

## Motivation

The compactness of the linearized step map is reduced to pieces of the simplest form. For
such a piece, why is the end value of the bilinear term a compact operator?
(question `unforced`) The module proves this case, for the transfer theorem.

## The idea

Let `f(t) = φ(t) y`, where the operators `K τ y` are compact for all `τ > 0`. The end value is
`∫₀ᵀ K (T - s) (f(s), v(s)) ds`. The part of the integral over `[T - ε, T]` is small in norm,
uniformly for `‖v‖ ≤ 1`, by the bound `‖K τ‖ ≤ CK τ^(-3/4)`. On `[0, T - ε]` the semigroup
property gives `K (T - s) (f(s), v(s)) = G (T - ε - s) (K ε (y, φ(s) v(s)))`. The values lie
in the image, under the jointly continuous map `(t, x) ↦ G t x`, of `[0, T]` times the
closure of the image of a ball under the compact operator `K ε y`. This set is compact, and
the integral is `T - ε` times an average, which lies in the closed convex hull of the set,
again compact. So the image of the unit ball is totally bounded.

## Main results

* **all** `Breakdown.compactSimple_of`: if `VarConstIntegralStatement` and
  `PieceOperatorStatement` hold, then `CompactSimpleStatement` holds: for every frame, every
  `0 < T ≤ 1`, every `y` with `K τ y` compact for all `τ > 0` and every piece `f(t) = φ(t) y`,
  the operator `g ↦ (pieceBil T f g)(T)` is compact.
* **general lemma** `Breakdown.CompactSimpleInternal.continuousOn_G_apply`: for every frame the map
  `(t, x) ↦ G t x` is continuous on `[0, ∞) × X`.

And three further lemmas on the extension of a piece to the real line.

## Relations

The statements are defined in `NavierStokes.Unforced.Transfer.StatementsLocal`. The
hypotheses are closed by `Breakdown.varConstIntegral` and `Breakdown.pieceOperator` in
`NavierStokes.Unforced.Transfer.Exports`. `Breakdown.compactPiece_of` of
`NavierStokes.Unforced.Transfer.CompactPiece` extends the result to all pieces.

## What stays open

Nothing beyond the two hypotheses, which the folder proves.
-/

@[expose] public section

open MeasureTheory Set Real Metric Filter Topology

noncomputable section

namespace Breakdown

namespace CompactSimpleInternal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem extendPiece_eq {T : ℝ} (hT : 0 ≤ T) (f : Piece X T) (s : ℝ) :
    extendPiece f s = f (projIcc 0 T hT s) := by
  simp only [extendPiece, dite_eq_left hT]
  rfl

/-- For every frame `H : HeatBilinear X` on a Banach space `X`, the map `(t, x) ↦ H.G t x` is
continuous on `[0, ∞) × X`. -/
theorem continuousOn_G_apply [CompleteSpace X] (H : HeatBilinear X) :
    ContinuousOn (fun p : ℝ × X => H.G p.1 p.2) (Ici 0 ×ˢ univ) := by
  intro p hp
  have h1 : ContinuousWithinAt (fun q : ℝ × X => H.G q.1 p.2) (Ici 0 ×ˢ univ) p :=
    ((H.G_cont p.2).comp continuousOn_fst
      (fun q (hq : q ∈ Ici (0 : ℝ) ×ˢ (univ : Set X)) => hq.1)) p hp
  have h2 : Tendsto (fun q : ℝ × X => H.G q.1 (q.2 - p.2)) (𝓝[Ici 0 ×ˢ univ] p) (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun q : ℝ × X => ‖q.2 - p.2‖)
    · filter_upwards [self_mem_nhdsWithin] with q hq
      calc ‖H.G q.1 (q.2 - p.2)‖ ≤ ‖H.G q.1‖ * ‖q.2 - p.2‖ := (H.G q.1).le_opNorm _
        _ ≤ 1 * ‖q.2 - p.2‖ := by
          gcongr
          exact H.G_norm _ hq.1
        _ = ‖q.2 - p.2‖ := one_mul _
    · have h3 : Tendsto (fun q : ℝ × X => ‖q.2 - p.2‖) (𝓝 p) (𝓝 ‖p.2 - p.2‖) :=
        ((continuous_snd.sub continuous_const).norm).tendsto p
      rw [sub_self, norm_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
  have h4 := h1.tendsto.add h2
  rw [add_zero] at h4
  refine h4.congr (fun q => ?_)
  rw [map_sub]
  abel

end CompactSimpleInternal

open CompactSimpleInternal in
/-- If `VarConstIntegralStatement` and `PieceOperatorStatement` hold, the end value of the bilinear
term with a piece `φ(t) y` is a compact operator. Precisely (`CompactSimpleStatement`), for every
frame `H`, every `0 < T ≤ 1`, every `y` with `H.K τ y` compact for all `τ > 0` and every piece
`f(t) = φ(t) y` with `φ` continuous, the operator `g ↦ (H.pieceBil T f g)(T)` is compact. The
hypotheses give the integrability, the bound and the continuity of the Duhamel integral, and the
formulas and norm bounds of `H.pieceBil T` and `H.pieceFree T`. -/
theorem compactSimple_of (h1 : VarConstIntegralStatement) (h2 : PieceOperatorStatement) :
    CompactSimpleStatement := by
  intro X _ _ _ H T y φ f hT hT1 hK hf
  have hT0 : 0 ≤ T := hT.le
  have hfe : ∀ s, extendPiece f s = φ (projIcc 0 T hT0 s) • y := fun s => by
    rw [extendPiece_eq hT0, hf]
  have hOp : ∀ v : Piece X T, ((pieceEnd T).comp (H.pieceBil T f)) v =
      ∫ s in (0 : ℝ)..T, H.K (T - s) (extendPiece f s) (extendPiece v s) := by
    intro v
    have h := (h2 X H T hT).1 f v ⟨T, hT0, le_rfl⟩
    simp only [ContinuousLinearMap.comp_apply, pieceEnd, dite_eq_left hT0,
      ContinuousMap.evalCLM_apply]
    exact h
  have hlimc : ContinuousAt (fun ε : ℝ => 4 * H.CK * ε ^ (1 / 4 : ℝ) * ‖f‖ * 1) 0 :=
    ((continuousAt_const.mul (Real.continuousAt_rpow_const 0 _ (Or.inr (by norm_num)))).mul
      continuousAt_const).mul continuousAt_const
  have h00 : 4 * H.CK * (0 : ℝ) ^ (1 / 4 : ℝ) * ‖f‖ * 1 = 0 := by
    rw [Real.zero_rpow (by norm_num)]
    ring
  have hlim : Tendsto (fun ε : ℝ => 4 * H.CK * ε ^ (1 / 4 : ℝ) * ‖f‖ * 1) (𝓝[>] 0) (𝓝 0) := by
    have h := hlimc.tendsto
    simp only [h00] at h
    exact h.mono_left nhdsWithin_le_nhds
  have htb : TotallyBounded (((pieceEnd T).comp (H.pieceBil T f)) '' closedBall 0 1) := by
    refine Metric.totallyBounded_iff.2 (fun δ hδ => ?_)
    obtain ⟨ε, hεδ, hε⟩ :=
      ((hlim.eventually (gt_mem_nhds (half_pos hδ))).and (Ioo_mem_nhdsGT hT)).exists
    have hKc : IsCompact (closure (H.K ε y '' closedBall 0 ‖φ‖)) :=
      IsCompactOperator.isCompact_closure_image_closedBall (f := (H.K ε y : X →ₗ[ℝ] X))
        (hK ε hε.1) ‖φ‖
    have hZ : IsCompact ((fun p : ℝ × X => H.G p.1 p.2) ''
        (Icc 0 T ×ˢ closure (H.K ε y '' closedBall 0 ‖φ‖))) :=
      (isCompact_Icc.prod hKc).image_of_continuousOn
        ((continuousOn_G_apply H).mono (prod_mono Icc_subset_Ici_self (subset_univ _)))
    have hC : IsCompact ((fun x : X => (T - ε) • x) '' closure (convexHull ℝ
        ((fun p : ℝ × X => H.G p.1 p.2) '' (Icc 0 T ×ˢ closure (H.K ε y '' closedBall 0 ‖φ‖))))) :=
      ((hZ.totallyBounded.convexHull.closure).isCompact_of_isClosed isClosed_closure).image
        (continuous_const_smul (T - ε))
    obtain ⟨t, htf, hcov⟩ := Metric.totallyBounded_iff.1 hC.totallyBounded (δ / 2) (half_pos hδ)
    refine ⟨t, htf, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    have hv1 : ‖v‖ ≤ 1 := by simpa using hv
    have hbf : ∀ s ∈ Icc (0 : ℝ) T, ‖extendPiece f s‖ ≤ ‖f‖ := fun s _ => norm_extendPiece_le f s
    have hbv : ∀ s ∈ Icc (0 : ℝ) T, ‖extendPiece v s‖ ≤ 1 :=
      fun s _ => (norm_extendPiece_le v s).trans hv1
    have hint := ((h1 X H (extendPiece f) (extendPiece v) 0 T ‖f‖ 1 hT0
      (continuous_extendPiece f).continuousOn (continuous_extendPiece v).continuousOn
      hbf hbv).1 T ⟨hT0, le_rfl⟩)
    have hmid : T - ε ∈ uIcc (0 : ℝ) T := mem_uIcc_of_le (by linarith [hε.2]) (by linarith [hε.1])
    have hA : IntervalIntegrable (fun s => H.K (T - s) (extendPiece f s) (extendPiece v s))
        volume 0 (T - ε) := hint.mono_set (uIcc_subset_uIcc left_mem_uIcc hmid)
    have hB : IntervalIntegrable (fun s => H.K (T - s) (extendPiece f s) (extendPiece v s))
        volume (T - ε) T := hint.mono_set (uIcc_subset_uIcc hmid right_mem_uIcc)
    have hsplit : ((pieceEnd T).comp (H.pieceBil T f)) v =
        (∫ s in (0 : ℝ)..(T - ε), H.K (T - s) (extendPiece f s) (extendPiece v s)) +
          ∫ s in (T - ε)..T, H.K (T - s) (extendPiece f s) (extendPiece v s) := by
      rw [hOp, intervalIntegral.integral_add_adjacent_intervals hA hB]
    have htail : ‖∫ s in (T - ε)..T, H.K (T - s) (extendPiece f s) (extendPiece v s)‖ < δ / 2 := by
      have h := (h1 X H (extendPiece f) (extendPiece v) (T - ε) T ‖f‖ 1 (by linarith [hε.1])
        (continuous_extendPiece f).continuousOn (continuous_extendPiece v).continuousOn
        (fun s _ => norm_extendPiece_le f s)
        (fun s _ => (norm_extendPiece_le v s).trans hv1)).2.1 T ⟨by linarith [hε.1], le_rfl⟩
        (by linarith [hε.1, hε.2])
      rw [sub_sub_cancel] at h
      exact h.trans_lt hεδ
    have hmem : ∀ s ∈ Ioc (0 : ℝ) (T - ε), H.K (T - s) (extendPiece f s) (extendPiece v s) ∈
        (fun p : ℝ × X => H.G p.1 p.2) '' (Icc 0 T ×ˢ closure (H.K ε y '' closedBall 0 ‖φ‖)) := by
      intro s hs
      refine ⟨(T - ε - s, H.K ε y (φ (projIcc 0 T hT0 s) • extendPiece v s)),
        ⟨⟨by linarith [hs.2], by linarith [hs.1, hε.1]⟩, subset_closure ⟨_, ?_, rfl⟩⟩, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul]
        calc ‖φ (projIcc 0 T hT0 s)‖ * ‖extendPiece v s‖ ≤ ‖φ‖ * 1 :=
              mul_le_mul (φ.norm_coe_le_norm _) ((norm_extendPiece_le v s).trans hv1)
                (norm_nonneg _) (norm_nonneg _)
          _ = ‖φ‖ := mul_one _
      · show H.G (T - ε - s) (H.K ε y (φ (projIcc 0 T hT0 s) • extendPiece v s)) = _
        rw [H.K_shift (T - ε - s) ε (by linarith [hs.2]) hε.1, hfe s,
          show T - ε - s + ε = T - s by ring]
        simp only [map_smul, smul_apply]
    have hpos : 0 < T - ε := by linarith [hε.2]
    have havg := (convex_convexHull ℝ ((fun p : ℝ × X => H.G p.1 p.2) ''
        (Icc 0 T ×ˢ closure (H.K ε y '' closedBall 0 ‖φ‖)))).set_average_mem_closure
      (μ := volume) (t := Ioc 0 (T - ε))
      (f := fun s => H.K (T - s) (extendPiece f s) (extendPiece v s))
      (by rw [Real.volume_Ioc]; simpa using hpos) (by simp [Real.volume_Ioc])
      ((ae_restrict_iff' measurableSet_Ioc).2
        (Eventually.of_forall fun s hs => subset_convexHull ℝ _ (hmem s hs))) hA.1
    have hI1 : (∫ s in (0 : ℝ)..(T - ε), H.K (T - s) (extendPiece f s) (extendPiece v s)) ∈
        (fun x : X => (T - ε) • x) '' closure (convexHull ℝ
          ((fun p : ℝ × X => H.G p.1 p.2) ''
            (Icc 0 T ×ˢ closure (H.K ε y '' closedBall 0 ‖φ‖)))) := by
      refine ⟨_, havg, ?_⟩
      show (T - ε) • _ = _
      rw [setAverage_eq, Real.volume_real_Ioc_of_le hpos.le, sub_zero,
        smul_inv_smul₀ hpos.ne', intervalIntegral.integral_of_le hpos.le]
    obtain ⟨c, hc, hdc⟩ : ∃ c ∈ t, (∫ s in (0 : ℝ)..(T - ε),
        H.K (T - s) (extendPiece f s) (extendPiece v s)) ∈ ball c (δ / 2) := by
      simpa only [mem_iUnion, exists_prop] using hcov hI1
    refine mem_iUnion₂.2 ⟨c, hc, ?_⟩
    rw [mem_ball, hsplit, dist_eq_norm]
    rw [mem_ball, dist_eq_norm] at hdc
    calc ‖(∫ s in (0 : ℝ)..(T - ε), H.K (T - s) (extendPiece f s) (extendPiece v s)) +
          (∫ s in (T - ε)..T, H.K (T - s) (extendPiece f s) (extendPiece v s)) - c‖
        = ‖((∫ s in (0 : ℝ)..(T - ε), H.K (T - s) (extendPiece f s) (extendPiece v s)) - c) +
          ∫ s in (T - ε)..T, H.K (T - s) (extendPiece f s) (extendPiece v s)‖ := by
          congr 1
          abel
      _ ≤ _ := norm_add_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add hdc htail
      _ = δ := add_halves δ
  refine ⟨closure (((pieceEnd T).comp (H.pieceBil T f)) '' closedBall 0 1),
    htb.closure.isCompact_of_isClosed isClosed_closure, ?_⟩
  exact Filter.mem_of_superset (closedBall_mem_nhds 0 one_pos)
    (fun v hv => subset_closure (mem_image_of_mem _ hv))

end Breakdown
