/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Torus.CompareStatements
public import NavierStokes.Unforced.Transfer.StatementsLocal
public import PDE.Analysis.Complex.Definitions

/-!
# Products of shift steps on the whole space and on the torus in closed form

A product of `j + 1` consecutive shift steps, a term of the Neumann series for `(1 - shift)⁻¹`, acts
on the end value of a piece: by a dilation and a heat operator on `ℝ³`, by a heat operator on the
torus. `Breakdown.Periodic.r3ChainFormula` and `Breakdown.Periodic.torusChainFormula` prove these
closed forms, `R3ChainFormula` and `TorusChainFormula`, from `PieceOperatorStatement`.
`NavierStokes.Unforced.Torus.CompareFinal` passes them to `Breakdown.Periodic.r3EntryFormula`,
`Breakdown.Periodic.torusEntryFormula` and the two seed formulas.

## Motivation

The comparison of the linearized problems on `ℝ³` and on the torus expands the inverse of
`1 - shift` in a Neumann series. What is the product of `j + 1` consecutive shift steps? This
module computes it on both sides, the propositions `Breakdown.Periodic.R3ChainFormula` and
`Breakdown.Periodic.TorusChainFormula`. It serves the comparison step of the torus chain
(question `unforced`).

## The idea

A shift step maps a piece `y` on one step to the free evolution on the next step that starts
from the rescaled end value of `y`, divided by the weight `θ`. On `ℝ³` this is
`s ↦ θ⁻¹ G(s) D(λ) y(L)`, with `λ = e^(-P/k)`, `L = 1 - λ`, `G` the heat semigroup and `D` the
dilation. On the torus the step from `n` to `n + 1` is `s ↦ (λ^(1/4)/θ) heat(μₙ₊₁ s) y(L)`
with `μₙ = T λⁿ`. The product of `j + 1` steps is computed by induction with the semigroup
law and, on `ℝ³`, the rule `D(μ) G(μ t) = G(t) D(μ)`. It is one dilation and one heat
operator applied to the end value: on `ℝ³`
`θ^(-(j+1)) D(λ^(j+1)) G(λ^(j+1) s + λ - λ^(j+1)) y(L)`, and on the torus
`(λ^(1/4)/θ)^(j+1) heat(μ_m (λ^(j+1) s + λ - λ^(j+1))) y(L)` for the steps from `m`.

## Main results

* **all** `Breakdown.Periodic.r3ChainFormula`: for every framework `F` on `Freq.X` with
  `F.G = Freq.heatX` and `F.D = Freq.dilX`, `P > 0` and `k > 0`, the product
  `shiftChain (r3Step F P k θ) m (m + j + 1)` applied to a piece `y` at the time `s` is the
  whole-space formula above. Hypothesis: `PieceOperatorStatement`.
* **all** `Breakdown.Periodic.torusChainFormula`: for `0 < T ≤ 1` and `0 < λ < 1` the product
  `shiftChain torusStep m (m + j + 1)` applied to `y` at `s` is the torus formula above.
  Hypothesis: `PieceOperatorStatement`.
* **all** `Breakdown.Periodic.CompareChain.Internal.r3Chain`,
  `Breakdown.Periodic.CompareChain.Internal.torusChain`: the same formulas, the first with the
  semigroup `F.G` and the dilation `F.D` of an arbitrary framework on `Freq.X`.
* **all** `Breakdown.Periodic.CompareChain.Internal.r3Step_apply`,
  `Breakdown.Periodic.CompareChain.Internal.torusStep_apply`: one step, evaluated.
* and 3 further lemmas.

## Relations

`Breakdown.Periodic.shiftChain`, `Breakdown.Periodic.r3Step`, `Breakdown.Periodic.torusStep`
and the two propositions are defined in `NavierStokes.Unforced.Torus.CompareStatements`. The
hypothesis is `Breakdown.pieceOperator`. `NavierStokes.Unforced.Torus.CompareFinal` passes the
two formulas to `Breakdown.Periodic.r3EntryFormula`, `Breakdown.Periodic.torusEntryFormula`,
`Breakdown.Periodic.r3SeedEntry` and `Breakdown.Periodic.torusSeedEntry`.

The module uses the shared lemmas `Breakdown.Periodic.compareChain_apply` of
`NavierStokes.Unforced.Torus.CompareStatements`.

## What stays open

Nothing: the formulas are identities, proved for all parameters as stated.
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown.Periodic

namespace CompareChain.Internal

theorem r3Step_apply (F : MildFramework Freq.X) (hP : PieceOperatorStatement) (P : ℝ) (k : ℕ)
    (θ : ℝ) (hL : 0 < MildFramework.stepLength P k) (n : ℕ)
    (z : Piece Freq.X (MildFramework.stepLength P k)) (s : Icc (0 : ℝ) (MildFramework.stepLength P k)) :
    r3Step F P k θ n z s =
      θ⁻¹ • F.G s (F.D (Real.exp (-(P / k))) (pieceEnd (MildFramework.stepLength P k) z)) := by
  have h := (hP Freq.X F.toHeatBilinear _ hL).2.2.1
  show θ⁻¹ • (F.stepFree P k (F.stepEnd P k z)) s = _
  exact congrArg (θ⁻¹ • ·) (h _ s)

theorem r3Chain (F : MildFramework Freq.X) (hP : PieceOperatorStatement) (P : ℝ) (k : ℕ) (θ : ℝ)
    (hPk : 0 < P) (hk : 0 < k) (y : Piece Freq.X (MildFramework.stepLength P k)) (m j : ℕ)
    (s : Icc (0 : ℝ) (MildFramework.stepLength P k)) :
      shiftChain (r3Step F P k θ) m (m + j + 1) y s =
        (θ⁻¹) ^ (j + 1) • F.D (Real.exp (-(P / k)) ^ (j + 1))
          (F.G (Real.exp (-(P / k)) ^ (j + 1) * s + Real.exp (-(P / k)) - Real.exp (-(P / k)) ^ (j + 1))
            (pieceEnd (MildFramework.stepLength P k) y)) := by
  have hl0 : 0 < Real.exp (-(P / k)) := Real.exp_pos _
  have hl1 : Real.exp (-(P / k)) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos hPk (Nat.cast_pos.mpr hk)))
  have hL : 0 < MildFramework.stepLength P k := by
    show 0 < 1 - Real.exp (-(P / k))
    linarith
  have h0 : ∀ t : Icc (0 : ℝ) (MildFramework.stepLength P k),
      (F.G t).comp (F.D (Real.exp (-(P / k)))) = (F.D (Real.exp (-(P / k)) ^ (0 + 1))).comp
        (F.G (Real.exp (-(P / k)) ^ (0 + 1) * t + Real.exp (-(P / k)) - Real.exp (-(P / k)) ^ (0 + 1))) := by
    intro t
    have e : Real.exp (-(P / k)) ^ (0 + 1) * t + Real.exp (-(P / k)) - Real.exp (-(P / k)) ^ (0 + 1) =
        Real.exp (-(P / k)) * t := by ring
    have e2 : Real.exp (-(P / k)) ^ (0 + 1) = Real.exp (-(P / k)) := pow_one _
    calc (F.G t).comp (F.D (Real.exp (-(P / k))))
        = (F.D (Real.exp (-(P / k)))).comp (F.G (Real.exp (-(P / k)) * t)) :=
          (F.D_G _ _ hl0 t.2.1).symm
      _ = (F.D (Real.exp (-(P / k)) ^ (0 + 1))).comp
          (F.G (Real.exp (-(P / k)) ^ (0 + 1) * t + Real.exp (-(P / k)) - Real.exp (-(P / k)) ^ (0 + 1))) :=
          congrArg₂ (fun a b => (F.D a).comp (F.G b)) e2.symm e.symm
  have hs : ∀ (i : ℕ) (t : Icc (0 : ℝ) (MildFramework.stepLength P k)),
      ((F.G t).comp (F.D (Real.exp (-(P / k))))).comp ((F.D (Real.exp (-(P / k)) ^ (i + 1))).comp
        (F.G (Real.exp (-(P / k)) ^ (i + 1) * MildFramework.stepLength P k + Real.exp (-(P / k)) -
          Real.exp (-(P / k)) ^ (i + 1)))) =
      (F.D (Real.exp (-(P / k)) ^ (i + 1 + 1))).comp (F.G (Real.exp (-(P / k)) ^ (i + 1 + 1) * t +
          Real.exp (-(P / k)) - Real.exp (-(P / k)) ^ (i + 1 + 1))) := by
    intro i t
    have ht : (0 : ℝ) ≤ (t : ℝ) := t.2.1
    have hpos : 0 < Real.exp (-(P / k)) ^ (i + 1) := pow_pos hl0 _
    have hpos2 : 0 < Real.exp (-(P / k)) ^ (i + 1 + 1) := pow_pos hl0 _
    have hle : Real.exp (-(P / k)) ^ (i + 1 + 1) ≤ Real.exp (-(P / k)) := by
      calc Real.exp (-(P / k)) ^ (i + 1 + 1) = Real.exp (-(P / k)) ^ (i + 1) * Real.exp (-(P / k)) :=
            pow_succ _ _
        _ ≤ 1 * Real.exp (-(P / k)) :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ hl0.le hl1.le) hl0.le
        _ = Real.exp (-(P / k)) := one_mul _
    have ea : Real.exp (-(P / k)) ^ (i + 1) * MildFramework.stepLength P k + Real.exp (-(P / k)) -
        Real.exp (-(P / k)) ^ (i + 1) = Real.exp (-(P / k)) - Real.exp (-(P / k)) ^ (i + 1 + 1) := by
      show Real.exp (-(P / k)) ^ (i + 1) * (1 - Real.exp (-(P / k))) + Real.exp (-(P / k)) -
        Real.exp (-(P / k)) ^ (i + 1) = Real.exp (-(P / k)) - Real.exp (-(P / k)) ^ (i + 1 + 1)
      ring
    have eb : Real.exp (-(P / k)) ^ (i + 1 + 1) * t +
        (Real.exp (-(P / k)) - Real.exp (-(P / k)) ^ (i + 1 + 1)) =
        Real.exp (-(P / k)) ^ (i + 1 + 1) * t + Real.exp (-(P / k)) -
        Real.exp (-(P / k)) ^ (i + 1 + 1) := by ring
    have ec : Real.exp (-(P / k)) * Real.exp (-(P / k)) ^ (i + 1) = Real.exp (-(P / k)) ^ (i + 1 + 1) :=
      (pow_succ' _ _).symm
    have hc : 0 ≤ Real.exp (-(P / k)) - Real.exp (-(P / k)) ^ (i + 1 + 1) := by linarith
    have hDm : (F.D (Real.exp (-(P / k)))).comp (F.D (Real.exp (-(P / k)) ^ (i + 1))) =
        F.D (Real.exp (-(P / k)) ^ (i + 1 + 1)) :=
      (F.D_mul _ _ hl0 hpos).symm.trans (congrArg F.D ec)
    apply ContinuousLinearMap.ext
    intro x
    calc F.G t (F.D (Real.exp (-(P / k))) (F.D (Real.exp (-(P / k)) ^ (i + 1))
          (F.G (Real.exp (-(P / k)) ^ (i + 1) * MildFramework.stepLength P k + Real.exp (-(P / k)) -
            Real.exp (-(P / k)) ^ (i + 1)) x)))
        = F.G t (F.D (Real.exp (-(P / k)) ^ (i + 1 + 1))
          (F.G (Real.exp (-(P / k)) - Real.exp (-(P / k)) ^ (i + 1 + 1)) x)) :=
          congrArg₂ (fun (M : Freq.X →L[ℝ] Freq.X) (a : ℝ) => F.G t (M (F.G a x))) hDm ea
      _ = F.D (Real.exp (-(P / k)) ^ (i + 1 + 1)) (F.G (Real.exp (-(P / k)) ^ (i + 1 + 1) * t)
          (F.G (Real.exp (-(P / k)) - Real.exp (-(P / k)) ^ (i + 1 + 1)) x)) :=
          (DFunLike.congr_fun (F.D_G _ _ hpos2 ht) _).symm
      _ = F.D (Real.exp (-(P / k)) ^ (i + 1 + 1)) (F.G (Real.exp (-(P / k)) ^ (i + 1 + 1) * t +
          (Real.exp (-(P / k)) - Real.exp (-(P / k)) ^ (i + 1 + 1))) x) :=
          congrArg (F.D (Real.exp (-(P / k)) ^ (i + 1 + 1)))
            (DFunLike.congr_fun (F.G_add _ _ (mul_nonneg hpos2.le ht) hc) x).symm
      _ = F.D (Real.exp (-(P / k)) ^ (i + 1 + 1)) (F.G (Real.exp (-(P / k)) ^ (i + 1 + 1) * t +
          Real.exp (-(P / k)) - Real.exp (-(P / k)) ^ (i + 1 + 1)) x) :=
          congrArg (fun a => F.D (Real.exp (-(P / k)) ^ (i + 1 + 1)) (F.G a x)) eb
  exact compareChain_apply hL.le (r3Step F P k θ) θ⁻¹
    (fun _ t => (F.G t).comp (F.D (Real.exp (-(P / k)))))
    (fun n z t => r3Step_apply F hP P k θ hL n z t) m
    (fun i t => (F.D (Real.exp (-(P / k)) ^ (i + 1))).comp
      (F.G (Real.exp (-(P / k)) ^ (i + 1) * t + Real.exp (-(P / k)) - Real.exp (-(P / k)) ^ (i + 1))))
    h0 hs y j s

theorem torusStep_apply (hK : KernelSharpBound) (hP : PieceOperatorStatement) (T lam θ : ℝ)
    (hT : 0 < T) (hT1 : T ≤ 1) (hl : 0 < lam) (hl1 : lam ≤ 1) (hL : 0 < 1 - lam) (n : ℕ)
    (z : Piece V (1 - lam)) (s : Icc (0 : ℝ) (1 - lam)) :
    torusStep hK T lam θ hT hT1 hl hl1 n z s =
      (lam ^ (1 / 4 : ℝ) / θ) • heat (stepScale T lam (n + 1) * s) (pieceEnd (1 - lam) z) := by
  have h := (hP V (stepFrame hK (stepScale T lam (n + 1)) (stepScale_pos hT hl (n + 1))
    (stepScale_le_one hT1 hl hl1 (n + 1))) _ hL).2.2.1
  show (lam ^ (1 / 4 : ℝ) / θ) • ((stepFrame hK (stepScale T lam (n + 1)) (stepScale_pos hT hl (n + 1))
    (stepScale_le_one hT1 hl hl1 (n + 1))).pieceFree (1 - lam) (pieceEnd (1 - lam) z)) s = _
  exact congrArg ((lam ^ (1 / 4 : ℝ) / θ) • ·) (h _ s)

theorem torusChain (hK : KernelSharpBound) (hP : PieceOperatorStatement) (T lam θ : ℝ)
    (hT : 0 < T) (hT1 : T ≤ 1) (hl : 0 < lam) (hl1 : lam ≤ 1) (hlt : lam < 1)
    (y : Piece V (1 - lam)) (m j : ℕ) (s : Icc (0 : ℝ) (1 - lam)) :
      shiftChain (torusStep hK T lam θ hT hT1 hl hl1) m (m + j + 1) y s =
        (lam ^ (1 / 4 : ℝ) / θ) ^ (j + 1) •
          heat (stepScale T lam m * (lam ^ (j + 1) * s + lam - lam ^ (j + 1))) (pieceEnd (1 - lam) y) := by
  have hL : 0 < 1 - lam := by linarith
  have hm : 0 < stepScale T lam m := stepScale_pos hT hl m
  have key := compareChain_apply hL.le (torusStep hK T lam θ hT hT1 hl hl1) (lam ^ (1 / 4 : ℝ) / θ)
    (fun n t => heat (stepScale T lam (n + 1) * t))
    (fun n z t => torusStep_apply hK hP T lam θ hT hT1 hl hl1 hL n z t) m
    (fun i t => heat (stepScale T lam m * (lam ^ (i + 1) * t + lam - lam ^ (i + 1))))
    (fun t => by
      show heat (stepScale T lam (m + 1) * t) =
        heat (stepScale T lam m * (lam ^ (0 + 1) * t + lam - lam ^ (0 + 1)))
      congr 1
      simp only [stepScale]
      ring)
    (fun i t => by
      have ht : (0 : ℝ) ≤ (t : ℝ) := t.2.1
      have hle : lam ^ (i + 1 + 1) ≤ lam := by
        calc lam ^ (i + 1 + 1) = lam ^ (i + 1) * lam := pow_succ _ _
          _ ≤ 1 * lam := mul_le_mul_of_nonneg_right (pow_le_one₀ hl.le hl1) hl.le
          _ = lam := one_mul _
      have ea : stepScale T lam m * (lam ^ (i + 1) * (1 - lam) + lam - lam ^ (i + 1)) =
          stepScale T lam m * (lam - lam ^ (i + 1 + 1)) := by ring
      have eb : stepScale T lam m * (lam ^ (i + 1 + 1) * t + lam - lam ^ (i + 1 + 1)) =
          stepScale T lam (m + i + 1 + 1) * t + stepScale T lam m * (lam - lam ^ (i + 1 + 1)) := by
        simp only [stepScale]
        ring
      show (heat (stepScale T lam (m + i + 1 + 1) * t)).comp
          (heat (stepScale T lam m * (lam ^ (i + 1) * (1 - lam) + lam - lam ^ (i + 1)))) =
        heat (stepScale T lam m * (lam ^ (i + 1 + 1) * t + lam - lam ^ (i + 1 + 1)))
      rw [ea, eb, heat_add _ _ (mul_nonneg (stepScale_pos hT hl _).le ht)
        (mul_nonneg hm.le (by linarith))])
    y j s
  exact key

end CompareChain.Internal

/-- If `PieceOperatorStatement` holds, a product of `j + 1` consecutive shift steps on `ℝ³` has a
closed form (`R3ChainFormula`). For a framework `F` on `Freq.X` with `F.G = Freq.heatX` and
`F.D = Freq.dilX`, `P > 0`, `k > 0` and `λ = e^(-P/k)`, `shiftChain (r3Step F P k θ) m (m + j + 1) y
s = (θ⁻¹)^(j+1) • Freq.dilX (λ^(j+1)) (Freq.heatX (λ^(j+1) * s + λ - λ^(j+1)) (pieceEnd L y))`,
where `L = MildFramework.stepLength P k`. `PieceOperatorStatement` gives the formulas and the norm
bounds of the piece operators `H.pieceBil T` and `H.pieceFree T` of a frame `H`. -/
theorem r3ChainFormula (hP : PieceOperatorStatement) : R3ChainFormula := by
  intro F hG hD P k θ hPk hk y m j s
  rw [← hG, ← hD]
  exact CompareChain.Internal.r3Chain F hP P k θ hPk hk y m j s

/-- If `PieceOperatorStatement` holds, a product of `j + 1` consecutive shift steps on the torus has
a closed form (`TorusChainFormula`). For `0 < T ≤ 1`, `0 < lam < 1` and a proof `hK` of
`KernelSharpBound`, `shiftChain (torusStep hK T lam θ hT hT1 hl hl1) m (m + j + 1) y s =
(lam^(1/4)/θ)^(j+1) • heat (stepScale T lam m * (lam^(j+1) * s + lam - lam^(j+1))) (pieceEnd (1 -
lam) y)`. Here `y` is a piece on `[0, 1 - lam]`, `s` is in `[0, 1 - lam]` and
`stepScale T lam m = T * lam ^ m`. -/
theorem torusChainFormula (hP : PieceOperatorStatement) : TorusChainFormula := by
  intro hK T lam θ hT hT1 hl hl1 hlt y m j s
  exact CompareChain.Internal.torusChain hK hP T lam θ hT hT1 hl hl1 hlt y m j s

end Breakdown.Periodic
