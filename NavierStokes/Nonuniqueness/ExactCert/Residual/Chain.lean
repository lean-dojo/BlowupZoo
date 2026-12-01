/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Residual.FactorTables
public import NavierStokes.Nonuniqueness.ExactCert.Residual.RowCheck
public import NavierStokes.Nonuniqueness.Profile.ResidualChain

/-!
# The residual energy from the row checks, for every number of modes and nodes

## Motivation

The residual energy of a candidate is an integral in the two compactified variables `β` and
`θ`. Level 8 bounds it for 150 angular modes from finite checks that the kernel runs, one
for each node `β_j`. Which checks bound the energy of a candidate with `M` radial and `L`
angular modes, on a rule with `N` panels in `β` and `P` panels in `θ`?

## The idea

The integrand is a trigonometric polynomial, so the energy is a finite sum over the nodes of the
exact rule, for `4M + 10 < 2N` and `4L + 10 ≤ P` (level 8's
`compactifiedResidualEnergy_le_of_approx`). At a node the residual is a polynomial in 30
variables: the sines and cosines of the two angles and the 26 factors.

The program computes these variables from stored tables. The stored sines and cosines are within
`2^-62` of the exact ones. Each factor of the program is within `ν ε + νΔ + τ` of the factor of
the candidate, where `ν` bounds the `ℓ¹` norm of the factor table of the stored arrays,
`ε = 2 · 2^-62 + 2^-124` is the replacement error of the stored modes, `νΔ` bounds the factor
tables of arrays within the rounding of the data, and `τ` bounds the error `T.rowErr` of the
packed rows (`ThetaTables.Sound.abs_exactNodeVars_sub_chainNodeVars_le`). The coefficients of
the candidate are within `2^-120` of the stored rows, and the stored polar rows are within
`(M + 3) / 2^120` of the polar overwrite of the radial coefficients, by the stencil test.

With a perturbation bound `968 δ` of the node formulas at these errors, passing row checks at
all `β` nodes and a bound `S` of the trapezoid sum of the row bounds, the energy is at most `E`
(`ThetaTables.Sound.compactifiedResidualEnergy_le_of_rowChecks`).

## Main results

All for every `M < 2^14` with `(M + 1) (2M + 1)^2 2^63 < 2^98`, every `L`, every `N` with
`4M + 10 < 2N`, every `P` with `4L + 10 ≤ P` and sound tables `T` (scope: all), at the scale 22
of the node formula.

* `chainErrOf`, `chainBoundOf`: the errors and the bounds of the 30 node variables.
* `ThetaTables.chainNodeVars`: the node variables of the program.
* `compactifiedResidualEnergy_le_of_ruleNodeBounds`: the energy from bounds at the nodes.
* `ThetaTables.Sound.abs_exactNodeVars_sub_chainNodeVars_le`: the node variables of the program
  against those of the candidate.
* `ThetaTables.Sound.compactifiedResidualEnergy_le_of_rowChecks`: the energy from row checks.

## Relations

These are the general forms of level 8's `chainErr`, `chainBound`, `chainNodeVars`,
`compactifiedResidualEnergy_le_of_nodeBounds`, `abs_exactNodeVars_sub_chainNodeVars_le` and
`compactifiedResidualEnergy_le_of_residualRowChecks` (`Profile/ResidualAssembly.lean`,
`Profile/ResidualChain.lean`), which are the case `L = 150`, `P = 612` with level 8's tables and
the row error `2^-156`. The rule is `CandidateCoefficients.compactifiedResidualEnergy_le_of_approx`
and the node formula is `eval_residualTrig_eq_residualFormula`, both for every `L`. The final
inequality of a certificate is level 8's `residualEnergy_final_le`.

## What stays open

The node formula is generated for the scale 22, so the statements are for candidates at that
scale only. Level 8's theorem is not derived from this one.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.Residual

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset NavierStokes.SpectralProfile
open NavierStokes.SpectralProfile.CompactifiedTrig CAS.Analysis

variable {M L P : ℕ}

/-- The errors of the node variables: `2^-62` for the sines and cosines of the nodes, and
`ν ε + νΔ + τ` for the factor `v - 4`, with `ε = 2 · 2^-62 + 2^-124` and the row error `τ`. -/
noncomputable def chainErrOf (τ : ℝ) (ν νΔ : ℕ → ℝ) (v : ℕ) : ℝ :=
  if v < 4 then 1 / 2 ^ 62 else ν (v - 4) * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ (v - 4) + τ

/-- The bounds of the node variables of the program. -/
noncomputable def chainBoundOf (τ : ℝ) (ν νΔ : ℕ → ℝ) (v : ℕ) : ℝ :=
  if v < 4 then 1 + 1 / 2 ^ 62 else ν (v - 4) + νΔ (v - 4) + chainErrOf τ ν νΔ v

/-- Nonnegative `τ`, `ν` and `νΔ` give nonnegative errors of the node variables. -/
theorem chainErrOf_nonneg {τ : ℝ} {ν νΔ : ℕ → ℝ} (hτ : 0 ≤ τ) (hν : ∀ t, 0 ≤ ν t)
    (hΔ : ∀ t, 0 ≤ νΔ t) (v : ℕ) : 0 ≤ chainErrOf τ ν νΔ v := by
  unfold chainErrOf
  split_ifs
  · positivity
  · have := hν (v - 4)
    have := hΔ (v - 4)
    positivity

/-- Nonnegative `τ`, `ν` and `νΔ` give nonnegative bounds of the node variables. -/
theorem chainBoundOf_nonneg {τ : ℝ} {ν νΔ : ℕ → ℝ} (hτ : 0 ≤ τ) (hν : ∀ t, 0 ≤ ν t)
    (hΔ : ∀ t, 0 ≤ νΔ t) (v : ℕ) : 0 ≤ chainBoundOf τ ν νΔ v := by
  unfold chainBoundOf
  split_ifs
  · positivity
  · have := hν (v - 4)
    have := hΔ (v - 4)
    have := chainErrOf_nonneg hτ hν hΔ v
    positivity

/-- The node variables of the program at the `β` node `j`, for the tables `T`: the words of
`sin β_j`, `cos β_j` from the literal `lit` of mesh `N`, the words of `sin θ_n`, `cos θ_n` from
the literal of `T`, and the 26 factor rows. -/
def ThetaTables.chainNodeVars (T : ThetaTables L P) (N M lit : ℕ)
    (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) : ℕ → ℕ → ℕ × ℕ :=
  residualNodeVars 352 (betaWord N lit 1 1 j) (betaWord N lit 0 1 j) (betaWord P T.lit 1 1)
    (betaWord P T.lit 0 1) (T.programRow N M lit radRow polRow swRow prRow j)

/-- **The residual energy from node bounds**, for every `M`, `L`, `N` and `P` with
`4M + 10 < 2N` and `4L + 10 ≤ P`. Node variables `x j n` whose scaled values are bounded by `X`
and within `e` of the exact node variables, a polynomial perturbation bound `968 δ`,
sine-weighted row sums at most `bound j`, and the final inequality give the bound `E` on the
compactified residual energy of a candidate at scale 22. -/
theorem compactifiedResidualEnergy_le_of_ruleNodeBounds (B : CandidateCoefficients M L)
    (hs : B.scale = 22) {N : ℕ} (hN : 4 * M + 10 < 2 * N) (hP : 0 < P) (hLP : 4 * L + 10 ≤ P)
    (x : ℕ → ℕ → ℕ → ℕ × ℕ) (X e : ℕ → ℝ)
    (hX : ∀ j : ℕ, j ≤ N → ∀ n : ℕ, n ≤ P → ∀ v < 30, |scaledNodeVars (x j n) v| ≤ X v)
    (he : ∀ j : ℕ, j ≤ N → ∀ n : ℕ, n ≤ P → ∀ v < 30, |exactNodeVars B ((j : ℝ) * Real.pi /
      (2 * N)) ((n : ℝ) * Real.pi / (2 * P)) v - scaledNodeVars (x j n) v| ≤ e v)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ c, pairPolyErr (residualMonomials c) X e ≤ 968 * δ)
    (bound : ℕ → ℝ) (hrow : ∀ j ≤ N, ∑ n : Fin (P + 1), quarterSinWeight P n *
      residualNodeSquares (x j n) ≤ bound j)
    {Q E : ℝ} (hQ : ∑ j : Fin (N + 1), quarterTrapezoidWeight N j * bound j ≤ Q)
    (hfinal : 4 * Real.pi * (√Q + δ * √(3 * (Real.pi / 2))) ^ 2 ≤ E) :
    B.compactifiedResidualEnergy ≤ ENNReal.ofReal E := by
  have hN0 : 0 < N := by omega
  refine B.compactifiedResidualEnergy_le_of_approx (by rw [hs]; norm_num) hN hP hLP
    (fun c j n ↦ residualFormula c (1 / 22) (1 / 484) (scaledNodeVars (x j n))) hδ0 ?_ ?_ hfinal
  · intro c j n
    rw [eval_residualTrig_eq_residualFormula B hs]
    have h := abs_pairPolyValue_sub_le_of_lt (residualMonomials c)
      (exactNodeVars B (((j : ℕ) : ℝ) * Real.pi / (2 * N)) (((n : ℕ) : ℝ) * Real.pi / (2 * P)))
      (scaledNodeVars (x j n)) X e (residualMonomials_vars_lt c)
      (hX j (Nat.lt_succ_iff.mp j.isLt) n (Nat.lt_succ_iff.mp n.isLt))
      (he j (Nat.lt_succ_iff.mp j.isLt) n (Nat.lt_succ_iff.mp n.isLt))
    rw [pairPolyValue_residualMonomials, pairPolyValue_residualMonomials, ← mul_sub, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 968)] at h
    have := (hδ c)
    nlinarith [abs_nonneg (residualFormula c (1 / 22) (1 / 484)
      (exactNodeVars B (((j : ℕ) : ℝ) * Real.pi / (2 * N)) (((n : ℕ) : ℝ) * Real.pi / (2 * P))) -
        residualFormula c (1 / 22) (1 / 484) (scaledNodeVars (x j n)))]
  · refine le_trans ?_ hQ
    refine sum_le_sum fun j _ ↦ ?_
    calc ∑ n : Fin (P + 1), quarterTrapezoidWeight N j * quarterSinWeight P n *
          ∑ c, residualFormula c (1 / 22) (1 / 484) (scaledNodeVars (x j n)) ^ 2
        = quarterTrapezoidWeight N j * ∑ n : Fin (P + 1), quarterSinWeight P n *
            residualNodeSquares (x j n) := by
          rw [mul_sum]
          exact sum_congr rfl fun n _ ↦ by rw [residualNodeSquares_eq]; ring
      _ ≤ quarterTrapezoidWeight N j * bound j :=
          mul_le_mul_of_nonneg_left (hrow j (Nat.lt_succ_iff.mp j.isLt))
            (quarterTrapezoidWeight_pos hN0 _).le

/-- The stored polar rows are within half a grid step of the overwrite of the radial rows, for
rows of `L` slots that pass the stencil test. -/
theorem abs_polarOverwrite_dataArray_sub_le {radRow polRow : ℕ → ℕ}
    (hstencil : ∀ m : Fin (M + 1), polarStencilCheck 224 224 M L radRow polRow m = true)
    (m : Fin (M + 1)) (l : Fin L) :
    |(((polarOverwrite (dataArray L M radRow) - dataArray L (M + 1) polRow) m l : ℚ) : ℝ)| ≤
      1 / 2 ^ 121 := by
  set a : Fin M → Fin L → ℝ := fun m l ↦ (signedSlot 224 l (radRow m) : ℝ) / 2 ^ 120
  have h := abs_polarOverwrite_sub_le_of_polarStencilCheck (p := 120) a (fun _ _ ↦ rfl) m
    (hstencil m) l
  have hc : ((polarOverwrite (dataArray L M radRow) m l : ℚ) : ℝ) = polarOverwrite a m l := by
    have := map_polarOverwrite (Rat.castHom ℝ) (dataArray L M radRow) m l
    simp only [Rat.coe_castHom] at this
    rw [this]
    congr 1
    funext m' l'
    exact cast_dataArray m' l'
  rw [Pi.sub_apply, Pi.sub_apply, Rat.cast_sub, hc, cast_dataArray]
  exact h

/-- The overwrite of a radial array with `L` angular modes within `η` of zero is within
`(2M + 4) η / 12` of zero. -/
theorem abs_polarOverwrite_le_of_abs_le {Δ : Fin M → Fin L → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hΔ : ∀ m l, |Δ m l| ≤ η) (m : Fin (M + 1)) (l : Fin L) :
    |polarOverwrite Δ m l| ≤ (2 * M + 4) * η / 12 := by
  have hx : ∀ i, |radialExtend (fun k ↦ Δ k l) i| ≤ η := by
    intro i
    unfold radialExtend
    split_ifs
    · exact hΔ _ _
    · simpa using hη
  have hm : ((m : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.lt_succ_iff.mp m.isLt
  have hm0 : (0 : ℝ) ≤ (m : ℕ) := by positivity
  have hl : (0 : ℝ) ≤ (l : ℕ) := by positivity
  set μ : ℝ := 2 * ((2 * ((l : ℕ) : ℝ) + 2) * (2 * ((l : ℕ) : ℝ) + 3))
  have hμ : 12 ≤ μ := by simp only [μ]; nlinarith
  rw [polarOverwrite_eq, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < μ),
    div_le_div_iff₀ (by positivity) (by norm_num)]
  have h1 := hx m
  have h2 := hx (m - 1)
  have h3 := hx (m + 1)
  have hnum : |3 * radialExtend (fun k ↦ Δ k l) m + (m : ℝ) * radialExtend (fun k ↦ Δ k l)
      (m - 1) - ((m : ℝ) + 1) * radialExtend (fun k ↦ Δ k l) (m + 1)| ≤ (2 * M + 4) * η := by
    calc _ ≤ |3 * radialExtend (fun k ↦ Δ k l) m| + |(m : ℝ) * radialExtend (fun k ↦ Δ k l)
          (m - 1)| + |((m : ℝ) + 1) * radialExtend (fun k ↦ Δ k l) (m + 1)| :=
          (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
      _ ≤ 3 * η + (m : ℝ) * η + ((m : ℝ) + 1) * η := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
            abs_of_nonneg hm0, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
          gcongr
      _ ≤ (2 * M + 4) * η := by nlinarith
  nlinarith [abs_nonneg (3 * radialExtend (fun k ↦ Δ k l) m + (m : ℝ) *
    radialExtend (fun k ↦ Δ k l) (m - 1) - ((m : ℝ) + 1) * radialExtend (fun k ↦ Δ k l) (m + 1))]

/-- The stored polar rows are within `(M + 3) / 2^120` of the overwrite of radial coefficients
within `2^-120` of the radial rows, for rows of `L` slots that pass the stencil test. -/
theorem abs_polarOverwrite_sub_dataArray_le {aR : Fin M → Fin L → ℚ} {radRow polRow : ℕ → ℕ}
    (hRr : ∀ m l, |(aR m l : ℝ) - (dataArray L M radRow m l : ℝ)| ≤ 1 / 2 ^ 120)
    (hstencil : ∀ m : Fin (M + 1), polarStencilCheck 224 224 M L radRow polRow m = true)
    (m : Fin (M + 1)) (l : Fin L) :
    |(((polarOverwrite aR - dataArray L (M + 1) polRow) m l : ℚ) : ℝ)| ≤ (M + 3) / 2 ^ 120 := by
  have h1 := abs_polarOverwrite_dataArray_sub_le hstencil m l
  have h2 := abs_polarOverwrite_le_of_abs_le
    (Δ := fun m l ↦ (aR m l : ℝ) - (dataArray L M radRow m l : ℝ)) (by positivity) hRr m l
  have hcast : ∀ a : Fin M → Fin L → ℚ, ((polarOverwrite a m l : ℚ) : ℝ) =
      polarOverwrite (fun m l ↦ (a m l : ℝ)) m l := by
    intro a
    have := map_polarOverwrite (Rat.castHom ℝ) a m l
    simpa only [Rat.coe_castHom] using this
  have hlin : ((polarOverwrite aR m l : ℚ) : ℝ) -
      ((polarOverwrite (dataArray L M radRow) m l : ℚ) : ℝ) =
        polarOverwrite (fun m l ↦ (aR m l : ℝ) - (dataArray L M radRow m l : ℝ)) m l := by
    rw [hcast, hcast, polarOverwrite_eq, polarOverwrite_eq, polarOverwrite_eq, radialExtend_sub,
      radialExtend_sub, radialExtend_sub]
    ring
  have h1' : |(((polarOverwrite (dataArray L M radRow) - dataArray L (M + 1) polRow) m l : ℚ) :
      ℝ)| ≤ 1 / 2 ^ 121 := h1
  rw [Pi.sub_apply, Pi.sub_apply, Rat.cast_sub] at h1' ⊢
  rw [← hlin] at h2
  have hM : (0 : ℝ) ≤ M := by positivity
  calc _ = |(((polarOverwrite aR m l : ℚ) : ℝ) -
        ((polarOverwrite (dataArray L M radRow) m l : ℚ) : ℝ)) +
          (((polarOverwrite (dataArray L M radRow) m l : ℚ) : ℝ) -
            ((dataArray L (M + 1) polRow m l : ℚ) : ℝ))| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ (2 * M + 4) * (1 / 2 ^ 120) / 12 + 1 / 2 ^ 121 := add_le_add h2 h1'
    _ = ((2 * M + 4) / 12 + 1 / 2) / 2 ^ 120 := by ring
    _ ≤ (M + 3) / 2 ^ 120 :=
        div_le_div_of_nonneg_right (by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)])
          (by positivity)

variable {T : ThetaTables L P}

/-- **The node variables of the program against those of the candidate.** For sound tables with
`L` modes and `P` panels, the node variables of the program at `(j, n)` with `n ≤ P` are within
`chainErrOf τ ν νΔ` of the exact node variables of the candidate and bounded by
`chainBoundOf τ ν νΔ`, where `τ` bounds the row error of the tables. -/
theorem ThetaTables.Sound.abs_exactNodeVars_sub_chainNodeVars_le (hT : T.Sound)
    (B : CandidateCoefficients M L) {N lit : ℕ}
    (hN : 0 < N) {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k) (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98) {radRow polRow swRow prRow : ℕ → ℕ}
    (hrad : PackedData L M radRow) (hpol : PackedData L (M + 1) polRow)
    (hsw : PackedData L M swRow) (hpr : PackedData L M prRow) {aR aS aP : Fin M → Fin L → ℚ}
    (hR : B.radial = fun m l ↦ (aR m l : ℝ)) (hS : B.swirl = fun m l ↦ (aS m l : ℝ))
    (hP : B.pressure = fun m l ↦ (aP m l : ℝ))
    (hRr : ∀ m l, |(aR m l : ℝ) - (dataArray L M radRow m l : ℝ)| ≤ 1 / 2 ^ 120)
    (hSr : ∀ m l, |(aS m l : ℝ) - (dataArray L M swRow m l : ℝ)| ≤ 1 / 2 ^ 120)
    (hPr : ∀ m l, |(aP m l : ℝ) - (dataArray L M prRow m l : ℝ)| ≤ 1 / 2 ^ 120)
    (hstencil : ∀ m : Fin (M + 1), polarStencilCheck 224 224 M L radRow polRow m = true)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (ν νΔ : ℕ → ℝ)
    (hν : ∀ t < 26, (factorTable (dataArray L M radRow) (dataArray L (M + 1) polRow)
      (dataArray L M swRow) (dataArray L M prRow) t).2.2.l1Norm ≤ ν t)
    (hΔ : ∀ t < 26, ∀ (ΔR ΔS ΔA : Fin M → Fin L → ℚ) (ΔP : Fin (M + 1) → Fin L → ℚ),
      (∀ m l, |(ΔR m l : ℝ)| ≤ 1 / 2 ^ 120) → (∀ m l, |(ΔP m l : ℝ)| ≤ (M + 3) / 2 ^ 120) →
      (∀ m l, |(ΔS m l : ℝ)| ≤ 1 / 2 ^ 120) → (∀ m l, |(ΔA m l : ℝ)| ≤ 1 / 2 ^ 120) →
      (factorTable ΔR ΔP ΔS ΔA t).2.2.l1Norm ≤ νΔ t)
    (j : ℕ) {n : ℕ} (hn : n < P + 1) {v : ℕ} (hv : v < 30) :
    |exactNodeVars B ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * P)) v -
        scaledNodeVars (T.chainNodeVars N M lit radRow polRow swRow prRow j n) v| ≤
      chainErrOf τ ν νΔ v ∧
    |scaledNodeVars (T.chainNodeVars N M lit radRow polRow swRow prRow j n) v| ≤
      chainBoundOf τ ν νΔ v := by
  set β : ℝ := (j : ℝ) * Real.pi / (2 * N)
  set θ : ℝ := (n : ℝ) * Real.pi / (2 * P)
  have hA := abs_betaModesOf_sub_le hN hlit hwords j
  have hB := hT.abs_modes_sub_le n
  have pack : ∀ {e a ε K : ℝ}, |e - a| ≤ ε → |e| ≤ K → |e - a| ≤ ε ∧ |a| ≤ K + ε := by
    intro e a ε K h1 h2
    refine ⟨h1, ?_⟩
    have := abs_sub_abs_le_abs_sub a e
    rw [abs_sub_comm] at h1
    linarith
  by_cases hv4 : v < 4
  · have hb : chainBoundOf τ ν νΔ v = 1 + chainErrOf τ ν νΔ v := by
      simp [chainBoundOf, chainErrOf, hv4]
    have he : chainErrOf τ ν νΔ v = 1 / 2 ^ 62 := by simp [chainErrOf, hv4]
    rw [hb, he]
    interval_cases v
    · have e0 : scaledNodeVars (T.chainNodeVars N M lit radRow polRow swRow prRow j n) 0 =
          betaModesOf N lit j 1 1 := by
        simp [scaledNodeVars, ThetaTables.chainNodeVars, residualNodeVars, pairValue,
          betaModesOf]
        norm_num
      have h := hA 1 1
      simp only [Nat.cast_one, one_mul, trigMode_one] at h
      rw [e0]
      change |Real.sin β - _| ≤ _ ∧ _
      exact pack (by rw [abs_sub_comm]; exact h) (Real.abs_sin_le_one β)
    · have e0 : scaledNodeVars (T.chainNodeVars N M lit radRow polRow swRow prRow j n) 1 =
          betaModesOf N lit j 0 1 := by
        simp [scaledNodeVars, ThetaTables.chainNodeVars, residualNodeVars, pairValue,
          betaModesOf]
        norm_num
      have h := hA 0 1
      simp only [Nat.cast_one, one_mul, trigMode_zero] at h
      rw [e0]
      change |Real.cos β - _| ≤ _ ∧ _
      exact pack (by rw [abs_sub_comm]; exact h) (Real.abs_cos_le_one β)
    · have e0 : scaledNodeVars (T.chainNodeVars N M lit radRow polRow swRow prRow j n) 2 =
          betaModesOf P T.lit n 1 1 := by
        simp [scaledNodeVars, ThetaTables.chainNodeVars, residualNodeVars, pairValue,
          betaModesOf]
        norm_num
      have h := hB 1 1
      simp only [Nat.cast_one, one_mul, trigMode_one] at h
      rw [e0]
      change |Real.sin θ - _| ≤ _ ∧ _
      exact pack (by rw [abs_sub_comm]; exact h) (Real.abs_sin_le_one θ)
    · have e0 : scaledNodeVars (T.chainNodeVars N M lit radRow polRow swRow prRow j n) 3 =
          betaModesOf P T.lit n 0 1 := by
        simp [scaledNodeVars, ThetaTables.chainNodeVars, residualNodeVars, pairValue,
          betaModesOf]
        norm_num
      have h := hB 0 1
      simp only [Nat.cast_one, one_mul, trigMode_zero] at h
      rw [e0]
      change |Real.cos θ - _| ≤ _ ∧ _
      exact pack (by rw [abs_sub_comm]; exact h) (Real.abs_cos_le_one θ)
  · obtain ⟨t, rfl⟩ : ∃ t, v = t + 4 := ⟨v - 4, by omega⟩
    have ht : t < 26 := by omega
    have he : chainErrOf τ ν νΔ (t + 4) =
        ν t * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ t + τ := by
      simp [chainErrOf]
    have hb : chainBoundOf τ ν νΔ (t + 4) = ν t + νΔ t + chainErrOf τ ν νΔ (t + 4) := by
      simp [chainBoundOf]
    rw [hb]
    have hx : scaledNodeVars (T.chainNodeVars N M lit radRow polRow swRow prRow j n) (t + 4) =
        (signedSlot 352 n (T.programRow N M lit radRow polRow swRow prRow j t) : ℝ) /
          2 ^ 244 := by
      simp [scaledNodeVars, ThetaTables.chainNodeVars, residualNodeVars_add_four, pairValue,
        signedSlot]
    rw [hx, exactNodeVars_eq_factorTable B hR hS hP β θ ht]
    set rR := dataArray L M radRow
    set rP := dataArray L (M + 1) polRow
    set rS := dataArray L M swRow
    set rA := dataArray L M prRow
    set F := factorTable rR rP rS rA t
    have e1 := abs_eval_factorTable_add_sub_le rR (aR - rR) rP (polarOverwrite aR - rP) rS
      (aS - rS) rA (aP - rA) β θ ht
    rw [show rR + (aR - rR) = aR by abel, show rP + (polarOverwrite aR - rP) = polarOverwrite aR by
      abel, show rS + (aS - rS) = aS by abel, show rA + (aP - rA) = aP by abel] at e1
    replace e1 := e1.trans (hΔ t ht _ _ _ _ (fun m l ↦ by simpa using hRr m l)
      (fun m l ↦ abs_polarOverwrite_sub_dataArray_le hRr hstencil m l)
      (fun m l ↦ by simpa using hSr m l) (fun m l ↦ by simpa using hPr m l))
    have hnorm := hν t ht
    have e2 := (abs_eval_sub_approxEval_le F.2.2 β θ (betaModesOf N lit j)
      (betaModesOf P T.lit n) (fun i k ↦ hA i k) (fun i k ↦ hB i k)).trans
        (show F.2.2.l1Norm * (1 / 2 ^ 62 + 1 / 2 ^ 62 + 1 / 2 ^ 62 * (1 / 2 ^ 62)) ≤
          ν t * (2 / 2 ^ 62 + 1 / 2 ^ 124) by
            rw [show (1 : ℝ) / 2 ^ 62 + 1 / 2 ^ 62 + 1 / 2 ^ 62 * (1 / 2 ^ 62) =
              2 / 2 ^ 62 + 1 / 2 ^ 124 by norm_num]
            exact mul_le_mul_of_nonneg_right hnorm (by positivity))
    have e3 := (hT.abs_approxEval_factorTable_sub_le (N := N) (lit := lit) hM hRb hrad hpol
      hsw hpr j hn ht).trans hτ
    have e4 := (abs_eval_le_l1Norm F.2.2 β θ).trans hnorm
    rw [he]
    set E := (factorTable aR (polarOverwrite aR) aS aP t).2.2.eval β θ
    set r := (signedSlot 352 n (T.programRow N M lit radRow polRow swRow prRow j t) : ℝ) /
      2 ^ 244
    have h5 : |E - r| ≤ νΔ t + ν t * (2 / 2 ^ 62 + 1 / 2 ^ 124) + τ := by
      calc |E - r| = |(E - F.2.2.eval β θ) + (F.2.2.eval β θ - F.2.2.approxEval
            (betaModesOf N lit j) (betaModesOf P T.lit n)) +
            (F.2.2.approxEval (betaModesOf N lit j) (betaModesOf P T.lit n) -
              r)| := by ring_nf
        _ ≤ |E - F.2.2.eval β θ| + |F.2.2.eval β θ - F.2.2.approxEval (betaModesOf N lit j)
              (betaModesOf P T.lit n)| +
            |F.2.2.approxEval (betaModesOf N lit j) (betaModesOf P T.lit n) -
              r| := abs_add_three _ _ _
        _ ≤ _ := by linarith
    have h6 : |E| ≤ ν t + νΔ t := by
      have := abs_sub_abs_le_abs_sub E (F.2.2.eval β θ)
      linarith
    exact pack (by linarith) h6

/-- **The residual energy from the row checks**, for every `M`, `L`, `N` and `P` with
`4M + 10 < 2N` and `4L + 10 ≤ P` and sound tables. For a candidate at scale 22 with rational
radial, swirl and pressure coefficients within `2^-120` of the packed data rows, whose stored
polar rows pass the stencil test against the radial rows, with `ℓ¹` bounds `ν` of the factor
tables of the rows and `νΔ` of the factor tables of the changes, a bound `τ` of the row error,
a perturbation bound `968 δ`, passing row checks with bounds `bound j` at all `β` nodes `j ≤ N`
and a bound `S` on their trapezoid sum, the compactified residual energy is at most `E`. -/
theorem ThetaTables.Sound.compactifiedResidualEnergy_le_of_rowChecks (hT : T.Sound)
    (B : CandidateCoefficients M L) (hs : B.scale = 22) {N lit : ℕ} (hN : 4 * M + 10 < 2 * N)
    (hLP : 4 * L + 10 ≤ P) {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k) (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98) {radRow polRow swRow prRow : ℕ → ℕ}
    (hrad : PackedData L M radRow) (hpol : PackedData L (M + 1) polRow)
    (hsw : PackedData L M swRow) (hpr : PackedData L M prRow) {aR aS aP : Fin M → Fin L → ℚ}
    (hR : B.radial = fun m l ↦ (aR m l : ℝ)) (hS : B.swirl = fun m l ↦ (aS m l : ℝ))
    (hP : B.pressure = fun m l ↦ (aP m l : ℝ))
    (hRr : ∀ m l, |(aR m l : ℝ) - (dataArray L M radRow m l : ℝ)| ≤ 1 / 2 ^ 120)
    (hSr : ∀ m l, |(aS m l : ℝ) - (dataArray L M swRow m l : ℝ)| ≤ 1 / 2 ^ 120)
    (hPr : ∀ m l, |(aP m l : ℝ) - (dataArray L M prRow m l : ℝ)| ≤ 1 / 2 ^ 120)
    (hstencil : ∀ m : Fin (M + 1), polarStencilCheck 224 224 M L radRow polRow m = true)
    {τ : ℝ} (hτ : T.rowErr ≤ τ) (ν νΔ : ℕ → ℝ)
    (hν : ∀ t < 26, (factorTable (dataArray L M radRow) (dataArray L (M + 1) polRow)
      (dataArray L M swRow) (dataArray L M prRow) t).2.2.l1Norm ≤ ν t)
    (hΔ : ∀ t < 26, ∀ (ΔR ΔS ΔA : Fin M → Fin L → ℚ) (ΔP : Fin (M + 1) → Fin L → ℚ),
      (∀ m l, |(ΔR m l : ℝ)| ≤ 1 / 2 ^ 120) → (∀ m l, |(ΔP m l : ℝ)| ≤ (M + 3) / 2 ^ 120) →
      (∀ m l, |(ΔS m l : ℝ)| ≤ 1 / 2 ^ 120) → (∀ m l, |(ΔA m l : ℝ)| ≤ 1 / 2 ^ 120) →
      (factorTable ΔR ΔP ΔS ΔA t).2.2.l1Norm ≤ νΔ t)
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ c, pairPolyErr (residualMonomials c) (chainBoundOf τ ν νΔ) (chainErrOf τ ν νΔ) ≤
      968 * δ)
    (bound : ℕ → ℕ)
    (hrow : ∀ j ≤ N, rowCheck P T.weight 352 (betaWord N lit 1 1 j) (betaWord N lit 0 1 j)
      (betaWord P T.lit 1 1) (betaWord P T.lit 0 1)
      (T.programRow N M lit radRow polRow swRow prRow j) (bound j) = true)
    {S : ℕ} (hsum : natSum (N + 1) (fun j ↦ trapezoidDouble N j * bound j) ≤ S) {Q E : ℝ}
    (hQ : 3141593 * (S : ℝ) / (4000000 * N * (P * 2 ^ 100 * (968 * 2 ^ 674) ^ 2)) ≤ Q)
    (hfinal : 4 * Real.pi * (√Q + δ * √(3 * (Real.pi / 2))) ^ 2 ≤ E) :
    B.compactifiedResidualEnergy ≤ ENNReal.ofReal E := by
  have hN0 : 0 < N := by omega
  have hP0 : 0 < P := hT.pos
  set K : ℝ := P * 2 ^ 100 * (968 * 2 ^ 674) ^ 2
  have hK : 0 < K := by positivity
  have hnode := fun (j : ℕ) {n : ℕ} (hn : n < P + 1) {v : ℕ} (hv : v < 30) ↦
    hT.abs_exactNodeVars_sub_chainNodeVars_le B hN0 hlit hwords hM hRb hrad hpol hsw hpr hR hS
      hP hRr hSr hPr hstencil hτ ν νΔ hν hΔ j hn hv
  refine compactifiedResidualEnergy_le_of_ruleNodeBounds B hs hN hP0 hLP
    (T.chainNodeVars N M lit radRow polRow swRow prRow) (chainBoundOf τ ν νΔ)
    (chainErrOf τ ν νΔ)
    (fun j _ n hn v hv ↦ (hnode j (by omega) hv).2) (fun j _ n hn v hv ↦ (hnode j (by omega) hv).1)
    hδ0 hδ (fun j ↦ (bound j : ℝ) / K)
    (fun j hj ↦ sum_quarterSinWeight_mul_sq_le_of_rowCheck hP0 hT.weight_le (hrow j hj)) ?_
    hfinal
  calc ∑ j : Fin (N + 1), quarterTrapezoidWeight N j * ((bound j : ℝ) / K)
      ≤ ∑ j : Fin (N + 1), 3141593 * (trapezoidDouble N j : ℝ) / (4000000 * N) *
          ((bound j : ℝ) / K) :=
        sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (quarterTrapezoidWeight_le N j hN0)
          (by positivity)
    _ = 3141593 * ((natSum (N + 1) fun j ↦ trapezoidDouble N j * bound j : ℕ) : ℝ) /
          (4000000 * N * K) := by
        rw [natSum_eq_sum, Nat.cast_sum, mul_sum, sum_div,
          ← Fin.sum_univ_eq_sum_range (fun j ↦ 3141593 *
            ((trapezoidDouble N j * bound j : ℕ) : ℝ) / (4000000 * N * K))]
        refine sum_congr rfl fun j _ ↦ ?_
        push_cast
        field_simp
    _ ≤ 3141593 * (S : ℝ) / (4000000 * N * K) := by
        have : ((natSum (N + 1) fun j ↦ trapezoidDouble N j * bound j : ℕ) : ℝ) ≤ S := by
          exact_mod_cast hsum
        gcongr
    _ ≤ Q := hQ

end NavierStokes.Nonuniqueness.Exact.Residual
