/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.ResidualFactorTables
public import NavierStokes.Nonuniqueness.Profile.ResidualRowCheck
public import NavierStokes.Nonuniqueness.Profile.PolarStencil
public import NavierStokes.Nonuniqueness.Profile.Certificates.TrigTable612
public import CAS.Numerics.SinWeightBounds

/-!
# The residual energy from the per-row checks

The per-row checks bound the residual energy of a candidate whose radial, swirl and
pressure coefficients are read from packed data rows (`rowArray`) and whose stored polar rows
pass the stencil check against the radial rows. At every node the program's variables are close
to the exact node variables of the candidate: the stored sines and cosines within `2 ^ -62`, and
each factor within `ν ε + νΔ + 2 ^ -156`, where `ν` bounds the `ℓ¹` norm of the factor table of
the stored arrays, `ε = 2 · 2 ^ -62 + 2 ^ -124` is the replacement error of the stored modes,
`νΔ` bounds the factor tables of polar arrays within half a grid step and `2 ^ -156` is the
error of the packed rows (`abs_exactNodeVars_sub_chainNodeVars_le`). With a perturbation bound
`968 δ` of the node formulas at these errors, passing row checks at all `β` nodes and a bound
`S` on the trapezoid sum of the row bounds, the compactified residual energy is at most `E`
(`compactifiedResidualEnergy_le_of_residualRowChecks`). The statement holds for every number of
radial modes `M` and `β` nodes `N` with `4M + 10 < 2N`, `M < 2 ^ 14` and
`(M + 1) (2M + 1)^2 2^63 < 2^98`, and every literal of stored `β` words with its check.

For a concrete candidate the mechanical modules are generated: the row shards
`Profile/Certificates/<Route>ResidualRows*` by `Computation/Residual/generate-residual-shards.py`,
the node formula by `generate-node-formula.py`, the `θ` node rows by
`generate-theta-row-tables.py`, and the program, factor-table and refined data modules by the
programs in `Computation/Residual/certificate`, whose `bounds/` folder holds the compiled row and
norm values they round up. As a cross-check outside the build,
`Computation/Residual/trig-residual-energy.py` evaluates the residual tables of `ResidualTrig`
for the published words in float64 and agrees with the residual energy in
`Computation/Closure/frozen.json`, computed with the authors' operator, to a relative `8e-9`.
-/

@[expose] public section

namespace NavierStokes.SpectralProfile

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset CompactifiedTrig
open CAS.Analysis

variable {M : ℕ}

/-- The errors of the node variables: `2 ^ -62` for the sines and cosines of the nodes,
`ν ε + νΔ + 2 ^ -156` for the factor `v - 4`. -/
noncomputable def chainErr (ν νΔ : ℕ → ℝ) (v : ℕ) : ℝ :=
  if v < 4 then 1 / 2 ^ 62 else ν (v - 4) * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ (v - 4) + 1 / 2 ^ 156

/-- The bounds of the node variables of the program. -/
noncomputable def chainBound (ν νΔ : ℕ → ℝ) (v : ℕ) : ℝ :=
  if v < 4 then 1 + 1 / 2 ^ 62 else ν (v - 4) + νΔ (v - 4) + chainErr ν νΔ v

/-- Nonnegative input magnitude and perturbation budgets give nonnegative propagated node errors. -/
theorem chainErr_nonneg {ν νΔ : ℕ → ℝ} (hν : ∀ t, 0 ≤ ν t) (hΔ : ∀ t, 0 ≤ νΔ t) (v : ℕ) :
    0 ≤ chainErr ν νΔ v := by
  unfold chainErr
  split_ifs
  · positivity
  · have := hν (v - 4)
    have := hΔ (v - 4)
    positivity

/-- Nonnegative input magnitude and perturbation budgets give nonnegative propagated node magnitude
bounds. -/
theorem chainBound_nonneg {ν νΔ : ℕ → ℝ} (hν : ∀ t, 0 ≤ ν t) (hΔ : ∀ t, 0 ≤ νΔ t) (v : ℕ) :
    0 ≤ chainBound ν νΔ v := by
  unfold chainBound
  split_ifs
  · positivity
  · have := hν (v - 4)
    have := hΔ (v - 4)
    have := chainErr_nonneg hν hΔ v
    positivity

/-- The node variables of the program at the `β` node `j`. -/
def chainNodeVars (N M lit : ℕ) (radRow polRow swRow prRow : ℕ → ℕ) (j : ℕ) : ℕ → ℕ → ℕ × ℕ :=
  residualNodeVars 352 (betaWord N lit 1 1 j) (betaWord N lit 0 1 j) (thetaNodeSin 1)
    (thetaNodeCos 1) (residualFactorRow N M lit radRow polRow swRow prRow j)

/-- Node variables from index four onward are signed factor-row slots represented as a natural word
paired with its slot bias. -/
theorem residualNodeVars_add_four (w sb cb : ℕ) (st ct F : ℕ → ℕ) (n t : ℕ) :
    residualNodeVars w sb cb st ct F n (t + 4) = (slot w n (F t), slotBias w) := by
  simp [residualNodeVars]

/-- The stored polar rows are within half a grid step of the overwrite of the radial rows. -/
theorem abs_polarOverwrite_rowArray_sub_le {radRow polRow : ℕ → ℕ}
    (hstencil : ∀ m : Fin (M + 1), polarStencilCheck 224 224 M 150 radRow polRow m = true)
    (m : Fin (M + 1)) (l : Fin 150) :
    |(((polarOverwrite (rowArray M radRow) - rowArray (M + 1) polRow) m l : ℚ) : ℝ)| ≤
      1 / 2 ^ 121 := by
  set a : Fin M → Fin 150 → ℝ := fun m l ↦ (signedSlot 224 l (radRow m) : ℝ) / 2 ^ 120
  have h := abs_polarOverwrite_sub_le_of_polarStencilCheck (p := 120) a (fun _ _ ↦ rfl) m
    (hstencil m) l
  have hc : ((polarOverwrite (rowArray M radRow) m l : ℚ) : ℝ) = polarOverwrite a m l := by
    have := map_polarOverwrite (Rat.castHom ℝ) (rowArray M radRow) m l
    simp only [Rat.coe_castHom] at this
    rw [this]
    congr 1
    funext m' l'
    exact cast_rowArray m' l'
  rw [Pi.sub_apply, Pi.sub_apply, Rat.cast_sub, hc, cast_rowArray]
  exact h

/-- Zero extension of radial coefficients commutes with subtraction. -/
theorem radialExtend_sub {x y : Fin M → ℝ} (i : ℕ) :
    radialExtend (fun k ↦ x k - y k) i = radialExtend x i - radialExtend y i := by
  unfold radialExtend
  split_ifs <;> simp

/-- The overwrite of a radial array within `η` of zero is within `(2M + 4) η / 12` of zero. -/
theorem abs_polarOverwrite_le {Δ : Fin M → Fin 150 → ℝ} {η : ℝ} (hη : 0 ≤ η)
    (hΔ : ∀ m l, |Δ m l| ≤ η) (m : Fin (M + 1)) (l : Fin 150) :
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

/-- The stored polar rows are within `(M + 3) / 2 ^ 120` of the overwrite of radial
coefficients within `2 ^ -120` of the radial rows. -/
theorem abs_polarOverwrite_sub_rowArray_le {aR : Fin M → Fin 150 → ℚ} {radRow polRow : ℕ → ℕ}
    (hRr : ∀ m l, |(aR m l : ℝ) - (rowArray M radRow m l : ℝ)| ≤ 1 / 2 ^ 120)
    (hstencil : ∀ m : Fin (M + 1), polarStencilCheck 224 224 M 150 radRow polRow m = true)
    (m : Fin (M + 1)) (l : Fin 150) :
    |(((polarOverwrite aR - rowArray (M + 1) polRow) m l : ℚ) : ℝ)| ≤ (M + 3) / 2 ^ 120 := by
  have h1 := abs_polarOverwrite_rowArray_sub_le hstencil m l
  have h2 := abs_polarOverwrite_le (Δ := fun m l ↦ (aR m l : ℝ) - (rowArray M radRow m l : ℝ))
    (by positivity) hRr m l
  have hcast : ∀ a : Fin M → Fin 150 → ℚ, ((polarOverwrite a m l : ℚ) : ℝ) =
      polarOverwrite (fun m l ↦ (a m l : ℝ)) m l := by
    intro a
    have := map_polarOverwrite (Rat.castHom ℝ) a m l
    simpa only [Rat.coe_castHom] using this
  have hlin : ((polarOverwrite aR m l : ℚ) : ℝ) -
      ((polarOverwrite (rowArray M radRow) m l : ℚ) : ℝ) =
        polarOverwrite (fun m l ↦ (aR m l : ℝ) - (rowArray M radRow m l : ℝ)) m l := by
    rw [hcast, hcast, polarOverwrite_eq, polarOverwrite_eq, polarOverwrite_eq, radialExtend_sub,
      radialExtend_sub, radialExtend_sub]
    ring
  have h1' : |(((polarOverwrite (rowArray M radRow) - rowArray (M + 1) polRow) m l : ℚ) : ℝ)| ≤
      1 / 2 ^ 121 := h1
  rw [Pi.sub_apply, Pi.sub_apply, Rat.cast_sub] at h1' ⊢
  rw [← hlin] at h2
  have hM : (0 : ℝ) ≤ M := by positivity
  calc _ = |(((polarOverwrite aR m l : ℚ) : ℝ) - ((polarOverwrite (rowArray M radRow) m l : ℚ) :
        ℝ)) + (((polarOverwrite (rowArray M radRow) m l : ℚ) : ℝ) -
          ((rowArray (M + 1) polRow m l : ℚ) : ℝ))| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ (2 * M + 4) * (1 / 2 ^ 120) / 12 + 1 / 2 ^ 121 := add_le_add h2 h1'
    _ = ((2 * M + 4) / 12 + 1 / 2) / 2 ^ 120 := by ring
    _ ≤ (M + 3) / 2 ^ 120 :=
        div_le_div_of_nonneg_right (by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)])
          (by positivity)

/-- The program's node variables at `(j, n)` are within `chainErr` of the exact node variables
of the candidate and bounded by `chainBound`. -/
theorem abs_exactNodeVars_sub_chainNodeVars_le (B : CandidateCoefficients M 150) {N lit : ℕ}
    (hN : 0 < N) {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k) (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98) {radRow polRow swRow prRow : ℕ → ℕ}
    (hrad : PackedRows M radRow) (hpol : PackedRows (M + 1) polRow) (hsw : PackedRows M swRow)
    (hpr : PackedRows M prRow) {aR aS aP : Fin M → Fin 150 → ℚ}
    (hR : B.radial = fun m l ↦ (aR m l : ℝ)) (hS : B.swirl = fun m l ↦ (aS m l : ℝ))
    (hP : B.pressure = fun m l ↦ (aP m l : ℝ))
    (hRr : ∀ m l, |(aR m l : ℝ) - (rowArray M radRow m l : ℝ)| ≤ 1 / 2 ^ 120)
    (hSr : ∀ m l, |(aS m l : ℝ) - (rowArray M swRow m l : ℝ)| ≤ 1 / 2 ^ 120)
    (hPr : ∀ m l, |(aP m l : ℝ) - (rowArray M prRow m l : ℝ)| ≤ 1 / 2 ^ 120)
    (hstencil : ∀ m : Fin (M + 1), polarStencilCheck 224 224 M 150 radRow polRow m = true)
    (ν νΔ : ℕ → ℝ)
    (hν : ∀ t < 26, (residualFactorTable (rowArray M radRow) (rowArray (M + 1) polRow)
      (rowArray M swRow) (rowArray M prRow) t).2.2.l1Norm ≤ ν t)
    (hΔ : ∀ t < 26, ∀ (ΔR ΔS ΔA : Fin M → Fin 150 → ℚ) (ΔP : Fin (M + 1) → Fin 150 → ℚ),
      (∀ m l, |(ΔR m l : ℝ)| ≤ 1 / 2 ^ 120) → (∀ m l, |(ΔP m l : ℝ)| ≤ (M + 3) / 2 ^ 120) →
      (∀ m l, |(ΔS m l : ℝ)| ≤ 1 / 2 ^ 120) → (∀ m l, |(ΔA m l : ℝ)| ≤ 1 / 2 ^ 120) →
      (residualFactorTable ΔR ΔP ΔS ΔA t).2.2.l1Norm ≤ νΔ t)
    (j : ℕ) {n : ℕ} (hn : n < 613) {v : ℕ} (hv : v < 30) :
    |exactNodeVars B ((j : ℝ) * Real.pi / (2 * N)) ((n : ℝ) * Real.pi / (2 * 612)) v -
        scaledNodeVars (chainNodeVars N M lit radRow polRow swRow prRow j n) v| ≤
      chainErr ν νΔ v ∧
    |scaledNodeVars (chainNodeVars N M lit radRow polRow swRow prRow j n) v| ≤
      chainBound ν νΔ v := by
  set β : ℝ := (j : ℝ) * Real.pi / (2 * N)
  set θ : ℝ := (n : ℝ) * Real.pi / (2 * 612)
  have hA := abs_betaModesOf_sub_le hN hlit hwords j
  have hB := abs_betaModesOf_sub_le (N := 612) (by norm_num) trigTableWords612_eq_ofPacked
    trigTableWords612_eq n
  have pack : ∀ {e a ε K : ℝ}, |e - a| ≤ ε → |e| ≤ K → |e - a| ≤ ε ∧ |a| ≤ K + ε := by
    intro e a ε K h1 h2
    refine ⟨h1, ?_⟩
    have := abs_sub_abs_le_abs_sub a e
    rw [abs_sub_comm] at h1
    linarith
  by_cases hv4 : v < 4
  · have hb : chainBound ν νΔ v = 1 + chainErr ν νΔ v := by simp [chainBound, chainErr, hv4]
    have he : chainErr ν νΔ v = 1 / 2 ^ 62 := by simp [chainErr, hv4]
    rw [hb, he]
    interval_cases v
    · have e0 : scaledNodeVars (chainNodeVars N M lit radRow polRow swRow prRow j n) 0 =
          betaModesOf N lit j 1 1 := by
        simp [scaledNodeVars, chainNodeVars, residualNodeVars, pairValue, betaModesOf]
        norm_num
      have h := hA 1 1
      simp only [Nat.cast_one, one_mul, trigMode_one] at h
      rw [e0]
      change |Real.sin β - _| ≤ _ ∧ _
      exact pack (by rw [abs_sub_comm]; exact h) (Real.abs_sin_le_one β)
    · have e0 : scaledNodeVars (chainNodeVars N M lit radRow polRow swRow prRow j n) 1 =
          betaModesOf N lit j 0 1 := by
        simp [scaledNodeVars, chainNodeVars, residualNodeVars, pairValue, betaModesOf]
        norm_num
      have h := hA 0 1
      simp only [Nat.cast_one, one_mul, trigMode_zero] at h
      rw [e0]
      change |Real.cos β - _| ≤ _ ∧ _
      exact pack (by rw [abs_sub_comm]; exact h) (Real.abs_cos_le_one β)
    · have e0 : scaledNodeVars (chainNodeVars N M lit radRow polRow swRow prRow j n) 2 =
          betaModesOf 612 trigTableLiteral612 n 1 1 := by
        simp [scaledNodeVars, chainNodeVars, residualNodeVars, pairValue, betaModesOf, betaWord,
          thetaNodeSin]
        norm_num
      have h := hB 1 1
      simp only [Nat.cast_one, one_mul, trigMode_one] at h
      rw [e0]
      change |Real.sin θ - _| ≤ _ ∧ _
      exact pack (by rw [abs_sub_comm]; exact h) (Real.abs_sin_le_one θ)
    · have e0 : scaledNodeVars (chainNodeVars N M lit radRow polRow swRow prRow j n) 3 =
          betaModesOf 612 trigTableLiteral612 n 0 1 := by
        simp [scaledNodeVars, chainNodeVars, residualNodeVars, pairValue, betaModesOf, betaWord,
          thetaNodeCos]
        norm_num
      have h := hB 0 1
      simp only [Nat.cast_one, one_mul, trigMode_zero] at h
      rw [e0]
      change |Real.cos θ - _| ≤ _ ∧ _
      exact pack (by rw [abs_sub_comm]; exact h) (Real.abs_cos_le_one θ)
  · obtain ⟨t, rfl⟩ : ∃ t, v = t + 4 := ⟨v - 4, by omega⟩
    have ht : t < 26 := by omega
    have he : chainErr ν νΔ (t + 4) =
        ν t * (2 / 2 ^ 62 + 1 / 2 ^ 124) + νΔ t + 1 / 2 ^ 156 := by
      simp [chainErr]
    have hb : chainBound ν νΔ (t + 4) = ν t + νΔ t + chainErr ν νΔ (t + 4) := by
      simp [chainBound]
    rw [hb]
    have hx : scaledNodeVars (chainNodeVars N M lit radRow polRow swRow prRow j n) (t + 4) =
        (signedSlot 352 n (residualFactorRow N M lit radRow polRow swRow prRow j t) : ℝ) /
          2 ^ 244 := by
      simp [scaledNodeVars, chainNodeVars, residualNodeVars_add_four, pairValue, signedSlot]
    rw [hx, exactNodeVars_eq_residualFactorTable B hR hS hP β θ ht]
    set rR := rowArray M radRow
    set rP := rowArray (M + 1) polRow
    set rS := rowArray M swRow
    set rA := rowArray M prRow
    set T := residualFactorTable rR rP rS rA t
    have e1 := abs_eval_residualFactorTable_add_sub_le rR (aR - rR) rP (polarOverwrite aR - rP) rS
      (aS - rS) rA (aP - rA) β θ ht
    rw [show rR + (aR - rR) = aR by abel, show rP + (polarOverwrite aR - rP) = polarOverwrite aR by
      abel, show rS + (aS - rS) = aS by abel, show rA + (aP - rA) = aP by abel] at e1
    replace e1 := e1.trans (hΔ t ht _ _ _ _ (fun m l ↦ by simpa using hRr m l)
      (fun m l ↦ abs_polarOverwrite_sub_rowArray_le hRr hstencil m l)
      (fun m l ↦ by simpa using hSr m l) (fun m l ↦ by simpa using hPr m l))
    have hnorm := hν t ht
    have e2 := (abs_eval_sub_approxEval_le T.2.2 β θ (betaModesOf N lit j)
      (betaModesOf 612 trigTableLiteral612 n) (fun i k ↦ hA i k) (fun i k ↦ hB i k)).trans
        (show T.2.2.l1Norm * (1 / 2 ^ 62 + 1 / 2 ^ 62 + 1 / 2 ^ 62 * (1 / 2 ^ 62)) ≤
          ν t * (2 / 2 ^ 62 + 1 / 2 ^ 124) by
            rw [show (1 : ℝ) / 2 ^ 62 + 1 / 2 ^ 62 + 1 / 2 ^ 62 * (1 / 2 ^ 62) =
              2 / 2 ^ 62 + 1 / 2 ^ 124 by norm_num]
            exact mul_le_mul_of_nonneg_right hnorm (by positivity))
    have e3 := abs_approxEval_residualFactorTable_sub_le (N := N) (lit := lit) hM hRb hrad hpol
      hsw hpr j hn ht
    have e4 := (abs_eval_le_l1Norm T.2.2 β θ).trans hnorm
    rw [he]
    set E := (residualFactorTable aR (polarOverwrite aR) aS aP t).2.2.eval β θ
    set r := (signedSlot 352 n (residualFactorRow N M lit radRow polRow swRow prRow j t) : ℝ) /
      2 ^ 244
    have h5 : |E - r| ≤ νΔ t + ν t * (2 / 2 ^ 62 + 1 / 2 ^ 124) + 1 / 2 ^ 156 := by
      calc |E - r| = |(E - T.2.2.eval β θ) + (T.2.2.eval β θ - T.2.2.approxEval
            (betaModesOf N lit j) (betaModesOf 612 trigTableLiteral612 n)) +
            (T.2.2.approxEval (betaModesOf N lit j) (betaModesOf 612 trigTableLiteral612 n) -
              r)| := by ring_nf
        _ ≤ |E - T.2.2.eval β θ| + |T.2.2.eval β θ - T.2.2.approxEval (betaModesOf N lit j)
              (betaModesOf 612 trigTableLiteral612 n)| +
            |T.2.2.approxEval (betaModesOf N lit j) (betaModesOf 612 trigTableLiteral612 n) -
              r| := abs_add_three _ _ _
        _ ≤ _ := by linarith
    have h6 : |E| ≤ ν t + νΔ t := by
      have := abs_sub_abs_le_abs_sub E (T.2.2.eval β θ)
      linarith
    exact pack (by linarith) h6

/-- **The residual energy from the per-row checks.** For a candidate at scale `22` with rational
radial, swirl and pressure coefficients within `2 ^ -120` of the packed data rows, whose stored
polar rows pass the stencil check against the radial rows, with `ℓ¹` bounds `ν` of the factor
tables of the rows and `νΔ` of the factor tables of the changes, a perturbation bound `968 δ`,
passing row checks with bounds `bound j` at all `β` nodes `j ≤ N` and a bound `S` on their
trapezoid sum, the compactified residual energy is at most `E`. -/
theorem compactifiedResidualEnergy_le_of_residualRowChecks (B : CandidateCoefficients M 150)
    (hs : B.scale = 22) {N lit : ℕ} (hN : 4 * M + 10 < 2 * N)
    {words : Binary64WordTree (2 * (4 * N + 1))}
    (hlit : words = Binary64WordTree.ofPacked 64 (2 * (4 * N + 1)) lit)
    (hwords : ∀ k, pairedWordEntry words k = trigTable N 62 k) (hM : M < 2 ^ 14)
    (hRb : (M + 1) * ((2 * M + 1) ^ 2 * 2 ^ 63) < 2 ^ 98) {radRow polRow swRow prRow : ℕ → ℕ}
    (hrad : PackedRows M radRow) (hpol : PackedRows (M + 1) polRow) (hsw : PackedRows M swRow)
    (hpr : PackedRows M prRow) {aR aS aP : Fin M → Fin 150 → ℚ}
    (hR : B.radial = fun m l ↦ (aR m l : ℝ)) (hS : B.swirl = fun m l ↦ (aS m l : ℝ))
    (hP : B.pressure = fun m l ↦ (aP m l : ℝ))
    (hRr : ∀ m l, |(aR m l : ℝ) - (rowArray M radRow m l : ℝ)| ≤ 1 / 2 ^ 120)
    (hSr : ∀ m l, |(aS m l : ℝ) - (rowArray M swRow m l : ℝ)| ≤ 1 / 2 ^ 120)
    (hPr : ∀ m l, |(aP m l : ℝ) - (rowArray M prRow m l : ℝ)| ≤ 1 / 2 ^ 120)
    (hstencil : ∀ m : Fin (M + 1), polarStencilCheck 224 224 M 150 radRow polRow m = true)
    (ν νΔ : ℕ → ℝ)
    (hν : ∀ t < 26, (residualFactorTable (rowArray M radRow) (rowArray (M + 1) polRow)
      (rowArray M swRow) (rowArray M prRow) t).2.2.l1Norm ≤ ν t)
    (hΔ : ∀ t < 26, ∀ (ΔR ΔS ΔA : Fin M → Fin 150 → ℚ) (ΔP : Fin (M + 1) → Fin 150 → ℚ),
      (∀ m l, |(ΔR m l : ℝ)| ≤ 1 / 2 ^ 120) → (∀ m l, |(ΔP m l : ℝ)| ≤ (M + 3) / 2 ^ 120) →
      (∀ m l, |(ΔS m l : ℝ)| ≤ 1 / 2 ^ 120) → (∀ m l, |(ΔA m l : ℝ)| ≤ 1 / 2 ^ 120) →
      (residualFactorTable ΔR ΔP ΔS ΔA t).2.2.l1Norm ≤ νΔ t)
    {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ c, pairPolyErr (residualMonomials c) (chainBound ν νΔ) (chainErr ν νΔ) ≤ 968 * δ)
    (bound : ℕ → ℕ)
    (hrow : ∀ j ≤ N, residualRowCheck 352 (betaWord N lit 1 1 j) (betaWord N lit 0 1 j)
      (thetaNodeSin 1) (thetaNodeCos 1) (residualFactorRow N M lit radRow polRow swRow prRow j)
      (bound j) = true)
    {S : ℕ} (hsum : natSum (N + 1) (fun j ↦ trapezoidDouble N j * bound j) ≤ S) {Q E : ℝ}
    (hQ : 3141593 * (S : ℝ) / (4000000 * N * (612 * 2 ^ 100 * (968 * 2 ^ 674) ^ 2)) ≤ Q)
    (hfinal : 4 * Real.pi * (√Q + δ * √(3 * (Real.pi / 2))) ^ 2 ≤ E) :
    B.compactifiedResidualEnergy ≤ ENNReal.ofReal E := by
  have hN0 : 0 < N := by omega
  set K : ℝ := 612 * 2 ^ 100 * (968 * 2 ^ 674) ^ 2
  have hK : 0 < K := by positivity
  have hnode := fun (j : ℕ) {n : ℕ} (hn : n < 613) {v : ℕ} (hv : v < 30) ↦
    abs_exactNodeVars_sub_chainNodeVars_le B hN0 hlit hwords hM hRb hrad hpol hsw hpr hR hS hP
      hRr hSr hPr hstencil ν νΔ hν hΔ j hn hv
  refine compactifiedResidualEnergy_le_of_nodeBounds B hs hN (by norm_num)
    (chainNodeVars N M lit radRow polRow swRow prRow) (chainBound ν νΔ) (chainErr ν νΔ)
    (fun j _ n hn v hv ↦ (hnode j (by omega) hv).2) (fun j _ n hn v hv ↦ (hnode j (by omega) hv).1)
    hδ0 hδ (fun j ↦ (bound j : ℝ) / K)
    (fun j hj ↦ sum_quarterSinWeight_mul_sq_le_of_residualRowCheck (hrow j hj)) ?_ hfinal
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

/-- The final inequality from rational bounds: `√Q ≤ q`, `π < 3.141593` and
`√(3π/2) ≤ 2.171`. -/
theorem residualEnergy_final_le {Q q δ : ℝ} (hq : 0 ≤ q) (hQ : Q ≤ q ^ 2) (hδ : 0 ≤ δ) :
    4 * Real.pi * (√Q + δ * √(3 * (Real.pi / 2))) ^ 2 ≤
      4 * (3141593 / 1000000) * (q + δ * (2171 / 1000)) ^ 2 := by
  have h1 : √Q ≤ q := Real.sqrt_le_iff.mpr ⟨hq, hQ⟩
  have h2 : √(3 * (Real.pi / 2)) ≤ 2171 / 1000 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    have := Real.pi_lt_d6
    nlinarith
  have h3 : 0 ≤ √Q + δ * √(3 * (Real.pi / 2)) := by positivity
  have h4 : √Q + δ * √(3 * (Real.pi / 2)) ≤ q + δ * (2171 / 1000) := by gcongr
  have h5 : (√Q + δ * √(3 * (Real.pi / 2))) ^ 2 ≤ (q + δ * (2171 / 1000)) ^ 2 :=
    pow_le_pow_left₀ h3 h4 2
  have h6 := Real.pi_lt_d6
  have h7 : 0 ≤ (√Q + δ * √(3 * (Real.pi / 2))) ^ 2 := by positivity
  nlinarith

end NavierStokes.SpectralProfile
