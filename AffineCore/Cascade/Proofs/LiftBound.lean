/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Composition
import AffineCore.Cascade.Construction.NaturalLiftStage

/-!
# Lemma 5.8 (b): the composition bound

Lemma 5.8 (b) in two parts. The general bound `LiftBound`: on a frame whose flow maps and
covector lie in the time class, the space-time `C^n` norm of the lift of a function in `YMem` with
amplitude `A` is at most `(𝔛_n N Π²)^n A`, and at most `(𝔛_n Π²)^n A` when it does not depend on the
phase. And its instance at every stage of the cascade (`LiftBoundStatement.proof`).
-/

public section

namespace AffineCore.Cascade

/-- Lemma 5.8 (b): the composition bound `LiftBound`, and its instance `StageLiftBound` at every
stage of the cascade. -/
theorem LiftBoundStatement.proof : LiftBoundStatement :=
  ⟨fun D N p M Minv Dm n Cb ht0 hPN hlN hCb hp1 hinv hder hz hM hE A G hA hG ↦
      Construction.Cascade.NaturalLiftBound.bound_st D N p M Minv Dm n Cb ht0 hPN hlN hCb
        hp1 hinv hder hz
        hM hE A G hA hG,
    fun W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster M Minv Sc hbase hSc hhat n Aamp G hn hA
        hG ↦
      Construction.Cascade.NaturalLiftStage.stage W Lc P B ε N1 k S m Cb Cprime cj CRc K Kmaster M
        Minv Sc hbase hSc hhat.1 hhat.2.1 hhat.2.2.1 hhat.2.2.2.2.1 hhat.2.2.2.2.2 n Aamp G hn hA
        hG⟩

end AffineCore.Cascade
