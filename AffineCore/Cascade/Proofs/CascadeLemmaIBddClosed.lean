/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Cascade.Statement.Main
import AffineCore.Cascade.Construction.CascIBddAux
import AffineCore.Cascade.Construction.CascIBddMemAux
import AffineCore.Cascade.Construction.CascIBddCompAux

/-!
# Cascade lemma (i): finite norms of every order

Part of Lemma 5.3 (i): the layer temperature and stream function have finite space-time `C^k` norms
on `[0, T*)` for every `k` (`cascadeLemma_i_bdd_closed.proof`). It follows from the time class
algebra of Lemma 5.2 (f) and the hatted frame of the stage.
-/

public section

namespace AffineCore.Cascade

/-- Lemma 5.3 (i), unbounded orders, from Lemma 5.2 (f) and the existence of hatted frames. Beyond
the threshold, every layer under the cascade hypotheses has `cnormST [0, T*) kk` of its temperature
and of its stream function finite for every order `kk`. -/
theorem cascadeLemma_i_bdd_closed.proof (h52f : ClassAlgebraStatement)
    (hHF : HattedFrameAtExistsClosed) :
    cascadeLemma_i_bdd_closed :=
  AffineCore.Construction.Cascade.CascIBddAux.casc_i_bdd_of
    (AffineCore.Construction.Cascade.casc_i_bdd_m_aux.casc_i_bdd_m_mem h52f)
    (AffineCore.Construction.Cascade.CascIBddCompAux.casc_i_bdd_c_main hHF)

end AffineCore.Cascade
