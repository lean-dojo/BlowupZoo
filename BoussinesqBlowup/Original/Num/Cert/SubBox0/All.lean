/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Original.Num.Cert.SubBox0.OT3_Launch

/-!
# Sub-box SB0, the undressed sub-box certificate

Collects the undressed certificate `sb0` of sub-box SB0, `ψ₀ c₀ ∈ [0, 1/800]`, and proves
`SubBoxCert.Valid` for it from the pre-crossing certificate, the launches of the OT3H chunks and the
piece checks of that family: the chunk lists, their covers and the per-chunk sign and landing
checks.
-/

public section

open BoussinesqBlowup.Num
namespace BoussinesqBlowup.Num.Cert.SubBox0

/-- The OT3H chunks of the θ cover, `D ∈ [0.0005, 1.55]`. -/
def thetaChunks : List OTChunk :=
  [BoussinesqBlowup.Num.Cert.OT3H.ch_i00, BoussinesqBlowup.Num.Cert.OT3H.ch_i01,
      BoussinesqBlowup.Num.Cert.OT3H.ch_i02, BoussinesqBlowup.Num.Cert.OT3H.ch_i03,
      BoussinesqBlowup.Num.Cert.OT3H.ch_i04, BoussinesqBlowup.Num.Cert.OT3H.ch_i05,
      BoussinesqBlowup.Num.Cert.OT3H.ch_i06, BoussinesqBlowup.Num.Cert.OT3H.ch_i07,
      BoussinesqBlowup.Num.Cert.OT3H.ch_i08, BoussinesqBlowup.Num.Cert.OT3H.ch_i09,
      BoussinesqBlowup.Num.Cert.OT3H.ch_i10, BoussinesqBlowup.Num.Cert.OT3H.ch_i11,
      BoussinesqBlowup.Num.Cert.OT3H.ch_i12, BoussinesqBlowup.Num.Cert.OT3H.ch_i13,
      BoussinesqBlowup.Num.Cert.OT3H.ch_i14, BoussinesqBlowup.Num.Cert.OT3H.ch_p140,
      BoussinesqBlowup.Num.Cert.OT3H.ch_p145, BoussinesqBlowup.Num.Cert.OT3H.ch_p148,
      BoussinesqBlowup.Num.Cert.OT3H.ch_p150, BoussinesqBlowup.Num.Cert.OT3H.ch_p1505,
      BoussinesqBlowup.Num.Cert.OT3H.ch_l151, BoussinesqBlowup.Num.Cert.OT3H.ch_l152,
      BoussinesqBlowup.Num.Cert.OT3H.ch_l153, BoussinesqBlowup.Num.Cert.OT3H.ch_l154]
/-- The OT3H chunks of the positive cover, `D ∈ [0.0005, 1.51]`. -/
def posChunks : List OTChunk :=
  [BoussinesqBlowup.Num.Cert.OT3H.ch_i00, BoussinesqBlowup.Num.Cert.OT3H.ch_i01,
      BoussinesqBlowup.Num.Cert.OT3H.ch_i02, BoussinesqBlowup.Num.Cert.OT3H.ch_i03,
      BoussinesqBlowup.Num.Cert.OT3H.ch_i04, BoussinesqBlowup.Num.Cert.OT3H.ch_i05,
      BoussinesqBlowup.Num.Cert.OT3H.ch_i06, BoussinesqBlowup.Num.Cert.OT3H.ch_i07,
      BoussinesqBlowup.Num.Cert.OT3H.ch_i08, BoussinesqBlowup.Num.Cert.OT3H.ch_i09,
      BoussinesqBlowup.Num.Cert.OT3H.ch_i10, BoussinesqBlowup.Num.Cert.OT3H.ch_i11,
      BoussinesqBlowup.Num.Cert.OT3H.ch_i12, BoussinesqBlowup.Num.Cert.OT3H.ch_i13,
      BoussinesqBlowup.Num.Cert.OT3H.ch_i14, BoussinesqBlowup.Num.Cert.OT3H.ch_p140,
      BoussinesqBlowup.Num.Cert.OT3H.ch_p145, BoussinesqBlowup.Num.Cert.OT3H.ch_p148,
      BoussinesqBlowup.Num.Cert.OT3H.ch_p150, BoussinesqBlowup.Num.Cert.OT3H.ch_p1505]
/-- The OT3H chunks of the landing cover, `D ∈ [1.51, 1.55]`. -/
def landChunks : List OTChunk :=
  [BoussinesqBlowup.Num.Cert.OT3H.ch_l151, BoussinesqBlowup.Num.Cert.OT3H.ch_l152,
      BoussinesqBlowup.Num.Cert.OT3H.ch_l153, BoussinesqBlowup.Num.Cert.OT3H.ch_l154]

/-- `chunksCover`: the θ chunks cover `[0.0005, 1.55]`. -/
theorem theta_cov : chunksCover thetaChunks 0.0005 1.55 = true := by decide +kernel
/-- `chunksCover`: the positive chunks cover `[0.0005, 1.51]`. -/
theorem pos_cov : chunksCover posChunks 0.0005 1.51 = true := by decide +kernel
/-- `chunksCover`: the landing chunks cover `[1.51, 1.55]`. -/
theorem land_cov : chunksCover landChunks 1.51 1.55 = true := by decide +kernel
/-- The separate negative chunk `ch_e155` contains `D = 1.55`. -/
theorem n155 : BoussinesqBlowup.Num.Cert.OT3H.ch_e155.Da ≤ 1.55 ∧
    1.55 ≤ BoussinesqBlowup.Num.Cert.OT3H.ch_e155.Db := by decide +kernel

/-- Every θ, positive and landing OT3H chunk and `ch_e155` passes `OTChunk.ok` for SB0. -/
theorem chunks_all :
    ∀ ch ∈ thetaChunks ++ posChunks ++ landChunks ++ [BoussinesqBlowup.Num.Cert.OT3H.ch_e155],
    ch.ok hTab pre = true ∧ ∀ pc ∈ ch.pcs, checkPiece (otField3F hTab) ch.P pc = true := by
  unfold thetaChunks posChunks landChunks
  simp only [List.cons_append, List.nil_append]
  exact List.forall_mem_cons.mpr ⟨⟨ch_i00_ok, BoussinesqBlowup.Num.Cert.OT3H.i00_all⟩,
      List.forall_mem_cons.mpr ⟨⟨ch_i01_ok, BoussinesqBlowup.Num.Cert.OT3H.i01_all⟩,
        List.forall_mem_cons.mpr ⟨⟨ch_i02_ok, BoussinesqBlowup.Num.Cert.OT3H.i02_all⟩,
          List.forall_mem_cons.mpr ⟨⟨ch_i03_ok, BoussinesqBlowup.Num.Cert.OT3H.i03_all⟩,
            List.forall_mem_cons.mpr ⟨⟨ch_i04_ok, BoussinesqBlowup.Num.Cert.OT3H.i04_all⟩,
              List.forall_mem_cons.mpr ⟨⟨ch_i05_ok, BoussinesqBlowup.Num.Cert.OT3H.i05_all⟩,
                List.forall_mem_cons.mpr ⟨⟨ch_i06_ok, BoussinesqBlowup.Num.Cert.OT3H.i06_all⟩,
                  List.forall_mem_cons.mpr ⟨⟨ch_i07_ok, BoussinesqBlowup.Num.Cert.OT3H.i07_all⟩,
                    List.forall_mem_cons.mpr ⟨⟨ch_i08_ok, BoussinesqBlowup.Num.Cert.OT3H.i08_all⟩,
                      List.forall_mem_cons.mpr ⟨⟨ch_i09_ok, BoussinesqBlowup.Num.Cert.OT3H.i09_all⟩,
                        List.forall_mem_cons.mpr ⟨⟨ch_i10_ok,
                          BoussinesqBlowup.Num.Cert.OT3H.i10_all⟩,
      List.forall_mem_cons.mpr ⟨⟨ch_i11_ok, BoussinesqBlowup.Num.Cert.OT3H.i11_all⟩,
        List.forall_mem_cons.mpr ⟨⟨ch_i12_ok, BoussinesqBlowup.Num.Cert.OT3H.i12_all⟩,
          List.forall_mem_cons.mpr ⟨⟨ch_i13_ok, BoussinesqBlowup.Num.Cert.OT3H.i13_all⟩,
            List.forall_mem_cons.mpr ⟨⟨ch_i14_ok, BoussinesqBlowup.Num.Cert.OT3H.i14_all⟩,
              List.forall_mem_cons.mpr ⟨⟨ch_p140_ok, BoussinesqBlowup.Num.Cert.OT3H.p140_all⟩,
                List.forall_mem_cons.mpr ⟨⟨ch_p145_ok, BoussinesqBlowup.Num.Cert.OT3H.p145_all⟩,
                  List.forall_mem_cons.mpr ⟨⟨ch_p148_ok, BoussinesqBlowup.Num.Cert.OT3H.p148_all⟩,
                    List.forall_mem_cons.mpr ⟨⟨ch_p150_ok, BoussinesqBlowup.Num.Cert.OT3H.p150_all⟩,
                      List.forall_mem_cons.mpr ⟨⟨ch_p1505_ok,
                        BoussinesqBlowup.Num.Cert.OT3H.p1505_all⟩,
      List.forall_mem_cons.mpr ⟨⟨ch_l151_ok, BoussinesqBlowup.Num.Cert.OT3H.l151_all⟩,
        List.forall_mem_cons.mpr ⟨⟨ch_l152_ok, BoussinesqBlowup.Num.Cert.OT3H.l152_all⟩,
          List.forall_mem_cons.mpr ⟨⟨ch_l153_ok, BoussinesqBlowup.Num.Cert.OT3H.l153_all⟩,
            List.forall_mem_cons.mpr ⟨⟨ch_l154_ok, BoussinesqBlowup.Num.Cert.OT3H.l154_all⟩,
              List.forall_mem_cons.mpr ⟨⟨ch_i00_ok, BoussinesqBlowup.Num.Cert.OT3H.i00_all⟩,
                List.forall_mem_cons.mpr ⟨⟨ch_i01_ok, BoussinesqBlowup.Num.Cert.OT3H.i01_all⟩,
                  List.forall_mem_cons.mpr ⟨⟨ch_i02_ok, BoussinesqBlowup.Num.Cert.OT3H.i02_all⟩,
                    List.forall_mem_cons.mpr ⟨⟨ch_i03_ok, BoussinesqBlowup.Num.Cert.OT3H.i03_all⟩,
                      List.forall_mem_cons.mpr ⟨⟨ch_i04_ok, BoussinesqBlowup.Num.Cert.OT3H.i04_all⟩,
                        List.forall_mem_cons.mpr ⟨⟨ch_i05_ok,
                          BoussinesqBlowup.Num.Cert.OT3H.i05_all⟩,
      List.forall_mem_cons.mpr ⟨⟨ch_i06_ok, BoussinesqBlowup.Num.Cert.OT3H.i06_all⟩,
        List.forall_mem_cons.mpr ⟨⟨ch_i07_ok, BoussinesqBlowup.Num.Cert.OT3H.i07_all⟩,
          List.forall_mem_cons.mpr ⟨⟨ch_i08_ok, BoussinesqBlowup.Num.Cert.OT3H.i08_all⟩,
            List.forall_mem_cons.mpr ⟨⟨ch_i09_ok, BoussinesqBlowup.Num.Cert.OT3H.i09_all⟩,
              List.forall_mem_cons.mpr ⟨⟨ch_i10_ok, BoussinesqBlowup.Num.Cert.OT3H.i10_all⟩,
                List.forall_mem_cons.mpr ⟨⟨ch_i11_ok, BoussinesqBlowup.Num.Cert.OT3H.i11_all⟩,
                  List.forall_mem_cons.mpr ⟨⟨ch_i12_ok, BoussinesqBlowup.Num.Cert.OT3H.i12_all⟩,
                    List.forall_mem_cons.mpr ⟨⟨ch_i13_ok, BoussinesqBlowup.Num.Cert.OT3H.i13_all⟩,
                      List.forall_mem_cons.mpr ⟨⟨ch_i14_ok, BoussinesqBlowup.Num.Cert.OT3H.i14_all⟩,
                        List.forall_mem_cons.mpr ⟨⟨ch_p140_ok,
                          BoussinesqBlowup.Num.Cert.OT3H.p140_all⟩,
      List.forall_mem_cons.mpr ⟨⟨ch_p145_ok, BoussinesqBlowup.Num.Cert.OT3H.p145_all⟩,
        List.forall_mem_cons.mpr ⟨⟨ch_p148_ok, BoussinesqBlowup.Num.Cert.OT3H.p148_all⟩,
          List.forall_mem_cons.mpr ⟨⟨ch_p150_ok, BoussinesqBlowup.Num.Cert.OT3H.p150_all⟩,
            List.forall_mem_cons.mpr ⟨⟨ch_p1505_ok, BoussinesqBlowup.Num.Cert.OT3H.p1505_all⟩,
              List.forall_mem_cons.mpr ⟨⟨ch_l151_ok, BoussinesqBlowup.Num.Cert.OT3H.l151_all⟩,
                List.forall_mem_cons.mpr ⟨⟨ch_l152_ok, BoussinesqBlowup.Num.Cert.OT3H.l152_all⟩,
                  List.forall_mem_cons.mpr ⟨⟨ch_l153_ok, BoussinesqBlowup.Num.Cert.OT3H.l153_all⟩,
                    List.forall_mem_cons.mpr ⟨⟨ch_l154_ok, BoussinesqBlowup.Num.Cert.OT3H.l154_all⟩,
                      List.forall_mem_cons.mpr ⟨⟨ch_e155_ok,
                        BoussinesqBlowup.Num.Cert.OT3H.e155_all⟩,
      List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- Every positive OT3H chunk passes `posOK`: the landing slope is positive on it. -/
theorem pos_all : ∀ ch ∈ posChunks, ch.posOK = true := by
  unfold posChunks
  exact List.forall_mem_cons.mpr ⟨BoussinesqBlowup.Num.Cert.OT3H.ch_i00_pos,
      List.forall_mem_cons.mpr ⟨BoussinesqBlowup.Num.Cert.OT3H.ch_i01_pos,
        List.forall_mem_cons.mpr ⟨BoussinesqBlowup.Num.Cert.OT3H.ch_i02_pos,
          List.forall_mem_cons.mpr ⟨BoussinesqBlowup.Num.Cert.OT3H.ch_i03_pos,
            List.forall_mem_cons.mpr ⟨BoussinesqBlowup.Num.Cert.OT3H.ch_i04_pos,
              List.forall_mem_cons.mpr ⟨BoussinesqBlowup.Num.Cert.OT3H.ch_i05_pos,
                List.forall_mem_cons.mpr ⟨BoussinesqBlowup.Num.Cert.OT3H.ch_i06_pos,
                  List.forall_mem_cons.mpr ⟨BoussinesqBlowup.Num.Cert.OT3H.ch_i07_pos,
                    List.forall_mem_cons.mpr ⟨BoussinesqBlowup.Num.Cert.OT3H.ch_i08_pos,
                      List.forall_mem_cons.mpr ⟨BoussinesqBlowup.Num.Cert.OT3H.ch_i09_pos,
                        List.forall_mem_cons.mpr ⟨BoussinesqBlowup.Num.Cert.OT3H.ch_i10_pos,
                          List.forall_mem_cons.mpr ⟨BoussinesqBlowup.Num.Cert.OT3H.ch_i11_pos,
                            List.forall_mem_cons.mpr ⟨BoussinesqBlowup.Num.Cert.OT3H.ch_i12_pos,
                              List.forall_mem_cons.mpr ⟨BoussinesqBlowup.Num.Cert.OT3H.ch_i13_pos,
                                List.forall_mem_cons.mpr ⟨BoussinesqBlowup.Num.Cert.OT3H.ch_i14_pos,
                                  List.forall_mem_cons.mpr
                                  ⟨BoussinesqBlowup.Num.Cert.OT3H.ch_p140_pos,
                                    List.forall_mem_cons.mpr
                                    ⟨BoussinesqBlowup.Num.Cert.OT3H.ch_p145_pos,
                                      List.forall_mem_cons.mpr
                                      ⟨BoussinesqBlowup.Num.Cert.OT3H.ch_p148_pos,
                                        List.forall_mem_cons.mpr
                                        ⟨BoussinesqBlowup.Num.Cert.OT3H.ch_p150_pos,
                                          List.forall_mem_cons.mpr
                                          ⟨BoussinesqBlowup.Num.Cert.OT3H.ch_p1505_pos,
                                            List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- Every landing OT3H chunk passes `landOK`: `C`, `Φ` and `β - 1` meet W3, W1 and W9. -/
theorem land_all : ∀ ch ∈ landChunks, ch.landOK hTab = true := by
  unfold landChunks
  exact List.forall_mem_cons.mpr ⟨BoussinesqBlowup.Num.Cert.OT3H.ch_l151_land,
      List.forall_mem_cons.mpr ⟨BoussinesqBlowup.Num.Cert.OT3H.ch_l152_land,
        List.forall_mem_cons.mpr ⟨BoussinesqBlowup.Num.Cert.OT3H.ch_l153_land,
          List.forall_mem_cons.mpr ⟨BoussinesqBlowup.Num.Cert.OT3H.ch_l154_land,
            List.forall_mem_nil _⟩⟩⟩⟩

/-- The undressed sub-box certificate SB0, `ψ₀ c₀ ∈ [0, 1/800]`. -/
@[expose] def sb0 : SubBoxCert :=
  { pre := pre, thetaChunks := thetaChunks, posChunks := posChunks, landChunks := landChunks,
    negChunk := BoussinesqBlowup.Num.Cert.OT3H.ch_e155 }

/-- Sub-box SB0 passes every check of `SubBoxCert.Valid`. -/
theorem sb0_ok : sb0.Valid hTab where
  pre := pre_ok
  θcov := theta_cov
  pcov := pos_cov
  lcov := land_cov
  n155 := n155
  chunks := chunks_all
  pos := pos_all
  neg := BoussinesqBlowup.Num.Cert.OT3H.ch_e155_neg
  land := land_all

end BoussinesqBlowup.Num.Cert.SubBox0
