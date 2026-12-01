/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.Data.Rows0Part0
public import NavierStokes.Nonuniqueness.EvenResidual.Data.Rows0Part1
public import NavierStokes.Nonuniqueness.EvenResidual.Data.Rows0Part2
public import NavierStokes.Nonuniqueness.EvenResidual.Data.Rows1Part0
public import NavierStokes.Nonuniqueness.EvenResidual.Data.Rows1Part1
public import NavierStokes.Nonuniqueness.EvenResidual.Data.Rows1Part2
public import NavierStokes.Nonuniqueness.EvenResidual.Data.Rows2Part0
public import NavierStokes.Nonuniqueness.EvenResidual.Data.Rows2Part1
public import NavierStokes.Nonuniqueness.EvenResidual.Data.Rows2Part2
public import NavierStokes.Nonuniqueness.EvenResidual.Data.Rows3Part0
public import NavierStokes.Nonuniqueness.EvenResidual.Data.Rows3Part1
public import NavierStokes.Nonuniqueness.EvenResidual.Data.Rows3Part2
public import NavierStokes.Nonuniqueness.EvenResidual.Data.PRows0Part0
public import NavierStokes.Nonuniqueness.EvenResidual.Data.PRows0Part1
public import NavierStokes.Nonuniqueness.EvenResidual.Data.PRows0Part2
public import NavierStokes.Nonuniqueness.EvenResidual.Data.PRows1Part0
public import NavierStokes.Nonuniqueness.EvenResidual.Data.PRows1Part1
public import NavierStokes.Nonuniqueness.EvenResidual.Data.PRows1Part2
public import NavierStokes.Nonuniqueness.EvenResidual.Data.PRows2Part0
public import NavierStokes.Nonuniqueness.EvenResidual.Data.PRows2Part1
public import NavierStokes.Nonuniqueness.EvenResidual.Data.PRows2Part2
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.Bound.Init
import Mathlib.Tactic.Finiteness.Attr
import Mathlib.Tactic.SetLike

-- Private compiled producers used by nat_literal_priv% while elaborating these tables.
meta import NavierStokes.Nonuniqueness.EvenResidual.Data.Rows0Part0 -- shake: keep
meta import NavierStokes.Nonuniqueness.EvenResidual.Data.Rows0Part1 -- shake: keep
meta import NavierStokes.Nonuniqueness.EvenResidual.Data.Rows0Part2 -- shake: keep
meta import NavierStokes.Nonuniqueness.EvenResidual.Data.Rows1Part0 -- shake: keep
meta import NavierStokes.Nonuniqueness.EvenResidual.Data.Rows1Part1 -- shake: keep
meta import NavierStokes.Nonuniqueness.EvenResidual.Data.Rows1Part2 -- shake: keep
meta import NavierStokes.Nonuniqueness.EvenResidual.Data.Rows2Part0 -- shake: keep
meta import NavierStokes.Nonuniqueness.EvenResidual.Data.Rows2Part1 -- shake: keep
meta import NavierStokes.Nonuniqueness.EvenResidual.Data.Rows2Part2 -- shake: keep
meta import NavierStokes.Nonuniqueness.EvenResidual.Data.Rows3Part0 -- shake: keep
meta import NavierStokes.Nonuniqueness.EvenResidual.Data.Rows3Part1 -- shake: keep
meta import NavierStokes.Nonuniqueness.EvenResidual.Data.Rows3Part2 -- shake: keep
meta import NavierStokes.Nonuniqueness.EvenResidual.Data.PRows0Part0 -- shake: keep
meta import NavierStokes.Nonuniqueness.EvenResidual.Data.PRows0Part1 -- shake: keep
meta import NavierStokes.Nonuniqueness.EvenResidual.Data.PRows0Part2 -- shake: keep
meta import NavierStokes.Nonuniqueness.EvenResidual.Data.PRows1Part0 -- shake: keep
meta import NavierStokes.Nonuniqueness.EvenResidual.Data.PRows1Part1 -- shake: keep
meta import NavierStokes.Nonuniqueness.EvenResidual.Data.PRows1Part2 -- shake: keep
meta import NavierStokes.Nonuniqueness.EvenResidual.Data.PRows2Part0 -- shake: keep
meta import NavierStokes.Nonuniqueness.EvenResidual.Data.PRows2Part1 -- shake: keep
meta import NavierStokes.Nonuniqueness.EvenResidual.Data.PRows2Part2 -- shake: keep
import CAS.Numerics.PackedListComb -- shake: keep
meta import CAS.Numerics.PackedListComb -- shake: keep

/-!
# The data rows of the even residual kernel as lists

The stored data rows of the seven sources, each list from the last row, and their sums computed
during elaboration. Written by `Computation/EvenResidual/even-residual-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics

/-- The data rows of the source `0` (the radial coefficients) from the last. -/
def evData0 : List ℕ :=
  [evRow0_299, evRow0_298, evRow0_297, evRow0_296, evRow0_295, evRow0_294, evRow0_293, evRow0_292,
    evRow0_291, evRow0_290, evRow0_289, evRow0_288, evRow0_287, evRow0_286, evRow0_285, evRow0_284,
    evRow0_283, evRow0_282, evRow0_281, evRow0_280, evRow0_279, evRow0_278, evRow0_277, evRow0_276,
    evRow0_275, evRow0_274, evRow0_273, evRow0_272, evRow0_271, evRow0_270, evRow0_269, evRow0_268,
    evRow0_267, evRow0_266, evRow0_265, evRow0_264, evRow0_263, evRow0_262, evRow0_261, evRow0_260,
    evRow0_259, evRow0_258, evRow0_257, evRow0_256, evRow0_255, evRow0_254, evRow0_253, evRow0_252,
    evRow0_251, evRow0_250, evRow0_249, evRow0_248, evRow0_247, evRow0_246, evRow0_245, evRow0_244,
    evRow0_243, evRow0_242, evRow0_241, evRow0_240, evRow0_239, evRow0_238, evRow0_237, evRow0_236,
    evRow0_235, evRow0_234, evRow0_233, evRow0_232, evRow0_231, evRow0_230, evRow0_229, evRow0_228,
    evRow0_227, evRow0_226, evRow0_225, evRow0_224, evRow0_223, evRow0_222, evRow0_221, evRow0_220,
    evRow0_219, evRow0_218, evRow0_217, evRow0_216, evRow0_215, evRow0_214, evRow0_213, evRow0_212,
    evRow0_211, evRow0_210, evRow0_209, evRow0_208, evRow0_207, evRow0_206, evRow0_205, evRow0_204,
    evRow0_203, evRow0_202, evRow0_201, evRow0_200, evRow0_199, evRow0_198, evRow0_197, evRow0_196,
    evRow0_195, evRow0_194, evRow0_193, evRow0_192, evRow0_191, evRow0_190, evRow0_189, evRow0_188,
    evRow0_187, evRow0_186, evRow0_185, evRow0_184, evRow0_183, evRow0_182, evRow0_181, evRow0_180,
    evRow0_179, evRow0_178, evRow0_177, evRow0_176, evRow0_175, evRow0_174, evRow0_173, evRow0_172,
    evRow0_171, evRow0_170, evRow0_169, evRow0_168, evRow0_167, evRow0_166, evRow0_165, evRow0_164,
    evRow0_163, evRow0_162, evRow0_161, evRow0_160, evRow0_159, evRow0_158, evRow0_157, evRow0_156,
    evRow0_155, evRow0_154, evRow0_153, evRow0_152, evRow0_151, evRow0_150, evRow0_149, evRow0_148,
    evRow0_147, evRow0_146, evRow0_145, evRow0_144, evRow0_143, evRow0_142, evRow0_141, evRow0_140,
    evRow0_139, evRow0_138, evRow0_137, evRow0_136, evRow0_135, evRow0_134, evRow0_133, evRow0_132,
    evRow0_131, evRow0_130, evRow0_129, evRow0_128, evRow0_127, evRow0_126, evRow0_125, evRow0_124,
    evRow0_123, evRow0_122, evRow0_121, evRow0_120, evRow0_119, evRow0_118, evRow0_117, evRow0_116,
    evRow0_115, evRow0_114, evRow0_113, evRow0_112, evRow0_111, evRow0_110, evRow0_109, evRow0_108,
    evRow0_107, evRow0_106, evRow0_105, evRow0_104, evRow0_103, evRow0_102, evRow0_101, evRow0_100,
    evRow0_99, evRow0_98, evRow0_97, evRow0_96, evRow0_95, evRow0_94, evRow0_93, evRow0_92,
    evRow0_91, evRow0_90, evRow0_89, evRow0_88, evRow0_87, evRow0_86, evRow0_85, evRow0_84,
    evRow0_83, evRow0_82, evRow0_81, evRow0_80, evRow0_79, evRow0_78, evRow0_77, evRow0_76,
    evRow0_75, evRow0_74, evRow0_73, evRow0_72, evRow0_71, evRow0_70, evRow0_69, evRow0_68,
    evRow0_67, evRow0_66, evRow0_65, evRow0_64, evRow0_63, evRow0_62, evRow0_61, evRow0_60,
    evRow0_59, evRow0_58, evRow0_57, evRow0_56, evRow0_55, evRow0_54, evRow0_53, evRow0_52,
    evRow0_51, evRow0_50, evRow0_49, evRow0_48, evRow0_47, evRow0_46, evRow0_45, evRow0_44,
    evRow0_43, evRow0_42, evRow0_41, evRow0_40, evRow0_39, evRow0_38, evRow0_37, evRow0_36,
    evRow0_35, evRow0_34, evRow0_33, evRow0_32, evRow0_31, evRow0_30, evRow0_29, evRow0_28,
    evRow0_27, evRow0_26, evRow0_25, evRow0_24, evRow0_23, evRow0_22, evRow0_21, evRow0_20,
    evRow0_19, evRow0_18, evRow0_17, evRow0_16, evRow0_15, evRow0_14, evRow0_13, evRow0_12,
    evRow0_11, evRow0_10, evRow0_9, evRow0_8, evRow0_7, evRow0_6, evRow0_5, evRow0_4, evRow0_3,
    evRow0_2, evRow0_1, evRow0_0]

/-- The sum of the data rows of the source `0`. -/
def evDataSum0 : ℕ :=
  nat_literal_priv% (listRowSum evData0)

/-- The data rows of the source `1` (the doubled polar stencil) from the last. -/
def evData1 : List ℕ :=
  [evRow1_300, evRow1_299, evRow1_298, evRow1_297, evRow1_296, evRow1_295, evRow1_294, evRow1_293,
    evRow1_292, evRow1_291, evRow1_290, evRow1_289, evRow1_288, evRow1_287, evRow1_286, evRow1_285,
    evRow1_284, evRow1_283, evRow1_282, evRow1_281, evRow1_280, evRow1_279, evRow1_278, evRow1_277,
    evRow1_276, evRow1_275, evRow1_274, evRow1_273, evRow1_272, evRow1_271, evRow1_270, evRow1_269,
    evRow1_268, evRow1_267, evRow1_266, evRow1_265, evRow1_264, evRow1_263, evRow1_262, evRow1_261,
    evRow1_260, evRow1_259, evRow1_258, evRow1_257, evRow1_256, evRow1_255, evRow1_254, evRow1_253,
    evRow1_252, evRow1_251, evRow1_250, evRow1_249, evRow1_248, evRow1_247, evRow1_246, evRow1_245,
    evRow1_244, evRow1_243, evRow1_242, evRow1_241, evRow1_240, evRow1_239, evRow1_238, evRow1_237,
    evRow1_236, evRow1_235, evRow1_234, evRow1_233, evRow1_232, evRow1_231, evRow1_230, evRow1_229,
    evRow1_228, evRow1_227, evRow1_226, evRow1_225, evRow1_224, evRow1_223, evRow1_222, evRow1_221,
    evRow1_220, evRow1_219, evRow1_218, evRow1_217, evRow1_216, evRow1_215, evRow1_214, evRow1_213,
    evRow1_212, evRow1_211, evRow1_210, evRow1_209, evRow1_208, evRow1_207, evRow1_206, evRow1_205,
    evRow1_204, evRow1_203, evRow1_202, evRow1_201, evRow1_200, evRow1_199, evRow1_198, evRow1_197,
    evRow1_196, evRow1_195, evRow1_194, evRow1_193, evRow1_192, evRow1_191, evRow1_190, evRow1_189,
    evRow1_188, evRow1_187, evRow1_186, evRow1_185, evRow1_184, evRow1_183, evRow1_182, evRow1_181,
    evRow1_180, evRow1_179, evRow1_178, evRow1_177, evRow1_176, evRow1_175, evRow1_174, evRow1_173,
    evRow1_172, evRow1_171, evRow1_170, evRow1_169, evRow1_168, evRow1_167, evRow1_166, evRow1_165,
    evRow1_164, evRow1_163, evRow1_162, evRow1_161, evRow1_160, evRow1_159, evRow1_158, evRow1_157,
    evRow1_156, evRow1_155, evRow1_154, evRow1_153, evRow1_152, evRow1_151, evRow1_150, evRow1_149,
    evRow1_148, evRow1_147, evRow1_146, evRow1_145, evRow1_144, evRow1_143, evRow1_142, evRow1_141,
    evRow1_140, evRow1_139, evRow1_138, evRow1_137, evRow1_136, evRow1_135, evRow1_134, evRow1_133,
    evRow1_132, evRow1_131, evRow1_130, evRow1_129, evRow1_128, evRow1_127, evRow1_126, evRow1_125,
    evRow1_124, evRow1_123, evRow1_122, evRow1_121, evRow1_120, evRow1_119, evRow1_118, evRow1_117,
    evRow1_116, evRow1_115, evRow1_114, evRow1_113, evRow1_112, evRow1_111, evRow1_110, evRow1_109,
    evRow1_108, evRow1_107, evRow1_106, evRow1_105, evRow1_104, evRow1_103, evRow1_102, evRow1_101,
    evRow1_100, evRow1_99, evRow1_98, evRow1_97, evRow1_96, evRow1_95, evRow1_94, evRow1_93,
    evRow1_92, evRow1_91, evRow1_90, evRow1_89, evRow1_88, evRow1_87, evRow1_86, evRow1_85,
    evRow1_84, evRow1_83, evRow1_82, evRow1_81, evRow1_80, evRow1_79, evRow1_78, evRow1_77,
    evRow1_76, evRow1_75, evRow1_74, evRow1_73, evRow1_72, evRow1_71, evRow1_70, evRow1_69,
    evRow1_68, evRow1_67, evRow1_66, evRow1_65, evRow1_64, evRow1_63, evRow1_62, evRow1_61,
    evRow1_60, evRow1_59, evRow1_58, evRow1_57, evRow1_56, evRow1_55, evRow1_54, evRow1_53,
    evRow1_52, evRow1_51, evRow1_50, evRow1_49, evRow1_48, evRow1_47, evRow1_46, evRow1_45,
    evRow1_44, evRow1_43, evRow1_42, evRow1_41, evRow1_40, evRow1_39, evRow1_38, evRow1_37,
    evRow1_36, evRow1_35, evRow1_34, evRow1_33, evRow1_32, evRow1_31, evRow1_30, evRow1_29,
    evRow1_28, evRow1_27, evRow1_26, evRow1_25, evRow1_24, evRow1_23, evRow1_22, evRow1_21,
    evRow1_20, evRow1_19, evRow1_18, evRow1_17, evRow1_16, evRow1_15, evRow1_14, evRow1_13,
    evRow1_12, evRow1_11, evRow1_10, evRow1_9, evRow1_8, evRow1_7, evRow1_6, evRow1_5, evRow1_4,
    evRow1_3, evRow1_2, evRow1_1, evRow1_0]

/-- The sum of the data rows of the source `1`. -/
def evDataSum1 : ℕ :=
  nat_literal_priv% (listRowSum evData1)

/-- The data rows of the source `2` (the swirl coefficients) from the last. -/
def evData2 : List ℕ :=
  [evRow2_299, evRow2_298, evRow2_297, evRow2_296, evRow2_295, evRow2_294, evRow2_293, evRow2_292,
    evRow2_291, evRow2_290, evRow2_289, evRow2_288, evRow2_287, evRow2_286, evRow2_285, evRow2_284,
    evRow2_283, evRow2_282, evRow2_281, evRow2_280, evRow2_279, evRow2_278, evRow2_277, evRow2_276,
    evRow2_275, evRow2_274, evRow2_273, evRow2_272, evRow2_271, evRow2_270, evRow2_269, evRow2_268,
    evRow2_267, evRow2_266, evRow2_265, evRow2_264, evRow2_263, evRow2_262, evRow2_261, evRow2_260,
    evRow2_259, evRow2_258, evRow2_257, evRow2_256, evRow2_255, evRow2_254, evRow2_253, evRow2_252,
    evRow2_251, evRow2_250, evRow2_249, evRow2_248, evRow2_247, evRow2_246, evRow2_245, evRow2_244,
    evRow2_243, evRow2_242, evRow2_241, evRow2_240, evRow2_239, evRow2_238, evRow2_237, evRow2_236,
    evRow2_235, evRow2_234, evRow2_233, evRow2_232, evRow2_231, evRow2_230, evRow2_229, evRow2_228,
    evRow2_227, evRow2_226, evRow2_225, evRow2_224, evRow2_223, evRow2_222, evRow2_221, evRow2_220,
    evRow2_219, evRow2_218, evRow2_217, evRow2_216, evRow2_215, evRow2_214, evRow2_213, evRow2_212,
    evRow2_211, evRow2_210, evRow2_209, evRow2_208, evRow2_207, evRow2_206, evRow2_205, evRow2_204,
    evRow2_203, evRow2_202, evRow2_201, evRow2_200, evRow2_199, evRow2_198, evRow2_197, evRow2_196,
    evRow2_195, evRow2_194, evRow2_193, evRow2_192, evRow2_191, evRow2_190, evRow2_189, evRow2_188,
    evRow2_187, evRow2_186, evRow2_185, evRow2_184, evRow2_183, evRow2_182, evRow2_181, evRow2_180,
    evRow2_179, evRow2_178, evRow2_177, evRow2_176, evRow2_175, evRow2_174, evRow2_173, evRow2_172,
    evRow2_171, evRow2_170, evRow2_169, evRow2_168, evRow2_167, evRow2_166, evRow2_165, evRow2_164,
    evRow2_163, evRow2_162, evRow2_161, evRow2_160, evRow2_159, evRow2_158, evRow2_157, evRow2_156,
    evRow2_155, evRow2_154, evRow2_153, evRow2_152, evRow2_151, evRow2_150, evRow2_149, evRow2_148,
    evRow2_147, evRow2_146, evRow2_145, evRow2_144, evRow2_143, evRow2_142, evRow2_141, evRow2_140,
    evRow2_139, evRow2_138, evRow2_137, evRow2_136, evRow2_135, evRow2_134, evRow2_133, evRow2_132,
    evRow2_131, evRow2_130, evRow2_129, evRow2_128, evRow2_127, evRow2_126, evRow2_125, evRow2_124,
    evRow2_123, evRow2_122, evRow2_121, evRow2_120, evRow2_119, evRow2_118, evRow2_117, evRow2_116,
    evRow2_115, evRow2_114, evRow2_113, evRow2_112, evRow2_111, evRow2_110, evRow2_109, evRow2_108,
    evRow2_107, evRow2_106, evRow2_105, evRow2_104, evRow2_103, evRow2_102, evRow2_101, evRow2_100,
    evRow2_99, evRow2_98, evRow2_97, evRow2_96, evRow2_95, evRow2_94, evRow2_93, evRow2_92,
    evRow2_91, evRow2_90, evRow2_89, evRow2_88, evRow2_87, evRow2_86, evRow2_85, evRow2_84,
    evRow2_83, evRow2_82, evRow2_81, evRow2_80, evRow2_79, evRow2_78, evRow2_77, evRow2_76,
    evRow2_75, evRow2_74, evRow2_73, evRow2_72, evRow2_71, evRow2_70, evRow2_69, evRow2_68,
    evRow2_67, evRow2_66, evRow2_65, evRow2_64, evRow2_63, evRow2_62, evRow2_61, evRow2_60,
    evRow2_59, evRow2_58, evRow2_57, evRow2_56, evRow2_55, evRow2_54, evRow2_53, evRow2_52,
    evRow2_51, evRow2_50, evRow2_49, evRow2_48, evRow2_47, evRow2_46, evRow2_45, evRow2_44,
    evRow2_43, evRow2_42, evRow2_41, evRow2_40, evRow2_39, evRow2_38, evRow2_37, evRow2_36,
    evRow2_35, evRow2_34, evRow2_33, evRow2_32, evRow2_31, evRow2_30, evRow2_29, evRow2_28,
    evRow2_27, evRow2_26, evRow2_25, evRow2_24, evRow2_23, evRow2_22, evRow2_21, evRow2_20,
    evRow2_19, evRow2_18, evRow2_17, evRow2_16, evRow2_15, evRow2_14, evRow2_13, evRow2_12,
    evRow2_11, evRow2_10, evRow2_9, evRow2_8, evRow2_7, evRow2_6, evRow2_5, evRow2_4, evRow2_3,
    evRow2_2, evRow2_1, evRow2_0]

/-- The sum of the data rows of the source `2`. -/
def evDataSum2 : ℕ :=
  nat_literal_priv% (listRowSum evData2)

/-- The data rows of the source `3` (the paper pressure) from the last. -/
def evData3 : List ℕ :=
  [evRow3_299, evRow3_298, evRow3_297, evRow3_296, evRow3_295, evRow3_294, evRow3_293, evRow3_292,
    evRow3_291, evRow3_290, evRow3_289, evRow3_288, evRow3_287, evRow3_286, evRow3_285, evRow3_284,
    evRow3_283, evRow3_282, evRow3_281, evRow3_280, evRow3_279, evRow3_278, evRow3_277, evRow3_276,
    evRow3_275, evRow3_274, evRow3_273, evRow3_272, evRow3_271, evRow3_270, evRow3_269, evRow3_268,
    evRow3_267, evRow3_266, evRow3_265, evRow3_264, evRow3_263, evRow3_262, evRow3_261, evRow3_260,
    evRow3_259, evRow3_258, evRow3_257, evRow3_256, evRow3_255, evRow3_254, evRow3_253, evRow3_252,
    evRow3_251, evRow3_250, evRow3_249, evRow3_248, evRow3_247, evRow3_246, evRow3_245, evRow3_244,
    evRow3_243, evRow3_242, evRow3_241, evRow3_240, evRow3_239, evRow3_238, evRow3_237, evRow3_236,
    evRow3_235, evRow3_234, evRow3_233, evRow3_232, evRow3_231, evRow3_230, evRow3_229, evRow3_228,
    evRow3_227, evRow3_226, evRow3_225, evRow3_224, evRow3_223, evRow3_222, evRow3_221, evRow3_220,
    evRow3_219, evRow3_218, evRow3_217, evRow3_216, evRow3_215, evRow3_214, evRow3_213, evRow3_212,
    evRow3_211, evRow3_210, evRow3_209, evRow3_208, evRow3_207, evRow3_206, evRow3_205, evRow3_204,
    evRow3_203, evRow3_202, evRow3_201, evRow3_200, evRow3_199, evRow3_198, evRow3_197, evRow3_196,
    evRow3_195, evRow3_194, evRow3_193, evRow3_192, evRow3_191, evRow3_190, evRow3_189, evRow3_188,
    evRow3_187, evRow3_186, evRow3_185, evRow3_184, evRow3_183, evRow3_182, evRow3_181, evRow3_180,
    evRow3_179, evRow3_178, evRow3_177, evRow3_176, evRow3_175, evRow3_174, evRow3_173, evRow3_172,
    evRow3_171, evRow3_170, evRow3_169, evRow3_168, evRow3_167, evRow3_166, evRow3_165, evRow3_164,
    evRow3_163, evRow3_162, evRow3_161, evRow3_160, evRow3_159, evRow3_158, evRow3_157, evRow3_156,
    evRow3_155, evRow3_154, evRow3_153, evRow3_152, evRow3_151, evRow3_150, evRow3_149, evRow3_148,
    evRow3_147, evRow3_146, evRow3_145, evRow3_144, evRow3_143, evRow3_142, evRow3_141, evRow3_140,
    evRow3_139, evRow3_138, evRow3_137, evRow3_136, evRow3_135, evRow3_134, evRow3_133, evRow3_132,
    evRow3_131, evRow3_130, evRow3_129, evRow3_128, evRow3_127, evRow3_126, evRow3_125, evRow3_124,
    evRow3_123, evRow3_122, evRow3_121, evRow3_120, evRow3_119, evRow3_118, evRow3_117, evRow3_116,
    evRow3_115, evRow3_114, evRow3_113, evRow3_112, evRow3_111, evRow3_110, evRow3_109, evRow3_108,
    evRow3_107, evRow3_106, evRow3_105, evRow3_104, evRow3_103, evRow3_102, evRow3_101, evRow3_100,
    evRow3_99, evRow3_98, evRow3_97, evRow3_96, evRow3_95, evRow3_94, evRow3_93, evRow3_92,
    evRow3_91, evRow3_90, evRow3_89, evRow3_88, evRow3_87, evRow3_86, evRow3_85, evRow3_84,
    evRow3_83, evRow3_82, evRow3_81, evRow3_80, evRow3_79, evRow3_78, evRow3_77, evRow3_76,
    evRow3_75, evRow3_74, evRow3_73, evRow3_72, evRow3_71, evRow3_70, evRow3_69, evRow3_68,
    evRow3_67, evRow3_66, evRow3_65, evRow3_64, evRow3_63, evRow3_62, evRow3_61, evRow3_60,
    evRow3_59, evRow3_58, evRow3_57, evRow3_56, evRow3_55, evRow3_54, evRow3_53, evRow3_52,
    evRow3_51, evRow3_50, evRow3_49, evRow3_48, evRow3_47, evRow3_46, evRow3_45, evRow3_44,
    evRow3_43, evRow3_42, evRow3_41, evRow3_40, evRow3_39, evRow3_38, evRow3_37, evRow3_36,
    evRow3_35, evRow3_34, evRow3_33, evRow3_32, evRow3_31, evRow3_30, evRow3_29, evRow3_28,
    evRow3_27, evRow3_26, evRow3_25, evRow3_24, evRow3_23, evRow3_22, evRow3_21, evRow3_20,
    evRow3_19, evRow3_18, evRow3_17, evRow3_16, evRow3_15, evRow3_14, evRow3_13, evRow3_12,
    evRow3_11, evRow3_10, evRow3_9, evRow3_8, evRow3_7, evRow3_6, evRow3_5, evRow3_4, evRow3_3,
    evRow3_2, evRow3_1, evRow3_0]

/-- The sum of the data rows of the source `3`. -/
def evDataSum3 : ℕ :=
  nat_literal_priv% (listRowSum evData3)

/-- The data rows of the source `4` (the radial component of the table) from the last. -/
def evData4 : List ℕ :=
  [evPRow0_300, evPRow0_299, evPRow0_298, evPRow0_297, evPRow0_296, evPRow0_295, evPRow0_294,
    evPRow0_293, evPRow0_292, evPRow0_291, evPRow0_290, evPRow0_289, evPRow0_288, evPRow0_287,
    evPRow0_286, evPRow0_285, evPRow0_284, evPRow0_283, evPRow0_282, evPRow0_281, evPRow0_280,
    evPRow0_279, evPRow0_278, evPRow0_277, evPRow0_276, evPRow0_275, evPRow0_274, evPRow0_273,
    evPRow0_272, evPRow0_271, evPRow0_270, evPRow0_269, evPRow0_268, evPRow0_267, evPRow0_266,
    evPRow0_265, evPRow0_264, evPRow0_263, evPRow0_262, evPRow0_261, evPRow0_260, evPRow0_259,
    evPRow0_258, evPRow0_257, evPRow0_256, evPRow0_255, evPRow0_254, evPRow0_253, evPRow0_252,
    evPRow0_251, evPRow0_250, evPRow0_249, evPRow0_248, evPRow0_247, evPRow0_246, evPRow0_245,
    evPRow0_244, evPRow0_243, evPRow0_242, evPRow0_241, evPRow0_240, evPRow0_239, evPRow0_238,
    evPRow0_237, evPRow0_236, evPRow0_235, evPRow0_234, evPRow0_233, evPRow0_232, evPRow0_231,
    evPRow0_230, evPRow0_229, evPRow0_228, evPRow0_227, evPRow0_226, evPRow0_225, evPRow0_224,
    evPRow0_223, evPRow0_222, evPRow0_221, evPRow0_220, evPRow0_219, evPRow0_218, evPRow0_217,
    evPRow0_216, evPRow0_215, evPRow0_214, evPRow0_213, evPRow0_212, evPRow0_211, evPRow0_210,
    evPRow0_209, evPRow0_208, evPRow0_207, evPRow0_206, evPRow0_205, evPRow0_204, evPRow0_203,
    evPRow0_202, evPRow0_201, evPRow0_200, evPRow0_199, evPRow0_198, evPRow0_197, evPRow0_196,
    evPRow0_195, evPRow0_194, evPRow0_193, evPRow0_192, evPRow0_191, evPRow0_190, evPRow0_189,
    evPRow0_188, evPRow0_187, evPRow0_186, evPRow0_185, evPRow0_184, evPRow0_183, evPRow0_182,
    evPRow0_181, evPRow0_180, evPRow0_179, evPRow0_178, evPRow0_177, evPRow0_176, evPRow0_175,
    evPRow0_174, evPRow0_173, evPRow0_172, evPRow0_171, evPRow0_170, evPRow0_169, evPRow0_168,
    evPRow0_167, evPRow0_166, evPRow0_165, evPRow0_164, evPRow0_163, evPRow0_162, evPRow0_161,
    evPRow0_160, evPRow0_159, evPRow0_158, evPRow0_157, evPRow0_156, evPRow0_155, evPRow0_154,
    evPRow0_153, evPRow0_152, evPRow0_151, evPRow0_150, evPRow0_149, evPRow0_148, evPRow0_147,
    evPRow0_146, evPRow0_145, evPRow0_144, evPRow0_143, evPRow0_142, evPRow0_141, evPRow0_140,
    evPRow0_139, evPRow0_138, evPRow0_137, evPRow0_136, evPRow0_135, evPRow0_134, evPRow0_133,
    evPRow0_132, evPRow0_131, evPRow0_130, evPRow0_129, evPRow0_128, evPRow0_127, evPRow0_126,
    evPRow0_125, evPRow0_124, evPRow0_123, evPRow0_122, evPRow0_121, evPRow0_120, evPRow0_119,
    evPRow0_118, evPRow0_117, evPRow0_116, evPRow0_115, evPRow0_114, evPRow0_113, evPRow0_112,
    evPRow0_111, evPRow0_110, evPRow0_109, evPRow0_108, evPRow0_107, evPRow0_106, evPRow0_105,
    evPRow0_104, evPRow0_103, evPRow0_102, evPRow0_101, evPRow0_100, evPRow0_99, evPRow0_98,
    evPRow0_97, evPRow0_96, evPRow0_95, evPRow0_94, evPRow0_93, evPRow0_92, evPRow0_91, evPRow0_90,
    evPRow0_89, evPRow0_88, evPRow0_87, evPRow0_86, evPRow0_85, evPRow0_84, evPRow0_83, evPRow0_82,
    evPRow0_81, evPRow0_80, evPRow0_79, evPRow0_78, evPRow0_77, evPRow0_76, evPRow0_75, evPRow0_74,
    evPRow0_73, evPRow0_72, evPRow0_71, evPRow0_70, evPRow0_69, evPRow0_68, evPRow0_67, evPRow0_66,
    evPRow0_65, evPRow0_64, evPRow0_63, evPRow0_62, evPRow0_61, evPRow0_60, evPRow0_59, evPRow0_58,
    evPRow0_57, evPRow0_56, evPRow0_55, evPRow0_54, evPRow0_53, evPRow0_52, evPRow0_51, evPRow0_50,
    evPRow0_49, evPRow0_48, evPRow0_47, evPRow0_46, evPRow0_45, evPRow0_44, evPRow0_43, evPRow0_42,
    evPRow0_41, evPRow0_40, evPRow0_39, evPRow0_38, evPRow0_37, evPRow0_36, evPRow0_35, evPRow0_34,
    evPRow0_33, evPRow0_32, evPRow0_31, evPRow0_30, evPRow0_29, evPRow0_28, evPRow0_27, evPRow0_26,
    evPRow0_25, evPRow0_24, evPRow0_23, evPRow0_22, evPRow0_21, evPRow0_20, evPRow0_19, evPRow0_18,
    evPRow0_17, evPRow0_16, evPRow0_15, evPRow0_14, evPRow0_13, evPRow0_12, evPRow0_11, evPRow0_10,
    evPRow0_9, evPRow0_8, evPRow0_7, evPRow0_6, evPRow0_5, evPRow0_4, evPRow0_3, evPRow0_2,
    evPRow0_1, evPRow0_0]

/-- The sum of the data rows of the source `4`. -/
def evDataSum4 : ℕ :=
  nat_literal_priv% (listRowSum evData4)

/-- The data rows of the source `5` (the polar component of the table) from the last. -/
def evData5 : List ℕ :=
  [evPRow1_300, evPRow1_299, evPRow1_298, evPRow1_297, evPRow1_296, evPRow1_295, evPRow1_294,
    evPRow1_293, evPRow1_292, evPRow1_291, evPRow1_290, evPRow1_289, evPRow1_288, evPRow1_287,
    evPRow1_286, evPRow1_285, evPRow1_284, evPRow1_283, evPRow1_282, evPRow1_281, evPRow1_280,
    evPRow1_279, evPRow1_278, evPRow1_277, evPRow1_276, evPRow1_275, evPRow1_274, evPRow1_273,
    evPRow1_272, evPRow1_271, evPRow1_270, evPRow1_269, evPRow1_268, evPRow1_267, evPRow1_266,
    evPRow1_265, evPRow1_264, evPRow1_263, evPRow1_262, evPRow1_261, evPRow1_260, evPRow1_259,
    evPRow1_258, evPRow1_257, evPRow1_256, evPRow1_255, evPRow1_254, evPRow1_253, evPRow1_252,
    evPRow1_251, evPRow1_250, evPRow1_249, evPRow1_248, evPRow1_247, evPRow1_246, evPRow1_245,
    evPRow1_244, evPRow1_243, evPRow1_242, evPRow1_241, evPRow1_240, evPRow1_239, evPRow1_238,
    evPRow1_237, evPRow1_236, evPRow1_235, evPRow1_234, evPRow1_233, evPRow1_232, evPRow1_231,
    evPRow1_230, evPRow1_229, evPRow1_228, evPRow1_227, evPRow1_226, evPRow1_225, evPRow1_224,
    evPRow1_223, evPRow1_222, evPRow1_221, evPRow1_220, evPRow1_219, evPRow1_218, evPRow1_217,
    evPRow1_216, evPRow1_215, evPRow1_214, evPRow1_213, evPRow1_212, evPRow1_211, evPRow1_210,
    evPRow1_209, evPRow1_208, evPRow1_207, evPRow1_206, evPRow1_205, evPRow1_204, evPRow1_203,
    evPRow1_202, evPRow1_201, evPRow1_200, evPRow1_199, evPRow1_198, evPRow1_197, evPRow1_196,
    evPRow1_195, evPRow1_194, evPRow1_193, evPRow1_192, evPRow1_191, evPRow1_190, evPRow1_189,
    evPRow1_188, evPRow1_187, evPRow1_186, evPRow1_185, evPRow1_184, evPRow1_183, evPRow1_182,
    evPRow1_181, evPRow1_180, evPRow1_179, evPRow1_178, evPRow1_177, evPRow1_176, evPRow1_175,
    evPRow1_174, evPRow1_173, evPRow1_172, evPRow1_171, evPRow1_170, evPRow1_169, evPRow1_168,
    evPRow1_167, evPRow1_166, evPRow1_165, evPRow1_164, evPRow1_163, evPRow1_162, evPRow1_161,
    evPRow1_160, evPRow1_159, evPRow1_158, evPRow1_157, evPRow1_156, evPRow1_155, evPRow1_154,
    evPRow1_153, evPRow1_152, evPRow1_151, evPRow1_150, evPRow1_149, evPRow1_148, evPRow1_147,
    evPRow1_146, evPRow1_145, evPRow1_144, evPRow1_143, evPRow1_142, evPRow1_141, evPRow1_140,
    evPRow1_139, evPRow1_138, evPRow1_137, evPRow1_136, evPRow1_135, evPRow1_134, evPRow1_133,
    evPRow1_132, evPRow1_131, evPRow1_130, evPRow1_129, evPRow1_128, evPRow1_127, evPRow1_126,
    evPRow1_125, evPRow1_124, evPRow1_123, evPRow1_122, evPRow1_121, evPRow1_120, evPRow1_119,
    evPRow1_118, evPRow1_117, evPRow1_116, evPRow1_115, evPRow1_114, evPRow1_113, evPRow1_112,
    evPRow1_111, evPRow1_110, evPRow1_109, evPRow1_108, evPRow1_107, evPRow1_106, evPRow1_105,
    evPRow1_104, evPRow1_103, evPRow1_102, evPRow1_101, evPRow1_100, evPRow1_99, evPRow1_98,
    evPRow1_97, evPRow1_96, evPRow1_95, evPRow1_94, evPRow1_93, evPRow1_92, evPRow1_91, evPRow1_90,
    evPRow1_89, evPRow1_88, evPRow1_87, evPRow1_86, evPRow1_85, evPRow1_84, evPRow1_83, evPRow1_82,
    evPRow1_81, evPRow1_80, evPRow1_79, evPRow1_78, evPRow1_77, evPRow1_76, evPRow1_75, evPRow1_74,
    evPRow1_73, evPRow1_72, evPRow1_71, evPRow1_70, evPRow1_69, evPRow1_68, evPRow1_67, evPRow1_66,
    evPRow1_65, evPRow1_64, evPRow1_63, evPRow1_62, evPRow1_61, evPRow1_60, evPRow1_59, evPRow1_58,
    evPRow1_57, evPRow1_56, evPRow1_55, evPRow1_54, evPRow1_53, evPRow1_52, evPRow1_51, evPRow1_50,
    evPRow1_49, evPRow1_48, evPRow1_47, evPRow1_46, evPRow1_45, evPRow1_44, evPRow1_43, evPRow1_42,
    evPRow1_41, evPRow1_40, evPRow1_39, evPRow1_38, evPRow1_37, evPRow1_36, evPRow1_35, evPRow1_34,
    evPRow1_33, evPRow1_32, evPRow1_31, evPRow1_30, evPRow1_29, evPRow1_28, evPRow1_27, evPRow1_26,
    evPRow1_25, evPRow1_24, evPRow1_23, evPRow1_22, evPRow1_21, evPRow1_20, evPRow1_19, evPRow1_18,
    evPRow1_17, evPRow1_16, evPRow1_15, evPRow1_14, evPRow1_13, evPRow1_12, evPRow1_11, evPRow1_10,
    evPRow1_9, evPRow1_8, evPRow1_7, evPRow1_6, evPRow1_5, evPRow1_4, evPRow1_3, evPRow1_2,
    evPRow1_1, evPRow1_0]

/-- The sum of the data rows of the source `5`. -/
def evDataSum5 : ℕ :=
  nat_literal_priv% (listRowSum evData5)

/-- The data rows of the source `6` (the swirl component of the table) from the last. -/
def evData6 : List ℕ :=
  [evPRow2_300, evPRow2_299, evPRow2_298, evPRow2_297, evPRow2_296, evPRow2_295, evPRow2_294,
    evPRow2_293, evPRow2_292, evPRow2_291, evPRow2_290, evPRow2_289, evPRow2_288, evPRow2_287,
    evPRow2_286, evPRow2_285, evPRow2_284, evPRow2_283, evPRow2_282, evPRow2_281, evPRow2_280,
    evPRow2_279, evPRow2_278, evPRow2_277, evPRow2_276, evPRow2_275, evPRow2_274, evPRow2_273,
    evPRow2_272, evPRow2_271, evPRow2_270, evPRow2_269, evPRow2_268, evPRow2_267, evPRow2_266,
    evPRow2_265, evPRow2_264, evPRow2_263, evPRow2_262, evPRow2_261, evPRow2_260, evPRow2_259,
    evPRow2_258, evPRow2_257, evPRow2_256, evPRow2_255, evPRow2_254, evPRow2_253, evPRow2_252,
    evPRow2_251, evPRow2_250, evPRow2_249, evPRow2_248, evPRow2_247, evPRow2_246, evPRow2_245,
    evPRow2_244, evPRow2_243, evPRow2_242, evPRow2_241, evPRow2_240, evPRow2_239, evPRow2_238,
    evPRow2_237, evPRow2_236, evPRow2_235, evPRow2_234, evPRow2_233, evPRow2_232, evPRow2_231,
    evPRow2_230, evPRow2_229, evPRow2_228, evPRow2_227, evPRow2_226, evPRow2_225, evPRow2_224,
    evPRow2_223, evPRow2_222, evPRow2_221, evPRow2_220, evPRow2_219, evPRow2_218, evPRow2_217,
    evPRow2_216, evPRow2_215, evPRow2_214, evPRow2_213, evPRow2_212, evPRow2_211, evPRow2_210,
    evPRow2_209, evPRow2_208, evPRow2_207, evPRow2_206, evPRow2_205, evPRow2_204, evPRow2_203,
    evPRow2_202, evPRow2_201, evPRow2_200, evPRow2_199, evPRow2_198, evPRow2_197, evPRow2_196,
    evPRow2_195, evPRow2_194, evPRow2_193, evPRow2_192, evPRow2_191, evPRow2_190, evPRow2_189,
    evPRow2_188, evPRow2_187, evPRow2_186, evPRow2_185, evPRow2_184, evPRow2_183, evPRow2_182,
    evPRow2_181, evPRow2_180, evPRow2_179, evPRow2_178, evPRow2_177, evPRow2_176, evPRow2_175,
    evPRow2_174, evPRow2_173, evPRow2_172, evPRow2_171, evPRow2_170, evPRow2_169, evPRow2_168,
    evPRow2_167, evPRow2_166, evPRow2_165, evPRow2_164, evPRow2_163, evPRow2_162, evPRow2_161,
    evPRow2_160, evPRow2_159, evPRow2_158, evPRow2_157, evPRow2_156, evPRow2_155, evPRow2_154,
    evPRow2_153, evPRow2_152, evPRow2_151, evPRow2_150, evPRow2_149, evPRow2_148, evPRow2_147,
    evPRow2_146, evPRow2_145, evPRow2_144, evPRow2_143, evPRow2_142, evPRow2_141, evPRow2_140,
    evPRow2_139, evPRow2_138, evPRow2_137, evPRow2_136, evPRow2_135, evPRow2_134, evPRow2_133,
    evPRow2_132, evPRow2_131, evPRow2_130, evPRow2_129, evPRow2_128, evPRow2_127, evPRow2_126,
    evPRow2_125, evPRow2_124, evPRow2_123, evPRow2_122, evPRow2_121, evPRow2_120, evPRow2_119,
    evPRow2_118, evPRow2_117, evPRow2_116, evPRow2_115, evPRow2_114, evPRow2_113, evPRow2_112,
    evPRow2_111, evPRow2_110, evPRow2_109, evPRow2_108, evPRow2_107, evPRow2_106, evPRow2_105,
    evPRow2_104, evPRow2_103, evPRow2_102, evPRow2_101, evPRow2_100, evPRow2_99, evPRow2_98,
    evPRow2_97, evPRow2_96, evPRow2_95, evPRow2_94, evPRow2_93, evPRow2_92, evPRow2_91, evPRow2_90,
    evPRow2_89, evPRow2_88, evPRow2_87, evPRow2_86, evPRow2_85, evPRow2_84, evPRow2_83, evPRow2_82,
    evPRow2_81, evPRow2_80, evPRow2_79, evPRow2_78, evPRow2_77, evPRow2_76, evPRow2_75, evPRow2_74,
    evPRow2_73, evPRow2_72, evPRow2_71, evPRow2_70, evPRow2_69, evPRow2_68, evPRow2_67, evPRow2_66,
    evPRow2_65, evPRow2_64, evPRow2_63, evPRow2_62, evPRow2_61, evPRow2_60, evPRow2_59, evPRow2_58,
    evPRow2_57, evPRow2_56, evPRow2_55, evPRow2_54, evPRow2_53, evPRow2_52, evPRow2_51, evPRow2_50,
    evPRow2_49, evPRow2_48, evPRow2_47, evPRow2_46, evPRow2_45, evPRow2_44, evPRow2_43, evPRow2_42,
    evPRow2_41, evPRow2_40, evPRow2_39, evPRow2_38, evPRow2_37, evPRow2_36, evPRow2_35, evPRow2_34,
    evPRow2_33, evPRow2_32, evPRow2_31, evPRow2_30, evPRow2_29, evPRow2_28, evPRow2_27, evPRow2_26,
    evPRow2_25, evPRow2_24, evPRow2_23, evPRow2_22, evPRow2_21, evPRow2_20, evPRow2_19, evPRow2_18,
    evPRow2_17, evPRow2_16, evPRow2_15, evPRow2_14, evPRow2_13, evPRow2_12, evPRow2_11, evPRow2_10,
    evPRow2_9, evPRow2_8, evPRow2_7, evPRow2_6, evPRow2_5, evPRow2_4, evPRow2_3, evPRow2_2,
    evPRow2_1, evPRow2_0]

/-- The sum of the data rows of the source `6`. -/
def evDataSum6 : ℕ :=
  nat_literal_priv% (listRowSum evData6)

end NavierStokes.Nonuniqueness.EvenResidual
