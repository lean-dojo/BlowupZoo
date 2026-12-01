/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualPRows0Part0
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualPRows0Part1
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualPRows0Part2
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualPRows0Part3
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualPRows1Part0
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualPRows1Part1
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualPRows1Part2
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualPRows1Part3
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualPRows2Part0
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualPRows2Part1
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualPRows2Part2
public import NavierStokes.Nonuniqueness.Determinant.Data.ResidualPRows2Part3
public import CAS.Numerics.NatLiteralPrivate

-- Private compiled producers used by nat_literal_priv% while elaborating these tables.
meta import NavierStokes.Nonuniqueness.Determinant.Data.ResidualPRows0Part0 -- shake: keep
meta import NavierStokes.Nonuniqueness.Determinant.Data.ResidualPRows0Part1 -- shake: keep
meta import NavierStokes.Nonuniqueness.Determinant.Data.ResidualPRows0Part2 -- shake: keep
meta import NavierStokes.Nonuniqueness.Determinant.Data.ResidualPRows0Part3 -- shake: keep
meta import NavierStokes.Nonuniqueness.Determinant.Data.ResidualPRows1Part0 -- shake: keep
meta import NavierStokes.Nonuniqueness.Determinant.Data.ResidualPRows1Part1 -- shake: keep
meta import NavierStokes.Nonuniqueness.Determinant.Data.ResidualPRows1Part2 -- shake: keep
meta import NavierStokes.Nonuniqueness.Determinant.Data.ResidualPRows1Part3 -- shake: keep
meta import NavierStokes.Nonuniqueness.Determinant.Data.ResidualPRows2Part0 -- shake: keep
meta import NavierStokes.Nonuniqueness.Determinant.Data.ResidualPRows2Part1 -- shake: keep
meta import NavierStokes.Nonuniqueness.Determinant.Data.ResidualPRows2Part2 -- shake: keep
meta import NavierStokes.Nonuniqueness.Determinant.Data.ResidualPRows2Part3 -- shake: keep
import CAS.Numerics.PackedListComb -- shake: keep
meta import CAS.Numerics.PackedListComb -- shake: keep

/-!
# The subtracted table `P` as data lists

The rows of the three components of `P` (the data sources `4`, `5`, `6` of the residual kernel),
each list from the last row, and their sums computed during elaboration. Written by
`Computation/Determinant/residual-kernel-modules.py`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The rows of the component `0` of `P` from the last. -/
def resData4 : List ℕ :=
  [resPRow0_300, resPRow0_299, resPRow0_298, resPRow0_297, resPRow0_296, resPRow0_295,
    resPRow0_294, resPRow0_293, resPRow0_292, resPRow0_291, resPRow0_290, resPRow0_289,
    resPRow0_288, resPRow0_287, resPRow0_286, resPRow0_285, resPRow0_284, resPRow0_283,
    resPRow0_282, resPRow0_281, resPRow0_280, resPRow0_279, resPRow0_278, resPRow0_277,
    resPRow0_276, resPRow0_275, resPRow0_274, resPRow0_273, resPRow0_272, resPRow0_271,
    resPRow0_270, resPRow0_269, resPRow0_268, resPRow0_267, resPRow0_266, resPRow0_265,
    resPRow0_264, resPRow0_263, resPRow0_262, resPRow0_261, resPRow0_260, resPRow0_259,
    resPRow0_258, resPRow0_257, resPRow0_256, resPRow0_255, resPRow0_254, resPRow0_253,
    resPRow0_252, resPRow0_251, resPRow0_250, resPRow0_249, resPRow0_248, resPRow0_247,
    resPRow0_246, resPRow0_245, resPRow0_244, resPRow0_243, resPRow0_242, resPRow0_241,
    resPRow0_240, resPRow0_239, resPRow0_238, resPRow0_237, resPRow0_236, resPRow0_235,
    resPRow0_234, resPRow0_233, resPRow0_232, resPRow0_231, resPRow0_230, resPRow0_229,
    resPRow0_228, resPRow0_227, resPRow0_226, resPRow0_225, resPRow0_224, resPRow0_223,
    resPRow0_222, resPRow0_221, resPRow0_220, resPRow0_219, resPRow0_218, resPRow0_217,
    resPRow0_216, resPRow0_215, resPRow0_214, resPRow0_213, resPRow0_212, resPRow0_211,
    resPRow0_210, resPRow0_209, resPRow0_208, resPRow0_207, resPRow0_206, resPRow0_205,
    resPRow0_204, resPRow0_203, resPRow0_202, resPRow0_201, resPRow0_200, resPRow0_199,
    resPRow0_198, resPRow0_197, resPRow0_196, resPRow0_195, resPRow0_194, resPRow0_193,
    resPRow0_192, resPRow0_191, resPRow0_190, resPRow0_189, resPRow0_188, resPRow0_187,
    resPRow0_186, resPRow0_185, resPRow0_184, resPRow0_183, resPRow0_182, resPRow0_181,
    resPRow0_180, resPRow0_179, resPRow0_178, resPRow0_177, resPRow0_176, resPRow0_175,
    resPRow0_174, resPRow0_173, resPRow0_172, resPRow0_171, resPRow0_170, resPRow0_169,
    resPRow0_168, resPRow0_167, resPRow0_166, resPRow0_165, resPRow0_164, resPRow0_163,
    resPRow0_162, resPRow0_161, resPRow0_160, resPRow0_159, resPRow0_158, resPRow0_157,
    resPRow0_156, resPRow0_155, resPRow0_154, resPRow0_153, resPRow0_152, resPRow0_151,
    resPRow0_150, resPRow0_149, resPRow0_148, resPRow0_147, resPRow0_146, resPRow0_145,
    resPRow0_144, resPRow0_143, resPRow0_142, resPRow0_141, resPRow0_140, resPRow0_139,
    resPRow0_138, resPRow0_137, resPRow0_136, resPRow0_135, resPRow0_134, resPRow0_133,
    resPRow0_132, resPRow0_131, resPRow0_130, resPRow0_129, resPRow0_128, resPRow0_127,
    resPRow0_126, resPRow0_125, resPRow0_124, resPRow0_123, resPRow0_122, resPRow0_121,
    resPRow0_120, resPRow0_119, resPRow0_118, resPRow0_117, resPRow0_116, resPRow0_115,
    resPRow0_114, resPRow0_113, resPRow0_112, resPRow0_111, resPRow0_110, resPRow0_109,
    resPRow0_108, resPRow0_107, resPRow0_106, resPRow0_105, resPRow0_104, resPRow0_103,
    resPRow0_102, resPRow0_101, resPRow0_100, resPRow0_99, resPRow0_98, resPRow0_97, resPRow0_96,
    resPRow0_95, resPRow0_94, resPRow0_93, resPRow0_92, resPRow0_91, resPRow0_90, resPRow0_89,
    resPRow0_88, resPRow0_87, resPRow0_86, resPRow0_85, resPRow0_84, resPRow0_83, resPRow0_82,
    resPRow0_81, resPRow0_80, resPRow0_79, resPRow0_78, resPRow0_77, resPRow0_76, resPRow0_75,
    resPRow0_74, resPRow0_73, resPRow0_72, resPRow0_71, resPRow0_70, resPRow0_69, resPRow0_68,
    resPRow0_67, resPRow0_66, resPRow0_65, resPRow0_64, resPRow0_63, resPRow0_62, resPRow0_61,
    resPRow0_60, resPRow0_59, resPRow0_58, resPRow0_57, resPRow0_56, resPRow0_55, resPRow0_54,
    resPRow0_53, resPRow0_52, resPRow0_51, resPRow0_50, resPRow0_49, resPRow0_48, resPRow0_47,
    resPRow0_46, resPRow0_45, resPRow0_44, resPRow0_43, resPRow0_42, resPRow0_41, resPRow0_40,
    resPRow0_39, resPRow0_38, resPRow0_37, resPRow0_36, resPRow0_35, resPRow0_34, resPRow0_33,
    resPRow0_32, resPRow0_31, resPRow0_30, resPRow0_29, resPRow0_28, resPRow0_27, resPRow0_26,
    resPRow0_25, resPRow0_24, resPRow0_23, resPRow0_22, resPRow0_21, resPRow0_20, resPRow0_19,
    resPRow0_18, resPRow0_17, resPRow0_16, resPRow0_15, resPRow0_14, resPRow0_13, resPRow0_12,
    resPRow0_11, resPRow0_10, resPRow0_9, resPRow0_8, resPRow0_7, resPRow0_6, resPRow0_5,
    resPRow0_4, resPRow0_3, resPRow0_2, resPRow0_1, resPRow0_0]

/-- The sum of the rows of the component `0` of `P`. -/
def resDataSum4 : ℕ :=
  nat_literal_priv% (listRowSum resData4)

/-- The rows of the component `1` of `P` from the last. -/
def resData5 : List ℕ :=
  [resPRow1_300, resPRow1_299, resPRow1_298, resPRow1_297, resPRow1_296, resPRow1_295,
    resPRow1_294, resPRow1_293, resPRow1_292, resPRow1_291, resPRow1_290, resPRow1_289,
    resPRow1_288, resPRow1_287, resPRow1_286, resPRow1_285, resPRow1_284, resPRow1_283,
    resPRow1_282, resPRow1_281, resPRow1_280, resPRow1_279, resPRow1_278, resPRow1_277,
    resPRow1_276, resPRow1_275, resPRow1_274, resPRow1_273, resPRow1_272, resPRow1_271,
    resPRow1_270, resPRow1_269, resPRow1_268, resPRow1_267, resPRow1_266, resPRow1_265,
    resPRow1_264, resPRow1_263, resPRow1_262, resPRow1_261, resPRow1_260, resPRow1_259,
    resPRow1_258, resPRow1_257, resPRow1_256, resPRow1_255, resPRow1_254, resPRow1_253,
    resPRow1_252, resPRow1_251, resPRow1_250, resPRow1_249, resPRow1_248, resPRow1_247,
    resPRow1_246, resPRow1_245, resPRow1_244, resPRow1_243, resPRow1_242, resPRow1_241,
    resPRow1_240, resPRow1_239, resPRow1_238, resPRow1_237, resPRow1_236, resPRow1_235,
    resPRow1_234, resPRow1_233, resPRow1_232, resPRow1_231, resPRow1_230, resPRow1_229,
    resPRow1_228, resPRow1_227, resPRow1_226, resPRow1_225, resPRow1_224, resPRow1_223,
    resPRow1_222, resPRow1_221, resPRow1_220, resPRow1_219, resPRow1_218, resPRow1_217,
    resPRow1_216, resPRow1_215, resPRow1_214, resPRow1_213, resPRow1_212, resPRow1_211,
    resPRow1_210, resPRow1_209, resPRow1_208, resPRow1_207, resPRow1_206, resPRow1_205,
    resPRow1_204, resPRow1_203, resPRow1_202, resPRow1_201, resPRow1_200, resPRow1_199,
    resPRow1_198, resPRow1_197, resPRow1_196, resPRow1_195, resPRow1_194, resPRow1_193,
    resPRow1_192, resPRow1_191, resPRow1_190, resPRow1_189, resPRow1_188, resPRow1_187,
    resPRow1_186, resPRow1_185, resPRow1_184, resPRow1_183, resPRow1_182, resPRow1_181,
    resPRow1_180, resPRow1_179, resPRow1_178, resPRow1_177, resPRow1_176, resPRow1_175,
    resPRow1_174, resPRow1_173, resPRow1_172, resPRow1_171, resPRow1_170, resPRow1_169,
    resPRow1_168, resPRow1_167, resPRow1_166, resPRow1_165, resPRow1_164, resPRow1_163,
    resPRow1_162, resPRow1_161, resPRow1_160, resPRow1_159, resPRow1_158, resPRow1_157,
    resPRow1_156, resPRow1_155, resPRow1_154, resPRow1_153, resPRow1_152, resPRow1_151,
    resPRow1_150, resPRow1_149, resPRow1_148, resPRow1_147, resPRow1_146, resPRow1_145,
    resPRow1_144, resPRow1_143, resPRow1_142, resPRow1_141, resPRow1_140, resPRow1_139,
    resPRow1_138, resPRow1_137, resPRow1_136, resPRow1_135, resPRow1_134, resPRow1_133,
    resPRow1_132, resPRow1_131, resPRow1_130, resPRow1_129, resPRow1_128, resPRow1_127,
    resPRow1_126, resPRow1_125, resPRow1_124, resPRow1_123, resPRow1_122, resPRow1_121,
    resPRow1_120, resPRow1_119, resPRow1_118, resPRow1_117, resPRow1_116, resPRow1_115,
    resPRow1_114, resPRow1_113, resPRow1_112, resPRow1_111, resPRow1_110, resPRow1_109,
    resPRow1_108, resPRow1_107, resPRow1_106, resPRow1_105, resPRow1_104, resPRow1_103,
    resPRow1_102, resPRow1_101, resPRow1_100, resPRow1_99, resPRow1_98, resPRow1_97, resPRow1_96,
    resPRow1_95, resPRow1_94, resPRow1_93, resPRow1_92, resPRow1_91, resPRow1_90, resPRow1_89,
    resPRow1_88, resPRow1_87, resPRow1_86, resPRow1_85, resPRow1_84, resPRow1_83, resPRow1_82,
    resPRow1_81, resPRow1_80, resPRow1_79, resPRow1_78, resPRow1_77, resPRow1_76, resPRow1_75,
    resPRow1_74, resPRow1_73, resPRow1_72, resPRow1_71, resPRow1_70, resPRow1_69, resPRow1_68,
    resPRow1_67, resPRow1_66, resPRow1_65, resPRow1_64, resPRow1_63, resPRow1_62, resPRow1_61,
    resPRow1_60, resPRow1_59, resPRow1_58, resPRow1_57, resPRow1_56, resPRow1_55, resPRow1_54,
    resPRow1_53, resPRow1_52, resPRow1_51, resPRow1_50, resPRow1_49, resPRow1_48, resPRow1_47,
    resPRow1_46, resPRow1_45, resPRow1_44, resPRow1_43, resPRow1_42, resPRow1_41, resPRow1_40,
    resPRow1_39, resPRow1_38, resPRow1_37, resPRow1_36, resPRow1_35, resPRow1_34, resPRow1_33,
    resPRow1_32, resPRow1_31, resPRow1_30, resPRow1_29, resPRow1_28, resPRow1_27, resPRow1_26,
    resPRow1_25, resPRow1_24, resPRow1_23, resPRow1_22, resPRow1_21, resPRow1_20, resPRow1_19,
    resPRow1_18, resPRow1_17, resPRow1_16, resPRow1_15, resPRow1_14, resPRow1_13, resPRow1_12,
    resPRow1_11, resPRow1_10, resPRow1_9, resPRow1_8, resPRow1_7, resPRow1_6, resPRow1_5,
    resPRow1_4, resPRow1_3, resPRow1_2, resPRow1_1, resPRow1_0]

/-- The sum of the rows of the component `1` of `P`. -/
def resDataSum5 : ℕ :=
  nat_literal_priv% (listRowSum resData5)

/-- The rows of the component `2` of `P` from the last. -/
def resData6 : List ℕ :=
  [resPRow2_300, resPRow2_299, resPRow2_298, resPRow2_297, resPRow2_296, resPRow2_295,
    resPRow2_294, resPRow2_293, resPRow2_292, resPRow2_291, resPRow2_290, resPRow2_289,
    resPRow2_288, resPRow2_287, resPRow2_286, resPRow2_285, resPRow2_284, resPRow2_283,
    resPRow2_282, resPRow2_281, resPRow2_280, resPRow2_279, resPRow2_278, resPRow2_277,
    resPRow2_276, resPRow2_275, resPRow2_274, resPRow2_273, resPRow2_272, resPRow2_271,
    resPRow2_270, resPRow2_269, resPRow2_268, resPRow2_267, resPRow2_266, resPRow2_265,
    resPRow2_264, resPRow2_263, resPRow2_262, resPRow2_261, resPRow2_260, resPRow2_259,
    resPRow2_258, resPRow2_257, resPRow2_256, resPRow2_255, resPRow2_254, resPRow2_253,
    resPRow2_252, resPRow2_251, resPRow2_250, resPRow2_249, resPRow2_248, resPRow2_247,
    resPRow2_246, resPRow2_245, resPRow2_244, resPRow2_243, resPRow2_242, resPRow2_241,
    resPRow2_240, resPRow2_239, resPRow2_238, resPRow2_237, resPRow2_236, resPRow2_235,
    resPRow2_234, resPRow2_233, resPRow2_232, resPRow2_231, resPRow2_230, resPRow2_229,
    resPRow2_228, resPRow2_227, resPRow2_226, resPRow2_225, resPRow2_224, resPRow2_223,
    resPRow2_222, resPRow2_221, resPRow2_220, resPRow2_219, resPRow2_218, resPRow2_217,
    resPRow2_216, resPRow2_215, resPRow2_214, resPRow2_213, resPRow2_212, resPRow2_211,
    resPRow2_210, resPRow2_209, resPRow2_208, resPRow2_207, resPRow2_206, resPRow2_205,
    resPRow2_204, resPRow2_203, resPRow2_202, resPRow2_201, resPRow2_200, resPRow2_199,
    resPRow2_198, resPRow2_197, resPRow2_196, resPRow2_195, resPRow2_194, resPRow2_193,
    resPRow2_192, resPRow2_191, resPRow2_190, resPRow2_189, resPRow2_188, resPRow2_187,
    resPRow2_186, resPRow2_185, resPRow2_184, resPRow2_183, resPRow2_182, resPRow2_181,
    resPRow2_180, resPRow2_179, resPRow2_178, resPRow2_177, resPRow2_176, resPRow2_175,
    resPRow2_174, resPRow2_173, resPRow2_172, resPRow2_171, resPRow2_170, resPRow2_169,
    resPRow2_168, resPRow2_167, resPRow2_166, resPRow2_165, resPRow2_164, resPRow2_163,
    resPRow2_162, resPRow2_161, resPRow2_160, resPRow2_159, resPRow2_158, resPRow2_157,
    resPRow2_156, resPRow2_155, resPRow2_154, resPRow2_153, resPRow2_152, resPRow2_151,
    resPRow2_150, resPRow2_149, resPRow2_148, resPRow2_147, resPRow2_146, resPRow2_145,
    resPRow2_144, resPRow2_143, resPRow2_142, resPRow2_141, resPRow2_140, resPRow2_139,
    resPRow2_138, resPRow2_137, resPRow2_136, resPRow2_135, resPRow2_134, resPRow2_133,
    resPRow2_132, resPRow2_131, resPRow2_130, resPRow2_129, resPRow2_128, resPRow2_127,
    resPRow2_126, resPRow2_125, resPRow2_124, resPRow2_123, resPRow2_122, resPRow2_121,
    resPRow2_120, resPRow2_119, resPRow2_118, resPRow2_117, resPRow2_116, resPRow2_115,
    resPRow2_114, resPRow2_113, resPRow2_112, resPRow2_111, resPRow2_110, resPRow2_109,
    resPRow2_108, resPRow2_107, resPRow2_106, resPRow2_105, resPRow2_104, resPRow2_103,
    resPRow2_102, resPRow2_101, resPRow2_100, resPRow2_99, resPRow2_98, resPRow2_97, resPRow2_96,
    resPRow2_95, resPRow2_94, resPRow2_93, resPRow2_92, resPRow2_91, resPRow2_90, resPRow2_89,
    resPRow2_88, resPRow2_87, resPRow2_86, resPRow2_85, resPRow2_84, resPRow2_83, resPRow2_82,
    resPRow2_81, resPRow2_80, resPRow2_79, resPRow2_78, resPRow2_77, resPRow2_76, resPRow2_75,
    resPRow2_74, resPRow2_73, resPRow2_72, resPRow2_71, resPRow2_70, resPRow2_69, resPRow2_68,
    resPRow2_67, resPRow2_66, resPRow2_65, resPRow2_64, resPRow2_63, resPRow2_62, resPRow2_61,
    resPRow2_60, resPRow2_59, resPRow2_58, resPRow2_57, resPRow2_56, resPRow2_55, resPRow2_54,
    resPRow2_53, resPRow2_52, resPRow2_51, resPRow2_50, resPRow2_49, resPRow2_48, resPRow2_47,
    resPRow2_46, resPRow2_45, resPRow2_44, resPRow2_43, resPRow2_42, resPRow2_41, resPRow2_40,
    resPRow2_39, resPRow2_38, resPRow2_37, resPRow2_36, resPRow2_35, resPRow2_34, resPRow2_33,
    resPRow2_32, resPRow2_31, resPRow2_30, resPRow2_29, resPRow2_28, resPRow2_27, resPRow2_26,
    resPRow2_25, resPRow2_24, resPRow2_23, resPRow2_22, resPRow2_21, resPRow2_20, resPRow2_19,
    resPRow2_18, resPRow2_17, resPRow2_16, resPRow2_15, resPRow2_14, resPRow2_13, resPRow2_12,
    resPRow2_11, resPRow2_10, resPRow2_9, resPRow2_8, resPRow2_7, resPRow2_6, resPRow2_5,
    resPRow2_4, resPRow2_3, resPRow2_2, resPRow2_1, resPRow2_0]

/-- The sum of the rows of the component `2` of `P`. -/
def resDataSum6 : ℕ :=
  nat_literal_priv% (listRowSum resData6)

end NavierStokes.Nonuniqueness.Determinant
