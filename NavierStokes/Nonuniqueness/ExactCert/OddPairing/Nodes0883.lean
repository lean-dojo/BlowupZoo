/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0871
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7064` to `7071` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7064` to `7071`
add?

## The idea

For each of these nodes the kernel computes the rows of the 25 residual tables and of the
weighted velocity of the eigenfunction from the stored coefficients, and tests the stored
value of the node: the form `⟨V, V⟩`, and for every field the forms `⟨R_j, V⟩` and
`⟨T_j, T_j⟩`, each against a stored number with a tolerance, with the caps of the rows. The
stored numbers are floating point values written here as literals; they prove nothing. A
node is two declarations, because the kernel keeps every value that it computes until the
end of a declaration. Each is closed by `cega`, which in the default build has the kernel
evaluate the test.

## Main results

All for one example, the November data.

* `node7064` to `node7071`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7064_first`, `_second` to `node7071_first`, `_second`: the two tests of a
  node.

## Relations

`firstCheck` and `fieldsCheck` are those of `NodeCheck.lean`. The import of an earlier module of
nodes orders the build only: nothing of that module is used here.

## What stays open

That a passed test encloses the integrals in `θ` at the node is not proved in this module.
Written by `Computation/Exact/generate-odd-pairing.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.OddPairing

open CAS.Numerics

/-- The stored value of the node `7064`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7064 : ℕ :=
  consChunk 288 0x7ffffffffffb0b895da359e97ffffffffff709a662a88d4e80000000000758b7eeeaf7e0 <|
  consChunk 288 0x7ffffffffffe363aa567d2e38000000000036c8158c09341800000000002f4b346ea7ac9 <|
  consChunk 288 0x8000000000013a756aa3c7d87fffffffffff940d60c15bbc80000000000217054448be80 <|
  consChunk 288 0x800000000000272bfec9e94a800000000000fb4fd47bfec97ffffffffffee0520bee8729 <|
  consChunk 288 0x8000000000009b8342b24e908000000000004db3475fef637fffffffffff31b9b672302b <|
  consChunk 288 0x800000000000402100018db97fffffffffffa02dd9b1c6967fffffffffffa9660a905415 <|
  consChunk 288 0x80000000000059a6b925a58c7fffffffffff8ba5bad6d1ef8000000000002b3d60b105e5 <|
  consChunk 288 0x8000000000004d025ed74e237fffffffffffd75097fe89118000000000003fd00cf314b3 <|
  consChunk 288 0x8000004f20806145feaa67c080000024163508f81e027ed87fffffffffffdc52f0f6b08b <|
  consChunk 288 0x8000000ad33b1382d84660908000000b468e33f58200bc208000001be632ce7ba8d8b89c <|
  consChunk 288 0x8000000089d04cb6f37e62f0800000037ca33e4a05de32cd80000004e9d6cb89b6b874a5 <|
  consChunk 288 0x80000000d820d19e5ea370f08000000132fe6cb5f151c29580000002143936682b3a5908 <|
  consChunk 288 0x800000002ef7237d637653898000000060e41aeadcc334a7800000001e6c848de97a2dcc <|
  consChunk 288 0x800000003dab28d2fa607a4c80000000033c58b45bcb1eb880000000610cdf0ff585f1ca <|
  consChunk 288 0x80000000271dacc80e83115080000000141fa3704307694e80000000063c788974fddadf <|
  consChunk 288 0x800000000152edb9f392439a800000001c2f07e98ba8e5a58000000004bf1861c099ab42 <|
  consChunk 288 0x8000000000003a5ff176aacd8000000000785143c91553208000000011efc688cbd062d6 <|
  0x80000000002efca8f3afeb8f80000000002c5c8482645e1380000000000000082bebad19

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7064` pass. -/
theorem node7064_first : firstCheck 7064 node7064 = true := by
  cega

/-- The fields `13` to `24` of the node `7064` pass. -/
theorem node7064_second : fieldsCheck 13 12 7064 node7064 = true := by
  cega

/-- The stored value of the node `7065`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7065 : ℕ :=
  consChunk 288 0x7ffffffffffa9fb15a221c7d7ffffffffff64a998bb71eb0800000000007e266b9594af1 <|
  consChunk 288 0x7ffffffffffe0ab0503f695e800000000003b2e4fafa629e8000000000033867b382e9c9 <|
  consChunk 288 0x80000000000158231978c00d7fffffffffff879496de778a8000000000023faa540039b8 <|
  consChunk 288 0x80000000000024ecb33735a880000000000110fb5f0e30867ffffffffffeca5e9d0cb0aa <|
  consChunk 288 0x800000000000a9ad6b5fbb598000000000005577c7f3b1037fffffffffff2475d6e756b5 <|
  consChunk 288 0x80000000000042fad330829d7fffffffffff96d6839171247fffffffffffa5a831fff10c <|
  consChunk 288 0x8000000000005dcf31aec2067fffffffffff82367a124b728000000000002fc40efd1a4e <|
  consChunk 288 0x800000000000528a12a7546c7fffffffffffd79492a9d431800000000000462fcf92dbfb <|
  consChunk 288 0x80000052688097ba5ee729c0800000256154ebaf82bd78c07fffffffffffdc207fbb48e2 <|
  consChunk 288 0x8000000b41838e5c7706bcc08000000bc642e631b8d29e088000001d10cdd23f942b48b8 <|
  consChunk 288 0x8000000090b2eb3189fd87d2800000039eb51083df5ff27780000005235a2bc1f27ab0d8 <|
  consChunk 288 0x80000000e11091cff5c6d36d800000013f233ec7315f16e7800000022c1acd931a517add <|
  consChunk 288 0x80000000311ffc449f6848ef8000000064696a6f9364d09f80000000207f39874913c4db <|
  consChunk 288 0x80000000409ebcc67aba0240800000000350dd801e2c87938000000064eeefffe9f31627 <|
  consChunk 288 0x8000000028719125d35ec7ae8000000015117d131e3950a080000000067433ff7550ef1e <|
  consChunk 288 0x800000000169117a553a7829800000001da3704297d91a488000000004d88ae36d3810fd <|
  consChunk 288 0x8000000000003bb0e7bb31dd80000000007a2c40d4dbcb3980000000127f863833985417 <|
  0x800000000031be437fff5b2e80000000002cc26a3bcda367800000000000000849f240ed

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7065` pass. -/
theorem node7065_first : firstCheck 7065 node7065 = true := by
  cega

/-- The fields `13` to `24` of the node `7065` pass. -/
theorem node7065_second : fieldsCheck 13 12 7065 node7065 = true := by
  cega

/-- The stored value of the node `7066`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7066 : ℕ :=
  consChunk 288 0x7ffffffffffa2d793877c44e7ffffffffff580a9b96c19eb80000000000872e7882e27ec <|
  consChunk 288 0x7ffffffffffddc53ea76a419800000000003fd2f637536d0800000000003804c1270d0c6 <|
  consChunk 288 0x80000000000177ab09a7654a7fffffffffff7a20fc839dd38000000000026a7121d89c3a <|
  consChunk 288 0x8000000000002217acc8fdb680000000000127c983041f6d7ffffffffffeb32d2c325b4f <|
  consChunk 288 0x800000000000b899a1f0084f8000000000005dcca862c51a7fffffffffff1698b344fc68 <|
  consChunk 288 0x80000000000045ebfbcca3567fffffffffff8cd25f69025e7fffffffffffa1f4c9eea60b <|
  consChunk 288 0x80000000000061efabe1476b7fffffffffff785dae09800580000000000034aa5907d086 <|
  consChunk 288 0x800000000000584d12b0b6767fffffffffffd8147e62c92b8000000000004d0c8662bf64 <|
  consChunk 288 0x800000558ccf4af67059f790800000269be3dd4c94de2ef07fffffffffffdc0960453100 <|
  consChunk 288 0x8000000baafb87da711ec1e08000000c4108995ec99f7b7a8000001e2f41c70699875508 <|
  consChunk 288 0x80000000975c4ec8eccb20a280000003bf3b775ed714eea8800000055ac1f8411ab6b9fe <|
  consChunk 288 0x80000000e9a0cc665a195b5d800000014ac001c4b638974380000002431639ac81dc93d5 <|
  consChunk 288 0x8000000033343b13c482afa88000000067c9e2775ff92ef880000000228ad6b4b606592f <|
  consChunk 288 0x80000000437b7d22c54c3aec800000000365c9d69a128c8680000000689f6416246bfad0 <|
  consChunk 288 0x8000000029af6d984110a4388000000015fa804d793254388000000006aab86fbec73822 <|
  consChunk 288 0x80000000017ea06ee1bddd9f800000001f0fe5f420d0372e8000000004f10ad66077fc9b <|
  consChunk 288 0x8000000000003d06eb2af9c880000000007bcbbfb13f0706800000001304dddef9619c4e <|
  0x80000000003488f5ea09b60180000000002f7c28b15c21d180000000000000086713fb85

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7066` pass. -/
theorem node7066_first : firstCheck 7066 node7066 = true := by
  cega

/-- The fields `13` to `24` of the node `7066` pass. -/
theorem node7066_second : fieldsCheck 13 12 7066 node7066 = true := by
  cega

/-- The stored value of the node `7067`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7067 : ℕ :=
  consChunk 288 0x7ffffffffff9b4c7abea4c4b7ffffffffff4abbb6ac2c0378000000000090a3191233bdc <|
  consChunk 288 0x7ffffffffffdab14f8b7fa548000000000044b69138f5374800000000003cc7479164fa4 <|
  consChunk 288 0x8000000000019915f34dcd2d7fffffffffff6ba90522f9d0800000000002975ba0527a2d <|
  consChunk 288 0x8000000000001ea01496649a8000000000013fb9ed49f2517ffffffffffe9ab960b9892e <|
  consChunk 288 0x800000000000c847adc7596180000000000066b68abf39247fffffffffff0822fde06278 <|
  consChunk 288 0x80000000000048f48111969d7fffffffffff821bf69d40fe7fffffffffff9e517f5cd46a <|
  consChunk 288 0x80000000000066027982168f7fffffffffff6e1debbd098780000000000039f456bdca67 <|
  consChunk 288 0x8000000000005e4a6484d95f7fffffffffffd8d46e3dd601800000000000546a9f5f063d <|
  consChunk 288 0x800000588b73fd88caa6117080000027c5e91739a356a7b87fffffffffffdc0ea96a70cd <|
  consChunk 288 0x8000000c0f62368c82f8839a8000000cb66e82dd15d51c2c8000001f409d1f9bc13095d0 <|
  consChunk 288 0x800000009dc3d6094595199980000003de272e933c8b07da800000058fd4730f42a9345e <|
  consChunk 288 0x80000000f1cc02813985dbaf8000000155cd26eade609b488000000259154638f4e38c06 <|
  consChunk 288 0x8000000035318ec71c9b3e05800000006b04b96bb0b173dc80000000248b2b1b6d7accd8 <|
  consChunk 288 0x80000000463e6cb0c7a1413480000000037b3c95545a087b800000006c1b973ab63b2fc1 <|
  consChunk 288 0x800000002ad6f215d131bb258000000016d98dd0c1f8743d8000000006e001545ea9db66 <|
  consChunk 288 0x80000000019357880442d453800000002072d8dcc14396b9800000000508c5fab9ba070f <|
  consChunk 288 0x8000000000003e620655571080000000007d2dcaf036d84d80000000137fbdf3c04b9acb <|
  0x80000000003759f3bb11ab2b8000000000323cc700fc936a8000000000000008836dc38e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7067` pass. -/
theorem node7067_first : firstCheck 7067 node7067 = true := by
  cega

/-- The fields `13` to `24` of the node `7067` pass. -/
theorem node7067_second : fieldsCheck 13 12 7067 node7067 = true := by
  cega

/-- The stored value of the node `7068`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7068 : ℕ :=
  consChunk 288 0x7ffffffffff93593eb0fdbe87ffffffffff3cbd182d4b8f0800000000009a825ee5efd4c <|
  consChunk 288 0x7ffffffffffd76e9d375e6ba8000000000049d8fabc15b708000000000041cea52907674 <|
  consChunk 288 0x800000000001bc67f23653497fffffffffff5c254014aa82800000000002c66585eeef43 <|
  consChunk 288 0x8000000000001a79bb69d68580000000000158c906ebb1b17ffffffffffe81024c2820b4 <|
  consChunk 288 0x800000000000d8b51ce396c28000000000007038c74ff6407ffffffffffef9174b08ff28 <|
  consChunk 288 0x8000000000004c14235b4af07fffffffffff76af541134c67fffffffffff9ac45c324081 <|
  consChunk 288 0x8000000000006a018ca67fd07fffffffffff637b3b3477718000000000003fa55558f862 <|
  consChunk 288 0x80000000000064803d31f1977fffffffffffd9d8181e7dce8000000000005c4d820f3470 <|
  consChunk 288 0x8000005b6395bbfef01ebbb080000028dfeed668fa7cd1907fffffffffffdc3136858a89 <|
  consChunk 288 0x8000000c6e9b5e37cf90e2028000000d262b28305423661c800000204449837657693938 <|
  consChunk 288 0x80000000a3e2b15a8eb56f5c80000003fb748b78856a396a80000005c268a97bbeadcb71 <|
  consChunk 288 0x80000000f98fa1df1e92582180000001604714b8f0ac735d800000026e08ed70bdd32dca <|
  consChunk 288 0x80000000371649ab65393d2e800000006e1a3bcbd288c41980000000267c4f40fdb35e09 <|
  consChunk 288 0x8000000048e55a8d623d0d978000000003914f0976387a65800000006f624c9a5b5e2e86 <|
  consChunk 288 0x800000002be85ec123574a768000000017adcbf0ce64d9ab80000000071414a8a52abddf <|
  consChunk 288 0x8000000001a6f88c732a60a58000000021cb0ec8b535092f80000000051fea9d41e5618c <|
  consChunk 288 0x8000000000003fc22b6e186c80000000007e515c92c6e2278000000013f056ba1f84b174 <|
  0x80000000003a2e4a87c8c4a0800000000035015a722a3a6680000000000000089f542105

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7068` pass. -/
theorem node7068_first : firstCheck 7068 node7068 = true := by
  cega

/-- The fields `13` to `24` of the node `7068` pass. -/
theorem node7068_second : fieldsCheck 13 12 7068 node7068 = true := by
  cega

/-- The stored value of the node `7069`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7069 : ℕ :=
  consChunk 288 0x7ffffffffff8afe803e425bb7ffffffffff2e1113cdf605d80000000000a4c8d4a17e4e3 <|
  consChunk 288 0x7ffffffffffd3fd0bb1e9d24800000000004f394880e004480000000000471aaca290ca5 <|
  consChunk 288 0x800000000001e19fd6a01c967fffffffffff4b90c1c87807800000000002f7838d907797 <|
  consChunk 288 0x800000000000159964d6838980000000000172ef958a00cf7ffffffffffe660ae2b68cf0 <|
  consChunk 288 0x800000000000e9dd02c773878000000000007a5532e9d1e17ffffffffffee97a46fad033 <|
  consChunk 288 0x8000000000004f4a51fd8be07fffffffffff6a8a47e77f257fffffffffff9753ba3f3966 <|
  consChunk 288 0x8000000000006de6831d52ed7fffffffffff587b379b381f80000000000045bfaec47129 <|
  consChunk 288 0x8000000000006aebece4acd87fffffffffffdb22bc728fd080000000000064b75e6512d8 <|
  consChunk 288 0x8000005e157d21d3f8bc9b1080000029eafcbcd97c142b087fffffffffffdc719ff36555 <|
  consChunk 288 0x8000000cc8af9c6c864c49a28000000d901dd3b6593b09da800000213a0ea2567280ee50 <|
  consChunk 288 0x80000000a9b40aad5e97320980000004172b7218684a75f080000005f267562035e98dfd <|
  consChunk 288 0x8000000100ec09fb7cd288c7800000016a2e34cf9b11f3128000000281e9a95adf4d7069 <|
  consChunk 288 0x8000000038e16b84ddf7896c80000000710bc6323b3ad3d980000000285ac01ee1d1d87b <|
  consChunk 288 0x800000004b6ef0226983899f8000000003a813ad63bb1d69800000007273b100450eeb03 <|
  consChunk 288 0x800000002ce47ed93cc8e89d800000001876ac26757eec1180000000074702ba0bed6caa <|
  consChunk 288 0x8000000001b94c1d042d8d9e800000002317abbbf770aeb0800000000536a59281de2847 <|
  consChunk 288 0x8000000000004127321aaddc80000000007f366ebd5bb4e680000000145715994de0e4d3 <|
  0x80000000003d02e896d39896800000000037c6d76df300228000000000000008baf9df3a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7069` pass. -/
theorem node7069_first : firstCheck 7069 node7069 = true := by
  cega

/-- The fields `13` to `24` of the node `7069` pass. -/
theorem node7069_second : fieldsCheck 13 12 7069 node7069 = true := by
  cega

/-- The stored value of the node `7070`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7070 : ℕ :=
  consChunk 288 0x7ffffffffff823e2f10f958c7ffffffffff1ebc5a45bdf0880000000000af715eef403da <|
  consChunk 288 0x7ffffffffffd05d0d3f3131f8000000000054d5b881b95b7800000000004caa55db5db36 <|
  consChunk 288 0x80000000000208b686cb1a867fffffffffff39e9861f21058000000000032aa2d05bde80 <|
  consChunk 288 0x8000000000000ff512914c498000000000018e22690670577ffffffffffe49da66955c13 <|
  consChunk 288 0x800000000000fbb7c0920dde800000000000850be9c054d87ffffffffffed952e3e9a147 <|
  consChunk 288 0x8000000000005296220d44817fffffffffff5daca671ec727fffffffffff9406333d5dc2 <|
  consChunk 288 0x80000000000071aab4fd9a137fffffffffff4d2528949b548000000000004c44a3847d7c <|
  consChunk 288 0x8000000000007189cea570317fffffffffffdcb70e9379d98000000000006da8fe766121 <|
  consChunk 288 0x80000060a28cd6d3b64d54408000002ae88e1028714cafe87fffffffffffdcd034427683 <|
  consChunk 288 0x8000000d1dcb88a0d69fa54e8000000df44eb69bdd1f53f080000022221211d4bd087330 <|
  consChunk 288 0x80000000af351ca81d71830180000004315eec6b3b9c78a4800000061fcb3122692fa4da <|
  consChunk 288 0x8000000107e478a71c7a3285800000017386e17c7e08f7c58000000294b7870bc83162e3 <|
  consChunk 288 0x800000003a92a6051af52e0a8000000073dbb6e8afd50aec800000002a237718f21fd439 <|
  consChunk 288 0x800000004ddab80f3ec3911c8000000003bf95372329b067800000007551517ea42f1ec4 <|
  consChunk 288 0x800000002dcc9f4437893e7f800000001933ee329951d024800000000778e5b267f63218 <|
  consChunk 288 0x8000000001ca2377c40a393f8000000024583725fb11e4a680000000054d20632d6f8e29 <|
  consChunk 288 0x8000000000004290d5c223c380000000007fde039a2792de8000000014b4a09c9afa9441 <|
  0x80000000003fd4a31a689a2d80000000003a8a1936d06d858000000000000008d5981dd6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7070` pass. -/
theorem node7070_first : firstCheck 7070 node7070 = true := by
  cega

/-- The fields `13` to `24` of the node `7070` pass. -/
theorem node7070_second : fieldsCheck 13 12 7070 node7070 = true := by
  cega

/-- The stored value of the node `7071`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7071 : ℕ :=
  consChunk 288 0x7ffffffffff791ba5cf0c15b7ffffffffff0ec626f7c26c580000000000ba75251edcefd <|
  consChunk 288 0x7ffffffffffcc8fb00613bd6800000000005aaba0eec76d680000000000527baa5532a17 <|
  consChunk 288 0x800000000002319e77322df67fffffffffff2730c896801d8000000000035fa83fc27a8e <|
  consChunk 288 0x80000000000009844dd42d45800000000001aa5219dcdf907ffffffffffe2c7cc1c82a20 <|
  consChunk 288 0x8000000000010e3ad8a643c1800000000000905b207084f07ffffffffffec8aa7e221c69 <|
  consChunk 288 0x80000000000055f6468c21fd7fffffffffff50188025f3817fffffffffff90e28e225bce <|
  consChunk 288 0x80000000000075474618db957fffffffffff418213754e288000000000005334385749be <|
  consChunk 288 0x80000000000078553cf386e77fffffffffffde971e6fa0f880000000000077219c99e843 <|
  consChunk 288 0x800000630d30f63c4efc5ad08000002bda84468fb0a3df487fffffffffffdd4cf2632a51 <|
  consChunk 288 0x8000000d6e3db3dbe5394c7a8000000e52edba985e1c0a3080000022fcd441503904bea0 <|
  consChunk 288 0x80000000b46538a36e7baf29800000044a2c68493ce95f35800000064aa0acf46cc3b610 <|
  consChunk 288 0x800000010e7edf062de906d7800000017c5933a06020beb480000002a679fbab52190284 <|
  consChunk 288 0x800000003c2a5ba0f122054880000000768d5785720cab26800000002bd3fdfad746ac79 <|
  consChunk 288 0x8000000050291dc24ecd94c78000000003d7d6012e73eaaf8000000077fe06d81e6adee3 <|
  consChunk 288 0x800000002ea2811c7cb277158000000019e5a0ce1efc28d88000000007a9e0d8af8b341a <|
  consChunk 288 0x8000000001d959e9a7b9389980000000258c9dca43210b4a8000000005637fbef5bd52c2 <|
  consChunk 288 0x80000000000043feb4698bb68000000000804a235dda50c9800000001509d053ebb30181 <|
  0x800000000042a03d2b8a5cfa80000000003d47e8437d78c28000000000000008ef6b850c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7071` pass. -/
theorem node7071_first : firstCheck 7071 node7071 = true := by
  cega

/-- The fields `13` to `24` of the node `7071` pass. -/
theorem node7071_second : fieldsCheck 13 12 7071 node7071 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
