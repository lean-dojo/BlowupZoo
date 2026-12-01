/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0859
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `6968` to `6975` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `6968` to `6975`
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

* `node6968` to `node6975`: the stored value of a node, `54` signed slots of
  width `96`.
* `node6968_first`, `_second` to `node6975_first`, `_second`: the two tests of a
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

/-- The stored value of the node `6968`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6968 : ℕ :=
  consChunk 288 0x8000000000000657c950754980000000000002066720a0747ffffffffffff817e60f03af <|
  consChunk 288 0x8000000000000020c295825c7ffffffffffffc017370fec6800000000000006dea9036d6 <|
  consChunk 288 0x7ffffffffffffef2d12cd4d37ffffffffffffea2f02731a57ffffffffffffdacb931374b <|
  consChunk 288 0x7ffffffffffffddddcea9a257ffffffffffffdfaa6f9bc33800000000000003f436fc553 <|
  consChunk 288 0x7ffffffffffffeda4a400551800000000000004425ee90c780000000000000c81f9e7569 <|
  consChunk 288 0x7fffffffffffffc3757d84a97fffffffffffffa93e8bb8f48000000000000133b11e0af1 <|
  consChunk 288 0x7ffffffffffffed4312e7f8f80000000000000fa5e873add800000000000004a932fdc4b <|
  consChunk 288 0x7fffffffffffff67070bf7fe80000000000000be351f491c800000000000004b361e2af1 <|
  consChunk 288 0x800000002bb45bfcaf54b949800000000c6b002ee0d3a0078000000000000054ac2e787d <|
  consChunk 288 0x8000000005f7167c562d010180000000071c8c38a2885182800000001027a10a6369da50 <|
  consChunk 288 0x80000000003fe0fc2da06f42800000000237cf5a9adc00c48000000002daad6ea1c2f572 <|
  consChunk 288 0x8000000000750644ad2e06998000000000cefebdb2713c2d80000000011d7a715fd93557 <|
  consChunk 288 0x800000000018fc9f733b879c80000000005e993970ea34318000000000187557486ed329 <|
  consChunk 288 0x80000000002559d473b0163380000000000b36cd638860968000000000278a5d0d69bbb8 <|
  consChunk 288 0x80000000000f101ac07babc580000000000c3bc0d44a2fdd80000000000f2fea9467f8b3 <|
  consChunk 288 0x800000000005b9233f673f3e80000000001603bebc1e4ff880000000000b8e5152ccd998 <|
  consChunk 288 0x80000000000001fbb406f6f38000000000057e5d6a580dd7800000000007b647ea5b9258 <|
  0x800000000002a56c80faed4b800000000002ae4fffd919948000000000000000eed6ee96

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6968` pass. -/
theorem node6968_first : firstCheck 6968 node6968 = true := by
  cega

/-- The fields `13` to `24` of the node `6968` pass. -/
theorem node6968_second : fieldsCheck 13 12 6968 node6968 = true := by
  cega

/-- The stored value of the node `6969`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6969 : ℕ :=
  consChunk 288 0x80000000000006d9cdc9d50680000000000002b59e2573c87ffffffffffff79ec9cb32b6 <|
  consChunk 288 0x800000000000004f4ad101397ffffffffffffbb38d82a7ea800000000000002d810bb2d2 <|
  consChunk 288 0x7ffffffffffffece37a8faeb7ffffffffffffeaabd9998b87ffffffffffffd8266dfe1f6 <|
  consChunk 288 0x7ffffffffffffdd6138237b67ffffffffffffdd8892ca5e0800000000000004ff9cb381e <|
  consChunk 288 0x7ffffffffffffec2c4f41c43800000000000003ebf20d1f680000000000000d3316cd835 <|
  consChunk 288 0x7fffffffffffffc2e0c8d3f07fffffffffffffae01fef60d800000000000013cf8b15cc5 <|
  consChunk 288 0x7ffffffffffffec83212aa58800000000000010c25c6d4308000000000000048f99e05e7 <|
  consChunk 288 0x7fffffffffffff5c3fc267df80000000000000c2708429e08000000000000049d5388d65 <|
  consChunk 288 0x800000002cdad941d921e1ad800000000cdafce20dd079658000000000000055c4cceb0b <|
  consChunk 288 0x800000000625f203bfb15af5800000000748c1eef8cb60708000000010a5c813e189fae7 <|
  consChunk 288 0x800000000040fb57178b1476800000000248ddcc7cad323b8000000002ed08b27be056a6 <|
  consChunk 288 0x800000000078e9fe59909da18000000000d4c32b704464008000000001255b0476dcf25c <|
  consChunk 288 0x8000000000199463688e8cfb8000000000614bfb7a37d793800000000018bb2032ae09f8 <|
  consChunk 288 0x800000000026413de3c5cff580000000000b909e2ed99442800000000028f5302b536942 <|
  consChunk 288 0x80000000000fb9fc0f6f48b480000000000c7e60c59fa6cb80000000000f9234f6b2bf29 <|
  consChunk 288 0x800000000005e29ad4954ceb80000000001685663c19636880000000000c094cc1106e47 <|
  consChunk 288 0x800000000000020c3ceed1d5800000000005a020c37129ad80000000000803d6f7c1797e <|
  0x800000000002b072d210ca59800000000002baa81a6a70b98000000000000000f351ea27

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6969` pass. -/
theorem node6969_first : firstCheck 6969 node6969 = true := by
  cega

/-- The fields `13` to `24` of the node `6969` pass. -/
theorem node6969_second : fieldsCheck 13 12 6969 node6969 = true := by
  cega

/-- The stored value of the node `6970`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6970 : ℕ :=
  consChunk 288 0x800000000000076248556fe6800000000000036f0d31fb277ffffffffffff71fe59e42aa <|
  consChunk 288 0x8000000000000080a3fa0af27ffffffffffffb61d77978597fffffffffffffe91a7fa795 <|
  consChunk 288 0x7ffffffffffffea79a1808c27ffffffffffffeb3570cfec57ffffffffffffd56157dd55f <|
  consChunk 288 0x7ffffffffffffdce5eabcf967ffffffffffffdb4cc99421380000000000000619afb569e <|
  consChunk 288 0x7ffffffffffffeaa10c338138000000000000038f13a76df80000000000000deb09c44b3 <|
  consChunk 288 0x7fffffffffffffc25eff80aa7fffffffffffffb328acee2d80000000000001467cb4409e <|
  consChunk 288 0x7ffffffffffffebbc8b29180800000000000011ec978e4cf800000000000004735e5d31c <|
  consChunk 288 0x7fffffffffffff50f76b654a80000000000000c6b129aeb980000000000000484b6be8ff <|
  consChunk 288 0x800000002e0ce1315a4f8392800000000d4fd9afd01f41c58000000000000056cda9f08b <|
  consChunk 288 0x800000000656b096b0553929800000000776a3fa5cdee01b800000001128fc9a2045f2e9 <|
  consChunk 288 0x80000000004220b45638725880000000025a95b9a03835ad8000000003001daf881886ac <|
  consChunk 288 0x80000000007cfabd072fd7b88000000000dabe4b96bdd6a180000000012d8fc574505c7e <|
  consChunk 288 0x80000000001a318f35ef75b980000000006416e48110064b8000000000190022595bfb6d <|
  consChunk 288 0x800000000027303d57cee9d380000000000bed234f37578180000000002a72f921a53a20 <|
  consChunk 288 0x8000000000106d85b4e05fec80000000000cc30d671d79cc80000000000ff76c2a6dc038 <|
  consChunk 288 0x8000000000060cec6693f8a18000000000170ab322866e5580000000000c892092eb08eb <|
  consChunk 288 0x800000000000021d683026c9800000000005c26923838d54800000000008557f037656db <|
  0x800000000002bbbc139c7954800000000002c750467cb0fe8000000000000000f7e977df

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6970` pass. -/
theorem node6970_first : firstCheck 6970 node6970 = true := by
  cega

/-- The fields `13` to `24` of the node `6970` pass. -/
theorem node6970_second : fieldsCheck 13 12 6970 node6970 = true := by
  cega

/-- The stored value of the node `6971`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6971 : ℕ :=
  consChunk 288 0x80000000000007f182ba2bf7800000000000043335022d2c7ffffffffffff69af98918b1 <|
  consChunk 288 0x80000000000000b4f1e132567ffffffffffffb0c270565397fffffffffffffa083ef138c <|
  consChunk 288 0x7ffffffffffffe7ee005daf97ffffffffffffebcc883c4037ffffffffffffd27b0513fdd <|
  consChunk 288 0x7ffffffffffffdc6c3129b9f7ffffffffffffd8f5f71c643800000000000007430dfce85 <|
  consChunk 288 0x7ffffffffffffe9020119c6b8000000000000032b65b2b0380000000000000ea9fd78c69 <|
  consChunk 288 0x7fffffffffffffc1f2bbf6e37fffffffffffffb8b80f22c980000000000001503de438bb <|
  consChunk 288 0x7ffffffffffffeaef209e24e80000000000001325328d1248000000000000045455082fe <|
  consChunk 288 0x7fffffffffffff45289afcb080000000000000caf4bd86de8000000000000046964a65de <|
  consChunk 288 0x800000002f4b09abf7c802e8800000000dc9d6efe4638dfc8000000000000057c47ce9b5 <|
  consChunk 288 0x8000000006896a3a580faee38000000007a648b5560ad0d48000000011b17d624a4c6776 <|
  consChunk 288 0x80000000004351d4ba66606880000000026cff8d89a7f697800000000313f66d9be87529 <|
  consChunk 288 0x8000000000813adabc878b998000000000e0f2f176ec8d2e8000000001361d4e60a6fd80 <|
  consChunk 288 0x80000000001ad464b2e5f24e800000000066fb1ca1d9af16800000000019445056102006 <|
  consChunk 288 0x8000000000282734107bfc3680000000000c4c6e94def5a980000000002c04cf77b858f7 <|
  consChunk 288 0x8000000000112b46104c9a7680000000000d09dca268513a8000000000105fb5cbe1c165 <|
  consChunk 288 0x800000000006381557fa602d80000000001793cd3428f10c80000000000d0df76d4cbd4e <|
  consChunk 288 0x800000000000022f3d048cca800000000005e5321de4ed7c800000000008ab790d86a865 <|
  0x800000000002c74a2ad6bfc6800000000002d44ae5e51cf58000000000000000fc9e7cd4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6971` pass. -/
theorem node6971_first : firstCheck 6971 node6971 = true := by
  cega

/-- The fields `13` to `24` of the node `6971` pass. -/
theorem node6971_second : fieldsCheck 13 12 6971 node6971 = true := by
  cega

/-- The stored value of the node `6972`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6972 : ℕ :=
  consChunk 288 0x8000000000000887ca8d339380000000000005029d1875437ffffffffffff60fc27331ea <|
  consChunk 288 0x80000000000000ec5aafd2447ffffffffffffab24f8a3a1d7fffffffffffff538735cb90 <|
  consChunk 288 0x7ffffffffffffe53ef58dfe47ffffffffffffec71ed762517ffffffffffffcf7215bfda7 <|
  consChunk 288 0x7ffffffffffffdbf4608e6ff7ffffffffffffd682ecf6fcd8000000000000087c626b734 <|
  consChunk 288 0x7ffffffffffffe74e463e92c800000000000002c0855618d80000000000000f7020d65bd <|
  consChunk 288 0x7fffffffffffffc19ea1a1367fffffffffffffbeb60c8316800000000000015a3cc480b7 <|
  consChunk 288 0x7ffffffffffffea1ab336cca8000000000000146ccf665908000000000000043250008ee <|
  consChunk 288 0x7fffffffffffff38cda72d5180000000000000cf38bf85708000000000000044b329917c <|
  consChunk 288 0x800000003095ee52fde02563800000000e4937c86ee837dd8000000000000058a6a8ef2e <|
  consChunk 288 0x8000000006be37645516737d8000000007d7c6b04723fea180000000123f8acfcacf73cb <|
  consChunk 288 0x8000000000448f7b4f705c6f80000000028023b01ab802958000000003289cf5bb3c7b25 <|
  consChunk 288 0x800000000085acb8d66018cc8000000000e763d7b1a1836580000000013f0834884c3479 <|
  consChunk 288 0x80000000001b7d2a38ce382f800000000069f9becd528227800000000019879211f4653f <|
  consChunk 288 0x800000000029267fdcf4a68b80000000000cae93075f9de380000000002dabd06891232a <|
  consChunk 288 0x800000000011f3cfa17dab8580000000000d52e6038051e3800000000010cb32184a7f8d <|
  consChunk 288 0x8000000000066412ad47bc2180000000001820d9896eb6bd80000000000d97fd45cabb72 <|
  consChunk 288 0x8000000000000241c303916f800000000006087742e944bf8000000000090600311f47f3 <|
  0x800000000002d31ea4752e14800000000002e19a0555294780000000000000010171e6cb

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6972` pass. -/
theorem node6972_first : firstCheck 6972 node6972 = true := by
  cega

/-- The fields `13` to `24` of the node `6972` pass. -/
theorem node6972_second : fieldsCheck 13 12 6972 node6972 = true := by
  cega

/-- The stored value of the node `6973`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6973 : ℕ :=
  consChunk 288 0x8000000000000925718aafba80000000000005ddd43228e87ffffffffffff57df9e38299 <|
  consChunk 288 0x8000000000000127072c6e307ffffffffffffa5421de9b167fffffffffffff01eab9af87 <|
  consChunk 288 0x7ffffffffffffe26ac1ae5db7ffffffffffffed267d71f4b7ffffffffffffcc45130610a <|
  consChunk 288 0x7ffffffffffffdb7eda2dfec7ffffffffffffd3f268a8554800000000000009c666ed3ee <|
  consChunk 288 0x7ffffffffffffe584e41ec358000000000000024e0ac22468000000000000103da827a47 <|
  consChunk 288 0x7fffffffffffffc1655285e27fffffffffffffc5290a80838000000000000164798f273d <|
  consChunk 288 0x7ffffffffffffe93f175822d800000000000015c41a679ff8000000000000040d1ef88c5 <|
  consChunk 288 0x7fffffffffffff2be0a6d56d80000000000000d37a846bf380000000000000429f1589dd <|
  consChunk 288 0x8000000031ee308511a8ed1e800000000ece425a1777860b80000000000000597131aa4c <|
  consChunk 288 0x8000000006f530eb6dadf9d380000000080b349744d17d808000000012d366d8cbfcba74 <|
  consChunk 288 0x800000000045da6c97188aa98000000002940a774dbf4be380000000033e1b44662bb1d5 <|
  consChunk 288 0x80000000008a52be7efb57b88000000000ee139740c53f538000000001485501e2d5fb09 <|
  consChunk 288 0x80000000001c2c2b09d03d8b80000000006d13d49319c0b6800000000019c9c313eded4e <|
  consChunk 288 0x80000000002a2e7a06d235b280000000000d13a4f9a4a1b480000000002f691e4d41dd83 <|
  consChunk 288 0x800000000012c7b8c22c1de980000000000d9e42e219db1b80000000001139facdaf37ac <|
  consChunk 288 0x80000000000690e11fee31ac800000000018b1f9ec553d0580000000000e275f6b1aba83 <|
  consChunk 288 0x800000000000025502280c238000000000062c3455ed9a84800000000009655197a6005c <|
  0x800000000002df3b5889cff3800000000002ef4005db7b8e80000000000000010664ac93

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6973` pass. -/
theorem node6973_first : firstCheck 6973 node6973 = true := by
  cega

/-- The fields `13` to `24` of the node `6973` pass. -/
theorem node6973_second : fieldsCheck 13 12 6973 node6973 = true := by
  cega

/-- The stored value of the node `6974`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6974 : ℕ :=
  consChunk 288 0x80000000000009cacdbf671580000000000006c570881ed77ffffffffffff4e555e6e567 <|
  consChunk 288 0x800000000000016522d982d57ffffffffffff9f16c333aa87ffffffffffffeab7147bfa1 <|
  consChunk 288 0x7ffffffffffffdf6f86135307ffffffffffffedeb25c4a527ffffffffffffc8f26e895bd <|
  consChunk 288 0x7ffffffffffffdb0c0c51fdb7ffffffffffffd1431295f8880000000000000b21e4dc6ea <|
  consChunk 288 0x7ffffffffffffe3a4d2a4bf0800000000000001d388fb12f80000000000001112ccf96c8 <|
  consChunk 288 0x7fffffffffffffc149718f8b7fffffffffffffcc17f5c05e800000000000016ef42c900a <|
  consChunk 288 0x7ffffffffffffe85c248afaa8000000000000172bca7d208800000000000003e48f2e076 <|
  consChunk 288 0x7fffffffffffff1e5b73901a80000000000000d7b7315461800000000000004056c9f1b8 <|
  consChunk 288 0x8000000033547808a913e90d800000000f59402642b848f9800000000000005a20b582de <|
  consChunk 288 0x80000000072e702c260ce36f800000000840a957061acc5a80000000136d55618c94a030 <|
  consChunk 288 0x8000000000473370636c41878000000002a8bc34ed7184248000000003547b5d69d4bc40 <|
  consChunk 288 0x80000000008f2f5ca0aaa0ce8000000000f504ad7b366cdf800000000152083ec6683bf4 <|
  consChunk 288 0x80000000001ce1b796e71f878000000000704a5894d1b08f80000000001a0ab32e04db30 <|
  consChunk 288 0x80000000002b3f785770829280000000000d7bb9e95052838000000000313de243c0c0c4 <|
  consChunk 288 0x800000000013a79c2bb3324180000000000dec0e74e16408800000000011ac23c42804f7 <|
  consChunk 288 0x800000000006be7d1b6666a3800000000019474d503d73b380000000000ebc4c731bf160 <|
  consChunk 288 0x800000000000026902d5c34480000000000650655fae1869800000000009c9ac9ec56d8e <|
  0x800000000002eba236e009c0800000000002fd3f62829f9a80000000000000010b77ce6d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6974` pass. -/
theorem node6974_first : firstCheck 6974 node6974 = true := by
  cega

/-- The fields `13` to `24` of the node `6974` pass. -/
theorem node6974_second : fieldsCheck 13 12 6974 node6974 = true := by
  cega

/-- The stored value of the node `6975`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node6975 : ℕ :=
  consChunk 288 0x8000000000000a78397e18fb80000000000007ba0fd83cc47ffffffffffff445892998e8 <|
  consChunk 288 0x80000000000001a6dbebfaf67ffffffffffff989fa2666237ffffffffffffe4fda1f8f13 <|
  consChunk 288 0x7ffffffffffffdc4b456ca4e7ffffffffffffeec0e51b76a7ffffffffffffc578842e018 <|
  consChunk 288 0x7ffffffffffffda9c7260fee7ffffffffffffce737e9339180000000000000c8fb38a7cf <|
  consChunk 288 0x7ffffffffffffe1acf98a5e2800000000000001508d8df9c800000000000011efccaf5f2 <|
  consChunk 288 0x7fffffffffffffc14db24f0d7fffffffffffffd38a4159128000000000000179ac31f7d2 <|
  consChunk 288 0x7ffffffffffffe771b587c04800000000000018a4a0b8c7d800000000000003b86b4c762 <|
  consChunk 288 0x7fffffffffffff1037ae2a2480000000000000dbebaef377800000000000003dd6b1b13f <|
  consChunk 288 0x8000000034c974623e095c90800000000fea7ea9e1a8bdec800000000000005ab16d2ee0 <|
  consChunk 288 0x80000000076a0f5ef0425c198000000008783c7e2656ad8680000000140d9cf8600dfbb0 <|
  consChunk 288 0x8000000000489b56201aee2c8000000002be415f8382195c80000000036bc77f30640a8e <|
  consChunk 288 0x8000000000944516d8c087388000000000fc3990a025a96b80000000015c268acb075edf <|
  consChunk 288 0x80000000001d9e25a66e24068000000000739e3f79017b9880000000001a4a296b1c1e4e <|
  consChunk 288 0x80000000002c59d01b430fdb80000000000de6e82f4966da8000000000332b4fe4f6120b <|
  consChunk 288 0x800000000014941a40a6c43d80000000000e3c65cff8905a80000000001221bd33742d36 <|
  consChunk 288 0x800000000006ece2a3d2a482800000000019e0f155d87e8980000000000f56f40eb60808 <|
  consChunk 288 0x800000000000027dcddf678c800000000006750697286b4c80000000000a335331c47cb2 <|
  0x800000000002f85545d1e5478000000000030b9ab4aa3833800000000000000110ac5679

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `6975` pass. -/
theorem node6975_first : firstCheck 6975 node6975 = true := by
  cega

/-- The fields `13` to `24` of the node `6975` pass. -/
theorem node6975_second : fieldsCheck 13 12 6975 node6975 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
