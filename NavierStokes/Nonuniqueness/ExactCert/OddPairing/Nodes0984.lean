/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0972
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7872` to `7879` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7872` to `7879`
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

* `node7872` to `node7879`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7872_first`, `_second` to `node7879_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7872`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7872 : ℕ :=
  consChunk 288 0x7fffffffffffff6fc8921ab57fffffffffffff6d9c1d5321800000000000008cdc5a2da1 <|
  consChunk 288 0x7fffffffffffffab30ca328280000000000000670196bd638000000000000079fab09990 <|
  consChunk 288 0x800000000000002ed3e6dbe17fffffffffffffeb132f2f11800000000000003e67774c8d <|
  consChunk 288 0x7ffffffffffffff53332c9c78000000000000016391f04b67fffffffffffffdf7183f5af <|
  consChunk 288 0x800000000000000e052ce00b800000000000000cb4f8c8bc7fffffffffffffef6fc2ace4 <|
  consChunk 288 0x800000000000000624849cae7ffffffffffffff232ada6d280000000000000001d17e412 <|
  consChunk 288 0x800000000000000132d091ff7ffffffffffffff4629701ac8000000000000007077d5718 <|
  consChunk 288 0x80000000000000091b2d5ff27ffffffffffffffefba7f7d2800000000000000be4cafb5d <|
  consChunk 288 0x800000011ecd6d7eb2c7cdc3800000010b38e102f78c1d04800000000000000096615710 <|
  consChunk 288 0x800000008898f848a232748f80000000b6a8624b06b4650980000001003254d185652bcb <|
  consChunk 288 0x8000000007d8bb9e21fdd5d480000000432c162987a17f878000000067b0940bfa35e961 <|
  consChunk 288 0x800000000ed5ed0a7fccbe44800000001ccc3a06d3ca88c4800000002f2ad10f5ccb393b <|
  consChunk 288 0x80000000011b301f8073935e800000000801bbae0afdb7288000000004d281334328b2ae <|
  consChunk 288 0x80000000032e9644cce7c45a80000000002f8fa60026125480000000055a12c41d5b66de <|
  consChunk 288 0x8000000001c20dd8521daccd800000000136d969166c0b0480000000011622553bb7bbd4 <|
  consChunk 288 0x80000000002397b4698074dd8000000001dbfe4d96c6068380000000002aa9a0467275e7 <|
  consChunk 288 0x8000000000000000157c08fd8000000000219f2dc9dd6c77800000000137526d7d54581b <|
  0x8000000000038d77731a315a8000000000038cdad5d1eed0800000000000000001a44cde

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7872` pass. -/
theorem node7872_first : firstCheck 7872 node7872 = true := by
  cega

/-- The fields `13` to `24` of the node `7872` pass. -/
theorem node7872_second : fieldsCheck 13 12 7872 node7872 = true := by
  cega

/-- The stored value of the node `7873`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7873 : ℕ :=
  consChunk 288 0x7fffffffffffff707997bad57fffffffffffff6e64f7f9bd800000000000008c0d6359f1 <|
  consChunk 288 0x7fffffffffffffab248f2a978000000000000066d36e666e80000000000000798c53da98 <|
  consChunk 288 0x800000000000002f1fd5f5d17fffffffffffffeafa70746e800000000000003e9cbdda15 <|
  consChunk 288 0x7ffffffffffffff5199b729d80000000000000166c28cda97fffffffffffffdf28a8a257 <|
  consChunk 288 0x800000000000000e0e68dc3f800000000000000cc2cbb1a17fffffffffffffef53e70468 <|
  consChunk 288 0x80000000000000061ea0a6df7ffffffffffffff2343f83c380000000000000001e388bbd <|
  consChunk 288 0x800000000000000131bfb8357ffffffffffffff46beaa2748000000000000006fefe6da2 <|
  consChunk 288 0x80000000000000091c9312157ffffffffffffffef342bfb5800000000000000bdc55ddeb <|
  consChunk 288 0x80000001192d65a6282b3bb48000000105e8146d1e0929cc8000000000000000a610a586 <|
  consChunk 288 0x80000000863f8183e4ae2d5980000000b35408d59ccd2bdd80000000fb50e06ab184f9c7 <|
  consChunk 288 0x8000000007bd73f6e906ed3180000000423548a56404d3b5800000006609acaa21c9e2e8 <|
  consChunk 288 0x800000000eb7e9aa6c2b9881800000001c8261182781f258800000002e960db4d58e6e56 <|
  consChunk 288 0x800000000115dda0ed4ccf108000000007f6c438f2c680e68000000004caa34333beb81c <|
  consChunk 288 0x8000000003239f0bc2d5834e8000000000306a3431f144ae8000000005513c97a3dceab1 <|
  consChunk 288 0x8000000001bde9ff146a865d80000000012e832cc5bd7fc2800000000116bb90a12e9950 <|
  consChunk 288 0x8000000000227a051e86f6098000000001d2c59bc23054358000000000291ea88753f716 <|
  consChunk 288 0x80000000000000001551de0d800000000020d057d75a526f800000000130097b47b2defc <|
  0x80000000000383017ef29a8880000000000382652ea3fb90800000000000000001a1a8db

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7873` pass. -/
theorem node7873_first : firstCheck 7873 node7873 = true := by
  cega

/-- The fields `13` to `24` of the node `7873` pass. -/
theorem node7873_second : fieldsCheck 13 12 7873 node7873 = true := by
  cega

/-- The stored value of the node `7874`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7874 : ℕ :=
  consChunk 288 0x7fffffffffffff713432f2007fffffffffffff6f37145919800000000000008b35f3a04a <|
  consChunk 288 0x7fffffffffffffab2038896e80000000000000669cac2aeb800000000000007914e9e203 <|
  consChunk 288 0x800000000000002f67124ebd7fffffffffffffeae3d63073800000000000003ecbbe9941 <|
  consChunk 288 0x7ffffffffffffff5006c2b6980000000000000169dd3481a7fffffffffffffdee2aa053f <|
  consChunk 288 0x800000000000000e179e7d27800000000000000ccfb3b90f7fffffffffffffef38623be6 <|
  consChunk 288 0x8000000000000006190023947ffffffffffffff2362e308d80000000000000001fcaf9f9 <|
  consChunk 288 0x8000000000000001306d2d077ffffffffffffff475a50e6b8000000000000006f5eec570 <|
  consChunk 288 0x80000000000000091ca075797ffffffffffffffeeaf0546f800000000000000bd2c060ca <|
  consChunk 288 0x80000001139b1d969da0ff1b8000000100a4fd55d8a3843b8000000000000000b59b0060 <|
  consChunk 288 0x8000000083e9165829efa0f480000000b005a753176419a480000000f67a111b40a961ea <|
  consChunk 288 0x8000000007a219f42609c66380000000413e43322adabd64800000006463d864d864ea2c <|
  consChunk 288 0x800000000e9962f10febb35b800000001c37a9040f7f303e800000002e0071637b652ebe <|
  consChunk 288 0x8000000001109f9477f1924e8000000007eb953fa4e66c1d8000000004c298ed9f148c73 <|
  consChunk 288 0x800000000318cc28ee6d4b328000000000314a4e64a434a680000000054865d0bbe1c25a <|
  consChunk 288 0x8000000001b9dc25d993a00a80000000012656551388b8cb8000000001175bf4eb0cda47 <|
  consChunk 288 0x8000000000215c76cad338398000000001c9b742f41b1e2b8000000000279d6fe2c4c973 <|
  consChunk 288 0x80000000000000001527814280000000001ffc62886aca0b800000000128e31a05c0483c <|
  0x8000000000037890631868c880000000000377f4620a15a68000000000000000019f03ad

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7874` pass. -/
theorem node7874_first : firstCheck 7874 node7874 = true := by
  cega

/-- The fields `13` to `24` of the node `7874` pass. -/
theorem node7874_second : fieldsCheck 13 12 7874 node7874 = true := by
  cega

/-- The stored value of the node `7875`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7875 : ℕ :=
  consChunk 288 0x7fffffffffffff71f88b23447fffffffffffff70129bc83d800000000000008a55e2eb66 <|
  consChunk 288 0x7fffffffffffffab23f17f6d80000000000000665d29ce128000000000000078944e1d43 <|
  consChunk 288 0x800000000000002fa968cca17fffffffffffffeacf71dcac800000000000003ef44b4b3f <|
  consChunk 288 0x7ffffffffffffff4e7bd6f108000000000000016cdf660da7fffffffffffffde9fb9aa8b <|
  consChunk 288 0x800000000000000e20b8197e800000000000000cdbaead577fffffffffffffef1d5337bf <|
  consChunk 288 0x8000000000000006139a97fd7ffffffffffffff23882fee3800000000000000021c834f3 <|
  consChunk 288 0x80000000000000012eda41937ffffffffffffff47fc98a278000000000000006ec4ede19 <|
  consChunk 288 0x80000000000000091b5509aa7ffffffffffffffee2b20203800000000000000bc80bfda1 <|
  consChunk 288 0x800000010e16fd8985e05e8e80000000fb6ff836fa34f15e8000000000000000c4fd447b <|
  consChunk 288 0x800000008195f67b86fbd05280000000acbd8b6ec495ca7980000000f1ae4a66bd891866 <|
  consChunk 288 0x800000000786b1e61fe9d53f8000000040472a2a42dcd7c98000000062bf4bfc1a306cd1 <|
  consChunk 288 0x800000000e7a5d8c2dc49c3b800000001bec1f2580ed82ad800000002d6a1573556ef1be <|
  consChunk 288 0x80000000010b764c56e728fc8000000007e02f1633c4bedb8000000004ba62f7ca1f3b73 <|
  consChunk 288 0x80000000030e1e47a626c3578000000000322f414a0d7f6680000000053f8e27425386f5 <|
  consChunk 288 0x8000000001b5e45fd2ccebec80000000011e53465d1e88e880000000011802b9652c8922 <|
  consChunk 288 0x8000000000203f61a3ad9fd28000000001c0d3940ec17bd7800000000026263857b17f2f <|
  consChunk 288 0x800000000000000014fcf3ad80000000001f2364fd2d5a79800000000121dfc7cfd08dbe <|
  0x8000000000036e245c81a4028000000000036d88acfbdaa18000000000000000019c5d5b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7875` pass. -/
theorem node7875_first : firstCheck 7875 node7875 = true := by
  cega

/-- The fields `13` to `24` of the node `7875` pass. -/
theorem node7875_second : fieldsCheck 13 12 7875 node7875 = true := by
  cega

/-- The stored value of the node `7876`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7876 : ℕ :=
  consChunk 288 0x7fffffffffffff72c69ab0617fffffffffffff70f7889d4980000000000000896d363ede <|
  consChunk 288 0x7fffffffffffffab2fc58574800000000000006614e3eb6a80000000000000780a82ea7d <|
  consChunk 288 0x800000000000002fe6be78d57fffffffffffffeabd4b8a5d800000000000003f1650a7a5 <|
  consChunk 288 0x7ffffffffffffff4cf9e43ae8000000000000016fc7999fc7fffffffffffffde5ff4d7a6 <|
  consChunk 288 0x800000000000000e29aad706800000000000000ce6bc29987fffffffffffffef02cc37f6 <|
  consChunk 288 0x80000000000000060e6e544f7ffffffffffffff23b3fffa68000000000000000242c4269 <|
  consChunk 288 0x80000000000000012d0607007ffffffffffffff48a53f0098000000000000006e2215e47 <|
  consChunk 288 0x800000000000000918b4b4887ffffffffffffffeda866849800000000000000bbc400e1f <|
  consChunk 288 0x8000000108a1461129bb4f8380000000f6493cc6e00239e88000000000000000d43695c6 <|
  consChunk 288 0x800000007f464df2b3b4e4f780000000a97be956e847f2e980000000ecedcc9e1df78282 <|
  consChunk 288 0x80000000076b3ed387c055a7800000003f5017242532b5d880000000611c2c7a66a0384d <|
  consChunk 288 0x800000000e5adb813c49c82f800000001b9fcbc6b69c4d4a800000002cd30b3fe195059a <|
  consChunk 288 0x80000000010661ea1a4874948000000007d4909f957d20348000000004b2014fecea4621 <|
  consChunk 288 0x800000000303955c3c1ab7aa800000000033186d1e164e22800000000536b45805ccba06 <|
  consChunk 288 0x8000000001b202876948a33c8000000001167a244f51d2af800000000118af17a512103a <|
  consChunk 288 0x80000000001f234ff746675c8000000001b81a7b35beae25800000000024b96ca306229a <|
  consChunk 288 0x800000000000000014d2366380000000001e459c0aeaf6cf80000000011affb3f438d746 <|
  0x80000000000363bd96d26f7780000000000363223b1ef6d380000000000000000199b5ed

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7876` pass. -/
theorem node7876_first : firstCheck 7876 node7876 = true := by
  cega

/-- The fields `13` to `24` of the node `7876` pass. -/
theorem node7876_second : fieldsCheck 13 12 7876 node7876 = true := by
  cega

/-- The stored value of the node `7877`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7877 : ℕ :=
  consChunk 288 0x7fffffffffffff739e28aaf47fffffffffffff71e59f75d580000000000000887c264359 <|
  consChunk 288 0x7fffffffffffffab439c4f218000000000000065c3fe8fd6800000000000007777b6e4a9 <|
  consChunk 288 0x80000000000000301f136c627fffffffffffffeaad60b997800000000000003f31d9b506 <|
  consChunk 288 0x7ffffffffffffff4b8131d0780000000000000172955e4b67fffffffffffffde23621f64 <|
  consChunk 288 0x800000000000000e3277ff96800000000000000cf0de04847fffffffffffffeee8d15622 <|
  consChunk 288 0x800000000000000609812af87ffffffffffffff23e5efaea800000000000000026f6571b <|
  consChunk 288 0x80000000000000012aed3fd67ffffffffffffff49537c9588000000000000006d76b94fb <|
  consChunk 288 0x800000000000000914c86a9f7ffffffffffffffed2695d53800000000000000baf6aa032 <|
  consChunk 288 0x80000001033a08f121855ff780000000f130d7398c1dbe428000000000000000e3487767 <|
  consChunk 288 0x800000007cfa31b542fe855380000000a640d75fab012d5e80000000e838aeb208436d1e <|
  consChunk 288 0x80000000074fc23b086c33f8800000003e5916fd2d814b50800000005f7a8c782341c237 <|
  consChunk 288 0x800000000e3adb95b0c3d5f9800000001b52b110e3ac7406800000002c3b5a98834e7a67 <|
  consChunk 288 0x80000000010162527f8610768000000007c8b6fad6558b648000000004a972e022c44dee <|
  consChunk 288 0x8000000002f9307d778ba23e800000000034054bcf4239d980000000052dd5f4b3bc2e94 <|
  consChunk 288 0x8000000001ae364127777e0680000000010ecac224f74ffb800000000119605abf78ed4a <|
  consChunk 288 0x80000000001e090f444e4d3e8000000001af8b7389c1845880000000002357af1f317dd3 <|
  consChunk 288 0x800000000000000014a74a7780000000001d637806f992c680000000011442b5de9f0872 <|
  0x800000000003595c3a0f47e180000000000358c1347963e2800000000000000001970d6b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7877` pass. -/
theorem node7877_first : firstCheck 7877 node7877 = true := by
  cega

/-- The fields `13` to `24` of the node `7877` pass. -/
theorem node7877_second : fieldsCheck 13 12 7877 node7877 = true := by
  cega

/-- The stored value of the node `7878`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7878 : ℕ :=
  consChunk 288 0x7fffffffffffff747ecda38b7fffffffffffff72dc7429db8000000000000087831a97ed <|
  consChunk 288 0x7fffffffffffffab5f3d65aa80000000000000656ac158db8000000000000076dc40a3ac <|
  consChunk 288 0x8000000000000030527fec897fffffffffffffea9fa57306800000000000003f470ca620 <|
  consChunk 288 0x7ffffffffffffff4a1171b6e80000000000000175493a2cc7fffffffffffffdde9f3e38e <|
  consChunk 288 0x800000000000000e3b2b8ad9800000000000000cfa1846c37fffffffffffffeecf5a3758 <|
  consChunk 288 0x800000000000000604df60447ffffffffffffff241d24f9d80000000000000002a284062 <|
  consChunk 288 0x8000000000000001288ae3d17ffffffffffffff4a06156c48000000000000006cc356946 <|
  consChunk 288 0x80000000000000090f9dce7c7ffffffffffffffeca547747800000000000000ba19fcfc1 <|
  consChunk 288 0x80000000fde12bfb390d605080000000ec26aad19ce543ab8000000000000000f2365af7 <|
  consChunk 288 0x800000007ab1a14bc1ca33bc80000000a30c500f667723b480000000e38ee0e19424b0df <|
  consChunk 288 0x8000000007343c2b600f7601800000003d622aaff618de53800000005dda6d61eca2fe15 <|
  consChunk 288 0x800000000e1a5972b05cd57b800000001b04cb5d6c042f48800000002ba3025121d51669 <|
  consChunk 288 0x8000000000fc772e529f4a748000000007bc9d9220832a468000000004a0b59b60f24788 <|
  consChunk 288 0x8000000002eeedebfac8356b800000000034f56f78f8a196800000000524ef70417d202f <|
  consChunk 288 0x8000000001aa7f06d950ae0180000000010744a2f7e0ad8680000000011a15e4cdbcc99b <|
  consChunk 288 0x80000000001cf1b35231649a8000000001a725927f2a5a7380000000002201da8a4bedbc <|
  consChunk 288 0x8000000000000000147c30fd80000000001c7da1bbb4683180000000010da8547204702b <|
  0x8000000000034f006feed8718000000000034e65c2c33e3a8000000000000000019463dc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7878` pass. -/
theorem node7878_first : firstCheck 7878 node7878 = true := by
  cega

/-- The fields `13` to `24` of the node `7878` pass. -/
theorem node7878_second : fieldsCheck 13 12 7878 node7878 = true := by
  cega

/-- The stored value of the node `7879`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7879 : ℕ :=
  consChunk 288 0x7fffffffffffff7568026fc07fffffffffffff73db7939448000000000000086829b08a3 <|
  consChunk 288 0x7fffffffffffffab825a8f6f8000000000000065098c070580000000000000763891f455 <|
  consChunk 288 0x8000000000000030812c67d87fffffffffffffea94076131800000000000003f5621fadc <|
  consChunk 288 0x7ffffffffffffff48a9f5b0b80000000000000177e45498b7fffffffffffffddb38f2aa5 <|
  consChunk 288 0x800000000000000e43d83597800000000000000d0270ac167fffffffffffffeeb6568a93 <|
  consChunk 288 0x8000000000000006009911d97ffffffffffffff2458785a680000000000000002dc52ad3 <|
  consChunk 288 0x800000000000000125d9189e7ffffffffffffff4abb84b0b8000000000000006c088bd0e <|
  consChunk 288 0x80000000000000090945dd2a7ffffffffffffffec2401f26800000000000000b92f7cc16 <|
  consChunk 288 0x80000000f896754901f7de2680000000e72a7d2b3a47e76180000000000000010104bfe3 <|
  consChunk 288 0x80000000786c8d0800baec4b800000009fde3a1b1b9bd83680000000def037a7846e6291 <|
  consChunk 288 0x800000000718abacbfce5aa5800000003c6b4ac6a0b4b151800000005c3bc47727500b02 <|
  consChunk 288 0x800000000df94e801f99c4d7800000001ab612da9751adaa800000002b09fad52da1810d <|
  consChunk 288 0x8000000000f79ff8233bcb8b8000000007b03e8c187b2ac4800000000497c6c3756ad379 <|
  consChunk 288 0x8000000002e4cb46b4e7f51c800000000035e87a28caefc980000000051bfc67fe09cf2f <|
  consChunk 288 0x8000000001a6dc38e8634d988000000000ffe70a1fd5ba3f80000000011acf2ada6c7b9f <|
  consChunk 288 0x80000000001bde8a26f16cf180000000019ee7a8577639d7800000000020b8f474d0d5e4 <|
  consChunk 288 0x80000000000000001450eb0780000000001b94f4ef1740bf8000000001072fdc580a71e8 <|
  0x80000000000344aa63f41edd80000000000344101180e9a380000000000000000191b948

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7879` pass. -/
theorem node7879_first : firstCheck 7879 node7879 = true := by
  cega

/-- The fields `13` to `24` of the node `7879` pass. -/
theorem node7879_second : fieldsCheck 13 12 7879 node7879 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
