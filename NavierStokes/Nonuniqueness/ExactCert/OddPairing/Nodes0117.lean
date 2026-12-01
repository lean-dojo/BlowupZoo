/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0105
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `936` to `943` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `936` to `943`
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

* `node0936` to `node0943`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0936_first`, `_second` to `node0943_first`, `_second`: the two tests of a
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

/-- The stored value of the node `936`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0936 : ℕ :=
  consChunk 288 0x800000000000e81b4e6262ea8000000000035a2dcfab74257ffffffffffc53881ea12f6f <|
  consChunk 288 0x800000000000816e2078df767fffffffffff25b76c91e8717fffffffffff24c7eaae7e77 <|
  consChunk 288 0x7fffffffffff998daa4ea2508000000000002efb82cb81a07fffffffffff8ee7d4fa98d0 <|
  consChunk 288 0x80000000000013943761b2557fffffffffffac88f8f246e28000000000002eb0d985d28a <|
  consChunk 288 0x7fffffffffffc611167a347f7fffffffffffe5652de807658000000000000c3638482704 <|
  consChunk 288 0x800000000000090f19b9d1ba8000000000001e66d40d9a937ffffffffffffaeeb05e30c6 <|
  consChunk 288 0x80000000000002fe8ac83e308000000000001d5fa7cee2357fffffffffffef77bb4f0b99 <|
  consChunk 288 0x7ffffffffffff6143abe09a57ffffffffffff17bcd21be087fffffffffffe843241eb454 <|
  consChunk 288 0x80000000015693d31b3bffd78000000001be3ac74253586f7ffffffffffffdf6d55aab88 <|
  consChunk 288 0x80000000002139b87205a8418000000000578a12fc5334668000000000a10e3966a2f271 <|
  consChunk 288 0x800000000055398c426ef661800000000003683f31538632800000000005996e883710d0 <|
  consChunk 288 0x800000000064cc3707fcf6a180000000002e8d5c6d84d2c080000000001801c968345d6c <|
  consChunk 288 0x800000000002947d45f2917380000000001e1548ec63883e8000000000306a117403a70d <|
  consChunk 288 0x8000000000033b235c9ce9748000000000066160f3591659800000000028640b868984eb <|
  consChunk 288 0x800000000009f25eca2b5867800000000003b76a14f314cd800000000010b9e07bfab458 <|
  consChunk 288 0x8000000000077860f085632a800000000000f1d95609853f8000000000097ed6eb52cf49 <|
  consChunk 288 0x80000000000061cdaefc629d8000000000052b44d551db09800000000001ef8f1d1e3a4c <|
  0x800000000000a6ee87fb8eb2800000000005fd682326cf0c8000000000000009fe88f87f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `936` pass. -/
theorem node0936_first : firstCheck 936 node0936 = true := by
  cega

/-- The fields `13` to `24` of the node `936` pass. -/
theorem node0936_second : fieldsCheck 13 12 936 node0936 = true := by
  cega

/-- The stored value of the node `937`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0937 : ℕ :=
  consChunk 288 0x800000000000e77b94bd27f480000000000355087821f1677ffffffffffc579be0e407cb <|
  consChunk 288 0x8000000000007ffdada49c5a7fffffffffff261ab8e688067fffffffffff2693d395ae1b <|
  consChunk 288 0x7fffffffffff9a9c5610911e8000000000002e78c63bfb907fffffffffff8eb4aec354e0 <|
  consChunk 288 0x80000000000012aa31487d737fffffffffffacd01702afc08000000000002ece6ea505b6 <|
  consChunk 288 0x7fffffffffffc5d64144a66b7fffffffffffe5b55cf0f0cc8000000000000c4eb275a769 <|
  consChunk 288 0x800000000000095cd01e0e928000000000001dc15580f3687ffffffffffffb514ffaef73 <|
  consChunk 288 0x80000000000002a213727cc38000000000001e127b86aeb67fffffffffffefb30c6e2e81 <|
  consChunk 288 0x7ffffffffffff587d770a6f17ffffffffffff16c74b9a8e87fffffffffffe90dbb3312cf <|
  consChunk 288 0x800000000159ae3244ff4a038000000001c2a8bd9a1e5c1f7ffffffffffffd92e8855998 <|
  consChunk 288 0x800000000022bb2e8b14a6d88000000000597369503726b68000000000a2f6b6feda9b51 <|
  consChunk 288 0x8000000000565088e97962b8800000000003bcddd7936e588000000000064553fbaef6aa <|
  consChunk 288 0x800000000065466bca26bb3c80000000002d3bba7ae7c3be800000000016d29f1fed7c6b <|
  consChunk 288 0x800000000002bdaa4c72921f80000000001d6cea29f0c8be800000000033a0a724c493d1 <|
  consChunk 288 0x8000000000039de4ebe71ca9800000000006b05731308f168000000000298ec7f65e4f33 <|
  consChunk 288 0x80000000000ae94bf5fa19e4800000000003d1febce538c380000000001112187edde0a1 <|
  consChunk 288 0x800000000007a0bdd09bf36a800000000000fb5be66210a0800000000009b6b0d04b494a <|
  consChunk 288 0x800000000000614be09714e680000000000543334f8fef0d8000000000019345041eea7d <|
  0x800000000000a6f99be21ceb800000000005febf6c0090d4800000000000000a010f715e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `937` pass. -/
theorem node0937_first : firstCheck 937 node0937 = true := by
  cega

/-- The fields `13` to `24` of the node `937` pass. -/
theorem node0937_second : fieldsCheck 13 12 937 node0937 = true := by
  cega

/-- The stored value of the node `938`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0938 : ℕ :=
  consChunk 288 0x800000000000e6af3e4e00b38000000000034f0f689fa2817ffffffffffc5c7861f21dd6 <|
  consChunk 288 0x8000000000007e6d886685c47fffffffffff26ac6a056e497fffffffffff2898b133c9f6 <|
  consChunk 288 0x7fffffffffff9bc302e94eed8000000000002deb52fa06c57fffffffffff8e9af32dc089 <|
  consChunk 288 0x80000000000011bcb3650bba7fffffffffffad2ce8f621378000000000002ee24927a435 <|
  consChunk 288 0x7fffffffffffc5ad20ca627f7fffffffffffe60b67053ac58000000000000c679968e98d <|
  consChunk 288 0x80000000000009a4277bdd128000000000001d16452de8667ffffffffffffbb620051438 <|
  consChunk 288 0x80000000000002429437ad5c8000000000001ebbae0237057fffffffffffeff20046e76e <|
  consChunk 288 0x7ffffffffffff4fbce2ed2667ffffffffffff164ac84aa7b7fffffffffffe9dd994e1926 <|
  consChunk 288 0x80000000015cfb7f9a8ee60c8000000001c760f2dcfad6417ffffffffffffd315f7b8f32 <|
  consChunk 288 0x8000000000244b635f3d660880000000005b6d4f32dfd89c8000000000a4f6b1647a7e59 <|
  consChunk 288 0x8000000000575731d201d29d8000000000041ee58f0d08b1800000000006ff20d3574ca7 <|
  consChunk 288 0x800000000065a1ce0762fb0880000000002be217c2a2a9a5800000000015a668c5ec1d77 <|
  consChunk 288 0x800000000002e82ed04c8d4480000000001cbba4d6cca105800000000036ea2f66359ebb <|
  consChunk 288 0x800000000004063464a78c298000000000070acf321a63a580000000002aa8400c4e2551 <|
  consChunk 288 0x80000000000bec47fc3b6a55800000000003ee16b15dccfc80000000001160aa74dbdd75 <|
  consChunk 288 0x800000000007c6fad2cf47cc80000000000111e20bb8ecc1800000000009f9a54b4a1a45 <|
  consChunk 288 0x80000000000060b37c540f5a80000000000558bc32ac073d80000000000141c7458f9fa8 <|
  0x800000000000a708a11036538000000000060067a0a3a12b800000000000000a027496a5

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `938` pass. -/
theorem node0938_first : firstCheck 938 node0938 = true := by
  cega

/-- The fields `13` to `24` of the node `938` pass. -/
theorem node0938_second : fieldsCheck 13 12 938 node0938 = true := by
  cega

/-- The stored value of the node `939`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0939 : ℕ :=
  consChunk 288 0x800000000000e5b6d23e278f8000000000034849c705a7d47ffffffffffc62192195b3dc <|
  consChunk 288 0x8000000000007cbf0a1a080c7fffffffffff276bb0755b0f7fffffffffff2ad427ea6a0b <|
  consChunk 288 0x7fffffffffff9d00fae01ef88000000000002d53c8d72acd7fffffffffff8e9a2dd20038 <|
  consChunk 288 0x80000000000010cc88e867147fffffffffffad9f6a4553438000000000002eecef67a897 <|
  consChunk 288 0x7fffffffffffc595ea2e24357fffffffffffe666f93891c78000000000000c813860cec3 <|
  consChunk 288 0x80000000000009e4c7d457398000000000001c663b8ab1df7ffffffffffffc1cdce72cfe <|
  consChunk 288 0x80000000000001e067fca8238000000000001f5aba582c677ffffffffffff03453ec20a5 <|
  consChunk 288 0x7ffffffffffff470968411607ffffffffffff16469052f977fffffffffffeab204505e20 <|
  consChunk 288 0x800000000160764afa39595a8000000001cc5d8b92af9cc47ffffffffffffcd2730db46a <|
  consChunk 288 0x800000000025ea7563f57f3680000000005d76af303614ea8000000000a70cb4067ed104 <|
  consChunk 288 0x8000000000584bac3cbc64f58000000000048e6254deaa9b800000000007c6fb32c582db <|
  consChunk 288 0x800000000065dcba7ec0f6e980000000002a808fdf027adc8000000000147d6f66d17e14 <|
  consChunk 288 0x80000000000313e2e93f31e380000000001c01fc57b8cfe480000000003a43a642b7cbda <|
  consChunk 288 0x8000000000047383470a397780000000000770f3c45f15ff80000000002baebc46924088 <|
  consChunk 288 0x80000000000cf9a41f3b15988000000000040b94742e21d5800000000011a53629b85f6c <|
  consChunk 288 0x800000000007ebdcdb0c071b80000000000135468e156b8780000000000a489c85c85ea3 <|
  consChunk 288 0x800000000000600525ac7ad88000000000056b7da9035483800000000000fbc203fdf6db <|
  0x800000000000a71d7f564220800000000006016af6054b02800000000000000a029f6808

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `939` pass. -/
theorem node0939_first : firstCheck 939 node0939 = true := by
  cega

/-- The fields `13` to `24` of the node `939` pass. -/
theorem node0939_second : fieldsCheck 13 12 939 node0939 = true := by
  cega

/-- The stored value of the node `940`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0940 : ℕ :=
  consChunk 288 0x800000000000e492fc2322f880000000000340bfb46af4157ffffffffffc6878c5b913dd <|
  consChunk 288 0x8000000000007af3b45206197fffffffffff2857960888ad7fffffffffff2d4396962e14 <|
  consChunk 288 0x7fffffffffff9e556d4be3d48000000000002cb2d6a7f3a67fffffffffff8eb1d9c32936 <|
  consChunk 288 0x8000000000000fda85d5b5827fffffffffffae2785a563bc8000000000002eeeee7e4cc8 <|
  consChunk 288 0x7fffffffffffc590c75e09487fffffffffffe6c7b86b25738000000000000c9bda01ab8d <|
  consChunk 288 0x8000000000000a1e5ce74aa28000000000001bb1d972e4d97ffffffffffffc85414f8e06 <|
  consChunk 288 0x800000000000017bec02ad818000000000001fef1f471c3c7ffffffffffff079bf4946a4 <|
  consChunk 288 0x7ffffffffffff3e6aadeff9f7ffffffffffff16b97918b5d7fffffffffffeb8a39786b8b <|
  consChunk 288 0x8000000001641926a11c37b78000000001d19851c0fd71437ffffffffffffc765cbc830e <|
  consChunk 288 0x80000000002798619301ce4c80000000005f8e6743e4e3898000000000a9370ca15abef2 <|
  consChunk 288 0x8000000000592c316a3e10408000000000050b63e23a7d608000000000089d02d0b28490 <|
  consChunk 288 0x800000000065f59f39976fb7800000000029175f3976adab8000000000135805abc04ea9 <|
  consChunk 288 0x800000000003409a38bbfdaf80000000001b4082258584e380000000003da9cb3f87c72e <|
  consChunk 288 0x800000000004e5367f39efe6800000000007e2d1d24a9bcd80000000002ca08f0eefc3a8 <|
  consChunk 288 0x80000000000e0f9330a9a51a8000000000042a55e973ea2b800000000011df6c9d3cfe32 <|
  consChunk 288 0x8000000000081043219abe408000000000016547287dda0680000000000aa4626cce4c48 <|
  consChunk 288 0x8000000000005f419aa048e68000000000057b349adcd083800000000000c1c929019a1a <|
  0x800000000000a7340fe67a9d80000000000601cc2ba11629800000000000000a018b640e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `940` pass. -/
theorem node0940_first : firstCheck 940 node0940 = true := by
  cega

/-- The fields `13` to `24` of the node `940` pass. -/
theorem node0940_second : fieldsCheck 13 12 940 node0940 = true := by
  cega

/-- The stored value of the node `941`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0941 : ℕ :=
  consChunk 288 0x800000000000e344889a1aea800000000003387a4134bd957ffffffffffc6f91249a7fdd <|
  consChunk 288 0x800000000000790d2e11b3d07fffffffffff296f014f9fe57fffffffffff2fe41b14bc9d <|
  consChunk 288 0x7fffffffffff9fbf706e6ff78000000000002c09390f697a7fffffffffff8ee1643f9560 <|
  consChunk 288 0x8000000000000ee785771bf57fffffffffffaec515593f9b8000000000002ee8d7c51784 <|
  consChunk 288 0x7fffffffffffc59dd735e2c77fffffffffffe72d41cc32ec8000000000000cb7c6b6fde9 <|
  consChunk 288 0x8000000000000a50971c71b68000000000001af9c70f955f7ffffffffffffcef06d284f5 <|
  consChunk 288 0x80000000000001157edd7d8c80000000000020785f543aed7ffffffffffff0c1f5ae6835 <|
  consChunk 288 0x7ffffffffffff35e8862ed3d7ffffffffffff17a1eb828dd7fffffffffffec656e604b4c <|
  consChunk 288 0x800000000167debc37181d658000000001d70a81e4bfb3c77ffffffffffffc1d5748dffb <|
  consChunk 288 0x80000000002954f7418d7c23800000000061b3524f727eff8000000000ab73b073f3ff7d <|
  consChunk 288 0x800000000059f710f095957e80000000000595fc0369d6a380000000000981526caaf27d <|
  consChunk 288 0x800000000065eaff99c0db6f800000000027a6e4168a52ff8000000000123687d4bc72f0 <|
  consChunk 288 0x8000000000036e24185f74e780000000001a77d75a5eb3b2800000000041192423dc03f8 <|
  consChunk 288 0x8000000000055aa756b36f1c800000000008605573f2431280000000002d7c16dea480c7 <|
  consChunk 288 0x80000000000f2c2c05227ca38000000000044a342989665d8000000000120f10b3125258 <|
  consChunk 288 0x8000000000083522874f719a800000000001a1847df9c44580000000000b0da060e96002 <|
  consChunk 288 0x8000000000005e69b2b360bf80000000000587c0143f393a8000000000009455ca0d6045 <|
  0x800000000000a75b6fbd609f80000000000601ddf31eb2fa8000000000000009ff3e85fd

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `941` pass. -/
theorem node0941_first : firstCheck 941 node0941 = true := by
  cega

/-- The fields `13` to `24` of the node `941` pass. -/
theorem node0941_second : fieldsCheck 13 12 941 node0941 = true := by
  cega

/-- The stored value of the node `942`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0942 : ℕ :=
  consChunk 288 0x800000000000e1cc62ca028f8000000000032f8361966c517ffffffffffc775b50bf111f <|
  consChunk 288 0x800000000000770d42238a207fffffffffff2ab0b8048df07fffffffffff32b2955acab2 <|
  consChunk 288 0x7fffffffffffa13e02248f2c8000000000002b57b9667a747fffffffffff8f282e089566 <|
  consChunk 288 0x8000000000000df469053fe37fffffffffffaf77e2b1a8e78000000000002edb3f790615 <|
  consChunk 288 0x7fffffffffffc5bd2cf2e2b97fffffffffffe7972b8b888d8000000000000cd543ef5345 <|
  consChunk 288 0x8000000000000a7b2bf5b1cf8000000000001a3eb2ee76397ffffffffffffd59e660b915 <|
  consChunk 288 0x80000000000000ad7f9bde5a80000000000020f6017d9c057ffffffffffff10ca68177ff <|
  consChunk 288 0x7ffffffffffff2d8ae92dfab7ffffffffffff18fdee302397fffffffffffed42d1e31c17 <|
  consChunk 288 0x80000000016bc1c627c60d1b8000000001dcac96c4ce0b967ffffffffffffbc79eda082b <|
  consChunk 288 0x80000000002b1fce8e19489e800000000063e44825c2463e8000000000adc02705e764aa <|
  consChunk 288 0x80000000005aaab26c8c00e68000000000062e3be295e74680000000000a73fff2c57557 <|
  consChunk 288 0x800000000065bb7a413b25748000000000262f9d57955bd1800000000011195d195aa8de <|
  consChunk 288 0x8000000000039c4bd11627b6800000000019a8ac5d6b00308000000000448e003bcd0fe9 <|
  consChunk 288 0x800000000005d324863190de800000000008e9476cb38cb880000000002e3fc147a30d5d <|
  consChunk 288 0x8000000000104d6c6aded0178000000000046b036008566380000000001233f6f58d7ed9 <|
  consChunk 288 0x8000000000085b7fd4434c43800000000001e982670cc3ca80000000000b84d702a877cc <|
  consChunk 288 0x8000000000005d7e5da3131480000000000591232b17b2da80000000000073c3d01b8cea <|
  0x800000000000a7867e0ddfca800000000006014c811f8ab48000000000000009fc461d74

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `942` pass. -/
theorem node0942_first : firstCheck 942 node0942 = true := by
  cega

/-- The fields `13` to `24` of the node `942` pass. -/
theorem node0942_second : fieldsCheck 13 12 942 node0942 = true := by
  cega

/-- The stored value of the node `943`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0943 : ℕ :=
  consChunk 288 0x800000000000e02b92f8d2d980000000000325e5e1f5d1b77ffffffffffc7fcfa6404005 <|
  consChunk 288 0x80000000000074f5de715bc27fffffffffff2c1b6065c8d67fffffffffff35aba95c235e <|
  consChunk 288 0x7fffffffffffa2d007b80afe8000000000002a9f2cbe910b7fffffffffff8f858b703308 <|
  consChunk 288 0x8000000000000d02168dbcae7fffffffffffb03fa4c8b91e8000000000002ec6bc6f9747 <|
  consChunk 288 0x7fffffffffffc5eecefdb4b27fffffffffffe80505b2b2288000000000000cf4941be1b8 <|
  consChunk 288 0x8000000000000a9dd61b56aa80000000000019815144516c7ffffffffffffdc59882fd04 <|
  consChunk 288 0x80000000000000444d34561e8000000000002167927b35027ffffffffffff1597e08e969 <|
  consChunk 288 0x7ffffffffffff2559ecee6ab7ffffffffffff1acb3262bd87fffffffffffee218cf216d4 <|
  consChunk 288 0x80000000016fbcec2bce3cf18000000001e2761ddfffa6a17ffffffffffffb7570b8d5a0 <|
  consChunk 288 0x80000000002cf842ef8251d88000000000662012d8d5aca28000000000b0197e8dcc1b97 <|
  consChunk 288 0x80000000005b459734094d78800000000006d430a21c272f80000000000b751a5ed44f29 <|
  consChunk 288 0x80000000006565d08346975c800000000024b22761b4cd5e80000000001000f9e16294b9 <|
  consChunk 288 0x800000000003cad8dbc3bb42800000000018d3be8b54ae89800000000048047c850ded38 <|
  consChunk 288 0x8000000000064df35e58e50c8000000000097d4b5bd43b2e80000000002eea0f0993b165 <|
  consChunk 288 0x800000000011713cc4520caf8000000000048c92bed886d68000000000124e044d08288e <|
  consChunk 288 0x80000000000884690418794d8000000000023ca88aca67d080000000000c0a5870cd26af <|
  consChunk 288 0x8000000000005c80a1d3265c80000000000597855cfb256c800000000000604ff5475e40 <|
  0x800000000000a7b1ee6a775f8000000000060010f005965e8000000000000009f81d41a8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `943` pass. -/
theorem node0943_first : firstCheck 943 node0943 = true := by
  cega

/-- The fields `13` to `24` of the node `943` pass. -/
theorem node0943_second : fieldsCheck 13 12 943 node0943 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
