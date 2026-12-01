/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0047
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `472` to `479` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `472` to `479`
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

* `node0472` to `node0479`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0472_first`, `_second` to `node0479_first`, `_second`: the two tests of a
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

/-- The stored value of the node `472`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0472 : ℕ :=
  consChunk 288 0x800000000000005052a306227fffffffffffffe12419061d8000000000000095d47faa25 <|
  consChunk 288 0x7fffffffffffffd0f7c928a4800000000000001b54ed8e147fffffffffffffd266a2ea4d <|
  consChunk 288 0x7fffffffffffffda02a5b66880000000000000074b732d83800000000000000014f8c084 <|
  consChunk 288 0x7ffffffffffffff13d6ec7d580000000000000124efc2b1f8000000000000012a78e25ea <|
  consChunk 288 0x7ffffffffffffffd28f3957f800000000000000495f0c4ac7fffffffffffffe7fa6c7a54 <|
  consChunk 288 0x7fffffffffffffeca2ef9bf180000000000000136c209d2380000000000000023c953e0f <|
  consChunk 288 0x8000000000000003506648b78000000000000009e6b50b6e80000000000000033921915d <|
  consChunk 288 0x800000000000000845f748767ffffffffffffff3621f9bcb800000000000000f970aadad <|
  consChunk 288 0x80000000004e4a68efc9151c80000000046efd87d74bb603800000000000000c806f2089 <|
  consChunk 288 0x80000000002db79c215b4ff180000000005b4ac7385a4965800000000125b0f95e211e15 <|
  consChunk 288 0x8000000000033cd18d2588cd8000000000047dc334d508ee8000000000717859ff100582 <|
  consChunk 288 0x8000000000138621f86562b3800000000011c801dd59c86c800000000044b0bb7d8d6949 <|
  consChunk 288 0x80000000000937bb6f11a1e680000000001bc1ed8eae7e6e80000000000d795e6ca91d35 <|
  consChunk 288 0x80000000001b328468b610f6800000000003cd0ee4adceda8000000000051f130fb697cb <|
  consChunk 288 0x8000000000091450da51b07a800000000004e5fc7cbb0b0c8000000000107a1d433345fc <|
  consChunk 288 0x8000000000081380ee79129b800000000016f0bed80e2427800000000003afeb9870b66a <|
  consChunk 288 0x8000000000000000ef984187800000000007776c6ab423c6800000000009b2d6abfd9185 <|
  0x8000000000010b2af7435b5380000000000088670824017b80000000000000000c179a50

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `472` pass. -/
theorem node0472_first : firstCheck 472 node0472 = true := by
  cega

/-- The fields `13` to `24` of the node `472` pass. -/
theorem node0472_second : fieldsCheck 13 12 472 node0472 = true := by
  cega

/-- The stored value of the node `473`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0473 : ℕ :=
  consChunk 288 0x8000000000000051bd8aa9a87fffffffffffffe1372352028000000000000097df607fa7 <|
  consChunk 288 0x7fffffffffffffd08758bc77800000000000001c557ab7b17fffffffffffffd24db68e71 <|
  consChunk 288 0x7fffffffffffffd94f7bf9718000000000000007a769672a7fffffffffffffff4a0d21d4 <|
  consChunk 288 0x7ffffffffffffff0ee391a3780000000000000132eaf2ef18000000000000012299043da <|
  consChunk 288 0x7ffffffffffffffc4fcb14238000000000000004a79e35f27fffffffffffffe80f0e32bf <|
  consChunk 288 0x7fffffffffffffec4cbe9da18000000000000013d7cd44998000000000000001ed686da2 <|
  consChunk 288 0x8000000000000002db62981580000000000000094534e9608000000000000003627efbde <|
  consChunk 288 0x8000000000000007e7d504997ffffffffffffff2f1abb82f80000000000000102f7cbeac <|
  consChunk 288 0x80000000004c7f5e2df0271980000000046e563248e3bc4a800000000000000c4b176585 <|
  consChunk 288 0x80000000002f6ff9e9f5311a80000000005923c3518d3017800000000127e974fb98e8ab <|
  consChunk 288 0x8000000000036a57ce53b8798000000000047027025b30e48000000000707e131ccbcb32 <|
  consChunk 288 0x800000000014a05ce869d8f8800000000010975be183e44880000000004552254fb73ebc <|
  consChunk 288 0x8000000000093490ccb18c0680000000001ad5780cc7b53080000000000da0c2084ca68c <|
  consChunk 288 0x80000000001b8e8e4b2dbef9800000000003d6f7985e73438000000000054abbefa1b185 <|
  consChunk 288 0x80000000000869f3aa5ea595800000000004cca8c7237dd9800000000010932fd1055d6c <|
  consChunk 288 0x80000000000860092281558e8000000000178d6feae641aa800000000003a41378907928 <|
  consChunk 288 0x8000000000000000f3faafea8000000000070cd081af14e98000000000093d2ded3e1450 <|
  0x8000000000010b5224c5ff728000000000008886f4e4b63280000000000000000c33d782

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `473` pass. -/
theorem node0473_first : firstCheck 473 node0473 = true := by
  cega

/-- The fields `13` to `24` of the node `473` pass. -/
theorem node0473_second : fieldsCheck 13 12 473 node0473 = true := by
  cega

/-- The stored value of the node `474`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0474 : ℕ :=
  consChunk 288 0x80000000000000532b4f805f7fffffffffffffe14d1c7c5d8000000000000099ed97dec9 <|
  consChunk 288 0x7fffffffffffffd01a0206e4800000000000001d5a1faf557fffffffffffffd238ddb5cc <|
  consChunk 288 0x7fffffffffffffd89ed60fe1800000000000000804b631aa7ffffffffffffffe79a2375d <|
  consChunk 288 0x7ffffffffffffff0a1a2557180000000000000140ff7676c8000000000000011a41310ac <|
  consChunk 288 0x7ffffffffffffffb718804e28000000000000004b9fdfbef7fffffffffffffe82b1904ca <|
  consChunk 288 0x7fffffffffffffebfca50f95800000000000001440e98f6780000000000000019dd4561d <|
  consChunk 288 0x800000000000000263c7e67980000000000000089ad9681080000000000000038bf9db5f <|
  consChunk 288 0x8000000000000007816b7b367ffffffffffffff285a97d778000000000000010c56a3f09 <|
  consChunk 288 0x80000000004abbd0a46175a180000000046db493a47afc44800000000000000c0e42292c <|
  consChunk 288 0x8000000000312f4b54520c09800000000056fcfe66ca2d7880000000012a16db279c94fb <|
  consChunk 288 0x80000000000398d9a0449c4c8000000000047208d84d314480000000006f792ceca353e4 <|
  consChunk 288 0x800000000015bdbcfb40f1ff80000000000f6fa88b78fc3a800000000045e26abb7a0e90 <|
  consChunk 288 0x8000000000093172e3c0f7d9800000000019e257af0a91cc80000000000dc2e5097308fe <|
  consChunk 288 0x80000000001be1f652919da6800000000003e3c45e347b6d8000000000058629e7cd55ae <|
  consChunk 288 0x800000000007cb1129db4307800000000004b3d0ca07c068800000000010a0623fff1136 <|
  consChunk 288 0x800000000008a69ad103da8980000000001822716463d6708000000000039e704577175a <|
  consChunk 288 0x8000000000000000f872a52a800000000006a0bca6dbbe1a800000000008cb0d12dc3ad4 <|
  0x8000000000010b79bd07159680000000000088a74727463d80000000000000000c50339d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `474` pass. -/
theorem node0474_first : firstCheck 474 node0474 = true := by
  cega

/-- The fields `13` to `24` of the node `474` pass. -/
theorem node0474_second : fieldsCheck 13 12 474 node0474 = true := by
  cega

/-- The stored value of the node `475`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0475 : ℕ :=
  consChunk 288 0x80000000000000549ca4fafa7fffffffffffffe166cef533800000000000009bfe730ca7 <|
  consChunk 288 0x7fffffffffffffcfb065d1ea800000000000001e624775107fffffffffffffd2278b4e5f <|
  consChunk 288 0x7fffffffffffffd7f081f7fe80000000000000086378071d7ffffffffffffffda34b3bfe <|
  consChunk 288 0x7ffffffffffffff0580043178000000000000014f25e5aea8000000000000011175f8ae5 <|
  consChunk 288 0x7ffffffffffffffa8e2546f78000000000000004cd08f9677fffffffffffffe84ee953ab <|
  consChunk 288 0x7fffffffffffffebb2c9ce668000000000000014a75da22680000000000000014df28cce <|
  consChunk 288 0x8000000000000001e9d69ebc8000000000000007e7d6afb08000000000000003b586c9b3 <|
  consChunk 288 0x800000000000000712a1322d7ffffffffffffff21e774ebb80000000000000115857eacb <|
  consChunk 288 0x800000000048ffc85fc0a75480000000046d1945f1cceff9800000000000000bc9e4d931 <|
  consChunk 288 0x800000000032f57473d505a9800000000054d69e2e0c6b9680000000012c3894ceb8c84f <|
  consChunk 288 0x800000000003c83f7c910fa68000000000048355ffe138f980000000006e6a15d8ede226 <|
  consChunk 288 0x800000000016dd81669fa67e80000000000e51a476f4cf2880000000004661210a8ec97c <|
  consChunk 288 0x8000000000092e5f93ef07a3800000000018e96c9d621ce980000000000ddfb1dd51f35b <|
  consChunk 288 0x80000000001c2c6659a57f4a800000000003f34758c5648e800000000005d11c9aca279c <|
  consChunk 288 0x80000000000738ac382c9c128000000000049b7701f5466c800000000010a1a5499cb9be <|
  consChunk 288 0x800000000008e6bd6b993ad9800000000018aed3f19b76df8000000000039eec75a7df03 <|
  consChunk 288 0x8000000000000000fd00840280000000000633fe32fcd6fb8000000000085d6c91f8989e <|
  0x8000000000010ba1c577d62280000000000088c804b9b4eb80000000000000000c6cae19

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `475` pass. -/
theorem node0475_first : firstCheck 475 node0475 = true := by
  cega

/-- The fields `13` to `24` of the node `475` pass. -/
theorem node0475_second : fieldsCheck 13 12 475 node0475 = true := by
  cega

/-- The stored value of the node `476`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0476 : ℕ :=
  consChunk 288 0x8000000000000056122f36637fffffffffffffe184f45fa6800000000000009e114ecefc <|
  consChunk 288 0x7fffffffffffffcf4b1bc859800000000000001f6d674e8f7fffffffffffffd2193f09f8 <|
  consChunk 288 0x7fffffffffffffd7445454278000000000000008c3ca88f87ffffffffffffffcc6a3abc1 <|
  consChunk 288 0x7ffffffffffffff011a6c3338000000000000015d56fdda7800000000000001083bb40b6 <|
  consChunk 288 0x7ffffffffffffff9a5a339b18000000000000004e0b921a27fffffffffffffe87ad6bcac <|
  consChunk 288 0x7fffffffffffffeb6f539c8f80000000000000150b0ef42e8000000000000000fddd9158 <|
  consChunk 288 0x80000000000000016dd1e24080000000000000072c63a42f8000000000000003df1c0d2e <|
  consChunk 288 0x80000000000000069b6381be7ffffffffffffff1bc7288938000000000000011e7cb7a2c <|
  consChunk 288 0x8000000000474ad72ba9e71180000000046c82e304a48a8d800000000000000b7df998c0 <|
  consChunk 288 0x800000000034c1f5cf1d7168800000000052b14b98e6242280000000012e4f30f83854cb <|
  consChunk 288 0x800000000003f879445dbd04800000000004a3f5c9ae4eb180000000006d50b2f8a371ef <|
  consChunk 288 0x800000000017fec7bd4e7e0e80000000000d3e293de2679a800000000046ce4122126cec <|
  consChunk 288 0x8000000000092b54f26e2050800000000017eb7c8c0f0ca880000000000df70517dba03f <|
  consChunk 288 0x80000000001c6d9c6251f6b98000000000040553be5360408000000000062b431028c776 <|
  consChunk 288 0x800000000006b3be250740b3800000000004839ddcb5a20e800000000010970bc2682b1c <|
  consChunk 288 0x800000000009200038caf99580000000001931ab628dd00c800000000003a5682c7c238b <|
  consChunk 288 0x800000000000000101a4b0f5800000000005c75dc1f32c3b800000000007f53e81ec927a <|
  0x8000000000010bca0e68428b80000000000088e8fbda5b8780000000000000000c894b7d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `476` pass. -/
theorem node0476_first : firstCheck 476 node0476 = true := by
  cega

/-- The fields `13` to `24` of the node `476` pass. -/
theorem node0476_second : fieldsCheck 13 12 476 node0476 = true := by
  cega

/-- The stored value of the node `477`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0477 : ℕ :=
  consChunk 288 0x80000000000000578c5ed3b47fffffffffffffe1a80fcbb680000000000000a025bb4b13 <|
  consChunk 288 0x7fffffffffffffceea98969380000000000000207b1afdf27fffffffffffffd20da4dce4 <|
  consChunk 288 0x7fffffffffffffd69a3c7fe2800000000000000925bebe987ffffffffffffffbe365708c <|
  consChunk 288 0x7fffffffffffffefcedf53118000000000000016b8c7ace1800000000000000fe9570a36 <|
  consChunk 288 0x7ffffffffffffff8b8119f458000000000000004f50a81a97fffffffffffffe8af288a92 <|
  consChunk 288 0x7fffffffffffffeb326faa3480000000000000156bda0d398000000000000000adb40b35 <|
  consChunk 288 0x8000000000000000effcd7b2800000000000000668b31797800000000000000408b2e85a <|
  consChunk 288 0x80000000000000061ba9d3fc7ffffffffffffff15ff4746c800000000000001273508db6 <|
  consChunk 288 0x8000000000459c35e802c2c580000000046bee574a6d4711800000000000000b2a81a74f <|
  consChunk 288 0x80000000003693f365161e528000000000508e17b276ba518000000001305c3f6b8e3dad <|
  consChunk 288 0x800000000004297e4d817bba800000000004d3d1be70f72680000000006c2c7864b3c104 <|
  consChunk 288 0x800000000019208e00bbd82d80000000000c3620fe35cb0d8000000000472a1b192757f8 <|
  consChunk 288 0x80000000000928512d54a9ca800000000016e93a6af07c1280000000000e08afdac0abe8 <|
  consChunk 288 0x80000000001ca5691a77a17580000000000419bf15481c0b800000000006943f341d2ba9 <|
  consChunk 288 0x8000000000063d31635d7de78000000000046c47bd67255380000000001080c796e4452c <|
  consChunk 288 0x80000000000951fb9b42f88d800000000019aa10f8f037de800000000003b1b85aa9f7bd <|
  consChunk 288 0x8000000000000001065f92558000000000055b9f124da15f800000000007936d614b63ca <|
  0x8000000000010bf25f35ea688000000000008909f14c83b380000000000000000ca6114f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `477` pass. -/
theorem node0477_first : firstCheck 477 node0477 = true := by
  cega

/-- The fields `13` to `24` of the node `477` pass. -/
theorem node0477_second : fieldsCheck 13 12 477 node0477 = true := by
  cega

/-- The stored value of the node `478`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0478 : ℕ :=
  consChunk 288 0x80000000000000590b57d0ff7fffffffffffffe1d053a81a80000000000000a23b94e2d5 <|
  consChunk 288 0x7fffffffffffffce8f1b876580000000000000218b38a90d7fffffffffffffd204ab05d0 <|
  consChunk 288 0x7fffffffffffffd5f2530c348000000000000009895581d27ffffffffffffffaf978c3e4 <|
  consChunk 288 0x7fffffffffffffef8fe2ccd880000000000000179c1b5ef5800000000000000f48427d03 <|
  consChunk 288 0x7ffffffffffffff7c596d2a3800000000000000509fbc0d87fffffffffffffe8ec0d3668 <|
  consChunk 288 0x7fffffffffffffeafc56773b8000000000000015c98e21e980000000000000005d9b617d <|
  consChunk 288 0x800000000000000070986ba980000000000000059ceed7128000000000000004324845dc <|
  consChunk 288 0x80000000000000059377ced07ffffffffffffff1094fc8dc8000000000000012fa7c2191 <|
  consChunk 288 0x800000000043f2f43126133380000000046b57926ff02d99800000000000000acf875065 <|
  consChunk 288 0x8000000000386a509b3d708e80000000004e6e4a313a8ebb80000000013261f2526c9cf6 <|
  consChunk 288 0x8000000000045b4b8ed8b94980000000000512dae012ba7180000000006afc9aa8791cdc <|
  consChunk 288 0x80000000001a41bbfebd6a5e80000000000b3a7560339c178000000000477537eb3529cd <|
  consChunk 288 0x8000000000092552648abbd6800000000015e353039d18d480000000000e147e0ff28bb1 <|
  consChunk 288 0x80000000001cd3abd46cb2ba800000000004306177d000a88000000000070ba8092078f4 <|
  consChunk 288 0x800000000005d5db7ea578248000000000045576fdbca4118000000000105f2387b088cb <|
  consChunk 288 0x8000000000097c53b710069180000000001a172700d6de7d800000000003c3a6a38fb4a8 <|
  consChunk 288 0x80000000000000010b31904c800000000004f181728c567680000000000738db2489bcc4 <|
  0x8000000000010c1a70156aed800000000000892a99cf63c980000000000000000cc306c8

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `478` pass. -/
theorem node0478_first : firstCheck 478 node0478 = true := by
  cega

/-- The fields `13` to `24` of the node `478` pass. -/
theorem node0478_second : fieldsCheck 13 12 478 node0478 = true := by
  cega

/-- The stored value of the node `479`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0479 : ℕ :=
  consChunk 288 0x800000000000005a8ee8e06c7fffffffffffffe1fd991c6880000000000000a4530ca432 <|
  consChunk 288 0x7fffffffffffffce38a7a12980000000000000229dd817d67fffffffffffffd1fe89cec3 <|
  consChunk 288 0x7fffffffffffffd54cdf76688000000000000009ee7d51a57ffffffffffffffa08fa4d59 <|
  consChunk 288 0x7fffffffffffffef54d6bb5c80000000000000187f3e7d76800000000000000ea066da47 <|
  consChunk 288 0x7ffffffffffffff6ce72bb3080000000000000051f8dfd207fffffffffffffe93196cd92 <|
  consChunk 288 0x7fffffffffffffeacd4df57b800000000000001623eb897480000000000000000dc1188a <|
  consChunk 288 0x7fffffffffffffffefe1fd788000000000000004c935aa9280000000000000045bdc9bed <|
  consChunk 288 0x800000000000000502ddf6e07ffffffffffffff0b8cf37bf80000000000000137cedd248 <|
  consChunk 288 0x8000000000424e2f0f8c9d6580000000046aba6e51c2b590800000000000000a6d1efb52 <|
  consChunk 288 0x80000000003a43db3516fc9c80000000004c532527a51921800000000134629b7708ef89 <|
  consChunk 288 0x8000000000048de046a33333800000000005610a2f553b2e800000000069c04ddaa5ce38 <|
  consChunk 288 0x80000000001b61323d6019af80000000000a4bfe4e3c5743800000000047b03011b8ebc4 <|
  consChunk 288 0x800000000009225680ddbde0800000000014da7b3e44392b80000000000e1a3f0f702c70 <|
  consChunk 288 0x80000000001cf84ce94e08fe8000000000044914da8f61448000000000079109db561fcd <|
  consChunk 288 0x8000000000057e779857315a8000000000043f2deaf7d2a9800000000010327b1593ae1f <|
  consChunk 288 0x8000000000099ebbf5ba227980000000001a781d41900bd9800000000003daf2321ed79c <|
  consChunk 288 0x8000000000000001101b14e380000000000489c036ea8d3f800000000006e6604e197bb4 <|
  0x8000000000010c41e52a335b800000000000894a94ee3d6c80000000000000000ce03551

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `479` pass. -/
theorem node0479_first : firstCheck 479 node0479 = true := by
  cega

/-- The fields `13` to `24` of the node `479` pass. -/
theorem node0479_second : fieldsCheck 13 12 479 node0479 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
