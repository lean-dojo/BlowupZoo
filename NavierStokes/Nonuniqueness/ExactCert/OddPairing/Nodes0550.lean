/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0538
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4400` to `4407` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4400` to `4407`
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

* `node4400` to `node4407`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4400_first`, `_second` to `node4407_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4400`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4400 : ℕ :=
  consChunk 288 0x800000000000043e83c8434880000000000005116402345e7ffffffffffffac6f45c0c93 <|
  consChunk 288 0x80000000000001ff9d49429d7ffffffffffffd8a812ee0217ffffffffffffcd8d03f0cb9 <|
  consChunk 288 0x7ffffffffffffec8a2111089800000000000008187d5d6827ffffffffffffe7b4a2a77b2 <|
  consChunk 288 0x800000000000005bd8199bfc7fffffffffffff56150e972b80000000000000e952634508 <|
  consChunk 288 0x7fffffffffffff8622295a8b7fffffffffffffa0215492e68000000000000083945b76b8 <|
  consChunk 288 0x7fffffffffffffd1c959eb72800000000000006be5398efa800000000000000e6319a273 <|
  consChunk 288 0x7fffffffffffffef9e539e7c8000000000000045ffd824ac7fffffffffffffbcf8d566c8 <|
  consChunk 288 0x7fffffffffffffcac4af8ba27ffffffffffffff3ffe19e957fffffffffffffb89a0a406e <|
  consChunk 288 0x80000005e8ec82e7ede555ec80000006b8e71aeb429149468000000000000008b544f1ec <|
  consChunk 288 0x80000000fe0fcfe27734c99680000001cf899d8d1113fedf80000003b85c0a8c933103aa <|
  consChunk 288 0x800000000ae30c05a9e5d367800000005ffd05d87fcefcc480000000a0e7e224632ea55d <|
  consChunk 288 0x8000000015848548b18f6aec8000000028a1d832079f55f48000000043c3cf8f0c8e29a2 <|
  consChunk 288 0x80000000076766a2b3eb6972800000000b6dcf6ff09312188000000005dc75ec85f7a49d <|
  consChunk 288 0x8000000006ad3775cf0a704c800000000042c0a5b650c8df80000000091bced7b5f15579 <|
  consChunk 288 0x8000000003423a7149353f8480000000027f60a73bd5315180000000017a8b72183ef902 <|
  consChunk 288 0x8000000000271ef3ee8cef0a8000000003fef693fc8ac26580000000002eb028a8f828fe <|
  consChunk 288 0x80000000000000003b4a35e6800000000026750af152bd248000000002bda5745462179f <|
  0x800000000008c9557e24b67b800000000008ca5e659e5744800000000000000003397486

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4400` pass. -/
theorem node4400_first : firstCheck 4400 node4400 = true := by
  cega

/-- The fields `13` to `24` of the node `4400` pass. -/
theorem node4400_second : fieldsCheck 13 12 4400 node4400 = true := by
  cega

/-- The stored value of the node `4401`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4401 : ℕ :=
  consChunk 288 0x800000000000044138261dca8000000000000516b2b84d467ffffffffffffabff4f5892c <|
  consChunk 288 0x8000000000000200a7da4a8c7ffffffffffffd89a92d76f67ffffffffffffcd7b4f439af <|
  consChunk 288 0x7ffffffffffffec8025c93d18000000000000081d882ef5f7ffffffffffffe7a5ffbd644 <|
  consChunk 288 0x800000000000005bee744c217fffffffffffff55d42c7acc80000000000000e99bdce23f <|
  consChunk 288 0x7fffffffffffff85d2eba37e7fffffffffffff9fed8d66838000000000000083ee21098a <|
  consChunk 288 0x7fffffffffffffd1a949df7b800000000000006c12131fcc800000000000000e362d154a <|
  consChunk 288 0x7fffffffffffffef6869dd4c8000000000000046103587ee7fffffffffffffbcd024373d <|
  consChunk 288 0x7fffffffffffffcaaff9954f7ffffffffffffff3dc1496827fffffffffffffb87f13e295 <|
  consChunk 288 0x80000005e356e5b58d84078e80000006b4270c71556acc918000000000000008af3051cd <|
  consChunk 288 0x80000000fc9f1da5c90929ba80000001cce9ca2bc6bb9f2980000003b3ae8bcd93cf57c2 <|
  consChunk 288 0x800000000ad7c3a1a300f9ed800000005f97ad92e386a33a80000000a01de9c21a29d53f <|
  consChunk 288 0x800000001562ee3443acf3db80000000286f15bee55f63c780000000437da9d20ee028b4 <|
  consChunk 288 0x80000000075d42f24704d2ee800000000b5b9291d1a125a38000000005d1d98f333c6fe6 <|
  consChunk 288 0x8000000006a3e60790f6afe3800000000042783eef90862a80000000090f9caac72797cc <|
  consChunk 288 0x80000000033f20fb5b28d5a080000000027cff77b8c21968800000000179c5042cef8828 <|
  consChunk 288 0x800000000027ec8c84a609f88000000003fdb8f0b1e8abec80000000002f18b62af6d767 <|
  consChunk 288 0x80000000000000003bfd16ae8000000000269e3915d6d24f8000000002baa03795fc163a <|
  0x800000000008d182d053673f800000000008d288f6b8187080000000000000000339b7ca

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4401` pass. -/
theorem node4401_first : firstCheck 4401 node4401 = true := by
  cega

/-- The fields `13` to `24` of the node `4401` pass. -/
theorem node4401_second : fieldsCheck 13 12 4401 node4401 = true := by
  cega

/-- The stored value of the node `4402`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4402 : ℕ :=
  consChunk 288 0x8000000000000443bcc8bf0f800000000000051bcc7946c27ffffffffffffab926ff0828 <|
  consChunk 288 0x8000000000000201a243ae877ffffffffffffd88e784de007ffffffffffffcd6bb676e12 <|
  consChunk 288 0x7ffffffffffffec770732279800000000000008224496e377ffffffffffffe79839ffc9e <|
  consChunk 288 0x800000000000005c021845447fffffffffffff55998d22dc80000000000000e9da7cad3d <|
  consChunk 288 0x7fffffffffffff858732bbc97fffffffffffff9fbe550910800000000000008444d16c34 <|
  consChunk 288 0x7fffffffffffffd18c5e8d0a800000000000006c3b1a2870800000000000000e08987523 <|
  consChunk 288 0x7fffffffffffffef323c66a080000000000000461c33d1c07fffffffffffffbca8c94c07 <|
  consChunk 288 0x7fffffffffffffca9ce162c87ffffffffffffff3b9b1cb9f7fffffffffffffb86791ad1a <|
  consChunk 288 0x80000005ddbda9e526cdf63380000006af60000fcff07cde8000000000000008a6ab76a5 <|
  consChunk 288 0x80000000fb30b350134d415680000001ca4d49fca7f8b63d80000003af02e12f62c7187e <|
  consChunk 288 0x800000000acc7d33a6636b7d800000005f328eb7343fb6f9800000009f55015f23fbe8c4 <|
  consChunk 288 0x800000001541654f361b6b1b80000000283c44e3b0a5c831800000004337717d9cdf1982 <|
  consChunk 288 0x8000000007532696259ad3c9800000000b498df1de0acb3f8000000005c74d7a68c61699 <|
  consChunk 288 0x80000000069aa72736c2f34e8000000000422fa065efc4e3800000000903918124a8ad40 <|
  consChunk 288 0x80000000033c0e3cadb57a4880000000027aa562ffb6d31b800000000178f54f80bcaa27 <|
  consChunk 288 0x800000000028b78755102e898000000003fc744d46f9103680000000002f8581f0ed1430 <|
  consChunk 288 0x80000000000000003cb43c6a800000000026c1ba850f655d8000000002b77a37c52b7ad2 <|
  0x800000000008d99d0143805c800000000008daa05994ffc580000000000000000339edf7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4402` pass. -/
theorem node4402_first : firstCheck 4402 node4402 = true := by
  cega

/-- The fields `13` to `24` of the node `4402` pass. -/
theorem node4402_second : fieldsCheck 13 12 4402 node4402 = true := by
  cega

/-- The stored value of the node `4403`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4403 : ℕ :=
  consChunk 288 0x800000000000044610e4fc688000000000000520b041740c7ffffffffffffab28b84bf29 <|
  consChunk 288 0x80000000000002028c17f3347ffffffffffffd883c9d54717ffffffffffffcd5e41e48e4 <|
  consChunk 288 0x7ffffffffffffec6ecb6275d80000000000000826b0184d07ffffffffffffe78b586ac97 <|
  consChunk 288 0x800000000000005c12f5ccdf7fffffffffffff55654df78180000000000000ea0e096b31 <|
  consChunk 288 0x7fffffffffffff853f2f0cfe7fffffffffffff9f93b5b3e08000000000000084984abe66 <|
  consChunk 288 0x7fffffffffffffd172c2e712800000000000006c6028f644800000000000000dda734ea0 <|
  consChunk 288 0x7fffffffffffffeefbd8cf37800000000000004623b54f087fffffffffffffbc82d1f006 <|
  consChunk 288 0x7fffffffffffffca8b647c177ffffffffffffff398cfe1467fffffffffffffb8538cd94e <|
  consChunk 288 0x80000005d8204e82a8e16b7180000006aa917229c851bcdb80000000000000089baebb3b <|
  consChunk 288 0x80000000f9c45d0dac8629d880000001c7b3d54943f57d4880000003aa58a308c604a1ac <|
  consChunk 288 0x800000000ac13607db2413ac800000005ecd91e2e058ca0b800000009e8d03cbbb07a8c3 <|
  consChunk 288 0x80000000151fe3f7047fa61980000000280959428d33b0ce8000000042f11502cf91b779 <|
  consChunk 288 0x80000000074911aa3746bd6c800000000b37bcef459149818000000005bccf807a83e0a9 <|
  consChunk 288 0x80000000069178b5857ab2f7800000000041e6f1c2c69e9a8000000008f7a8b7635cd623 <|
  consChunk 288 0x800000000339018af8929eab80000000027852130b5e124b8000000001781bdeee27f20a <|
  consChunk 288 0x8000000000297f91cd138e3e8000000003fb26a1bd44812380000000002ff664038421cc <|
  consChunk 288 0x80000000000000003d6fbd1e800000000026dfe8c15911848000000002b433967c33ede1 <|
  0x800000000008e1a3f6145f01800000000008e2a47331e0f88000000000000000033a16ec

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4403` pass. -/
theorem node4403_first : firstCheck 4403 node4403 = true := by
  cega

/-- The fields `13` to `24` of the node `4403` pass. -/
theorem node4403_second : fieldsCheck 13 12 4403 node4403 = true := by
  cega

/-- The stored value of the node `4404`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4404 : ℕ :=
  consChunk 288 0x800000000000044833ad882880000000000005255d09fbfd7ffffffffffffaac23968101 <|
  consChunk 288 0x800000000000020364e8725e7ffffffffffffd87a8e049dc7ffffffffffffcd52f9fc08c <|
  consChunk 288 0x7ffffffffffffec677864a9c8000000000000082ac8360a47ffffffffffffe77f620219e <|
  consChunk 288 0x800000000000005c20fd73d67fffffffffffff55378b833980000000000000ea364b4bf2 <|
  consChunk 288 0x7fffffffffffff84fb117dfa7fffffffffffff9f6dba53468000000000000084e86aea2b <|
  consChunk 288 0x7fffffffffffffd15ca0b43d800000000000006c8119532f800000000000000dabd494d0 <|
  consChunk 288 0x7fffffffffffffeec54e91698000000000000046269dd9987fffffffffffffbc5e4cb99d <|
  consChunk 288 0x7fffffffffffffca7b8179b27ffffffffffffff37986778a7fffffffffffffb8430e365a <|
  consChunk 288 0x80000005d27e69a407a5f3e680000006a5baf6e795e50e4580000000000000088e32ed72 <|
  consChunk 288 0x80000000f859eca472fbc57480000001c51d2d6fb69ae5e080000003a5af7a2cccff96cc <|
  consChunk 288 0x800000000ab5ebc6babc8019800000005e68a2ada9544e73800000009dc5cffac291157a <|
  consChunk 288 0x8000000014fe64b9600fcf1b8000000027d6486a0c79087b8000000042aa85693e04310e <|
  consChunk 288 0x80000000073f043a4cf62d57800000000b261b998fa0f2518000000005b25dd53140abba <|
  consChunk 288 0x80000000068858c729f07bd98000000000419e51697c10c88000000008ebde30e2972012 <|
  consChunk 288 0x800000000335fa5235b3e27c800000000276052ab18d499a800000000177386df8b3ac4c <|
  consChunk 288 0x80000000002a445942be013f8000000003f9cdfcc8e120d28000000000306b2e66792f5c <|
  consChunk 288 0x80000000000000003e2faf2c800000000026f91c333c5f788000000002b0cc973b61cce2 <|
  0x800000000008e9978cba91ce800000000008ea95216067df8000000000000000033a3286

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4404` pass. -/
theorem node4404_first : firstCheck 4404 node4404 = true := by
  cega

/-- The fields `13` to `24` of the node `4404` pass. -/
theorem node4404_second : fieldsCheck 13 12 4404 node4404 = true := by
  cega

/-- The stored value of the node `4405`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4405 : ℕ :=
  consChunk 288 0x800000000000044a246ffea38000000000000529d1e7b0a87ffffffffffffaa5f02a32fa <|
  consChunk 288 0x80000000000002042c589e907ffffffffffffd872ca2c6007ffffffffffffcd49e5b71f9 <|
  consChunk 288 0x7ffffffffffffec611353af48000000000000082e8acba337ffffffffffffe7745ccfad8 <|
  consChunk 288 0x800000000000005c2c259ff57fffffffffffff551058513a80000000000000ea5317c5fa <|
  consChunk 288 0x7fffffffffffff84bb04c8c67fffffffffffff9f4c6cf31280000000000000853517276f <|
  consChunk 288 0x7fffffffffffffd14a1c8f8d800000000000006c9dc9660e800000000000000d7cd13c3f <|
  consChunk 288 0x7fffffffffffffee8eafe651800000000000004624d781457fffffffffffffbc3b47982e <|
  consChunk 288 0x7fffffffffffffca6d3525547ffffffffffffff35bef39fa7fffffffffffffb8361a47a8 <|
  consChunk 288 0x80000005ccd7c6fb1ee08f1680000006a0dc57446ae1b9dc80000000000000087e30718c <|
  consChunk 288 0x80000000f6f143acfd2e7e2b80000001c2892cc5858a4bf880000003a107393115a73bd9 <|
  consChunk 288 0x800000000aaa9cfdcad6cf6d800000005e03b42ce881fe16800000009cff4ff10fb9d814 <|
  consChunk 288 0x8000000014dce4ea5ec154538000000027a30c8cdaf2b975800000004263ba03dddda596 <|
  consChunk 288 0x800000000734fe4b45a65ec8800000000b14a791fe2d2fd48000000005a7f79256ced144 <|
  consChunk 288 0x80000000067f45f79208c2d580000000004155c6c0625fbf8000000008e02ef581db4b7f <|
  consChunk 288 0x800000000332f855ec551fb1800000000273be51bbc6e1c68000000001764b0b463e9e12 <|
  consChunk 288 0x80000000002b0588b04d8f658000000003f868bf1ae5b15f800000000030e3ac9924ea71 <|
  consChunk 288 0x80000000000000003ef429598000000000270da68efc2ef48000000002ad45bca59961b5 <|
  0x800000000008f1779bebfc3a800000000008f2723ab33b138000000000000000033a40a4

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4405` pass. -/
theorem node4405_first : firstCheck 4405 node4405 = true := by
  cega

/-- The fields `13` to `24` of the node `4405` pass. -/
theorem node4405_second : fieldsCheck 13 12 4405 node4405 = true := by
  cega

/-- The stored value of the node `4406`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4406 : ℕ :=
  consChunk 288 0x800000000000044be2ac37b5800000000000052e0e23ea3e7ffffffffffffa9ff203f3c7 <|
  consChunk 288 0x8000000000000204e22d2ecb7ffffffffffffd86c814495a7ffffffffffffcd43095ead6 <|
  consChunk 288 0x7ffffffffffffec5b9faa9eb80000000000000831f6528347ffffffffffffe76a4d1a85a <|
  consChunk 288 0x800000000000005c346ebf3c7fffffffffffff54efb5f81f80000000000000ea645ab2d8 <|
  consChunk 288 0x7fffffffffffff847f28643e7fffffffffffff9f2fd5557080000000000000857e41ac3d <|
  consChunk 288 0x7fffffffffffffd13b52fa77800000000000006cb61f9178800000000000000d4d7b5e72 <|
  consChunk 288 0x7fffffffffffffee5812303e80000000000000461e561d207fffffffffffffbc19ce11bf <|
  consChunk 288 0x7fffffffffffffca6078159a7ffffffffffffff3402677137fffffffffffffb82cae248e <|
  consChunk 288 0x80000005c72c7a79a9c261b9800000069bf5a25d65244da280000000000000086b9ec61c <|
  consChunk 288 0x80000000f58a5a39ce1e49d880000001bff7d0d923b3a26f800000039c5fec5bb52251bf <|
  consChunk 288 0x800000000a9f4976040ae9c8800000005d9ec3d1703714fa800000009c397d3b8f1f627e <|
  consChunk 288 0x8000000014bb659a3f18fc0d80000000276fa6326275f37e80000000421cb2c4f5f84aa0 <|
  consChunk 288 0x80000000072affe489f2016f800000000b03608d7f352a9680000000059d9d0752d56c41 <|
  consChunk 288 0x8000000006763f9f97f74f838000000000410d3a19dcc7888000000008d4998d2b823465 <|
  consChunk 288 0x80000000032ffbdd02f69f6a8000000002717d4016f6aba7800000000175542bb12640f7 <|
  consChunk 288 0x80000000002bc2c83d7100548000000003f6f5c4fc3ff8498000000000315fa3be5aab2b <|
  consChunk 288 0x80000000000000003fbd42d18000000000271dcf877093a08000000002a99fdbf056ef34 <|
  0x800000000008f943f712c396800000000008fa3b9270e84c8000000000000000033a4122

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4406` pass. -/
theorem node4406_first : firstCheck 4406 node4406 = true := by
  cega

/-- The fields `13` to `24` of the node `4406` pass. -/
theorem node4406_second : fieldsCheck 13 12 4406 node4406 = true := by
  cega

/-- The stored value of the node `4407`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4407 : ℕ :=
  consChunk 288 0x800000000000044d6e20c3c780000000000005321149f5907ffffffffffffa9a29a92bc2 <|
  consChunk 288 0x80000000000002058653e0af7ffffffffffffd867b35e5b27ffffffffffffcd3e65e3e57 <|
  consChunk 288 0x7ffffffffffffec571eee29e800000000000008350a0449b7ffffffffffffe7613501ac7 <|
  consChunk 288 0x800000000000005c39e538b67fffffffffffff54d591d8c780000000000000ea6a1aad69 <|
  consChunk 288 0x7fffffffffffff84478e1dc17fffffffffffff9f17f804d08000000000000085c3ec4938 <|
  consChunk 288 0x7fffffffffffffd1305721a0800000000000006cca0c798b800000000000000d1de2154b <|
  consChunk 288 0x7fffffffffffffee218dddfd80000000000000461318fe847fffffffffffffbbf9e812c2 <|
  consChunk 288 0x7fffffffffffffca553d4de57ffffffffffffff3264b1b257fffffffffffffb826bdca36 <|
  consChunk 288 0x80000005c17ce3098b44580e8000000697072f4aa015ddec800000000000000856748762 <|
  consChunk 288 0x80000000f4254084ca24203f80000001bd693ce5b2f68d268000000397b9dcd39d200f03 <|
  consChunk 288 0x800000000a93f24538143d15800000005d39da0276098e42800000009b7461f9fc5eeca5 <|
  consChunk 288 0x800000001499ebb6b94486be80000000273c1c83406e8b128000000041d578aff612bbb3 <|
  consChunk 288 0x8000000007210917901312c6800000000af2485c90e8b9da8000000005934fc35b59e206 <|
  consChunk 288 0x80000000066d45e47538b536800000000040c473e9d12cc38000000008c91e06b68254eb <|
  consChunk 288 0x80000000032d05be012f277280000000026f41c5b1f6414280000000017454a98efecdd5 <|
  consChunk 288 0x80000000002c7bbed68017638000000003f57475313b91f9800000000031ded3721133a3 <|
  consChunk 288 0x8000000000000000408b132b80000000002729d474055c988000000002a5dc221d4b5462 <|
  0x80000000000900fc6c572a4a80000000000901f0f69dbee38000000000000000033a33df

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4407` pass. -/
theorem node4407_first : firstCheck 4407 node4407 = true := by
  cega

/-- The fields `13` to `24` of the node `4407` pass. -/
theorem node4407_second : fieldsCheck 13 12 4407 node4407 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
