/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0591
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4824` to `4831` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4824` to `4831`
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

* `node4824` to `node4831`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4824_first`, `_second` to `node4831_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4824`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4824 : ℕ :=
  consChunk 288 0x7ffffffffffee13d02e1a4b77ffffffffffd884846d47cfd800000000001d0fff7988a0d <|
  consChunk 288 0x7fffffffffff89dd1ea002ec800000000000d96a05541849800000000000c28cd68591a1 <|
  consChunk 288 0x8000000000005f5f3ff3d5877fffffffffffced7978cbff8800000000000709773527946 <|
  consChunk 288 0x7fffffffffffe4aeaedc7d5180000000000040638d4f05cd7fffffffffffcd3a69600315 <|
  consChunk 288 0x8000000000001bd26d4005448000000000001a9642a14f107fffffffffffdf7da29f38f4 <|
  consChunk 288 0x800000000000117fbf91fed57fffffffffffd9f844a070a77ffffffffffffc05f196ed6a <|
  consChunk 288 0x80000000000009f8f11225257ffffffffffff22c96ac88678000000000000ee72eae99be <|
  consChunk 288 0x8000000000000fe06b03a7de7fffffffffffff422ab4e452800000000000182418664646 <|
  consChunk 288 0x8000000e5fef0756bc3b9d5080000007ab4c0278ce4611f0800000000000005e8724c2d6 <|
  consChunk 288 0x80000001d512eca43033140380000001f8bece678bece2e480000004ab994871564fd66c <|
  consChunk 288 0x800000001811f5ec89a4f9158000000089b09948ae8c05a080000000e60f6b5e3a935e71 <|
  consChunk 288 0x8000000022569c951341da96800000002fbb636b6d2a61968000000067d15e3c1edc414a <|
  consChunk 288 0x800000000941e6be7262f25c80000000123eeb99eca05d0180000000091d07c7607ddb78 <|
  consChunk 288 0x800000000dad98f13b8d40da80000000002fed3f5e83fc0a800000000a4f0bda01c7dead <|
  consChunk 288 0x80000000044da3341313d3d38000000004b5d3f6e773e474800000000270d29ddceae2d3 <|
  consChunk 288 0x80000000002d68b93dcb45b08000000005437b93dffbbb388000000000909663988e2ee8 <|
  consChunk 288 0x80000000000005d2c0aa8e55800000000025ba147f7f11578000000003bd33b26bf17f4e <|
  0x8000000000214eb15995b6d48000000000210159c3da20ca800000000000000215ea9f68

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4824` pass. -/
theorem node4824_first : firstCheck 4824 node4824 = true := by
  cega

/-- The fields `13` to `24` of the node `4824` pass. -/
theorem node4824_second : fieldsCheck 13 12 4824 node4824 = true := by
  cega

/-- The stored value of the node `4825`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4825 : ℕ :=
  consChunk 288 0x7ffffffffffedcf8673e776e7ffffffffffd7fa925c988e7800000000001d848d72bd14b <|
  consChunk 288 0x7fffffffffff88514b9c199c800000000000dc7cc72714be800000000000c5a2aa106f55 <|
  consChunk 288 0x800000000000605daed1bf9a7fffffffffffce63af87f34180000000000072c572019ee3 <|
  consChunk 288 0x7fffffffffffe4926dab6620800000000000419ac2f1d8227fffffffffffcc4816debbf8 <|
  consChunk 288 0x8000000000001c9e2309fce78000000000001af6a84405397fffffffffffdf5c3b3f4c99 <|
  consChunk 288 0x8000000000001193fd37903e7fffffffffffd96aacfc117d7ffffffffffffc2269a7503b <|
  consChunk 288 0x8000000000000a010bdc1e7d7ffffffffffff22c15b8a6b08000000000000f2aa2d4166b <|
  consChunk 288 0x8000000000000fd1d6a8f31b7fffffffffffff10be9400a480000000000018c7be1ac27b <|
  consChunk 288 0x8000000e6c8cdb41dc14a75480000007b4c2ac4302d9eb0c800000000000001ea83167b5 <|
  consChunk 288 0x80000001d6a084bed3bb93e480000001fad4e6779fd36a0880000004af7bbb8a1668e0bc <|
  consChunk 288 0x80000000181d23c7bbcca652800000008a95d955fed0ccd380000000e6a3b8fa1f4da17c <|
  consChunk 288 0x8000000022a03f1031298a43800000002ff3a7b2b57e8dec8000000067defb152acea813 <|
  consChunk 288 0x8000000009499f3311d87ce1800000001237355ad313ee3280000000091a3705ad859c70 <|
  consChunk 288 0x800000000dc08967c11d17fc80000000002e9bf68808d3ac800000000a671324bc3ff2a9 <|
  consChunk 288 0x800000000448e193d431aa218000000004ba44fd372edacb80000000026e41d60bec5005 <|
  consChunk 288 0x80000000002d3f3c35c0d6f7800000000558282d50150cff80000000008fe38326bedbcb <|
  consChunk 288 0x80000000000005f8e516b50c8000000000258cee6492ce048000000003b9fa8d3f9df0aa <|
  0x80000000002187d45423cd9e800000000021361e3f14415a80000000000000021d79a287

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4825` pass. -/
theorem node4825_first : firstCheck 4825 node4825 = true := by
  cega

/-- The fields `13` to `24` of the node `4825` pass. -/
theorem node4825_second : fieldsCheck 13 12 4825 node4825 = true := by
  cega

/-- The stored value of the node `4826`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4826 : ℕ :=
  consChunk 288 0x7ffffffffffed8c8e14c957e7ffffffffffd773ae89c69af800000000001df767d46b380 <|
  consChunk 288 0x7fffffffffff86ce8891f721800000000000df7eb98f8d9b800000000000c8aa9769a478 <|
  consChunk 288 0x800000000000615216adae147fffffffffffcdf6adfd0c8c80000000000074ede61ad499 <|
  consChunk 288 0x7fffffffffffe47cb3b5e13880000000000042cc65c918277fffffffffffcb55b6739de7 <|
  consChunk 288 0x8000000000001d6c276c4c618000000000001b5470d0135a7fffffffffffdf3cbd65dd5d <|
  consChunk 288 0x80000000000011a2739706b57fffffffffffd8e250c2279e7ffffffffffffc3f5d21c378 <|
  consChunk 288 0x8000000000000a056636314d7ffffffffffff22a053f6ab28000000000000f6d607b366d <|
  consChunk 288 0x8000000000000fbf715b614e7ffffffffffffee17d216b97800000000000196a41c8a500 <|
  consChunk 288 0x8000000e77dd55eb597ca41880000007bd7ea7bcb6aefd5a7fffffffffffffdc59d7896e <|
  consChunk 288 0x80000001d80df53404e8000580000001fce07c5e7d08cc8280000004b35e9d9f0939cf4b <|
  consChunk 288 0x800000001826134e1a263f4f800000008b74759f19463e2480000000e73bdc33740711dc <|
  consChunk 288 0x8000000022e581072cc7002680000000302dde86b9983a628000000067e82c12cf9800f4 <|
  consChunk 288 0x8000000009511eb6e1001fdc8000000012307dad4adde6458000000009172cdef8678dba <|
  consChunk 288 0x800000000dd1baf5b170d18980000000002d54e2d94026f9800000000a7f9578bc6b10bd <|
  consChunk 288 0x800000000444b4235d880aa48000000004bee278c709260a80000000026b10b1e9632589 <|
  consChunk 288 0x80000000002d2e23a6da2c1380000000056c81f169fca00a80000000008ee78386ac257b <|
  consChunk 288 0x800000000000061fde00ab3e8000000000256bcec66665ff8000000003b6d6742c311a1c <|
  0x800000000021c087a7b4fc8f8000000000216a533e17cd0880000000000000022503c4e7

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4826` pass. -/
theorem node4826_first : firstCheck 4826 node4826 = true := by
  cega

/-- The fields `13` to `24` of the node `4826` pass. -/
theorem node4826_second : fieldsCheck 13 12 4826 node4826 = true := by
  cega

/-- The stored value of the node `4827`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4827 : ℕ :=
  consChunk 288 0x7ffffffffffed4aed8cf92857ffffffffffd6eff575b1e9f800000000001e68709e9489d <|
  consChunk 288 0x7fffffffffff8554e82b6d7a800000000000e26f4ff4f509800000000000cba433c5a4f1 <|
  consChunk 288 0x800000000000623c5dd10e397fffffffffffcd90af53f6e38000000000007710607c0b48 <|
  consChunk 288 0x7fffffffffffe46d8a0ef77880000000000043f80f3e176e7fffffffffffca635458627f <|
  consChunk 288 0x8000000000001e3c46ca2a378000000000001baf8d3678447fffffffffffdf1eed6d6c5f <|
  consChunk 288 0x80000000000011ab16931f9b7fffffffffffd85f6636e8087ffffffffffffc5ca71aa65c <|
  consChunk 288 0x8000000000000a0600e8bfa07ffffffffffff2261c1b85a68000000000000faf60dc234a <|
  consChunk 288 0x8000000000000fa96a62eef27ffffffffffffeb4a83ca0da8000000000001a0b4a597a42 <|
  consChunk 288 0x8000000e81ea3b6ee29fbf5880000007c57cdd50c17251cc7fffffffffffff97cf86c355 <|
  consChunk 288 0x80000001d95d3d9f226b668f80000001fee474fb9473570280000004b74ac6cd9549c41f <|
  consChunk 288 0x80000000182cfc07a14a5081800000008c4ca7735412a64880000000e7d9c6d9d4193013 <|
  consChunk 288 0x8000000023264a52979d40e380000000306a4f548090e3568000000067edd0956ba031e5 <|
  consChunk 288 0x80000000095876e209b1462080000000122afacc687efa8780000000091417c45230a813 <|
  consChunk 288 0x800000000de138841003ec0280000000002c18f4165fec64800000000a988d2f0ec84e9f <|
  consChunk 288 0x80000000044124ef63c892018000000004c3b548f8f3074c8000000002674ccdc0c0edc4 <|
  consChunk 288 0x80000000002d32ed7ae2d2838000000005807728330b200f80000000008da558fe390354 <|
  consChunk 288 0x8000000000000647af613df28000000000255806506964048000000003b3deed8456c84c <|
  0x800000000021f8bc4ba414d58000000000219de92a9b642980000000000000022c880208

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4827` pass. -/
theorem node4827_first : firstCheck 4827 node4827 = true := by
  cega

/-- The fields `13` to `24` of the node `4827` pass. -/
theorem node4827_second : fieldsCheck 13 12 4827 node4827 = true := by
  cega

/-- The stored value of the node `4828`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4828 : ℕ :=
  consChunk 288 0x7ffffffffffed0aa86f3cd9e7ffffffffffd66f7f0eada4c800000000001ed78c06c75a5 <|
  consChunk 288 0x7fffffffffff83e469d4821c800000000000e54e180d85a4800000000000ce8f2fd2c93f <|
  consChunk 288 0x800000000000631c789919f27fffffffffffcd31c766fbb7800000000000792c7c869ca7 <|
  consChunk 288 0x7fffffffffffe464f2b4c286800000000000451d5e4d4c4c7fffffffffffc970f832bb8e <|
  consChunk 288 0x8000000000001f0e4ba5a6778000000000001c07f34f84927fffffffffffdf028a68ae16 <|
  consChunk 288 0x80000000000011addff1a25d7fffffffffffd7e21d5c129e7ffffffffffffc7a20a55f90 <|
  consChunk 288 0x8000000000000a02e1be1e0a7ffffffffffff22010bfacb58000000000000ff09fcf92a7 <|
  consChunk 288 0x8000000000000f8ff8025a2f7ffffffffffffe8a8120db4a8000000000001aaa7f1ba6d8 <|
  consChunk 288 0x8000000e8ac0954ff17da08080000007ccbb46187e8670307fffffffffffff513fe19238 <|
  consChunk 288 0x80000001da90cdd333b608878000000200e42d0db0b1558580000004bb4a328a2435f2ed <|
  consChunk 288 0x8000000018321e56354351a4800000008d1ec46c9ad9020d80000000e87fa0b25ba03ee3 <|
  consChunk 288 0x8000000023628b4311fd2aa88000000030a949ddca604e578000000067f0e2a78d55c19f <|
  consChunk 288 0x80000000095fbbe032fe86ed800000001226e536c6e58bd38000000009112a69f363ffa0 <|
  consChunk 288 0x800000000def122c466aa89280000000002ae8f594214f75800000000ab1f5082d03c101 <|
  consChunk 288 0x80000000043e3dc9f5040df68000000004c8c738fecb9798800000000263057a7622186b <|
  consChunk 288 0x80000000002d4b055a792a6f800000000593f6ed7413031a80000000008c207bdda0de8e <|
  consChunk 288 0x80000000000006705d619238800000000025529766769e7d8000000003b12c0719c50981 <|
  0x8000000000223062aa6c3dd4800000000021d0cfe1cf7b1e80000000000000023404a585

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4828` pass. -/
theorem node4828_first : firstCheck 4828 node4828 = true := by
  cega

/-- The fields `13` to `24` of the node `4828` pass. -/
theorem node4828_second : fieldsCheck 13 12 4828 node4828 = true := by
  cega

/-- The stored value of the node `4829`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4829 : ℕ :=
  consChunk 288 0x7ffffffffffeccbbee89d5dc7ffffffffffd5f25df865a87800000000001f44a1024244b <|
  consChunk 288 0x7fffffffffff827cf57dd569800000000000e81abf62fbc3800000000000d16b5d6bb08e <|
  consChunk 288 0x80000000000063f26cb08c6a7fffffffffffccd9ffee40fb8000000000007b41e3d5dc7d <|
  consChunk 288 0x7fffffffffffe462e72acd23800000000000463bf9e1837f7fffffffffffc87ea299e102 <|
  consChunk 288 0x8000000000001fe200111d608000000000001c5d9e4b6e637fffffffffffdee74cc6a221 <|
  consChunk 288 0x80000000000011aad065df037fffffffffffd76a9ea7b54c7ffffffffffffc97a169aa6c <|
  consChunk 288 0x80000000000009fc133e1bd87ffffffffffff21798c272e880000000000010311c12aeb9 <|
  consChunk 288 0x8000000000000f7357b38f0f7ffffffffffffe6347abb1828000000000001b4788d1c5eb <|
  consChunk 288 0x8000000e9270f7a08202099880000007d3390f7937d742047fffffffffffff08e4ca8c24 <|
  consChunk 288 0x80000001dbab8f466ce72a9d8000000202e382081340fde580000004bf681150aaaac96b <|
  consChunk 288 0x800000001835c410b98ab6f0800000008deb41a8b44cac3680000000e92fcab0e09ded98 <|
  consChunk 288 0x80000000239a3ddfa01ee9768000000030eb26f4caa945b58000000067f278c49c654be5 <|
  consChunk 288 0x8000000009670491ff2a28d280000000122477caa994533680000000090e9be0a19297fd <|
  consChunk 288 0x800000000dfb5da25dff44e8800000000029c58a0953eb1c800000000acbc871eeab15e7 <|
  consChunk 288 0x80000000043c085522790a058000000004ce230d05a350ab80000000025e4bbfb8bb689a <|
  consChunk 288 0x80000000002d73d15c949dae8000000005a6f1876905bb9d80000000008a5cd90e3a2c74 <|
  consChunk 288 0x8000000000000699ec604d5c8000000000255c332fb0f7458000000003aed632ea71b49d <|
  0x800000000022676a9fca1f9780000000002202f6b2a2a01880000000000000023b7851be

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4829` pass. -/
theorem node4829_first : firstCheck 4829 node4829 = true := by
  cega

/-- The fields `13` to `24` of the node `4829` pass. -/
theorem node4829_second : fieldsCheck 13 12 4829 node4829 = true := by
  cega

/-- The stored value of the node `4830`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4830 : ℕ :=
  consChunk 288 0x7ffffffffffec8e2d3ccd4ba7ffffffffffd5789ec74d080800000000001faf99d85f85a <|
  consChunk 288 0x7fffffffffff811e5706f8be800000000000ead5193b93d8800000000000d438b5c1bc0d <|
  consChunk 288 0x80000000000064be548bfc7a7fffffffffffcc8956da0e318000000000007d50524ea811 <|
  consChunk 288 0x7fffffffffffe46756fd74ab8000000000004753936256667fffffffffffc78c4a585ed2 <|
  consChunk 288 0x80000000000020b72f4cc7f28000000000001cb08f24151d7fffffffffffdecce4cec209 <|
  consChunk 288 0x80000000000011a1f0ada7977fffffffffffd6f909a82c2a7ffffffffffffcb5004886dd <|
  consChunk 288 0x80000000000009f1a456e97f7ffffffffffff20c68516ee38000000000001070d78d589a <|
  consChunk 288 0x8000000000000f53ce6321ef7ffffffffffffe3f399a76428000000000001be212d60f5e <|
  consChunk 288 0x8000000e990fc7de40d1d48080000007d8f6c0aadae7c3687ffffffffffffebefb79cdfd <|
  consChunk 288 0x80000001dcb0eeb97e5c3ef48000000204e6db34394d99b280000004c3b0da8eb9f9c037 <|
  consChunk 288 0x80000000183841186ef40c56800000008eb2b733fb7a586580000000e9ece237fb2d2d58 <|
  consChunk 288 0x8000000023cd67328e17e3f08000000031304944679a5d1e8000000067f3c79a57fe0bf6 <|
  consChunk 288 0x80000000096e6aaef599749a800000001223efdde3e4d1d480000000090ca7a7c5fe93e3 <|
  consChunk 288 0x800000000e06369df91c552a800000000028af28ec388bbd800000000ae603d9618ba3f7 <|
  consChunk 288 0x80000000043a8e0d78dfe2528000000004d3d4907af2252e8000000002593259f6239ea5 <|
  consChunk 288 0x80000000002daac0145d39c78000000005b958c43648eae88000000000885ec1d04809cd <|
  consChunk 288 0x80000000000006c460f71afd8000000000257536d4a853308000000003acf623b23e3727 <|
  0x8000000000229dc3770e3b2e800000000022344c5c383882800000000000000242e1a037

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4830` pass. -/
theorem node4830_first : firstCheck 4830 node4830 = true := by
  cega

/-- The fields `13` to `24` of the node `4830` pass. -/
theorem node4830_second : fieldsCheck 13 12 4830 node4830 = true := by
  cega

/-- The stored value of the node `4831`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4831 : ℕ :=
  consChunk 288 0x7ffffffffffec51eb46b62b67ffffffffffd502473af48e380000000000201864b2187d3 <|
  consChunk 288 0x7fffffffffff7fc839de01b1800000000000ed7d24505375800000000000d6f75f5eea03 <|
  consChunk 288 0x800000000000658062b3dd427fffffffffffcc3fbcc937c88000000000007f579a0a521a <|
  consChunk 288 0x7fffffffffffe4722665077d8000000000004863e923c5177fffffffffffc699d9d25967 <|
  consChunk 288 0x800000000000218da75404898000000000001d00cd117b617fffffffffffdeb2f93bfa18 <|
  consChunk 288 0x80000000000011935292d3707fffffffffffd68d73b7246c7ffffffffffffcd213f3f357 <|
  consChunk 288 0x80000000000009e3a80c1c417ffffffffffff1fe31b4d88d80000000000010afd79bb2f6 <|
  consChunk 288 0x8000000000000f31a89ebd4c7ffffffffffffe1e91d75cd88000000000001c79cc3b73a5 <|
  consChunk 288 0x8000000e9eb5831f0c4aceac80000007ddf660552caddbdc7ffffffffffffe73c4877b69 <|
  consChunk 288 0x80000001dda4e58e71cc702f8000000206f332b3e1052c9480000004c8325e2ec621d0e6 <|
  consChunk 288 0x800000001839f3ddce79a052800000008f75e37025684e5a80000000eab9c43712d30396 <|
  consChunk 288 0x8000000023fc188a49d974f38000000031791e1c3f9dfc4d8000000067f6239cd7bc3232 <|
  consChunk 288 0x8000000009760ae78a0fa8dc8000000012258d4d57ae98c080000000090b8db4739ef9ed <|
  consChunk 288 0x800000000e0fbf3b9f3b27e1800000000027a61df9cbc3d3800000000b00a503b22bb8eb <|
  consChunk 288 0x800000000439d85422f326dd8000000004d9e8a512d5e318800000000253cdb0621b05b4 <|
  consChunk 288 0x80000000002ded571e65ac928000000005cb205ae62733ea8000000000862adc7d626f62 <|
  consChunk 288 0x80000000000006efc00093728000000000259da8b3d1e9588000000003aba4a968384082 <|
  0x800000000022d35be9c5400d80000000002264bf0cb686e580000000000000024a3f230a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4831` pass. -/
theorem node4831_first : firstCheck 4831 node4831 = true := by
  cega

/-- The fields `13` to `24` of the node `4831` pass. -/
theorem node4831_second : fieldsCheck 13 12 4831 node4831 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
