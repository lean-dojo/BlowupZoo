/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0580
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4736` to `4743` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4736` to `4743`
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

* `node4736` to `node4743`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4736_first`, `_second` to `node4743_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4736`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4736 : ℕ :=
  consChunk 288 0x7ffffffffffff596301c786b7fffffffffffcbc0f22220228000000000002e9f596b7144 <|
  consChunk 288 0x7ffffffffffff7d5987dfc648000000000000c3f346bc4c380000000000003444f01ee9f <|
  consChunk 288 0x80000000000005afc7ebcbf97ffffffffffffda0876bd4a780000000000000606f774d74 <|
  consChunk 288 0x80000000000000c2665ddede800000000000002b8c5a11977ffffffffffffb94cdeaf282 <|
  consChunk 288 0x8000000000000233a3ababbe80000000000000d1bcec6d2d7ffffffffffffca203a2a404 <|
  consChunk 288 0x7ffffffffffffe8ddacede577ffffffffffffe6317b61d5c800000000000003af0896f6c <|
  consChunk 288 0x7ffffffffffffe6c11f102257fffffffffffff2792b3aee080000000000000f28410f2e4 <|
  consChunk 288 0x80000000000001005805a1b98000000000000052555b16c080000000000001522c70c2bf <|
  consChunk 288 0x800000057be23c58b86fc540800000035f6610f77bad90907ffffffffffffe41799e4b75 <|
  consChunk 288 0x80000000d07d0ef4471ae2a48000000134d70f57ebd7ed3a8000000312879d6724bfb6cd <|
  consChunk 288 0x8000000007b1dd27830ca871800000004d4c6c6130273d8f800000009e409ab1d4a54600 <|
  consChunk 288 0x800000000e47b8ad5f1064388000000024cbd4a40807adbe8000000032e88ba72d41d5d1 <|
  consChunk 288 0x80000000057967d2202b43e08000000009dede2ad4e4cdcd800000000477ab73a71c4cd2 <|
  consChunk 288 0x8000000005c0d03c81585203800000000008a3af7851f89d80000000089ef4886da857a3 <|
  consChunk 288 0x8000000002742451e09391d680000000035b5aa0fb8d98aa8000000000e7cb933dc7726d <|
  consChunk 288 0x8000000000041b19d49fa8d180000000033c611b9cfff6de80000000003da62cda848adf <|
  consChunk 288 0x800000000000008abdadff5b800000000033643f81255c61800000000193823f8341e89d <|
  0x800000000012882df079e996800000000012a1c16ca0325b80000000000000006ecc7be2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4736` pass. -/
theorem node4736_first : firstCheck 4736 node4736 = true := by
  cega

/-- The fields `13` to `24` of the node `4736` pass. -/
theorem node4736_second : fieldsCheck 13 12 4736 node4736 = true := by
  cega

/-- The stored value of the node `4737`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4737 : ℕ :=
  consChunk 288 0x7ffffffffffff5073b6c3e607fffffffffffca23d557e2a68000000000002fa59a02af6a <|
  consChunk 288 0x7ffffffffffff78f5e9b4a018000000000000cc595de65cd80000000000003a1757be30d <|
  consChunk 288 0x80000000000005f905c31bef7ffffffffffffd7c9ae984ea8000000000000083b15ec58b <|
  consChunk 288 0x80000000000000b396de0d13800000000000003821a0b3127ffffffffffffb7982329e97 <|
  consChunk 288 0x80000000000002416a119e2280000000000000ddb882cf027ffffffffffffc76ef06b708 <|
  consChunk 288 0x7ffffffffffffe88c43997487ffffffffffffe57867c45c4800000000000002f897b6831 <|
  consChunk 288 0x7ffffffffffffe6546891cad7fffffffffffff0d5be1954b80000000000000f78b686102 <|
  consChunk 288 0x80000000000001040f45ea19800000000000006376bb3f0f800000000000015e03bf67df <|
  consChunk 288 0x80000005883e65ed01c6666280000003645ebd0b078ff7947ffffffffffffe3a00c51de1 <|
  consChunk 288 0x80000000d1d815540ed76531800000013570fc335c452bf48000000314a540649a2fce73 <|
  consChunk 288 0x8000000007c0ebd09d835d9f800000004d62794839d022c2800000009ec73d2244b41eb8 <|
  consChunk 288 0x800000000e47041466ef24c38000000024e457276aff56fe800000003347f8226cddff33 <|
  consChunk 288 0x80000000057d6094e4d0a8ea8000000009fccaba02ac5b0a800000000479ae910c96c081 <|
  consChunk 288 0x8000000005c271aecfe6dfa580000000000867830111141a8000000008a42d3ef323a00f <|
  consChunk 288 0x80000000027c342abd816c0080000000035ebee4377515c48000000000e67d84c91393b8 <|
  consChunk 288 0x800000000004916080d74b0680000000033e62fc2bc3adc480000000003d28988291265d <|
  consChunk 288 0x800000000000008e5a87e0c28000000000343bfda9e8e8108000000001933d7cf3e1e347 <|
  0x800000000012a00b8db86332800000000012b99861020f9b800000000000000070ba2b6b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4737` pass. -/
theorem node4737_first : firstCheck 4737 node4737 = true := by
  cega

/-- The fields `13` to `24` of the node `4737` pass. -/
theorem node4737_second : fieldsCheck 13 12 4737 node4737 = true := by
  cega

/-- The stored value of the node `4738`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4738 : ℕ :=
  consChunk 288 0x7ffffffffffff46f984594ec7fffffffffffc875656ae05a80000000000030b694a55faf <|
  consChunk 288 0x7ffffffffffff74597847b658000000000000d52437d5a2380000000000004047ea12f88 <|
  consChunk 288 0x8000000000000645811837a77ffffffffffffd56f2365df580000000000000a9ec38b29f <|
  consChunk 288 0x80000000000000a3862e33a6800000000000004642d8c0367ffffffffffffb5d16276c06 <|
  consChunk 288 0x800000000000024f71f329f680000000000000ea810e5f917ffffffffffffc4a45348eb6 <|
  consChunk 288 0x7ffffffffffffe84514871ec7ffffffffffffe4b1ff2720c800000000000002391cba2d9 <|
  consChunk 288 0x7ffffffffffffe5ee2f9003c7ffffffffffffef1e1a6903480000000000000fcec370d2c <|
  consChunk 288 0x800000000000010860b31eea800000000000007557e600608000000000000169f32624cb <|
  consChunk 288 0x8000000594e08ff6f3a3ea738000000369756af6c69d0b6c7ffffffffffffe32fc99a324 <|
  consChunk 288 0x80000000d33ad9c8e06c59a880000001360ff5fed6cc46e88000000316ca996e5ef9b199 <|
  consChunk 288 0x8000000007d0b4f21195145f800000004d79a54bc4374ba6800000009f4f062e93a05b78 <|
  consChunk 288 0x800000000e46a855660ea25d8000000024fc7ca1784d9d328000000033a98a5002633be2 <|
  consChunk 288 0x80000000058171693fbf779f800000000a1b6754446f0f4980000000047becdaab309760 <|
  consChunk 288 0x8000000005c435833804d591800000000008393f2bfd7fec8000000008a90ac69084df13 <|
  consChunk 288 0x800000000284ad6821a7d39d80000000036223e9169a64fe8000000000e52f4d224894a6 <|
  consChunk 288 0x80000000000528486c1a846a8000000003402ff00cb4da1e80000000003c9f9aaab6b7d6 <|
  consChunk 288 0x8000000000000092123a6cff800000000034f86dd85b563380000000019315e3cbb80bd8 <|
  0x800000000012b823c4a5acb4800000000012d1a71d531728800000000000000072ad7ef6

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4738` pass. -/
theorem node4738_first : firstCheck 4738 node4738 = true := by
  cega

/-- The fields `13` to `24` of the node `4738` pass. -/
theorem node4738_second : fieldsCheck 13 12 4738 node4738 = true := by
  cega

/-- The stored value of the node `4739`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4739 : ℕ :=
  consChunk 288 0x7ffffffffffff3ceef391e6d7fffffffffffc6b50344362c80000000000031d2b874a306 <|
  consChunk 288 0x7ffffffffffff6f821c03ea88000000000000de577bab513800000000000046da5a43902 <|
  consChunk 288 0x8000000000000695542cf3787ffffffffffffd2f7ea4bb1580000000000000d34251b1b7 <|
  consChunk 288 0x800000000000009227ddbff780000000000000560535cc6e7ffffffffffffb3f7ede7157 <|
  consChunk 288 0x800000000000025dbcde276880000000000000f81f533e937ffffffffffffc1bfebd8357 <|
  consChunk 288 0x7ffffffffffffe808e9fed427ffffffffffffe3dd79ae770800000000000001706ef47d3 <|
  consChunk 288 0x7ffffffffffffe58f109ec867ffffffffffffed51f87be678000000000000102aae157d5 <|
  consChunk 288 0x800000000000010d58988b898000000000000087f93ce8f28000000000000175fa3d630c <|
  consChunk 288 0x80000005a1caef5b0fd98fb8800000036eab00c46e5e3c167ffffffffffffe2c76c8accd <|
  consChunk 288 0x80000000d4a5a0360cf7b16c8000000136b43f59f06ebdfb8000000318f827d2c6898eb7 <|
  consChunk 288 0x8000000007e13f6618c23512800000004d9202f3f27d40b5800000009fd807711c23b455 <|
  consChunk 288 0x800000000e46abae22fbd03f800000002514475861505f9e80000000340d4df1a56c3496 <|
  consChunk 288 0x8000000005859ba85739022c800000000a3ab2ac7255dd1b80000000047e694059f85d95 <|
  consChunk 288 0x8000000005c61f25210c083080000000000819bc2e9a8fc18000000008ad8cf0e579824b <|
  consChunk 288 0x80000000028d90b52b09afe580000000036589baeee821928000000000e3e0b428b833bf <|
  consChunk 288 0x800000000005e14ef6820bc7800000000341c7b1866c9fda80000000003c0a6e8dc15f2e <|
  consChunk 288 0x8000000000000095e599b260800000000035982df161d5218000000001930da60eec0ea1 <|
  0x800000000012d0783b71b806800000000012e9ef2a842eea800000000000000074a6a80e

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4739` pass. -/
theorem node4739_first : firstCheck 4739 node4739 = true := by
  cega

/-- The fields `13` to `24` of the node `4739` pass. -/
theorem node4739_second : fieldsCheck 13 12 4739 node4739 = true := by
  cega

/-- The stored value of the node `4740`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4740 : ℕ :=
  consChunk 288 0x7ffffffffffff324e4ae97677fffffffffffc4e20a0b387980000000000032fa79e636df <|
  consChunk 288 0x7ffffffffffff6a6d9676d2f8000000000000e7f7029591e80000000000004dd2911f164 <|
  consChunk 288 0x80000000000006e89b1a6eee7ffffffffffffd0630bf3dd480000000000000ffd882aeb3 <|
  consChunk 288 0x800000000000007f6e9faae680000000000000677fac54a27ffffffffffffb20afd27e67 <|
  consChunk 288 0x800000000000026c4d4e8ac980000000000001069c44d6197ffffffffffffbec138319d4 <|
  consChunk 288 0x7ffffffffffffe7d89e230ca7ffffffffffffe2fa00fcb398000000000000009e6dd44ca <|
  consChunk 288 0x7ffffffffffffe537a89ddc57ffffffffffffeb710f299a98000000000000108cbe9b609 <|
  consChunk 288 0x800000000000011303c386f3800000000000009b5a54057b800000000000018219248129 <|
  consChunk 288 0x80000005aeffd5a52f3dd38080000003740078c3385dfc0d7ffffffffffffe2679657a6f <|
  consChunk 288 0x80000000d618b193e7f332eb80000001375e1fb9d9427c8b800000031b2e74afe29b4fdf <|
  consChunk 288 0x8000000007f29251c337042c800000004daba64df98682a680000000a0625547f0091164 <|
  consChunk 288 0x800000000e4714db398256e080000000252bba85be3694af8000000034735006d3d36103 <|
  consChunk 288 0x800000000589e0bbcc7daabe800000000a5aab87dc6ffde680000000048126cbc5fb5873 <|
  consChunk 288 0x8000000005c8323893184ec480000000000809cc34c95ffd8000000008b1b3f3f1e73b38 <|
  consChunk 288 0x800000000296de82d58aacc3800000000368f06c4434d7438000000000e291929edcdbd5 <|
  consChunk 288 0x800000000006bdc87f15eee98000000003432a3b5f6a9cb580000000003b686d4e70c775 <|
  consChunk 288 0x8000000000000099d58019d780000000003619fbf1fc338f800000000193270c129fec5c <|
  0x800000000012e90aa001b09b8000000000130272185bd056800000000000000076a55f86

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4740` pass. -/
theorem node4740_first : firstCheck 4740 node4740 = true := by
  cega

/-- The fields `13` to `24` of the node `4740` pass. -/
theorem node4740_second : fieldsCheck 13 12 4740 node4740 = true := by
  cega

/-- The stored value of the node `4741`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4741 : ℕ :=
  consChunk 288 0x7ffffffffffff271191ade097fffffffffffc2fbcf6069ab800000000000342e52980724 <|
  consChunk 288 0x7ffffffffffff651984b0c548000000000000f206d533d0380000000000005534aa6cf5a <|
  consChunk 288 0x800000000000073f73b0120c7ffffffffffffcdaf857dbcf800000000000012fd6145c23 <|
  consChunk 288 0x800000000000006b4c5b3707800000000000007acae110607ffffffffffffb009afc1535 <|
  consChunk 288 0x800000000000027b26a4fdf280000000000001160104dcb07ffffffffffffbba7ace3989 <|
  consChunk 288 0x7ffffffffffffe7b51a2964e7ffffffffffffe206b0988d57ffffffffffffffc300c169c <|
  consChunk 288 0x7ffffffffffffe4e894ea6707ffffffffffffe97b14f83d6800000000000010f53f0d2ea <|
  consChunk 288 0x80000000000001196f7b7b2580000000000000af79ef9e21800000000000018e5084a84f <|
  consChunk 288 0x80000005bc81b1720e40dc94800000037976e1784e7bd3347ffffffffffffe210edf38ec <|
  consChunk 288 0x80000000d7945ca08195952980000001380de4f0094f38d3800000031d6e156de8ae985f <|
  consChunk 288 0x800000000804b52cba931046800000004dc6a5868103368180000000a0ee0762f0cca6bd <|
  consChunk 288 0x800000000e47eb4121a6232a800000002542da77580a9e098000000034db9f1182ca984d <|
  consChunk 288 0x80000000058e421f619df943800000000a7b50c9d8bc851680000000048428b5adbac591 <|
  consChunk 288 0x8000000005ca72a029be2e4e8000000000080a37293a641f8000000008b58074e11a8bc1 <|
  consChunk 288 0x8000000002a0970d85941c3e80000000036c5818d8e2a4e08000000000e141df4da38da7 <|
  consChunk 288 0x800000000007bedaf8db95ba80000000034457cd8382678480000000003ab90c6e82d0c5 <|
  consChunk 288 0x800000000000009de2ce8d848000000000367cbc11a4620880000000019364772089923f <|
  0x80000000001301dca862751a8000000000131b317de35baf800000000000000078a98356

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4741` pass. -/
theorem node4741_first : firstCheck 4741 node4741 = true := by
  cega

/-- The fields `13` to `24` of the node `4741` pass. -/
theorem node4741_second : fieldsCheck 13 12 4741 node4741 = true := by
  cega

/-- The stored value of the node `4742`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4742 : ℕ :=
  consChunk 288 0x7ffffffffffff1b329b2003b7fffffffffffc101a41643a2800000000000356ec0aa6af2 <|
  consChunk 288 0x7ffffffffffff5f8367a80b68000000000000fc8b22925a580000000000005d04eb5f959 <|
  consChunk 288 0x8000000000000799fd028fec7ffffffffffffcadc4b54e198000000000000163644d8cb3 <|
  consChunk 288 0x8000000000000055b26102fc800000000000009000dfccc57ffffffffffffadf312f6964 <|
  consChunk 288 0x800000000000028a4cf4b6b7800000000000012656e395ff7ffffffffffffb872b96a37e <|
  consChunk 288 0x7ffffffffffffe79f539bd797ffffffffffffe10297c46c47fffffffffffffede15cc112 <|
  consChunk 288 0x7ffffffffffffe4a274934ad7ffffffffffffe76fc308e8d800000000000011647b6a321 <|
  consChunk 288 0x8000000000000120a971863480000000000000c4561276fd800000000000019aa1849a68 <|
  consChunk 288 0x80000005ca530b1fb67aa12d800000037f0f5adbd75e035c7ffffffffffffe1c41e86b87 <|
  consChunk 288 0x80000000d918f5ad211f3bc98000000138c3e3cdfc1b9ca2800000031fb7ac8f2f34682c <|
  consChunk 288 0x800000000817afbb82e76357800000004de31942fd7c94d980000000a17b38b6acfcbb2a <|
  consChunk 288 0x800000000e493706e2abde63800000002559ac7ddfded16f8000000035464b08be9bb873 <|
  consChunk 288 0x800000000592c16128a8c897800000000a9ca166427a3a2980000000048772767ee9dde8 <|
  consChunk 288 0x8000000005cce47c920ed0e58000000000081bb7302b4e2e8000000008b8f3841e98b74a <|
  consChunk 288 0x8000000002aaba5c5b6853ab80000000036fc0e62f0cd0208000000000dff1bdfb27898a <|
  consChunk 288 0x800000000008e579f445a5d980000000034550eceb352a3a800000000039fbda5a29e49a <|
  consChunk 288 0x80000000000000a20e6c9f52800000000036bf807a78fcc0800000000193c8622973e3a6 <|
  0x8000000000131af0131a51d3800000000013342ef9b39ce680000000000000007ab2f288

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4742` pass. -/
theorem node4742_first : firstCheck 4742 node4742 = true := by
  cega

/-- The fields `13` to `24` of the node `4742` pass. -/
theorem node4742_second : fieldsCheck 13 12 4742 node4742 = true := by
  cega

/-- The stored value of the node `4743`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4743 : ℕ :=
  consChunk 288 0x7ffffffffffff0eab174b9337fffffffffffbef2d547d8ab80000000000036bc45c10f9d <|
  consChunk 288 0x7ffffffffffff59a8b107f6c80000000000010788326c61c80000000000006547b3f6b17 <|
  consChunk 288 0x80000000000007f856bff87c7ffffffffffffc7e84d6901f800000000000019aadc2de40 <|
  consChunk 288 0x800000000000003e91bab19280000000000000a73ca884e57ffffffffffffabc62ad9387 <|
  consChunk 288 0x8000000000000299c4b36ad28000000000000137a760fce27ffffffffffffb521cedc4ec <|
  consChunk 288 0x7ffffffffffffe79848265d67ffffffffffffdfecbc669537fffffffffffffdef9f80744 <|
  consChunk 288 0x7ffffffffffffe465ea49ae47ffffffffffffe54ed94ed0b800000000000011dac1c2bde <|
  consChunk 288 0x8000000000000128bfa9d3b780000000000000d9ec18268580000000000001a70db16b68 <|
  consChunk 288 0x80000005d8767e522b698ce68000000384cb117a3f66e5147ffffffffffffe181d53a89e <|
  consChunk 288 0x80000000daa6d58c7d881dc880000001398077bdcef9656180000003220be89fe8561d29 <|
  consChunk 288 0x80000000082b89fc7040ffda800000004e011ca67f87a3d880000000a20a06d4c7553171 <|
  consChunk 288 0x800000000e4b011d1c74afd380000000257036ad8c21ce7d8000000035b364f8ce44b646 <|
  consChunk 288 0x80000000059760202e9d6d6c800000000abe9c3c90b1425d80000000048b07ce1b85b450 <|
  consChunk 288 0x8000000005cf8c25ea16cb2c8000000000083ef674c99add8000000008bc0e8bd046ee46 <|
  consChunk 288 0x8000000002b54839093459e58000000003732b02622f299b8000000000dea18d80ba6b5e <|
  consChunk 288 0x80000000000a326447bfba71800000000346165eee72db6b800000000039307a6b6783ec <|
  consChunk 288 0x80000000000000a65948af8c800000000036e19188bda72e80000000019455609617aa9d <|
  0x8000000000133446a73b0d648000000000134d6c3201951480000000000000007cc19b3b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4743` pass. -/
theorem node4743_first : firstCheck 4743 node4743 = true := by
  cega

/-- The fields `13` to `24` of the node `4743` pass. -/
theorem node4743_second : fieldsCheck 13 12 4743 node4743 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
