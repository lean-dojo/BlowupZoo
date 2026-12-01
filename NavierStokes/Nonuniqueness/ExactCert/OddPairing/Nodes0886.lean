/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0874
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7088` to `7095` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7088` to `7095`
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

* `node7088` to `node7095`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7088_first`, `_second` to `node7095_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7088`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7088 : ℕ :=
  consChunk 288 0x7fffffffffecb39bb95662a47fffffffffde9a25ff0135648000000000174822439bedb6 <|
  consChunk 288 0x7ffffffffff81015b6d5c85b80000000000c54e4762a400880000000000c2fb2080122f0 <|
  consChunk 288 0x8000000000054d523bc6752a7ffffffffffd900bbfd1a9168000000000070d2e9c6618a8 <|
  consChunk 288 0x7fffffffffff2ccef8d7628c8000000000039ae1c228ad1b7ffffffffffc0abf1c3816f8 <|
  consChunk 288 0x80000000000252de9a54a4a88000000000017d3d7935d77d7ffffffffffdae3864ba8647 <|
  consChunk 288 0x8000000000008f4d300d1d227ffffffffffe32eaf7c5c7187fffffffffff8a8fcf1f04a3 <|
  consChunk 288 0x80000000000084093945b5957ffffffffffe8b50d19d8a03800000000000edf15ec25f3f <|
  consChunk 288 0x800000000000e54c969b821d80000000000023e295769f5a80000000000143fdac1ed675 <|
  consChunk 288 0x8000008983cde974d8f856608000003de51a285c1b4d5ad07ffffffffffff1d12a3990d2 <|
  consChunk 288 0x80000012511ab20a54d0c04c800000139981038217ac8df08000002f2c599e2b0aaa2c08 <|
  consChunk 288 0x80000000f43c1d42d360f04f80000005dbec571c92009dba8000000892c4b03f12f13458 <|
  consChunk 288 0x800000017413e04141f631248000000202c851b0c58bc37580000003a0bf94f220024ff7 <|
  consChunk 288 0x80000000519e0b3ec01eadc580000000a4cd067666789131800000003c13acc0eef27949 <|
  consChunk 288 0x8000000071c7fe4aaeb14a10800000000577f1cf8b55c40f800000009e28ef1fc050d747 <|
  consChunk 288 0x800000003b37ef3ce39517068000000022ef4378c7e5428d800000000b283c380ae4d0e6 <|
  consChunk 288 0x8000000002197f451456e51380000000378feb04c779900a8000000006e27a598d94999e <|
  consChunk 288 0x8000000000005b719a72be108000000000759b7457101da5800000001a10f9aea55f8593 <|
  0x800000000062edde0679016780000000005d1d8aa6476e618000000000000009f73b564d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7088` pass. -/
theorem node7088_first : firstCheck 7088 node7088 = true := by
  cega

/-- The fields `13` to `24` of the node `7088` pass. -/
theorem node7088_second : fieldsCheck 13 12 7088 node7088 = true := by
  cega

/-- The stored value of the node `7089`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7089 : ℕ :=
  consChunk 288 0x7fffffffffec3711e444164d7fffffffffddd6ad63d81307800000000017b0ffabe0f1cd <|
  consChunk 288 0x7ffffffffff7d6b672d69fa380000000000c9c01ca82cace80000000000c81902c75d1bf <|
  consChunk 288 0x8000000000057209763252017ffffffffffd7aaeebd53b37800000000007327389263a23 <|
  consChunk 288 0x7fffffffffff1c9703a14761800000000003ae6380e32d4a7ffffffffffbf36f0f2be4dd <|
  consChunk 288 0x8000000000025f5204cc4561800000000001892e722c326f7ffffffffffda3c7f5baae77 <|
  consChunk 288 0x80000000000091a5cfad36ca7ffffffffffe2469f23390437fffffffffff8daa5e854639 <|
  consChunk 288 0x800000000000815d5bec6a867ffffffffffe85eecff8f497800000000000f6489f74aa97 <|
  consChunk 288 0x800000000000e8d9b7bc537f80000000000028d3f825003f8000000000014ec30ac70130 <|
  consChunk 288 0x8000008c89630d14d0a73a408000003f6998710a9ac466d07ffffffffffff32d02127497 <|
  consChunk 288 0x80000012b3506c5d9b48ee5480000013fd8ac9ea3ac32bb88000003016c6101f061666d0 <|
  consChunk 288 0x80000000f868d2bdec0b61ff80000005fbfa462c79c0083d80000008bcd9e99a0d21af06 <|
  consChunk 288 0x800000017bc606a644ee18fb800000020d46dbceb48c766e80000003b3327d18cef64f6e <|
  consChunk 288 0x800000005334d38af7a93c7d80000000a86315c081b847f6800000003cdc291612c58f8a <|
  consChunk 288 0x80000000743db84b021e4508800000000587fdb38a16c27f80000000a11fc095949e62de <|
  consChunk 288 0x800000003c44750ccd65f8ec80000000239c1628368a35b7800000000b6a400290a25a31 <|
  consChunk 288 0x80000000021b550490a027468000000038d53c7c285f78178000000006f59fa36ea27daa <|
  consChunk 288 0x8000000000005c80a1d3265c800000000074e16941bf4d9b800000001a858e9713a3ffa1 <|
  0x80000000006365578fe5225780000000005d94c523f75a908000000000000009fd7798ff

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7089` pass. -/
theorem node7089_first : firstCheck 7089 node7089 = true := by
  cega

/-- The fields `13` to `24` of the node `7089` pass. -/
theorem node7089_second : fieldsCheck 13 12 7089 node7089 = true := by
  cega

/-- The stored value of the node `7090`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7090 : ℕ :=
  consChunk 288 0x7fffffffffebc5e399bd526f7fffffffffdd2833ebe80d0a8000000000180a5d6f3ecedb <|
  consChunk 288 0x7ffffffffff7a1ee8bbb084f80000000000cdb89496138ce80000000000ccc2b2c8ffc7b <|
  consChunk 288 0x80000000000593a07ff52c9c7ffffffffffd66ace8f85ccd800000000007534fc40c0abf <|
  consChunk 288 0x7fffffffffff0c9ced75799d800000000003bf93f75638c27ffffffffffbde7fedcb1146 <|
  consChunk 288 0x8000000000026a3491e42a748000000000019449e24031607ffffffffffd9ab9f7ddfc41 <|
  consChunk 288 0x80000000000093c0e61ed1ce7ffffffffffe16e4b4083e137fffffffffff91245750360a <|
  consChunk 288 0x8000000000007e4d2b32cc9e7ffffffffffe81994baa69d5800000000000fe222641272c <|
  consChunk 288 0x800000000000ebd2eea86b978000000000002da7a9017abc80000000000158dbe560030b <|
  consChunk 288 0x8000008fadc500d24c8758e080000040fb304e4b9eca0b007ffffffffffff47ba4ce1cc0 <|
  consChunk 288 0x8000001319b7ee73783f838c8000001465eebe330ef86198800000310c18652e4fd03788 <|
  consChunk 288 0x80000000fcc5d8bf1762ac73800000061d57bb98fda09a8b80000008e8dce7c36f001f34 <|
  consChunk 288 0x8000000183c2ab228fdca77c80000002183af42ef0f6561080000003c67ae3868a5085ed <|
  consChunk 288 0x8000000054e0aeb77415276080000000ac17e792f50cc477800000003db293aee87108e8 <|
  consChunk 288 0x8000000076ceddac85c84abc8000000005966c85a476c65180000000a438a3e347fd8608 <|
  consChunk 288 0x800000003d5cbfd78f20de25800000002453010af048ac91800000000bae2fc17e2e7361 <|
  consChunk 288 0x80000000021de767944e02df800000003a26e8911cb3bb7e800000000707e83352cfc075 <|
  consChunk 288 0x8000000000005d7e5da3131380000000007431464a5b6307800000001b008b6d3b9f330f <|
  0x800000000063aabca1caec9180000000005ddaa2601d47e2800000000000000a02700c97

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7090` pass. -/
theorem node7090_first : firstCheck 7090 node7090 = true := by
  cega

/-- The fields `13` to `24` of the node `7090` pass. -/
theorem node7090_second : fieldsCheck 13 12 7090 node7090 = true := by
  cega

/-- The stored value of the node `7091`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7091 : ℕ :=
  consChunk 288 0x7fffffffffeb61074ffef9987fffffffffdc904d6fdb2d988000000000185352a39ddbac <|
  consChunk 288 0x7ffffffffff7722d34b780ff80000000000d12e90becba7880000000000d0ee0a55ee5cb <|
  consChunk 288 0x800000000005b1cff29cd3107ffffffffffd542f212301258000000000076f74fa3db40c <|
  consChunk 288 0x7ffffffffffefcfd87411510800000000003ce4b34943ae17ffffffffffbcc21c5d0e72e <|
  consChunk 288 0x800000000002736c19b022b98000000000019e78ab66f1477ffffffffffd932482e6ae50 <|
  consChunk 288 0x8000000000009599de1f40c07ffffffffffe0a7728e2d53c7fffffffffff94f93689960a <|
  consChunk 288 0x8000000000007adca15c56d17ffffffffffe7e5c6d19bd5f800000000001056df6100d97 <|
  consChunk 288 0x800000000000ee310e5d8c8b80000000000032548cc2d1c380000000000162334813cb68 <|
  consChunk 288 0x80000092ef28374a0517a200800000429869b99323ac38407ffffffffffff5baf6d3e10b <|
  consChunk 288 0x8000001384233122a5dfbcd480000014d28fc10e863a4448800000320c221e730a3a3d58 <|
  consChunk 288 0x800000010153bfe5a440588d800000063ff26e3d930e628a8000000916c92693c620ee90 <|
  consChunk 288 0x800000018c05e3a42e13815b8000000223a00c7cba371cf780000003da95418c96655157 <|
  consChunk 288 0x8000000056a18efa20fa3c2880000000afe9533b6a657b69800000003e98e08abb6f3c93 <|
  consChunk 288 0x80000000797b10a3ea6443668000000005a338edf3cac9d180000000a7721016b397c72e <|
  consChunk 288 0x800000003e7febbc7800c3388000000025141d548605421d800000000bf3fb749f050494 <|
  consChunk 288 0x8000000002213f809452b1a8800000003b84ca2c511d201580000000071948cb5ceae1f1 <|
  consChunk 288 0x8000000000005e69b2b360bd8000000000738ad65fe4419c800000001b819b93b82ba428 <|
  0x800000000063bdb0d65a161380000000005deec2f361e4c1800000000000000a063aaf8d

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7091` pass. -/
theorem node7091_first : firstCheck 7091 node7091 = true := by
  cega

/-- The fields `13` to `24` of the node `7091` pass. -/
theorem node7091_second : fieldsCheck 13 12 7091 node7091 = true := by
  cega

/-- The stored value of the node `7092`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7092 : ℕ :=
  consChunk 288 0x7fffffffffeb095fb1a5dcb57fffffffffdc1067d92a938c8000000000188b1318166954 <|
  consChunk 288 0x7ffffffffff747d98ea0864680000000000d419ca0950f5e80000000000d491b1b3e2698 <|
  consChunk 288 0x800000000005cc55eaaad8907ffffffffffd435ca68e88ab800000000007869cba334c7d <|
  consChunk 288 0x7ffffffffffeedd5488e468c800000000003da6571b3b5607ffffffffffbbc806aa1275b <|
  consChunk 288 0x8000000000027ae15a90d472800000000001a7a523b6ad777ffffffffffd8d1b436643ce <|
  consChunk 288 0x800000000000972c722e06737ffffffffffdff3b90bcc1537fffffffffff9923d06e9cb5 <|
  consChunk 288 0x80000000000077106161f2bb7ffffffffffe7c42597d52408000000000010c1cec8e04d4 <|
  consChunk 288 0x800000000000efedffcb03a880000000000036d1e16d875b8000000000016ab558245761 <|
  consChunk 288 0x800000964b3e245d7276afe0800000443f9d5066befdde107ffffffffffff6e92532ed01 <|
  consChunk 288 0x80000013f252f64f009f1cf480000015433c79d28eacda9c80000033168591ab6bc340a0 <|
  consChunk 288 0x80000001061204996680245e8000000663b2d92fae2be60a800000094690fa00c148c432 <|
  consChunk 288 0x80000001948a8b3fa0336aa1800000022f6fa3579361022980000003ef7a46d220f4b133 <|
  consChunk 288 0x8000000058770483002fa56a80000000b3d4b83f3758b3a7800000003f90a0177db6f111 <|
  consChunk 288 0x800000007c417341e88f4eb48000000005ae614351f9d33080000000aac9ea063ad5519d <|
  consChunk 288 0x800000003face7aa77db01c88000000025df55573c1bda26800000000c3b8cf27bbbbe37 <|
  consChunk 288 0x8000000002255f051a914edd800000003cee7f681e50894e800000000729b8153ef80539 <|
  consChunk 288 0x8000000000005f419aa048e6800000000072edca0c324678800000001c08535b9016c939 <|
  0x8000000000639e10dc0337f480000000005dd1002742a638800000000000000a095c2f1f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7092` pass. -/
theorem node7092_first : firstCheck 7092 node7092 = true := by
  cega

/-- The fields `13` to `24` of the node `7092` pass. -/
theorem node7092_second : fieldsCheck 13 12 7092 node7092 = true := by
  cega

/-- The stored value of the node `7093`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7093 : ℕ :=
  consChunk 288 0x7fffffffffeabfb974e6ed267fffffffffdba9c7aa687b31800000000018b0f13285e91e <|
  consChunk 288 0x7ffffffffff72351a927928a80000000000d672e4c125bbc80000000000d7a536a1e573b <|
  consChunk 288 0x800000000005e2f6a9418f797ffffffffffd3459d11a1b5d80000000000798891e68682e <|
  consChunk 288 0x7ffffffffffedf4004011306800000000003e3c367554bf17ffffffffffbafc309082c26 <|
  consChunk 288 0x8000000000028080317b8e8f800000000001afbb4b7eb2127ffffffffffd88af4c2d1362 <|
  consChunk 288 0x8000000000009874b64c2f607ffffffffffdf54a3dfccf3f7fffffffffff9d9e6109bd8f <|
  consChunk 288 0x80000000000072eda6b857da7ffffffffffe7b531c1c85fb8000000000011220e8a5ebf8 <|
  consChunk 288 0x800000000000f104cdfe50be8000000000003b1756ac2054800000000001724f86dab2bd <|
  consChunk 288 0x80000099bf474ffafee9848080000045eefe18ec197dd0507ffffffffffff804aac30b40 <|
  consChunk 288 0x8000001463f8efb6cd6590a880000015b7b17a878bb39298800000342aba8ec7069f9440 <|
  consChunk 288 0x800000010aff249a01cfdcb080000006887cf2ffe17f905880000009781e64dcdc8aa5a0 <|
  consChunk 288 0x800000019d4a6f9ebd78ed93800000023ba17ed2262b16c880000004051f3a5ecd9cfc5f <|
  consChunk 288 0x800000005a60455cba271df680000000b7d70fd4b95f1de880000000409afddd8eee57fb <|
  consChunk 288 0x800000007f20b29a4bab3d9b8000000005b7e6f7370ab75380000000ae3d9936d17ea62d <|
  consChunk 288 0x8000000040e27dba8be0e5fc8000000026b46792c0fbbbea800000000c84c86a0919cbd6 <|
  consChunk 288 0x80000000022a40d615add2ca800000003e636e882d10e73f8000000007392e47e6c230f8 <|
  consChunk 288 0x800000000000600525ac7ad880000000007259d208ba0a46800000001c9433599593a797 <|
  0x8000000000634bf21304f4e480000000005d816becfc8456800000000000000a0b46ff2f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7093` pass. -/
theorem node7093_first : firstCheck 7093 node7093 = true := by
  cega

/-- The fields `13` to `24` of the node `7093` pass. -/
theorem node7093_second : fieldsCheck 13 12 7093 node7093 = true := by
  cega

/-- The stored value of the node `7094`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7094 : ℕ :=
  consChunk 288 0x7fffffffffea84c985ed3a2f7fffffffffdb5d85217273a2800000000018c45f5f4d8ce7 <|
  consChunk 288 0x7ffffffffff704e9a87458c780000000000d83381342922080000000000da211fdc1ae82 <|
  consChunk 288 0x800000000005f57d1d43d8897ffffffffffd2747e6fcac23800000000007a50557c2acca <|
  consChunk 288 0x7ffffffffffed158a06bb88d800000000003ea4a92174b0a7ffffffffffba60bcd7a7957 <|
  consChunk 288 0x8000000000028437c6462678800000000001b6a8fce89e4b7ffffffffffd85eef1d4ae27 <|
  consChunk 288 0x800000000000996f1ffeaddb7ffffffffffdecb95b73ade97fffffffffffa2629dce1a3c <|
  consChunk 288 0x8000000000006e7a341bf2ea7ffffffffffe7b949775b006800000000001176cece5f162 <|
  consChunk 288 0x800000000000f171ae2447968000000000003f1d241f206c80000000000178f0bf2158ef <|
  consChunk 288 0x8000009d4825e898242328e080000047a4a2fe2c96bb77807ffffffffffff90c536a4678 <|
  consChunk 288 0x80000014d8b9f7ad3b7a08cc800000162f9b8bdb1bbbba848000003548135c528ffd30a0 <|
  consChunk 288 0x800000011018b7d5c3310a2280000006ae30e85044af69af80000009ab540532440f0890 <|
  consChunk 288 0x80000001a63e7ed0cb0f84e980000002482be99f5b5374f3800000041b76634dc989d9b3 <|
  consChunk 288 0x800000005c5c365c11c107ac80000000bbecfe6c130e0f6c8000000041b8c1a07983bd90 <|
  consChunk 288 0x8000000082171352bf78fb598000000005bfce068cd7424880000000b1ca1ce1e1a8220b <|
  consChunk 288 0x80000000421f5b2cd15657b5800000002792ea5c3df49e00800000000ccf8cebc118d58c <|
  consChunk 288 0x80000000022fd9b0f39f0e91800000003fe2cbbd001ff304800000000747a4cdc45f293c <|
  consChunk 288 0x80000000000060b37c540f5a800000000071ceb6938a1ccc800000001d24abaf848d3bc8 <|
  0x800000000062c79f60b8e39780000000005d004d63a3d9d1800000000000000a0bf4e738

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7094` pass. -/
theorem node7094_first : firstCheck 7094 node7094 = true := by
  cega

/-- The fields `13` to `24` of the node `7094` pass. -/
theorem node7094_second : fieldsCheck 13 12 7094 node7094 = true := by
  cega

/-- The stored value of the node `7095`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7095 : ℕ :=
  consChunk 288 0x7fffffffffea592b86bb2b8e7fffffffffdb2c89f6521428800000000018c4f113f9ee86 <|
  consChunk 288 0x7ffffffffff6eceb106554bc80000000000d95648ce9271180000000000dbfefd0374fb7 <|
  consChunk 288 0x80000000000603bb5328aea07ffffffffffd1c44d16211d2800000000007abe61742103c <|
  consChunk 288 0x7ffffffffffec438d73d1431800000000003ede565cb75717ffffffffffb9f779d31a578 <|
  consChunk 288 0x80000000000285faabe3dd28800000000001bc5e14cc9a257ffffffffffd84e5b068d764 <|
  consChunk 288 0x8000000000009a188c8f71ba7ffffffffffde59cbaafc05e7fffffffffffa769c7e15530 <|
  consChunk 288 0x80000000000069bc41be739e7ffffffffffe7d0a7e1a7be58000000000011bf53d872efa <|
  consChunk 288 0x800000000000f1320384928580000000000042dc1d5eb9838000000000017e898d60d5c7 <|
  consChunk 288 0x800000a0e27040cda784f6c0800000495e8fca3e8fc96be07ffffffffffff9ff3d7f4298 <|
  consChunk 288 0x80000015503048aa9d34412080000016aa9a0a58d2ccfc78800000366dc1da75cb5532f0 <|
  consChunk 288 0x80000001155b8b6961e70b1580000006d4abd37f423a074780000009e00e0c0e27318128 <|
  consChunk 288 0x80000001af5ef3d9a6807066800000025503f09ae39a51bd80000004326f74b876890cc1 <|
  consChunk 288 0x800000005e6974c307372c1d80000000c012e4ae080720ac8000000042ea52917d072955 <|
  consChunk 288 0x8000000085227f0cfc6949368000000005c61c73db08303880000000b56c20565613f2d0 <|
  consChunk 288 0x80000000436217cb10de243480000000287a4ff54e31a5f0800000000d1bb4f1d7ccece2 <|
  consChunk 288 0x80000000023619012f5194fc80000000416b9f6e96b8d5d280000000075515f18fafc09f <|
  consChunk 288 0x800000000000614be09714e68000000000714c6aabc9b44f800000001db91f32bb8a8969 <|
  0x80000000006211988eae569f80000000005c4e20a4b93e19800000000000000a0b6a2adc

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7095` pass. -/
theorem node7095_first : firstCheck 7095 node7095 = true := by
  cega

/-- The fields `13` to `24` of the node `7095` pass. -/
theorem node7095_second : fieldsCheck 13 12 7095 node7095 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
