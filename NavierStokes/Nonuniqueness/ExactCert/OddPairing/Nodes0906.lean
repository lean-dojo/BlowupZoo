/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0894
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `7248` to `7255` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `7248` to `7255`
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

* `node7248` to `node7255`: the stored value of a node, `54` signed slots of
  width `96`.
* `node7248_first`, `_second` to `node7255_first`, `_second`: the two tests of a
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

/-- The stored value of the node `7248`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7248 : ℕ :=
  consChunk 288 0x7fffffffffff6bac99f043a77ffffffffffe57ef07d452f18000000000014acd75d191ab <|
  consChunk 288 0x7fffffffffffc0a1a7afe4d5800000000000897ab086528880000000000069514430821b <|
  consChunk 288 0x8000000000003e2c93739fe07fffffffffffdccb399a7a9f8000000000003ab2b5aa6956 <|
  consChunk 288 0x7fffffffffffeef7db1f1c42800000000000243fec187f277fffffffffffe86a01daa7c0 <|
  consChunk 288 0x8000000000000a8bf8a05d6b8000000000000e56420452ef7fffffffffffe76f581d1765 <|
  consChunk 288 0x8000000000000b3676f047f47fffffffffffe8a51633ed477ffffffffffff9f00e84ca39 <|
  consChunk 288 0x8000000000000770bcccd6c47ffffffffffff439d6227ec0800000000000056a43356b58 <|
  consChunk 288 0x8000000000000b913ccfe0788000000000000417c7a74c9e8000000000000b2127e799ef <|
  consChunk 288 0x80000006771a1a0bd3ee3c1b8000000409ee57e1075fc87680000000000004a63e310e16 <|
  consChunk 288 0x80000000bdddfb044b761ad280000000bc640f54c100408c80000001a8b2a164be1e26ae <|
  consChunk 288 0x800000000afa724b9cbdb8e380000000349cbe8f3c8156dd8000000052467991c58c9ad5 <|
  consChunk 288 0x800000000e04ed09f7f3a62c8000000010d1b0e0ba7211ad800000002946e8c2efe93611 <|
  consChunk 288 0x800000000360dba2ed828e09800000000743a83b27fe05708000000003c9150c180c52a2 <|
  consChunk 288 0x80000000052ea2d03ceabfbb80000000003a712935a7229d8000000003e1eda598aacf75 <|
  consChunk 288 0x8000000001dff058456da8ca800000000197c03e3cc0722280000000013e22630dcb64c0 <|
  consChunk 288 0x80000000003e4010831054268000000001fa8718962bbdf38000000000895a19d0481010 <|
  consChunk 288 0x800000000000031784034cc980000000002fe4fd172441a68000000001768ba619625537 <|
  0x800000000010cb10b02c2fab800000000010a0f4c243d12480000000000000016b58cd17

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7248` pass. -/
theorem node7248_first : firstCheck 7248 node7248 = true := by
  cega

/-- The fields `13` to `24` of the node `7248` pass. -/
theorem node7248_second : fieldsCheck 13 12 7248 node7248 = true := by
  cega

/-- The stored value of the node `7249`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7249 : ℕ :=
  consChunk 288 0x7fffffffffff6cd6b884acf37ffffffffffe5e7820005c9080000000000144ceb5b74215 <|
  consChunk 288 0x7fffffffffffc0cf17247329800000000000877d559bedd080000000000067edea4e58b7 <|
  consChunk 288 0x8000000000003d9fcad78ea47fffffffffffdd3fba5d2cf1800000000000397296c43cbc <|
  consChunk 288 0x7fffffffffffef209645ff0b80000000000023452018fa4a7fffffffffffe875c4c7708f <|
  consChunk 288 0x8000000000000a60204049308000000000000e2c29bd5f287fffffffffffe75262e64c4b <|
  consChunk 288 0x8000000000000ae30d05508c7fffffffffffe9240ac3f02f7ffffffffffff9ef91aebde3 <|
  consChunk 288 0x8000000000000724b5b2bbe77ffffffffffff406a5bb5df6800000000000057090bce024 <|
  consChunk 288 0x8000000000000b862d484ea180000000000004538115deae8000000000000ac7693583c8 <|
  consChunk 288 0x8000000679690b03b74c3739800000040ac96bbee98ca89b800000000000048a5c232cd5 <|
  consChunk 288 0x80000000be803e5ab8d3834d80000000bce610f5c875bea380000001a93d07c1d82a594d <|
  consChunk 288 0x800000000af33e5c37cf40468000000034b5b0b82899291b8000000052506aa2e998b1b3 <|
  consChunk 288 0x800000000dfdc518912fccd28000000010cdb155eb239b9f80000000298167cef1394dfb <|
  consChunk 288 0x800000000362577d5725e88c800000000752073e65f746e88000000003ccd635b7450c3e <|
  consChunk 288 0x80000000052c2d6dc43497e880000000003c050bbf6042228000000003e0f51114d52072 <|
  consChunk 288 0x8000000001e5fe14ae84622e8000000001962ced3f2507bf80000000013e902f463bfa26 <|
  consChunk 288 0x80000000003f23f30fba656f8000000001f8ece69669191e8000000000895a396863ba67 <|
  consChunk 288 0x80000000000003022f410b2680000000003024138689d7c08000000001766d24cd1c1e86 <|
  0x800000000010de8a4a837374800000000010b7271f52ad64800000000000000164dc7ac2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7249` pass. -/
theorem node7249_first : firstCheck 7249 node7249 = true := by
  cega

/-- The fields `13` to `24` of the node `7249` pass. -/
theorem node7249_second : fieldsCheck 13 12 7249 node7249 = true := by
  cega

/-- The stored value of the node `7250`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7250 : ℕ :=
  consChunk 288 0x7fffffffffff6e3a415df11b7ffffffffffe65498745900b8000000000013eb5d0d4a48a <|
  consChunk 288 0x7fffffffffffc117d0ed213180000000000085623e183764800000000000666ad648ff5f <|
  consChunk 288 0x8000000000003cff64e2b62c7fffffffffffddbdaedcf739800000000000382821428671 <|
  consChunk 288 0x7fffffffffffef51d03343328000000000002246e958492b7fffffffffffe88a8f2a6d2c <|
  consChunk 288 0x8000000000000a3426596c068000000000000dfd2441303b7fffffffffffe740cb7529c0 <|
  consChunk 288 0x8000000000000a8bd5cd3f267fffffffffffe9a737c229467ffffffffffff9f1b5d121d6 <|
  consChunk 288 0x80000000000006d726bac3957ffffffffffff3da9e3d9d8180000000000005738d418b05 <|
  consChunk 288 0x8000000000000b74113c1516800000000000048b28bde4998000000000000a6f3bc9220d <|
  consChunk 288 0x800000067b81e1fcf8c3b1c4800000040b75a7e399a6f55c800000000000046b476de6ca <|
  consChunk 288 0x80000000bf21d8fccdfd4cab80000000bd711a6920277c8d80000001a9fc6bbd8651ad37 <|
  consChunk 288 0x800000000aec43ab95e424b48000000034ce00fffe9e80b0800000005266c42d953af63d <|
  consChunk 288 0x800000000df5b78c667f206d8000000010cc062fead13d0d8000000029be0bf1bd6b70fc <|
  consChunk 288 0x8000000003640aac027880f08000000007619e22f047500b8000000003d0dcb8e6be178d <|
  consChunk 288 0x8000000005298f2c6aef62ae80000000003d949029ce5b498000000003e04b2a670efd0d <|
  consChunk 288 0x8000000001ec943b4d8bfffb800000000194d48146fbb9fe80000000013ebcf6084beb4f <|
  consChunk 288 0x8000000000401f236c4e42c78000000001f76e4e359545f380000000008935933739428a <|
  consChunk 288 0x80000000000002ed6344953480000000003050a9150faa6980000000017646e496b53f97 <|
  0x800000000010f0287047cc7d800000000010cb6166c175ec80000000000000015e6cfcc2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7250` pass. -/
theorem node7250_first : firstCheck 7250 node7250 = true := by
  cega

/-- The fields `13` to `24` of the node `7250` pass. -/
theorem node7250_second : fieldsCheck 13 12 7250 node7250 = true := by
  cega

/-- The stored value of the node `7251`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7251 : ℕ :=
  consChunk 288 0x7fffffffffff6fd1fb0112557ffffffffffe6c5a80b90cf68000000000013887cc5f77cc <|
  consChunk 288 0x7fffffffffffc1799821434b800000000000832cb33e2d2a80000000000064cb59e1b466 <|
  consChunk 288 0x8000000000003c4d0d1e902f7fffffffffffde4428b40f7480000000000036d4fa6a86c4 <|
  consChunk 288 0x7fffffffffffef8ad272a7f080000000000021463a75b9627fffffffffffe8a792fe580b <|
  consChunk 288 0x8000000000000a08445fad298000000000000dc9ae60c2597fffffffffffe739fab44601 <|
  consChunk 288 0x8000000000000a3153801c8e7fffffffffffea2de99de8037ffffffffffff9f66b7c22e3 <|
  consChunk 288 0x800000000000068858c37f3f7ffffffffffff3b5946ad2b680000000000005737f9d1e82 <|
  consChunk 288 0x8000000000000b5b6868f06080000000000004beae8ca0748000000000000a18e352ce89 <|
  consChunk 288 0x800000067d5e0f15475cbbae800000040bf305386e7a48c28000000000000449315f76f6 <|
  consChunk 288 0x80000000bfc165d9f72e7ca080000000be036241cea1aedf80000001aaeac556471b4742 <|
  consChunk 288 0x800000000ae569e94152d3da8000000034e56e4139fe27358000000052885224aeefc719 <|
  consChunk 288 0x800000000decc28eb6e657b58000000010cc84514ae04c1a8000000029fc4d8fae103b37 <|
  consChunk 288 0x800000000365eae4b1a1c40280000000077249e079fe48508000000003d5155512182647 <|
  consChunk 288 0x800000000526c2b8ee3f1a7a80000000003f1e389eb2a7a38000000003dfed872a7d7647 <|
  consChunk 288 0x8000000001f3a71a59682096800000000193b1b23c73ccee80000000013ea80bf86c3098 <|
  consChunk 288 0x8000000000412fa42c0897998000000001f60b695b805203800000000088ed890d3e89bf <|
  consChunk 288 0x80000000000002d91d7bec158000000000306aff8481ced980000000017610c09650b8f6 <|
  0x800000000011000c63bf0fca800000000010ddcbcd12420380000000000000015835075c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7251` pass. -/
theorem node7251_first : firstCheck 7251 node7251 = true := by
  cega

/-- The fields `13` to `24` of the node `7251` pass. -/
theorem node7251_second : fieldsCheck 13 12 7251 node7251 = true := by
  cega

/-- The stored value of the node `7252`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7252 : ℕ :=
  consChunk 288 0x7fffffffffff7198f34466fc7ffffffffffe73a2cd340a27800000000001324959e9a2a3 <|
  consChunk 288 0x7fffffffffffc1f24eeaed9b80000000000080dfce5d3e41800000000000631295f98058 <|
  consChunk 288 0x8000000000003b8a5927a6067fffffffffffded246031602800000000000357aaa911cb4 <|
  consChunk 288 0x7fffffffffffefcaeec5ade18000000000002043f42c52e27fffffffffffe8cc11022fc0 <|
  consChunk 288 0x80000000000009dcaade64b18000000000000d923ec97b6e7fffffffffffe73d5ed3ab5d <|
  consChunk 288 0x80000000000009d40283bd8f7fffffffffffeab7782720297ffffffffffff9fda0c22d9c <|
  consChunk 288 0x8000000000000638935b44fc7ffffffffffff3975beb08828000000000000570ab0e9aa9 <|
  consChunk 288 0x8000000000000b3cb0ae6cd980000000000004ee076e8ac480000000000009c499a6f7cb <|
  consChunk 288 0x800000067ef7ed1a2e256614800000040c41a83e7fa9cbcb80000000000004244cd35957 <|
  consChunk 288 0x80000000c05da1cd418ef92d80000000be9b45826fcc853180000001ac027c938831e97d <|
  consChunk 288 0x800000000ade9b25f623ba018000000034fbbe85970753198000000052b3f3ddfc5a7c41 <|
  consChunk 288 0x800000000de2e59d9f4722108000000010cf0321e0ec5dc8800000002a3bade22e6d9f69 <|
  consChunk 288 0x800000000367eed03297f57f800000000783e852ccb87d658000000003d96e368cbd0b06 <|
  consChunk 288 0x800000000523c3d7fefc0ef6800000000040a0a26c0aaec28000000003dfd9fa49ec8ac4 <|
  consChunk 288 0x8000000001fb2ac33e975dc7800000000192bf97f3ac50f980000000013e5136da030f5d <|
  consChunk 288 0x80000000004253587d63a43d8000000001f4c466feb91b7e80000000008883afb7d67e20 <|
  consChunk 288 0x80000000000002c55b57ad26800000000030737aaf54f655800000000175c37699c3042d <|
  0x8000000000110e25d3e6b123800000000010ee62ca93bff480000000000000015217259b

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7252` pass. -/
theorem node7252_first : firstCheck 7252 node7252 = true := by
  cega

/-- The fields `13` to `24` of the node `7252` pass. -/
theorem node7252_second : fieldsCheck 13 12 7252 node7252 = true := by
  cega

/-- The stored value of the node `7253`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7253 : ℕ :=
  consChunk 288 0x7fffffffffff738a7d924a477ffffffffffe7b1aa7c878968000000000012bfeda129b98 <|
  consChunk 288 0x7fffffffffffc27ff5bdf9e68000000000007e7e7a19c2d780000000000061437bed235b <|
  consChunk 288 0x8000000000003ab8c91ebaff7fffffffffffdf6731349c7e800000000000341a9e128b9f <|
  consChunk 288 0x7ffffffffffff0117f22d9198000000000001f40e5e0627d7fffffffffffe8f75822c304 <|
  consChunk 288 0x80000000000009b1820e5f668000000000000d574622333e7fffffffffffe74a6b3adc3b <|
  consChunk 288 0x8000000000000974594b40e67fffffffffffeb43465156757ffffffffffffa0741622dc6 <|
  consChunk 288 0x80000000000005e81c88df467ffffffffffff37fc7517e56800000000000056b4f504fd3 <|
  consChunk 288 0x8000000000000b1865b3ae2880000000000005192d34929a80000000000009728f478f1a <|
  consChunk 288 0x80000006804aaec4a6bcd961800000040c61ddd6911d19cc80000000000003fccde160aa <|
  consChunk 288 0x80000000c0f5695e1830642080000000bf37454069a7234880000001ad3e62fcb75507a4 <|
  consChunk 288 0x800000000ad7c3a70d14bb27800000003510be8f438ca5f78000000052e89b151dab0d6b <|
  consChunk 288 0x800000000dd821749029613b8000000010d35c64d28456ae800000002a7bb68dbb1999e6 <|
  consChunk 288 0x80000000036a0dfaf3999d2680000000079658376184e3458000000003ddd6e3b9351465 <|
  consChunk 288 0x8000000005208f4dbb00406b8000000000421a88499ae7988000000003e00e9018509863 <|
  consChunk 288 0x800000000203131344e0bd64800000000191f9a6228c1b7280000000013db8a71b36709c <|
  consChunk 288 0x800000000043880bd673f6218000000001f3998889ffda5c800000000087f9c66731cbfd <|
  consChunk 288 0x80000000000002b21a4b40328000000000306aa0315b47bf80000000017558a3135be617 <|
  0x8000000000111a7a5287799f800000000010fd20bf5daf9680000000000000014c0536b0

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7253` pass. -/
theorem node7253_first : firstCheck 7253 node7253 = true := by
  cega

/-- The fields `13` to `24` of the node `7253` pass. -/
theorem node7253_second : fieldsCheck 13 12 7253 node7253 = true := by
  cega

/-- The stored value of the node `7254`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7254 : ℕ :=
  consChunk 288 0x7fffffffffff75a2300026ea7ffffffffffe82bac10c399680000000000125ac60570d5a <|
  consChunk 288 0x7fffffffffffc320a9adfcff8000000000007c0b74a798fd8000000000005f60cff0f9c5 <|
  consChunk 288 0x80000000000039d9c8d58b057fffffffffffe0022076376f80000000000032b6270e9a68 <|
  consChunk 288 0x7ffffffffffff05de55b2a558000000000001e3dceafeeab7fffffffffffe928c4442e06 <|
  consChunk 288 0x8000000000000986eac5b8bd8000000000000d192f27c0187fffffffffffe760980cfa87 <|
  consChunk 288 0x8000000000000912c88415457fffffffffffebd0c1bd46f27ffffffffffffa13371e995d <|
  consChunk 288 0x8000000000000597387223f37ffffffffffff36ea7e6081b8000000000000563a8ad1915 <|
  consChunk 288 0x8000000000000aef00a4f4d680000000000005401e4df33d8000000000000922ec10eaf4 <|
  consChunk 288 0x80000006815252aec1374e1d800000040c541be99ae5b0c580000000000003d2e9ac1862 <|
  consChunk 288 0x80000000c187b821a64667a680000000bfd605af05eeeb7180000001ae99af780796c0f6 <|
  consChunk 288 0x800000000ad0d1dc27605f5280000000352441e8caa0321e8000000053254bb0ed0a3d95 <|
  consChunk 288 0x800000000dcc782706b73a218000000010d96c4292bba5df800000002abbf9c7853d1a14 <|
  consChunk 288 0x80000000036c40c6340113878000000007a97950e51c09b48000000003e2403c8d8eb4d2 <|
  consChunk 288 0x80000000051d22d4515d91108000000000438ac06d27867c8000000003e08995dc2ec7f5 <|
  consChunk 288 0x80000000020b53c7cef3fe5b8000000001915ba8d09fcd6080000000013cdef9b8b50d3d <|
  consChunk 288 0x800000000044cb764421298f8000000001f28b245edd23b380000000008751ab8ac18d43 <|
  consChunk 288 0x800000000000029f57cd0e4280000000003051187a35be64800000000174cabed6d92abe <|
  0x8000000000112ee7d5d35be38000000000111472a1c3a96c800000000000000146007aae

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7254` pass. -/
theorem node7254_first : firstCheck 7254 node7254 = true := by
  cega

/-- The fields `13` to `24` of the node `7254` pass. -/
theorem node7254_second : fieldsCheck 13 12 7254 node7254 = true := by
  cega

/-- The stored value of the node `7255`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node7255 : ℕ :=
  consChunk 288 0x7fffffffffff77dbdf8c85fd7ffffffffffe8a7c399351688000000000011f55b7af6b75 <|
  consChunk 288 0x7fffffffffffc3d2a2237b88800000000000798952b1d83c8000000000005d6d2c220616 <|
  consChunk 288 0x80000000000038eeb181f5f57fffffffffffe0a254fa9cbf800000000000314e7faee669 <|
  consChunk 288 0x7ffffffffffff0af8a7da14a8000000000001d3b5ee019dd7fffffffffffe95fbc9ab90d <|
  consChunk 288 0x800000000000095cffa5b03d8000000000000cd85ec9d3187fffffffffffe77f615f2dde <|
  consChunk 288 0x80000000000008afbb7be8d47fffffffffffec5f6218d06e7ffffffffffffa216a346d6a <|
  consChunk 288 0x800000000000054628ebd9aa7ffffffffffff363cd4587ac8000000000000559f0154b76 <|
  consChunk 288 0x8000000000000ac0f803fe2d8000000000000562dd61933480000000000008d5cfff37e9 <|
  consChunk 288 0x80000006820b9ba05ade0eea800000040c19041c326ea2fe80000000000003a6d64531cf <|
  consChunk 288 0x80000000c213a9257fe03aca80000000c0764e0361d476ab80000001b00ffba5700f0ca4 <|
  consChunk 288 0x800000000ac9b66c475bd7ad80000000353623416c2b6f6d8000000053691c03da7c2d1a <|
  consChunk 288 0x800000000dbfed55ed2b1d0e8000000010e111759306fc7b800000002afc12d8bbd27d35 <|
  consChunk 288 0x80000000036e8059656ed6d98000000007bd2ca68ee8d89f8000000003e69c86a43eee38 <|
  consChunk 288 0x8000000005197d1bb5c1b5cd800000000044f03735d57ee78000000003e149a7ce2d9868 <|
  consChunk 288 0x800000000213e09bb4aa8500800000000190e1c0b50fdb8880000000013bc53e7b7507f5 <|
  consChunk 288 0x8000000000461b3d671d15738000000001f199aafbf0cef28000000000868d50b118f4b9 <|
  consChunk 288 0x800000000000028d1156bf8980000000003027b08258ddca800000000174151d76d01afe <|
  0x8000000000114948efaf2c7580000000001130fee2583d8e80000000000000014008c831

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `7255` pass. -/
theorem node7255_first : firstCheck 7255 node7255 = true := by
  cega

/-- The fields `13` to `24` of the node `7255` pass. -/
theorem node7255_second : fieldsCheck 13 12 7255 node7255 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
