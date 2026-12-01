/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0514
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `4208` to `4215` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `4208` to `4215`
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

* `node4208` to `node4215`: the stored value of a node, `54` signed slots of
  width `96`.
* `node4208_first`, `_second` to `node4215_first`, `_second`: the two tests of a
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

/-- The stored value of the node `4208`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4208 : ℕ :=
  consChunk 288 0x7ffffffffffffcd150ee30637ffffffffffffc54a658e2ea80000000000003b210573dfa <|
  consChunk 288 0x7ffffffffffffe90773b7a4080000000000001dac8269b7c80000000000002693cf9822d <|
  consChunk 288 0x80000000000000c67f07dbff7fffffffffffffaa729ca2fb80000000000001062c326b65 <|
  consChunk 288 0x7fffffffffffffc80e31fc3a8000000000000068f717f7397fffffffffffff6f8d3cd977 <|
  consChunk 288 0x800000000000005109ea97da800000000000004cfee45c7f7fffffffffffffadd59b97f2 <|
  consChunk 288 0x800000000000001b1ae08fc17fffffffffffffae04cb12c87fffffffffffffeac00a3dce <|
  consChunk 288 0x800000000000000b0374b6b57fffffffffffffcbe45df42e800000000000003651009850 <|
  consChunk 288 0x80000000000000236d0b3cd68000000000000003d105a7688000000000000034d01ad551 <|
  consChunk 288 0x80000006b49d937453af3b96800000069cf14824ad38e3997ffffffffffffffe30fbdb17 <|
  consChunk 288 0x800000021b374eaafa3ace3b800000034732f0c370d77a4e800000054fe8503c60628dcb <|
  consChunk 288 0x8000000015961a8d894d2e8d80000000c4b2a84e135f24db80000001608883eae36dfb75 <|
  consChunk 288 0x800000002227eb768e7a3869800000004313fd59f1f9b99480000000792a6f4453cf861b <|
  consChunk 288 0x800000000abe9a96cd8ce05d800000001344194243aecf15800000000a695ba5b9c2950a <|
  consChunk 288 0x800000000f8cd25880c0406d80000000015d32606ea6f9b280000000109ad92e58aa0244 <|
  consChunk 288 0x8000000006511fc55125947980000000085819dfaee07bbd80000000021b3da175b3ad2d <|
  consChunk 288 0x80000000004fde307dded9e28000000007a1536e7b99def38000000000c9570c89391241 <|
  consChunk 288 0x80000000000000001a455e42800000000025f4c124eb80a280000000040e73475cf86c49 <|
  0x800000000006ccf800efa652800000000006cc821dd81947800000000000000001f5a25a

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4208` pass. -/
theorem node4208_first : firstCheck 4208 node4208 = true := by
  cega

/-- The fields `13` to `24` of the node `4208` pass. -/
theorem node4208_second : fieldsCheck 13 12 4208 node4208 = true := by
  cega

/-- The stored value of the node `4209`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4209 : ℕ :=
  consChunk 288 0x7ffffffffffffcd67ae568377ffffffffffffc5996e7708b80000000000003ada4ad7338 <|
  consChunk 288 0x7ffffffffffffe947407965580000000000001d655da860380000000000002646d66147e <|
  consChunk 288 0x80000000000000c4027db2767fffffffffffffab8319c4a08000000000000102fdaa979c <|
  consChunk 288 0x7fffffffffffffc89c32c2ee8000000000000067ebd2affc7fffffffffffff7146edceee <|
  consChunk 288 0x800000000000005087001d66800000000000004ca4db62ac7fffffffffffffae6e0e9e23 <|
  consChunk 288 0x800000000000001b098f72a47fffffffffffffaea463b6437fffffffffffffeb028a30a2 <|
  consChunk 288 0x800000000000000ab9dd2f0f7fffffffffffffcc4dddc1e28000000000000035a060ec3e <|
  consChunk 288 0x8000000000000022d323b2ce8000000000000003a8bbf63680000000000000341eb48cd7 <|
  consChunk 288 0x80000006ba7c6034803f2f6480000006a39564a6dc5dcf667ffffffffffffffe41c5821e <|
  consChunk 288 0x800000021b37d52af1e59e78800000034846e214c3305e1480000005534e8795e978d6d8 <|
  consChunk 288 0x800000001587655feea0cf8c80000000c43e8f04c2abd14a80000001601aeb3b5cc4c7e6 <|
  consChunk 288 0x8000000022171bb2dc00c9cf8000000042e25ea57a1dd90f8000000078d053d1a40c0e7e <|
  consChunk 288 0x800000000acb13cf25ba1e0a800000001342723c103a10a3800000000a63fa1e36a9e713 <|
  consChunk 288 0x800000000f932b8a712f049280000000015ccc0e4adbd36180000000109f1ef52f1639d3 <|
  consChunk 288 0x80000000065276c36e668d5d800000000854dd1b95ded9fa80000000021a407c39747378 <|
  consChunk 288 0x80000000004d767a2072380880000000079da4c48a67e59f8000000000c58c621aef6234 <|
  consChunk 288 0x80000000000000001a673cf48000000000254104e19d72d3800000000409559bedf353b0 <|
  0x800000000006d23cbc736b52800000000006d1c744db7524800000000000000001f80d29

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4209` pass. -/
theorem node4209_first : firstCheck 4209 node4209 = true := by
  cega

/-- The fields `13` to `24` of the node `4209` pass. -/
theorem node4209_second : fieldsCheck 13 12 4209 node4209 = true := by
  cega

/-- The stored value of the node `4210`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4210 : ℕ :=
  consChunk 288 0x7ffffffffffffcdbcbb8bacf7ffffffffffffc5eb2ee369f80000000000003a90e34db3e <|
  consChunk 288 0x7ffffffffffffe98817601dd80000000000001d1ccab9472800000000000025f7fc4210a <|
  consChunk 288 0x80000000000000c18001a8327fffffffffffffac96ad3d3e80000000000000ffc4d5723d <|
  consChunk 288 0x7fffffffffffffc92b12c92c8000000000000066deb31c907fffffffffffff73039e3c23 <|
  consChunk 288 0x800000000000005000b92ee9800000000000004c4670f44a7fffffffffffffaf087a65d8 <|
  consChunk 288 0x800000000000001af6779c6f7fffffffffffffaf48c66e127fffffffffffffeb46c969a4 <|
  consChunk 288 0x800000000000000a70b60ce97fffffffffffffccbb6decc98000000000000034ec9be26a <|
  consChunk 288 0x800000000000002237c0fd3e800000000000000381ac5525800000000000003369bd8538 <|
  consChunk 288 0x80000006c04502d17924654f80000006aa264338671da1af7ffffffffffffffe51780980 <|
  consChunk 288 0x800000021b2ebdb4249b8cf780000003494c55149dcb48b78000000556a0043f703e117b <|
  consChunk 288 0x8000000015787b10bd9bf1a880000000c3c81ea01d70c3b3800000015fa79c48fc428869 <|
  consChunk 288 0x800000002206a60eb558af9d8000000042b109ded71020b8800000007875afe72f663bb2 <|
  consChunk 288 0x800000000ad7448d7646ae4f80000000134105f697ff2da9800000000a5ebcdfda0d286d <|
  consChunk 288 0x800000000f994d3db87df16e80000000015c4308cadf06b98000000010a3764e3e021d2b <|
  consChunk 288 0x800000000653c264f17eba9f8000000008514fbfa3746097800000000219490a953d8d04 <|
  consChunk 288 0x80000000004b2465d41c2957800000000799be8884e7e3398000000000c1c250cba4c92b <|
  consChunk 288 0x80000000000000001a88d08a800000000024a1365700bf92800000000404189f6ef99564 <|
  0x800000000006d7766642cffe800000000006d7015cda78cf800000000000000001fa759c

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4210` pass. -/
theorem node4210_first : firstCheck 4210 node4210 = true := by
  cega

/-- The fields `13` to `24` of the node `4210` pass. -/
theorem node4210_second : fieldsCheck 13 12 4210 node4210 = true := by
  cega

/-- The stored value of the node `4211`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4211 : ℕ :=
  consChunk 288 0x7ffffffffffffce143b180467ffffffffffffc63faca19fc80000000000003a44c8b57a0 <|
  consChunk 288 0x7ffffffffffffe9c9f9ac3ec80000000000001cd2c7c0daa800000000000025a73e45a88 <|
  consChunk 288 0x80000000000000bef77b4d9f7fffffffffffffadad5db53b80000000000000fc81a1f0f5 <|
  consChunk 288 0x7fffffffffffffc9baf10b5e8000000000000065cf8f0f497fffffffffffff74c37177f1 <|
  consChunk 288 0x800000000000004f76e5400a800000000000004be3a460a97fffffffffffffafa511c82a <|
  consChunk 288 0x800000000000001ae1729b717fffffffffffffaff20b5d937fffffffffffffeb8cae3b4c <|
  consChunk 288 0x800000000000000a2812c3b47fffffffffffffcd2d26dc7b800000000000003435bd086d <|
  consChunk 288 0x80000000000000219af4aa8980000000000000035be1078a8000000000000032b13aeba1 <|
  consChunk 288 0x80000006c5f84e0ca8f3a8f280000006b0a4a1721ecee3677ffffffffffffffe6012c56d <|
  consChunk 288 0x800000021b1c85f7ace47606800000034a43e43421ce517a8000000559dd8cb863dd8a8a <|
  consChunk 288 0x800000001569636ec87739e780000000c34f9ab2b505af94800000015f2efcbe191ab096 <|
  consChunk 288 0x8000000021f6948325cc3fff800000004280177117fa403280000000781ab11b51492633 <|
  consChunk 288 0x800000000ae32cfebce58a2080000000133fd7761dee20e6800000000a59a6693cc1f011 <|
  consChunk 288 0x800000000f9f39909f194d3080000000015b968a1319aa1f8000000010a7e14e0db9484a <|
  consChunk 288 0x80000000065503da3ba9af9f80000000084d7349f69cba7e800000000218576c34895dbc <|
  consChunk 288 0x800000000048e847c4f2ef1a800000000795a2906a391bb68000000000bdf9aeed248ce1 <|
  consChunk 288 0x80000000000000001aaa18ad80000000002414d7225a3e2c8000000003febde1161ff4a6 <|
  0x800000000006dca5a0b4a423800000000006dc31082ae37b800000000000000001fcdbaa

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4211` pass. -/
theorem node4211_first : firstCheck 4211 node4211 = true := by
  cega

/-- The fields `13` to `24` of the node `4211` pass. -/
theorem node4211_second : fieldsCheck 13 12 4211 node4211 = true := by
  cega

/-- The stored value of the node `4212`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4212 : ℕ :=
  consChunk 288 0x7ffffffffffffce6e30901ce7ffffffffffffc696ec6e84a800000000000039f5f5f6226 <|
  consChunk 288 0x7ffffffffffffea0ce80413980000000000001c875399a8c800000000000025549a4d8b4 <|
  consChunk 288 0x80000000000000bc68d828547fffffffffffffaec72f520080000000000000f934067d59 <|
  consChunk 288 0x7fffffffffffffca4bea7bd38000000000000064be3fbd0f7fffffffffffff7686864d3b <|
  consChunk 288 0x800000000000004ee956e6c1800000000000004b7c7657987fffffffffffffb04404a1e0 <|
  consChunk 288 0x800000000000001aca5c29fa7fffffffffffffb0a047b5947fffffffffffffebd41f40da <|
  consChunk 288 0x8000000000000009e00603cf7fffffffffffffcda31dc28680000000000000337bd15500 <|
  consChunk 288 0x8000000000000020fcd20bb5800000000000000337632db98000000000000031f534c37a <|
  consChunk 288 0x80000006cb96ccdc34fefda880000006b710fa7d9812a4477ffffffffffffffe6d95edb2 <|
  consChunk 288 0x800000021b01898dcecb6597800000034b2dfc84e5921ba2800000055d07a7f5fe064970 <|
  consChunk 288 0x80000000155a2449b6f2492280000000c2d535a24f1f6498800000015eb158188a33198b <|
  consChunk 288 0x8000000021e6ed4d07ae1a0780000000424f9865db54049d8000000077bf78dcd407b1a5 <|
  consChunk 288 0x800000000aeecd5118af247b80000000133ee7dbce40214e800000000a54b80ee3208db4 <|
  consChunk 288 0x800000000fa4f18a3a4ee6e580000000015ac65093aa83ad8000000010ac609391109c0b <|
  consChunk 288 0x8000000006563bc3e87b02f4800000000849493596e5eda98000000002176bdac7abfec7 <|
  consChunk 288 0x800000000046c2995fb590e1800000000791521d355148968000000000ba33a3050a92ee <|
  consChunk 288 0x80000000000000001acb15068000000000239b6c7c770f518000000003f946b40c120a58 <|
  0x800000000006e1cab03a2c10800000000006e1568b3ccf13800000000000000001ff3f46

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4212` pass. -/
theorem node4212_first : firstCheck 4212 node4212 = true := by
  cega

/-- The fields `13` to `24` of the node `4212` pass. -/
theorem node4212_second : fieldsCheck 13 12 4212 node4212 = true := by
  cega

/-- The stored value of the node `4213`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4213 : ℕ :=
  consChunk 288 0x7ffffffffffffceca9cfecdc7ffffffffffffc6f0f059887800000000000039a4688cab4 <|
  consChunk 288 0x7ffffffffffffea50e16411680000000000001c3a6f009ad800000000000025001063583 <|
  consChunk 288 0x80000000000000b9d418a3ce7fffffffffffffafe41eb10f80000000000000f5dc0f5a8e <|
  consChunk 288 0x7fffffffffffffcade14b2f78000000000000063aaaa5c897fffffffffffff784cebf979 <|
  consChunk 288 0x800000000000004e57ea284d800000000000004b10e9de427fffffffffffffb0e5789c39 <|
  consChunk 288 0x800000000000001ab116413f7fffffffffffffb15389774e7fffffffffffffec1d0531ca <|
  consChunk 288 0x800000000000000998a05a037fffffffffffffce1d603f468000000000000032bee85406 <|
  consChunk 288 0x80000000000000205d70692f800000000000000314393ce6800000000000003135b922c9 <|
  consChunk 288 0x80000006d120a3c75eb4142080000006bd6b6acffc4305fb7ffffffffffffffe7a03d9e6 <|
  consChunk 288 0x800000021addf392073949de800000034c0aca5f96c0682380000005601e82347c03668b <|
  consChunk 288 0x80000000154ac0ab0718b2db80000000c25909d83a618a33800000015e2ed4df3224278b <|
  consChunk 288 0x8000000021d7b1beb46b617080000000421f93dcaf93f12d80000000776417eb58c189d2 <|
  consChunk 288 0x800000000afa259e3b148ee080000000133e35d813614dc7800000000a4ff1a3a90869ac <|
  consChunk 288 0x800000000faa749fe2e2acb6800000000159d2cb3cd3a67a8000000010b0f2c96f1fb66d <|
  consChunk 288 0x80000000065769eca60605e7800000000844d2e251ec4a8d80000000021686afbfac8517 <|
  consChunk 288 0x800000000044b3fbb2e37ac580000000078ccd8d23e8c3028000000000b671b3e58c3078 <|
  consChunk 288 0x80000000000000001aebc5458000000000233478a0e4e75b8000000003f3b4076cfd3704 <|
  0x800000000006e6e5737542be800000000006e671c4b0cb3880000000000000000201a068

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4213` pass. -/
theorem node4213_first : firstCheck 4213 node4213 = true := by
  cega

/-- The fields `13` to `24` of the node `4213` pass. -/
theorem node4213_second : fieldsCheck 13 12 4213 node4213 = true := by
  cega

/-- The stored value of the node `4214`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4214 : ℕ :=
  consChunk 288 0x7ffffffffffffcf297de282c7ffffffffffffc74db6b620280000000000003950218ec02 <|
  consChunk 288 0x7ffffffffffffea95e26980b80000000000001bec1d5c628800000000000024a9a398428 <|
  consChunk 288 0x80000000000000b73958ccc37fffffffffffffb1041d892080000000000000f279e84df5 <|
  consChunk 288 0x7fffffffffffffcb717a4be7800000000000006294c607407fffffffffffff7a169ab50c <|
  consChunk 288 0x800000000000004dc288c882800000000000004aa104d5cf7fffffffffffffb189843abf <|
  consChunk 288 0x800000000000001a958bf5437fffffffffffffb20bd4a1ee7fffffffffffffec674c3d00 <|
  consChunk 288 0x800000000000000951ef211c7fffffffffffffce9bf168b58000000000000031ff14d06a <|
  consChunk 288 0x800000000000001fbcec673b8000000000000002f265db4c800000000000003072de4fe5 <|
  consChunk 288 0x80000006d69588d5b82154de80000006c3b3a8c16c5bd8007ffffffffffffffe8561ebf1 <|
  consChunk 288 0x800000021ab1baed27b48b48800000034cda3450de23396f800000056321e5c9b30ef8f6 <|
  consChunk 288 0x80000000153b38a9db3982df80000000c1db182f104251cb800000015da771f536f7d8d4 <|
  consChunk 288 0x8000000021c8de1f0010ab5d8000000041f006a524446bbd8000000077088d6e8fda2aa3 <|
  consChunk 288 0x800000000b0535dc2d1cae2180000000133dbda22b4c085c800000000a4b51739cbe9fa2 <|
  consChunk 288 0x800000000fafc092609d0db3800000000158bd20c2c29b478000000010b594928c0f69bc <|
  consChunk 288 0x8000000006588d2ead3821eb8000000008401184842e4b12800000000215a861c2f895ce <|
  consChunk 288 0x800000000042bd2a50c2e5658000000007881440d62276cb8000000000b2b5bff3cd2bbe <|
  consChunk 288 0x80000000000000001b0c2917800000000022df6feb9d97e18000000003ee065748793a4d <|
  0x800000000006ebf574098984800000000006eb823e290bef80000000000000000203ff04

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4214` pass. -/
theorem node4214_first : firstCheck 4214 node4214 = true := by
  cega

/-- The fields `13` to `24` of the node `4214` pass. -/
theorem node4214_second : fieldsCheck 13 12 4214 node4214 = true := by
  cega

/-- The stored value of the node `4215`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node4215 : ℕ :=
  consChunk 288 0x7ffffffffffffcf8accea72f7ffffffffffffc7ad39d70ac800000000000038f925eb896 <|
  consChunk 288 0x7ffffffffffffeadbe5200ac80000000000001b9c64f3878800000000000024515a40330 <|
  consChunk 288 0x80000000000000b498d2e3d87fffffffffffffb22711b21980000000000000ef0ddf6237 <|
  consChunk 288 0x7fffffffffffffcc0619bbf880000000000000617c9d8e5c7fffffffffffff7be3716f64 <|
  consChunk 288 0x800000000000004d292ba79c800000000000004a2ccff53e7fffffffffffffb2302d4652 <|
  consChunk 288 0x800000000000001a77b278767fffffffffffffb2c9226af07fffffffffffffecb2e49fcc <|
  consChunk 288 0x80000000000000090bfc01407fffffffffffffcf1ec8dc5380000000000000313c6cd4f9 <|
  consChunk 288 0x800000000000001f1b6847508000000000000002d1e7625b800000000000002facc345d2 <|
  consChunk 288 0x80000006dbf4d3d63868ae4880000006c9e913a29c6ff7f87ffffffffffffffe8fb8f2e8 <|
  consChunk 288 0x800000021a7caa14e159b162800000034d9be5632ab6b7868000000566114988df250931 <|
  consChunk 288 0x80000000152b89e1dc04c45080000000c15b4beb7264be2e800000015d1b0c960121d321 <|
  consChunk 288 0x8000000021ba6a98c9b05ee98000000041c0e50a439c8f9f8000000076acc9d512af2628 <|
  consChunk 288 0x800000000b0ffdd7ac69abdd80000000133d79757eacf55f800000000a46d491224f9260 <|
  consChunk 288 0x800000000fb4d1aacbd9a4278000000001578710659c80c38000000010ba40e64aba3f03 <|
  consChunk 288 0x800000000659a38c294799dc80000000083b062039ee55c3800000000214d17b859ba301 <|
  consChunk 288 0x800000000040dee2e5e7ee3c80000000078324b9954c5cf08000000000af01de6480774a <|
  consChunk 288 0x80000000000000001b2c402e8000000000229bad4be4ee338000000003e83db9f642be7b <|
  0x800000000006f0f9fd852662800000000006f08743322d4e800000000000000002065b0f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `4215` pass. -/
theorem node4215_first : firstCheck 4215 node4215 = true := by
  cega

/-- The fields `13` to `24` of the node `4215` pass. -/
theorem node4215_second : fieldsCheck 13 12 4215 node4215 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
