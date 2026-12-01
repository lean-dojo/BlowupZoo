/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.Nodes0102
meta import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodeCheck

/-!
# The nodes `912` to `919` of the pairings of the odd residual columns

## Motivation

The pairings `⟨R_j, v_raw⟩`, the norms off the ball of the columns `T_j` and the norm of `v_raw`
for
(4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are sums over the nodes `a π / 4016` of the mesh `2008`. What do the nodes `912` to `919`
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

* `node0912` to `node0919`: the stored value of a node, `54` signed slots of
  width `96`.
* `node0912_first`, `_second` to `node0919_first`, `_second`: the two tests of a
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

/-- The stored value of the node `912`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0912 : ℕ :=
  consChunk 288 0x800000000000c7fad73a0020800000000002db897f51d9397ffffffffffcd204839307b8 <|
  consChunk 288 0x8000000000007d6075d40b5a7fffffffffff4f1917f9c8a27fffffffffff3f0977a55816 <|
  consChunk 288 0x7fffffffffff9bd1bab8e4438000000000002cff3e96557a7fffffffffffaf6e091371ae <|
  consChunk 288 0x80000000000020bc01b2cf017fffffffffffbb4249c24ed68000000000001f902841e645 <|
  consChunk 288 0x7fffffffffffdb773e0521d27fffffffffffe5cec21f50a280000000000009499880fc42 <|
  consChunk 288 0x7ffffffffffffd815774feb280000000000024618298288c7ffffffffffff61c76c693fd <|
  consChunk 288 0x80000000000005d768e050818000000000000764cc57885a7fffffffffffef537936e0e6 <|
  consChunk 288 0x7fffffffffffffe984e9fa4d7ffffffffffffa86466da2397fffffffffffdfc38b1972ef <|
  consChunk 288 0x8000000001668797069f2b868000000001d60dd517d2b963800000000000077b30af7fc2 <|
  consChunk 288 0x80000000000b5de88bf1b3f880000000003dd2f561c1d827800000000097efb9dee4b423 <|
  consChunk 288 0x80000000003958f0a4aa570880000000000c0f1a4f05c96a80000000000410f16674d503 <|
  consChunk 288 0x8000000000467b21a5f8444f8000000000475ff08a850138800000000039101361742bb6 <|
  consChunk 288 0x800000000000c54c9c09aed180000000002034965bfaf8d3800000000006cfae47e7a263 <|
  consChunk 288 0x800000000002b019a3f056268000000000069557f0e90863800000000008f604cbb1c971 <|
  consChunk 288 0x80000000000863b701dcae578000000000034c0729c6145e800000000003e9f54c400e21 <|
  consChunk 288 0x8000000000013588e95f697f80000000000b1c21b2052a3c8000000000073b1664c4e1f0 <|
  consChunk 288 0x80000000000053f4f1517479800000000005825821796aae80000000000e302a68bba541 <|
  0x800000000000b172b5aaeeaa80000000000558ed260fed528000000000000008c691e2e2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `912` pass. -/
theorem node0912_first : firstCheck 912 node0912 = true := by
  cega

/-- The fields `13` to `24` of the node `912` pass. -/
theorem node0912_second : fieldsCheck 13 12 912 node0912 = true := by
  cega

/-- The stored value of the node `913`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0913 : ℕ :=
  consChunk 288 0x800000000000cab375907b4d800000000002e8861e15cada7ffffffffffcc5fc547c4541 <|
  consChunk 288 0x8000000000007ec2375e24697fffffffffff4bde1457acba7fffffffffff3bc78fd9b811 <|
  consChunk 288 0x7fffffffffff9adcb072811d8000000000002d8dbbac46547fffffffffffad4575321f57 <|
  consChunk 288 0x8000000000002097c4b19ebe7fffffffffffba0c1842fa23800000000000208f75af6b1f <|
  consChunk 288 0x7fffffffffffda301b6e2e0a7fffffffffffe58315f4744d80000000000009682d6d4e46 <|
  consChunk 288 0x7ffffffffffffe0dbc5325e48000000000002483d198d3047ffffffffffff6197a8751d3 <|
  consChunk 288 0x80000000000005fb3ad8b208800000000000084a921c0e767fffffffffffef20c1340bd5 <|
  consChunk 288 0x7fffffffffffffb95c43d2c57ffffffffffff9f3f5919ad17fffffffffffdfa8352fd89d <|
  consChunk 288 0x800000000161ee72ea1325068000000001cf4d840e3f4f33800000000000072f5c97e26d <|
  consChunk 288 0x80000000000bdb9dc7b7660a80000000003e49ff878fa0bf800000000096dcfb12ceba0e <|
  consChunk 288 0x80000000003a1d8afcb96a1580000000000af86518b7018b8000000000038fc2bf4ed0f5 <|
  consChunk 288 0x800000000047fcda3dd1579f8000000000467b70f449fed180000000003761bc108ba497 <|
  consChunk 288 0x800000000000c6e575fcd2fb800000000020af0b2418a6568000000000072f9aeda0acac <|
  consChunk 288 0x8000000000026348157d239a80000000000687a02d8a4624800000000009eadf03d0e519 <|
  consChunk 288 0x800000000007a87f2d0b03278000000000033d459f698d8b8000000000045399cdcdc023 <|
  consChunk 288 0x8000000000016239425225ff80000000000a82b55e31c81580000000000776a46f5fb21a <|
  consChunk 288 0x8000000000005553f6a185c38000000000054d10642ad42080000000000dd2311828c4c8 <|
  0x800000000000b0b6779cdc8e80000000000563c0d9319ada8000000000000008d9c51aea

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `913` pass. -/
theorem node0913_first : firstCheck 913 node0913 = true := by
  cega

/-- The fields `13` to `24` of the node `913` pass. -/
theorem node0913_second : fieldsCheck 13 12 913 node0913 = true := by
  cega

/-- The stored value of the node `914`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0914 : ℕ :=
  consChunk 288 0x800000000000cd584d3ace5e800000000002f51873a62bf27ffffffffffcba53be7a75d4 <|
  consChunk 288 0x8000000000008012610fa4ab7fffffffffff48b7aeab8ba07fffffffffff38a3823a1b18 <|
  consChunk 288 0x7fffffffffff99f4e5d084cc8000000000002e14de165a1c7fffffffffffab2696222647 <|
  consChunk 288 0x800000000000206a64aba5727fffffffffffb8de04c3a7bd800000000000218b14cef2de <|
  consChunk 288 0x7fffffffffffd8ec8526667e7fffffffffffe53c375ab09480000000000009886eaf442b <|
  consChunk 288 0x7ffffffffffffe9a6305f589800000000000249e874e03d87ffffffffffff61baf652794 <|
  consChunk 288 0x80000000000006197bbfdadb80000000000009350be2a15d7fffffffffffeef1d7650dd3 <|
  consChunk 288 0x7fffffffffffff8322de2b367ffffffffffff963141378457fffffffffffdf96d721fcb0 <|
  consChunk 288 0x80000000015daa5d8d54db658000000001c90e676efc6e2480000000000006deda3cb740 <|
  consChunk 288 0x80000000000c60d801e723da80000000003ec8b3078bf1f8800000000095e6ed1fa7fdc4 <|
  consChunk 288 0x80000000003af0a478358121800000000009f4aef03b693a8000000000031d67c348d135 <|
  consChunk 288 0x8000000000497f2aa0f0681b800000000045952a42293b78800000000035bd448da20c4f <|
  consChunk 288 0x800000000000c98c5b478cce8000000000211d28f5bbbada800000000007a7a9abbc6d70 <|
  consChunk 288 0x8000000000021c5bf5321652800000000006769bc70d666a80000000000aeed876d0bda7 <|
  consChunk 288 0x800000000006f9e5d260d1e9800000000003300c9d803552800000000004c62a9023f33f <|
  consChunk 288 0x80000000000195d9120e6959800000000009e7ba0192d772800000000007ad20e5156701 <|
  consChunk 288 0x80000000000056a7e6d74f2f8000000000051ab9b24e664680000000000d6d5451063de3 <|
  0x800000000000affc111c07d28000000000056e91975aded48000000000000008ecd219bf

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `914` pass. -/
theorem node0914_first : firstCheck 914 node0914 = true := by
  cega

/-- The fields `13` to `24` of the node `914` pass. -/
theorem node0914_second : fieldsCheck 13 12 914 node0914 = true := by
  cega

/-- The stored value of the node `915`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0915 : ℕ :=
  consChunk 288 0x800000000000cfe7ce54fd3d800000000003013593a0fd1c7ffffffffffcaf1333f98054 <|
  consChunk 288 0x800000000000814f6ff83bf67fffffffffff45a7f1b3d96b7fffffffffff35a067f877c2 <|
  consChunk 288 0x7fffffffffff991b402c2f178000000000002e941c62a36b7fffffffffffa912cb8fd201 <|
  consChunk 288 0x8000000000002033c93abcd47fffffffffffb7b8c9794628800000000000228235896604 <|
  consChunk 288 0x7fffffffffffd7ad329579a27fffffffffffe4fa683031de80000000000009aa1198956f <|
  consChunk 288 0x7fffffffffffff270eb3386480000000000024b166e2be927ffffffffffff62314f3c997 <|
  consChunk 288 0x800000000000063205b353cb8000000000000a23b06bf2df7fffffffffffeec6e406107c <|
  consChunk 288 0x7fffffffffffff46e2d516637ffffffffffff8d4213d986e7fffffffffffdf8fa297168c <|
  consChunk 288 0x800000000159bcfa14029f688000000001c352273866348b800000000000068a04aab0da <|
  consChunk 288 0x80000000000ceda66de4c19180000000003f4ff965bb689c8000000000950e9147a7be13 <|
  consChunk 288 0x80000000003bd2078f59d8758000000000090382c384f6e9800000000002b951069fa03c <|
  consChunk 288 0x80000000004b01bc5fd874b7800000000044ad39ed86d4c78000000000342250a8c9f3d4 <|
  consChunk 288 0x800000000000cd55d92c9ed18000000000217ec5055ffedb8000000000083917ff5d058e <|
  consChunk 288 0x800000000001db90b933a89880000000000662af05ba772580000000000c0141e4d48579 <|
  consChunk 288 0x8000000000065902d2198a72800000000003245fbbce6d6d80000000000540df6c3cf522 <|
  consChunk 288 0x800000000001cfcf56f2fa758000000000094bd942947580800000000007de6662ae1210 <|
  consChunk 288 0x80000000000057efb11ca65e800000000004ebf1496a87c580000000000d01c321c19988 <|
  0x800000000000af4619502c878000000000057919353659f28000000000000008ff4991b2

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `915` pass. -/
theorem node0915_first : firstCheck 915 node0915 = true := by
  cega

/-- The fields `13` to `24` of the node `915` pass. -/
theorem node0915_second : fieldsCheck 13 12 915 node0915 = true := by
  cega

/-- The stored value of the node `916`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0916 : ℕ :=
  consChunk 288 0x800000000000d2606015c9cc8000000000030cd2a5d5107c7ffffffffffca4432a482eed <|
  consChunk 288 0x8000000000008277dbadf9cb7fffffffffff42b0e976729b7fffffffffff32c1594f787a <|
  consChunk 288 0x7fffffffffff9850aadf324f8000000000002f0aecc28f937fffffffffffa70b74559764 <|
  consChunk 288 0x8000000000001ff3dd46bbb87fffffffffffb69d25fe194c800000000000237407eca7c4 <|
  consChunk 288 0x7fffffffffffd672de4f30f57fffffffffffe4bde835037680000000000009ccc7c7032b <|
  consChunk 288 0x7fffffffffffffb385011c7880000000000024bc35b9f3647ffffffffffff62fa7728005 <|
  consChunk 288 0x8000000000000644b7e541af8000000000000b15f01e66007fffffffffffeea00d0f3b75 <|
  consChunk 288 0x7fffffffffffff04aca197577ffffffffffff84798ecd00f7fffffffffffdf92c3f310d6 <|
  consChunk 288 0x8000000001562807e86795b28000000001be1a19eef2f4ec800000000000063139f6c8dc <|
  consChunk 288 0x80000000000d821bef5ef19280000000003fe0d5e91eabec80000000009454be8116fe67 <|
  consChunk 288 0x80000000003cc15cbd800ef080000000000824743babd48080000000000262f8c10a696b <|
  consChunk 288 0x80000000004c841b98295bc4800000000043c3b3258b3f72800000000032906fedae79e7 <|
  consChunk 288 0x800000000000d2568a91b6b8800000000021d3bfa1869195800000000008e51edd19b843 <|
  consChunk 288 0x800000000001a12107a193a58000000000064c48cf60db6080000000000d215ea1aa92f1 <|
  consChunk 288 0x800000000005c6e2e148575d8000000000031a420ddb68fc800000000005c2eac70cb945 <|
  consChunk 288 0x8000000000020f76635daf59800000000008afc3af3520e18000000000080a609da72e5f <|
  consChunk 288 0x800000000000592a4666c71a800000000004c147d79c248f80000000000c8fbb863936ae <|
  0x800000000000ae8d07f6c9938000000000058348183cda958000000000000009111c5452

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `916` pass. -/
theorem node0916_first : firstCheck 916 node0916 = true := by
  cega

/-- The fields `13` to `24` of the node `916` pass. -/
theorem node0916_second : fieldsCheck 13 12 916 node0916 = true := by
  cega

/-- The stored value of the node `917`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0917 : ℕ :=
  consChunk 288 0x800000000000d4c0635b698e80000000000317e4fcbd06f57ffffffffffc99ec1044ec43 <|
  consChunk 288 0x800000000000838a1ac5f54e7fffffffffff3fd49e9f8cd37fffffffffff300965071ea6 <|
  consChunk 288 0x7fffffffffff9796144667718000000000002f78c5dbfdff7fffffffffffa511ea1a3ef8 <|
  consChunk 288 0x8000000000001faa8edb8e2a7fffffffffffb58bdca5b459800000000000245fbf2fb845 <|
  consChunk 288 0x7fffffffffffd53e443170f27fffffffffffe486f508680680000000000009f0415ca08c <|
  consChunk 288 0x800000000000003f8d75816e80000000000024bebc7344a77ffffffffffff6415fe493df <|
  consChunk 288 0x800000000000065177281aac8000000000000c0b365624557fffffffffffee7d76643656 <|
  consChunk 288 0x7ffffffffffffebc976298147ffffffffffff7bdf2d58f557fffffffffffdfa061526cec <|
  consChunk 288 0x800000000152ed41976ae2968000000001b9673e85236a0e80000000000005d4d9621c9f <|
  consChunk 288 0x80000000000e1e519e366b2d8000000000407c5c202542cd800000000093ba2865f1ffeb <|
  consChunk 288 0x80000000003dbe2b0335414c800000000007571d0a19155480000000000219e5a8364fbe <|
  consChunk 288 0x80000000004e05baeed2fa72800000000042d899d7c6ea588000000000310725fc09fa06 <|
  consChunk 288 0x800000000000d8a303bbb3cf8000000000221c0200a83726800000000009acef3b637a90 <|
  consChunk 288 0x8000000000016d47020afa0180000000000633e301cc0c4680000000000e4e63fe38a619 <|
  consChunk 288 0x8000000000054485200946e480000000000311b6a4f3a0388000000000064b79cf51cc27 <|
  consChunk 288 0x800000000002541ced5d703c80000000000814313171b925800000000008310db9e298d0 <|
  consChunk 288 0x8000000000005a569af2fefd8000000000049b3e3387530180000000000c178b5965b091 <|
  0x800000000000add1b05622498000000000058d1a7efe83cc80000000000000092242cb46

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `917` pass. -/
theorem node0917_first : firstCheck 917 node0917 = true := by
  cega

/-- The fields `13` to `24` of the node `917` pass. -/
theorem node0917_second : fieldsCheck 13 12 917 node0917 = true := by
  cega

/-- The stored value of the node `918`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0918 : ℕ :=
  consChunk 288 0x800000000000d706363cbe5480000000000322622d4962f07ffffffffffc9016436aaf5d <|
  consChunk 288 0x8000000000008484a842a6327fffffffffff3d15113181bb7fffffffffff2d7b86de85d5 <|
  consChunk 288 0x7fffffffffff96ec6a3682a28000000000002fdd2007ce037fffffffffffa3277c542f7d <|
  consChunk 288 0x8000000000001f57cf636e5a7fffffffffffb485afa846e78000000000002544957ca7ef <|
  consChunk 288 0x7fffffffffffd4101f46f4bf7fffffffffffe455ca1b97b18000000000000a142fca3cdf <|
  consChunk 288 0x80000000000000caf0832b6d80000000000024b8c802f9c37ffffffffffff65834131f0f <|
  consChunk 288 0x80000000000006582e86661e8000000000000d02eb10ba597fffffffffffee5f41efb908 <|
  consChunk 288 0x7ffffffffffffe6ec0cf0f4a7ffffffffffff737a1f50eb77fffffffffffdfb899a0bc21 <|
  consChunk 288 0x8000000001500e323323b07b8000000001b53a38cc7b758a8000000000000575416cd836 <|
  consChunk 288 0x80000000000ec26a31e35b8080000000004123a290f9a3178000000000933f68ea8216bd <|
  consChunk 288 0x80000000003ec7d8b637e8a88000000000069b19b2176c64800000000001ddad0d686fd4 <|
  consChunk 288 0x80000000004f85f7c54b5472800000000041ebddb355357780000000002f85f2b2a12a84 <|
  consChunk 288 0x800000000000e04fb3317505800000000022577b96f6d6fc80000000000a91ae2c96bd22 <|
  consChunk 288 0x800000000001403c39c1f3688000000000061a02d4f6c19b80000000000f8779193e0903 <|
  consChunk 288 0x800000000004d2d8af63805d8000000000030ac106771336800000000006d9b48f5db1c3 <|
  consChunk 288 0x8000000000029d076534ce6b80000000000779e11ad0d2ce800000000008527fba30d0ed <|
  consChunk 288 0x8000000000005b73a7d18a6b8000000000047a41bb13c44b80000000000b99910a2f590a <|
  0x800000000000ad19216a8b95800000000005968c263ef006800000000000000932b55f9f

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `918` pass. -/
theorem node0918_first : firstCheck 918 node0918 = true := by
  cega

/-- The fields `13` to `24` of the node `918` pass. -/
theorem node0918_second : fieldsCheck 13 12 918 node0918 = true := by
  cega

/-- The stored value of the node `919`: `54` signed slots of width `96`, written in
chunks of `288` bits. Floating point values; the kernel tests them. -/
def node0919 : ℕ :=
  consChunk 288 0x800000000000d93038207fc58000000000032c402675593e7ffffffffffc86ca0362b8c8 <|
  consChunk 288 0x80000000000085660956dc1e7fffffffffff3a74332ad3747fffffffffff2b1a9dd37213 <|
  consChunk 288 0x7fffffffffff9654965dcf72800000000000303776e6bde37fffffffffffa14d6b68cba7 <|
  consChunk 288 0x8000000000001efb943cf2687fffffffffffb38b5e9821468000000000002621cff42a85 <|
  consChunk 288 0x7fffffffffffd2e927ca10397fffffffffffe42aa08ad6fc8000000000000a3848c4d729 <|
  consChunk 288 0x80000000000001557670d92680000000000024aa2abff2777ffffffffffff6741684fc21 <|
  consChunk 288 0x8000000000000658cfca56df8000000000000dfc74ad4e017fffffffffffee458f9d6a34 <|
  consChunk 288 0x7ffffffffffffe1b4cd8fb147ffffffffffff6b5142a18197fffffffffffdfdb83e103f9 <|
  consChunk 288 0x80000000014d8c07a9da49ba8000000001b1934f517077968000000000000512ce16660a <|
  consChunk 288 0x80000000000f6e95afdb4565800000000041d7b3cc71f742800000000092e50a715daacf <|
  consChunk 288 0x80000000003fddacd39f0bbc800000000005f0068856d290800000000001adf3f09786b5 <|
  consChunk 288 0x800000000051041d938427fd800000000040fd566b37cd5380000000002e0c58d7bf2ae4 <|
  consChunk 288 0x800000000000e970b55c5915800000000022861f78aca74e80000000000b9470b15bf4fd <|
  consChunk 288 0x8000000000011a394309a165800000000005ff391e34fe1a800000000010cbb6ea09bddb <|
  consChunk 288 0x80000000000472ba73c503508000000000030565879a0e978000000000076cbdfb3d31f0 <|
  consChunk 288 0x800000000002e971afeeaaba800000000006e199b37f419e8000000000086edde9953dc9 <|
  consChunk 288 0x8000000000005c806c7c6e578000000000045ea8b077186a80000000000b163c123dbd8a <|
  0x800000000000ac76d1f5ec388000000000059fa1e3682ac4800000000000000942f57936

/-- The fields `0` to `12` and the form `⟨V, V⟩` of the node `919` pass. -/
theorem node0919_first : firstCheck 919 node0919 = true := by
  cega

/-- The fields `13` to `24` of the node `919` pass. -/
theorem node0919_second : fieldsCheck 13 12 919 node0919 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddPairing
