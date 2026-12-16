# DELIVERY — sc6i1close-w1：SCS_6I1 链三件收口

车道：sc6i1close-w1（L1）｜日期：2026-11-13｜基线 HEAD `65b64256`（tracked 零改动）
交付时 HEAD 已前进到 `018d609c`（docs-only：pq 续1046；`LocalConcl.lean` 与基线
逐字节相同，sha256 `4f684bbe…` 不变，patch 仍 apply --check PASS）。
前代：`sc6i1prove-w1`（BLOCKED，唯一阻塞 = JLXFDMJ 三形态 sorryAx）
新资产：`Kepler.Text.JLXFDMJ_ge4_p27`（LA27:3042，`c8172dd0` 落库，标准三）

## 判词：**DONE**（三件真证，零 sorryAx，陈述零改动）

| 件 | 位置（新文件） | `#print axioms` |
|---|---|---|
| `SCS_6M1_IMP_SCS_6T1` | LocalConcl:5233 | `[propext, Classical.choice, Quot.sound]` |
| `SCS_6I1_IMP_SCS_6T1` | LocalConcl:5301 | `[propext, Classical.choice, Quot.sound]` |
| `SCS_6I1_BERAK_BY_CSTAB` | LocalConcl:5314 | `[propext, Classical.choice, Quot.sound]` |

**删除面 = 恰好 3 条 `sorry`**（旧行 :5225 / :5237 / :5253 的 body），无其它删除；
文件 `sorry` 行数 93 → 90（`rg -c '\bsorry\b'` 口径）。零新增
`axiom`/`sorry`/`admit`/`native_decide`（diff 逐行核过）。陈述一字未改。

## patch

```
 lean/Kepler/Text/LocalConcl.lean |  113 ++++++++++++++++++++++++++++++++++----
 1 file changed, 102 insertions(+), 11 deletions(-)
```

`patch.diff` 相对 `65b64256`，`git apply --check` PASS；在干净副本上应用后与编译源
sha256 逐字节一致（`5bb2ea03…`）。无 import 变化。

## 证明路线（HOL hexagons.hl:1740-1888 逐段，前代预案 A 落地）

### `SCS_6M1_IMP_SCS_6T1`（HOL :1740-1810）
1. `MMS_IMP_BBS_p28`：`v ∈ MMs 6M1 → BBs 6M1`。
2. `RRCWNSJ_p26 hmn scs6M1 …`（`SCS_6M1_IS_SCS/BASIC`、`h0_LT_B_SCS_6M1`、
   `B_LE_CSTAB_6M1`）→ `scsGeneric v`。
3. `JCYFMRP_p27`（+`CARD_SCS_M_6M1`、边 a=2）→ 种子边 `i0`：`dist(v i0)(v i0+1)=2`。
4. `JLXFDMJ_ge4_p27`（`3 < 6` 由 `K_SCS_6M1`；`scsM 6M1 = ∅` ⇒ mod 前提由
   `SCS_M_6M1` 自动）→ `∀ j, dist (v j) (v j+1) = 2`。
5. 手写 `BBsV39 scs6T1 v`：`BBs` 四槽中 range/periodic/CLF 直传；上界按 `csAdj`
   三槽 case（同点 → `BB_VV_FUN_EQ_p26` 把 dist 归零；邻点 → 上一步 `hall`；
   远点 → 6M1 同值 6）。这是 6T1 的 `b` 边槽 = 2 的全部内容。
6. `MXQTIED_concl scs6M1 scs6T1`（`scsM` 双方 = ∅、`k`/`d` 同、a 表同、
   `b' ≤ b` 由 `csAdj_le_p20` + `2 ≤ 2h0`）→ `v ∈ MMs 6T1`。

### `SCS_6I1_IMP_SCS_6T1`（HOL :1812-1827）
`PEDSLGV2_concl`（严格 `cstab < dist` → 非严格，`le_of_lt`）把 `MMs 6I1` 提升到
`MMs 6M1`，再套上件。

### `SCS_6I1_BERAK_BY_CSTAB`（HOL :1831-1888）
- 右集 `isScs` 半：`SCS_6T1_IS_SCS` + `STAB_IS_SCS_p17`（`3<6` 由 `K_SCS_6I1`；
  diag 的 `a ≤ cstab` 由 `h0_LT_B_SCS_6I1.2`）。
- 非空半：`by_cases MMs 6I1 = ∅`；否则取 `v`，`by_cases` 全局严格 diag 界：
  是 → 见证 `scs6T1` + `SCS_6I1_IMP_SCS_6T1`；否 → `push_neg` 取 diag 对
  `dist ≤ cstab`，见证 `scsStabDiagV39 scs6I1 i j` + `PEDSLGV1_concl`。

## 验证（全量，岛协议）

- 编命令：`nice -n 19 env LEAN_PATH="$LP" lean --root=/tmp/sc6i1close-w1/src \
  -o /tmp/sc6i1close-w1/out/Kepler/Text/LocalConcl.olean \
  /tmp/sc6i1close-w1/src/Kepler/Text/LocalConcl.lean`（`LP = lake env printenv LEAN_PATH`）。
- **RC=0，error 计数 0**；63.41 s real，峰值 RSS 6.79 GB（单 lean，guard 通过）。
- 新增 warning 仅 1 条：`push_neg` deprecated（LocalConcl:5345，非错误）。
- `#print axioms` 原始输出见 `Evidence.md`；同时复验：
  - 下游 `OEHDBEN_PRIME` / `OEHDBEN` / `OEHDBEN_discharged` **已翻净为
    `[propext, Classical.choice, Quot.sound]`**（前代判词预期兑现）。
  - 一层 6 绿不回归：`SCS_6T1_IS_SCS`、`SCS_6I1_IS_SCS`、`SCS_6I1_BASIC`、
    `K_SCS_6I1`、`STAB_IS_SCS_p17`、`PEDSLGV1`（另 `PEDSLGV2`、
    `SET_EQ_DIAG_STAB_6I1`）均标准三。
- `JEJTVGB_p16` / `nonlinear_imp_lp_main_estimate_p16` **仍含 sorryAx**，但已归因：
  其 22 条 `*_concl` 箭头中 `OTMTOTJ1-4_concl`、`HIJQAHA_concl`、`CNICGSF4`…
  仍 sorry（实测 `OTMTOTJ1-4/HIJQAHA/CNICGSF1/FYSSVEV` 全含 sorryAx；
  `BKOSSGE_p16`、`AQICLXA`、`FZIOTEF`、`STAB_6I1_SCS` 标准三）。
  ⇒ 本链不再是 JEJTVGB 的阻塞；剩余债在其它箭头（LA1 注册表件），不在本波删除面。

## 交付物

- `patch.diff`（相对 `65b64256`，8 文件行外零触碰）
- `DELIVERY.md`（本文件）、`Evidence.md`（原始输出）、`logs/`
  （probe1-4 源码+输出、全量编译日志、`/usr/bin/time -l` 资源行）
- `b/LocalConcl.lean`（基线副本，sha256 `4f684bbe…`）、`b/LocalConcl.lean.new`
  （交付版，sha256 `5bb2ea03…`）、`STATUS.md`

## 纪律核对

- 只在 `/tmp/sc6i1close-w1/` 工作；主仓 tracked 零改动；未 commit/push。
- 单 lean 进程；每轮编译前 `source orch_guard.sh` + `GUARD_LEAN_MAX=2/20GB`；
  未杀他人进程；未跑 `lake build`/`auto_gate.sh`/地图仪器。
- 检索全部 `~/.kimi-code/bin/rg`。
- 无 SF/DEF-FIX 需求（陈述零改动）。
