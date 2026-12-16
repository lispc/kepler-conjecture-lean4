# DELIVERY — la33keys-w1（LA33 两件：`SCS_4I1_IMP_SCS_4I2_p33` + `SCS_4I2_IMP_SCS_4T1_p33`）

- 车道：`la33keys-w1`（L2）；工单基线 `65b64256`；实测主仓 HEAD 已前进到 `018d609c`
  （docs-only：`git diff 65b64256 018d609c -- lean/` = 空），patch 以 `65b64256` 为基准。
- 起点 `lean/Kepler/Text/LocalAuto33.lean` sha256 =
  `aca39b34b2be052aa90e01b7a86f8d5c119918ae9fd456b321b89f1d028e9368`
- 主仓 tracked 零改动（车道全程只读主仓；编译产物全在 `/tmp/la33keys-w1/`）。
- 零新增 `axiom` / `sorry` / `admit` / `native_decide`；两件陈述逐字冻结
  （Python 逐字比对 HEAD vs Final：`SIGNATURE-FROZEN: True` ×2）。

## 0. 判词

**两件全部真证。** `patch.diff`（单文件 `lean/Kepler/Text/LocalAuto33.lean`，
**+114/−9**，`git apply --check` RC=0）：

| 件 | HOL | 证法一句话 | axioms |
|----|-----|-----------|--------|
| `SCS_4I2_IMP_SCS_4T1_p33` | ARDBZYE.hl:1357 | `SCS_4I2_GENERIC` → `JCYFMRP_V3` 钉边 → `JLXFDMJ_ge4`（全边 =2）→ `BBsV39 scs4T1 v` 重建 → `XWNHLMD_MM` | 标准三 |
| `SCS_4I1_IMP_SCS_4I2_p33` | ARDBZYE.hl:2575 | `BBsV39 scs4I2 v` 重建（b 行共享；对角 a 行 `2*h0`→`3` 由开对角前提补）→ `XWNHLMD_MM`（d 0.206≤0.467） | 标准三 |

**附带收益（实测）**：`ARDBZYE_p33`（该簇总装）的 axioms 由
`[propext, sorryAx, Classical.choice, Quot.sound]` 变为
**`[propext, Classical.choice, Quot.sound]`** —— LA33 本文件 sorry-decl **2 → 0**。

## 1. 路线（HOL 原证同构；AGENTS §8 考古见 `reference/flyspeck/text_formalization/local/ARDBZYE.hl`）

原版 `SCS_4I2_IMP_SCS_4T1`（ARDBZYE.hl:1357-1437）五段：
`RRCWNSJ`（→ generic）、`JCYFMRP_V3`（→ 存在一条 dist=2 的钉边 `i`）、
`JLXFDMJ`（从 `i` 传播到**所有**边 =2）、`XWNHLMD_MM`（`BBs s' v` + `MMs s v` ⇒
`MMs s' ≠ ∅`），中间夹一段 `scs_4T1` 的 `BBs` 重写（`SUC i' MOD 4` 三分类 +
`scs_diag` 第四类 + `CHANGE_W_IN_BBS_MOD_IS_SCS` 换索引）。

Lean 侧落法：
- 树内已有对应件（全标准三，`probe_kit` 实测）：`SCS_4I2_GENERIC_p33`（← `GSXRFWM`）、
  `JCYFMRP_V3_p29`（`5a1306fe` 系）、`JLXFDMJ_ge4_p27`（`c8172dd0`，`JLXFDMJ` + `3<s.k`）、
  `XWNHLMD_MM_p33`（← `XWNHLMD_MM_p26`）、`CHANGE_W_IN_BBS_MOD_IS_SCS_p28`、
  `h0_LT_B_SCS_4I2_p33`（对角 `4*h0<b` 且 `a≤cstab`）、`A_LT_B_4I2_p33`、
  `CARD/SCS_M_4I2_p33`、`a/b_edge/diag_4I{1,2}_p33`、`K/IS_SCS/BASIC_4{I1,I2,T1}_p33`。
- `3 < scs4I2.k` 由 `K_SCS_4I2_p33` + `norm_num` 供给（`JLXFDMJ` 孪生形的 `k=3` 残面
  与 LA33 rows 9/10 无关，未触碰）。
- `BBsV39 scs4T1 v` 的 b 行（`csAdj 4 2 6`）分三类：同余类 → `b=0`，用
  `CHANGE_W_IN_BBS_MOD_IS_SCS` 把 `v i = v j` 搬进来收 `dist_self`；相邻类 → `b=2`，
  用相邻边等值（`i+1`/`j+1` 两个方向各一次换索引）+ `dist_comm`；其余 → `b=6`，
  直接搬 4I2 的 b 界（同格 `csAdj` 远格常数 6）。
- `SCS_4I1_IMP_SCS_4I2` 里 4I1/4I2 的 b 行**恒等**（都是 `csAdj 4 (2*h0) 6`），
  唯一缺口是对角 a 行 `2*h0` vs `3`：由 `hdiag`（`cstab = 3.01`）补；a 行同格/相邻格
  两分支分别由 4I1 的 a 界（`0`/`2`）直接给出。`d` 差（`d_tame 4 = 0.206 ≤ 0.467`）
  由 `XWNHLMD_MM` 的 `≤` 槽吸收。

## 2. 验证（全部本车道亲跑，原始输出见 `Evidence.md` / `logs/work_full1.log`）

- 编译：`LEAN_PATH=$(cd lean && lake env printenv LEAN_PATH) nice -n 19 lean
  --root=/tmp/la33keys-w1 /tmp/la33keys-w1/Work.lean`（WIP 全文，== 打补丁后的
  LocalAuto33.lean + 末尾 3 行 `#print axioms` 审计）
  → **RC=0，`error:` 0，`declaration uses 'sorry'` 0**（基线 2）。
  警告只有既有 linter 提示（`unusedSimpArgs`/`unreachableTactic`/`push_neg` 弃用），
  **新增证明行区间零警告**。
- 两件 axioms：`[propext, Classical.choice, Quot.sound]`（零 `sorryAx`）。
- `ARDBZYE_p33`：`[propext, Classical.choice, Quot.sound]`（前：含 `sorryAx`）。
- 一层 kit 不回归：`probe_kit.lean` 对 33 个被消费件逐个 `#print axioms`，
  全部标准三（含 `XWNHLMD_MM_p33`、`JCYFMRP_V3_p29`、`JLXFDMJ_ge4_p27`、
  `TFITSKC_p27`、`GSXRFWM(1)_p33`、`MMs_imp_BBs_p33`、
  `CHANGE_W_IN_BBS_MOD_IS_SCS_p28`、`h0_LT_B_4I{1,2}`、`A_LT_B_4I{1,2}`、
  `CARD/SCS_M_4I{1,2}`、`a/b_edge/diag_4I{1,2}`、`K/IS_SCS/BASIC_4{I1,I2,T1}`、
  `two_h0_le_cstab_p20`/`four_h0_lt_six_p20`/`two_lt_two_h0_p20`）。

## 3. 删除面（恰好 = 被真证的件）

`patch.diff` 的 9 个删除行：
- `MMsV39 scs4T1 ≠ ∅ := sorry`（`SCS_4I2_IMP_SCS_4T1_p33`，1 行）
- `MMsV39 scs4I2 ≠ ∅ := sorry`（`SCS_4I1_IMP_SCS_4I2_p33`，1 行）
- 两件的 2 行 NEEDS 文档行 + 4 行 `-- DISCHARGES: NEEDS …` 注记
  （全部替换为 `DISCHARGED 2026-11-13` 注记 + 证明）

**无陈述改动、无定义改动、无其它声明改动**（`git apply --stat` = 1 file, +114/−9）。

## 4. 产物清单（`~/c17_backup/lane_snapshots/la33keys-w1/`）

- `patch.diff` — 相对 `65b64256`，`git apply --check` RC=0
- `b/LocalAuto33.lean` — 起点副本（未改动）
- `b/LocalAuto33_final.lean` — 打补丁后全文（= patch 的 b 侧）
- `b/LocalAuto33_Work_with_probe.lean` — 实编文件（final + 末尾 axioms 审计行）
- `b/STATUS.md` — 起点/接续记录
- `probe_kit.lean` / `probe_proof.lean` — kit 审计探针 / 两件独立探针（均 RC=0 标准三）
- `logs/work_full1.log` — 全文编译原始日志（RC=0 / error 0 / sorry-decl 0 / 3 条 axioms）
- `DELIVERY.md` / `Evidence.md`

## 5. 交接备注（编排者）

- 落库后预期：LA33 该文件 SORRIED 2 → 0；锥内 Text 侧 sorry 再 −2（按 §6 口径报分解）。
- 建议闸：`git apply --check` → 应用 → `git add`（修改既有文件，无需 `-N`）→
  `bash scripts/auto_gate.sh Kepler/Text/LocalAuto33.lean SCS_4I2_IMP_SCS_4T1_p33`
  （roots 全量步按 §4 禁用口径；只认模块 build 步）→ 编排者亲跑
  `#print axioms Kepler.Text.SCS_4I2_IMP_SCS_4T1_p33` /
  `…#SCS_4I1_IMP_SCS_4I2_p33` / `…#ARDBZYE_p33`，三条均应标准三。
- 本件未新增 import（`JLXFDMJ_ge4_p27` 经既有 `import Kepler.Text.LocalAuto27` 已在闭包内），
  SCC 面零变化。
