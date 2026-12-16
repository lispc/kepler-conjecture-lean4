# DELIVERY — fanbase-f2-w1（F2 hypermap 对称/记账七件，FanBaseKit @ ScsV39 世界）

基线 = /tmp/FanBaseKit_f1.lean（f0a draft + f1 kit，1152 行 0 sorry）；
入仓窗序 = f0a new-file kit → f1 kit → 本 kit（叠层 modified-file diff）。
全程主仓 tracked 零改动。草案终态 = 1417 行（f1 1152 + 头注 15 + F2 块 250），
全文件直译 **exit 0 零警告**（`probes/compile_final.log` 0 字节），
代码区零 sorry/admit/native_decide（grep 实测，唯一 "sorry" 命中为 f0a 头注
对 LA13 :1555 的描述行）。新 import：无（import 面 = f1 原样 {LocalAuto1,
LocalAuto3, Geom.AzimLemmas, Mathlib}）。

## ① 七件状态表（全部 CLOSED）

| 件名 `_fb` | HOL 锚（YXIONXL2.hl） | P13 孪生（/tmp/LA13_f0b_aff_azn.lean） | exit | axiom 面 |
|---|---|---|---|---|
| `FACE_SYM_0_fb` | :846-880 | :2220 | 0 | `[propext, Classical.choice, Quot.sound]` |
| `FACE_ALL_SYM_0_fb`（族根） | :1056-1090 | :2234 | 0 | 同上 |
| `NODE_MAP_SYM_0_fb` | :1143-1184 | :2260 | 0 | 同上 |
| `IMAGE_NODE_SYM_0_fb` | :1188-1229 | :2275 | 0 | 同上 |
| `EDGE_MAP_SYM_0_fb` | :1242-1281 | :2289 | 0 | 同上 |
| `EDGE_POWER_MAP_SYM_0_fb` | :1285-1300 | :2303 | 0 | 同上 |
| `NODE_POWER_MAP_SYM_0_fb` | :1303-1318 | :2317 | 0 | 同上 |

七件 `#print axioms`（namespace 外全名）实测 = 上表右列 = **标准三，零 sorryAx，
无残留具名债**（`probes/p2_consume.log`；同日志并复验 f0a 七件 + f1 五件签名
逐字未动、`hypFaceFb` def axiom 面 = 标准三）。

陈述槽：七槽照 f1 口径（`ScsV39P13→ScsV39`、`isScsV39P13→isScsV39`、
`BBsV39P13→BBsV39`、`*P13→*_p3` canonical def），face 槽用本车道 canonical def
`hypFaceFb`（ff-轨道集；LA3 无 face def，`hypFaceP13`（LA13 草案 :151）的
ScsV39 世界孪生）。七件结论槽逐字对照 HOL 正本：**未发现 f1 所见那类 P13
转录缺陷**（face 的 IMAGE/∀x 槽位、node/edge_map 取否像槽位、POWER n 槽位
孪生与 HOL 一致）。新 private helper 全 `…Fb` 新名：`eeMemEqFb`/`eeNotMemEqFb`
/`nnMemEqFb`/`nnNotMemEqFb`/`dartNegMemFb`/`dartNegNotFb`（grep 实测无撞名）。

证法（陈述逐槽同 HOL/孪生，证体零新数学，**FAN-free**）：HOL 七件的
`FAN_SYM_0` 输入只经 `ELMS_OF_HYPERMAP_HYP`/`DART_OF_HYP_VV`（hypermap 型
编码的 face/dart 刻画）进入；本编码 face = ff-轨道集（defining）、dart 资格 =
if-判据（defining），刻画步消失，归约为 F1 机械：
- FACE_SYM_0/FACE_ALL_SYM_0 = `ff_POWER_COMMUTATIVE_SYM_0_fb` + 轨道集
  extensionality（迭代次数 n 双向搬运）；
- NODE_MAP/EDGE_MAP = dart 负像桥（F1 ff_FUN 证体内同构造提为私件）+ dart
  点值 + `SYM_AZIM_CYCLE_SYM_0_fb`（仅 nn 有 azim 内容）；
- EDGE_POWER/NODE_POWER = `iterCommFb`（HOL 同款 FUN_COMMUTATIVE 逐点版，
  与 f1 ff_POWER 同形）；IMAGE_NODE = NODE_MAP 逐点 funext + `Set.image_image`。

## ② 签名冻结清单（`#check @Kepler.Text.…` 实测，全文见 `probes/p2_consume.log`）

- `hypFaceFb : V3 → Set V3 → Set (Set V3) → V3 × V3 → Set (V3 × V3)`
- `FACE_SYM_0_fb : ∀ (s : ScsV39) (vv : ℕ → V3) (k : ℕ) (V : Set V3)
  (E : Set (Set V3)) (FF : Set (V3 × V3)) (x : V3 × V3), s.k = k →
  vv '' univ = V → (fun i => {vv i, vv (i + 1)}) '' univ = E →
  (fun i => (vv i, vv (i + 1))) '' univ = FF → isScsV39 s → ¬k ≤ 3 → BBsV39 s vv →
  hypFaceFb 0 ((fun i => -vv i) '' univ) ((fun i => {-vv i, -vv (i + 1)}) '' univ)
    ((fun p => (-p.1, -p.2)) x)
  = (fun p => (-p.1, -p.2)) '' hypFaceFb 0 V E x`
- `FACE_ALL_SYM_0_fb : ∀ (s) (vv) (k) (V) (E) (FF), （同七槽）→
  ∀ x, hypFaceFb 0 NEGV NEGE ((fun p => (-p.1, -p.2)) x)
    = (fun p => (-p.1, -p.2)) '' hypFaceFb 0 V E x`
- `NODE_MAP_SYM_0_fb : ∀ (s) (vv) (k) (V) (E) (FF), （同七槽）→ ∀ x,
  nnOfHyp_p3 0 NEGV NEGE ((fun p => (-p.1, -p.2)) x)
    = (fun p => (-p.1, -p.2)) (nnOfHyp_p3 0 V E x)`
- `IMAGE_NODE_SYM_0_fb : ∀ (s) (vv) (k) (V) (E) (FF), （同七槽）→ ∀ A,
  nnOfHyp_p3 0 NEGV NEGE '' (fun p => (-p.1, -p.2)) '' A
    = (fun p => (-p.1, -p.2)) '' nnOfHyp_p3 0 V E '' A`
- `EDGE_MAP_SYM_0_fb : ∀ (s) (vv) (k) (V) (E) (FF), （同七槽）→ ∀ x,
  eeOfHyp_p3 0 NEGV NEGE ((fun p => (-p.1, -p.2)) x)
    = (fun p => (-p.1, -p.2)) (eeOfHyp_p3 0 V E x)`
- `EDGE_POWER_MAP_SYM_0_fb / NODE_POWER_MAP_SYM_0_fb : ∀ (s) (vv) (k) (V) (E) (FF),
  （同七槽）→ ∀ n x, (map 0 NEGV NEGE)^[n] ((fun p => (-p.1, -p.2)) x)
    = (fun p => (-p.1, -p.2)) ((map 0 V E)^[n] x)`（map = eeOfHyp_p3 / nnOfHyp_p3）

f0a 七件 + f1 五件 `#check` 输出与 f1 DELIVERY ② 逐字一致（基线段零改动，
diff 纯新增：+266 行含 diff 头，内容删除行 = 0）。

## ③ F3 接口建议 + F0-b 依赖裁定记录

**F0-b 裁定 = 跳过（(a)/(b) 均不需要），已固定。** 依据（详见 PLAN.md §0）：
1. 逐件读 HOL 证体：七件的 `FAN_SYM_0` 只喂 `ELMS_OF_HYPERMAP_HYP`/
   `DART_OF_HYP_VV`；canonical def 编码下这两步 defining，依赖消失。
2. 开工实测：主仓 `LocalAuto13.lean` 的 `FAN_SYM_0_p13`（:1388）/
   `OPP_FAN_SYM_0_p13`（:981）**仍是 sorry 体**（f0b kit 未入仓）——选 (a)
   到手的是 sorry 版，既污染 import 面又无可证内容。
3. 前提核实测（`probes/p2_consume.log`）：LA3 `ITER_AZIM_CYCLE_EQ_ITER_SIGMA`
   axiom 面 = `[propext, Classical.choice, Quot.sound]`（无 sorryAx）；
   `IN_E_IMP_IMP_IN_DARTS` 零 axiom、`EE_OF_HYP_PERMUTES_DARTS` 标准三、
   `IN_ORBIT_MAP_IMP_F_Y`/`V_IN_DARTS_IFF_SWICH_SO_DO` = `[propext, Quot.sound]`。
   本路线实际未消费 ITER_AZIM…（零 sigmaFan 内容），如实记录。

**F3 建议（FACE_DUAL → LOCAL_FAN_DUAL → CONVEX_LOCAL_FAN）**：
- face 侧直接用 `hypFaceFb` + `FACE_ALL_SYM_0_fb` + `FF_OF_HYP_ITER_VV_fb`：
  HOL `FACE_DUAL`（:1505，`IMAGE (fun i => (vv (i+1), vv i)) univ = face … x`，
  `x ∈ FF`）在 `hypFaceFb` 语言下由 backward-dart 轨道闭式逐点收口，无需
  LA3 的 `FIRST_AAUHTVE`/`HYP_LEMMA`/`ELMS_OF_HYPERMAP_HYP`（LA3:1286/:1296/
  :1305，三处 FAN 门 sorry——scout 风险点；**本车道路线已绕开，建议 F3 继续
  绕开**，这三件不值得先行补）。`hypFaceFb` 与 LA3 `HYP_p3` 组元读法相容
  （`H.faceMap = ffOfHyp_p3`，orbit_map ≡ 轨道集）。
- 对偶 FAN 性：消费 `OPP_FAN_SYM_0_p13` 时注意其冻结陈述是重指标像形
  （`k - (i % k + 1)`，主仓 LA13:981；f0b 草案同形），需配 f0b 的
  `OPP_IMAGE_V/E_EQ_NEG_p13` 桥到本文件的平取负像形；若 f0b kit 先入仓则
  LA13 公开名可 import，无环。
- 提名候选（编排者定夺）：`hypFaceFb` 本车道已落 public；F2 私件中
  `dartNegMemFb`/`dartNegNotFb` 若 F3/S 链要复用，提公零改名成本。

## ④ kit 路径 + 校验 + 闸命令 + commit 草案

- kit：`~/c17_backup/lane_snapshots/fanbase-f2-w1/kit-f2-fanbase.diff`
  （规范化 `--- a/lean/Kepler/Text/FanBaseKit.lean` / `+++ b/…`，2 hunk，
  纯新增 +266/内容删除 0，仅此一文件；基线 = f1 内容）。
  - 刮擦目录 /tmp/f2apply `git apply --check` **PASS** 实测；`git apply` 后与
    `drafts/FanBaseKit.lean` `cmp` **IDENTICAL**（roundtrip 实测）。
  - 编排次序：f0a → f1 → 本 kit；若 f0a/f1 未先行入仓，本 kit 单独 apply 失败
    （modified-file diff），与 f1 情形相同。
- 闸命令（编排者入仓后，七件逐一或抽根）：
  ```
  cd lean && bash scripts/auto_gate.sh Kepler/Text/FanBaseKit.lean FACE_ALL_SYM_0_fb
  cd lean && bash scripts/auto_gate.sh Kepler/Text/FanBaseKit.lean NODE_MAP_SYM_0_fb
  cd lean && bash scripts/auto_gate.sh Kepler/Text/FanBaseKit.lean EDGE_MAP_SYM_0_fb
  ```
  （本 kit 纯新增无删除行，f1 所记 rule 5 删除行审计情形对新增段不触发；
  axiom 证据 = `probes/p2_consume.log`。）
- commit message 草案：
  ```
  Kepler.Text.FanBaseKit: F2 hypermap symmetry/accounting seven (ScsV39 world)

  Lane fanbase-f2-w1, stacked on F0-a + F1. Ports the seven hypermap
  symmetry/accounting pieces of the YXIONXL2.hl fan-base block onto the
  LA1 ScsV39 record: FACE_SYM_0 (:846), FACE_ALL_SYM_0 (:1056),
  NODE_MAP_SYM_0 (:1143), IMAGE_NODE_SYM_0 (:1188), EDGE_MAP_SYM_0
  (:1242), EDGE_POWER_MAP_SYM_0 (:1285), NODE_POWER_MAP_SYM_0 (:1303),
  with a new canonical face def hypFaceFb (ff-orbit set; ScsV39 twin of
  the LA13-draft hypFaceP13). Route: the HOL FAN_SYM_0 input reaches
  these proofs only through ELMS_OF_HYPERMAP_HYP / DART_OF_HYP_VV, both
  definitional under the LA3 canonical if-form defs, so all seven reduce
  to the F1 machinery (ff_POWER_COMMUTATIVE orbit transport, dart
  negation bridges dartNegMemFb/dartNegNotFb factored from ff_FUN,
  SYM_AZIM_CYCLE_SYM_0_fb, iterCommFb) plus Set.image_image; no
  LocalAuto13 import and no fanNegCoreP13 re-carving needed (F0-b
  ruling: skipped, FAN-free). All seven print axioms
  [propext, Classical.choice, Quot.sound]; full-file compile exit 0,
  zero warnings, pure-addition diff. Discharges the F2 row of the
  fanbase DAG; enables F3 (FACE_DUAL -> LOCAL_FAN_DUAL -> CONVEX_LOCAL_FAN).
  ```

## ⑤ 纪律披露

- 主仓 `git status --short` 原文（收工实测）：
  ```
  ?? lean/Kepler/A2QITNPEAGlue.lean
  ```
  唯一允许 untracked，未删未动；tracked 零改动；无 worktree/symlink 入仓。
  本车道产物全部在快照 `drafts/`（源文件）、`probes/`（日志 + 命令原文）、
  `kit-f2-fanbase.diff`、`PLAN.md`、`DELIVERY.md`；刮擦目录 /tmp/f2w1、/tmp/f2apply。
- 零 lake 子命令；未触 `lean/.lake/`、构建锁 `/tmp/kepler_build_lock.dir`、
  driver 85775/85789、watch 85776。lean 进程共 3 次（r1、终态全文、consume
  探针），单进程串行 `nice -n 19`。
- 探针命令原文：`probes/PROBE_COMMANDS.txt`；日志：`probes/compile_r1.log`
  （1 处 beta-归约 rw 失配，r2 修复）、`probes/compile_final.log`（0 字节）、
  `probes/p2_consume.log`（20 条 `#check` + 14 条 `#print axioms`，exit 0）。
- 诚实口径：七件陈述逐槽对齐 HOL 正本与 P13 孪生（无转录缺陷，已注明）；
  「FAN-free」裁定为证体级事实而非口径放宽——axiom 面标准三为实测。新增
  public 名仅 `hypFaceFb`（canonical def，属陈述面非 helper，与 f0a/f1
  「定理 public + helper private」口径一致；若需私有化为一单词改动，F3 消费面
  需同步评估）。草稿零 sorry/admit/native_decide；证体零新数学。
- 工具调用数 / 墙钟：本车道约 36 次工具调用、墙钟 ≈ 0.6h（均在 ≤120 次 /
  ≤2.5h 上限内）。
- token：见编排者计量。
