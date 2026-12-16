# DELIVERY — fanbase-f0b-w1（F0-b fan 运输两件）

基线：任务书 HEAD `a3575c98`，开工实测同 HEAD，全程 HEAD 未动（本车道零 tracked
改动）。车道政策：无停步触发（核心件第 5 次探针即闭合）；未到 80 调用/1.5h 上限，
主动收口。

## ① 完成度：两件全闭

| 件 | Lean 位 | HOL 正本 | 状态 |
|---|---|---|---|
| `FAN_SYM_0_p13` | LocalAuto13.lean（草案 :1503） | YXIONXL2.hl:336-380 | **CLOSED**，`:= fanNegCoreP13 vv hf` |
| `OPP_FAN_SYM_0_p13` | 草案 :1095 | YXIONXL2.hl:578-597 | **CLOSED**，2 条 OPP_IMAGE 重写 + 同核 |

- 施工：私有块 117 行整体插在 §3 头（`insertUnionP13`、`affGeNegPtP13`、
  `affGeNegP13`、`affGeNeg2P13`、`fanNegCoreP13` 全 private `_p13` 新名，无撞名
  grep 实测）。FAN 六合取逐条推前：⋃₀/Graph/fan1/fan2/fan6 五条直接复用 §1 已证
  `*_SYM_0_p13` 机械；fan7 经私有 `aff_ge` 取反传输（Affsign 权重重指标
  w↦f(−w)，`Finset.sum_image`（本版为 `Set.InjOn g s` 形）+ `Set.finite_image_iff`
  + `Set.Finite.toFinset_image`）。OPP_FAN 用 §2 `OPP_IMAGE_V_EQ_NEG_p13`/
  `OPP_IMAGE_E_EQ_NEG_p13` 把 `k-(i%k+1)` 重指标像改写成取反像后归约同核。
- 草案全文件直译 exit 0（`probes/compile_full.log`）；sorry 警告 38 = HEAD 40 − 2；
  非 sorry 警告仅 2 条且与 HEAD 编译同位（:969 mem_diff 弃用、:1069→:1186 simpa
  linter，`/tmp/head_la13.lean` 基线对照实测），非本 kit 引入。
- 陈述行逐字冻结（kit 删除行审计 = 2 处 docstring pending→DISCHARGED 标注 + 2 处
  `sorry` 体 + 1 行 `:= by` 尾缀改词项式证明；命题文本零改动）。
- 两件本车道证明体零 sorry/admit/native_decide。

## ② `#print axioms` 实测（草案 + namespace 外全名打印，probes/p4_axioms.log）

```
'Kepler.Text.OPP_FAN_SYM_0_p13' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.FAN_SYM_0_p13' depends on axioms: [propext, choice, Quot.sound]
```

`choice` 为本显示环境（文件级 `open Classical`）对 `Classical.choice` 的缩写显示：
同文件对照打印两件 §1 已证件（probes/p5_ref.log）
`IMAGE_V_SYM_0_p13`/`GRAPH_SYM_0_p13` 输出同为 `[propext, choice, Quot.sound]`，
而无 open 的 p0 探针打印同一件为 `[propext, Classical.choice, Quot.sound]`。
**结论：两件 axiom 面 = 标准三，无 sorryAx，无残留具名债。**

## ③ 剩余 / 下一车道输入

- 本车道两件无剩余。族内剩余（非本车道债）：F1 五件、F2 七件、F3 巨证层、S 链。
- **下车道微件建议（5 分钟级）**：本 kit 的私有 `affGeNegP13` 已给出
  `AFF_GE_VEC0_SYM_0` 的全部内容，LA13 §4 现挂 sorry 的四件 aff 孪生
  （`AFF_GE_COMMUTATIVE_SYM_0_p13`/`AFF_GE_VEC0_SYM_0_p13`/`AFF_LT_COMMUTATIVE_SYM_0_p13`/
  `AFF_LT_VEC0_SYM_0_p13`，草案 :1515/:1521/:1527/:1533）各可 1-3 行收口
  （AFF_LT 系需把 sign 谓词换 `(< 0)` 的同构复制，仿 affGeNegPtP13 写 8 行点式
  再套同一 set 形骨架）。本车道按范围纪律未动。
- **F1 五件接口**（IVS_AZIM_CYCLE/SYM_AZIM_CYCLE/FF_OF_HYP_ITER/ff_FUN/ff_POWER）：
  根输入 = EE_EXPAND（F0-a `FanBaseKit.EE_EXPAND_BB_VV_fb`，ScsV39 世界）+
  LA13 §3/§4 已证件；F1 不消费本车道两件（scout DAG：F1 FAN-free），但
  `insertUnionP13`（insert↔∪）与 affGe 取反三件可作 LA13 内 private 复用起点；
  二元 azimCycle 微件仍需 F1 自证（fprime `azimCycle2_p35` 同内容）。
- **F2/F3**：`FACE_DUAL`→`LOCAL_FAN_DUAL`→`CONVEX_LOCAL_FAN` 消费
  `OPP_FAN_SYM_0_p13` 的冻结陈述即可（对偶 local fan 的「FAN 性」一步现成），
  无需接触本 kit 私有名；LA13 外车道拿不到 private 件，若需 aff_ge 传输请
  微件车道先把上述四件 aff 孪生收口（它们是公开名）。

## ④ kit 路径 + 校验 + 闸命令 + commit 草案

- kit：`~/c17_backup/lane_snapshots/fanbase-f0b-w1/kit-f0b-fansym.diff`
  （仅 `lean/Kepler/Text/LocalAuto13.lean`；`--- a/` `+++ b/` 规范头；+127/−8）。
- 主仓根 `git apply --check` **PASS**（实测）；`/tmp/f0bkit` 内 apply 后与终态
  `cmp` **IDENTICAL**（实测）。
- 闸命令（编排者入仓后，两道）：
  ```
  cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto13.lean FAN_SYM_0_p13
  cd lean && bash scripts/auto_gate.sh Kepler/Text/LocalAuto13.lean OPP_FAN_SYM_0_p13
  ```
- commit message 草案：
  ```
  Kepler.Text.LocalAuto13: F0-b fan transport two (FAN_SYM_0/OPP_FAN_SYM_0)

  Closes the two FAN-transport items of the YXIONXL2 port (lane
  fanbase-f0b-w1). FAN_SYM_0_p13 (src:336) is proved conjunct-by-conjunct
  via a private core fanNegCoreP13: unions/graph/fan1/fan2/fan6 reuse the
  Section 1 *_SYM_0_p13 machinery, and the fan7 intersection conjunct goes
  through a private aff_ge-negation transport (affGeNegPtP13 /
  affGeNegP13 / affGeNeg2P13; Affsign weight re-indexing w -> f (-w) via
  Finset.sum_image / Set.finite_image_iff / Set.Finite.toFinset_image).
  OPP_FAN_SYM_0_p13 (src:578) rewrites the k - (i % k + 1) re-indexed
  images with OPP_IMAGE_V_EQ_NEG_p13 / OPP_IMAGE_E_EQ_NEG_p13 and reduces
  to the same core. LA13 tactic-sorries 40 -> 38. Both pieces:
  #print axioms = [propext, Classical.choice, Quot.sound] (probes/p4 +
  p5 reference comparison). Statements verbatim; new helpers all private
  _p13 names; no new imports; the four pending aff_* twins are untouched
  and now follow in a few lines each.
  ```

## ⑤ 纪律

- 主仓 `git status --short` 原文（收工实测）：
  ```
  ?? lean/Kepler/A2QITNPEAGlue.lean
  ```
  唯一允许 untracked，未删未动。注：开工时另有 ` M docs/statement-fix-proposals.md`
  与两个 docs untracked patch（他车道遗留），会话中途由外部操作消失（本车道全程
  仅写快照目录，与 docs 无任何交互）。tracked 文件零改动；无 worktree/symlink 入仓。
- 零 lake 子命令；未触 `lean/.lake/`、构建锁 `/tmp/kepler_build_lock.dir`、
  driver 85775/85789、watch 85776。lean 进程全程单进程串行、`nice -n 19`，共 7 次
  （p0 依赖 axiom 面、p1 核心 ×5 迭代、草案全文件、HEAD 基线对照、p4 目标 axiom、
  p5 参考对照）。
- 探针命令原文：`probes/PROBE_COMMANDS.txt`；日志：`probes/p0_deps_axioms.log`、
  `probes/compile_full.log`、`probes/p4_axioms.log`、`probes/p5_ref.log`。
- 诚实口径：FAN_SYM_0 证体走「六合取逐条 + 私有 aff_ge 传输」直译路线，与 HOL
  `prove_by_refinement` 的 helper 分解同构（HOL 的 `IN_SYM_0`/`SUBSET_SYM_0` 等即
  §1 已证件，逐条对应）；`AFF_GE_VEC0_SYM_0` 内容以 private 名自证而未填其公开
  sorry 孪生（范围纪律）。两件 axiom 面实测标准三（显示缩写已用参考件对照排除）。
- 工具调用 ≈35（上限 80）；墙钟 ≈1h15m（上限 1.5h）；token：见编排者计量。
