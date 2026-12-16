# DELIVERY — lane `tfitskc-recheck`（V2/V3 sorryAx 复核：根因定位 + 受控复现）

- 日期: 2026-11-13
- 车道: `tfitskc-recheck`（工作区 `/tmp/tfitskc-recheck/`；主仓 tracked 与主仓 .lake 零写入）
- 背景: patch-1（TFITSKC_p27）已落库 `2dd2f699`；patch-2/3 已 apply 进工作树（与车道
  `tfitskc-w1` 交付的 m3 文件**逐字节一致**，已核）。编排者直编 LA29 后探针读数
  V2/V3 = 带 sorryAx，与车道交付的"标准三"矛盾，派本车道 bisect。

## 0. 结论（一句话）

**patch-2/3 源码无缺陷，无需新 patch**：V2/V3 的 sorryAx 是 **Lean 4.32 olean 每模块
预计算公理缓存（`exportedAxiomsExt`）+ 10:38 闸批内构建序竞态**的产物——编排者的
LA29 直编（10:38:07）读到的 LA27.olean 里 `TFITSKC_p27` 还是 sorry 骨架（其存储条目
= 含 sorryAx），LA29 序列化时把这条旧条目**永久烘焙**进 V2/V3 的存储条目；同分钟
LA27.olean 随后重建为真证版（探 TFITSKC 干净），但 LA29 的存储条目不会自动刷新。
**受控实验复现**（旧 LA27 + 同源码 LA29 → 编译 0 error → V2/V3 恰好
`[propext, sorryAx, Classical.choice, Quot.sound]`，与编排者读数逐字一致）。
**修复 = 用当前（干净）LA27.olean 重编 LA29.olean**，已在岛内核验：V2/V3 回标准三。

## 1. 证据链（每环有日志）

1. **同源码**：工作树 LA29 == 车道 m3，逐字节同（diff 空）。
2. **pool LA29.olean 带债、岛编 LA29.olean 干净**（同探针、同上游）：
   - pool olean 探针：`[propext, sorryAx, Classical.choice, Quot.sound]`（probe_v2v3_poololeans.log）
   - 岛编 olean 探针：标准三（probe_v2v3_recheck.log）
3. **词层级 diff 排除**：`#print V2` 两个 olean 的输出 **TERMS_IDENTICAL**；
   `open private` 探 jv23 私件 `jcyfmrp_v2_not_mem_p29` 两个 olean 均标准三
   （probe_priv_pool.log / probe_priv_mine.log）——编排者怀疑①排除；
   omega 辅助 `_proof_1_1` 在 pool olean 里也标准三（probe_proofaux_pool.log）。
4. **机制定位**：Lean 4.32 `Lean/Util/CollectAxioms.lean`——oleans 在序列化时
   对模块内每个导出声明预计算公理集（"computed once by beforeExportFn when the
   olean is serialized… axiom collection never crosses module boundaries"）；
   探 `#print axioms` 对导入常量直接读存储条目，不重算。
5. **受控复现**：`git show 7a08f96f:...LocalAuto27.lean`（TFITSKC_p27 = sorry 骨架）
   岛编成 old-LA27.olean → 装岛 → 同源码 LA29 编译 RC=0 / 0 error → 探针
   V2/V3 = 带 sorryAx（compile_la29_against_oldla27.log；证物 olean 存
   work/LocalAuto29.against-old-LA27.sorryAx.olean）。
6. **修复核验**：岛 LA27 接回 pool（10:38 真证版）→ 重编 LA29（同源码）→ 探针
   V2/V3 = 标准三（compile_la29_clean_rebuild.log；干净 olean 存
   work/LocalAuto29.clean-rebuild.olean，可供回灌）。

时间线旁证：LA27.olean 与 LA29.olean mtime 同为 10:38:07；LA1.olean 10:44、
LA22.olean 10:43、LA38.olean 10:41 均为其它车道在闸批**前后**的并发重建——10:38 时刻
池面处于变动中，LA29 直编（非 lake 依赖序）撞上旧 LA27 完全可能。
（注：源码 LA29 import 的是 LA26，LA26→LA27；lake 全量构建会按依赖序正确重编，
但单文件直编不做依赖检查——这正是 AGENTS.md 岛协议/闸内"单模块 build"混用时的坑。）

## 2. 给编排者的操作单

1. **重编 LA29.olean**（依赖已静止：LA27@10:38 真证版在位）：
   `cd lean && lake env lean Kepler/Text/LocalAuto29.lean -o .lake/build/lib/lean/Kepler/Text/LocalAuto29.olean`
   或直接回灌岛产 `work/LocalAuto29.clean-rebuild.olean`（本车道岛编，上游=当前池）。
2. 复探：`#print axioms Kepler.Text.JCYFMRP_V2_p29` / `JCYFMRP_V3_p29` → 应标准三。
3. **V2/V3 当前是终端定理**（LocalConcl/LA32/LA33/Assembly 均零引用，已 grep），
   无下游 olean 存储条目连带污染，无需级联重编。
4. patch-2/patch-3 维持 `tfitskc-w1` 原交付，**不需要新版本**。

## 3. 流程教训（入档建议）

- **"证明翻转"（sorry→真证）同闸批内必须严格依赖序**：先上游 olean 落池，再直编下游；
  直编前核对上游 olean mtime < 本编译启动时间；编完立刻探针本模块关键件存储条目。
- Lean 4.32 起 `#print axioms` 对导入声明**只读 olean 存储条目**：任何"上游后来干净了"
  都不会刷新已序列化下游的读数——phantom sorryAx 会存活到下游重编为止。
  终局根面探针若经多级 olean 读数，每一级都可能是某个历史时点的快照。
- 岛协议探针/直编的"干净读数"只对**构建时刻所见上游**负责——交付时写明构建时上游 olean
  版本集（mtime 清单），便于复核时复现环境。（本车道原交付未写，已反省。）

## 4. 勘误（对本车道 tfitskc-w1 交付）

- 原 DELIVERY 称"rows 9/10 红层经 JCYFMRP_V3_p29"——按 HOL 一层关系成立；但 Lean 树内
  `SCS_4I1/4I2_IMP_SCS_*_p33` 当前**未引用** V3（grep 零命中），其红为自身 sorry + JLXFDMJ。
  V3 落地解除的是**前瞻性阻塞**，非现存引用链。特此更正。
- 原交付探针读数（标准三）在本岛环境（M1 LA27 olean 覆盖）下真实正确；
  对 pool 闸批环境不成立的原因见 §1，非探针造假。

## 5. 产物清单（`~/c17_backup/lane_snapshots/tfitskc-recheck/`）

- `DELIVERY.md` / `Evidence.md`
- `logs/`：probe_v2v3_recheck（岛编净读数）、probe_v2v3_poololeans（pool 脏读数）、
  print_v2_pool/print_v2_mine（TERMS_IDENTICAL）、probe_priv_pool/mine（私件双净）、
  probe_proofaux_pool（omega 辅助净）、compile_la29_against_oldla27（受控复现 RC=0）、
  compile_la29_clean_rebuild（修复核验 RC=0）
- `work/`：LocalAuto29.against-old-LA27.sorryAx.olean（复现证物）、
  LocalAuto29.clean-rebuild.olean（可回灌的干净 olean）
