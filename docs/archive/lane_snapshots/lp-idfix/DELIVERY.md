# DELIVERY — `lp-idfix`（LP 注册表 id 敏感，DEF-FIX）

状态：**代码完成、已单文件验证、patch 可 apply --check**；未 commit、
未跑 `lake build` / `auto_gate.sh`（车道纪律）。主仓 tracked 零改动。

## 1. 一句话结论

两个索引盲谓词已改成**注册表查找**：`lpOf id = some lp` /
`coreOf id = some c` 成为合取项，`none ⇒ 命题为假`。
- bound：`lpOf` 仍在 `LPCert`（当前仅 schema 夹具 `toy_t0000 => exCM`）。
- infeasible：189 条 `coreOf` + 具体谓词搬到 `LPInfeasCert.lean`（同一
  全名），避免 189 个产物模块（4.2 GB）进入 43,078 个叶的 import 闭包。
- 189 条已闭 infeasible 叶全部保持真闭；`lpAllInfeas00` / `lpAllInfeas`
  实测标准三。

## 2. 验收输出（逐字）

```
'Kepler.Text.LP.LPPilot.lpT114084514923t0000_pilot' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.LPPilot.pin' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.lpInfeas223336279535t2552_idfix' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.lpInfeasWrongId_false' depends on axioms: [propext]
'Kepler.Text.LP.lpBoundToy_idfix' depends on axioms: [propext]
'Kepler.Text.LP.lpBoundWrongId_false' depends on axioms: [propext]
'Kepler.Text.LP.lpBoundRealRecord_unregistered' depends on axioms: [propext]
'Kepler.Text.LP.legacy_blind_wrong_id' depends on axioms: [propext]
'Kepler.Text.LP.raw_pin_inhabited_wrong_id' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.pinned_wrong_id_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.lpAllInfeas00' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kepler.Text.LP.lpAllInfeas' depends on axioms: [propext, Classical.choice, Quot.sound]
```

- 已闭叶 `223336279535_t2552`：标准三。
- 真实 bound 记录 `114084514923_t0000` 的 pilot（局部注册表
  `pilotLpOf`，通用谓词）也标准三；冻结名 `LpTerminalCertified` 仍为假
  （未进权威 `lpOf`，见 §5 边界）。
- 错误 id `223336279535_t2553`：`¬ LpTerminalInfeasibleCertified …` 真证
  （旧盲谓词下这条可证）。
- bound 错误 id / 真实未登记 id：均真证为假。
- 旧 `LpTerminalPin` 类型索引的反例已保留：`raw_pin_inhabited_wrong_id`
  （可为错误 id 重新构造）对 `pinned_wrong_id_false`（注册表挡住）。

## 3. Patch

`patch.diff`（相对 `59229e30`）：

- 183 files changed, +2131 / −637。
- 内容：
  - `LPCert.lean`：`LpTerminalCertifiedWith` + `lpOf` + 具体谓词；
    `LpTerminalInfeasibleCertifiedWith`；移除具体 infeasible 谓词/总量
    （搬至新模块）。
  - `LPInfeasCert.lean`（新，991 行）：189 imports + `coreOf` 表 +
    189 条 `coreOf_T…` rfl 条目 + 具体谓词 + `AllLpTerminalInfeasibleCertified`。
  - `LPLeafInfeas00.lean`：+`import LPInfeasCert`；189 条证明体
    `⟨rowCore, coreOf_T…, row_check⟩`；chunk 量词末支 `rfl` 分发。
  - 173 个 bound 叶文件：每个 chunk 量词末支改 `rcases hid with rfl | hid`
    （新谓词依 id，旧末支的 defeq 不再成立）；定理陈述/`sorry` 不动。
  - `LPSchema.lean`：`LpTerminalCertifiedPinned` 加注册表合取项；
    `toCertified` 加 `lpOf id = some p.lp` 参数；`toCertifiedWith` 通用桥；
    toyPin demo 加 `rfl`。
  - `LPSchemaFarkas.lean`：pin 桥参数化 `coreOf`；删除 `ofGeneric`
    （泛型 `Nonempty` 不携带注册表等式）；toy demo 用局部 `toyCoreOf`。
  - `LPPilot.lean`：pilot 定理改局部注册表 `pilotLpOf` 的
    `LpTerminalCertifiedWith`（不冒充冻结陈述）。
  - `LPIdFixSample.lean`（新）：验收样例 + `#print axioms`。
  - `gen_lp_skeleton.py`：infeas import、closure +1 合取项、chunk 末支。
  - 章程 `docs/def-fix-charters/lp-idfix/gate-LPCert.md`（新）。

`git apply --check patch.diff` 在主仓（HEAD `59229e30`）**RC=0**。
主仓当前有一个无关的 `M lean/Kepler/Text/LocalConcl.lean`（别的车道），
本 patch 不触碰。

## 4. 落地清单（编排者）

1. `git apply` 本 patch；`git add -N` 两个新 Lean 文件 + 章程。
2. **必须全量重建** 173 个 bound 叶（`LPLeafRoot*` / `Easy*` / `Hard*`）
   + `LPLeafInfeas00`；旧 olean 的 chunk 末支依赖旧盲谓词 defeq，不能
   复用。重建后 `LPAll` / `LPCoverage` 才是新语义。
3. 闸：`auto_gate.sh Kepler/Text/LP/LPCert.lean` 目标（DEF-FIX）；
   另跑 `LPIdFixSample` 的 `#print axioms` 断言标准三。
4. 对表：`docs/priority-queue.md` §1 / §8 记一笔（续395 或同批）。
5. 一个落库一笔 commit；message 写清 183 文件 / 189 真闭叶换形 /
   `LpTerminalCertified` 定义体 DEF-FIX / `LPInfeasCert` 新模块。

## 5. 拍板点（请编排者确认）

1. **infeasible 具体谓词搬文件**：`Kepler.Text.LP.LpTerminalInfeasibleCertified`
   的全名/签名/陈述不变，但定义从 `LPCert.lean` 搬到 `LPInfeasCert.lean`。
   这是避免 4.2 GB import 进入 bound 叶的唯一可行分片；若闸要求「定义
   必须留在 LPCert」，则 bound 叶 import 成本不可接受（边际实测
   +59 s / +2.0 GB per leaf，在 LPCert 基线 4.85 s / 5.5 GB 之上）。
2. **bound 注册表的 schema 夹具** `toy_t0000 => exCM`：明确的玩具条目
   （不是 Flyspeck 记录），用于端到端演示；若要求权威表零假条目，可把
   它移到 sample 的局部 `toyLpOf`，代价是冻结 `LpTerminalCertified`
   在本波没有任何可证实例（真实 bound 数据为 0）。
3. **173 个生成叶文件的末支改写**：生成器已同步；若不想在本 patch 里
   带 173 个生成文件，可改为「先落 LPCert/LPInfeasCert + 生成器，再跑
   一次生成器重发所有叶」——但那是同一删除面，且需要生成器可复现全部
   42,889 叶；本 patch 选择直接带生成结果，保证 apply 后源码自洽。

## 6. 「这条修复要多久能落地」

- 语义修复本身：**已 code-complete**（本 patch）。
- 落地（apply + 全量重建 173 bound 叶 + 闸 + 对表 + commit）：
  **约半天到一天**（机器时间：单文件实测 4–5 s/叶、RSS ~5.7 GB；串行
  ~13 min，并发 3 ~5 min；`LPInfeasCert` 64 s / 7.5 GB；其余轻）。
- **真正的剩余工作不是本 patch**：42,889 条真实 bound 叶仍是 sorry，
  真实 bound 注册表需要重跑数据 + **按 id 分片**的发射器；这是 deferred-
  compute 的算力波，不是定义修复。
- 若只问「索引盲」这个语义洞：**本 patch 合入即关闭**；错误 id 的假见证
  在 infeasible 侧已被内核拒绝（`lpInfeasWrongId_false` 标准三/ propext）。
