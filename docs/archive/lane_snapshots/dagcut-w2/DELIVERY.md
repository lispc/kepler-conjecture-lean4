# DELIVERY — lane `dagcut-w2`（DAG 声明切面 DEF-FIX 波）

- 日期: 2026-11-12
- 车道: `dagcut-w2`（工作区 `/tmp/dagcut-w2/`，worktree `/tmp/dagcut-w2/wt`；主仓 tracked 零改动——本车道唯一触碰主仓的路径是 `.lake/.../LocalAuto21.olean` 的「备份→换入→探针→还原」，已逐字节还原，见 Evidence §7）
- 基线 HEAD: `0eb579b8`（= 任务给定基线；代码同 e5a06c77）
- 任务: 把 `jcyfmrp-w1` 已验证的 DAG 切面配方做成**可落库生产 patch**（DEF-FIX 通道，用户 2026-11-12 裁决 ②a）

## 0. 结论（一句话）

**交付完成。** `patch.diff`（6 文件，+228/−185，`git apply --check` PASS）把 10 个声明
沿两条环**逐字节搬模块**，切断 `LA38→LA18`、`LA21→LA16`、`LA31→LA18`、`LA34→LA18`
四条边；13 个 shadow 编译全 RC=0 / 0 error；`LA27 + import LocalAuto21`（解锁验证，
**该 import 不进 patch**）RC=0、4 sorry-decls = 基线；`CUXVZOZ_p21` 等 4 件
`#print axioms` = 标准三。

## 1. 对 demo 配方的三处必要偏离（生产化修正，已逐条验证）

demo（`jcyfmrp-w1/dag_wave_demo.diff`）是 **NOT FOR LANDING** 的 shadow 样片，
照抄会落库即炸：

1. **copy → move**。demo 把公有声明同名复制进 LA21/LA31/LA34 而 donor 原样保留。
   切边后 `LA16→LA27→LA21`、`LA18→LA27→LA21` 使 donor 闭包包含 LA21 ⇒ 编 donor 时
   `has already been declared`。demo 从未重编 LA16/LA18，隐患未暴露；本车道
   donor 删块、target 加同一块（字节相同），并重编了 **LA16 与 LA18 本身**（均 RC=0）。
2. **w5cC 两件从 LA31 真搬 LA21**（demo 是复制）。因本方案 LA31 import LA21，
   复制会撞名。全树使用测绘证实仅 LA21/LA31 使用这两件。
3. **LA16/LA18 各补 `import LocalAuto21`**（下游 consumer 补 import，红线允许）。
   patch 独立成立（不含 LA27 解锁边）所必需；环模拟证实无环。

另：LA38 **零重命名**——`azimCycle_p18` 原名原样落 LA38，sorry 定理
`PRIOR_TO_LESS_THAN_PI_LEMMA_ALT` 陈述行逐字未动（demo 的 `azimCycle_p38` 改名
正是它被禁的原因）。

## 2. 产物

| 文件 | 说明 |
|---|---|
| `patch.diff` | 相对 HEAD `0eb579b8` 的 git diff（6 文件）；`git apply --check` PASS |
| `DEF-FIX-PROPOSAL.md` | DEF-FIX 章程：搬迁清单、import 边、三处偏离、冻结证据、验收 |
| `Evidence.md` | 机器证据汇编（命令 + 结果） |
| `logs/` | 13 个编译日志、探针、环模拟、byte_check、脚本、6 个 patched 源副本、LA27 验证源 |

patch 内容类型审计：只含 ① donor 删声明块 ② target 加声明块 ③ import 行增删
④ 注释/小节头 ⑤ LA16/LA18/LA34 的 consumer-import 注释。**无任何 theorem/lemma
陈述行被就地编辑；零 sorry/axiom/native_decide 增删；零定理增删**（10 件全是搬迁，
6 文件并集签名行多重集守恒，813 条）。

## 3. 验证矩阵（全部 `nice -n 19` 单文件串行；编前压力级均 = 1）

| 步骤 | 结果 |
|---|---|
| 环模拟（patch-only / unlock 两态） | 零 SCC；closure(LA21) 摆脱全部环成员（`logs/simulate.log`） |
| byte-identity 自检 | SIG 813 / SORRY 91 / DEF 59 三不变量全守恒；5 块逐字节 EQUAL（`logs/byte_check.log`） |
| 编译 LA38 / LA21 / LA18 / LA16 / LA31 / LA34 | 全 RC=0 / 0 error；sorry-decls 45/2/10/1/0/0（前四件 = 各自基线） |
| 编译 LA27+import LA21（解锁） | RC=0 / 0 error / 4 sorry-decls = LA27 基线 |
| consumer 编 LA19/LA33/LA28/OdxlstcBridge/VasTuaKit/TameLp | 全 RC=0 / 0 error（新闭包零撞名） |
| 公理探针（patched olean 装 .lake 再探，pit 17） | CUXVZOZ_p21 / CJBDXXN_p21 / general_482_deformation_p21 / taum_dih_y_p16 全 = 标准三 |
| `git apply --check`（净 worktree @ HEAD） | PASS |

## 4. 不做项 / 移交

- **LA27 的 `import LocalAuto21` 不进 patch**（任务边界；JCYFMRP 证明波自加）。
  本车道已替它验证 RC=0。
- LocalConcl / Assembly 未重编：其 HEAD 闭包已同时含 6 个涉事模块，patch 前后
  闭包声明集不变（§1 守恒性），零新风险；留给闸口模块构建步 + 编排者亲跑根面
  `#print axioms`（AGENTS §4 验收口径）。
- 主仓 `docs/priority-queue.md` 有一处他人并发改动（非本车道所为，未触碰）。
- JCYFMRP 证明波、LFLACKU/SCS_6I1/OCBICBY 切面评估：等编排者落库本 patch 后续派
  （本车道未提前开工）。

## 5. 复现

```
python3 logs/byte_check.py     # 冻结自检（需 wt 在位）
python3 logs/simulate.py       # 环模拟
# 岛协议编译：farm=cp -al .lake olean 硬链接；rm farm/<m>.olean；
#   LEAN_PATH=farm:$LP nice -n 19 lean <src> -o farm/<m>.olean
```
