# DELIVERY — `qitnpea-hol2-cse-leaf-w1`（收线版 2026-11-27）

## 0. 状态与判词

**PARTIAL + STRUCTURAL-STOP**（AGENTS §7 三轮结构性卡死止损，用户令）。
本车道**没有**产出 Lean 单叶样例；没有可判 pass/fail 的首个叶盒；
CSE 消融未成形；case 级公理无。**首个 HOL 二阶 pass 的重建 = UNRESOLVED**
（限定当前复放/工具链表示）。不判 QITNPEA 为假；不判 HOL 二阶路线 NO-GO；
不把"算法逐位一致"外推成单叶成功。

## 1. 六维卡回填（D1–D6）

| 维 | 结果 |
|---|---|
| D1 义务数 | **0/309**。未识别也未重建出任何 pass 叶；机制单件 0（无 Lean pass）。 |
| D2 证书单位 | **UNRESOLVED**。`Result_pass` 语义已读通（informal_search.ml:95-214），但无叶数据；二阶+CSE 复放值因 CSE 级联怪癖在本复放中不可信（见 §3）。 |
| D3 源码字节 | 复放源码实测：f200.py 22,005 B；expr.py 20,692 B；taylor.py 21,413 B；leaf_reconstruction.py 8,418 B（stat 实测）。HOL 七文件 314,875 B 为卡上原值，未复测。 |
| D4 产物字节 | **无产物**（无 olean/证书）。无 Lean 文件产生。 |
| D5 计算成本 | 仅单次根盒复放 cpu 0.0016 s、节点计数 1,081（logs §5）；原 case 1003.303690 s 为卡上原值。CSE 开/关成对成本：未测成。 |
| D6 信任类别 | 无 Lean 定理，公理面 N/A。复放/探针零新 axiom/sorry/admit/native_decide。 |

## 2. 已交付的真实机器证据

1. **CSE 算法逐位复刻验证**：原版 OCaml `find_and_replace_all`
   （eval_interval.hl:194-264 逐字转录）在三个探针输入上 RC=0 跑出 ground
   truth（cse_probe.ml 输出存档 logs/observed_outputs.md §2）；
   在 delta 真实 [f|dfs] interval-fun 上与 Python 复放输出一致（25 refs、
   级联 f0 同形，cse_run2.ml RC=0；§3）。
2. **CSE 级联怪癖（负结果/发现）**：单现节点替换可存活进同轮后续 commit，
   delta 的 f 被改写成 `r3 + neg(r3*x6)`，值 347.158 → −152.605（§4）。
   ⇒ 本复放中二阶 value 通道**不可直接作为 HOL 原值**。
3. **复放核心数值自检**：pi/atan/acs/hminus/matan 区间与真值吻合（§1）；
   根盒六维浮点精确值存档（§5）。
4. **HOL 移植失败记录**：pa_j.ml 在 ocaml 5.5.2/camlp5 8.05.04 下
   ocamlc RC=2，~60 处漂移修补后仍失败（logs/paj_build_failures.log）；
   补丁脚本与当前 pa_j.ml（99,861 B / 原 101,359 B）保留在 holbuild/。

## 3. 首个发散通道（hol-parity-gate §8 差分的现状）

- value 通道：在本复放表示下，首个发散点 = CSE 级联怪癖改写 f 的求值
  （机制已定位到 find_and_replace 的 explore-then-commit 顺序；
  OCaml probe case 2 与 delta 实例双重实证）。
- 该发散是"复放 vs 数学真值"的发散；**复放 vs 原版**是否发散仍 UNRESOLVED
  （原版项形未提取）。因此不能据此判 HOL 原路线有误，也不能据此修第一个通道
  —— 修哪一侧取决于原版形状，而提取原版形状的工具链（HOL Light 构建）被
  camlp5 版本漂移阻塞。

## 4. 已覆盖 / 未覆盖

已覆盖：原版全部相关源码语义阅读（锚点见 Evidence.md §1）；informal 浮点/
区间/atan/matan/pi 复放与自检；CSE 算法级逐位验证；级联怪癖机制定位；
DFS 骨架与根盒/左脊观察；移植失败完整记录。
未覆盖：首个 pass 盒/分支/叶数据；Lean 单叶；CSE 成对消融；1/309 或
RECONSTRUCTED-LEAF 任一枚；case 级公理；其余 308/309 全部未动（本来就不在授权内）。

## 5. PAUSE_COST（资源/平台，非数学）

- HOL Light 移植：~2.5 小时人工 + ~60 轮编译-修补循环，终止于用户止损令；
  无网络（上游 pa_j.ml 拉取失败）使"换官方兼容版"路径不可用。
- DFS 左脊观察：单次运行被工具 16 MiB 输出上限截断；改用迭代+限深可低成本
  续作（已停，不再跑）。
- Lean 侧：0 投入（未开始）。

## 6. 交付物清单（快照根）

`STATUS.md` / `DELIVERY.md`（本文件）/ `Evidence.md` / `PARITY_CARD.md`（回填版）/
`SHA256SUMS` / `src/`（4 个 py）/ `cse_probe*.ml` / `cse_run2.ml` / `cse_run3.ml` /
`delta_ifs.ml` / `logs/observed_outputs.md` / `logs/paj_build_failures.log` /
`holbuild/`（参考树复制 + 补丁脚本 + 补丁后 pa_j.ml）。
