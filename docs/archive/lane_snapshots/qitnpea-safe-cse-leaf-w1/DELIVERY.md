# DELIVERY — `qitnpea-safe-cse-leaf-w1`（收线版 2026-11-27）

## 0. 状态与判词

**PASS — 首片找到。** 按原搜索规则（pp=6、max_depth=200、最宽轴中心二分、
f1 先 f2）在**第 13 个 DFS 节点、depth 12、全左脊**重建 case 13031 的
第一个 pass，通道 = f1，标 **RECONSTRUCTED-LEAF**。安全 CSE 开/关的
value/first/second/error 在全部 13 个访问节点**逐位一致**（零反例）；
legacy（原版逐位）CSE 的污染签名在三处探针全部复现并记录为
DIFFERS/UNRESOLVED 对照。零 Lean；不称识别原 309 叶；不判数学。

## 1. 六维卡回填（D1–D6，实测值）

| 维 | 结果 |
|---|---|
| D1 义务数 | **1 枚 RECONSTRUCTED-LEAF**（≠ 识别原叶）。HOL case 309/308 为卡上原值；本车道只授权首片。 |
| D2 证书单位 | `Result_pass (j=0, f0_flag=false)` 语义：f1 在叶盒上 `eval_m_taylor_upper_bound(pp=6) = −61279551481/8000000000000 ≈ −7.66e-3 < 0`。公式/终端未动；SAFE-CSE 是表示修复。 |
| D3 源码字节（stat 实测） | 复放全套 98,778 B：expr.py 24,179（含 SAFE-CSE；diff 4,372 B）/ f200.py 22,005 / taylor.py 21,413 / leaf_reconstruction.py 8,418 / cell_eval.py 3,874 / safe_leaf_search.py 9,688 / probe_safe_cse.py 6,889 / verify_first_pass.py 2,312。产物：first_pass_leaf.json 15,982 B + probe_safe_cse.json 3,845 B。 |
| D4 产物字节 | 零 Lean（N/A）。上述 JSON/日志即全部产物。 |
| D5 计算成本（实测） | 搜索 13 节点、wall 3.19 s（复跑 3.19 s）、CPU safe-on 1.19 s + off 1.23 s、RSS 峰值 14.2 MB。CSE 求值计数 on 154,212（ref 16,275）/ off 177,568（省 ~13%）。HOL case 1003.303690 s 为卡上原值（含形式验证，非同一对象）。 |
| D6 信任类别 | 零 Lean 定理，公理面 N/A；零新 axiom/sorry/admit/native_decide/skipKernelTC。 |

## 2. 首叶数据（全量见 `out/first_pass_leaf.json`）

- 路径（1-based 轴 + 侧）：(2,L),(5,L),(6,L),(2,L),(5,L),(6,L),(4,L),
  (2,L),(5,L),(6,L),(4,L),(1,L)；depth 12；node_id 13。
- 盒（十进制；精确有理数与 ifloat 三元组在 JSON）：
  - lo = [6.068875825328125, 4.0, 6.068875825328125, 7.02674064, 4.0, 4.0]
  - hi = [6.20963791269375, 4.258609478173438, 6.350400000059375,
         7.270055480001562, 4.258609478173438, 4.258609478173438]
  - y  = [6.1392568690109375, 4.1293047390875, 6.20963791269375,
         7.148398060001562, 4.1293047390875, 4.1293047390875]
  - w  = [0.0703810436828125, 0.1293047390875, 0.140762087365625,
         0.1216574200015625, 0.1293047390875, 0.1293047390875]
- 通道（pass 判定后 lower 不求值，同原版惰性）：
  - value = [−3247540511127/64000000000000, −811885047399/16000000000000]
    ≈ [−0.05074282048635938, −0.0507428154624375]
  - upper = −61279551481/8000000000000 ≈ −0.007659943935125（< 0 → pass）
  - error = 357337694077/6400000000000 ≈ 0.05583401469953125
  - first/second 全 6+21 区间在 JSON（on/off 逐位相同）。

## 3. SAFE-CSE 与原版逐位 CSE 的对照（DIFFERS / UNRESOLVED）

- **DIFFERS（表示层，已证安全）**：safe 拒绝单现节点改指；legacy 会。
  在 `a+(g+g)` 上结构输出不同（safe `((x3addx4)add(r0addr0))` vs legacy
  `(r0add(r0addr0))`）；在 delta [f|dfs] 上两者都提交 25 个 ref，但 legacy
  的 f0 被改指（值 −152.605… vs 正确 347.158…），safe 与 CSE-off 逐位一致。
- **UNRESOLVED**：真实 azure 项形是否触发 legacy 怪癖仍不可知（项形提取被
  camlp5 阻塞，旧车道记录，本车道按令未修）。若原版实跑同样被污染，则
  HOL 该 case 的 value 通道按"原样复刻（含怪癖）"与"修正复刻"双轨声明；
  本车道交付后者及其机器证据。
- 根盒 legacy f2 除零 = 污染伪影（safe 下 f2 正常求值 upper≈160.5）——
  旧车道的"根盒 f2 除零"观察**不是**原版行为的证据。

## 4. 已覆盖 / 未覆盖

已覆盖：SAFE-CSE 实现与三探针（通用/delta/根盒）验证；13 节点 DFS 全节点
开/关逐位断言；首叶全通道记录；确定性复跑；独立进程重验证；成本与内存。
未覆盖：第二片及其余 308/309（未授权）；Lean 单叶（零 Lean 车道）；
camlp5/项形 ground truth（按令冻结）；find_p∈1..6 与 eps=1e-10 的形式
重验证阶段（零 Lean，N/A）；首叶与原证书同序首叶的同序性（HOL 不持久化
叶盒，UNRESOLVED）。

## 5. 交付物清单（快照根）

`STATUS.md` / `DELIVERY.md`（本文件）/ `Evidence.md` / `PARITY_CARD.md`（回填版）/
`SHA256SUMS` / `expr_safe_cse.diff` / `src/`（8 个 py）/ `probes/`（旧 OCaml
探针 4 件，参考保留）/ `logs/`（search.log 14 行、复跑 stdout、探针 stdout、
旧车道 observed_outputs 存档）/ `out/`（first_pass_leaf.json、probe_safe_cse.json）。
