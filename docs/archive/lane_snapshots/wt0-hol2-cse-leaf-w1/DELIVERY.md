# DELIVERY — wt0-hol2-cse-leaf-w1（2026-11-27，PARTIAL + STRUCTURAL-STOP）

## 判词

严格 HOL 二阶单叶（case 13067 重建候选树叶 `LLLLLLLL`，node id 8，
与旧一阶失败件同盒）完成到「复放 + 精确镜像 + 泛型 kit 编译通过 +
双消融叶生成」，**单叶 Lean pass 未落地（0/1）**。停止原因 =
AGENTS §7 结构性止损（八轮编译未过），**非数学 NO-GO、非预算判定、
非平台超时**。数学侧证据链完整且互相咬合（见 Evidence.md）。

## 已覆盖 / 未覆盖（逐项）

| 项 | 状态 | 证据 |
|---|---|---|
| HOL 二阶 value/first/second/error 逐通道复放（pp=3/pp=6） | ✅ | data/leaf_hol2_replay.json；pp=3 upper −0.004916<0；pp=6 与存档 upper6 逐位一致 |
| 非 poly mk_funs 分派/pp/eps/max_depth 核对 | ✅（沿用 wt0-hol-replay-w1 SPEC_RECONSTRUCTION，本轮无改） | TASK 顺序第 1 步复核盒数据 node id 8 精确一致 |
| CSE 复刻与消融（find_and_replace_all 式共享） | ✅（数值）；⛔（Lean 未编译） | Python：字段逐位同、274 vs 518 求值；双叶源已生成 |
| 精确 HOL 语义镜像（中心点通道+盒 Hessian+w-膨胀交叉项） | ✅ | src/hol2_sem.py；slack +0.005765 |
| 同盒五步差分（value/first/second/error/cover） | ✅ | data/reconcile.json（pp6 双向包含、pp3 一致、通过性一致） |
| HOL2 泛型 kit（VBq/PBq 两个膨胀_sound_引理 + 7 组合子 + 终端） | ✅ 编译 RC=0、十条全标准三 | lean/Wt0HOL2Kit.lean；logs/kit_olean3.log |
| 单叶 Lean 二阶 pass（taylor3 系终端 + 六维桥） | ⛔ 0/1 | logs/leaf_compile1–8；首个失败通道=算术侧条件引擎 |
| 六维命题精确桥（nb18_unfold，x1=x2=x3=1，不绕 y） | ⛔ 未验证（随叶编译失败） | 叶内 fTop_eq/wt0_13067_LLLLLLLL_pass 已生成 |
| sibling / 第二叶 / glue / 全 cell / Assembly | ⛔ 未覆盖（0/79、0/79） | 本轮授权范围外 |
| 禁造边自查（无新 axiom/sorry/admit/native_decide/skipKernelTC；无 maxRecDepth/maxHeartbeats 提升） | ✅ | 三文件 audit grep 干净（仅头注释否定句） |

## 六维口径（回填卡用）

- D1：义务重建 80/79 精确（前车道）；本轮 Lean 覆盖 **0/80 pass、0/79 glue**，
  机制样例 1 件未落地。
- D2：表示 = 严格 HOL 二阶（中心 f/∇f、盒 ∇²f、`eval_m_taylor_bound`/
  `partial_bound` w-膨胀交叉项、CSE 共享 DAG、原 pp 语义在 Python 侧逐位
  对齐）；**非一阶 dcT2**；但叶级定理未通过，「同盒一个二阶 pass」记未达成。
- D3：kit 源 19,080 B；单叶源 CSE 264,788 B / nocse 467,656 B；HOL 机制
  文件合计 314,875 B（卡内原值，仅引用）。
- D4：kit olean 869,400 B（编译产物实测）；叶 olean 无（未编译）。
- D5：叶编译 4.88 real / 10.64 user / 3.31 sys / **5.68 GB max RSS**
  （leaf_compile8，RC=1 maxErrors=100）；Python：复放 1.34 s、镜像 ~33 s、
  发射 72 s；HOL cell0 原时 147.508340 s（urban，仅引用）。
- D6：kit 十条全标准三；**叶级无 #print axioms 可审**（文件未编译）。

## 首个未对齐通道（只修第一个原则下的定位）

生成叶的算术侧条件层：`by decide`（170 处）/ `rfl` 数值证书依赖内核
归约 `@[extern]` Rat 运算，在本车道岛编译环境 stuck（连
`(2:ℚ)+3=5` 的 rfl/decide 均 stuck——probes/MinProbe2.lean 留证）。
kit 之上的 Taylor 模型层（mem_VBq/mem_PBQ + 组合子）已独立编译通过，
故失败通道明确在侧条件引擎，不在模型语义。

## 文件清单（快照）

- `STATUS.md` `DELIVERY.md`（本件）`Evidence.md` `PARITY_CARD.md` `SHA256SUMS`
- `src/`：`replay_leaf2.py`（二阶复放+CSE消融）、`hol2_sem.py`（HOL语义镜像）、
  `gen_wt0_hol2.py`（DAG+镜像核心）、`gen_emit.py`（发射器）、`reconcile.py`
  （五步差分）、`wt0parse.py` 等前车道复放机械 8 件
- `data/`：cell0_tree80.json、leaf_hol2_replay.json、gen_report.json、
  emit_report.json、reconcile.json、leaf_targets.json
- `lean/`：Wt0HOL2Kit.lean、Wt0_13067_LLLLLLLL.lean、Wt0_13067_LLLLLLLL_nocse.lean
- `logs/`：leaf_compile1–8.log、kit_olean{,2,3}.log、compile_one.sh、lake_lp.txt
- `probes/`：DecideProbe{2,3,4}.lean、MinProbe{,2}.lean、RatDecideMain{,2}.lean

## 停止声明

不重发、不调参、不提升 maxRecDepth/maxHeartbeats、不启新编译/新 agent；
主仓零改动；后续由编排者验收并交用户裁决。
