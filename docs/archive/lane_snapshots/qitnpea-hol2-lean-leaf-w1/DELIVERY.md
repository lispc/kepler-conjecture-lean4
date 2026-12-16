# DELIVERY — `qitnpea-hol2-lean-leaf-w1`（收线版 2026-11-27）

## 0. 状态与判词

**PARTIAL + STRUCTURAL-STOP**（AGENTS §7；用户令：96+10 轮编译后止损，
不得再做 kit_compile97 / leaf_compile11 / 重发 / 文本修补）。
**Lean 单叶 0/1；case 13031 覆盖 0；bank 覆盖 0**；无合格叶级公理。
六维 kit 为有效资产（RC=0、30 条 `#print axioms` 全标准三），但
**不得以 kit 成功掩盖叶失败**（用户令）。不判 QITNPEA 原命题为假；
不判 HOL 二阶 Taylor 路线 NO-GO；叶的失败定位于表示层/算术侧条件
（hev/slack 的 roundOut-defeq、hw6 宽度界），模型语义层
（mem_VBq6/mem_PBQ6）已独立真证。

## 1. 六维卡回填（D1–D6，实测值）

| 维 | 结果 |
|---|---|
| D1 义务数 | **0/1 Lean pass**；0/309 case；0 bank。机制件：Fin-6 kit 1 件（编译真证）、显式表达式叶源 1 件（未编译，0 证明力）。不称识别/重建任何原叶。 |
| D2 证书单位 | kit 层 = 严格 HOL 二阶（中心 f/6 一阶 + 21 下三角二阶 + VBq6/PBq6 w-膨胀，HOL `sum2_wdf`/`error` 显式三角 21 项形），`pos_of_slack6` 终端；**叶级未证**，UNRESOLVED（限定当前表示/算术条件层）。 |
| D3 源码字节（stat 实测） | kit 80,825 B；Taylor6 18,561 B；叶源 140,950 B；jet6.py 15,481 B；emit_leaf.py 14,891 B。SAFE-CSE 复放 98,778 B 为输入（只读）。 |
| D4 产物字节 | kit olean 3,994,736 B；Taylor6 olean 552,192 B；**叶 olean 无**（RC=1）。 |
| D5 计算成本（实测） | kit 编译（compile96）15.43 real / 14.84 user / 2.14 sys，RSS 3,362,799,616 B；叶编译（leaf_compile10，RC=1）16.69 real / 5.88 user / 2.08 sys，RSS 3,155,378,176 B。 |
| D6 信任类别 | kit 30 条 `#print axioms` = [propext, Classical.choice, Quot.sound]（零 sorryAx；头注释否定句为唯一 grep 命中）。**叶级 pass 定理含 sorryAx（未闭合），无合格叶级公理**。零新 axiom/sorry/admit/native_decide。 |

## 2. 已交付的真实机器证据

1. **kit 编译通过 + 全标准三**（logs/kit_compile96.log；olean 3,994,736 B）：
   机制清单见 STATUS §一 / Evidence §2（taylor6/taylor26、HOL2Jet6 全套、
   mem_VBq6/mem_PBQ6、组合子、pos_of_slack6、atnUnaryBox、常数桥、
   q6Box_seg）。
2. **环境探针**（logs 内无独立文件，输出在会话/编译日志；Probe.lean 的
   早期版本验证 norm_num 于 ℚ 含 197 位 slack 型数字、`Fin.sum_univ_six`、
   `Real.arctan_strictMono/contDiff_arctan`、`div_le_iff₀` 等命名；
   Probe3 验证 field_simp+ring 处理 D 式；Probe4 核对 arcsin/arccos 命名
   （`arcsin_mem_Ioo`/`arctan_nonpos` 不存在，已用替代）；Probe5 为无效
   草稿；Probe6 未执行）。
3. **Python 镜像数值**（out/jet6_report.json）：slack = 0.0020295396809705967
   > 0（415 节点）；**此为生成器值，非 Lean 证书**。
4. **叶失败全记录**（logs/leaf_compile1–10.log）：末轮 7 错误 =
   hev/heb rfl ×（hComp6 包含式桥）、hw6 linarith ×3、slack6 rfl；
   `case13031_n13_pass depends on axioms: [propext, sorryAx, Classical.choice,
   Quot.sound]`（logs/leaf_compile10.log）。

## 3. 已覆盖 / 未覆盖

已覆盖：六维 Taylor 终端泛化（真证）；Fin-6 HOL2 jet 全套机制（真证）；
arctan unary 证书（真证）；f1 常数证书链（真证）；SAFE-CSE 首叶固定复用
（verify_first_pass.py 由前车道通过，本车道只读）；叶源生成（415 节点，
含每节点 side-condition 模板）。
未覆盖：Lean 单叶（0/1）；hev/slack 的 roundOut-defeq 证明；hw6 的 3 轴；
case 级公理；原 f1 定义桥（显式表达式机制件，**不预支 case/bank**）；
第二片/glue/Assembly（未授权）。

## 4. 首个未对齐通道（只修第一个原则下的定位）

叶级首个未闭合通道 = **`hev : (⟨镜像字面量⟩ : QInterval) = jK.v` 的 rfl**
（roundOut 计算通道 vs 镜像字面量，defeq 未建立）。已把 hComp6 改为
包含式接口（hvincl/hbincl，kit_compile96 RC=0），inclusion 证明本身仍
需端点等式或展开论证——未闭环。其后 hw6（max 情形）与 slack6 同性质
（计算式闭证）。均为算术侧条件/表示层，非模型语义（模型层已真证）。

## 5. 交付物清单（快照根）

`STATUS.md` / `DELIVERY.md`（本件）/ `Evidence.md` / `PARITY_CARD.md`（回填）/
`SHA256SUMS` / `lean/`（QitnpeaTaylor6.lean 18,561 B、QitnpeaKit6.lean
80,825 B、QITNPEA13031_N13.lean 140,950 B、Probe.lean…Probe6.lean 共 6 件）/
`src/`（jet6.py、emit_leaf.py）/ `out/`（jet6_report.json、const_literals.json）/
`logs/`（kit_compile1–96、leaf_compile1–10、taylor6_compile、全部原始
time -l 输出，共 108 件）。
