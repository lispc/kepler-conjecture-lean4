# DELIVERY — lp-design-scout（2026-10-23，基线 db3ae79f）

**交付物**：`docs/scouts/lp-design-scout.md`（291 行，只读侦察，主仓零 .lean 改动、
零 lake build、零 git 操作）。应用命令见 APPLY.md（无闸——纯新增侦察文档）。

## 一页摘要

1. **债点语义一句话**：`lpArchiveCertificatesDebt`（Assembly.lean:6224）= HOL
   `linear_programming_results`（the_kepler_conjecture.hl:21-27）的逐字镜像；前提
   `hmain`（lp_main_estimate）被终端语义消费（contravening_lp_tau → 每面 tau 下界），
   前提 `hlpineq`（LpIneqs）**只携带不消费**（HOL prove_flyspeck_lp.hl 全文仅 :1 needs
   引用）——故 LpIneqs 空清单占位**不阻塞**语义移植。陈述保真 F1–F7 全过，**无新误植**。
   探针实证：债点签名 ⟺ LinearProgrammingResults（前提外提，构造性等价）。
2. **证书数据现状**：Flyspeck 二进制证书 404 MB 全部 tracked 在库（19,715 图 / 43,078
   记录 / 189 infeasible）；Lean 侧 **189 条 infeasible 已落库且叶全闭**
   （lean/Kepler/LP/T*.lean 41,440 行，`7ba6b5b7`，lpAllInfeas 标准三零）；
   **42,889 bound 叶全部开放**：root 19,237 有 2026-10 账本（sha 5/5 复现，p50 49.2 s/条），
   easy 4,362 + hard 19,290 旧账丢失必须重跑。`certificates/` 目录空（登记制，本体不进 git）。
3. **三路线**：(a) 逐记录对偶/Farkas 证书 + decide checker = 已两度端到端实证的既定范式，
   补数据层不补语义层（最稳）；(b) 127 族查表独立路线不成立（每记录 LP 各异 + HOL 本就
   不消费 lp_ineqs），其合理内核=族线性化层，并入 (a) 的 W6-D；(c) 重接线最便宜且零
   保真风险：覆盖归约改接 + hlpineq 携带语义 + hmain 消费局部化到单一 tau 桥。
4. **过时文档**：formal-lp-verify-scout 七处过时（头号风险"编译时间 [360,7,800] 核时"
   被实测推翻→新瓶颈是磁盘 860–940 GB oleans；G1/G7 已闭合；G2 schema 已落未接 LPAll）；
   lp-w6-coverage-scout 仅"总量定理传递 sorryAx"一句在 infeas 半边失效。

## 建议编排者立的第一波

**双波并行**（互不依赖、互不抢文件）：

- **W1（root 灌装首批 ~5,000 条）**：账本在 lpaudit 快照、sha 可复核、范式已实证；
  零手写 Lean（生成器发射 + 叶闭合）；磁盘预算 ~110 GB/批、2 workers。材料 = lpaudit
  快照 + `pipeline/lp/run/` 驱动。
- **W6-A（证书树 light 数据）**：全部语义波的唯一数据前提；parse_lpcert.py 在库、
  Mac 可做、机械生成；顺带产出族名普查（W6-D 输入）。唯一风险 = hypermapString ↔
  tameArchiveLists 对齐事件（对齐失败停批，不得静默跳过）。

**需排队的裁决三件**：① GoodListNodes 真化（W6-B 前置）；② W6-PIN 冻结面钉定升级；
③ W5/W7 算力与磁盘窗口（hard 重跑 304+ CPU-h；终装配 ≥1.5 TB）。
