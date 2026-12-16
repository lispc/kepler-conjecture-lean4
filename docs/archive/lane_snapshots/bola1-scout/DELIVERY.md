# DELIVERY — bola1-scout

基线 `4ff27ac1`，只读侦察完成。主仓 tracked 文件零写入；未运行 lake/lean、未碰锁。

## 文件清单

| 文件 | 内容 |
|---|---|
| `TASK.md` | 任务书（原有） |
| `PROGRESS.md` | 两拍进度快照 |
| `bola1-registry-scout.md` | 侦察报告（正本格式，可落库 docs/scouts/） |
| `bola1-dep-map.tsv` | 注册表 98 项 × {HOL锚, HOL证明文件(行数), LA1状态, LocalConcl出口, 孪生:状态, 消费数, 分级, 建议波} |
| `DELIVERY.md` | 本文件 |

## 三条关键结论

1. **注册表 98 项两侧零差对齐**：HOL 97 活跃 `let *_concl`（96−CNFNTYP 注释）+
   `JEJTVGB_assume_v39` ↔ Lean 90 定理 + 8 Prop-def。Lean 状态双层：LA1 本体
   8 真证 / 82 sorry；`LocalConcl.lean`（任务书外发现的关键件）已把 90/90 重暴露为
   **62 WIRE / 28 HOLD**，真实待施工量远小于 82。
2. **预判「多为记录展开」部分成立（R+S ≈ 40/90）**：isScsV39 记录半侧已由
   LA22 `is_scs_funlist_basic_p22`、LA29 `isScs_mkFunlist_p29`（16 条
   SCS_*_IS_SCS 全 DISCHARGED）等生成器机械化；但 `MMs=∅` 空半侧（BERAK 族）
   与 MMs 见证半侧是真数学——**约 30 条挂在 mnt11 银行**（109 条 Main_estimate）
   阴影下，另有 10 条被陈述形状差锁住（TBRMXRZ1 现状不可证、OEHDBEN 尾槽异系、
   QKNVMLB×3 索引约定）。
3. **M0「LA1 23 直源」对账**：21 条箭头本体即直源（= JEJTVGB.hl:219
   case_breakdown 的终端剪枝扇出，非父件）+ WKEIDFT_concl（唯一有父链）+
   mnt11 Prop 桩；其中 **CNICGSF1-5 + LA33 六箭头 + EYYPQDW×3 等约 12 条的孪生
   已证**，W0 审计（#print axioms）后直源可立减 5+。对 triage-w1 的三点修正
   见报告 §7。

## 波次方案（W0 + 3 波 + FIX 线）

- **W0 桌审**（半天）：62 条 WIRE 的 taint 审计，预期直源 −5（CNICGSF1-5）。
- **波 1 装配收尾**（R/S，≈1,200–1,800 行）：LKGRQUI→AQICLXA/FUNOUYH、
  SET_EQ_DIAG_STAB_5*×3→OTMTOTJ1-4 R 半、HIJQAHA（5M3 slice 6 件）、
  FEKTYIY/OIQKKEP/WKEIDFT/JLXFDMJ/BKOSSGE/ASSWPOW/PPBTYDQ/PQCSXWG1/LFLACKU、
  ZITHLQN 装配→EAPGLE。闸：LocalConcl 全量 + 无 sorryAx 抽样。
- **波 2 k≤6 认证链**（M，≈2,500–4,000 行）：XWITCCN、JKQEWGV×3、AURSIPD、
  ARDBZYE/FYSSVEV、UAGHHBM、MHAEYJN、QKNVMLB×3（FIX 后）。
- **波 3 mnt11 银行**（X→M，整章规模，建议与 nli 车道合并立项）。
- **FIX 并行线**：10 条陈述修正是 HOLD 解锁前提，随波 1 同窗。

## 未决问题

见报告 §9（WIRE taint 离线不可判、OEHDBEN/QKNVMLB 注册表改法归属、
TBRMXRZ1 处置、mnt11 归属、LA2 localization 前置规模）。
