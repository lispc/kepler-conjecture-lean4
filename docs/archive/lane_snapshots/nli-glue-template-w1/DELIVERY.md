# DELIVERY — nli-glue-template-w1（57 rest 粘合模板参数化）

车道快照：`~/c17_backup/lane_snapshots/nli-glue-template-w1/`
基线：主仓 `6fd47a5c`（2026-10-28 开工记录，PROGRESS.md 快照 1）。
硬约束守约：主仓 tracked 文件零写入（含 docs/）；零构建零锁（仅
grep/rg/ls/wc/sed -n/awk/git 只读）；证书路径未猜，缺者如实标 MISSING。

## 1. 交付物清单

| 文件 | 内容 | 自检 |
|---|---|---|
| `rest-params.tsv` | 57 行 × 9 列：桩名/Assembly 锚/PA21 bank 锚/目标语句/盒形差异/盘上 case JSON/库内证书模块/前提槽差异（S1-S5 桥类）/预估粘合行数 | `grep -c '^nliRest'` = 57；每行 9 字段 |
| `glue-slots.md` | A1 真证（Assembly:805-874）逐槽解剖 + 槽位签名 S0-S5 + 桥类 B0/B1/B2/B3/B4/B6 全景 + 在库复用资产登记 + 诚实边界 | 锚行号逐一对照工作树 |
| `GlueTemplate.lean.draft` | 参数化粘合模板（⟪…⟫ 槽位）+ §CHECKLIST 十步实例化清单 + §EXCEPTIONS 例外表 | 头部声明「A1 单点实证草案，A2 落地后校准」 |
| `FARM-RUNBOOK.md` | 单条九步命令序列（就绪核查→G4 发射→CertG 核查→段建→探针→回灌→粘合→integrate_lane.sh 落库→地图重扫）+ 六批建议 + 工时表 + 例外通道 | 脚本用法对照 scripts/integrate_lane.sh 与 /tmp/kepler_build_lock.sh 实文 |
| `PROGRESS.md` | 进度快照（本车道每 60 min 强制） | 快照 1 已落 |

## 2. 57 条口径（账目吻合）

`nliPackNonlinearRest`（Assembly:1142-1167）62 员 − 5 条已闭合
（6096597438b:609、6096597438a:677、1965189142x34:699、FWGKMBZ:812=A1、
ZTGIJCF0:1118）= **57 个 `:= sorry` 骨架**（`sed -n '560,1141p' | grep -c
':= sorry'` = 57）。其中 rest 9（QITNPEA3725403817，:739）= A2 在飞
（triage 判 B），triage E 类 nliRest 行 = 56——**任务书 57 = 56 E + rest 9**。

## 3. 同构/例外分布

- **与 A1 签名同构：2/57**（MKFKQWUhalfwt、MKFKQWU——单目标 `yOfX rad2X>2`，
  S1 √8 桥同款、S3 为 B0 simp-only 候选；「simp-only 闭合」是构建验证项，
  首条落地即校准）。另 2 条仅 S5 换 disj 投影、S3 仍 B0 候选
  （QITNPEA4003532128a、BIXPCGWb）。
- **带 ≥1 例外槽：55/57**，其中 S3 需手写桥的 53 条（重叠计数）：B1 dihY
  族（17 条直用，A2 型桥已有在飞草案）、B3 gamma4fgcy 族（40 条支路涉及，
  **最大风险项**，60-100 行一次性）、B2 eta_y（14 支路）、B4 gamma23/spine
  （24 支路，P25:10261 有 private 先例）、B6 asnFnhk（1 条，在库
  6096597438b 先例可抄改）。
- **最重例外 = ZTGIJCF4 tmpl 簇 16 条**：B3+B4 spine 组合 + 条件 βBump 乘子
  （if Σ=2∧i4=1）+ tmpl 四维盒（lo/hi/genMid 数值化）四重叠加，且 case JSON
  MISSING（生成器式发射前置）。
- S5 结构：单目标 14 条；disj2 26（含 tmpl 22）；disj3 12；disj4 1
  （TEWNSCJ）；disj6 3；disj7 1（IXPOTPA）。S1 常数桥：免桥 9 条、需桥
  48 条（√8 主力 + √2/2.1/h0/4hmin/tmpl 变体）。
- 证书资产：库内 `Cases/` 仅 CQITNPEAx3725403817（rest 9）属本 57；盘上
  case JSON 覆盖 34/57；**MISSING 22**（QITNPEA1×6 + ZTGIJCF4×16，恰为
  make_F4/add 循环生成族，ineq.hl:845-862 / 486-499）；id 漂移 1
  （桩 PEMKWU ↔ 盘上 PEMKWKU.json，发射前一行核对）。

## 4. 关键结论（三条）

1. **粘合的机器件与数学件已完全分离**：S0 intro / S2 盒嵌入 / S4 证书调用
   对 57 条逐字同构（纯抄写），全部差异集中于 S1 常数桥、S3 表达式恒等、
   S5 析取投影三槽——参数化模板（GlueTemplate）因此成立，farm 从「等机器/
   等单条灵感」变「等模板 + 等族桥」。
2. **流水线吞吐瓶颈在 5 座共享族桥 + 22 份 MISSING case JSON，不在 57 次
   实例化**：桥合计 ≈ 200-300 行一次性手写（B1 已有 A2 草案、B4/B6 有在库
   先例可抄，真正新写的只有 B2/B3）；tmpl 族 22 条被 case 生成通道卡死，
   补齐前应冻结（FARM-RUNBOOK §4），其余 35 条可即刻按批开动。
3. **模板当前是 A1 单点实证草案**：第二个实证点 A2（rest 9）在飞未落库，
   其三项主张（具名前提槽一行代入、atn2 桥 3-ite 臂形状、dim0 空槽可减行）
   必须在 B1 首例批开动前按落地实测校准；静态读码估计（simp-only 闭合、
   行数）均未经构建验证——本车道零构建，校准责任在首条实例。

## 5. 移交注意

- 主仓工作树有 A2 在飞未提交痕迹（`M Assembly.lean`、
  `M Text/TameSpine/GoodGraph.lean`、`?? Interval/Cases/GiFactorization.lean`）；
  本车道所有行号锚基于该工作树态，A2 落库提交后 Assembly 行号会平移
  （rest 骨架区在 :685-1174，平移量小；tsv 锚列附有桩名可重 grep）。
- P25 的 `p25_gamma23Full8X_yOfX_eq` 提级 public 是 B4 批前置的主仓改动，
  须走编排者，勿由 farm 车道私自处理。
