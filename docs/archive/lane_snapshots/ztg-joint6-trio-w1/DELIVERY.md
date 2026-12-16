# DELIVERY — ztg-joint6-trio-w1（W1 trio；用户 2026-11-23「4 批」，strategy 方向 4）

> 车道工作区 `/tmp/ztg-joint6-trio-w1/`（岛 = 复制式 rsync，14 GB，0 symlink）；
> 快照 `~/c17_backup/lane_snapshots/ztg-joint6-trio-w1/`；主仓 tracked **零改动**
> （patch.diff 为交付物，编排者应用）。HEAD 基线 `6b5aa7da`。

## 0. 判词（诚实口径）

**W1 trio 三债本轮未闭（SORRIED 49 不变，源码层）。** 本车道交付 = 战役的
M1+M2 两模块**已编译过闸收线**（113+18 条声明全恰标准三）、M3 六模块**已发射
+ 全量数值预认证**（编译被机器门阻塞，见 §3）、M4/M5 **试点与架构定型**
（§4 含一处槽 1 转录未决）。三条 Assembly `:= sorry` 行**原样未动**
（删除面 = 0 = 被真证声明数，无假绿）。

- 验收口径（`#print axioms`）：
  - `Kepler.Text.ZTGTrioSym`：**18/18 恰 `[propext, Classical.choice, Quot.sound]`**，
    零 sorryAx（logs/compile_ZTGTrioSym_150058.txt，RC=0/error 0/72 s）。
  - `Kepler.Text.ZTGTrioWide`：**113/113 恰标准三**，零 sorryAx
    （logs/compile_ZTGTrioWide_172526.txt，RC=0/error 0/5 m50 s）。
  - M3 六模块（CornerF/CornerTR/CornerTHMa/b/c/Corners）：**未编译**（门阻塞），
    发射件在快照，编译命令见 §3。
- `patch.diff`（对 `6b5aa7da`，`git apply --check` PASS）：仅含上述两个已过闸
  模块（双侧 `a/lean b/lean`，纯新增 1,908 行）。M3 六模块**不入本 patch**
  （闸未跑，§7.1-9 纪律）。

## 1. 已收线件（可落库）

### 1.1 `Kepler.Text.ZTGTrioSym`（M2，169 行，`patch.diff` 内）

W1 trio 的槽对称层。三债（`1_0_0_0`/`0_0_1_0`/`0_0_0_1`）同张量（w=2、m=0、
临界槽 y3/y5/y6），Klein 四元群（s26=(y2 y6)(y3 y5)、s23=(y2 y3)(y5 y6) 及其积 ψ）
作用在槽 {2,3,5,6}——**恰为 dihY 的完全对称群**（dih-edge 稳定子）。内容：

- `ztg_deltaX/4_sym26/23`（ring 级）→ `ztg_dihY_sym26/23/psi`；
- `ztg_gamma4_bridge`（`gamma4fgcyP25 ≡ gamma4fgcy` 同体 rfl 桥）+
  `ztg_gamma4_sym26/psi`（消费 PA25 公开件 `gamma4fgcy_sym26`/`gamma4fgcy_sym23P25`）；
- `ztg_w/m_trio_eq`（bank 参数恒等）、`ztg_main_eq_s26/psi`（主泛函转移）、
  `ztg_box_0010_swap26`/`ztg_box_0001_swap_psi`（盒映射，逐一核对）；
- **`ztg_main_0010_of_1000` / `ztg_main_0001_of_1000`**：两债归约到基债——
  基债一闭，三债全闭的债级结构已成立。

### 1.2 `Kepler.Text.ZTGTrioWide`（M1，1,735 行，`patch.diff` 内）

三债宽盒地面层（基债盒 y3 ∈ [2hminus, √8] 超出 `g4wBox`，需自制）：

- 42 条 `ztgcTrioF_f`/`ztgcTrio_f` 共享因子包络（hminus ∈ [1.23175, 1.23176]
  五位包络，包络在生成器内 3 采样核对）；
- 64 条 `ztgv<i>`：`deltaX ≥ cv > 0` 于盒的 x-像顶点（**min cv = 177**，
  与精确区间扫描一致）；
- 6 条 `ztgTrio_concave_<i>`：deltaX 逐变量凹（chord 恒等式经公开的
  `g4w_step`，§Gamma4Wide）；
- **`ztgTrio1000_deltaY_pos`**：两段式游走（x3 ∈ [4, 7.02674064] 直接 g4w 盖；
  sliver [7.02674064, 8] 一刀 → g4w 端点 + x3=8 面五层游走 32 叶顶点），
  `0 < deltaY` 于 `ztgBox 1 0 0 0`——M4/M5 全部导数证书的地面正性件。

### 1.3 生成器（快照内，零主仓接触）

- `trio_gen_wide.py`（自验证：顶点正性断言、包络 3 采样核对、禁词自检）；
- `trio_gen_corners.py`（M3，见 §2）；
- `trio_atoms.py/trio_atoms2.py`（原子枚举与轨道分析）；
- `l1_size_probe.py/l1_fine_probe2.py`（L1 数值预认证，见 §4）；
- `compile_lane.sh`（岛协议编译助手：护栏 wait 循环 + 禁 exec + nice 19
  + PPID 自杀检查；无锁文件，无 exec-lean）。

## 2. M3：角点库（已发射、数值预认证全过、编译排队）

- **原子/轨道**：36 角 = y1∈{2hm,2.52,2hp} × y3∈{2hm,2.52,√8} × y5,y6∈{2,2hm}
  （y2=y4=2 由 mono-up 塌缩，scout 口径）；442 个 dihY 求值原子
  （lmfun=0 槽的 D-原子已剔除，**权重配对按未排序 Dlist**——早前 orbit 分析的
  `sorted(Dset)` 版本有 3 原子错配，本版为准）；Klein-4 轨道压缩至
  **199 rep**（169 个 4-元轨道 + 30 个 2-元轨道）。
- **rep 括号**：全 br1（最大 |Δ4|/√A2 = 0.9872，1.3% 分支余量）、order-32
  Taylor 门、包络真值核对（mpmath 40 dps 全 199 过）。
- **36 角证书数值**：gD 边条件逐角核，**min margin +0.0035911**
  （argmin (2.52, 2, √8, 2, 2, 2)，与 scout corner-exact 逐位一致），
  max +0.1103；γ4 括号宽 ~2.7e-7（V5 链固有），对最薄角 4 个量级余量。
- **发射**：`ZTGTrioCornerF`（168 因子）/`CornerTR`（22 纯有理 rep）/
  `CornerTHMa/b/c`（59+59+59 HM rep，三片控单模块时长）/`ZTGTrioCorners`
  （243 原子等式 + 36 角证书），共 ~16k 行，岛内待编译。
- **编译队列**：`for m in ZTGTrioCornerF TR THMa THMb THMc Corners; do
  compile_lane.sh ...; done`（后台在跑）。门被同机 W3/W4 车道大编译
  （`Interval/Cases/C2485876245b/FamilyG2Base.lean`，5.9 GB RSS，3h+）
  压着 pressure=2——**撞槽就等**，护栏正常工作。队列若被会话回收，
  编排者用上句命令重启即可。

## 3. 未竟与下会话交接

1. **M3 编译过闸**（§2 队列；预期每模块 2–6 min/≤10 GB；THM 三片已预分）。
   首轮编译错误按 wide 模块 7 轮迭代同法处理（字面量拼写/defeq 超时/
   原子展开，均已有先例解法在本快照 logs 与生成器注释中）。
2. **M4/M5（片凹/单证书）**：架构已定型——
   trio main''_i = (ztgDMainSecond_yi − b5·ztgDihY2_yi)/2，符号提取在
   `trio_m4_extract.py`（**dihY2 链 6 槽中 5 槽已校准**：slots 2/3/4/5/6
   对 fd 全 OK；**slot 1（ztgDihX2_x1 体）转录未齐**——fd 0.14860 vs
   sympy 0.34234，疑 Ñ/M̃ 项的 2 因子或 S1/S4 线性项转录差，
   `m4_diag3.py` 有数值逐项对比工具）。**L1 数值余量全厚**
   （六凹片 max f'' = −0.14…−0.19，y2/y4 mono +0.018/+0.030——
   scout 的 worst_d2 = −1.43e-5 判为跨 kink 伪影，候选 ERRATA，
   证据 `l1_fine_probe2.py` 严格片内扫描）。义务形态 = 单多项式分子 /
   正分母（Δ^{3/2}·u126²·u135²），Bernstein peel 承载。
3. **M6 银行接线**：`ZTGJoint0000Bank` 为模板（0000 版 96 角全闭接线），
   trio 版换 36 角 + y2/y4 mono 步（`ztg_step_of_mono_up_pair`），
   产出 `ztg_main_1000_pos` 后经 M2 的两条归约闭合另两债，
   Assembly `:1770/:1807/:1813` 换 body（patch 三行）。
4. **验收**（每债）：`#print axioms Kepler.Assembly.nliRestZTGIJCF4_<bits>`
   恰标准三；SORRIED 49→46；根面 589 同集（编排者亲跑）。

## 4. 预算与止损（§7.2 口径）

- **PAUSE_COST（机器门）**：M3 六模块编译被 pressure=2 门阻塞 3h+（他车道
  大编译），队列继续等待；非数学判否。
- **BUDGET_EXHAUSTED（会话）**：M4/M5 完整 peel 证书未完成（slot 1 转录
  未决 + peel 发射未建）；三债未闭。已覆盖：M1/M2 全部、M3 全部数值面、
  M4 架构与 5/6 槽校准。未覆盖：M4/M5 证书本体、M6 接线、Assembly。
  后续同法（本路线）**不被禁止**——scout GO 判词与本车道全部数值证据
  均支持继续。
- **止损未触发**：R1（片证书三级 fallback）未进入——本车道数值面显示
  全片厚余量，R1 概率大降。

## 5. 复现

- 岛协议：`rsync -a --exclude '/.lake/build' lean/ island/lean/ &&
  rsync -a lean/.lake/build/lib island/lean/.lake/build/`（0 symlink 检查）。
- 编译：`bash compile_lane.sh <src> -o <岛池>/Kepler/Text/<Mod>.olean`
  （护栏：lean ≤3 ∧ RSS ≤24 GB ∧ pressure <2，撞槽自动等）。
- 生成器：`python3 trio_gen_wide.py` / `python3 trio_gen_corners.py`
  （各自全量自验证后发射）。
- patch：`git -C <主仓> apply --check patch.diff`（已验 PASS @ `6b5aa7da`）。

## 6. SHA256SUMS

见 `SHA256SUMS`（patch.diff、两收线模块 .lean、六发射模块 .lean、
生成器、探针、logs 清单）。

## 7. 诚实账

- 所有 [sampled]/数值侦察结论（36 角值、片凹性、margin 表）**均未作为
  Lean 证据入文件**——文件内每个数值断言由 norm_num/nlinarith/Taylor
  括号在内核闭合；数值侦察仅用于发料与自查（§7.1-9 纪律已执行）。
- scout `worst_d2 = −1.43e-5` 的勘误候选：本车道严格片内扫描
  （h=1e-5、y1±2h < 2.52）显示全片 f'' ≤ −0.14；早前数值（含本车道首次
  未剔 kink 的扫描 +249/+290）表明该数字高度可疑为跨 kink 差分伪影。
  **候选 ERRATA，待编排者复核后入档**（本车道不直接改历史文档）。
- 主仓 tracked 零改动；`.lake` 只读；585 基座/certtm/Mono*/D 层零触碰；
  禁编跨世界消费者未触碰（岛内无 CertPent/CertHex/TopReplayHex 重编）。
