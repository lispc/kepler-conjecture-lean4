# DELIVERY.md — b0-joint-envelope-w1

日期：2026-11-18。任务：判定 B0 上八条 nli 债能否由一张共享 (dihY, γ4) 联合包络（+ rad2/η/γ3 守卫）联合推出。
起点 HEAD `4f9e12cd`。纯 Python（restcore 评测器复用 + 本车道组合层），零 Lean 编译，主仓 tracked 零改动。

## Verdict：**GO**（联合包络成立，且比预期更省）

八债**没有**退化为八套独立证书。结构如下（详见 B0_MASTER_PROPOSAL.md）：

1. **五主债 = 3 张共享支撑面**（L1/L3/L5，即 Q384/Q620/BIX 的债线），一张在 (2.52, 2⁵) 共享角点
   取到全部最小（margin +7.97e-5 / +2.00e-4 / +1.31e-4）；Q581/Q565 的债线被支配
   （纯有理 case-split，**零额外证书**）。联合包络余量 m_joint = +7.97e-5。
2. **FHBVYXZb 的析取全部冗余**：γ4+γ3f(√2) 在**整个 B0** ≥ +3.80e-3，只需第一析取，
   与其它主债共用同一张 96 角点表 + 同一批凹性义务。
3. **FHBVYXZa / FHBVYXZv2a 是真正需要守卫的两条**：η 守卫集在 d 空间不可分
   （接缝 d≈1.41–1.45 正压包络谷 d≈1.399）。但守卫支的最小点结构极规整：
   y1=2hplus 角 + 恰好一条短边在 η=c 代数边界内点 + 其余四短边=2，各需
   **一张 η 边界曲线证书 + 4 个角点单调性符号**（不是 96 点之外的枚举）。
   注意 max(g, c−η²) **非凹**，角点表对这两债无效（已实测反例）。
4. (d,g) 二维投影对六债足够；a/v2a 最少各加一个原子坐标（η126 / η135）。**无需升维更多**。

## 最省路径（给编排者）

1. 机械车道：96 角点（60 轨道去重）6 值共享证书（复用 ztg-g4corner-scout 生成器）——一次产出八债共用。
2. g4-hessian-scout-w1：4 个目标（m_L1、m_L3、m_L5、g+γ3f）× y1 两片逐坐标符号判定
   （输入已备：CANDIDATE_POINTS.tsv 的角点最小值 + PROPOSAL §4.2）。
3. 曲线小车道 ×1：η=c 边界证书 ×2 + 角点单调性符号 ×8（FHBa/v2a 合用一条流水线）。
   ⇒ hL1/hL3/hL5/hbb 装配五主债 + FHBb；hba/hbv2 装配 FHBa/v2a。

对照基线（nli-recost-w1）：8 债 × ~1,100 CPU·h bb_arb ≈ 8,800 CPU·h；本路线证书量为
~96 共享角点 + ~12 符号义务 + 2 条 1-D 曲线，**无枚举农场**。

## 关键发现（对账本/其它车道）

- **ERRATA 对 nli-rest-math-audit-w1**：FHBa/FHBv2a minimax +7.68e−3/+2.12e−3 是
  **非最优驻点**；全局 sharp = **+4.813e-3 / +1.104e-3**（v2a 余量极紧，证书要按 1e-4 级 rigor 设计）。
  其 γ4(2.52,2⁵) 浮点值有 1e-11 舍入（x1 字面量），角点证书须用精确有理 2.52=63/25。
- 两车道工具教训：golden-section 线搜索**非单调**，在 max 复合/嵌套可行域上会爬上山头；
  已两次踩（v1 罚函数、v2/v3 未保护 refine）。正解：只接受严格改进的 safeguarded 模式搜索 + 密网格多起点。
- B0 内 deltaX ≥ 144（无 CM 退化面），唯一函数折面 y1=2.52 —— 「逐片凹性」只需切一刀。
- 96 角点对六债**恰好足够**（角点表最小 = 细化全局最小，逐位一致）；对 a/v2a 不足（内点接缝）。

## 交付物

| 文件 | 内容 |
|---|---|
| `ENVELOPE.tsv` | 3+2 支撑面、适用 d 区间、支配关系、逐债余量(mpf+iv)、FHB 接缝结构、采样覆盖记录 |
| `CANDIDATE_POINTS.tsv` | 96 点 × (6 特征 + 8 债 margin + 3 支 max-margin)，orbit 列 + 60 轨道摘要（表头） |
| `B0_MASTER_PROPOSAL.md` | 母定理草案（hL1/L3/L5 + hbb + hba/hbv2 + junk）、归约矩阵、义务清单、接口、ERRATA |
| `scripts/` | calibrate.py+restcore.py（评测器+pin）、b0lib.py（γ3f 直组+bridge 交叉验证）、b0scan/b0refine2/b0seam2d/3/4/b0env/b0points/mkdeliv.py |
| `logs/` | calibrate.log（12 pin 全过）、scan.json（421,875 点）、refine2.json、seam3/4.json、points96.json |

## 复现

```bash
cd /tmp/b0-joint-envelope-w1/scripts
python3 calibrate.py            # 12 pins（须 FAILS: none）
python3 pin_g3.py               # gamma3f 直组 vs 在树桥 7e-15
python3 b0scan.py               # stage A: 421,875 点扫描 → logs/scan.json
python3 b0refine2.py            # stage B: mpf 细化 + iv 包围 → logs/refine2.json
python3 b0seam3.py && python3 b0seam4.py   # FHB 接缝（单调模式搜索 + 边界扫描）
python3 b0env.py                # 包络 bin + 守卫集 d 域
python3 b0points.py             # 96 点 + 轨道 → logs/points96.json
python3 mkdeliv.py              # 生成两份 TSV
```

## UNRESOLVED

1. 全部 margin 为数值 ESTIMATE；全局最小依赖「角点最小 + 逐片凹/单调」的符号义务
   （g4-hessian-scout-w1 未回）——若某目标非凹，需退回子盒细分（Bernstein），余量会摊薄。
2. FHBv2a 两支归约 margin +1.66e-3（sharp +1.10e-3）量级紧：曲线证书需 ≥5 位有效数字 rigor，工作量略高于 FHBa。
3. η 边界曲线证书的 Lean 工程量未实测（本车道零 Lean）；备选多面体松弛路线的切段数未探。
4. QITNPEA1 六条盒形不同，本包络不直接覆盖（已列下一组候选，未展开）。

## 纪律声明

零 Lean 编译 / lake build / 地图仪器；主仓 tracked 零改动（未 commit）；Python nice -n 19、
并发 ≤1（各后台任务串行）；CPU ≈ 0.2 h ≪ 6 CPU·h 限额；无伪造：所有 iv 标局部、全局最小标 ESTIMATE。
