# DELIVERY — lane `829-proof-replay-w1` (2026-12-04)

## 任务与结论(TL;DR)

任务书:把 829 M4b 单叶的内核成本从「内核执行 Bool checker」改为
「外部/Meta 不受信任计算 + 节点级证明重放」,探索 Phase-2 单叶
45.15 s → 4 s 级(不把 10× 当预设结论)。

**结论(实测,非外推)**:

1. **架构成立且已验证**:Replay 引理层(957 行,RC=0,全标准三)+
   不可信 Lean emitter + 生成证书文件;内核不再执行 checker(Taylor/
   舍入/guard 逻辑零内核执行),逐节点检查 QR 级交叉积 Int 证书;
   终端定理是**语义 enclosure**(`∀ x ∈ leafBox.set, C.mem (…denote x)`),
   不是 `checkLeafS = some` 的 Bool 等式。
2. **垂直切片全绿**:`gExpr 0 0` + `hExpr 0 0 0` 两个真实 AST + 其全部
   原子树(fuel-3 Taylor,88 原子定理,2007 证书):**wall 13.16 s /
   6.9 GB**(import 4.6 + elab ≈4.8 + kernel ≈3.8),axioms 标准三,
   负控 5 件篡改全部内核拒绝。
3. **4 s 全叶目标:当前粒度下不可达,定量原因已定位**——每证书
   elab+kernel ≈ 2-4 ms(证书比微基准的裸 mulCert 肥:Taylor radSum
   12 因子积、prod6 幂积),全叶 ~3-4 k 证书 ⇒ ~10-20 s 内容时间 +
   4.6 s import;且 AST 链的每节点 `by decide +kernel` elab 开销
   ~1 ms/节点。要再降需:(a) 证书瘦身(符号快捷 2-比较 mul、链级
   单 decide);(b) Prog/master-theorem 反射(消 per-node elab);
   (c) 组装镜像我层(guard/dih/g2/v)——见 Evidence §6。
4. **NormNum/IsRat 路线定量死刑**:256-bit 位宽下 ~4.2 s/节点
   (Rat gcd 归一化主导)——微基准 B3。

## 交付物(快照 `~/c17_backup/lane_snapshots/829-proof-replay-w1/`)

| 件 | 内容 |
|---|---|
| `src/Replay.lean` | 引理层:8 比较证书+soundness;mem_{mul,mul_pos,add,sub,neg,inv,sqrt,inter}_of_cert;powIV/pow/prod6/pevCertB/radSum/taylorCertB;mem_taylor_of_cert(NLI6.taylor2N_upper/lower 胶);mem_atom_of_cert。**RC=0,全标准三** |
| `src/Slice.lean`(生成) | 垂直切片:88 原子定理 + 2007 证书 + 2 AST 链 + denote 桥。**RC=0**,13.16 s/6.9 GB |
| `src/FullH2.lean`(生成) | h2 全阶段重放(90 AST:9 rho 族 + 18 gExpr + 63 hExpr + 全原子树)——状态见 §FullH2 |
| `src/Emit.lean` / `Emit2.lean` | 不可信生成器(#eval;v3.5 切片版 / v4 全 h2 版:值缓存 + 具名表/链) |
| `src/NegCtlR.lean` | 负控 5 件(错端点/缩区间/丢 guard/错节点/错系数)全部内核拒判,RC=0 |
| `src/Census.lean` | 普查探针:box 126 原子评估/483 项;pt 84/351;h2 侧 870 AST 子项 |
| `bench/` | 微基准 5 臂 + 生成器(B0-B3:现行 1.7 ms vs 证书 0.5 ms vs NormNum 4.2 s/节点) |
| `PARITY_CARD.md` / `Evidence.md` / `PROGRESS.md` | 卡片/证据/过程 |
| `logs/` | 全部编译日志(含 /usr/bin/time -l) |

## 复现

```
cd /tmp/829-proof-replay-w1
bash compile_wait.sh Kepler.Text.TaylorSecond.Hess829.Replay   # 引理层
bash rerun_emit.sh          # emitter v3.5 + Slice + SliceSkip
bash run_fullh2.sh          # Emit2 + FullH2
# 负控/普查:见 scripts/ 内 guard 门控单文件编译
```

池:829-hessian-dag-w1 池的 `cp -Rc` CoW 克隆(0 symlink;Hess829 30
oleans 在内);Lean 4.32.2;岛协议单文件;guard ≤3 lean/RSS≤24 GB/pressure<2
(全程与 lp-dat-fleet 3-lean 共存,所有编译等槽)。

## 信任口径

- 零新 `axiom`/`sorry`/`admit`/`native_decide`(全源 grep 可复核);
  `#print axioms`:Replay 引理层、slice 定理、负控全部 ⊆ 标准三。
- emitter(#eval)不受信任:错端点/缩区间/丢 guard/错节点/错系数 ⇒
  证书 decide 为 false ⇒ 定理不可证(负控实测)。
- 主仓 tracked 零改动;f2F/原陈述不动;patch 为纯新增
  (`lean/Kepler/Text/TaylorSecond/Hess829/Replay.lean` 一件入池候选;
  生成文件是数据产物,是否入仓由编排者定)。

## FullH2(h2 全阶段重放,实测)

- 生成:Emit2(v4:值缓存 + 具名表/链)#eval 秒级;FullH2.lean
  **2.77 MB / 4258 证书 / 130 原子定理 / 90 AST 定理**(63 hExpr 槽 +
  18 gExpr + 9 rho 族;box 原子全燃料树)。
- 编译:**RC=0,wall 24.63 s / 峰值 7.5 GB**(import 4.6 + elab ≈12.6 +
  kernel ≈7.5);`slice_h_0_0_0_den` axioms = 标准三;0 错误。
- 对比:Phase-2 全叶 45.15 s,h2 份额 ≈25–29 s ⇒ h2 阶段 wall
  ≈1.0–1.2×(边际);CPU 口径(user+sys 93 s)劣于 Phase-2 单线程
  decide——wall 优势部分来自 elab 并行。**4 s 目标未达到**;瓶颈 =
  elaboration/解析(≈3 ms/证书),非内核算术(1.75 ms/证书且可再瘦)。
- 路线判定与后续杠杆(Prog 反射、证书瘦身、装配镜像)见 Evidence §6。
