# DELIVERY — cases-swap-p0-w1（Cases 层置换 P0 试点）

车道：`cases-swap-p0-w1`（2026-11-19 用户批准「启动 p0」）。范围纪律遵守：只做
CQITNPEAx3725403817（CQITNPEA 3725403817）这一棵树；无 P1/P3 滚动。工作区
`/tmp/cases-swap-p0-w1/`（岛池复制式，0 symlink，PR-36/9 审计通过）。

## 一句话

2,777 模块 / 1,996,635 行 / 964,984 叶的 G4 重放树置换为 **3 张 x-空间 Bernstein
证书 + 416 行 arctan 桥**，共 46,990 行（−97.65%），`CQITNPEAx3725403817_pos`
同签名重证，`#print axioms` = 恰标准三；消费者零感知。

## 1. 新旧行数对照（wc -l，岛池实测）

| 件 | 旧 | 新 |
|---|---|---|
| 顶层 `CQITNPEAx3725403817.lean` | 2,809 | 416（桥 + 查表消费） |
| `Shard1..2775.lean` | 1,993,793 行 / 2,775 文件 | **整删**（清单见 §4） |
| `Base.lean` | 33 | 33（**字节不动**，不在 patch 里） |
| `CertA.lean`（96 系数，(2,1,1,1,1,1)） | — | 3,670（新增） |
| `CertD.lean`（729 系数，(2,2,2,2,2,2)） | — | 16,094（新增） |
| `CertP.lean`（1,215 系数，(4,2,2,2,2,2)） | — | 26,777（新增） |
| **合计** | **1,996,635 行 / 2,777 模块** | **46,990 行 / 5 模块（−97.65%）** |

侦察定标 ≈38,000 + 桥；实际 46,990（strict 角点幸存者组合每节点多 ~6-8 行 ×
1,064 节点 + 桥 416）。量级一致。

## 2. 编译验收（岛协议串行，3 槽信号量 + orch_guard，单槽单 lean）

| 文件 | RC | error | wall | 峰值 RSS | 文件尾自审计 `#print axioms` |
|---|---|---|---|---|---|
| CertA.lean | 0 | 0 | 14.5 s | 6.4 GB | peel2 / pos_of_pos_mul / certA_pos = 恰 `[propext, Classical.choice, Quot.sound]` |
| CertD.lean | 0 | 0 | 80.3 s | 11.2 GB | certD_pos = 恰标准三 |
| CertP.lean | 0 | 0 | 380.4 s | **22.2 GB** | certP_pos = 恰标准三 |
| CQITNPEAx3725403817.lean（桥） | 0 | 0 | 7.9 s | 6.2 GB | `_pos` = 恰 `[propext, Classical.choice, Quot.sound]`；两个 decide 框（arctanT1Box/halfPiBox）= 恰 `[propext]` |

合计串行 ≈ 483 s ≈ 8 分钟。**CertP 实测 22.2 GB**（侦察定标 17.2 GB——略高但
24 GB 护栏内、单槽独占、pressure<2 通过；编排者闸请按此给槽）。零 `sorryAx`、
零 native 面补丁（见 §5 diff 审计）。

## 3. 出口清单逐名核验（PR-18 闭包纪律，rg 全仓 2026-11-19 实测）

外部消费者全集 = `lean/Kepler/A2QITNPEAGlue.lean` + `lean/Kepler/Assembly.lean`
（rg `CQITNPEAx3725403817`，排除本树自身：恰这两文件命中；T11*、Text 零命中；
Shard 引用零外部命中）。

| 名字 | 消费点 | 处置 | 状态 |
|---|---|---|---|
| `CQITNPEAx3725403817MkExpr` | A2QITNPEAGlue:22/78-79（import Base + dsimp） | Base 字节不动 | ✅ 零改动 |
| `CQITNPEAx3725403817Expr` | A2QITNPEAGlue:75/98；Assembly:1426 槽前提 | Base 字节不动 | ✅ 零改动 |
| `CQITNPEAx3725403817_sem` | Base 内部 | Base 字节不动 | ✅ 零改动 |
| `CQITNPEAx3725403817Box` | A2QITNPEAGlue:97/101 | Base 字节不动 | ✅ 零改动 |
| `CQITNPEAx3725403817_pos` | **Assembly:1426**（`nliRestQITNPEA3725403817` 的具名前提槽） | 同名同签名重证 | ✅ 陈述逐字节复制（docstring + binder 行 + 结论行三分节与旧件 byte-equal，仅 `:=` 后证明体不同）；RC=0 标准三 |
| `CQITNPEAx3725403817Tree` / `_covers` / `_sub` | 旧顶层内部（rg 全仓零外部消费） | **删除** | ✅ 与 Shard 同笔删除 |
| `Shard1..2775`（含各自 `Covers` 声明） | 唯一消费者 = 旧顶层 import（同笔重写） | **删除** | ✅ 见 §4 清单 |

新增名字全部在 `Kepler.Interval.Cases.CQITNPEAx3725403817.Cert{A,D,P}` 命名空间
内部，不占用任何外部名字。`A2QITNPEAGlue.lean`、`Assembly.lean` 零改动（桥复用
其证式的方式 = 在新顶层模块内 verbatim 复制其两条 private 引理并注明出处，不是
跨文件引用，不产生任何 import 面变化）。

## 4. 删除面（git status 的 D 清单，请核对）

- `deletions.txt`：2,775 条路径（`git ls-files 'lean/.../Shard*.lean'` 生成，
  sort -V 排序），合计 1,993,793 行。首 `Shard1.lean` 末 `Shard2775.lean`。
- `git ls-files 'lean/Kepler/Interval/Cases/CQITNPEAx3725403817*'` = 恰 2,777
  （2,775 shard + Base + 顶层）——树内无其它 tracked 件。
- 预期落库后 `git status`：**D × 2,775 + M × 1（顶层）+ A × 3（CertA/D/P）**，
  Base 不出现。

## 5. patch 审计

- `patch.diff`（11.3 MB，双侧 `a/lean/... b/lean/...`，PR-26 纪律）：3 个新增文件
  （/dev/null → 内容，`new file mode`）+ 顶层重写（`@@ -1,2809 +1,416 @@`）。
  主仓 `git apply --check` **PASS**（2026-11-19 实测；patch 内容与岛池 RC=0 的
  编译件逐字节一致）。
- 2,775 项删除以 `deletions.txt` 清单交付（全内容 deletion patch 会是 ~1.4 GB
  文本，不可操作）；删除是纯路径操作，编排者 `git rm -- $(cat deletions.txt)`
  后同 commit 提交，与 patch 一笔落库。
- **零 native 触碰**：patch 中 rg `native_decide` 零命中（本家族旧面 rg 也零
  命中，侦察轨 2 已核）；585 公理面不可能出现在 diff 里（全部新文件
  `#print axioms` 恰标准三）。
- Base.lean 不在 patch 中（字节不动）。

## 6. 编排者亲跑建议（口径按 AGENTS §4：三件套替代 roots 步）

1. `git rm --quiet -- $(cat deletions.txt)`（repo 根目录执行，路径已带 lean/ 前缀）；
2. `git apply --check patch.diff && git apply patch.diff`（或先 `git add -N` 新文件）；
3. 模块级 `lake build Kepler.Interval.Cases.CQITNPEAx3725403817`（**串行单目标**，
   CertP 级峰值 22.2 GB，勿与其它 lean 并发）；
4. 岛协议独立复核（可选）：本车道四件 RC=0 日志在 `logs/`；
5. **编排者亲跑** `#print axioms`：
   - `Kepler.Interval.Cases.CQITNPEAx3725403817_pos` → 预期 `[propext, Classical.choice, Quot.sound]`；
   - `Kepler.nliRestQITNPEA3725403817`（Assembly:1424）→ 预期恰标准三（该 slot
     链上已无其它公理来源）；
   - 根面 `Final.lean:22` → 预期 585 + 标准三逐条不变（本 diff 不可能触碰 585 面）；
   - K_REACH 复跑：删 1,853,539 节点 + 新 ~4.8 万（reach 仪器为编排者专属）。
6. `.lake` 旧库存清理（编排者）：`lean/.lake/build/lib/lean/Kepler/Interval/Cases/`
   下 `CQITNPEAx3725403817/Shard*.olean`（2,775 个）与旧顶层
   `CQITNPEAx3725403817.olean` 变孤儿，直接删除；`Cert{A,D,P}.olean` 可由本车道
   岛池 `stage/Kepler/Interval/Cases/CQITNPEAx3725403817/*.olean` 回灌（与源一致，
   编译日志见 logs/），或落库后重编。

## 7. 数学摘要（细节见 Evidence.md）

- Cert-A：`deltaX4 > 0`，96 系数，精确有理 min ≈ 1.0769139（float64 侦察
  +1.076914 一致）。
- Cert-D：`deltaX > 0`，729 系数，精确 min ≈ 139.78321（侦察 +139.783 一致）。
- Cert-P：`deltaX4² − 4·t₁²·x1·deltaX > 0`，1,215 系数，t₁ = 115/8192
  （dyadic 上包络，见 Evidence §2），精确 min ≈ 0.3764990（侦察 2⁻³⁰ 包络口径
  float64 min = 0.696438，与 SCOUT.md 逐位一致）。
- 桥：evalReal = 39/25 − dihY（A2 glue 证式复刻）→ A>0 ∧ δX>0 ⇒ S>0 →
  分支 A≥S：dihY = arctan(S/A) ≤ π/4（halfPiI 框内核 decide）；分支 A<S：
  Cert-P ⇒ A/S > t₁ ⇒ arctan(A/S) ≥ arctan(t₁)（arctanPoint 框内核 decide）+
  π/2 ≤ halfPiI 框 hi → 地面有理比较闭合。两个 decide 框均为内核重算（探针只
  选参数，内核拥有数值）。
- 全部 2,040 系数 > 0 ⇒ strict 角点幸存者组合（内点首项正 + 其余非负；角点
  v = B 归约到 c2 分支 Horner 恒等式）——严格正性是必需的（A ≤ 0 时定理为假，
  详见 Evidence §3）。

## 8. 车道工具与复现

- `work/tasks_cert.py`（三任务 + 精确验证 + 发射）、`work/emit_gen.py`
  （ztg 发射器的 strict 变体）、`work/peel_core.py`、`work/bpoly.py`（ztg 原件）、
  `work/copy_closure.py`（岛池闭包复制）、`work/lane_olen.sh`（3 槽信号量岛编译）、
  `work/lane_probe.sh`（探针）。
- 复现：`cd work && python3 tasks_cert.py all`（重建+验证+发射）；
  逐件 `bash lane_olen.sh <rel> <rel.olean>`。
- 预算：1 车道日内完成（发射+验证 ~20 min，编译 4 件 ≈ 8 min 串行 + 槽轮换）。
