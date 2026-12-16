# DELIVERY — tmparams-w1 (外部精确复刻直产 `TMParams`)

> 2026-11-15。基线 `320e4cbf`（= `5f97483c` + 派单 commit），worktree
> `/tmp/tmparams-w1`。**不 commit / 不 push；仓库 tracked 文件零改动**
> （`patch.diff` 无，见 §5）。

## 1. 结果

| 项 | 结果 |
|---|---|
| triple 语义 | **已对齐**：`SqrtTMP = ⟨slo, shi, sc, o1, o2⟩` 是**按动态求值顺序消费的队列**；分支 sqrt 用 `sqrtMantissaRel(fB.lo/fB.hi/c)`（c = fB.lo−W），guard sqrt 用 representation-bound `sqrtMantissa`（sc 填 0），`o1=o2=−80` |
| 叶 0 / 657 回归 | 43/43 triples **逐项相等**（与已落库 `kParams0`/`kParams657` 文本相同）；`loBound` 的 `(m,e)` 与 Lean probe **逐位相同** |
| `arctanI` | 本表达式实际访问的 8 个区间全部与 Lean `#eval` 逐位相同 |
| 生成器 | `tools/emit_params.py`（引擎 `b/tmexact.py`，纯整数、与 `evalTMHullFill2D` 定义级同构）可产出 `TMParams` + 完整叶模块；失败给节点路径；生成后先过 in-process 内核消费者复算 |
| **内核验收** | **4/4 叶 PASS**（0/657/1/2），`checkPosTMHullC ... = true := by decide +kernel`，RC=0，**零 `error`**，axioms 见下 |
| 生成耗时 | **5.90 s/叶**（71 叶样本；Lean 镜像 333 s → **56×**），峰值 RSS 52–60 MB |
| 外推 | 6,512 叶：生成 **10.7 CPU·h** + 内核 47.3 CPU·h = **~58–69 CPU·h**（镜像路线 ~650 CPU·h，9.5×）；10⁶ 叶：生成 1,644 + 内核 7,259 = 8.9–10.5k CPU·h |

`#print axioms` 原文（四叶相同形状）：

```
'tskaJXY_xllipls_leaf0_check'   depends on axioms: [propext, Quot.sound]
'tskaJXY_xllipls_leaf0_pos'     depends on axioms: [propext, Classical.choice, Quot.sound]
'tskaJXY_xllipls_leaf657_check' depends on axioms: [propext, Quot.sound]
'tskaJXY_xllipls_leaf1_check'   depends on axioms: [propext, Quot.sound]
'tskaJXY_xllipls_leaf2_check'   depends on axioms: [propext, Quot.sound]
（各 `_pos` 均为标准三）
```

内核 wall/RSS：26.77/25.89/25.96/25.91 s，10.06–10.08 GB。4/6 次预算。
原始日志 `logs/Leaf{0,657,1,2}Gen.log`。

## 2. 交付物（均在快照内）

| 文件 | 内容 |
|---|---|
| `tools/emit_params.py` | 生成器 CLI：`(AST, box) → TMParams`（+ 可选完整叶模块）；`--no-verify` 跳过复算 |
| `tools/bench_gen.py` | 生成耗时定标（只生成不编译），输出 CSV |
| `b/tmexact.py` | 逐位精确复刻引擎（`Dyadic`/`DInterval`/`sqrtMantissa(Rel)`/`arctanI`/TM 规则/`evalIParams`/`evalFill2D`/`evalTMHullD2C` 镜像/`blame_path`） |
| `b/test_triples.py` | Phase-0 回归：叶 0/657 triples 与落库值逐项比对 + 内核复算 oracle |
| `out/params{0,1,2,657}.lean` | 生成的 params + box 定义 |
| `out/TskXLLIPLSAtan1Leaf{0,1,2,657}Gen.lean` | 直接送 `lake env lean` 的叶模块（含 `#print axioms`） |
| `logs/Leaf{0,657,1,2}Gen.log` | 内核 RC/wall/RSS/axioms 原文 |
| `logs/bench_gen{20,50}.log`, `logs/extrap.txt` | 定标与外推 |
| `logs/ProbeArctanI.{lean,log}` | `arctanI` 逐位对照探针 |
| `VALIDATION.md` | 完整验证报告（语义/保真/生成器/内核/定标/风险） |
| `Evidence.md` | 机器证据原文 |
| `STATUS.md` | 状态板 |

`b/` 另含背景资产副本（`tm.py`、`parse_expr.py`、`mk_leaf_module.py`、`RECON.md`、
`CALIB2.md`、`scan_full.tsv`）与落库样张 `TskXLLIPLSAtan1Base.lean`、
`TskXLLIPLSAtan1Leaf{0,657}.lean`。

## 3. 用法（编排者复验）

```bash
# 1) Phase-0 回归（约 35 s，纯 Python）
python3 -I ~/c17_backup/lane_snapshots/tmparams-w1/b/test_triples.py /tmp/tmparams-w1

# 2) 生成 + 复算（约 12 s/叶）
python3 -I .../tools/emit_params.py --expr /tmp/tmparams-w1/lean/Kepler/Interval/Cases/TskXLLIPLSAtan1Base.lean \
  --cert ~/c17_backup/lane_snapshots/tskajxy-tm-w1/certs/full.cert.json --leaf 0 \
  --out out/params0.lean --module /tmp/tmparams-w1/lean/Kepler/Interval/Cases/TskXLLIPLSAtan1Leaf0Gen.lean

# 3) 内核验收（单 lean，nice -n 19；依赖主仓已建 olean，不跑 lake build）
cd ~/repos/kepler-conjecture-lean4/lean && \
  /usr/bin/time -l nice -n 19 lake env lean /tmp/tmparams-w1/lean/Kepler/Interval/Cases/TskXLLIPLSAtan1Leaf0Gen.lean
```

## 4. 剩余风险（详见 VALIDATION §6）

1. 内核仍是瓶颈（6,512 叶 47.3 CPU·h；10⁶ 叶 7.3k CPU·h）。
2. `sqrt` fallback 的队列占位（placeholder）在 51 叶样本中未触发；全盒扫描 0 FAIL，
   该路径只是保险，且发射前有复算 oracle 兜底。
3. 样本 `salv = 0`（与既有定标一致）；若将来出现 div2 salvage 叶，应收紧为
   `checkPosTMHullD`。
4. 生成器是**不受信工具**：叶模块的 `decide +kernel` 是唯一证书；叶陈述未改。
5. 复刻与 `320e4cbf` 的 CertTM/CertTMDiv2/Trans/Div/Sqrt/Expr 定义绑定；定义变更需重新对表。

## 5. patch.diff / 入库建议

- 本单**未改仓库任何文件**，故无 `patch.diff`；生成器不进可信基。
- 若后续要入库：建议把 `b/tmexact.py` + `tools/emit_params.py` 移到
  `pipeline/interval/emit_tmparams.py`（单文件合并，保留“untrusted tool”头注），
  `b/test_triples.py` 作为其自检入口；不触碰 CertTM/CertTMDiv2/`checkPosTMHullC`
  语义、不改叶陈述、不新增公理。
