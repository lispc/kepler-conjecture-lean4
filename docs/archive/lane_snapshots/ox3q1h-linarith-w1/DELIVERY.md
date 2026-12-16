# DELIVERY — 车道 `ox3q1h-linarith-w1`（2026-11-30）

## 任务
闭合 `lean/Kepler/Nli/Assembly/Nli.lean`（基线 `088cc10c`）中 46 条 Ox 线性子债
`nliOx3q1h_n0_i0` … `nliOx3q1h_n0_i45`（`ox3q1hP25` 合取的 i=0 线性支，split_map.tsv
46 行 linear-linarith）。陈述逐字冻结；闭合 = 删除面恰好等于真证的声明。

## 结果：46/46 CLOSED，UNRESOLVED 清单为空

无一条留 sorry；无新增 axiom/sorry/admit/native_decide（patch 加行 322 行逐行扫描 0 命中）。

## 方法（复用在库真资产，零新数学）
树内已有 `lean/Kepler/Nli/Kernels/Ox3q1h/Ox3q1hLin46.lean`（车道 `ox3q1h-nogate-w1`
落库资产，tracked；只被 `lean/legacy/` 引用、不在 Nli.lean 闭包内）以逐字相同的
46 条合取陈述给出纯 `linarith` 真证。本车道按 §7.2 资产复用纪律，把其证明配方
**原样内联**进 Nli.lean 的 46 个证明体（Nli.lean 的 import 面不动、陈他不编号改动）：

```lean
:= by
  intro y1 y12 y23 y34 y41 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hmn := Kepler.NliBanks17.nb17_hminus_bounds   -- 1.23175 ≤ hminus ≤ 1.23176（树内真证，NliBanks17:179）
  have hcon : h0 = (1.26:Real) /\ hplus = (1.3254:Real) := ⟨rfl, rfl⟩
  have hp : (3.14159265358979323846 : Real) < Real.pi /\
      Real.pi < (3.14159265358979323847 : Real) := ⟨Real.pi_gt_d20, Real.pi_lt_d20⟩
  linarith [hmn.1, hmn.2, hcon.1, hcon.2, hp.1, hp.2]
```

- `nb17_hminus_bounds` 经 Nli.lean 直接 import 的 `NliBanks18`/`NliSqrt8` 传递可见
  （全名引用，无 import 面改动）。
- 证书余量：Lin46 文件头精确分数审计（Fraction 全 46 正、最小 1.4156e-7，conjunct #100），
  本车道用 π 夹逼宽度 1e-20 + hminus 界宽 1e-5，同一配方 Lin46 olean 在同一池/同一
  4.32.2 工具链已编译在库（`pool/Kepler/Nli/Kernels/Ox3q1h/Ox3q1hLin46.olean` 存在）。
- 22/7 级粗界不可用（会吃掉余量，实测 i0 证书转正），必须 d20 夹逼 —— 与 Lin46 选型一致。

## 逐条结果表（46 行；行号 = 基线 / 车道改后文件）

| 子债 | 基线行 | 新行 | 结果 | 证明 | 证据 |
|---|---|---|---|---|---|
| nliOx3q1h_n0_i0 | base:1657 | new:1657 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i1 | base:1672 | new:1678 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i2 | base:1687 | new:1699 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i3 | base:1702 | new:1720 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i4 | base:1717 | new:1741 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i5 | base:1732 | new:1762 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i6 | base:1747 | new:1783 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i7 | base:1762 | new:1804 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i8 | base:1777 | new:1825 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i9 | base:1792 | new:1846 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i10 | base:1807 | new:1867 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i11 | base:1822 | new:1888 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i12 | base:1837 | new:1909 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i13 | base:1852 | new:1930 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i14 | base:1867 | new:1951 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i15 | base:1882 | new:1972 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i16 | base:1897 | new:1993 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i17 | base:1912 | new:2014 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i18 | base:1927 | new:2035 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i19 | base:1942 | new:2056 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i20 | base:1957 | new:2077 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i21 | base:1972 | new:2098 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i22 | base:1987 | new:2119 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i23 | base:2002 | new:2140 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i24 | base:2017 | new:2161 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i25 | base:2032 | new:2182 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i26 | base:2047 | new:2203 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i27 | base:2062 | new:2224 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i28 | base:2077 | new:2245 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i29 | base:2092 | new:2266 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i30 | base:2107 | new:2287 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i31 | base:2122 | new:2308 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i32 | base:2137 | new:2329 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i33 | base:2152 | new:2350 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i34 | base:2167 | new:2371 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i35 | base:2182 | new:2392 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i36 | base:2197 | new:2413 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i37 | base:2212 | new:2434 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i38 | base:2227 | new:2455 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i39 | base:2242 | new:2476 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i40 | base:2257 | new:2497 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i41 | base:2272 | new:2518 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i42 | base:2287 | new:2539 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i43 | base:2302 | new:2560 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i44 | base:2317 | new:2581 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
| nliOx3q1h_n0_i45 | base:2332 | new:2602 | CLOSED | linarith 证书（nb17 界 + π d20 夹逼，标准三） | probe_axioms.log |
## UNRESOLVED 清单

（空）

## 交付物
- `patch.diff`：相对基线 `088cc10c`，单文件 `lean/Kepler/Nli/Assembly/Nli.lean`，
  46 hunks，每 hunk 恰 1 删（行尾 `:= sorry`）+ 7 增（陈述行 `:= by` + 配方 6 行）；
  patch 头双侧 `a/lean/... b/lean/...`。
- `GATE.md`：四闸证据全录。
- `logs/`：`compile_nli.log`（岛编译全输出）、`probe_axioms.log`（47 行 #print axioms）、
  `status.txt`（时间线）、`statement_freeze.tsv`（46 行陈述前后 SHA256 对照全 EQUAL）、
  `freeze_check.out`（全文件级冻结证明：非目标 4193 行逐行相等）、
  `patch_hunk_verify.out`（patch 级逐 hunk 冻结证明）、`scripts/`（复现脚本 + 探针源）。
- `SHA256SUMS`。

## 纪律声明
- 主仓 tracked 文件零改动（`git status --porcelain` = 0）。
- 池复制式（`cp -R`，无 symlink；`find <池> -type l | wc -l` = 0）。
- ≤1 lean 进程（orch_guard GUARD_LEAN_MAX=1，guard_wait 起编译）；禁 `lake build`；
  编译脚本无 `exec`、带 PPID 自检。
- 永不超时；长任务 checkpoint = `logs/status.txt`。
