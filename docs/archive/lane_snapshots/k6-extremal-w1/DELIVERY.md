# k6-extremal-w1 交付（DONE）

- 车道：`k6-extremal-w1`（VASYYAU 闸族战役 / K6 第一刀）
- 基线 HEAD：`e01fab51dbdedcaaa17dc66d00670efd9347d12a`（`b/START_HEAD.txt`）
- 唯一改动文件：`lean/Kepler/Text/LocalAuto32.lean`（`patch.diff`，+115 / −6）
- 结论：**两件全部真证、标准三**：必交 `EXTREMAL_SCS_4M6_p32`（:993）+
  余量件 `BB_4M6_IMP_scs_4T3_p32`（:1054）。陈述一字未动，零新增
  `axiom/sorry/admit/native_decide`；删除面 = 恰 2 条 `sorry`（+ 各自 2 行 NEEDS 注记）。
  新增 import 仅 `Kepler.Text.VasMasterKit`（无环：VasMasterKit/其闭包均不 import LA32）。

## 1. 定理状态

| 定理 | HOL | 状态 | 探针 |
|---|---|---|---|
| `EXTREMAL_SCS_4M6_p32`（LA32:993） | MIQMCSN.hl:1855-1990 | **PROVED**（原 `sorry`） | `[propext, Classical.choice, Quot.sound]` |
| `BB_4M6_IMP_scs_4T3_p32`（LA32:1054） | MIQMCSN.hl:1992-2029 | **PROVED**（原 `sorry`，余量件） | `[propext, Classical.choice, Quot.sound]` |

消费的 kit/前置复核（同一探针，`logs/probe_ax2.log`）：
`VASYYAU_kit` / `PWEIWBZ_kit` / `TUAPYYU_kit` / `quad_nonexist_849_p16`
= 全 `[propext, Classical.choice, Quot.sound]`。

## 2. HOL 行号映射（EXTREMAL_SCS_4M6，hl:1855-1990）

1. `PWEIWBZ @ 1/@ 2/@ 3`（hl:1884-1896）：`dist(v1,v2)=2`、`dist(v2,v3)=2`、
   `dist(v3,v4)=2`；`a 1 2 / a 2 3 / a 3 4 = 2` 取 `SCS_4M6_STAND_p32`；
   `hval`=`SCS_4M6_STAND_OR_PRO_p32`、`hk=4`=`K_SCS_4M6`、`his`=`SCS_4M6_IS_SCS_p29`、
   `hb`=`SCS_4M6_BASIC`、`hdiag`=`h0_LT_B_SCS_4M6_p32` + 定理前提（对角 `cstab < dist`）。
2. 4-周期：`MMS_IMP_BBS_p28` 的 `Periodic v s.k`（`.2.1`）+ `hk` 得 `Periodic v 4`，
   `v 4 = v 0`；把 `dist(v3,v4)=2` 转成 `dist(v3,v0)=2`（HOL：`BB_VV_FUN_EQ` 路线）。
3. str 分裂（HOL hl:1907 `SET_RULE scs_is_str ... 0`）：
   - `str 0`：`VASYYAU_kit @ 0` 得 `dist(v0,v1)=a 0 1=2*h0`（hl:1907-1911）；
     `quad_nonexist_849` 取 `(v1,v2,v3,v0)`：三条 `2` 边 `h12/h23/h30`、
     `dist(v1,v0)=2*h0`、对角 `cstab < dist(v1,v3)`（`scsDiag 4 1 3`）与
     `cstab < dist(v2,v0)`（`scsDiag 4 2 0`）⇒ `False`（hl:1912-1920）。
   - `¬str 0 ∧ str 1`：`VASYYAU_kit @ 1` 得 `dist(v1,v4)=a 1 4=2*h0`（hl:1935-1939），
     `v4=v0` 后同一 quad（`(v1,v2,v3,v0)`）⇒ `False`（hl:1940-1955）。
   - `¬str 0 ∧ ¬str 1`：`TUAPYYU_kit @ 0` 得
     `dist(v0,v1)=a 0 1 ∨ dist(v0,v1)=b 0 1`（hl:1975-1978）；
     第一析取 → 同一 quad 反证；第二析取 + `b 0 1 = cstab`（`SCS_4M6_STAND_p32`）收口。
4. 对角上界：quad 的两条 `cstab ≤ dist` 由前提的严格 `cstab < dist` 加
   `scsDiag 4 1 3`、`scsDiag 4 2 0`（`unfold scsDiag; decide`）直接给出；
   与 HOL 的 `THAYTHEL_TAC ... [1;3]/[0;2]` 一致。

## 3. HOL 行号映射（BB_4M6_IMP_scs_4T3，hl:1992-2029）

- `EXTREMAL_SCS_4M6_p32 @ v` 给出 `dist(0,1)=cstab`、`dist(1,2)=2`、
  `dist(2,3)=2`、`dist(3,0)=2`。
- `MMS_IMP_BBS_p28` 给 `BBsV39 scs4M6' v`：annulus（`.1`）、`Periodic`（`.2.1`）、
  逐点 `a ≤ dist ≤ b`（`.2.2.1`）、`ConvexLocalFan`（`.2.2.2`）。
- `scs4T3` 表逐点核对：`funlist_mod_p32` 把 `a/b i j` 折到 `i%4, j%4`，
  `periodic_mod_eq_p23` 把 `dist(v i)(v j)` 折到残类，`interval_cases` 枚举 16 类，
  `simp [scs4T3, mkUnadornedV39, funlistV39, psort, assocdV39, dist_self, ...]` 用
  极值距离事实（两方向）逐一收口；对角 `b` 上界 `6` 由 `scs4M6'.b 0 2 / 1 3 = 6`
  从 `hBB` 转移。第四分量 `k ≤ 3 ∨ CLF` 走 `Or.inr`（`k = 4` 时 `resolve_left`）。
- 依赖：无 `sorry` 的 kit/前置；`K_SCS_4T3_p32`（LA32:342，`rfl`）。

## 4. 编译 / 探针（机器证据）

命令（岛协议，同一时刻 1 个 lean，`nice -n 19`，guard_wait 通过）：

```
cd ~/repos/kepler-conjecture-lean4/lean
LP=$(lake env printenv LEAN_PATH)
LEAN_PATH="$LP" lean -R /tmp/k6ext-w1-wt/lean -o /tmp/k6ext-w1-out/LocalAuto32.olean \
  /tmp/k6ext-w1-wt/lean/Kepler/Text/LocalAuto32.lean
```

| 编译 | RC | error | `declaration uses \`sorry\`` | 备注 |
|---|---|---|---|---|
| 起点（`b/LocalAuto32.lean.start` 独立副本） | 0 | 0 | **60** | 基线，81 warn |
| 仅 EXTREMAL | 0 | 0 | 59 | — |
| **最终（两件）** | **0** | **0** | **58** | 7.82 s / peak RSS 6.04 GB |

- 删除面 = 60 − 58 = **2**，恰等于已闭件数（`EXTREMAL_SCS_4M6_p32`、
  `BB_4M6_IMP_scs_4T3_p32`），无附带删除。
- in-file 探针 `b/LocalAuto32_probe.lean`（交付副本 + 文末 `#print axioms` ×2）：
  RC=0 / error 0 / sorry-decls 58（`logs/compile_infile_probe.log`）：

```
'Kepler.Text.EXTREMAL_SCS_4M6_p32' depends on axioms: [propext, choice, Quot.sound]
'Kepler.Text.BB_4M6_IMP_scs_4T3_p32' depends on axioms: [propext, choice, Quot.sound]
```

- 新 olean 探针（symlink farm 镜像主仓 `Kepler/` + 本车道新 `LocalAuto32.olean`，
  `logs/probe_ax2.log`）：两件 + `VASYYAU_kit`/`PWEIWBZ_kit`/`TUAPYYU_kit`/
  `quad_nonexist_849_p16` **6/6** = `[propext, Classical.choice, Quot.sound]`。

## 5. 根面（未装池，探针读主仓旧 olean）

```
cd <main>/lean && lake env lean Kepler/Final.lean > logs/rootface.raw.log 2>&1
md5 -q logs/rootface.raw.log = 246e952cde4498a802ca0aabe6842d79   ← 与基线逐字节同
589 行 = 585 native_decide + sorryAx + [propext, Classical.choice, Quot.sound]
```

（rc=0，6.94 s，maxRSS 10,834,722,816 B；`logs/rootface.time.log`。）

## 6. patch 与禁项

- `patch.diff` 基 = 本 worktree HEAD `e01fab51`；md5 `3768d72bd2064b134b18205a23f29181`，
  145 行，`lean/Kepler/Text/LocalAuto32.lean` +115 / −6。
- 独立 clean-tree 检查（临时 git 仓，起点文件 = `HEAD:lean/Kepler/Text/LocalAuto32.lean`）：
  `git apply --check -p1` **RC=0**；apply 后与 worktree 文件 `diff -q` **相同**。
  worktree 侧 `git apply --check --cached -p1`（index=HEAD 干净态）亦 **RC=0**。
- 新增行禁项扫描 `axiom|admit|native_decide|sorry`：**全 0**。
- import 增量：仅 `import Kepler.Text.VasMasterKit`（+1 行，VasMasterKit 已含
  `Kepler.Text.LocalAuto16`，`quad_nonexist_849_p16` 经其可见，无需再加 import）。
- `LocalAuto32_probe.lean` 为 worktree 内**未跟踪探针副本**，不在 patch 中。
- **主仓 HEAD 前进说明**：交付时主仓 HEAD 已从 `e01fab51` 前进到
  `2de5d212`（`a7a8d525` 文档 + `1115058e` LA19 hex 塔基；均未触
  `lean/Kepler/Text/LocalAuto32.lean`）。已用当前 HEAD 的 LA32 blob 做
  fresh-repo `git apply --check -p1` = **RC=0**；patch 无需 rebase 即可落库。

## 7. UNRESOLVED

- 本车道范围内 **无**。文件内其余 58 条 `sorry`（4M7/4M8/arrow 等）不在本单范围，
  未触碰。
- 说明：`EXTREMAL` 的 NEEDS 注记按既往惯例随 `sorry` 一并删除（共 4 行注释），
  属删除面记录项，非陈述/定义改动。
