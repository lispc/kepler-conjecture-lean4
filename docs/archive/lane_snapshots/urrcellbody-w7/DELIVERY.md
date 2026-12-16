# urrcellbody-w7 DELIVERY — URRPHBZ2（PA13:361）sorry → 真证

- 基线 HEAD：`3903b21c`（主仓 tracked 零改动；diff 相对 `HEAD:lean/Kepler/Text/PackingAuto13.lean`）
- 交付文件：`b/PackingAuto13.lean`（= `b_wip.lean`），4422 行 / ~222 KB
- diff：`patch.diff`（单文件，纯新增 + URRPHBZ2 体 `sorry` → 主干证明）

## 内容（全部插在 FUN_AFFINE_KLEMMA 之后、SLTSTLO 节之前；另 URRPHBZ2 体替换 sorry）

- **S1 kit**（前代已就，本代修复编译错）：`p13u_dist_attains`、`p13u_erEmpty`、
  `p13u_erNotInClosed`、`p13u_erInter`、`p13u_erHull4`（最近点半径+
  段论证，忠实 marchal2.hl:697）、`p13u_cballEr`、`p13u_funcLe`、
  `p13u_voronoiList_mem_closed`、`p13u_affDimTripleLe`。
- **S2 骨架**（前代在写，本代修完）：`p13u_erHull4_vertex`（affDim=3 四集顶点壳）、
  `p13u_k0Case`、`p13u_k1Case`、`p13u_k4Case`。
- **S3 新写**：`p13u_hl_pair`/`p13u_omega2_cc`/`p13u_omega2_dist`（后部同名件的
  前置副本，因 Lean 不可前向引用；逐字复制仅改名）、`p13u_k3Case`（hl:561-735：
  LEPJBDJ 定 v∈{u0,u1,u2}；MXI_EXPLICIT + MHFTTZN4(u=v=mxi) 得 mxi∉span{u0,u1,u2}，
  否则 hl(trunc2)=dist u0 mxi=√2 与 <√2 矛盾；三支 FUN_AFFINE_KLEMMA + p13u_erHull4）、
  `p13u_k2Case`（hl:738-965：a=hl[u0,u1]/√2∈(0,1)；mxi,s3 ∈ voronoiList [u0,u1]
  ⇒ ∉{u0,u1} ⇒ Disjoint；双 rcone 锥 ABC_A/B + AFF_GE 楔，erInter 两层交）。
- **主干 URRPHBZ2**：BARV_3_EXPLICIT 拆 ul → subst；`by_cases v ∈ mcell`（外支
  erNotInClosed + CLOSED_MCELL）；`k = 0/1/2/3/≥4` 五路分派。

## 验收（2026-11-13 15:44 定案）

- 直编 RC=0、error 0（logs/s3_full_r2.log）。
- `#print axioms Kepler.Text.URRPHBZ2` = `[propext, Classical.choice, Quot.sound]`
  （logs/axioms_check.log，零 sorryAx）。
- `patch.diff` 相对 HEAD `3903b21c`：`git apply --check` PASS；18 个新
  `p13u_*` 私有件；唯一删除行是 URRPHBZ2 体的 `sorry`。
- 无新增 sorry/axiom/native_decide；无陈述改动（URRPHBZ2 签名逐字未动）。

## 卡点

无结构卡点。三轮编译收敛（15→2→2 / 10→6→0），全程机械雷，均已实证修复并入
Evidence.md。
