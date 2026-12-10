/-
LocalConcl — ASSEMBLY file for the `Kepler.Text.LocalAuto1.lean` appendix
registry: every sorried `*_concl` interface statement is matched against its
downstream proved twin in `LocalAuto2-38`, and dischargeable ones are bound
here as `<name>_discharged : <statement>`.

LocalAuto1 cannot import the discharging waves (import cycle), so the
binding happens here: this file imports the LocalAuto waves and re-exposes
the discharged contracts under their registry names with the `_discharged`
suffix.

LEDGER (LocalAuto1 sorried `*_concl` interface statements: 90)

  Re-swept 2026-09-19 against LocalAuto2-38 (all upstream fill waves,
  incl. LA17 master EYYPQDW_p17, LA12 prop_equ/YXIONXL3 chain, LA27
  unadorned_MMs/HXHYTIJ twins, LA34 V3_DEFOR tower, LA29 SCS_*_IS_SCS,
  LA36 SCS_*_IS_TRI_STABLE, LA25 ZITHLQN_CASE_4/5/6, LA20 OEHDBEN).

  Re-swept 2026-09-20 (assembly desk): every one of the 74 blocked entries
  re-verified against the current upstream source, line-by-line. ZERO new
  discharges landed this round -- the 2026-09-19 sweep had already captured
  the fill waves' `*_concl` twins, and the newest 2026-09-20 upstream gains
  (XWNHLMD master+kernel, TBRMXRZ1, VPWSHTO_PRIME, the OEHDBEN pair, the
  CUXVZOZ/CJBDXXN p21 pair, QKNVMLB3_p35, LA3's build repair) are all
  proved-but-unbridgeable; see the per-item notes in (d) below and the
  per-module dispatch map in SWEEP NOTES. LocalAuto3 now builds again
  (caveat (2) lifted), but LA5/6/10/35 host no dischargeable twins.

  ASSEMBLY WAVE 2026-09-21 (skeleton propagation; strategic note): the
  assembly mode changed the discharge contract.  A concl exit entry is now
  wired by DIRECTLY APPLYING its upstream twin -- even when the twin's proof
  still contains a bare `sorry` -- so that the `sorryAx` axiom flows along the
  proof term and the main theorem's reachable debt graph really expands.
  Wires are marked WIRE, non-bridgeable shapes stay as explicit `sorry`
  holds marked HOLD (with the precise reason).  Twins that consume the opaque
  terminal-bank Prop `main_nonlinear_terminal_v11` take it as an explicit
  hypothesis; the consumption layers (`localconcl_wire_capstone_w1`/`w2`,
  `JEJTVGB_p16_discharged`) already hold it and pass it down -- no anchor.
  (ERRATA 2026-11-12: the former `mnt11_anchor` skeleton sorry is deleted and
  the nine terminal-bank wires take `(hmn : main_nonlinear_terminal_v11)`.
  Cone sorry −1.)
  (ERRATA 2026-11-06: the p21 twins used to need a second anchor
  `p21_anchor : mainNonlinearTerminalV11_p21`; after the `p21-anchor` DEF-FIX
  charter that Prop is *defined* as `main_nonlinear_terminal_v11`, so the wires
  pass their own `_hmn` and the anchor was deleted.  Cone sorry −1.)

    WIRE (real proof term, debt = twin's axioms; bank hypothesis passed in): 69
      (body census = the 16 classic discharges + 53 assembly wires)
    HOLD (explicit `sorry`, reason recorded): 21 (body census)
      = (a) 5 no-twin + (b) 11 circular re-export + (c) 5 non-bridgeable
    RECONCILIATION (SF-87 audit of the count block): the 2026-09-21
      baseline recorded WIRE 62 / HOLD 28, but four of its 28 ((d)
      OEHDBEN/TBRMXRZ1/VPWSHTO/XWNHLMD) had been rebased onto twin bodies
      by the SF-63/69/71/73 statement-fix waves without this block being
      updated -- the pre-SF-87 body census was already 66/24.  This wave
      WIRES the QKNVMLB trio: 28 -> 25 on the ledger convention = 24 -> 21
      on the body census (the only convention-consistent delta is -3).
    TOTAL: 90/90 registry contracts exposed at this exit.

  ASSEMBLY WAVE 2026-11-01 (SF-87, lane la35-access-wb1; the QKNVMLB
    slicing trio leaves the HOLD ledger): LA1's registry concls were
    rebased onto the corpus original form (SF-64/65/66 fixed the index
    convention `vv (i % s'.k + p % s.k)`; SF-87 completes the reshape by
    restating the QKNVMLB2/3 half-slice realisation pair as the corpus
    two-equation form `scsHalfSliceV39 s p q d' mkj = s'` /
    `scsHalfSliceV39 s q p d'' mkj = s''` (QKNVMLB.hl:5523/:5524 and
    :10665/:10666) instead of the `(s', s'') = scsSliceV39 ...` tuple
    slot -- the two shapes are inter-derivable via the `scsSliceV39` def +
    `Prod.mk.injEq`, so the restatement is content-preserving; the W-E
    mod-boundary probe (`vvAppendix_ne_vvCorpus`, lane la35-access-we1)
    supplies the machine evidence that the OLD appendix index form
    `vv ((i+p) % s'.k)` was the right thing to abandon).  This exit now
    WIRES all three against the proved LA35 twins (import of
    `Kepler.Text.LocalAuto35` added):
      QKNVMLB1 <- LocalAuto35.QKNVMLB1_p35 (LA35:31426; sorry-free body),
      QKNVMLB2 <- LocalAuto35.QKNVMLB2_p35 (LA35:31654; sorry-free body),
      QKNVMLB3 <- LocalAuto35.QKNVMLB3_p35 (LA35:33360; via
        QKNVMLB3_LE4/Eq4_p35, both proved through `tausplit_le4`).
    Debt (measured 2026-11-01, `#print axioms` at this exit + against the
    LA35 olean): QKNVMLB2/QKNVMLB3 wires are FULLY CLEAN
    (`[propext, Classical.choice, Quot.sound]` -- the tausplit_le4
    assembly closed their faces; the recon-era "all three polluted"
    expectation is superseded).  QKNVMLB1's wire carries `sorryAx`
    inherited from the twin's LE4 branch: `QKNVMLB1_LE4F_p35` (sorryAx)
    <- `TECOXBMv2_p35` (sorryAx) <- the sectorTri/pmPlaneCrowding chain
    (LA35 bare sorry at :7583; `QKNVMLB1_EQ4F_p35` is already clean) --
    the debt has that single known root and self-clears when W-A (pm12)
    closes it.

  ASSEMBLY WAVE 2026-09-21 II (skeleton propagation into the (a) class):
    four of the eleven (a) entries have PROVED HOL originals that had never
    been restated on the Lean side; their owning modules are now carrying
    faithful skeleton restatements and this exit wires them:
      OTMTOTJ1 <- LocalAuto24.OTMTOTJ1  (verbatim; OTMTOTJ.hl:1156),
      OTMTOTJ2 <- LocalAuto24.OTMTOTJ2  (verbatim; OTMTOTJ.hl:1169),
      OTMTOTJ3 <- LocalAuto24.OTMTOTJ3  (verbatim; OTMTOTJ.hl:1500),
      OTMTOTJ4 <- LocalAuto24.OTMTOTJ4  (verbatim; OTMTOTJ.hl:1520).
    (The earlier scan's OTMTOTJ1-4 hits in LA16/23 were the same-shaped
    hypothesis arrows of `JEJTVGB_case_breakdown_p16/_p23`, not twins; the
    owners are LA24 = OTMTOTJ.hl.)

  ASSEMBLY WAVE 2026-09-21 III (two more (a) entries with PROVED HOL
    originals): the owning-module twins landed and this exit wires them:
      ASSWPOW <- LocalAuto25.ASSWPOW_p25 (faithful restatement of the
        PROVED VASYYAU.hl:154 original, statement verbatim; the twin's body
        is a skeleton `sorry` — the HOL fan kit + Flyspeck-constants calc is
        not yet ported — debt flows),
      DRNDRDV <- LocalAuto22.derived_form_xrr_p22 (the twin was ALREADY in
        place: LA22:260, proved, sorry-free, the verbatim statement of the
        HOL original `derived_form_xrr`, OCBICBY.hl:766, aliased `DRNDRDV`
        at :849; no new code needed).
    Both twins are registry-INDEPENDENT proof pieces (neither is derived
    from its `*_concl` registry sorry), so neither wire is a (b)-style
    cycle.  The remaining five (a) entries stay HOLD with their
    HOL-provenance audit recorded per entry below:
      HFNXPZA / EQTTNZI1 / EQTTNZI2 / EFLYGAU / BJTDWPS -- the HOL corpus
      carries these ONLY as appendix.hl registry lets (appendix.hl:710/
        1110/1115/1500/1506); no proved lemma under these names exists
        anywhere in `lean/scripts/local/` (corpus-wide grep), so there is
        no faithful statement to restate.
        RULING 2026-09-21 IV (form audit of the five lets, done on the HOL
        reference corpus at `text_formalization/local/appendix.hl`): each
        let is a proposition-valued STATEMENT binding
        (`let X_concl = \`...\`;;`) -- neither a `new_definition` nor a
        `prove` -- i.e. book conclusions left UNPROVED upstream; they are
        genuine theorem-shaped registry entries, NOT contract mis-plants
        and NOT definitional lets.  Supporting negatives: (1) no
        HFNXPZA/EQTTNZI/EFLYGAU/BJTDWPS `.hl` proof files exist, although
        per-lemma proof files are the corpus convention (cf. QKNVMLB.hl,
        MIQMCSN.hl, UAGHHBM.hl, ...); (2) the names appear nowhere else in
        the corpus, even case-insensitively; (3) the `restriction_typ1_v39`
        / `restriction_typ2_v39` consumed by EQTTNZI1/2 are
        `new_definition`s (appendix.hl:716/719) with ZERO consumers outside
        appendix.hl -- a dead-end toolkit; (4) the nearest scs_4M7/scs_4M8
        activity, MIQMCSN.hl:1101/1521, proves stab-diag NONEMPTINESS
        (`MM_4M7_IMP_STAB_4M7`/`MM_4M8_IMP_STAB_4M8`), not the EFLYGAU/
        BJTDWPS arrows, and no `scs_arrow_v39 {scs_4M7} {scs_4M6'}` /
        `{scs_4M8} {scs_4M6',scs_3T7}` is proved anywhere; (5) the only
        other `dihV ... 2 * pi` fragments (terminal.hl:2041/2095,
        OCBICBY.hl:3036/3119) are TYPIFY/ENOUGH_TO_SHOW steps inside other
        proofs, and the k=3 lanes (JKQEWGV/UXCKFPE/XWITCCN) never mention
        `dihV`.  Verdict: class (iii) corpus-missing for all five; the
        HOLDs stand with no faithful statement available to build.

  ASSEMBLY WAVE 2026-10 (consumption upshift; lane la1concl-reroute-w1,
  blueprint la1reroute-w1 / structural finding sf78draft-w1 §9-8): the 21
  WIRE exits feeding `JEJTVGB_p16` (OTMTOTJ1-4, CNICGSF1-5, HIJQAHA,
  FYSSVEV, ARDBZYE, AUEAHEH, VQFYMZY, BNAWVNH, RAWZDIB, MFKLVDK, RYPDIXT,
  NWDGKXH, YOBIMPP, MIQMCSN) are now consumed INSIDE this file by
  `JEJTVGB_p16_discharged` + `nonlinear_imp_lp_main_estimate_p16_discharged`
  (see the block before `end Kepler.Text`), and `Kepler.Assembly` switches
  its two consumption points to the latter name.  This moves the assembly
  point one layer up: the LA1 `*_concl` registry arrows leave the e2e cone
  (their downstream `LocalAuto16.JEJTVGB_p16` chain loses its last
  consumer), while the debt graph is preserved verbatim -- same twins,
  debt flows along the proof term (the ASSEMBLY WAVE 2026-09-21 contract,
  one layer up).
  Zero new debt: the two new theorems add no proof debt of their own; the
  reachable-debt rows move from LocalAuto1 to the twins' owners
  (LA18/24/29/32/33/17 + the terminal-bank hypothesis), net +6 rows at the next
  e2e rescan (static subcone accounting 151 -> 157, blueprint §3.2).
  Acyclicity of the new edge `Kepler.Assembly -> Kepler.Text.LocalConcl`:
  zero importers of this file tree-wide + module-closure computation
  (blueprint §1.2).

  ASSEMBLY WAVE 2026-10-28 (lane la35-access-wd1; LA35-series real-proof
    supply onto the assembly point): the five CNICGSF slots of
    `JEJTVGB_p16_discharged` are refilled from real-proof donors.  The LA18
    twins' debt (`SCS_*_SLICE_*_p18` bare sorries on the LKGRQUI lane + the
    registry arrow `YXIONXL3_concl`) is replaced by `LKGRQUI_p27` instances
    proved in this file (the `wd_*` private bridge section before the
    consumption-upshift block; the ten half-slice record identities are
    PSORT/FUNLIST table bashes, HOL CNICGSF.hl route) + the clean
    `YXIONXL3_discharged`.  This is the LA35->spine consumption edge: the e2e
    cone now reaches the LA35 engine, so W-A's (pm12) closure of the
    `pmPlaneCrowding_p35` root scores at the assembly exit.  Honest debt
    note: `LKGRQUI_p27` also carries the `SGTRNAF_p27` leg
    (`XWNHLMD_MM_p26` -> `UXCKFPE*_p27` -> the LA24 `XWITCCN_CASE_*_IS_SCS_p24`
    bank), so the five refilled slots' sorried-ancestor sets are
    {pmPlaneCrowding_p35, XWITCCN_CASE_3/4/5/6_IS_SCS_p24} (measured, see the
    lane's Evidence.md reach probe), replacing the previous 2 dead-end roots
    per slot.

  Classic discharges (twin · shape status; all 16 sorry-free or wave-tainted
  as noted by `#print axioms` at the foot of this file):
    YXIONXL1_discharged  := LocalAuto12.YXIONXL1       (verbatim twin)
    YXIONXL3_discharged  := LocalAuto12.YXIONXL3       (verbatim twin; NEW
                                2026-09-19 -- LA12 now proves it in-file via
                                PROP_EQU_IS_SCS + TRANS_MMS_SUBSET)
    EYYPQDW_discharged   := LocalAuto17.EYYPQDW_p17    (verbatim twin; NEW
                                2026-09-19 -- the master Cayley-identity
                                fill wave landed)
    EYYPQDW2_discharged  := LocalAuto17 kit via shim   (NEW 2026-09-19; twin
                                had extra `s = 1 OR s = -1` antecedent; shim
                                re-derives the x3-slice continuity from
                                `MK_PLANAR_V3_DEFOR_V1_FUN_p17` +
                                `continuousAt_sqrt_upsX_mid` -- `s` is a
                                constant scalar, no sign input needed)
    EYYPQDW3_discharged  := LocalAuto17 kit via shim   (twin had extra
                                `s = 1 OR s = -1` antecedent, unused by the
                                continuity kernel; shim re-derives the v2
                                continuity from `MK_PLANAR_V3_DEFOR_V2_FUN_p17`)
    unadorned_MMs_discharged := LocalAuto27.unadorned_MMs_p27 (verbatim
                                twin; NEW 2026-09-19 -- definitional proof)
    HXHYTIJ_discharged   := LocalAuto27.HXHYTIJ_p27    (verbatim twin; NEW
                                2026-09-19)
    PQCSXWG2_discharged  := LocalAuto11.PQCSXWG2_p11   (NEW 2026-09-19; via
                                shim `mkSimplex1_eq_p11` -- post the
                                2026-09-17 deltaX5 dedup the two defs are
                                term-identical (`rfl`); `Collinear3` is
                                definitionally `Collinear R {.,.,.}`. The
                                former (d) body-mismatch blocker is void.)
    GSXRFWM_discharged   := LocalAuto33.GSXRFWM_p33    (verbatim twin)
    AUEAHEH_discharged   := LocalAuto33.AUEAHEH_p33    (verbatim twin)
    ZNLLLDL_discharged   := LocalAuto33.ZNLLLDL_p33    (verbatim twin)
    VQFYMZY_discharged   := LocalAuto33.VQFYMZY_p33    (shim: target set
                                permutation `{scs4M6', scs4T4} = {scs4T4, scs4M6'}`)
    BNAWVNH_discharged   := LocalAuto33.BNAWVNH_p33    (shim: set permutation)
    RAWZDIB_discharged   := LocalAuto33.RAWZDIB_p33    (shim: set permutation)
    MFKLVDK_discharged   := LocalAuto33.MFKLVDK_p33    (shim: set permutation)
    RYPDIXT_discharged   := LocalAuto33.RYPDIXT_p33    (shim: set permutation)

  Blocked, with reasons.

  (a) No downstream twin anywhere in LocalAuto2-38 (5; audit 2026-09-21 III):
      HFNXPZA, EQTTNZI1, EQTTNZI2, EFLYGAU, BJTDWPS.
      OTMTOTJ1-4 left this class in the 2026-09-21 II wave (faithful
      restatements `LocalAuto24.OTMTOTJ1-4` wired below); ASSWPOW and
      DRNDRDV left in the 2026-09-21 III wave (see the wave note above).

  (b) Twin is circular -- it is proved *from* the LocalAuto1 registry sorry
      itself (re-export), so a discharge would be vacuous (11):
      ZITHLQN (ZITHLQN_p25 = `ZITHLQN_concl h`; the PROVED CASE_3/4/5/6_p25
        are only BBs-realisation components, not the implication),
      WGDHPPI (left the class 2026-11-13, lane vasw0-w1: `WGDHPPI_discharged`
        wired to the proved `VasTuaKit.WGDHPPI_vaskit`; the in-place LA25
        paste is DAG-blocked, see the entry below),
      TUAPYYU (TUAPYYU_p25 = `fun _ => TUAPYYU_concl`),
      YEBWJNG (left the class 2026-11-13, lane vasw0-w1: wired to the
        proved `YebwjngKit.YEBWJNG_kit`), WKZZEEH (WKZZEEH_p25), PWEIWBZ (PWEIWBZ_p25),
      VASYYAU (VASYYAU_p25), WKEIDFT (WKEIDFT_concl_p24 = `WKEIDFT_concl`;
      the v2 `WKEIDFT`/`WKEIDFT_EQU_V2` remain sorried),
      PEDSLGV1 (LocalAuto20.PEDSLGV1), PEDSLGV2 (LocalAuto20.PEDSLGV2),
      OIQKKEP (OIQKKEP_p26 = `exact OIQKKEP_concl ...`).
      [2026-09-20: all 11 re-verified circular verbatim; VASYYAU's LA32
        mentions are NEEDS-comments only, not twins.]
      [2026-09-21 assembly wave: re-grepped every proof body -- all 11 are
        literally `..._concl` applications/re-exports (LA25:1002/1009/1264/
        1400/1543/1554/1566, LA24:144, LA20:739/819, LA26:768).  Wiring them
        would channel the registry sorry through a no-op twin; HELD at this
        exit with the cycle path recorded on each entry.]

  (c) Downstream twin exists but is itself sorried (45).  ASSEMBLY WAVE
      2026-09-21: 38 of them are now WIRED (applied directly, sorryAx
      flowing); 7 are HELD because the twin's shape demands content the
      registry concl does not carry:
      HELD -- YXIONXL2 (twin has an uncovered extra `3 < s.k` antecedent;
        isScsV39 pins only `3 ≤ s.k`, so no bridge),
      SYNQIWN (LA22 twin is a different k-general statement: different
        azim argument order, `hears`/`he1`/`he2` edge kit and
        `cstab ≤ dist (v (i+1)) (v (i+k-1))` -- none carried by the
        registry, also mnt11-consuming),
      CQAOQLR (LA16 twin consumes the combined diag form with `4*h0 < b`,
        `2 < b` on two edges and strict `a < b` on two further edges --
        the registry carries neither the 4h0 conjunct nor the strict
        edge facts; only `b = 2*h0` there),
      JLXFDMJ (LA27 twin consumes `j % s.k ∉ scsM s` while the registry
        carries `j ∉ scsM s`; the mod-transfer across the scsM boundary
        -- `i+1` unreduced at `i = k-1` -- is real work),
      LFLACKU (the ledger's LA23 twin is a DIFFERENT statement,
        `mnt11 → scsArrowV39 {scs3I1} ∅`; no twin of the registry's
        `{scs3T1} → {scs3T2, scs3T5}` exists),
      QKNVMLB1 / QKNVMLB2 (twin concludes on the index convention
        `vv (i % s'.k + p % s.k)` where the registry uses
        `vv ((i + p) % s'.k)`; conventions disagree off the mod boundary
        and `Periodic vv` does not reconcile them -- cf. QKNVMLB3).
        RULING 2026-09-21 IV: the TWIN side is faithful -- it restates the
        PROVED originals `QKNVMLB1`/`QKNVMLB2`/`QKNVMLB3`
        (QKNVMLB.hl:5223/:5522/:10665; `vv'` at :5225/:5525/:10667 is
        `vv (i MOD s'.k + p MOD s.k)`) verbatim; the REGISTRY side
        transcribes the appendix.hl:1055/1064/1075 statement-lets
        (`vv ((i+p) MOD s'.k)`), which have NO proof anywhere in the corpus
        -- the appendix form and the proved form are genuinely different
        functions (different moduli), not equable via periodicity.  The LA1
        correction is therefore deferred to the registry-refactor round
        (LA1 frozen this round); full ruling on the entries below.
        [2026-11-01 SF-87: the deferral is executed -- LA1 registry re-based
        onto the corpus form (SF-64/65/66 index + SF-87 two-equation) and
        QKNVMLB1/QKNVMLB2 are WIRED through the proved, sorry-free-bodied
        LA35 twins; (c) HELD 7 -> 5.  See the 2026-11-01 wave note above.]
      WIRED (38): XWITCCN, XWITCCN2, AYQJTMD, EAPGLE, JKQEWGV1/2/3,
      MHAEYJN (LA37 lane now BUILDS on this checkout — its twin
        `MHAEYJN_p37` is typed by the verbatim Prop-def
        `MHAEYJN_prop_p37`; caveat (5) lifted 2026-09-21),
      ZLZTHIC, UAGHHBM, LKGRQUI, ODXLSTCv2, IMJXPHRv2, NUXCOEAv2,
      PQCSXWG1, FEKTYIY, AURSIPD, PPBTYDQ, MXQTIED, AXJRPNC, RRCWNSJ,
      JCYFMRP, TFITSKC, AQICLXA, FUNOUYH (= LA20.FZIOTEF master, the
        ledger's FUNOUYH_SLICE pointer was the slice component),
      HIJQAHA, CNICGSF1-5 (now PROVED in LA18), ARDBZYE, FYSSVEV,
      NWDGKXH, YOBIMPP, MIQMCSN, BKOSSGE, YRTAFYH.
      Original (c) sweep list (2026-09-19/20; twin pointers as scanned):
      XWITCCN (LA36 CASE_3/4/5 + LA24 CASE_* all sorried; no master),
      XWITCCN2 (XWITCCN2_p27), AYQJTMD (AYQJTMD_p27), EAPGLE (EAPGLE_p27),
      JKQEWGV1/JKQEWGV2/JKQEWGV3 (LocalAuto23 twins sorried),
      MHAEYJN (MHAEYJN_p37; LA37 currently does not build, see caveat 5),
      ZLZTHIC (ZLZTHIC_p14), UAGHHBM (UAGHHBM_p30 sorried; needs the
        restriction-isScs fork not in any importable lane),
      YXIONXL2 (YXIONXL2_p33 sorried with extra `3 < s.k` antecedent;
        YXIONXL2_p13 lives on the wrong lane type `ScsV39P13`),
      LKGRQUI (LKGRQUI_p27), ODXLSTCv2 (ODXLSTCv2_p28/_p31),
      IMJXPHRv2 (IMJXPHRv2_p28; LA34's IMJXPHR_p34 master still sorried),
      NUXCOEAv2 (NUXCOEAv2_p28), PQCSXWG1 (PQCSXWG1_p11),
      FEKTYIY (FEKTYIY_p27), AURSIPD (AURSIPD_p18), PPBTYDQ (PPBTYDQ_p26),
      MXQTIED (MXQTIED_p26), SYNQIWN (SYNQIWN_p22), AXJRPNC (AXJRPNC_p26),
      RRCWNSJ (RRCWNSJ_p26), JCYFMRP (JCYFMRP_p27 + _V2/_V3_p29),
      TFITSKC (TFITSKC_p27), CQAOQLR (CQAOQLR_p16), JLXFDMJ (JLXFDMJ_p27),
      AQICLXA (LocalAuto20), FUNOUYH (FUNOUYH_SLICE, LocalAuto20),
      HIJQAHA (HIJQAHA_p29), CNICGSF1-5 (LocalAuto18 twins sorried),
      ARDBZYE (ARDBZYE_p33), FYSSVEV (FYSSVEV_p33), NWDGKXH (NWDGKXH_p32),
      YOBIMPP (YOBIMPP_p32), MIQMCSN (MIQMCSN_p32), LFLACKU (LFLACKU_p23),
      BKOSSGE (BKOSSGE_p16), QKNVMLB1 (QKNVMLB1_p35),
      QKNVMLB2 (QKNVMLB2_p35), YRTAFYH (YRTAFYH_p17, giant case tree;
        newly tracked -- was missing from the previous ledger's lists).

  (d) Twin proved (code-complete) but shape delta is not bridgeable.
      ASSEMBLY WAVE 2026-09-21: 5 remain HELD (OEHDBEN, TBRMXRZ1, VPWSHTO,
      XWNHLMD, QKNVMLB3); CUXVZOZ/CJBDXXN left this class -- their p21
      twins match the registry concls modulo the terminal-bank hypothesis, so
      they are WIRED through the wire's own `_hmn` (see the wave note).
      [2026-11-06: the former `p21_anchor` sorry was deleted -- see §anchor
      ERRATA at the top of this file.]
      [2026-11-01 SF-87: QKNVMLB3 left this class -- the registry re-based
      onto the corpus two-equation form and WIRED through the proved
      `QKNVMLB3_p35` (its `tausplit_le4` assembly closed the former
      "still-sorried Eq4/LE4 branches" blocker); 4 remain.]
      [2026-09-20: this whole class re-audited against the fresh proofs;
      every blocker below is confirmed non-derivable, with the reason:]
      OEHDBEN -- LocalAuto20.OEHDBEN/OEHDBEN_PRIME are now PROVED but (i)
        consume `main_nonlinear_terminal_v11` (opaque registry Prop, not a
        hypothesis of the registry concl, hence unprovable without a fresh
        sorry) and (ii) conclude the target
        `{scs6T1, scs5M1, scs4M2, scs3M1}` where the registry concl wants
        `scs3T1` in that slot (`scs3M1` has d = 0.103 + funlist edge table,
        `scs3T1` d = 0.11 -- genuinely different systems).
      PQCSXWG2 -- discharged 2026-09-19, see above (the former body-mismatch
        blocker was voided by the deltaX5 dedup).
      EYYPQDW2 -- discharged 2026-09-19, see above.
      TBRMXRZ1 -- TBRMXRZ1_p22 is now PROVED but composes in the opposite
        order (`g o f`, needs the inner slope `0 < f'` and concludes
        `reEqvl h' g'`) where the registry concl carries `f o g` and wants
        `reEqvl f' h'`; the registry hypotheses carry no information about
        the inner g-slope sign, so no witness term exists (the registry
        statement is in fact not provable from its own hypotheses).
      VPWSHTO -- master VPWSHTO_p15 still sorried. VPWSHTO_PRIME_p15 is now
        PROVED but concludes the `EXISTS i IN Icc 0 4` diagonal-bounds form
        and lacks the registry concl's `2 < dist` (strict, not derivable
        from the `<= 1+sqrt 5` bounds) and distinctness witness conjuncts.
      XWNHLMD -- XWNHLMD_p26 AND its kernel XWNHLMD_MM_p26 are now PROVED
        (2026-09-20, via `TAUSTAR_LE_0_XWNHLMD_p26` + `SGTRNAF_p27`), but
        the master keeps the extra `s.d <= s'.d` antecedent (consumed by
        `SCS_BASIC_TAUSTAR_p26`); `isScsV39` pins only `s.d < 0.9` (no
        dTame equation), so the antecedent is not derivable from the
        registry hypotheses.
      CUXVZOZ / CJBDXXN -- the p21 twins are PROVED (modulo the still
        sorried engine `general_482_deformation_p21`) and match the
        registry concls modulo the terminal-bank hypothesis: they take
        `mainNonlinearTerminalV11_p21` where the registry concl carries
        `main_nonlinear_terminal_v11`.  [2026-11-06: the `p21-anchor` DEF-FIX
        charter made that Prop *definitionally* the registry's, so no bridge
        is needed and the former `p21_anchor` skeleton sorry is deleted --
        the wires pass their own `_hmn`.  Cone sorry −1.]  Former (d) blocker
        voided 2026-09-21.
      QKNVMLB3 -- QKNVMLB3_p35 is now PROVED but only by case-splitting
        onto the still-sorried `QKNVMLB3_Eq4/LE4_p35` branches, and its
        realisation arguments use the index convention
        `vv (i % s'.k + p % s.k)` and the `scsHalfSliceV39 s p q d' mkj = s'`
        equation form, where the registry concl uses `vv ((i + p) % s'.k)`
        and the `(s', s'') = scsSliceV39 ...` tuple form (the tuple side
        *does* bridge via the `scsSliceV39` def); the conventions disagree
        off the mod boundary (e.g. s.k=6, p=2, q=0, i=4 gives `vv 6` vs
        `vv 1`, and `Periodic vv s.k` cannot reconcile them) so no
        transport is derivable.

  Sweep notes (2026-09-19).  LA29's 16 `SCS_*_IS_SCS`, LA36's 8
  `SCS_*_IS_TRI_STABLE`, LA34's `BBS_IMP_CONVEX_LOCAL_FAN`/V3_DEFOR relabel
  tower and LA25's `ZITHLQN_CASE_4/5/6` are component lemmas feeding the
  still-sorried wave masters above; none of them is a `*_concl` twin.
  LA12's prop_equ chain (PROP_EQU_IS_SCS / TRANS_MMS_SUBSET / YXIONXL3) is
  the engine of the new YXIONXL3 discharge.

  Sweep notes (2026-09-20): per-module dispatch map of the 74 blocked
  entries (twin module · what the next upstream fill wave must prove).

    LA11 (1):  PQCSXWG1_p11 sorried; no proved mkSimplex1 distance
      identities exist in any lane (checked LA11/LA21), so no shim route.
    LA14 (1):  ZLZTHIC_p14 sorried (lunar-deformation lane).
    LA16 (2):  BKOSSGE_p16 / CQAOQLR_p16 sorried.
    LA17 (1):  YRTAFYH_p17 sorried (giant case tree); LA20/24/32/33
      mentions are per-instance STAB_*_IS_SCS components, not the general
      twin.
    LA18 (6):  AURSIPD_p18 + CNICGSF1-5_p18 all sorried.
    LA20 (5):  AQICLXA / FUNOUYH_SLICE sorried; PEDSLGV1/2 circular;
      OEHDBEN blocked under (d); WKEIDFT master still sorried (LA24).
    LA22 (2):  SYNQIWN_p22 (also mnt11-consuming) / TBRMXRZ1 (d) blocked.
    LA23 (4):  JKQEWGV1/2/3_p23 masters sorried; their CASE_4/5/6_p23
      components are sorried too, so no re-derivation route; LFLACKU_p23
      sorried.
    LA24 (2):  WKEIDFT_concl_p24 circular; XWITCCN_CASE_*_IS_SCS_p24
      sorried.  [2026-09-21 II: OTMTOTJ1-4 left the blocked set — faithful
      restatements `OTMTOTJ1-4` landed in LA24 Section B6 and are wired.]
    LA25 (7):  ZITHLQN + 6 VASYYAU.hl re-exports circular.
    LA26 (6):  PPBTYDQ/MXQTIED/AXJRPNC/RRCWNSJ sorried; OIQKKEP circular;
      XWNHLMD (d) blocked.
    LA27 (8):  XWITCCN2/AYQJTMD/EAPGLE/LKGRQUI/FEKTYIY/JCYFMRP/TFITSKC/
      JLXFDMJ all sorried.
    LA28 (3):  ODXLSTCv2/IMJXPHRv2/NUXCOEAv2 sorried (LA34's IMJXPHR_p34
      master is also unproved and anchor-hypothesised).
    LA29 (3):  JCYFMRP_V2/V3 + HIJQAHA sorried (mnt11-consuming).
    LA30 (1):  UAGHHBM_p30 sorried (restriction-isScs fork).
    LA31 (1):  ODXLSTCv2_p31 sorried (consumes the LA31-local opaque
      anchors ZLZTHIC_concl_p31/MHAEYJN_concl_p31).
    LA32 (3):  NWDGKXH/YOBIMPP/MIQMCSN sorried (mnt11-consuming).
    LA33 (3):  YXIONXL2 (extra `3 < s.k` antecedent, uncovered s.k = 3
      case; the p13 twin lives on the wrong lane type ScsV39P13) /
      ARDBZYE / FYSSVEV all sorried.
    LA35 (2):  QKNVMLB1/2_p35 sorried; QKNVMLB3 (d) blocked.
    LA36 (1):  XWITCCN master sorried; its CASE_3/4/5/6 (+sqrt8/pro_cs/4_3)
      components in LA36 are sorried too (no case-tree shim route).
    LA37 (1):  MHAEYJN_p37 sorried; module still fails to build (caveat (5)).
    none (5): HFNXPZA, EQTTNZI1, EQTTNZI2, EFLYGAU, BJTDWPS -- audit
      2026-09-21 III: no proved HOL original at all (appendix.hl registry
      lets only; 2026-09-21 IV form audit: statement-only lets, neither
      `new_definition` nor `prove`, no proof file per the corpus
      convention -- class (iii) confirmed per entry above).  Former members: OTMTOTJ1-4 (the earlier (a) mentions in
      LA16/23 were same-shaped hypothesis arrows of other theorems, not
      twins; discharged via the new LA24 B6 restatements, 2026-09-21 II),
      ASSWPOW (VASYYAU.hl:154 proved original; LA25 faithful twin
      `ASSWPOW_p25` added and wired, 2026-09-21 III), DRNDRDV (=
      `derived_form_xrr`, OCBICBY.hl:766 proved original; the proved
      LA22 twin `derived_form_xrr_p22` was already in place and is wired,
      2026-09-21 III).

  IMPORT CAVEATS.  (1) `Kepler.Text.LocalAnchors` cannot be co-imported with
  `Kepler.Text.LocalAuto1` at all: both declare `Kepler.Text.scsBasicV39`
  (the anchor's `J`-explicit predicate vs the appendix record lane's
  `unadornedV39 s AND (ALL i j. s.J i j = False)`), and importing both fails with
  `environment already contains 'Kepler.Text.scsBasicV39'` -- this is exactly
  why the anchor lane deliberately does not import the appendix lane.  This
  assembly therefore imports the appendix lane (everything here is phrased in
  LocalAuto1's vocabulary); LocalAnchors' three EXTERNAL-ANCHOR sorries
  (`scsTerminalEdgeEq2Anchor`, `scs4I2Imp4T1Anchor`, `scsSliceArrowAnchor`)
  stay untouched in their own module.
  (2) LIFTED 2026-09-20: `Kepler.Text.LocalAuto3` now builds again on this
  checkout (verified `lake env lean Kepler/Text/LocalAuto3.lean` -- warnings
  only); LocalAuto5/6/10/35 are therefore importable. Re-audited: they host
  no dischargeable twins (LA35's QKNVMLB1/2_p35 are sorried and QKNVMLB3_p35
  is (d)-blocked; LA5/6/10 declare no `*_concl` twins), so the import list
  is left unchanged this wave to keep the build surface minimal.
  (3) LIFTED 2026-09-19: the SphereKit dedup removed the PackingAuto20/21/25
  re-renderings of `atn2`/`upsX`/`cross3`, so LocalAuto2/9/11 are now
  co-importable with LocalAuto1's tree.  `Kepler.Text.LocalAuto11` is
  imported here this wave (it hosts the proved PQCSXWG2_p11).  LocalAuto2/9
  contain no owed discharges and are pulled in only transitively.
  (4) `Kepler.Text.LocalAuto7` is dropped this wave: it declares
  `Kepler.Text.LOCAL_FAN_ORBIT_MAP_EXPLICIT`, a duplicate of the LocalAuto2
  declaration pulled in via LocalAuto11, and co-import fails with
  `environment already contains` on that name.  LocalAuto7 hosts no
  `*_concl` twins (pure polar-fan/azim/rhoNode toolkit), so nothing is lost;
  re-admit once the corpus dedups the two ports.
  (5) LIFTED 2026-09-21: `Kepler.Text.LocalAuto37` now BUILDS on this
  checkout (the `XRECQNS_UPDATE_p37` pre-upgrade breakage was repaired
  upstream) and is imported this wave; it hosts the MHAEYJN twin
  (`MHAEYJN_p37` via the verbatim Prop-def `MHAEYJN_prop_p37`), now wired.

  Exit convention (2026-09-21).  Every one of the 90 registry contracts is
  re-exposed here under its registry name with the `_discharged` suffix, in
  one of two forms:
    WIRE -- a real proof term obtained by applying the upstream twin
      (possibly through a shim, possibly consuming an injected terminal-bank
      anchor).  A WIRE entry may be `sorryAx`-tainted BY DESIGN: the taint
      is exactly the twin's own outstanding debt (visible via the
      `#print axioms` block at the foot of this file), and upstream fill
      waves propagate to this exit without re-wiring.
    HOLD -- an explicit `sorry` with the blocker recorded in its doc
      comment.  A HOLD exists because no argument-shape bridge to any
      upstream twin is derivable today; when the twin lane lands, re-wire.
  The 16 classic discharges at the top remain `sorry`-free unless their
  wave's own inputs are sorried (the DISCHARGES convention of the corpus);
  the honest ground truth is the `#print axioms` block, not prose.
-/
import Kepler.Text.LocalAuto1
import Kepler.Text.LocalAuto4
import Kepler.Text.LocalAuto11
import Kepler.Text.LocalAuto8
import Kepler.Text.LocalAuto12
import Kepler.Text.Local.Yxionxl2
import Kepler.Text.LocalAuto14
import Kepler.Text.LocalAuto15
import Kepler.Text.LocalAuto16
import Kepler.Text.LocalAuto17
import Kepler.Text.LocalAuto18
import Kepler.Text.LocalAuto19
import Kepler.Text.LocalAuto20
import Kepler.Text.LocalAuto21
import Kepler.Text.LocalAuto22
import Kepler.Text.LocalAuto23
import Kepler.Text.LocalAuto24
import Kepler.Text.LocalAuto25
import Kepler.Text.LocalAuto26
import Kepler.Text.LocalAuto27
import Kepler.Text.LocalAuto28
import Kepler.Text.LocalAuto29
import Kepler.Text.Local.Uaghhbm
import Kepler.Text.LocalAuto31
import Kepler.Text.Local.Miqmcsn
import Kepler.Text.LocalAuto33
import Kepler.Text.LocalAuto34
import Kepler.Text.LocalAuto35
import Kepler.Text.LocalAuto36
import Kepler.Text.LocalAuto37
import Kepler.Text.LocalAuto38
import Kepler.Text.Local.Vasyyau.VasMasterKit
import Kepler.Text.Local.Vasyyau.VasTuaKit
import Kepler.Text.Local.Vasyyau.YebwjngKit
import Mathlib

import Kepler.Text.LocalConcl.Part01
import Kepler.Text.LocalConcl.Part02
import Kepler.Text.LocalConcl.Part03
