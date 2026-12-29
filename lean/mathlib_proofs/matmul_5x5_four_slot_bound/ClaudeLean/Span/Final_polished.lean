import ClaudeLean.Span.C_polished_0
import ClaudeLean.Span.C_polished_1
import ClaudeLean.Span.C_polished_2
import ClaudeLean.Span.C_polished_3
import ClaudeLean.Span.C_polished_4
import ClaudeLean.Span.C_polished_5
import ClaudeLean.Span.C_polished_6
import ClaudeLean.Span.C_polished_7
import ClaudeLean.Span.C_polished_8
import ClaudeLean.Span.C_polished_9
import ClaudeLean.Span.C_polished_10
import ClaudeLean.Span.C_polished_11
import ClaudeLean.Span.C_polished_12
import ClaudeLean.Span.C_polished_13
import ClaudeLean.Span.C_polished_14
import ClaudeLean.Span.C_polished_15
import ClaudeLean.Span.C_polished_16
import ClaudeLean.Span.C_polished_17
import ClaudeLean.Span.C_polished_18
import ClaudeLean.Span.C_polished_19
import ClaudeLean.Span.C_polished_20
import ClaudeLean.Span.C_polished_21
import ClaudeLean.Span.C_polished_22
import ClaudeLean.Span.C_polished_23
import ClaudeLean.Span.C_polished_24
import ClaudeLean.Span.C_polished_25
import ClaudeLean.Span.C_polished_26
import ClaudeLean.Span.C_polished_27
import ClaudeLean.Span.C_polished_28
import ClaudeLean.Span.C_polished_29
import ClaudeLean.Span.C_polished_30
import ClaudeLean.Span.C_polished_31
import ClaudeLean.Span.C_polished_32
import ClaudeLean.Span.C_polished_33
import ClaudeLean.Span.C_polished_34
import ClaudeLean.Span.C_polished_35
import ClaudeLean.Span.C_polished_36
import ClaudeLean.Span.C_polished_37
import ClaudeLean.Span.C_polished_38
import ClaudeLean.Span.C_polished_39
import ClaudeLean.Span.C_polished_40
import ClaudeLean.Span.C_polished_41
import ClaudeLean.Span.C_polished_42
import ClaudeLean.Span.C_polished_43
import ClaudeLean.Span.C_polished_44
import ClaudeLean.Span.C_polished_45
import ClaudeLean.Span.C_polished_46
import ClaudeLean.Span.C_polished_47
import ClaudeLean.Span.C_polished_48
import ClaudeLean.Span.C_polished_49
import ClaudeLean.Span.C_polished_50
import ClaudeLean.Span.C_polished_51
import ClaudeLean.Span.C_polished_52
import ClaudeLean.Span.C_polished_53
import ClaudeLean.Span.C_polished_54
import ClaudeLean.Span.C_polished_55
import ClaudeLean.Span.C_polished_56
import ClaudeLean.Span.C_polished_57
import ClaudeLean.Span.C_polished_58
import ClaudeLean.Span.C_polished_59
import ClaudeLean.Span.C_polished_60
import ClaudeLean.Span.C_polished_61
import ClaudeLean.Span.C_polished_62
import ClaudeLean.Span.C_polished_63
import ClaudeLean.Span.C_polished_64
import ClaudeLean.Span.C_polished_65
import ClaudeLean.Span.C_polished_66
import ClaudeLean.Span.C_polished_67
import ClaudeLean.Span.C_polished_68
import ClaudeLean.Span.C_polished_69
import ClaudeLean.Span.C_polished_70
import ClaudeLean.Span.C_polished_71
import ClaudeLean.Span.C_polished_72
import ClaudeLean.Span.C_polished_73
import ClaudeLean.Span.C_polished_74
import ClaudeLean.Span.C_polished_75
import ClaudeLean.Span.C_polished_76
import ClaudeLean.Span.C_polished_77
import ClaudeLean.Span.C_polished_78
import ClaudeLean.Span.C_polished_79
import ClaudeLean.Span.C_polished_80
import ClaudeLean.Span.C_polished_81
import ClaudeLean.Span.C_polished_82
import ClaudeLean.Span.C_polished_83
import ClaudeLean.Span.C_polished_84
import ClaudeLean.Span.C_polished_85
import ClaudeLean.Span.C_polished_86
import ClaudeLean.Span.C_polished_87
import ClaudeLean.Span.C_polished_88
import ClaudeLean.Span.C_polished_89
import ClaudeLean.Span.C_polished_90
import ClaudeLean.Span.C_polished_91
import ClaudeLean.Span.C_polished_92
import ClaudeLean.Span.C_polished_93
import ClaudeLean.Span.C_polished_94
import ClaudeLean.Span.C_polished_95
import ClaudeLean.Span.C_polished_96
import ClaudeLean.Span.C_polished_97
import ClaudeLean.Span.C_polished_98
import ClaudeLean.Span.C_polished_99
import ClaudeLean.Span.C_polished_100
import ClaudeLean.Span.C_polished_101
import ClaudeLean.Span.C_polished_102
import ClaudeLean.Span.C_polished_103
import ClaudeLean.Span.C_polished_104
import ClaudeLean.Span.C_polished_105
import ClaudeLean.Span.C_polished_106
import ClaudeLean.Span.C_polished_107
import ClaudeLean.Span.Sound
import ClaudeLean.Span.G_polished

/-! Steps 1 and 2 of BOUND.md for `polished`, assembled from 108 kernel-checked chunks. -/
namespace Span
set_option maxRecDepth 2000000

theorem polished_final : finalOK2 93 4266 polishedcomp polishedpiv polishedF = true := by decide +kernel

noncomputable def polishedAll : List RowData := polishedrd0 ++ (polishedrd1 ++ (polishedrd2 ++ (polishedrd3 ++ (polishedrd4 ++ (polishedrd5 ++ (polishedrd6 ++ (polishedrd7 ++ (polishedrd8 ++ (polishedrd9 ++ (polishedrd10 ++ (polishedrd11 ++ (polishedrd12 ++ (polishedrd13 ++ (polishedrd14 ++ (polishedrd15 ++ (polishedrd16 ++ (polishedrd17 ++ (polishedrd18 ++ (polishedrd19 ++ (polishedrd20 ++ (polishedrd21 ++ (polishedrd22 ++ (polishedrd23 ++ (polishedrd24 ++ (polishedrd25 ++ (polishedrd26 ++ (polishedrd27 ++ (polishedrd28 ++ (polishedrd29 ++ (polishedrd30 ++ (polishedrd31 ++ (polishedrd32 ++ (polishedrd33 ++ (polishedrd34 ++ (polishedrd35 ++ (polishedrd36 ++ (polishedrd37 ++ (polishedrd38 ++ (polishedrd39 ++ (polishedrd40 ++ (polishedrd41 ++ (polishedrd42 ++ (polishedrd43 ++ (polishedrd44 ++ (polishedrd45 ++ (polishedrd46 ++ (polishedrd47 ++ (polishedrd48 ++ (polishedrd49 ++ (polishedrd50 ++ (polishedrd51 ++ (polishedrd52 ++ (polishedrd53 ++ (polishedrd54 ++ (polishedrd55 ++ (polishedrd56 ++ (polishedrd57 ++ (polishedrd58 ++ (polishedrd59 ++ (polishedrd60 ++ (polishedrd61 ++ (polishedrd62 ++ (polishedrd63 ++ (polishedrd64 ++ (polishedrd65 ++ (polishedrd66 ++ (polishedrd67 ++ (polishedrd68 ++ (polishedrd69 ++ (polishedrd70 ++ (polishedrd71 ++ (polishedrd72 ++ (polishedrd73 ++ (polishedrd74 ++ (polishedrd75 ++ (polishedrd76 ++ (polishedrd77 ++ (polishedrd78 ++ (polishedrd79 ++ (polishedrd80 ++ (polishedrd81 ++ (polishedrd82 ++ (polishedrd83 ++ (polishedrd84 ++ (polishedrd85 ++ (polishedrd86 ++ (polishedrd87 ++ (polishedrd88 ++ (polishedrd89 ++ (polishedrd90 ++ (polishedrd91 ++ (polishedrd92 ++ (polishedrd93 ++ (polishedrd94 ++ (polishedrd95 ++ (polishedrd96 ++ (polishedrd97 ++ (polishedrd98 ++ (polishedrd99 ++ (polishedrd100 ++ (polishedrd101 ++ (polishedrd102 ++ (polishedrd103 ++ (polishedrd104 ++ (polishedrd105 ++ (polishedrd106 ++ (polishedrd107)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem polished_all_len : polishedAll.length = 4266 := by decide +kernel

theorem polished_all : chunkOK 93 4266 polishedU polishedV polishedF polishedtau 0 polishedAll = true :=
  (chunkOK_append_true polished_chunk0 (by decide +kernel)
    (chunkOK_append_true polished_chunk1 (by decide +kernel)
    (chunkOK_append_true polished_chunk2 (by decide +kernel)
    (chunkOK_append_true polished_chunk3 (by decide +kernel)
    (chunkOK_append_true polished_chunk4 (by decide +kernel)
    (chunkOK_append_true polished_chunk5 (by decide +kernel)
    (chunkOK_append_true polished_chunk6 (by decide +kernel)
    (chunkOK_append_true polished_chunk7 (by decide +kernel)
    (chunkOK_append_true polished_chunk8 (by decide +kernel)
    (chunkOK_append_true polished_chunk9 (by decide +kernel)
    (chunkOK_append_true polished_chunk10 (by decide +kernel)
    (chunkOK_append_true polished_chunk11 (by decide +kernel)
    (chunkOK_append_true polished_chunk12 (by decide +kernel)
    (chunkOK_append_true polished_chunk13 (by decide +kernel)
    (chunkOK_append_true polished_chunk14 (by decide +kernel)
    (chunkOK_append_true polished_chunk15 (by decide +kernel)
    (chunkOK_append_true polished_chunk16 (by decide +kernel)
    (chunkOK_append_true polished_chunk17 (by decide +kernel)
    (chunkOK_append_true polished_chunk18 (by decide +kernel)
    (chunkOK_append_true polished_chunk19 (by decide +kernel)
    (chunkOK_append_true polished_chunk20 (by decide +kernel)
    (chunkOK_append_true polished_chunk21 (by decide +kernel)
    (chunkOK_append_true polished_chunk22 (by decide +kernel)
    (chunkOK_append_true polished_chunk23 (by decide +kernel)
    (chunkOK_append_true polished_chunk24 (by decide +kernel)
    (chunkOK_append_true polished_chunk25 (by decide +kernel)
    (chunkOK_append_true polished_chunk26 (by decide +kernel)
    (chunkOK_append_true polished_chunk27 (by decide +kernel)
    (chunkOK_append_true polished_chunk28 (by decide +kernel)
    (chunkOK_append_true polished_chunk29 (by decide +kernel)
    (chunkOK_append_true polished_chunk30 (by decide +kernel)
    (chunkOK_append_true polished_chunk31 (by decide +kernel)
    (chunkOK_append_true polished_chunk32 (by decide +kernel)
    (chunkOK_append_true polished_chunk33 (by decide +kernel)
    (chunkOK_append_true polished_chunk34 (by decide +kernel)
    (chunkOK_append_true polished_chunk35 (by decide +kernel)
    (chunkOK_append_true polished_chunk36 (by decide +kernel)
    (chunkOK_append_true polished_chunk37 (by decide +kernel)
    (chunkOK_append_true polished_chunk38 (by decide +kernel)
    (chunkOK_append_true polished_chunk39 (by decide +kernel)
    (chunkOK_append_true polished_chunk40 (by decide +kernel)
    (chunkOK_append_true polished_chunk41 (by decide +kernel)
    (chunkOK_append_true polished_chunk42 (by decide +kernel)
    (chunkOK_append_true polished_chunk43 (by decide +kernel)
    (chunkOK_append_true polished_chunk44 (by decide +kernel)
    (chunkOK_append_true polished_chunk45 (by decide +kernel)
    (chunkOK_append_true polished_chunk46 (by decide +kernel)
    (chunkOK_append_true polished_chunk47 (by decide +kernel)
    (chunkOK_append_true polished_chunk48 (by decide +kernel)
    (chunkOK_append_true polished_chunk49 (by decide +kernel)
    (chunkOK_append_true polished_chunk50 (by decide +kernel)
    (chunkOK_append_true polished_chunk51 (by decide +kernel)
    (chunkOK_append_true polished_chunk52 (by decide +kernel)
    (chunkOK_append_true polished_chunk53 (by decide +kernel)
    (chunkOK_append_true polished_chunk54 (by decide +kernel)
    (chunkOK_append_true polished_chunk55 (by decide +kernel)
    (chunkOK_append_true polished_chunk56 (by decide +kernel)
    (chunkOK_append_true polished_chunk57 (by decide +kernel)
    (chunkOK_append_true polished_chunk58 (by decide +kernel)
    (chunkOK_append_true polished_chunk59 (by decide +kernel)
    (chunkOK_append_true polished_chunk60 (by decide +kernel)
    (chunkOK_append_true polished_chunk61 (by decide +kernel)
    (chunkOK_append_true polished_chunk62 (by decide +kernel)
    (chunkOK_append_true polished_chunk63 (by decide +kernel)
    (chunkOK_append_true polished_chunk64 (by decide +kernel)
    (chunkOK_append_true polished_chunk65 (by decide +kernel)
    (chunkOK_append_true polished_chunk66 (by decide +kernel)
    (chunkOK_append_true polished_chunk67 (by decide +kernel)
    (chunkOK_append_true polished_chunk68 (by decide +kernel)
    (chunkOK_append_true polished_chunk69 (by decide +kernel)
    (chunkOK_append_true polished_chunk70 (by decide +kernel)
    (chunkOK_append_true polished_chunk71 (by decide +kernel)
    (chunkOK_append_true polished_chunk72 (by decide +kernel)
    (chunkOK_append_true polished_chunk73 (by decide +kernel)
    (chunkOK_append_true polished_chunk74 (by decide +kernel)
    (chunkOK_append_true polished_chunk75 (by decide +kernel)
    (chunkOK_append_true polished_chunk76 (by decide +kernel)
    (chunkOK_append_true polished_chunk77 (by decide +kernel)
    (chunkOK_append_true polished_chunk78 (by decide +kernel)
    (chunkOK_append_true polished_chunk79 (by decide +kernel)
    (chunkOK_append_true polished_chunk80 (by decide +kernel)
    (chunkOK_append_true polished_chunk81 (by decide +kernel)
    (chunkOK_append_true polished_chunk82 (by decide +kernel)
    (chunkOK_append_true polished_chunk83 (by decide +kernel)
    (chunkOK_append_true polished_chunk84 (by decide +kernel)
    (chunkOK_append_true polished_chunk85 (by decide +kernel)
    (chunkOK_append_true polished_chunk86 (by decide +kernel)
    (chunkOK_append_true polished_chunk87 (by decide +kernel)
    (chunkOK_append_true polished_chunk88 (by decide +kernel)
    (chunkOK_append_true polished_chunk89 (by decide +kernel)
    (chunkOK_append_true polished_chunk90 (by decide +kernel)
    (chunkOK_append_true polished_chunk91 (by decide +kernel)
    (chunkOK_append_true polished_chunk92 (by decide +kernel)
    (chunkOK_append_true polished_chunk93 (by decide +kernel)
    (chunkOK_append_true polished_chunk94 (by decide +kernel)
    (chunkOK_append_true polished_chunk95 (by decide +kernel)
    (chunkOK_append_true polished_chunk96 (by decide +kernel)
    (chunkOK_append_true polished_chunk97 (by decide +kernel)
    (chunkOK_append_true polished_chunk98 (by decide +kernel)
    (chunkOK_append_true polished_chunk99 (by decide +kernel)
    (chunkOK_append_true polished_chunk100 (by decide +kernel)
    (chunkOK_append_true polished_chunk101 (by decide +kernel)
    (chunkOK_append_true polished_chunk102 (by decide +kernel)
    (chunkOK_append_true polished_chunk103 (by decide +kernel)
    (chunkOK_append_true polished_chunk104 (by decide +kernel)
    (chunkOK_append_true polished_chunk105 (by decide +kernel)
    (chunkOK_append_true polished_chunk106 (by decide +kernel)
    polished_chunk107)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

/-- **Step 1 for `polished`.** If `Σ c_i u_i v_iᵀ` has all 2×2 minors zero (rank ≤ 1),
then `c_i c_j = 0` for every pair of products in different components. -/
theorem polished_span_forcing (c : ℕ → ZMod 3)
    (hX : ∀ a b d e, X 93 polishedU polishedV c a d * X 93 polishedU polishedV c b e -
      X 93 polishedU polishedV c a e * X 93 polishedU polishedV c b d = 0) :
    ∀ i j, i < j → j < 93 → polishedcomp.getD i 0 ≠ polishedcomp.getD j 0 → c i * c j = 0 :=
  span_forcing 93 4266 polishedU polishedV polishedF polishedtau polishedcomp polishedpiv polishedAll
    polished_all_len polished_all polished_final c hX

/-- **Rank gate for `polished`.** Keep the input pairs outside `S`, give every kept term any new
output, and add `m = |S| - 1` arbitrary new terms. If this equals the original tensor, then the
removed output rows have rank `< m`, that is, at most `|S| - 2`. -/
theorem polished_gate (S : Finset (Fin 93)) {m : ℕ} (w' : Fin 93 → Fin 25 → ZMod 3)
    (a b z : Fin m → Fin 25 → ZMod 3)
    (hT : Gate.HT (GateL.uF polishedU) (GateL.uF polishedV) (GateL.uF polishedW) S w' a b z)
    (hk : m + 1 = S.card) :
    (Gate.WS (GateL.uF polishedW) S).rank < m :=
  GateL.gate_lists polishedU polishedV polishedW polishedcomp polishedPsi polishedY polished_psiOK polished_yOK
    polished_lenU polished_lenV polished_span_forcing S w' a b z hT hk
end Span
