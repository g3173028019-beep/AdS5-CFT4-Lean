import AdS5CFT4.Protected.GiantHHLCenterMinor
import AdS5CFT4.Protected.QuadraticTraceSplit
/-! Full-rank combinatorial diagonal direction on the original column
Schur. For each selected surviving principal minor of size J there are
exactly N−J choices of the removed matrix index. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantHHL.Color
open Finset MvPolynomial Exterior
lemma remove_sum(N J:ℕ)(b:Fin N):
 (∑s∈(univ:Finset (Fin N)).powersetCard (J+1),if b∈s then minor (s.erase b) else 0)=
 ∑t∈(univ:Finset (Fin N)).powersetCard J,if b∉t then minor t else 0:=by
 rw [←sum_filter,←sum_filter]
 apply sum_bij (fun s _=>s.erase b)
 · intro s hs
   obtain ⟨hs,hb⟩:=mem_filter.mp hs
   have hj: s.card=J+1:=(mem_powersetCard.mp hs).2
   apply mem_filter.mpr
   refine ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,by simp⟩
   rw [card_erase_of_mem hb,hj];omega
 · intro s hs t ht he
   have a: b∈s:=(mem_filter.mp hs).2
   have c: b∈t:=(mem_filter.mp ht).2
   rw [←insert_erase a,←insert_erase c,he]
 · intro t ht
   have hn:b∉t:=(mem_filter.mp ht).2
   have hj:t.card=J:=(mem_powersetCard.mp (mem_filter.mp ht).1).2
   refine ⟨insert b t,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,mem_insert_self ..⟩,erase_insert hn⟩
   rw [card_insert_of_notMem hn,hj]
 · intro s hs;rfl
theorem actual_center(N J:ℕ):
 TraceSplit.centerDeriv (column N (J+1))=(N-J:ℕ) • column N J:=by
 unfold TraceSplit.centerDeriv
 simp only [column,map_sum,principal_partial]
 simp_rw [remove_sum]
 rw [sum_comm]
 simp only [column,Finset.smul_sum]
 apply sum_congr rfl;intro s hs
 rw [←sum_filter,sum_const,show (univ.filter (fun b:Fin N=>b∉s))=univ \ s by ext; simp,
    card_sdiff,inter_univ,card_univ,Fintype.card_fin,(mem_powersetCard.mp hs).2]
end AdS5CFT4.Protected.GiantHHL.Color
#print axioms AdS5CFT4.Protected.GiantHHL.Color.actual_center
