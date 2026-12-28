import AdS5CFT4.Moduli.LLMAllYoungMetric
import Mathlib.Order.Interval.Finset.Fin
/-! Exact corner removal in the original ascending finite-rank
Young labels of the actual measured Gaussian Schur basis.
The removable corner is the least row with positive length.
No box-size distribution or planar Gram formula is assumed. -/
noncomputable section
namespace AdS5CFT4.Protected.YoungUniform
open Finset
open AdS4CFT3.D4FluxHalfBPSFermiSea
open AdS5CFT4.Moduli.LLM.Radial
open scoped Classical

theorem first_positive{N:ℕ}(m:GNO N)(h:0<boxes m):
 ∃i:Fin N,0<m.val i∧∀j < i,m.val j=0:=by
 have H:∃i:Fin N,0<m.val i:=by
  by_contra E
  push_neg at E
  have Z(j:Fin N):m.val j=0:=Nat.eq_zero_of_le_zero (E j)
  simp [boxes,Z] at h
 let S:=univ.filter (fun i:Fin N=>0<m.val i)
 have B:S.Nonempty:=by obtain ⟨i,hi⟩:=H;exact ⟨i,by simp [S,hi]⟩
 let i:=S.min' B
 have I:i∈S:=min'_mem S B
 refine ⟨i,(mem_filter.mp I).2,?_⟩
 intro j hj
 by_contra E
 have J:j∈S:=by simp [S,Nat.pos_of_ne_zero E]
 exact (not_le_of_gt hj) (min'_le S j J)

def remove{N:ℕ}(m:GNO N)(i:Fin N)(zeroBefore:∀j < i,m.val j=0):GNO N:=
 ⟨fun j=>if j=i then m.val j-1 else m.val j,by
   intro a b H
   by_cases A:a=i
   · by_cases B:b=i
     · subst a;subst b;exact le_rfl
     · simp only [if_pos A,if_neg B];exact le_trans (Nat.sub_le _ _) (m.property H)
   · by_cases B:b=i
     · subst b
       have L:a < i:=lt_of_le_of_ne H A
       simp only [if_neg A,if_pos rfl,zeroBefore a L]
       exact Nat.zero_le _
     · simpa only [if_neg A,if_neg B] using m.property H⟩

lemma remove_other{N:ℕ}(m:GNO N)(i j:Fin N)(z:∀j < i,m.val j=0)(h:j≠i):
 (remove m i z).val j=m.val j:=by simp [remove,h]
lemma remove_at{N:ℕ}(m:GNO N)(i:Fin N)(z:∀j < i,m.val j=0):
 (remove m i z).val i=m.val i-1:=by simp [remove]

theorem actual_charge_remove{N:ℕ}(m:GNO N)(i:Fin N)(z:∀j < i,m.val j=0)(h:0<m.val i):
 boxes (remove m i z)+1=boxes m:=by
 unfold boxes
 rw [←sum_erase_add univ (remove m i z).val (mem_univ i),
     ←sum_erase_add univ m.val (mem_univ i),remove_at]
 have H:(∑j∈univ.erase i,(remove m i z).val j)=∑j∈univ.erase i,m.val j:=by
   apply sum_congr rfl;intro j hj;exact remove_other m i j z (mem_erase.mp hj).1
 rw [H]
 omega

def realWeight{N:ℕ}(m:GNO N):ℝ:=∏i:Fin N,(((m.val i+i.val).factorial:ℝ)/i.val.factorial)
lemma actual_real_weight{N:ℕ}(m:GNO N):contentNorm m=(realWeight m:ℂ):=by
 unfold contentNorm realWeight
 push_cast
 rfl
lemma positive_weight{N:ℕ}(m:GNO N):0<realWeight m:=by
 unfold realWeight
 exact prod_pos (fun i _=>div_pos (by exact_mod_cast Nat.factorial_pos _) (by exact_mod_cast Nat.factorial_pos _))

theorem actual_corner_factor{N:ℕ}(m:GNO N)(i:Fin N)(z:∀j < i,m.val j=0)(h:0<m.val i):
 realWeight m=((i.val+m.val i:ℕ):ℝ)*realWeight (remove m i z):=by
 unfold realWeight
 rw [←prod_erase_mul univ (fun j:Fin N=>(((m.val j+j.val).factorial:ℝ)/j.val.factorial)) (mem_univ i),
     ←prod_erase_mul univ (fun j:Fin N=>((((remove m i z).val j+j.val).factorial:ℝ)/j.val.factorial)) (mem_univ i)]
 have H:(∏j∈univ.erase i,(((remove m i z).val j+j.val).factorial:ℝ)/j.val.factorial)=
   ∏j∈univ.erase i,(((m.val j+j.val).factorial:ℝ)/j.val.factorial):=by
    apply prod_congr rfl;intro j hj;rw [remove_other _ _ _ _ (mem_erase.mp hj).1]
 have R:((m.val i+i.val).factorial:ℝ)=((i.val+m.val i:ℕ):ℝ)*((m.val i-1+i.val).factorial:ℝ):=by
   rw [show m.val i+i.val=(m.val i-1+i.val)+1 by omega,Nat.factorial_succ,show (m.val i-1+i.val)+1=i.val+m.val i by omega]
   push_cast;rfl
 rw [H,remove_at,R]
 ring

theorem corner_factor_bounds{N:ℕ}(m:GNO N)(i:Fin N)(h:0<m.val i):
 N+1≤boxes m+(i.val+m.val i)∧i.val+m.val i≤N+boxes m-1:=by
 have A:N-i.val≤boxes m:=by
   calc N-i.val=(Ici i).card:=by rw [Fin.card_Ici]
     _=∑j∈Ici i,1:=by simp
     _≤∑j∈Ici i,m.val j:=sum_le_sum (fun j hj=>by
       exact Nat.le_trans h (m.property (mem_Ici.mp hj)))
     _≤boxes m:=by unfold boxes;exact sum_le_sum_of_subset (subset_univ _)
 have B:m.val i≤boxes m:=by unfold boxes;exact single_le_sum (fun _ _=>Nat.zero_le _) (mem_univ i)
 have C:=i.isLt
 omega

#print axioms actual_charge_remove
#print axioms actual_corner_factor
#print axioms corner_factor_bounds
end AdS5CFT4.Protected.YoungUniform
