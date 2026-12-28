import Mathlib
/-! Classify the entire positive determinant-one six-eigenvalue spectrum
of the original SL(6)/SO(6) potential critical equation. No multiplicity
or 1+5 block ansatz is imposed. The matrix spectral theorem is connected
separately. The non-round larger eigenvalue must have multiplicity one. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO6
open scoped BigOperators
abbrev EigenSix:=Fin 6→ℝ
def spectralSum(v:EigenSix):ℝ:=∑i:Fin 6,v i
def spectralEquation(v:EigenSix):Prop:=
  ∃c:ℝ,∀i,2*(v i)^2-spectralSum v*v i=c

theorem critical_pair(v:EigenSix)(h:spectralEquation v)(i j:Fin 6):
    v i=v j∨2*(v i+v j)=spectralSum v:=by
  obtain ⟨c,H⟩:=h
  have E:(v i-v j)*(2*(v i+v j)-spectralSum v)=0:=by
    have a:=H i;have b:=H j
    linear_combination a-b
  rcases mul_eq_zero.mp E with e|e
  · exact Or.inl (sub_eq_zero.mp e)
  · exact Or.inr (sub_eq_zero.mp e)

theorem critical_distinct(v:EigenSix)(pos:∀i,0<v i)
    (det:∏i:Fin 6,v i=1)(crit:spectralEquation v)
    (i j:Fin 6)(order:v j<v i):
    ∃b:ℝ,0<b∧3*b^6=1∧v=(fun k=>if k=i then 3*b else b):=by
  classical
  let a:=v i
  let b:=v j
  have ab:b<a:=order
  have ap:0<a:=pos i
  have bp:0<b:=pos j
  have S:2*(a+b)=spectralSum v:=
    (critical_pair v crit i j).resolve_left (ne_of_gt order)
  have values(k:Fin 6):v k=a∨v k=b:=by
    rcases critical_pair v crit k i with e|e
    · exact Or.inl e
    · right
      change 2*(v k+a)=spectralSum v at e
      linarith
  let A:Finset (Fin 6):=Finset.univ.filter (fun k=>v k=a)
  let B:Finset (Fin 6):=Finset.univ.filter (fun k=>¬v k=a)
  have aA:i∈A:=by simp [A,a]
  have bB:j∈B:=by simp [B,a,ne_of_lt order]
  have hA:0<A.card:=Finset.card_pos.mpr ⟨i,aA⟩
  have hB:0<B.card:=Finset.card_pos.mpr ⟨j,bB⟩
  have C:A.card+B.card=6:=by
    have H:=Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun k:Fin 6=>v k=a)
    simpa [A,B] using H
  have allA(k:Fin 6)(hk:k∈A):v k=a:=(Finset.mem_filter.mp hk).2
  have allB(k:Fin 6)(hk:k∈B):v k=b:=
    (values k).resolve_left (Finset.mem_filter.mp hk).2
  have sumA:(∑k∈A,v k)=(A.card:ℝ)*a:=by
    calc
      _=∑k∈A,a:=Finset.sum_congr rfl allA
      _=_:=by simp
  have sumB:(∑k∈B,v k)=(B.card:ℝ)*b:=by
    calc
      _=∑k∈B,b:=Finset.sum_congr rfl allB
      _=_:=by simp
  have sumV:(A.card:ℝ)*a+(B.card:ℝ)*b=2*(a+b):=by
    rw [←sumA,←sumB,S]
    unfold spectralSum A B
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun k=>v k=a) v
  have onlyA:A.card=1:=by
    by_contra hn
    have X:A.card=2∨A.card=3∨A.card=4∨A.card=5:=by omega
    rcases X with x|x|x|x
    · have y:B.card=4:=by omega
      rw [x,y] at sumV;norm_num at sumV;linarith
    · have y:B.card=3:=by omega
      rw [x,y] at sumV;norm_num at sumV;linarith
    · have y:B.card=2:=by omega
      rw [x,y] at sumV;norm_num at sumV;linarith
    · have y:B.card=1:=by omega
      rw [x,y] at sumV;norm_num at sumV;linarith
  have fiveB:B.card=5:=by omega
  have R:a=3*b:=by rw [onlyA,fiveB] at sumV;norm_num at sumV;linarith
  have prodA:(∏k∈A,v k)=a^(A.card):=by
    calc
      _=∏k∈A,a:=Finset.prod_congr rfl allA
      _=_:=by simp
  have prodB:(∏k∈B,v k)=b^(B.card):=by
    calc
      _=∏k∈B,b:=Finset.prod_congr rfl allB
      _=_:=by simp
  have pAB:(∏k∈A,v k)*(∏k∈B,v k)=1:=by
    unfold A B
    rw [Finset.prod_filter_mul_prod_filter_not,det]
  rw [prodA,prodB,onlyA,fiveB,pow_one,R] at pAB
  have normB:3*b^6=1:=by linear_combination pAB
  obtain ⟨k,hk⟩:=Finset.card_eq_one.mp onlyA
  have ki:i=k:=by rw [hk,Finset.mem_singleton] at aA;exact aA
  subst k
  refine ⟨b,bp,normB,?_⟩
  funext k
  by_cases h:k=i
  · subst k;rw [if_pos rfl];exact R
  · have H:v k≠a:=by
      intro E
      have m:k∈A:=by simp [A,E]
      rw [hk,Finset.mem_singleton] at m
      exact h m
    rw [if_neg h]
    exact (values k).resolve_left H

theorem actual_critical_spectra(v:EigenSix)(pos:∀i,0<v i)
    (det:∏i:Fin 6,v i=1)(crit:spectralEquation v):
    v=(fun _=>1)∨∃i:Fin 6,∃b:ℝ,0<b∧3*b^6=1∧v=(fun k=>if k=i then 3*b else b):=by
  classical
  by_cases h:∀i,v i=v 0
  · left
    have H:v=fun _=>v 0:=funext h
    rw [H,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at det
    have E:v 0=1:=(pow_left_inj₀ (pos 0).le zero_le_one (by decide:6≠0)).mp (by simpa using det)
    rw [H,E]
  · push_neg at h
    obtain ⟨i,hi⟩:=h
    rcases lt_or_gt_of_ne hi with e|e
    · exact Or.inr ⟨0,critical_distinct v pos det crit 0 i e⟩
    · exact Or.inr ⟨i,critical_distinct v pos det crit i 0 e⟩
#print axioms critical_distinct
#print axioms actual_critical_spectra
end AdS5CFT4.Gauge.SO6
