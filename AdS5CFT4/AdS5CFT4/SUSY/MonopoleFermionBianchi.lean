import AdS5CFT4.SUSY.MWBianchiActual
/-! The PS magnetic BPS relation in the actual four
spatial-plus-one-scalar Clifford slots is the anti-selfdual
condition on its dimensionally reduced curvature. Independently
derive the genuine Yang-Mills divergence from the covariant
Bianchi jet and these three curvature relations. Static/spectator
jet zero and actual BPS identities are explicit hypotheses;
this does not treat a failed Cartesian profile reconstruction as
a proven background. -/
noncomputable section
namespace AdS5CFT4.SUSY.ClassicalSYM.Monopole
set_option backward.isDefEq.respectTransparency false
open Matrix BigOperators IIBSpin MWBianchi

theorem ASD_divergence(T:Fin 4→Fin 4→Fin 4→ℂ)
 (sk:∀i j k,T i k j= -T i j k)(diag:∀i j,T i j j=0)
 (cyc:∀i j k,T i j k+T j k i+T k i j=0)
 (a:∀i,T i 0 1= -T i 2 3)(b:∀i,T i 0 2=T i 1 3)
 (c:∀i,T i 0 3= -T i 1 2)(k:Fin 4):
 (∑i:Fin 4,T i i k)=0:=by
 fin_cases k <;>simp only [Fin.sum_univ_four]
 · change T 0 0 0+T 1 1 0+T 2 2 0+T 3 3 0=0
   rw [diag 0 0,sk 1 0 1,a 1,sk 2 0 2,b 2,sk 3 0 3,c 3]
   linear_combination cyc 1 2 3-sk 2 1 3
 · change T 0 0 1+T 1 1 1+T 2 2 1+T 3 3 1=0
   rw [a 0,diag 1 1,sk 2 1 2,←c 2,sk 3 1 3,←b 3]
   linear_combination -(cyc 0 2 3)+(sk 2 0 3)
 · change T 0 0 2+T 1 1 2+T 2 2 2+T 3 3 2=0
   have C1:T 1 1 2= -T 1 0 3:=by rw [c 1,neg_neg]
   rw [b 0,C1,diag 2 2,sk 3 2 3,←a 3]
   linear_combination cyc 0 1 3-sk 1 0 3
 · change T 0 0 3+T 1 1 3+T 2 2 3+T 3 3 3=0
   have A2:T 2 2 3= -T 2 0 1:=by rw [a 2,neg_neg]
   rw [c 0,←b 1,A2,diag 3 3]
   linear_combination -(cyc 0 1 2)+sk 1 0 2

def active:Fin 4→I10:=![Sum.inl 1,Sum.inl 2,Sum.inl 3,Sum.inr 0]
def inactive(k:I10):Prop:=k=Sum.inl 0∨k=Sum.inl 4∨
   k=Sum.inr 1∨k=Sum.inr 2∨k=Sum.inr 3∨k=Sum.inr 4
def restrictJet(T:Jet ℂ)(i j k:Fin 4):ℂ:=T (active i) (active j) (active k)
lemma restricted_div(T:Jet ℂ)
 (sk:∀i j k,T i k j= -T i j k)(diag:∀i j,T i j j=0)
 (cyc:∀i j k,T i j k+T j k i+T k i j=0)
 (a:∀i,restrictJet T i 0 1= -restrictJet T i 2 3)
 (b:∀i,restrictJet T i 0 2=restrictJet T i 1 3)
 (c:∀i,restrictJet T i 0 3= -restrictJet T i 1 2)(k:Fin 4):
 (∑i:Fin 4,restrictJet T i i k)=0:=
 ASD_divergence (restrictJet T) (fun i j k=>sk _ _ _) (fun i j=>diag _ _)
   (fun i j k=>cyc _ _ _) a b c k

theorem actual_reduced_YM(T:Jet ℂ)
 (sk:∀i j k,T i k j= -T i j k)(diag:∀i j,T i j j=0)
 (cyc:∀i j k,T i j k+T j k i+T k i j=0)
 (inactiveFirst:∀i k,inactive i→T i i k=0)
 (inactiveLast:∀i k,inactive k→T i i k=0)
 (a:∀i,restrictJet T i 0 1= -restrictJet T i 2 3)
 (b:∀i,restrictJet T i 0 2=restrictJet T i 1 3)
 (c:∀i,restrictJet T i 0 3= -restrictJet T i 1 2):
 divergence T=0:=by
 have D(k:I10):(∑i:I10,sig10 i*T i i k)=0:=by
  by_cases h:inactive k
  · simp [inactiveLast _ _ h]
  · have E:(∑i:I10,sig10 i*T i i k)=T (.inl 1) (.inl 1) k+
     T (.inl 2) (.inl 2) k+T (.inl 3) (.inl 3) k+T (.inr 0) (.inr 0) k:=by
     have sum5(f:Fin 5→ℂ):(∑i,f i)=f 0+f 1+f 2+f 3+f 4:=by
      rw [Fin.sum_univ_succ,Fin.sum_univ_four]
      change f 0+(f 1+f 2+f 3+f 4)=_
      ring
     rw [Fintype.sum_sum_type,sum5,sum5]
     simp only [sig10]
     rw [inactiveFirst (.inl 0) k (by simp [inactive]),
       inactiveFirst (.inl 4) k (by simp [inactive]),inactiveFirst (.inr 1) k (by simp [inactive]),
       inactiveFirst (.inr 2) k (by simp [inactive]),inactiveFirst (.inr 3) k (by simp [inactive]),
       inactiveFirst (.inr 4) k (by simp [inactive])]
     norm_num
    rw [E]
    have H(m:Fin 4):T (.inl 1) (.inl 1) (active m)+T (.inl 2) (.inl 2) (active m)+
      T (.inl 3) (.inl 3) (active m)+T (.inr 0) (.inr 0) (active m)=0:=by
     simpa [Fin.sum_univ_four,restrictJet,active] using restricted_div T sk diag cyc a b c m
    cases k with
    | inl j=>
     fin_cases j
     · exact (h (by simp [inactive])).elim
     · exact H 0
     · exact H 1
     · exact H 2
     · exact (h (by simp [inactive])).elim
    | inr j=>
     fin_cases j
     · exact H 3
     · exact (h (by simp [inactive])).elim
     · exact (h (by simp [inactive])).elim
     · exact (h (by simp [inactive])).elim
     · exact (h (by simp [inactive])).elim
 unfold divergence
 rw [Finset.sum_comm]
 simp only [←Finset.sum_smul,D,zero_smul,Finset.sum_const_zero]
#print axioms ASD_divergence
#print axioms actual_reduced_YM
end AdS5CFT4.SUSY.ClassicalSYM.Monopole
