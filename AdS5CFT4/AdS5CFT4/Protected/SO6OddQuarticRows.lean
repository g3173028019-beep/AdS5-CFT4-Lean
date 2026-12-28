import AdS5CFT4.Protected.SO6TwentySingleRows
noncomputable section
namespace AdS5CFT4.Protected.SixSinglet
open Matrix MvPolynomial Finset
open AdS5CFT4.Perturbative.SO6.Gauss
open scoped Classical
variable {ι:Type*}[Fintype ι][DecidableEq ι]
def fourWord(a b c d:F):P ι:=tr [a,b,c,d]
def oddWord(s t u:F):P ι:=fourWord s s t u-fourWord s s u t
def oddTotal(t u:F):P ι:=∑s:F,oddWord s t u
lemma cyc1(a b c d:F):(fourWord a b c d:P ι)=fourWord b c d a:=by
 simpa [fourWord,tr,word,Matrix.mul_assoc] using trace_cyc4 (field (ι:=ι) a) (field b) (field c) (field d)
lemma cyc2(a b c d:F):(fourWord a b c d:P ι)=fourWord c d a b:=(cyc1 a b c d).trans (cyc1 b c d a)
lemma cyc3(a b c d:F):(fourWord a b c d:P ι)=fourWord d a b c:=(cyc1 d a b c).symm
lemma odd_tzero(t u:F):(oddWord t t u:P ι)=0:=by unfold oddWord;rw [cyc3 t t u t];ring
lemma odd_uzero(t u:F):(oddWord u t u:P ι)=0:=by unfold oddWord;rw [cyc3 u u t u];ring
lemma comm4(a b c d:F):((bracket (field a) (field b):PM ι)*(field c*field d)).trace=fourWord a b c d-fourWord b a c d:=by
 simp [bracket,sub_mul,Matrix.trace_sub,fourWord,tr,word,Matrix.mul_assoc]
lemma odd_comm_raw(φ:P ι→+*ℂ)(T₀:∀s:F,φ (field s).trace=0)(s t u:F):
 φ (commVertex (fourWord s s t u))=2*(Fintype.card ι:ℂ)*(3*φ (fourWord s s t u)-φ (fourWord s s u t)-2*φ (fourWord s t s u)):=by
 change φ (commVertex (tr [s,s,t,u]))=_
 rw [actual_comm_trace4]
 simp only [commCut_same,map_neg,map_add,map_zero,zero_add,add_zero,commCut_opp φ T₀,commCut_adj,map_mul,map_natCast,map_ofNat,comm4,map_sub]
 simp only [cyc1 u s s t,cyc2 s u s t,cyc3 s t u s,cyc3 t s u s,cyc2 t u s s,cyc2 u t s s]
 ring
lemma comm_subOdd(p q:P ι):commVertex (p-q)=commVertex p-commVertex q:=by
 apply eq_sub_of_add_eq;rw [←comm_add,sub_add_cancel]
lemma mixed_subOdd(p q:P ι):scalarLengthTwoOperator (p-q)=scalarLengthTwoOperator p-scalarLengthTwoOperator q:=by
 apply eq_sub_of_add_eq;rw [←mixed_add,sub_add_cancel]
theorem odd_comm(φ:P ι→+*ℂ)(T₀:∀s:F,φ (field s).trace=0)(s t u:F):φ (commVertex (oddWord s t u))=8*(Fintype.card ι:ℂ)*φ (oddWord s t u):=by
 unfold oddWord;rw [comm_subOdd,map_sub,odd_comm_raw φ T₀,odd_comm_raw φ T₀,cyc2 s u s t,map_sub];ring
lemma pair_symm(t u:F):(T t u:P ι)=T u t:=by rw [←trace_pair_word,←trace_pair_word,Matrix.trace_mul_comm]
lemma mix_adj_odd(φ:P ι→+*ℂ)(T₀:∀s:F,φ (field s).trace=0)(s t u:F):
 φ (mixedCut s s 1 (field t*field u))=∑q:F,(φ (T q q)*φ (T t u)+(Fintype.card ι:ℂ)*φ (fourWord q q t u)):=by
 rw [mixedCut,if_pos rfl,map_neg,map_sum,←Finset.sum_neg_distrib]
 apply sum_congr rfl;intro q _
 have H:((field q*(field t*field u)*field q:PM ι).trace)=fourWord q q t u:=by
   calc _=fourWord q t u q:=by simp [fourWord,tr,word,Matrix.mul_assoc]
        _=_:=cyc3 q t u q
 simp only [mixSew,mul_one,map_sub,map_mul,map_ofNat,T₀,zero_mul,Matrix.trace_one,map_natCast,trace_pair_word,H]
 ring
lemma odd_mixed_raw(φ:P ι→+*ℂ)(T₀:∀s:F,φ (field s).trace=0)(s t u:F)(hst:s≠t)(hsu:s≠u)(htu:t≠u):
 φ (scalarLengthTwoOperator (fourWord s s t u))=∑q:F,(φ (T q q)*φ (T t u)+(Fintype.card ι:ℂ)*φ (fourWord q q t u)):=by
 change φ (scalarLengthTwoOperator (tr [s,s,t,u]))=_
 rw [actual_mixed_trace4]
 simp only [mixedCut_unequal _ _ hst,mixedCut_unequal _ _ hsu,mixedCut_unequal _ _ hsu.symm,mixedCut_unequal _ _ htu,map_add,map_zero,add_zero,mix_adj_odd φ T₀]
theorem odd_mixed(φ:P ι→+*ℂ)(T₀:∀s:F,φ (field s).trace=0)(s t u:F)(hst:s≠t)(hsu:s≠u)(htu:t≠u):φ (scalarLengthTwoOperator (oddWord s t u))=(Fintype.card ι:ℂ)*φ (oddTotal t u):=by
 rw [oddWord,mixed_subOdd,map_sub,odd_mixed_raw φ T₀ _ _ _ hst hsu htu,odd_mixed_raw φ T₀ _ _ _ hsu hst htu.symm,pair_symm u t,←Finset.sum_sub_distrib,oddTotal,map_sum,Finset.mul_sum]
 apply sum_congr rfl;intro q _;rw [oddWord,map_sub];ring
theorem odd_row(φ:P ι→+*ℂ)(T₀:∀s:F,φ (field s).trace=0)(s t u:F)(hst:s≠t)(hsu:s≠u)(htu:t≠u):φ (fullVertex (oddWord s t u))=8*(Fintype.card ι:ℂ)*φ (oddWord s t u)+(Fintype.card ι:ℂ)*φ (oddTotal t u):=by
 rw [fullVertex,map_add,odd_comm φ T₀,odd_mixed φ T₀ _ _ _ hst hsu htu]
def oddPacket:P ι:=oddWord 2 0 1+oddWord 3 0 1+oddWord 4 0 1+oddWord 5 0 1
lemma packet_total:(oddTotal 0 1:P ι)=oddPacket:=by rw [oddTotal,Fin.sum_univ_six,odd_tzero,odd_uzero];simp [oddPacket]
theorem physical_trace_flavor(φ:P ι→+*ℂ)(T₀:∀s:F,φ (field s).trace=0):φ (fullVertex oddPacket)=12*(Fintype.card ι:ℂ)*φ oddPacket:=by
 conv_lhs=>unfold oddPacket
 simp only [full_add,map_add,odd_row φ T₀ 2 0 1 (by decide) (by decide) (by decide),odd_row φ T₀ 3 0 1 (by decide) (by decide) (by decide),odd_row φ T₀ 4 0 1 (by decide) (by decide) (by decide),odd_row φ T₀ 5 0 1 (by decide) (by decide) (by decide),packet_total]
 unfold oddPacket;simp only [map_add];ring
theorem physical_traceless_flavor(φ:P ι→+*ℂ)(T₀:∀s:F,φ (field s).trace=0)(s r t u:F)(hst:s≠t)(hsu:s≠u)(hrt:r≠t)(hru:r≠u)(htu:t≠u):φ (fullVertex (oddWord s t u-oddWord r t u))=8*(Fintype.card ι:ℂ)*φ (oddWord s t u-oddWord r t u):=by
 rw [Hsub20,map_sub,odd_row φ T₀ s t u hst hsu htu,odd_row φ T₀ r t u hrt hru htu,map_sub];ring
#print axioms odd_comm
#print axioms odd_mixed
#print axioms odd_row
#print axioms physical_trace_flavor
#print axioms physical_traceless_flavor
end AdS5CFT4.Protected.SixSinglet
