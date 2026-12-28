import AdS5CFT4.Protected.SO6TwentyAllRankWeights
noncomputable section
namespace AdS5CFT4.Protected.TwentyKSource.Long
open AdS5CFT4.Protected.TwentyKSource Matrix Finset MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
variable {ι a:Type*}[Fintype ι][DecidableEq ι][Fintype a][DecidableEq a]
abbrev ZFields(a ι:Type*):=F→Matrix a a (P ι)
def pktA(Z:ZFields a ι)(s t:F):P ι:=(Z s*Z s*Z t*Z t).trace
def pktB(Z:ZFields a ι)(s t:F):P ι:=(Z s*Z t*Z s*Z t).trace
def pktC(s t:F):P ι:=T s s*T t t
def pktE(s t:F):P ι:=T s t*T s t
def packet(Z:ZFields a ι)(i:Fin 4)(s t:F):P ι:=![pktA Z s t,pktB Z s t,pktC s t,pktE s t] i
lemma A_sym(Z:ZFields a ι)(s t:F):pktA Z s t=pktA Z t s:=by
 unfold pktA
 calc _=((Z s*Z s)*(Z t*Z t)).trace:=by rw [mul_assoc (Z s*Z s)]
      _=((Z t*Z t)*(Z s*Z s)).trace:=Matrix.trace_mul_comm _ _
      _=_:=by rw [mul_assoc (Z t*Z t)]
lemma B_sym(Z:ZFields a ι)(s t:F):pktB Z s t=pktB Z t s:=by
 unfold pktB
 calc _=(Z s*(Z t*Z s*Z t)).trace:=by rw [show Z s*Z t*Z s*Z t=Z s*(Z t*Z s*Z t) by noncomm_ring]
      _=((Z t*Z s*Z t)*Z s).trace:=Matrix.trace_mul_comm _ _
      _=_:=rfl
lemma packet_sym(Z:ZFields a ι)(i:Fin 4)(s t:F):packet Z i s t=packet Z i t s:=by
 fin_cases i
 · exact A_sym Z s t
 · exact B_sym Z s t
 · change T s s*T t t=T t t*T s s;ring
 · change T s t*T s t=T t s*T t s;rw [symT s t]
def flavorMatch(s t u v:F):Prop:=(u=s∧v=t)∨(u=t∧v=s)
def d(n:ℂ):ℂ:=n^2-1
def tab(n:ℂ):Matrix (Fin 4) (Fin 4) ℂ:=
 !![d n*((d n)^2-2*d n+9)/n^2,4*d n*(2-d n)/n^2,4*(d n)^2/n,2*d n*(d n-1)/n;
 4*d n*(2-d n)/n^2,2*d n*((d n)^2+5)/n^2,-4*d n/n,4*(d n)^2/n;
 4*(d n)^2/n,-4*d n/n,4*(d n)^2,4*d n;
 2*d n*(d n-1)/n,4*(d n)^2/n,4*d n,2*d n*(d n+1)]
/-- Independent historical measured two-flavor Hermitian traceless
color packet Gram and orthogonal Wick flavor support, explicit
physical premise; Z still actual polynomial coordinate matrices. -/
structure PairFacts(n:ℂ)(Z:ZFields a ι):Prop where
 gram:∀i j:Fin 4,∀s t:F,s≠t→Gaussian.inner (packet Z i s t) (packet Z j s t)=tab n i j
 orth:∀i j:Fin 4,∀s t u v:F,¬flavorMatch s t u v→Gaussian.inner (packet Z i s t) (packet Z j u v)=0
theorem true_pair_read(n:ℂ)(Z:ZFields a ι)(G:PairFacts n Z)(i j:Fin 4)(s t u v:F)(huv:u≠v):
 Gaussian.inner (packet Z i s t) (packet Z j u v)=if flavorMatch s t u v then tab n i j else 0:=by
 by_cases H:flavorMatch s t u v
 · rw [if_pos H];rcases H with ⟨hu,hv⟩|⟨hu,hv⟩
   · subst u;subst v;exact G.gram i j s t huv
   · subst u;subst v;rw [packet_sym Z j t s];exact G.gram i j s t huv.symm
 · rw [if_neg H];exact G.orth i j s t u v H
def lo:Fin 2→F:=![0,1]
def hi:Fin 4→F:=![2,3,4,5]
lemma low_high(s:Fin 2)(i:Fin 4):lo s≠hi i:=by fin_cases s <;>fin_cases i <;>decide
lemma match_rows(s r:Fin 2)(i j:Fin 4):flavorMatch (lo s) (hi i) (lo r) (hi j) ↔ s=r∧i=j:=by
 fin_cases s <;>fin_cases r <;>fin_cases i <;>fin_cases j <;>norm_num [flavorMatch,lo,hi]
def rsum(Z:ZFields a ι)(i:Fin 4)(s:Fin 2):P ι:=∑t:Fin 4,packet Z i (lo s) (hi t)
def wrow(Z:ZFields a ι)(i:Fin 4):P ι:=rsum Z i 0-rsum Z i 1
lemma row_blocks(n:ℂ)(Z:ZFields a ι)(G:PairFacts n Z)(i j:Fin 4)(s r:Fin 2):
 Gaussian.inner (rsum Z i s) (rsum Z j r)=if s=r then 4*tab n i j else 0:=by
 unfold rsum
 simp_rw [iSumL,iSumR,true_pair_read n Z G _ _ _ _ _ _ (low_high _ _),match_rows]
 by_cases H:s=r
 · subst r;simp [sum_const,nsmul_eq_mul] <;>ring
 · simp [H]
theorem actual_weighted_gram(n:ℂ)(Z:ZFields a ι)(G:PairFacts n Z)(i j:Fin 4):Gaussian.inner (wrow Z i) (wrow Z j)=8*tab n i j:=by
 unfold wrow;rw [iSubL,iSubR,iSubR,row_blocks n Z G,row_blocks n Z G,row_blocks n Z G,row_blocks n Z G];norm_num;ring
lemma diag_orth_row(n:ℂ)(Z:ZFields a ι)(G:PairFacts n Z)(i j:Fin 4)(s:F):Gaussian.inner (packet Z i s s) (wrow Z j)=0:=by
 unfold wrow rsum;rw [iSubR,iSumR,iSumR]
 have E(r:Fin 2)(t:Fin 4):Gaussian.inner (packet Z i s s) (packet Z j (lo r) (hi t))=0:=by
   apply G.orth
   intro H;rcases H with ⟨A,B⟩|⟨A,B⟩ <;>exact low_high r t (A.trans B.symm)
 simp [E]
def diagP(Z:ZFields a ι)(i:Fin 4):P ι:=packet Z i 0 0-packet Z i 1 1
lemma diagP_orth(n:ℂ)(Z:ZFields a ι)(G:PairFacts n Z)(i j:Fin 4):Gaussian.inner (diagP Z i) (wrow Z j)=0:=by unfold diagP;rw [iSubL,diag_orth_row n Z G,diag_orth_row n Z G,sub_zero]
lemma actual_C_split(Z:ZFields a ι):(sourceC (ι:=ι) 0 1)=diagP Z 2+wrow Z 2:=by
 unfold sourceC H;rw [K_trace]
 simp [diagP,wrow,rsum,packet,pktC,lo,hi,Fin.sum_univ_six,Fin.sum_univ_four];ring
lemma actual_E_split(Z:ZFields a ι):(sourceE (ι:=ι) 0 1)=diagP Z 3+wrow Z 3:=by
 unfold sourceE row
 simp [diagP,wrow,rsum,packet,pktE,lo,hi,Fin.sum_univ_six,Fin.sum_univ_four,symT (ι:=ι) 1 0];ring
lemma addL(p q g:P ι):Gaussian.inner (p+q) g=Gaussian.inner p g+Gaussian.inner q g:=by
 unfold Gaussian.inner;simp_rw [map_add,add_mul];exact integral_add (Gaussian.integrable_pair p g) (Gaussian.integrable_pair q g)
def delta(Z:ZFields a ι):P ι:=wrow Z 0-wrow Z 1
theorem actual_delta_read(Z:ZFields a ι):delta Z=((∑t:F,pktA Z 0 t)-(∑t:F,pktA Z 1 t))-((∑t:F,pktB Z 0 t)-(∑t:F,pktB Z 1 t)):=by
 unfold delta wrow rsum
 have E0:pktA Z 0 0=pktB Z 0 0:=rfl
 have E1:pktA Z 1 1=pktB Z 1 1:=rfl
 simp [packet,lo,hi,Fin.sum_univ_four,Fin.sum_univ_six,A_sym Z 1 0,B_sym Z 1 0,E0,E1] <;>ring
theorem actual_DD(n:ℂ)(hn:n≠0)(Z:ZFields a ι)(G:PairFacts n Z):Gaussian.inner (delta Z) (delta Z)=24*d n*n^2:=by
 unfold delta;rw [iSubL,iSubR,iSubR,actual_weighted_gram n Z G,actual_weighted_gram n Z G,actual_weighted_gram n Z G,actual_weighted_gram n Z G]
 norm_num [tab,d]
 field_simp [hn];ring
theorem actual_CD(n:ℂ)(hn:n≠0)(Z:ZFields a ι)(G:PairFacts n Z):Gaussian.inner (sourceC (ι:=ι) 0 1) (delta Z)=32*d n*n:=by
 rw [actual_C_split Z,delta,addL,iSubR,iSubR,diagP_orth n Z G,diagP_orth n Z G,actual_weighted_gram n Z G,actual_weighted_gram n Z G]
 norm_num [tab,d];field_simp [hn];ring
theorem actual_ED(n:ℂ)(hn:n≠0)(Z:ZFields a ι)(G:PairFacts n Z):Gaussian.inner (sourceE (ι:=ι) 0 1) (delta Z)= -16*d n*n:=by
 rw [actual_E_split Z,delta,addL,iSubR,iSubR,diagP_orth n Z G,diagP_orth n Z G,actual_weighted_gram n Z G,actual_weighted_gram n Z G]
 norm_num [tab,d];field_simp [hn];ring
#print axioms actual_weighted_gram
#print axioms actual_delta_read
#print axioms actual_DD
#print axioms actual_CD
#print axioms actual_ED
end AdS5CFT4.Protected.TwentyKSource.Long
