import AdS5CFT4.SUSY.SL2FiniteTrace4Deriv
/-! All actual cuts of a double trace of two pairs. There are
four same-trace ordered cuts (splitting each pair) and eight
cross-trace ordered cuts (joining traces). The matrix polynomials
are literal SU(N) center-subtracted coordinates. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SL2Finite
set_option backward.isDefEq.respectTransparency false
def T2{K:ℕ}(N:ℕ)(i j:Fin K):Poly K N:=trace (S i*S j)
lemma T2_swap{K:ℕ}(N:ℕ)(i j:Fin K):T2 N i j=T2 N j i:=Matrix.trace_mul_comm _ _
def T22{K:ℕ}(N:ℕ)(i j k l:Fin K):Poly K N:=T2 N i j*T2 N k l
def cut1{K N:ℕ}(p:Ix N)(i:Fin K):Poly K N:=trace (PE (ic K N) p*S i)
lemma d_T2{K:ℕ}(N:ℕ)(c:Fin K)(p:Ix N)(i j:Fin K):
 pderiv (c,p) (T2 N i j)=δ c i • cut1 p j+δ c j • cut1 p i:=by
 unfold T2 cut1
 rw [dm_trace,dm_mul,dm_S,dm_S]
 simp only [smul_mul_assoc,mul_smul_comm,Matrix.trace_add,Matrix.trace_smul]
 rw [Matrix.trace_mul_comm (S i)]
lemma d_cut1{K N:ℕ}(e:Fin K)(p q:Ix N)(i:Fin K):
 pderiv (e,q) (cut1 p i)=δ e i • trace (PE (ic K N) p*PE (ic K N) q):=by
 unfold cut1
 rw [dm_trace,dm_mul,dm_PE,dm_S]
 simp only [zero_mul,zero_add,mul_smul_comm,Matrix.trace_smul]
lemma T2_sew{K N:ℕ}(a b:Fin K):
 (∑p:Ix N,∑q:Ix N,coefficient a b p q*trace (PE (ic K N) p*PE (ic K N) q))=
 splitRead a b (1:Mat N (Poly K N)) 1:=by
 simpa only [Matrix.mul_one] using actual_split_read (N:=N) a b (1:Mat N (Poly K N)) 1
lemma join_sew{K N:ℕ}(a b i j:Fin K):
 (∑p:Ix N,∑q:Ix N,coefficient a b p q*cut1 p i*cut1 q j)=
 joinRead (N:=N) a b (S i) (S j):=by
 unfold cut1
 exact actual_join_read a b _ _
theorem actual_trace2_cut{K:ℕ}(N:ℕ)(a b c e i j:Fin K):
 V a b c e (T2 N i j)=
 (δ c i*δ e j+δ c j*δ e i) • splitRead a b (1:Mat N (Poly K N)) 1:=by
 simp only [V,d_T2,d_cut1,map_add,pd_smul,mul_add,mul_smul_comm,Finset.sum_add_distrib,←Finset.smul_sum,T2_sew,smul_smul,add_smul]
def joinCut{K N:ℕ}(a b c e i j k l:Fin K):Poly K N:=
 δ c i • δ e k • joinRead a b (S j) (S l)+
 δ c i • δ e l • joinRead a b (S j) (S k)+
 δ c j • δ e k • joinRead a b (S i) (S l)+
 δ c j • δ e l • joinRead a b (S i) (S k)
lemma cut_cross{K:ℕ}(N:ℕ)(a b c e i j k l:Fin K):
 (∑p:Ix N,∑q:Ix N,coefficient a b p q*(pderiv (c,p) (T2 N i j)*pderiv (e,q) (T2 N k l)))=
 joinCut a b c e i j k l:=by
 simp only [d_T2,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,Finset.sum_add_distrib,←Finset.smul_sum,←mul_assoc]
 simp_rw [join_sew]
 unfold joinCut
 module
theorem actual_double_trace_cuts{K:ℕ}(N:ℕ)(a b c e i j k l:Fin K):
 V a b c e (T22 N i j k l)=
 V a b c e (T2 N i j)*T2 N k l+T2 N i j*V a b c e (T2 N k l)+
 joinCut a b c e i j k l+joinCut a b c e k l i j:=by
 -- First derivatives distribute over both original trace
 -- factors, and second derivatives can hit either factor.
 unfold T22
 simp only [V,pderiv_mul,map_add,add_mul,mul_add,Finset.sum_add_distrib]
 have C (p q:Ix N):coefficient a b p q*
   (pderiv (e,q) (pderiv (c,p) (T2 N i j))*T2 N k l)=
   (coefficient a b p q*pderiv (e,q) (pderiv (c,p) (T2 N i j)))*T2 N k l:=by ring
 have D(p q:Ix N):coefficient a b p q*
   (T2 N i j*pderiv (e,q) (pderiv (c,p) (T2 N k l)))=
   T2 N i j*(coefficient a b p q*pderiv (e,q) (pderiv (c,p) (T2 N k l))):=by ring
 have E(p q:Ix N):coefficient a b p q*
   (pderiv (e,q) (T2 N i j)*pderiv (c,p) (T2 N k l))=
   coefficient a b p q*(pderiv (c,p) (T2 N k l)*pderiv (e,q) (T2 N i j)):=by ring
 simp_rw [C,D,E,←Finset.sum_mul,←Finset.mul_sum,cut_cross]
 abel
#print axioms actual_trace2_cut
#print axioms actual_double_trace_cuts
end AdS5CFT4.SUSY.SL2Finite
