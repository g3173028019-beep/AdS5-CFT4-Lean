import AdS5CFT4.SUSY.SL2FiniteSU
/-! All ordered derivative cuts of a genuine single trace of
four divided-derivative scalar letters. The twelve cuts become
the explicit original two-commutator split sewings, including
nonadjacent cuts that produce double traces. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SL2Finite
set_option backward.isDefEq.respectTransparency false
def T4{K:ℕ}(N:ℕ)(i j k l:Fin K):Poly K N:=trace (S i*S j*S k*S l)
lemma cycle4{R:Type*}[CommRing R]{N:ℕ}(A B C D:Mat N R):
 trace (A*B*C*D)=trace (B*C*D*A):=by
 rw [show A*B*C*D=A*(B*C*D) from by simp [mul_assoc],Matrix.trace_mul_comm]
lemma T4_cycle{K:ℕ}(N:ℕ)(i j k l:Fin K):T4 N i j k l=T4 N j k l i:=cycle4 _ _ _ _
def cut3{K N:ℕ}(p:Ix N)(i j k:Fin K):Poly K N:=
 trace (PE (ic K N) p*S i*S j*S k)
lemma d_T4{K:ℕ}(N:ℕ)(c:Fin K)(p:Ix N)(i j k l:Fin K):
 pderiv (c,p) (T4 N i j k l)=
 δ c i • cut3 p j k l+δ c j • cut3 p k l i+
 δ c k • cut3 p l i j+δ c l • cut3 p i j k:=by
 unfold T4 cut3
 rw [dm_trace]
 simp only [dm_mul,dm_S,Matrix.mul_add,Matrix.add_mul,Matrix.trace_add,smul_mul_assoc,mul_smul_comm,Matrix.trace_smul]
 have A:trace (S i*PE (ic K N) p*S k*S l)=trace (PE (ic K N) p*S k*S l*S i):=cycle4 _ _ _ _
 have B:trace (S i*S j*PE (ic K N) p*S l)=trace (PE (ic K N) p*S l*S i*S j):=
  (cycle4 _ _ _ _).trans (cycle4 _ _ _ _)
 have C:trace (S i*S j*S k*PE (ic K N) p)=trace (PE (ic K N) p*S i*S j*S k):=by
  rw [Matrix.trace_mul_comm];simp [mul_assoc]
 rw [A,B,C]
lemma d_cut3{K N:ℕ}(e:Fin K)(p q:Ix N)(i j k:Fin K):
 pderiv (e,q) (cut3 p i j k)=
 δ e i • trace (PE (ic K N) p*PE (ic K N) q*S j*S k)+
 δ e j • trace (PE (ic K N) p*S i*PE (ic K N) q*S k)+
 δ e k • trace (PE (ic K N) p*S i*S j*PE (ic K N) q):=by
 unfold cut3
 rw [dm_trace]
 simp only [dm_mul,dm_PE,dm_S,Matrix.mul_add,Matrix.add_mul,zero_mul,zero_add,
  smul_mul_assoc,mul_smul_comm,Matrix.trace_add,Matrix.trace_smul]
def cutRead{K N:ℕ}(a b e i j k:Fin K):Poly K N:=
 δ e i • splitRead a b 1 (S j*S k)+
 δ e j • splitRead a b (S i) (S k)+
 δ e k • splitRead a b (S i*S j) 1
lemma cut_sew{K N:ℕ}(a b e i j k:Fin K):
 (∑p:Ix N,∑q:Ix N,coefficient a b p q*pderiv (e,q) (cut3 p i j k))=
 cutRead (N:=N) a b e i j k:=by
 simp only [d_cut3,mul_add,mul_smul_comm,Finset.sum_add_distrib,←Finset.smul_sum]
 unfold cutRead
 have A(p q:Ix N):trace (PE (ic K N) p*PE (ic K N) q*S j*S k)=
    trace (PE (ic K N) p*1*PE (ic K N) q*(S j*S k)):=by simp [mul_assoc]
 have B(p q:Ix N):trace (PE (ic K N) p*S i*S j*PE (ic K N) q)=
    trace (PE (ic K N) p*(S i*S j)*PE (ic K N) q*1):=by simp [mul_assoc]
 simp_rw [A,B,actual_split_read]
lemma pd_smul{K N:ℕ}(e:Fin K)(q:Ix N)(c:ℂ)(P:Poly K N):
 pderiv (e,q) (c • P)=c • pderiv (e,q) P:=by
 simp only [MvPolynomial.smul_eq_C_mul,pderiv_C_mul]
theorem actual_trace4_cuts{K:ℕ}(N:ℕ)(a b c e i j k l:Fin K):
 V a b c e (T4 N i j k l)=
 δ c i • cutRead a b e j k l+δ c j • cutRead a b e k l i+
 δ c k • cutRead a b e l i j+δ c l • cutRead a b e i j k:=by
 simp only [V,d_T4,map_add,pd_smul,mul_add,mul_smul_comm,Finset.sum_add_distrib,←Finset.smul_sum,cut_sew]
#print axioms actual_trace4_cuts
end AdS5CFT4.SUSY.SL2Finite
