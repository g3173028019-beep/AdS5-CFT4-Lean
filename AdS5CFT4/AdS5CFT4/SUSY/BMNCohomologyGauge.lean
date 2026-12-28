import AdS5CFT4.SUSY.BMNCohomologyCertificateValue
/-! Genuine matrix gauge invariance of the selected O0′ representative:
the dot and ε triple are the actual trace of two or three complexified
SU(2)-adjoint color matrices with exterior coefficients. Conjugation
by central scalar matrices preserves these traces independently of
fermion ordering. This is a local classical gauge-invariant operator,
not a full quantum gauge/BRST-factorization theorem. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.BMNCohomology
abbrev M:=Matrix (Fin 2) (Fin 2) R
abbrev ME:=Matrix (Fin 2) (Fin 2) E
def cR(a:I):M:=(color a).map (algebraMap ℂ R)
def put(C:M)(e:E):ME:=fun i j=>C i j • e
def fields(x:I→E):ME:=∑a:I,put (cR a) (x a)
lemma put_mul(C D:M)(e z:E):put C e*put D z=put (C*D) (e*z):=by
 ext i j
 simp only [Matrix.mul_apply,put,smul_mul_smul_comm,Finset.sum_smul]
lemma put_trace(C:M)(e:E):Matrix.trace (put C e)=Matrix.trace C • e:=by
 simp [Matrix.trace,put,add_smul]
lemma trace_cmap(C:Bispinor):Matrix.trace (C.map (algebraMap ℂ R))=algebraMap ℂ R C.trace:=by
 simp [Matrix.trace,map_sum]
lemma lift_trace2(a b:I):Matrix.trace (cR a*cR b)=
 if a=b then algebraMap ℂ R (-1/2) else 0:=by
 rw [cR,cR,←Matrix.map_mul,trace_cmap,physical_color_metric]
 split_ifs <;>simp
lemma color_trace3(a b c:I):Matrix.trace (color a*color b*color c)= -(eps a b c:ℂ)/4:=by
 fin_cases a <;>fin_cases b <;>fin_cases c <;>
 norm_num [color,eps,SchurKK.sig,pauli,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,
  Matrix.smul_apply,Complex.I_mul_I] <;>ring_nf <;>
 simp [show Complex.I^3= -Complex.I by rw [pow_succ,Complex.I_sq,neg_one_mul],
       show Complex.I^4=(Complex.I^2)^2 by ring,
       show Complex.I^5=(Complex.I^2)^2*Complex.I by ring,
       show Complex.I^6=(Complex.I^2)^3 by ring,Complex.I_sq,div_eq_mul_inv]
lemma lift_trace3(a b c:I):Matrix.trace (cR a*cR b*cR c)=algebraMap ℂ R (-(eps a b c:ℂ)/4):=by
 simp only [cR,←Matrix.map_mul,trace_cmap,color_trace3]
lemma fieldTrace2(x y:I→E):Matrix.trace (fields x*fields y)=
 ∑a:I,∑b:I,Matrix.trace (cR a*cR b) • (x a*y b):=by
 unfold fields
 simp only [Finset.sum_mul,Finset.mul_sum,put_mul,Matrix.trace_sum,put_trace]
 rw [Finset.sum_comm]
lemma fieldTrace3(x y z:I→E):Matrix.trace (fields x*fields y*fields z)=
 ∑a:I,∑b:I,∑c:I,Matrix.trace (cR a*cR b*cR c) • (x a*y b*z c):=by
 unfold fields
 simp only [Finset.sum_mul,Finset.mul_sum,put_mul,Matrix.trace_sum,put_trace]
 calc
  _=∑ b:I,∑ c:I,∑ a:I,Matrix.trace (cR a*cR b*cR c) • (x a*y b*z c):=Finset.sum_comm
  _=∑ b:I,∑ a:I,∑ c:I,Matrix.trace (cR a*cR b*cR c) • (x a*y b*z c):=by
    apply Finset.sum_congr rfl
    intro b hb
    exact Finset.sum_comm
  _=_:=Finset.sum_comm
def phiField(m:I):ME:=fields (fun c=>algebraMap R E (phi m c))
def psiField(m:I):ME:=fields (psi m)
def traceS(X Y:ME):E:=(-2:R) • Matrix.trace (X*Y)
def traceT(X Y Z:ME):E:=(-4:R) • Matrix.trace (X*Y*Z)
lemma actual_traceS(m n:I):traceS (phiField m) (psiField n)=S m n:=by
 unfold traceS phiField psiField
 rw [fieldTrace2,S_true]
 simp only [lift_trace2,ite_smul,zero_smul]
 simp_rw [Finset.sum_ite_eq,Finset.mem_univ,if_true]
 rw [Finset.smul_sum]
 apply Finset.sum_congr rfl
 intro i hi
 rw [←Algebra.smul_def,smul_smul,smul_smul]
 have H:(-2:R)*algebraMap ℂ R (-1/2)=1:=by
  have C:=congrArg (algebraMap ℂ R) (show (-2:ℂ)*(-1/2)=1 by norm_num)
  simpa only [map_mul,map_neg,map_ofNat,map_one] using C
 rw [H,one_mul]
lemma actual_traceT(m n:I):traceT (psiField m) (psiField n) (psiField n)=T m n:=by
 unfold traceT psiField T
 rw [fieldTrace3]
 simp_rw [Finset.smul_sum,lift_trace3,smul_smul]
 apply Finset.sum_congr rfl;intro a ha
 apply Finset.sum_congr rfl;intro b hb
 apply Finset.sum_congr rfl;intro c hc
 congr 1
 have H:(-4:ℂ)* (-(eps a b c:ℂ)/4)=(eps a b c:ℂ):=by ring
 have C:=congrArg (algebraMap ℂ R) H
 simpa only [map_mul,map_intCast,map_ofNat,map_neg] using C

def lift(M:M):ME:=M.map (algebraMap R E)
def conjugate(U V:M)(X:ME):ME:=lift U*X*lift V
lemma trace_move(U:M)(X:ME):Matrix.trace (lift U*X)=Matrix.trace (X*lift U):=by
 simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,lift,Matrix.map_apply]
 rw [Finset.sum_comm]
 apply Finset.sum_congr rfl;intro i hi
 apply Finset.sum_congr rfl;intro j hj
 exact Algebra.commutes _ _
lemma lift_mul(U V:M):lift (U*V)=lift U*lift V:=by simp [lift,Matrix.map_mul]
lemma inverse_lift(U V:M)(H:V*U=1):lift V*lift U=1:=by rw [←lift_mul,H];simp [lift]
theorem trace_conjugate(U V:M)(H:V*U=1)(X:ME):Matrix.trace (conjugate U V X)=Matrix.trace X:=by
 unfold conjugate
 rw [←trace_move V,←mul_assoc,inverse_lift U V H,one_mul]
lemma conjugate_prod(U V:M)(H:V*U=1)(X Y:ME):
 conjugate U V X*conjugate U V Y=conjugate U V (X*Y):=by
 unfold conjugate
 calc
  _=lift U*X*(lift V*lift U)*Y*lift V:=by simp only [mul_assoc]
  _=_:=by rw [inverse_lift U V H,mul_one]; simp only [mul_assoc]
lemma traceS_conj(U V:M)(H:V*U=1)(X Y:ME):traceS (conjugate U V X) (conjugate U V Y)=traceS X Y:=by
 rw [traceS,conjugate_prod U V H,trace_conjugate U V H];rfl
lemma traceT_conj(U V:M)(H:V*U=1)(X Y Z:ME):
 traceT (conjugate U V X) (conjugate U V Y) (conjugate U V Z)=traceT X Y Z:=by
 rw [traceT,conjugate_prod U V H,conjugate_prod U V H,trace_conjugate U V H];rfl
def tracedO(X Ψ:I→ME):E:=∑n:I,
 (traceS (X n) (Ψ n)-traceS (X (n+1)) (Ψ (n+1)))*
 traceS (X n) (Ψ (n+2))*traceT (Ψ (n+1)) (Ψ n) (Ψ n)
theorem actual_tracedO:tracedO phiField psiField=O0prime:=by
 simp [tracedO,actual_traceS,actual_traceT,O0prime,term,D]
theorem gauge_invariant(U V:M)(H:V*U=1):
 tracedO (fun n=>conjugate U V (phiField n)) (fun n=>conjugate U V (psiField n))=O0prime:=by
 unfold tracedO
 simp_rw [traceS_conj U V H,traceT_conj U V H]
 exact actual_tracedO
#print axioms actual_tracedO
#print axioms gauge_invariant
end AdS5CFT4.SUSY.BMNCohomology
