import AdS5CFT4.SUSY.SL2FiniteSpinTwoDouble
/-! Original collinear conformal lowering on the finite-color
divided-derivative scalar Hilbert space. The one-letter coefficient
n follows from the independently checked singleton K action n²
and n! normalization. Extend as the actual bilinear oscillator
operator (not a lowering rule on symbolic trace labels). -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.SL2Finite
set_option backward.isDefEq.respectTransparency false
def low(N:ℕ):Poly 3 N→ₗ[ℂ]Poly 3 N:=
 ∑p:Ix N,((LinearMap.mulLeft ℂ (X ((0:Fin 3),p))).comp (pderiv ((1:Fin 3),p)).toLinearMap+
   (2:ℂ) • (LinearMap.mulLeft ℂ (X ((1:Fin 3),p))).comp (pderiv ((2:Fin 3),p)).toLinearMap)
lemma low_apply{N:ℕ}(P:Poly 3 N):low N P=
 ∑p:Ix N,(X ((0:Fin 3),p)*pderiv ((1:Fin 3),p) P+(2:ℂ) • (X ((1:Fin 3),p)*pderiv ((2:Fin 3),p) P)):=by
 simp [low,LinearMap.sum_apply,LinearMap.add_apply,LinearMap.smul_apply]
lemma low_mul{N:ℕ}(P Q:Poly 3 N):low N (P*Q)=low N P*Q+P*low N Q:=by
 simp only [low_apply,Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intro p _
 simp only [pderiv_mul,MvPolynomial.smul_eq_C_mul]
 ring
lemma low_const{N:ℕ}(c:ℂ):low N (C c)=0:=by simp [low_apply]
def lm{N:ℕ}(A:Mat N (Poly 3 N)):Mat N (Poly 3 N):=fun i j=>low N (A i j)
lemma lm_mul{N:ℕ}(A B:Mat N (Poly 3 N)):lm (A*B)=lm A*B+A*lm B:=by
 ext i j;simp only [lm,Matrix.mul_apply,Matrix.add_apply,map_sum,Finset.sum_add_distrib,low_mul]
lemma lm_sub{N:ℕ}(A B:Mat N (Poly 3 N)):lm (A-B)=lm A-lm B:=by ext i j;simp [lm,map_sub]
lemma lm_trace{N:ℕ}(A:Mat N (Poly 3 N)):low N (trace A)=trace (lm A):=by simp [lm,Matrix.trace,Matrix.diag,map_sum]
lemma lm_scalar{N:ℕ}(P:Poly 3 N):lm (P • (1:Mat N (Poly 3 N)))=(low N P) • 1:=by
 ext i j
 by_cases E:i=j <;> simp [lm,E,Matrix.one_apply,smul_eq_mul]
def lowering{N:ℕ}(a:Fin 3):Mat N (Poly 3 N):=
 if a=0 then 0 else (a.val:ℂ) • Z (a-1)
lemma lm_Z{N:ℕ}(a:Fin 3):lm (Z (N:=N) a)=lowering a:=by
 apply Matrix.ext
 intro i j
 fin_cases a <;> simp [lm,low_apply,Z,lowering,pderiv_X,Pi.single_apply,Prod.mk.injEq,ite_mul,mul_ite,
   Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.sum_congr,smul_ite,Finset.sum_add_distrib]
lemma lm_S{N:ℕ}(a:Fin 3):
 lm (S (N:=N) a)=if a=0 then 0 else (a.val:ℂ) • S (a-1):=by
 rw [S,lm_sub,lm_scalar,low_mul,ic,low_const,zero_mul,zero_add,lm_trace,lm_Z,lowering]
 fin_cases a <;>simp [S,ic,smul_sub,mul_smul_comm,Matrix.trace_smul,smul_smul]
lemma lm_S0(N:ℕ):lm (S (N:=N) (0:Fin 3))=0:=by simp [lm_S]
lemma lm_S1(N:ℕ):lm (S (N:=N) (1:Fin 3))=S 0:=by norm_num [lm_S]
lemma lm_S2(N:ℕ):lm (S (N:=N) (2:Fin 3))=(2:ℂ) • S 1:=by norm_num [lm_S]
def spinOneS(N:ℕ):Poly 3 N:=T4 N 0 0 0 1
def spinOneD(N:ℕ):Poly 3 N:=T22 N 0 0 0 1
lemma sLower(N:ℕ):
 low N (SA N)=(2:ℂ) • spinOneS N ∧
 low N (SB N)=(2:ℂ) • spinOneS N ∧
 low N (SC N)=(2:ℂ) • spinOneS N:=by
 have A:T4 N 0 0 1 (0:Fin 3)=spinOneS N:=(T4_cycle N 0 0 0 1).symm
 have B:T4 N 0 1 0 (0:Fin 3)=spinOneS N:=(T4_cycle N 0 0 1 0).symm.trans A
 unfold SA SB SC
 constructor
 · simp only [T4,spinOneS,lm_trace,lm_mul,lm_S0,lm_S2,zero_mul,mul_zero,zero_add,add_zero,
    mul_smul_comm,smul_mul_assoc,Matrix.trace_smul]
 constructor <;>
 · simp only [T4,lm_trace,lm_mul,lm_S0,lm_S1,zero_mul,mul_zero,zero_add,add_zero,
    add_mul,mul_add,Matrix.trace_add]
   change T4 N _ _ _ _+T4 N _ _ _ _=_
   simp [A,B,spinOneS,two_smul]
lemma dLower(N:ℕ):
 low N (DA N)=(2:ℂ) • spinOneD N ∧
 low N (DB N)=(2:ℂ) • spinOneD N ∧
 low N (DC N)=(2:ℂ) • spinOneD N:=by
 have E:trace (S (N:=N) (1:Fin 3)*S 0)=trace (S (0:Fin 3)*S 1):=Matrix.trace_mul_comm _ _
 simp only [DA,DB,DC,T22,T2,spinOneD,low_mul,lm_trace,lm_mul,lm_S0,lm_S1,lm_S2,zero_mul,mul_zero,zero_add,add_zero,
   Matrix.trace_add,mul_smul_comm,smul_mul_assoc,Matrix.trace_smul,E,Matrix.trace_zero,zero_mul,mul_zero,zero_add,add_zero]
 constructor
 · trivial
 constructor <;>simp [mul_add,two_smul] <;>ring
def P1(N:ℕ):Poly 3 N:=SA N-SB N
def P2(N:ℕ):Poly 3 N:=SB N-SC N
def P3(N:ℕ):Poly 3 N:=DA N-DB N
def P4(N:ℕ):Poly 3 N:=DB N-DC N
theorem actual_primary_vectors(N:ℕ):
 low N (P1 N)=0∧low N (P2 N)=0∧low N (P3 N)=0∧low N (P4 N)=0:=by
 rcases sLower N with ⟨A,B,C⟩
 rcases dLower N with ⟨D,E,F⟩
 simp only [P1,P2,P3,P4,map_sub,A,B,C,D,E,F,sub_self,true_and]
#print axioms lm_S
#print axioms actual_primary_vectors
end AdS5CFT4.SUSY.SL2Finite
