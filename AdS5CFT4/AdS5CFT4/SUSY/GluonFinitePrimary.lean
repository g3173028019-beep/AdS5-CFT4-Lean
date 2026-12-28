import AdS5CFT4.SUSY.GluonFiniteColorRead
import AdS5CFT4.SUSY.GluonCollinearGenerators
/-! Actual finite-color conformal lowering from the physical
F^+ divided jet coefficients 3,4. This operator is extended
over the original coordinate polynomials by its genuine
matrix derivative, including the traceless projection.
The primary combinations are consequently 3SA−2SB etc.,
not the old scalar (equal norm) descendants. -/
noncomputable section
open Matrix BigOperators MvPolynomial
namespace AdS5CFT4.SUSY.GluonCollinear
open SL2Finite
set_option backward.isDefEq.respectTransparency false
def klow(N:ℕ):Poly 3 N→ₗ[ℂ]Poly 3 N:=
 ∑p:Ix N,((3:ℂ) • (LinearMap.mulLeft ℂ (X ((0:Fin 3),p))).comp (pderiv ((1:Fin 3),p)).toLinearMap+
   (4:ℂ) • (LinearMap.mulLeft ℂ (X ((1:Fin 3),p))).comp (pderiv ((2:Fin 3),p)).toLinearMap)
lemma klow_apply{N:ℕ}(F:Poly 3 N):klow N F=
 ∑p:Ix N,((3:ℂ) • (X ((0:Fin 3),p)*pderiv ((1:Fin 3),p) F)+(4:ℂ) • (X ((1:Fin 3),p)*pderiv ((2:Fin 3),p) F)):=by
 simp [klow,LinearMap.sum_apply,LinearMap.add_apply,LinearMap.smul_apply]
lemma klow_mul{N:ℕ}(F G:Poly 3 N):klow N (F*G)=klow N F*G+F*klow N G:=by
 simp only [klow_apply,Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib,smul_mul_assoc,mul_smul_comm]
 apply Finset.sum_congr rfl;intro p _
 simp only [pderiv_mul,MvPolynomial.smul_eq_C_mul]
 ring
lemma klow_const{N:ℕ}(c:ℂ):klow N (C c)=0:=by simp [klow_apply]
def km{N:ℕ}(M:Mat N (Poly 3 N)):Mat N (Poly 3 N):=fun i j=>klow N (M i j)
lemma km_mul{N:ℕ}(M Q:Mat N (Poly 3 N)):km (M*Q)=km M*Q+M*km Q:=by
 ext i j;simp only [km,Matrix.mul_apply,Matrix.add_apply,map_sum,Finset.sum_add_distrib,klow_mul]
lemma km_sub{N:ℕ}(M Q:Mat N (Poly 3 N)):km (M-Q)=km M-km Q:=by ext i j;simp [km,map_sub]
lemma km_trace{N:ℕ}(M:Mat N (Poly 3 N)):klow N (trace M)=trace (km M):=by simp [km,Matrix.trace,Matrix.diag,map_sum]
lemma km_scalar{N:ℕ}(F:Poly 3 N):km (F • (1:Mat N (Poly 3 N)))=(klow N F) • 1:=by
 ext i j;by_cases E:i=j<;>simp [km,E,Matrix.one_apply,smul_eq_mul]
def glower{N:ℕ}(a:Fin 3):Mat N (Poly 3 N):=
 if a=0 then 0 else (a.val+2:ℂ) • Z (a-1)
lemma km_Z{N:ℕ}(a:Fin 3):km (Z (N:=N) a)=glower a:=by
 apply Matrix.ext;intro i j
 fin_cases a<;>simp [km,klow_apply,Z,glower,pderiv_X,Pi.single_apply,Prod.mk.injEq,ite_mul,mul_ite,
  Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.sum_congr,smul_ite,Finset.sum_add_distrib]<;>norm_num
lemma km_S{N:ℕ}(a:Fin 3):km (S (N:=N) a)=if a=0 then 0 else (a.val+2:ℂ) • S (a-1):=by
 rw [S,km_sub,km_scalar,klow_mul,ic,klow_const,zero_mul,zero_add,km_trace,km_Z,glower]
 fin_cases a<;>simp [S,ic,smul_sub,mul_smul_comm,Matrix.trace_smul,smul_smul]
lemma km_S0(N:ℕ):km (S (N:=N) (0:Fin 3))=0:=by simp [km_S]
lemma km_S1(N:ℕ):km (S (N:=N) (1:Fin 3))=(3:ℂ) • S 0:=by norm_num [km_S]
lemma km_S2(N:ℕ):km (S (N:=N) (2:Fin 3))=(4:ℂ) • S 1:=by norm_num [km_S]
def gSpinOneS(N:ℕ):Poly 3 N:=T4 N 0 0 0 1
def gSpinOneD(N:ℕ):Poly 3 N:=T22 N 0 0 0 1
lemma gLower_single(N:ℕ):
 klow N (SA N)=(4:ℂ) • gSpinOneS N ∧ klow N (SB N)=(6:ℂ) • gSpinOneS N ∧ klow N (SC N)=(6:ℂ) • gSpinOneS N:=by
 have A:T4 N 0 0 1 (0:Fin 3)=gSpinOneS N:=(T4_cycle N 0 0 0 1).symm
 have B:T4 N 0 1 0 (0:Fin 3)=gSpinOneS N:=(T4_cycle N 0 0 1 0).symm.trans A
 unfold SA SB SC
 constructor
 · simp only [T4,gSpinOneS,km_trace,km_mul,km_S0,km_S2,zero_mul,mul_zero,zero_add,add_zero,
    mul_smul_comm,smul_mul_assoc,Matrix.trace_smul]
 constructor <;>
 · simp only [T4,km_trace,km_mul,km_S0,km_S1,zero_mul,mul_zero,zero_add,add_zero,
    add_mul,mul_add,Matrix.trace_add,mul_smul_comm,smul_mul_assoc,Matrix.trace_smul]
   change (3:ℂ) • T4 N _ _ _ _+(3:ℂ) • T4 N _ _ _ _=_
   simp only [A,B,gSpinOneS]
   module
lemma gLower_double(N:ℕ):
 klow N (DA N)=(4:ℂ) • gSpinOneD N ∧ klow N (DB N)=(6:ℂ) • gSpinOneD N ∧ klow N (DC N)=(6:ℂ) • gSpinOneD N:=by
 have E:trace (S (N:=N) (1:Fin 3)*S 0)=trace (S (0:Fin 3)*S 1):=Matrix.trace_mul_comm _ _
 simp only [DA,DB,DC,T22,T2,gSpinOneD,klow_mul,km_trace,km_mul,km_S0,km_S1,km_S2,zero_mul,mul_zero,zero_add,add_zero,
  Matrix.trace_add,mul_smul_comm,smul_mul_assoc,Matrix.trace_smul,E,Matrix.trace_zero,zero_mul,mul_zero,zero_add,add_zero]
 constructor
 · trivial
 constructor<;>simp [mul_add,MvPolynomial.smul_eq_C_mul,map_ofNat]<;>ring
def Q1(N:ℕ):Poly 3 N:=(3:ℂ) • SA N-(2:ℂ) • SB N
def Q2(N:ℕ):Poly 3 N:=SB N-SC N
def Q3(N:ℕ):Poly 3 N:=(3:ℂ) • DA N-(2:ℂ) • DB N
def Q4(N:ℕ):Poly 3 N:=DB N-DC N
theorem genuine_primary(N:ℕ):klow N (Q1 N)=0∧klow N (Q2 N)=0∧klow N (Q3 N)=0∧klow N (Q4 N)=0:=by
 obtain ⟨a,b,c⟩:=gLower_single N
 obtain ⟨d,e,f⟩:=gLower_double N
 simp only [Q1,Q2,Q3,Q4,map_sub,map_smul,a,b,c,d,e,f]
 refine ⟨?_,?_,?_,?_⟩ <;> module
#print axioms gLower_single
#print axioms gLower_double
#print axioms genuine_primary
end AdS5CFT4.SUSY.GluonCollinear
