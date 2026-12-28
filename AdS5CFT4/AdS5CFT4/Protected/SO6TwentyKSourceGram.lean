import AdS5CFT4.Protected.IndependentLightGaussianQuadratic
import Mathlib.Algebra.MvPolynomial.PDeriv
noncomputable section
namespace AdS5CFT4.Protected.TwentyKSource
open Finset MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
open AdS5CFT4.Protected
variable {ι:Type*}[Fintype ι][DecidableEq ι]
abbrev F:=Fin 6
abbrev P(ι:Type*):=MvPolynomial (F×ι) ℂ
def x(s:F)(a:ι):P ι:=X (s,a)
def T(s t:F):P ι:=∑a:ι,x s a*x t a
def K:P ι:=∑e:F×ι,(X e:P ι)^2
def H(s r:F):P ι:=T s s-T r r
def row(s:F):P ι:=∑t:F,T s t*T s t
def sourceC(s r:F):P ι:=K*H s r
def sourceE(s r:F):P ι:=row s-row r
lemma K_trace:(K:P ι)=∑s:F,T s s:=by unfold K T x;rw [Fintype.sum_prod_type];simp [pow_two]
lemma dx(i s:F)(a b:ι):pderiv (i,a) (x s b:P ι)=if i=s∧a=b then 1 else 0:=by unfold x;rw [pderiv_X];simp [Pi.single_apply,Prod.ext_iff,eq_comm]
lemma dT(i:F)(b:ι)(s t:F):pderiv (i,b) (T s t:P ι)=(if i=s then x t b else 0)+(if i=t then x s b else 0):=by
 unfold T
 simp only [map_sum,pderiv_mul,dx,ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero,sum_add_distrib,ite_and]
 by_cases A:i=s <;>by_cases B:i=t <;>simp only [A,B,ite_true,ite_false,sum_const_zero,sum_ite_eq',mem_univ] <;>simp

def lap(p:P ι):P ι:=∑e:F×ι,pderiv e (pderiv e p)
def grad(p q:P ι):P ι:=∑e:F×ι,pderiv e p*pderiv e q
lemma lap_sub(p q:P ι):lap (p-q)=lap p-lap q:=by simp [lap,map_sub,sum_sub_distrib]
lemma lap_sum {κ:Type*}[Fintype κ](p:κ→P ι):lap (∑a,p a)=∑a,lap (p a):=by unfold lap;simp_rw [map_sum];exact sum_comm
lemma lap_product(p q:P ι):lap (p*q)=lap p*q+2*grad p q+p*lap q:=by
 unfold lap grad
 have E(e:F×ι):pderiv e (pderiv e (p*q))=pderiv e (pderiv e p)*q+2*(pderiv e p*pderiv e q)+p*pderiv e (pderiv e q):=by
   simp [pderiv_mul];ring
 simp_rw [E,sum_add_distrib,←sum_mul,←mul_sum]
lemma dK(e:F×ι):pderiv e (K:P ι)=2*X e:=by
 unfold K
 simp only [map_sum,pderiv_pow,show 2-1=1 by decide,pow_one,pderiv_X,Pi.single_apply,mul_ite,mul_one,mul_zero]
 simp
lemma lapK:lap (K:P ι)=12*(Fintype.card ι:P ι):=by
 unfold lap
 have E(e:F×ι):pderiv e (pderiv e (K:P ι))=2:=by rw [dK,show (2:P ι)=C (2:ℂ) from (map_ofNat (C:ℂ→+*P ι) 2).symm];simp [pderiv_X]
 simp_rw [E,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat];ring
lemma lapT(s t:F):lap (T s t:P ι)=if s=t then 2*(Fintype.card ι:P ι) else 0:=by
 unfold lap;rw [Fintype.sum_prod_type,sum_comm]
 have E(i:F)(a:ι):pderiv (i,a) (pderiv (i,a) (T s t:P ι))=if i=s∧i=t then 2 else 0:=by
   rw [dT]
   by_cases h:s=t
   · subst t;by_cases A:i=s <;>simp [A,dx] <;>ring
   · by_cases A:i=s
     · subst i;simp [h,dx]
     · by_cases B:i=t
       · subst i;simp [A,h,dx]
       · simp [A,B,dx]
 simp_rw [E]
 by_cases A:s=t
 · subst t;simp [sum_const,nsmul_eq_mul];ring
 · have Z(i:F):¬(i=s∧i=t):=fun h=>A (h.1.symm.trans h.2)
   simp [Z,A]
lemma gradKT(s:F):grad K (T s s:P ι)=4*T s s:=by
 unfold grad;rw [Fintype.sum_prod_type,sum_comm]
 have E(i:F)(a:ι):pderiv (i,a) (K:P ι)*pderiv (i,a) (T s s) = if i=s then 4*(x s a*x s a) else 0:=by
   rw [dK,dT]
   by_cases A:i=s <;>simp [A,x] <;>ring
 simp_rw [E];simp [T,←mul_sum]
lemma gradTT(s t:F):grad (T s t:P ι) (T s t)=if s=t then 4*T s s else T s s+T t t:=by
 unfold grad;rw [Fintype.sum_prod_type,sum_comm]
 by_cases A:s=t
 · subst t
   have E(i:F)(a:ι):pderiv (i,a) (T s s:P ι)*pderiv (i,a) (T s s)=if i=s then 4*(x s a*x s a) else 0:=by
     rw [dT];by_cases B:i=s <;>simp [B] <;>ring
   simp_rw [E];simp [T,←mul_sum]
 · have E(i:F)(a:ι):pderiv (i,a) (T s t:P ι)*pderiv (i,a) (T s t)=(if i=s then x t a*x t a else 0)+(if i=t then x s a*x s a else 0):=by
     rw [dT]
     by_cases B:i=s <;>by_cases D:i=t
     · exact False.elim (A (B.symm.trans D))
     all_goals simp [B,D,A,Ne.symm A]
   simp_rw [E,sum_add_distrib];simp [T,A,add_comm]
theorem actual_lap_C(s r:F):lap (sourceC (ι:=ι) s r)=4*(3*(Fintype.card ι:P ι)+2)*H s r:=by
 unfold sourceC;rw [lap_product,lapK]
 have A:lap (H (ι:=ι) s r)=0:=by unfold H;rw [lap_sub,lapT,lapT];simp
 have B:grad K (H (ι:=ι) s r)=4*H s r:=by
   unfold H grad;simp_rw [map_sub,mul_sub,sum_sub_distrib]
   change grad K (T s s)-grad K (T r r)=_
   rw [gradKT,gradKT] <;>ring
 rw [A,B];ring
lemma lap_row(s:F):lap (row (ι:=ι) s)=4*((Fintype.card ι:P ι)+4)*T s s+2*K:=by
 unfold row;rw [lap_sum]
 have J(t:F):lap ((T s t:P ι)*T s t)=2*T s s+2*T t t+(if t=s then 4*((Fintype.card ι:P ι)+1)*T s s else 0):=by
   rw [lap_product,lapT,gradTT]
   by_cases A:s=t
   · subst t;simp <;>ring
   · simp [A,Ne.symm A] <;>ring
 simp_rw [J,sum_add_distrib]
 simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,←mul_sum,sum_ite_eq',mem_univ,ite_true]
 rw [←K_trace];ring
theorem actual_lap_E(s r:F):lap (sourceE (ι:=ι) s r)=4*((Fintype.card ι:P ι)+4)*H s r:=by unfold sourceE H;rw [lap_sub,lap_row,lap_row];ring

-- Historical actual coordinate adjoint explicit to avoid 17 ancestors.
def Adj(ι:Type*)[Fintype ι][DecidableEq ι]:Prop:=∀ e:F×ι,∀p q:P ι,Gaussian.inner (X e*p) q=Gaussian.inner p (pderiv e q)
lemma iSumL {κ:Type*}[Fintype κ](p:κ→P ι)(q:P ι):Gaussian.inner (∑a,p a) q=∑a,Gaussian.inner (p a) q:=by
 unfold Gaussian.inner;simp_rw [map_sum,sum_mul];rw [integral_finsetSum _ (fun a _=>Gaussian.integrable_pair (p a) q)]
lemma iSumR {κ:Type*}[Fintype κ](p:P ι)(q:κ→P ι):Gaussian.inner p (∑a,q a)=∑a,Gaussian.inner p (q a):=by
 unfold Gaussian.inner;simp_rw [map_sum,mul_sum];rw [integral_finsetSum _ (fun a _=>Gaussian.integrable_pair p (q a))]
lemma iSubL(p q g:P ι):Gaussian.inner (p-q) g=Gaussian.inner p g-Gaussian.inner q g:=by
 unfold Gaussian.inner;simp_rw [map_sub,sub_mul];exact integral_sub (Gaussian.integrable_pair p g) (Gaussian.integrable_pair q g)
lemma iSubR(p q g:P ι):Gaussian.inner p (q-g)=Gaussian.inner p q-Gaussian.inner p g:=by
 unfold Gaussian.inner;simp_rw [map_sub,mul_sub];exact integral_sub (Gaussian.integrable_pair p q) (Gaussian.integrable_pair p g)
lemma iScalarR(c:ℂ)(p q:P ι):Gaussian.inner p (C c*q)=c*Gaussian.inner p q:=by
 unfold Gaussian.inner
 have E(v:F×ι→ℂ):conj (eval v p)*eval v (C c*q)=c*(conj (eval v p)*eval v q):=by simp;ring
 simp_rw [E,integral_const_mul]
lemma iKAdj(h:Adj ι)(p q:P ι):Gaussian.inner (K*p) q=Gaussian.inner p (lap q):=by
 unfold K lap
 simp_rw [pow_two,sum_mul,iSumL,iSumR,mul_assoc]
 unfold Adj at h
 simp_rw [h]
lemma entry2(e f:F×ι):Gaussian.inner ((X e:P ι)*X e) (X f*X f)=if e=f then 2 else 0:=by
 have J:=(IndependentLight.quadratic_entry_pair e e f f).2
 unfold Gaussian.inner
 simp only [map_mul,eval_X]
 simp only [map_mul] at J
 rw [J];by_cases A:e=f <;>simp [A] <;>ring
lemma gram_diag(s t:F):Gaussian.inner (T s s:P ι) (T t t)=if s=t then 2*(Fintype.card ι:ℂ) else 0:=by
 unfold T x;simp_rw [iSumL,iSumR,entry2]
 by_cases A:s=t
 · subst t;simp [Prod.ext_iff,sum_const,nsmul_eq_mul];ring
 · simp [Prod.ext_iff,A]
lemma Hnorm(s r:F)(h:s≠r):Gaussian.inner (H (ι:=ι) s r) (H s r)=4*(Fintype.card ι:ℂ):=by
 unfold H;rw [iSubL,iSubR,iSubR,gram_diag,gram_diag,gram_diag,gram_diag];simp [h,Ne.symm h];ring
lemma Knorm:Gaussian.inner (K:P ι) K=12*(Fintype.card ι:ℂ):=by
 rw [K_trace];simp_rw [iSumL,iSumR,gram_diag];simp [sum_const,nsmul_eq_mul];ring
theorem measured_CC(hA:Adj ι)(s r:F)(h:s≠r):Gaussian.inner (sourceC (ι:=ι) s r) (sourceC s r)=16*(Fintype.card ι:ℂ)*(3*(Fintype.card ι:ℂ)+2):=by
 nth_rw 1 [sourceC];rw [iKAdj hA,actual_lap_C]
 rw [show (4*(3*(Fintype.card ι:P ι)+2):P ι)=C (4*(3*(Fintype.card ι:ℂ)+2)) by simp [map_add,map_mul,map_ofNat,map_natCast],iScalarR,Hnorm s r h];ring
theorem measured_CE(hA:Adj ι)(s r:F)(h:s≠r):Gaussian.inner (sourceC (ι:=ι) s r) (sourceE s r)=16*(Fintype.card ι:ℂ)*((Fintype.card ι:ℂ)+4):=by
 rw [sourceC,iKAdj hA,actual_lap_E]
 rw [show (4*((Fintype.card ι:P ι)+4):P ι)=C (4*((Fintype.card ι:ℂ)+4)) by simp [map_add,map_mul,map_ofNat,map_natCast],iScalarR,Hnorm s r h];ring
#print axioms actual_lap_C
#print axioms actual_lap_E
#print axioms measured_CC
#print axioms measured_CE
end AdS5CFT4.Protected.TwentyKSource
