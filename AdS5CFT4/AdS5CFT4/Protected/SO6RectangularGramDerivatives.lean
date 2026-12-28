import AdS5CFT4.Perturbative.BargmannTransport
/-! Exact finite Gaussian double-trace SO(m) singlet polynomials
in orthonormal color coordinates. Actual derivative identities
are generic in the two finite label sets, including coincidences. -/
noncomputable section
namespace AdS5CFT4.Protected.RectangularGram
open MvPolynomial Finset
open scoped Classical ComplexConjugate
variable {σ ι:Type*}[Fintype σ][Fintype ι][DecidableEq σ][DecidableEq ι]
abbrev P(σ ι:Type*):=MvPolynomial (σ×ι) ℂ
def x(s:σ)(a:ι):P σ ι:=X (s,a)
def T(s t:σ):P σ ι:=∑a:ι,x s a*x t a
def K:P σ ι:=∑s:σ,T s s
def C4:P σ ι:=K*K
def E4:P σ ι:=∑s:σ,∑t:σ,T s t*T s t

lemma symm(s t:σ):(T s t:P σ ι)=T t s:=by
 unfold T;apply sum_congr rfl;intro i _;ring

lemma dx(i s:σ)(a b:ι):
 pderiv (i,a) (x s b:P σ ι)=if i=s∧a=b then 1 else 0:=by
 unfold x
 rw [pderiv_X]
 simp [Pi.single_apply,Prod.ext_iff,eq_comm]

lemma diff_T(i:σ)(b:ι)(s t:σ):
 pderiv (i,b) (T s t:P σ ι)=
 (if i=s then x t b else 0)+(if i=t then x s b else 0):=by
 unfold T
 simp only [map_sum,pderiv_mul,dx,ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero,
    Finset.sum_add_distrib,ite_and]
 by_cases H:i=s <;>by_cases J:i=t <;>
   simp only [H,J,ite_true,ite_false,sum_const_zero,Finset.sum_ite_eq',mem_univ] <;>simp

lemma diff_K(i:σ)(b:ι):pderiv (i,b) (K:P σ ι)=2*x i b:=by
 unfold K
 simp_rw [map_sum,diff_T]
 simp only [Finset.sum_add_distrib]
 simp [two_mul,eq_comm]

lemma diff_C(i:σ)(b:ι):pderiv (i,b) (C4:P σ ι)=4*(x i b*K):=by
 rw [C4,pderiv_mul,diff_K];ring

theorem diff_E(i:σ)(b:ι):
 pderiv (i,b) (E4:P σ ι)=4*∑t:σ,x t b*T i t:=by
 have H(s t:σ):pderiv (i,b) ((T s t:P σ ι)*T s t)=
   2*((if i=s then x t b*T s t else 0)+(if i=t then x s b*T s t else 0)):=by
   rw [pderiv_mul,diff_T]
   simp only [add_mul,mul_add,ite_mul,mul_ite,zero_mul,mul_zero]
   split_ifs <;>ring
 simp_rw [E4,map_sum,H,mul_add,Finset.sum_add_distrib,←Finset.mul_sum]
 have J:(∑s:σ,∑t:σ,if i=s then x t b*T s t else (0:P σ ι))=
    ∑t:σ,x t b*T i t:=by
   rw [Finset.sum_comm]
   simp [eq_comm]
 have L:(∑s:σ,∑t:σ,if i=t then x s b*T s t else (0:P σ ι))=
    ∑t:σ,x t b*T i t:=by
   simp only [eq_comm (a:=i),sum_ite_eq',mem_univ,ite_true]
   apply sum_congr rfl;intro s _
   rw [symm s i]
 rw [J,L]
 ring

def D(i j:σ)(p:P σ ι):P σ ι:=∑a:ι,pderiv (j,a) (pderiv (i,a) p)

theorem D_E(i j:σ):
 D i j (E4:P σ ι)=4*((((Fintype.card ι:ℕ):P σ ι)+1)*T i j+
   (if i=j then K else 0)):=by
 have H(a:ι): (∑t:σ,pderiv (j,a) (x t a*T i t))=
   T i j+((if i=j then ∑t:σ,x t a*x t a else 0)+x j a*x i a):=by
   simp only [pderiv_mul,diff_T,dx,eq_self,and_true,
     mul_add,Finset.sum_add_distrib,mul_ite,ite_mul,mul_zero,zero_mul,one_mul]
   by_cases H:i=j
   · subst j;simp
   · simp [H,Ne.symm H]
 unfold D
 have J4:(4:P σ ι)=MvPolynomial.C (4:ℂ):=(map_ofNat (MvPolynomial.C:ℂ→+*P σ ι) 4).symm
 simp only [diff_E,J4,pderiv_C_mul,map_sum,H]
 rw [←Finset.mul_sum]
 congr 1
 simp only [Finset.sum_add_distrib,sum_const,Finset.card_univ,nsmul_eq_mul]
 have J:(∑a:ι,x j a*x i a)=T i j:=symm j i
 rw [J]
 by_cases H:i=j
 · subst j
   simp only [ite_true]
   have L:(∑a:ι,∑t:σ,x t a*x t a)=K:=by rw [Finset.sum_comm];rfl
   rw [L]
   ring
 · simp only [H,ite_false,sum_const_zero,zero_add]
   ring

theorem D_C(i j:σ):
 D i j (C4:P σ ι)=4*(((if i=j then ((Fintype.card ι:ℕ):P σ ι) else 0)*K)+2*T i j):=by
 unfold D
 have J4:(4:P σ ι)=MvPolynomial.C (4:ℂ):=(map_ofNat (MvPolynomial.C:ℂ→+*P σ ι) 4).symm
 simp only [diff_C,J4,pderiv_C_mul,pderiv_mul,pderiv_C,zero_mul,zero_add,diff_K,dx,eq_self,and_true]
 rw [←Finset.mul_sum]
 congr 1
 have J:(∑a:ι,x i a*(2*x j a))=2*T i j:=by
   unfold T
   rw [Finset.mul_sum]
   apply sum_congr rfl;intro _ _;ring
 rw [Finset.sum_add_distrib,J]
 by_cases H:i=j
 · subst j
   simp [sum_const,nsmul_eq_mul]
 · simp [H,Ne.symm H]

#print axioms diff_E
#print axioms D_E
#print axioms D_C
end AdS5CFT4.Protected.RectangularGram
