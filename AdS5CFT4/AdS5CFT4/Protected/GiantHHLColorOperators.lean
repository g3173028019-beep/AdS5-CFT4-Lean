import AdS5CFT4.Protected.GiantHHLCenterColumn
import AdS5CFT4.Protected.GiantHHLColumn
/-! The actual quartic and cubic mixed-color normal-ordered trace words.
The second derivative of a principal minor is alternating in its two
removed row/column slots. Thus all the rank dependence follows from the
same ordinary diagonal derivative, without assuming planar diagrams. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantHHL.Color
open Finset MvPolynomial Exterior
open AdS5CFT4.Perturbative.BargmannTransport
open AdS5CFT4.Protected.TraceSplit (centerDeriv)
open scoped ComplexConjugate
variable {N:ℕ}
def W(F:Polys N):Polys N:=∑a:Fin N,∑b:Fin N,∑c:Fin N,X (a,b)*(X (b,c)*pderiv (a,c) F)
def Wstar(F:Polys N):Polys N:=∑a:Fin N,∑b:Fin N,∑c:Fin N,X (a,c)*pderiv (b,c) (pderiv (a,b) F)
def adjacent(F:Polys N):Polys N:=∑a:Fin N,∑b:Fin N,∑c:Fin N,∑d:Fin N,X (a,b)*(X (b,c)*pderiv (d,c) (pderiv (a,d) F))
def alternating(F:Polys N):Polys N:=∑a:Fin N,∑b:Fin N,∑c:Fin N,∑d:Fin N,X (a,b)*(X (c,d)*pderiv (c,b) (pderiv (a,d) F))
def euler(F:Polys N):Polys N:=∑e:Edge N,X e*pderiv e F
def euler2(F:Polys N):Polys N:=∑e:Edge N,∑g:Edge N,X e*(X g*pderiv g (pderiv e F))
lemma euler_degree(F:Polys N){k:ℕ}(h:F.IsHomogeneous k):euler F=k • F:=h.sum_X_mul_pderiv
lemma pderiv_euler(e:Edge N)(F:Polys N):
 pderiv e (euler F)=pderiv e F+∑g:Edge N,X g*pderiv g (pderiv e F):=by
 unfold euler;simp only [map_sum,pderiv_mul,pderiv_X,Pi.single_apply,ite_mul,one_mul,zero_mul,sum_add_distrib,sum_ite_eq']
 simp_rw [pderiv_comm e _]
 simp [eq_comm]
lemma euler_twice(F:Polys N):euler (euler F)=euler F+euler2 F:=by
 change (∑e:Edge N,X e*pderiv e (euler F))=_
 simp only [pderiv_euler,mul_add,sum_add_distrib,mul_sum]
 rfl
lemma euler_scale(F:Polys N)(n:ℕ):euler (n • F)=n • euler F:=by
 simp only [euler,map_nsmul,nsmul_eq_mul,mul_sum];apply sum_congr rfl;intro i _
 rw [show (n:Polys N)=C (n:ℂ) by simp,pderiv_C_mul];ring
lemma euler2_column(N J:ℕ):euler2 (column N J)=C ((J:ℂ)*((J:ℂ)-1))*column N J:=by
 have H:=euler_twice (column N J)
 rw [euler_degree _ (column_degree N J),euler_scale,euler_degree _ (column_degree N J)] at H
 -- use the true homogeneous identity and subtraction in the polynomial ring
 simp only [nsmul_eq_mul,map_mul,map_sub,map_natCast,map_one] at H ⊢
 linear_combination -H
theorem adjacent_word(N J:ℕ):adjacent (column N J)= -W (centerDeriv (column N J)):=by
 unfold adjacent W centerDeriv
 have h(a d c:Fin N):pderiv (d,c) (pderiv (a,d) (column N J))= -pderiv (a,c) (pderiv (d,d) (column N J)):=full_antisym N J a d d c
 simp only [h,map_sum,mul_neg,sum_neg_distrib,mul_sum]
theorem alternating_word(N J:ℕ):alternating (column N J)= -euler2 (column N J):=by
 unfold alternating euler2
 have h(a b c d:Fin N):pderiv (c,b) (pderiv (a,d) (column N J))= -pderiv (c,d) (pderiv (a,b) (column N J)):=by
  rw [full_antisym N J a d c b,pderiv_comm (a,b) (c,d)]
 calc _=(∑a:Fin N,∑b:Fin N,∑c:Fin N,∑d:Fin N,-(X (a,b)*(X (c,d)*pderiv (c,d) (pderiv (a,b) (column N J))))):=by
        apply sum_congr rfl;intro a _;apply sum_congr rfl;intro b _;apply sum_congr rfl;intro c _;apply sum_congr rfl;intro d _;rw [h];ring
      _=_:=by simp only [sum_neg_distrib,Fintype.sum_prod_type]
theorem Wstar_word(N J:ℕ):Wstar (column N J)= -euler (centerDeriv (column N J)):=by
 unfold Wstar euler centerDeriv
 have h(a b c:Fin N):pderiv (b,c) (pderiv (a,b) (column N J))= -pderiv (a,c) (pderiv (b,b) (column N J)):=full_antisym N J a b b c
 simp only [h,map_sum,mul_neg,sum_neg_distrib,Fintype.sum_prod_type]
 apply congrArg Neg.neg
 apply sum_congr rfl;intro a _
 rw [sum_comm];simp only [mul_sum]
lemma W_scale (n:ℕ)(F:Polys N):W (n • F)=n • W F:=by
 simp only [W,map_nsmul,nsmul_eq_mul,mul_sum];apply sum_congr rfl;intro a _;apply sum_congr rfl;intro b _;apply sum_congr rfl;intro c _
 rw [show (n:Polys N)=C (n:ℂ) by simp,pderiv_C_mul];ring
theorem Wstar_column(N J:ℕ):Wstar (column N (J+1))= -(((N-J)*J:ℕ) • column N J):=by
 rw [Wstar_word,actual_center,euler_scale,euler_degree _ (column_degree N J),smul_smul]
theorem adjacent_column(N J:ℕ):adjacent (column N (J+1))= -((N-J:ℕ) • W (column N J)):=by
 rw [adjacent_word,actual_center,W_scale]
theorem alternating_column(N J:ℕ):alternating (column N J)= - (C ((J:ℂ)*((J:ℂ)-1))*column N J):=by
 rw [alternating_word,euler2_column]
theorem W_adjoint(F G:Polys N):Gaussian.inner (W F) G=Gaussian.inner F (Wstar G):=by
 have adj(a b c:Fin N):Gaussian.inner (X (a,b)*(X (b,c)*pderiv (a,c) F)) G=
  Gaussian.inner F (X (a,c)*pderiv (b,c) (pderiv (a,b) G)):=by
  rw [actual_adjoint,actual_adjoint,←inner_conj (X (a,c)*pderiv (b,c) (pderiv (a,b) G)) F,actual_adjoint,inner_conj]
 unfold W Wstar;simp only [inner_sum_left,inner_sum_right,adj]
end AdS5CFT4.Protected.GiantHHL.Color
