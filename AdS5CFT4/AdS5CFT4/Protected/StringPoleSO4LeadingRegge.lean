import AdS5CFT4.Protected.StringPoleSO4Physical
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Data.Nat.Factorial.BigOperators
noncomputable section
namespace AdS5CFT4.Protected.StringPoleSO4
open Real Finset Polynomial
open AdS5CFT4.Protected.StringPole (angularResidue realPolynomial crossed)
open AdS5CFT4.Protected.GlobalCylinder (gegenOne gegenOne_diagonal)
open scoped Polynomial Classical
abbrev P:=ℝ[X]
def root(n j:ℕ):ℝ:=1-2*((j:ℝ)+1)/((n:ℝ)+1)
def roots(n:ℕ):P:=∏j∈range n,(X-C (root n j))
def scale(n:ℕ):ℝ:=((-(((n:ℝ)+1)/2))^n/(n.factorial:ℝ))^2
def normPoly(n:ℕ):P:=C (scale n)*(roots n)^2
lemma fac_pos(n:ℕ):0<(n.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos n
lemma scale_pos(n:ℕ):0<scale n:=by
 unfold scale
 apply sq_pos_of_ne_zero
 exact div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (by positivity))) (fac_pos n).ne'
lemma monic_roots(n:ℕ):(roots n).Monic:=monic_prod_of_monic _ _ (fun j _=>monic_X_sub_C _)
lemma roots_degree(n:ℕ):(roots n).natDegree=n:=by
 unfold roots;rw [natDegree_prod_of_monic _ _ (fun j _=>monic_X_sub_C _)];simp
lemma real_factor(n j:ℕ)(x:ℝ):crossed n x-(j+1:ℕ)=(-(((n:ℝ)+1)/2))*(x-root n j):=by
 unfold crossed root;push_cast;field_simp [show (n:ℝ)+1≠0 by positivity];ring
lemma actual_product(n:ℕ)(x:ℝ):realPolynomial n (crossed n x)=(-(((n:ℝ)+1)/2))^n*(roots n).eval x:=by
 calc _=∏j∈range n,(-(((n:ℝ)+1)/2))*(x-root n j):=by unfold realPolynomial;apply prod_congr rfl;intro j _;exact real_factor n j x
      _=(-(((n:ℝ)+1)/2))^n*(∏j∈range n,(x-root n j)):=by rw [prod_mul_distrib,prod_const,card_range]
      _=_:=by simp [roots,eval_prod]

theorem actual_normal_poly(n:ℕ)(x:ℝ):(normPoly n).eval x=normalized n x:=by
 rw [normPoly,eval_mul,eval_C,eval_pow,normalized,angularResidue,actual_product,Nat.factorial_succ]
 unfold scale;push_cast;field_simp [(fac_pos n).ne',show (n:ℝ)+1≠0 by positivity] <;>ring
lemma actual_degree(n:ℕ):(normPoly n).natDegree=2*n:=by rw [normPoly,natDegree_C_mul (scale_pos n).ne',Polynomial.natDegree_pow,roots_degree]
lemma actual_lc(n:ℕ):(normPoly n).leadingCoeff=scale n:=by exact ((monic_roots n).pow 2).leadingCoeff_C_mul _
lemma top_coeff(n:ℕ):(normPoly n).coeff (2*n)=scale n:=by rw [←actual_degree n,coeff_natDegree,actual_lc]

def up(l:ℕ):P:=Polynomial.Chebyshev.U ℝ (l:ℤ)
def zp(l:ℕ):P:=C (1/((l:ℝ)+1))*up l
lemma up_eval(l:ℕ)(x:ℝ):(up l).eval x=gegenOne l x:=by
 induction l using Nat.twoStepInduction with
 | zero=>simp [up,gegenOne]
 | one=>simp [up,gegenOne]
 | more n ih₀ ih₁=>
   unfold up;push_cast;rw [Polynomial.Chebyshev.U_add_two]
   simp only [eval_sub,eval_mul,eval_ofNat,eval_X]
   change 2*x*(up (n+1)).eval x-(up n).eval x=_
   rw [ih₀,ih₁];rfl
lemma zp_eval(l:ℕ)(x:ℝ):(zp l).eval x=zonal l x:=by rw [zp,eval_mul,eval_C,up_eval,zonal];ring
lemma up_degree(l:ℕ):(up l).natDegree=l:=Polynomial.Chebyshev.natDegree_U_natCast ℝ l
lemma zp_degree(l:ℕ):(zp l).natDegree=l:=by rw [zp,natDegree_C_mul (by positivity),up_degree]
lemma zp_top(l:ℕ):(zp l).coeff l=(2:ℝ)^l/((l:ℝ)+1):=by
 have H:(up l).coeff l=(2:ℝ)^l:=by
  calc _=(up l).leadingCoeff:=by rw [←coeff_natDegree,up_degree]
       _=_:=Polynomial.Chebyshev.leadingCoeff_U_natCast ℝ l
 rw [zp,coeff_C_mul,H];ring
lemma zp_top_ne(l:ℕ):(zp l).coeff l≠0:=by rw [zp_top];positivity
/-- Genuine polynomial basis with exact finite degree (no assumed
spin truncation). -/
theorem complete_basis(d:ℕ)(p:P)(hp:p.natDegree≤d):∃c:ℕ→ℝ,p=∑j∈range (d+1),C (c j)*zp j:=by
 induction d generalizing p with
 | zero=>refine ⟨fun _=>p.coeff 0,?_⟩;simpa [zp,up] using eq_C_of_natDegree_le_zero hp
 | succ d ih=>
   let a:=p.coeff (d+1)/(zp (d+1)).coeff (d+1)
   let q:=p-C a*zp (d+1)
   have hq:q.natDegree≤d:=by
     rw [natDegree_le_iff_coeff_eq_zero]
     intro k hk;unfold q;rw [coeff_sub,coeff_C_mul]
     by_cases H:k=d+1
     · subst k;unfold a;field_simp [zp_top_ne (d+1)] <;>ring
     · have L:d+1<k:=by omega
       have G:(zp (d+1)).natDegree<k:=by rw [zp_degree];exact L
       rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt L),coeff_eq_zero_of_natDegree_lt G,mul_zero,sub_zero]
   obtain ⟨c,E⟩:=ih q hq
   refine ⟨fun j=>if j=d+1 then a else c j,?_⟩
   rw [sum_range_succ]
   simp only [ite_true] 
   have Y:(∑j∈range (d+1),C (if j=d+1 then a else c j)*zp j)=∑j∈range (d+1),C (c j)*zp j:=by
     apply sum_congr rfl;intro j hj;rw [mem_range] at hj;simp [show j≠d+1 by omega]
   rw [Y,←E];unfold q;ring

theorem measured_top(d:ℕ)(p:P)(hp:p.natDegree≤d):read d p.eval=p.coeff d/((zp d).coeff d):=by
 obtain ⟨c,E⟩:=complete_basis d p hp
 have F:p.eval=expansion (range (d+1)) c:=by funext x;rw [E,eval_finsetSum];simp [expansion,zp_eval,eval_mul]
 have K:p.coeff d=c d*(zp d).coeff d:=by
   rw [E,finsetSum_coeff,sum_eq_single d,coeff_C_mul]
   · intro j hj hne;rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt (by rw [zp_degree];rw [mem_range] at hj;omega),mul_zero]
   · simp
 rw [F,actual_projection,if_pos (by simp),K];field_simp [zp_top_ne d]
lemma scale_read(n:ℕ):scale n=((n:ℝ)+1)^(2*n)/(2:ℝ)^(2*n)/(n.factorial:ℝ)^2:=by
 unfold scale;rw [div_pow,←pow_mul,show n*2=2*n by omega,(even_two_mul n).neg_pow,div_pow]

theorem actual_top_spin_OPE(n:ℕ):
 read (2*n) (normalized n)=(((2*n:ℕ):ℝ)+1)*((n:ℝ)+1)^(2*n)/((2:ℝ)^(4*n)*(n.factorial:ℝ)^2):=by
 have E:(normPoly n).eval=normalized n:=funext (actual_normal_poly n)
 rw [←E,measured_top _ _ (actual_degree n).le,top_coeff,zp_top,scale_read,show 4*n=2*n+2*n by omega,pow_add]
 field_simp [(fac_pos n).ne',show (2:ℝ)^(2*n)≠0 by positivity,show ((2*n:ℕ):ℝ)+1≠0 by positivity] <;>ring

/-- Independent forward normalization of the *actual* residue. -/
lemma forward_one(n:ℕ):normalized n 1=1:=by
 have F:(∏j∈range n,((j+1:ℕ):ℝ))=(n.factorial:ℝ):=by exact_mod_cast prod_range_add_one_eq_factorial n
 have E:realPolynomial n 0=(-1:ℝ)^n*(n.factorial:ℝ):=by
  unfold realPolynomial
  calc _=∏j∈range n,(-1:ℝ)*((j+1:ℕ):ℝ):=by apply prod_congr rfl;intro j _;ring
       _=_:=by rw [prod_mul_distrib,prod_const,card_range,F]
 rw [normalized,angularResidue,show crossed n 1=0 by unfold crossed;ring,E,Nat.factorial_succ]
 push_cast
 have S:((-1:ℝ)^n)^2=1:=by rw [←pow_mul,mul_comm n 2,pow_mul];norm_num
 rw [div_pow,mul_pow,S,one_mul]
 field_simp [(fac_pos n).ne',show (n:ℝ)+1≠0 by positivity] <;>ring
/-- Actual all-spin distribution sums to the forward residue. -/
theorem actual_unit_sum(n:ℕ):∑j∈range (2*n+1),read j (normalized n)=1:=by
 obtain ⟨c,E⟩:=complete_basis (2*n) (normPoly n) (actual_degree n).le
 have F:normalized n=expansion (range (2*n+1)) c:=by funext x;rw [←actual_normal_poly,E,eval_finsetSum];simp [expansion,zp_eval,eval_mul]
 have G:∑j∈range (2*n+1),read j (normalized n)=∑j∈range (2*n+1),c j:=by
   apply sum_congr rfl;intro j hj;rw [F,actual_projection,if_pos hj]
 rw [G];have H:=congrArg (fun f:ℝ→ℝ=>f 1) F
 rw [forward_one] at H
 symm
 calc _=expansion (range (2*n+1)) c 1:=H
      _=_:=by
       unfold expansion zonal
       apply sum_congr rfl;intro j _;rw [gegenOne_diagonal,div_self (by positivity:((j:ℝ)+1)≠0),mul_one]
#print axioms actual_normal_poly
#print axioms complete_basis
#print axioms measured_top
#print axioms actual_top_spin_OPE
#print axioms actual_unit_sum
end AdS5CFT4.Protected.StringPoleSO4
