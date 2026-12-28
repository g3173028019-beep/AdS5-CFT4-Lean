import AdS5CFT4.Protected.SO6TwentyKSourceGram
noncomputable section
namespace AdS5CFT4.Protected.TwentyKSource
open Finset MeasureTheory MvPolynomial
open scoped Classical ComplexConjugate
variable {ι:Type*}[Fintype ι][DecidableEq ι]
local notation "dC" => (Fintype.card ι:ℂ)
def mixD(i j:F)(p:P ι):P ι:=∑a:ι,pderiv (j,a) (pderiv (i,a) p)
lemma symT(s t:F):(T s t:P ι)=T t s:=by unfold T;apply sum_congr rfl;intro a _;ring
lemma drow(i s:F)(a:ι):pderiv (i,a) (row (ι:=ι) s)=2*((if i=s then ∑t:F,x t a*T s t else 0)+x s a*T s i):=by
 unfold row
 have J(t:F):pderiv (i,a) ((T s t:P ι)*T s t)=2*((if i=s then x t a*T s t else 0)+(if i=t then x s a*T s t else 0)):=by
   rw [pderiv_mul,dT];split_ifs <;>ring
 simp_rw [map_sum,J,←Finset.mul_sum,sum_add_distrib]
 by_cases H:i=s <;>simp [H,eq_comm]
lemma drow_sum(s j:F)(a:ι):pderiv (j,a) (∑t:F,x t a*T s t:P ι)=T s j+(if j=s then ∑t:F,x t a*x t a else 0)+x s a*x j a:=by
 simp only [map_sum,pderiv_mul,dx,dT,eq_self,and_true,ite_mul,mul_ite,mul_add,one_mul,zero_mul,mul_zero,sum_add_distrib]
 by_cases H:j=s <;>simp [H,eq_comm] <;>ring
/-- Actual mixed contracted flavor derivatives of original row. -/
theorem actual_mixed_row(i j s:F):mixD i j (row (ι:=ι) s)=2*((if i=s∧j=s then K else 0)+(if i=j then T s s else 0)+((Fintype.card ι:P ι)+1)*((if i=s then T s j else 0)+(if j=s then T s i else 0))):=by
 have J(a:ι):pderiv (j,a) (pderiv (i,a) (row (ι:=ι) s))=2*((if i=s then T s j+(if j=s then ∑t:F,x t a*x t a else 0)+x s a*x j a else 0)+(if j=s then T s i else 0)+(if j=s then x s a*x i a else 0)+(if j=i then x s a*x s a else 0)):=by
   have CJ:pderiv (j,a) (x s a*T s i:P ι)=(if j=s then T s i else 0)+(if j=s then x s a*x i a else 0)+(if j=i then x s a*x s a else 0):=by
     rw [pderiv_mul,dx,dT]
     by_cases A:j=s <;>by_cases B:j=i <;>simp only [A,B,eq_self,and_true,if_pos,if_neg,zero_mul,one_mul,mul_add,mul_zero,zero_add,add_zero] <;>split_ifs <;>ring
   rw [drow,show (2:P ι)=C (2:ℂ) from (map_ofNat (C:ℂ→+*P ι) 2).symm,pderiv_C_mul,map_add]
   rw [CJ]
   by_cases A:i=s
   · rw [if_pos A,drow_sum,if_pos A];simp only [map_ofNat] <;>ring
   · rw [if_neg A,map_zero,if_neg A];simp only [map_ofNat] <;>ring
 have E:(∑a:ι,∑t:F,x t a*x t a:P ι)=K:=by rw [sum_comm,K_trace];rfl
 have E2(s t:F):(∑a:ι,x s a*x t a:P ι)=T s t:=rfl
 have E3(s:F):(∑a:ι,(x s a)^2:P ι)=T s s:=by simp [T,pow_two]
 unfold mixD;simp_rw [J,←Finset.mul_sum]
 by_cases A:i=s <;>by_cases B:j=s <;>by_cases D:j=i <;>simp [A,B,D,sum_add_distrib,sum_const,nsmul_eq_mul,E,E2,E3] <;> (try ring)
 all_goals split_ifs at * <;> (try contradiction) <;> (try simp_all) <;> (try ring)
 all_goals intro h; exact False.elim (D h.symm)
lemma mix_adj(hA:Adj ι)(i j:F)(p q:P ι):Gaussian.inner (T i j*p) q=Gaussian.inner p (mixD i j q):=by
 unfold T mixD x;unfold Adj at hA
 simp_rw [sum_mul,iSumL,iSumR,mul_assoc,hA]
lemma addR(p q r:P ι):Gaussian.inner p (q+r)=Gaussian.inner p q+Gaussian.inner p r:=by
 unfold Gaussian.inner;simp_rw [map_add,mul_add];exact integral_add (Gaussian.integrable_pair p q) (Gaussian.integrable_pair p r)
lemma gramT(s t:F):Gaussian.inner (T s t:P ι) (T s t)=dC*(1+(if s=t then 1 else 0)):=by
 unfold T x;simp_rw [iSumL,iSumR]
 have J(a b:ι):Gaussian.inner ((X (s,a):P ι)*X (t,a)) (X (s,b)*X (t,b))=(if a=b then 1 else 0)+(if s=t∧a=b then 1 else 0):=by
   unfold Gaussian.inner;simp only [map_mul,eval_X]
   simp_rw [←map_mul (starRingEnd ℂ)]
   rw [(IndependentLight.quadratic_entry_pair (s,a) (t,a) (s,b) (t,b)).2]
   simp [Prod.ext_iff,eq_comm,and_comm]
 simp_rw [J,sum_add_distrib]
 by_cases h:s=t <;>simp [h,sum_const,nsmul_eq_mul] <;>ring
lemma gramTK(s:F):Gaussian.inner (T s s:P ι) K=2*dC:=by
 rw [K_trace,iSumR];simp [gram_diag]
lemma inner_swap_all(p q:P ι):Gaussian.inner q p=conj (Gaussian.inner p q):=by
 unfold Gaussian.inner;rw [←integral_conj];simp [map_mul,mul_comm]
lemma scalarNatR(c:ℂ)(p q:P ι):Gaussian.inner p (C c*q)=c*Gaussian.inner p q:=iScalarR c p q
lemma zeroR(p:P ι):Gaussian.inner p 0=0:=by simp [Gaussian.inner]
lemma row_term(hA:Adj ι)(s t r:F):Gaussian.inner ((T s t:P ι)*T s t) (row r)=if s=t then (if s=r then 8*dC*(dC+2) else 0) else (if s=r∨t=r then 2*dC*(dC+1) else 0):=by
 rw [mix_adj hA,actual_mixed_row]
 by_cases H:s=t
 · subst t;by_cases B:s=r
   · subst r;simp only [if_true, true_and,add_zero,or_true]
     rw [show 2*(K+T s s+((Fintype.card ι:P ι)+1)*(T s s+T s s))=C (2:ℂ)*K+C (2*(2*dC+3))*T s s by simp [map_mul,map_add,map_ofNat,map_natCast];ring]
     rw [addR,iScalarR,iScalarR,gramTK,gram_diag,if_pos rfl];ring
   · simp [B,show (2:P ι)=C (2:ℂ) from (map_ofNat (C:ℂ→+*P ι) 2).symm,iScalarR,gram_diag]
 · by_cases B:s=r
   · subst r;simp only [H,Ne.symm H,if_true,if_false,and_false,true_or,zero_add,add_zero]
     rw [show 2*(((Fintype.card ι:P ι)+1)*T s t)=C (2*(dC+1))*T s t by simp [map_mul,map_add,map_ofNat,map_natCast];ring]
     rw [iScalarR,gramT];simp [H];ring
   · by_cases D:t=r
     · subst r;simp only [H,B,if_false,if_true,false_and,false_or,zero_add,add_zero]
       rw [show 2*(((Fintype.card ι:P ι)+1)*T t s)=C (2*(dC+1))*T s t by rw [symT t s];simp [map_mul,map_add,map_ofNat,map_natCast];ring]
       rw [iScalarR,gramT];simp [H];ring
     · simp [H,B,D,zeroR]
lemma actual_row_gram(hA:Adj ι)(s r:F):Gaussian.inner (row (ι:=ι) s) (row r)=if s=r then 18*dC^2+26*dC else 2*dC*(dC+1):=by
 nth_rw 1 [row];simp_rw [iSumL,row_term hA]
 by_cases H:s=r
 · subst r
   simp only [if_true,true_or]
   rw [show (∑t:F,if s=t then 8*dC*(dC+2) else 2*dC*(dC+1))=6*(2*dC*(dC+1))+(8*dC*(dC+2)-2*dC*(dC+1)) by
     simp_rw [show ∀t:F,(if s=t then 8*dC*(dC+2) else 2*dC*(dC+1))=2*dC*(dC+1)+(if s=t then 8*dC*(dC+2)-2*dC*(dC+1) else 0) from fun t=>by split_ifs <;>ring]
     simp [sum_add_distrib,eq_comm,sum_const,nsmul_eq_mul]];ring
 · simp only [H,if_false,false_or]
   have J(t:F):(if s=t then 0 else if t=r then 2*dC*(dC+1) else 0)=(if t=r then 2*dC*(dC+1) else 0):=by by_cases D:t=r <;>simp_all
   simp_rw [J];simp
theorem measured_EE(hA:Adj ι)(s r:F)(h:s≠r):Gaussian.inner (sourceE (ι:=ι) s r) (sourceE s r)=16*dC*(2*dC+3):=by
 unfold sourceE;rw [iSubL,iSubR,iSubR];simp [actual_row_gram hA,h,Ne.symm h];ring
def prot(s r:F):P ι:=sourceE s r-C (1/3:ℂ)*sourceC s r
theorem actual_CP(hA:Adj ι)(s r:F)(h:s≠r):Gaussian.inner (sourceC (ι:=ι) s r) (prot s r)=160*dC/3:=by unfold prot;rw [iSubR,iScalarR,measured_CE hA s r h,measured_CC hA s r h];ring
theorem actual_PP(hA:Adj ι)(s r:F)(h:s≠r):Gaussian.inner (prot (ι:=ι) s r) (prot s r)=80*dC*(3*dC+1)/9:=by
 have ec:Gaussian.inner (sourceE (ι:=ι) s r) (sourceC s r)=16*dC*(dC+4):=by rw [inner_swap_all,measured_CE hA s r h];simp [map_ofNat]
 have scalarL(c:ℂ)(p q:P ι):Gaussian.inner (C c*p) q=conj c*Gaussian.inner p q:=by rw [inner_swap_all q (C c*p),iScalarR,map_mul,←inner_swap_all]
 unfold prot;rw [iSubL,iSubR,iSubR,iScalarR,scalarL,scalarL,iScalarR,measured_EE hA s r h,ec,measured_CE hA s r h,measured_CC hA s r h];simp [map_ofNat,map_div₀];ring
/-- Selected P projection in the bare local K×20' source. No claim
this one state exhausts higher-rank protected subspace. -/
theorem normalized_prot_weight(hA:Adj ι)(s r:F)(h:s≠r)(hd:0<Fintype.card ι):
 ((Gaussian.inner (sourceC (ι:=ι) s r) (prot s r)).re)^2/((Gaussian.inner (prot (ι:=ι) s r) (prot s r)).re*((Gaussian.inner (K:P ι) K).re)*((Gaussian.inner (H (ι:=ι) s r) (H s r)).re))=20/(3*(Fintype.card ι:ℝ)*(3*(Fintype.card ι:ℝ)+1)):=by
 rw [actual_CP hA s r h,actual_PP hA s r h,Knorm,Hnorm s r h]
 have D:0<(Fintype.card ι:ℝ):=by exact_mod_cast hd
 have Q:3*(Fintype.card ι:ℝ)+1≠0:=by linarith
 norm_num [Complex.div_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im]
 field_simp [D.ne',Q] <;>ring
#print axioms actual_mixed_row
#print axioms measured_EE
#print axioms actual_PP
#print axioms normalized_prot_weight
end AdS5CFT4.Protected.TwentyKSource
