import AdS5CFT4.SUSY.DefectLineLongCoeff
/-! The three R channel coefficient identities in the selected
Δ=2 long block. The polynomial Ward operator differentiates
the reduced f and projects to singlet/antisymmetric/traceless
symmetric harmonics B00,B20,B02. These scalar identities
are independently calculated, not copied from Eq.2.18. -/
noncomputable section
open Finset
namespace AdS5CFT4.SUSY.DefectLine

def shift(k:ℕ)(p:ℕ→ℂ)(n:ℕ):ℂ:=if k≤n then p (n-k) else 0
lemma shift_of_ge(k n:ℕ)(p:ℕ→ℂ)(h:k≤n):shift k p n=p (n-k):=by simp [shift,h]
lemma shift_summable(k:ℕ)(p:ℕ→ℂ)(x v:ℂ)(H:HasSum (fun n=>x^n*p n) v):
 HasSum (fun n=>x^n*shift k p n) (x^k*v):=by
 apply (hasSum_nat_add_iff' k).mp
 have Z:∑ i ∈ Finset.range k,x^i*shift k p i=0:=by
  apply Finset.sum_eq_zero
  intro i hi
  rw [shift,if_neg (not_le_of_gt (Finset.mem_range.mp hi)),mul_zero]
 rw [Z,sub_zero]
 apply (H.mul_left (x^k)).congr
 intro n
 rw [shift_of_ge k (n+k) p (by omega),Nat.add_sub_cancel,pow_add]
 ring

def u {K:Type*}[Field K](n:ℕ):K:=((n:K)+2)*pR (n:K)
def v {K:Type*}[Field K](n:ℕ):K:=((n:K)+3)*pR (n:K)
def w0 {K:Type*}[Field K](n:ℕ):K:=((n:K)+1)*pR (n:K)

theorem channel02_coeff(n:ℕ):v (K:=ℂ) n=3*q4 (n:ℂ):=by
 have E:v (K:=ℝ) n=3*q4 (n:ℝ):=by unfold v pR q4;field_simp;ring
 unfold v pR q4 at E ⊢
 have H:=congrArg (fun t:ℝ=>(t:ℂ)) E
 push_cast at H
 exact H

theorem channel20_coeff(n:ℕ):
 u n-(1/2:ℂ)*shift 1 v n=2*q3 n+(5/21:ℂ)*shift 2 (fun i=>q5 i) n:=by
 rcases n with _|n
 · norm_num [u,v,shift,pR,q3,q5]
 rcases n with _|n
 · norm_num [u,v,shift,pR,q3,q5]
 · change u (n+2)-(1/2:ℂ)*shift 1 v (n+2)=2*q3 (↑(n+2))+(5/21:ℂ)*shift 2 (fun i=>q5 i) (n+2)
   rw [shift_of_ge 1 (n+2) v (by omega),shift_of_ge 2 (n+2) _ (by omega),
     show n+2-1=n+1 by omega,Nat.add_sub_cancel]
   have E:u (K:=ℝ) (n+2)-(1/2:ℝ)*v (n+1)=2*q3 ((n+2:ℕ):ℝ)+(5/21:ℝ)*q5 (n:ℝ):=by
     unfold u v pR q3 q5
     push_cast;field_simp;ring
   unfold u v pR q3 q5 at E ⊢
   have H:=congrArg (fun t:ℝ=>(t:ℂ)) E
   push_cast at H
   exact H

theorem channel00_coeff(n:ℕ):
 w0 n-shift 1 u n+(1/5:ℂ)*shift 2 v n=
 q2 n+(1/5:ℂ)*shift 2 (fun i=>q4 i) n+(25/1386:ℂ)*shift 4 (fun i=>q6 i) n:=by
 rcases n with _|n
 · norm_num [w0,u,v,shift,pR,q2,q4,q6]
 rcases n with _|n
 · norm_num [w0,u,v,shift,pR,q2,q4,q6]
 rcases n with _|n
 · norm_num [w0,u,v,shift,pR,q2,q4,q6]
 rcases n with _|n
 · norm_num [w0,u,v,shift,pR,q2,q4,q6]
 · change w0 (n+4)-shift 1 u (n+4)+(1/5:ℂ)*shift 2 v (n+4)=
     q2 (↑(n+4))+(1/5:ℂ)*shift 2 (fun i=>q4 i) (n+4)+(25/1386:ℂ)*shift 4 (fun i=>q6 i) (n+4)
   rw [shift_of_ge 1 (n+4) u (by omega),shift_of_ge 2 (n+4) v (by omega),shift_of_ge 2 (n+4) _ (by omega),shift_of_ge 4 (n+4) _ (by omega),
     show n+4-1=n+3 by omega,show n+4-2=n+2 by omega,Nat.add_sub_cancel]
   have E:w0 (K:=ℝ) (n+4)-u (n+3)+(1/5:ℝ)*v (n+2)=
       q2 ((n+4:ℕ):ℝ)+(1/5:ℝ)*q4 ((n+2:ℕ):ℝ)+(25/1386:ℝ)*q6 (n:ℝ):=by
     unfold w0 u v pR q2 q4 q6
     push_cast;field_simp;ring
   unfold w0 u v pR q2 q4 q6 at E ⊢
   have H:=congrArg (fun t:ℝ=>(t:ℂ)) E
   push_cast at H
   exact H

#print axioms shift_summable
#print axioms channel00_coeff
#print axioms channel20_coeff
#print axioms channel02_coeff
end AdS5CFT4.SUSY.DefectLine
