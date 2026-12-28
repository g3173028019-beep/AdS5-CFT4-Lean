import AdS5CFT4.Protected.TwistTwoFiniteUnsignedReadout
/-! Actual finite factorial-weight step in the external collinear
degree m, and true telescoping of the resulting rational
coefficient. The formula includes the new last term j=m+1. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin.FiniteOPE
open Finset

lemma t_previous(n j:ℕ)(h:j ≤ n+1):
 tWeight n j=tWeight (n+1) j*(1-(j:ℝ)^2/((n:ℝ)+1)^2):=by
 by_cases H:j ≤ n
 · rw [t_factorial n j H,t_factorial (n+1) j h]
   have A:n+1-j=(n-j)+1:=by omega
   have B:n+1+j=(n+j)+1:=by omega
   rw [A,B,Nat.factorial_succ,Nat.factorial_succ,Nat.factorial_succ]
   push_cast
   rw [Nat.cast_sub H]
   have E:(j:ℝ)≤n:=by exact_mod_cast H
   have D:((n:ℝ)+1-j)≠0:=by linarith
   field_simp [show ((n-j).factorial:ℝ)≠0 by positivity,show ((n+j).factorial:ℝ)≠0 by positivity,D,
      show ((n:ℝ)+j+1)≠0 by positivity,show ((n:ℝ)+1)≠0 by positivity]
   <;>ring
 · have E:j=n+1:=by omega
   subst j
   rw [t_above n (n+1) (by omega)]
   push_cast
   rw [div_self (by positivity : ((n:ℝ)+1)^2≠0),sub_self,mul_zero]

lemma l_previous(n j:ℕ):
 lWeight n j=lWeight (n+1) j+1/((n:ℝ)+1)-1/((n:ℝ)+1+j):=by
 induction j with
 | zero=>simp
 | succ j ih=>
   rw [l_next,l_next,ih]
   push_cast
   field_simp [show ((n:ℝ)+1)≠0 by positivity,show ((n:ℝ)+1+j)≠0 by positivity,
     show ((n:ℝ)+j+1)≠0 by positivity,show ((n:ℝ)+1+j+1)≠0 by positivity]
   <;>ring

lemma unsigned_step(n j:ℕ)(hj:0 < j)(h:j ≤ n+1):
 unsignedTerm (n+1) j-unsignedTerm n j=
 tWeight (n+1) j/((n:ℝ)+1)^2*(2*(j:ℝ)*lWeight (n+1) j-1+2*(j:ℝ)/((n:ℝ)+1)):=by
 unfold unsignedTerm
 rw [t_previous n j h,l_previous n j]
 have J:(j:ℝ)≠0:=by exact_mod_cast hj.ne'
 field_simp [J,show ((n:ℝ)+1)≠0 by positivity,show ((n:ℝ)+1+j)≠0 by positivity]
 ring

def weightTel(m j:ℕ):ℝ:=((m:ℝ)+j)*tWeight m j*lWeight m j-tWeight m j+
 ((m:ℝ)+j)*tWeight m j/(m:ℝ)

lemma weight_tel_step(m j:ℕ)(hm:0 < m):
 tWeight m j*(2*(j:ℝ)*lWeight m j-1+2*(j:ℝ)/(m:ℝ))=weightTel m j-weightTel m (j+1):=by
 unfold weightTel
 rw [t_next,l_next]
 push_cast
 have M:(m:ℝ)≠0:=by exact_mod_cast hm.ne'
 field_simp [M,show ((m:ℝ)+j+1)≠0 by positivity]
 ring

lemma weight_tel_one(m:ℕ)(hm:0 < m):weightTel m 1=1:=by
 change weightTel m (0+1)=1
 unfold weightTel
 rw [t_next,l_next,t_zero_degree,l_zero_degree]
 norm_num
 have M:(m:ℝ)≠0:=by exact_mod_cast hm.ne'
 field_simp [M,show ((m:ℝ)+1)≠0 by positivity]
 ring

lemma telescoping_difference(f:ℕ→ℝ)(m:ℕ):
 (∑i∈range m,(f (i+1)-f (i+2)))=f 1-f (m+1):=by
 induction m with
 | zero=>simp
 | succ m ih=>rw [sum_range_succ,ih];ring

theorem actual_unsigned_step(n:ℕ):
 unsignedSum (n+1)-unsignedSum n=1/((n:ℝ)+1)^2:=by
 have Z:unsignedTerm n (n+1)=0:=by simp [unsignedTerm,t_above n (n+1) (by omega)]
 have E:unsignedSum n=∑i∈range (n+1),unsignedTerm n (i+1):=by
  rw [sum_range_succ,Z,add_zero];rfl
 rw [E,unsignedSum,←sum_sub_distrib]
 have F:(∑i∈range (n+1),(unsignedTerm (n+1) (i+1)-unsignedTerm n (i+1)))=
  ∑i∈range (n+1),(weightTel (n+1) (i+1)-weightTel (n+1) (i+2))/((n:ℝ)+1)^2:=by
   apply sum_congr rfl
   intro i hi
   have H:i+1 ≤ n+1:=Nat.succ_le_of_lt (mem_range.mp hi)
   rw [unsigned_step n (i+1) (by omega) H,div_mul_eq_mul_div]
   have G:=weight_tel_step (n+1) (i+1) (by omega)
   push_cast at G ⊢
   rw [G]
 rw [F,←sum_div,telescoping_difference,weight_tel_one (n+1) (by omega)]
 simp [weightTel,t_above (n+1) (n+1+1) (by omega)]

theorem actual_unsigned_finite(m:ℕ):
 (∑j∈range (m+1),finiteAtom m j)=harmonic2 m:=by
 rw [unsigned_as_T]
 induction m with
 | zero=>simp [unsignedSum,harmonic2]
 | succ m ih=>
   have H:=actual_unsigned_step m
   rw [ih] at H
   rw [harmonic2_next]
   linarith

#print axioms unsigned_step
#print axioms actual_unsigned_finite
end AdS5CFT4.Protected.HighSpin.FiniteOPE
