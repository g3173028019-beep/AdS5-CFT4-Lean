import AdS5CFT4.Protected.HiddenTen3333FirstJet
import AdS5CFT4.SUSY.PositiveGaussKernels
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen.ThreeSpin
open Real Finset
open AdS5CFT4.Protected.HiddenTen.ThreeRow
open AdS5CFT4.SUSY.Hahn AdS5CFT4.SUSY.PositiveBlock
def base23(m:ℕ):ℝ:=36*unequalCoef 4 4 m
def cas(m:ℕ):ℝ:=(m:ℝ)^2+9*m+44
def previous (f:ℕ→ℝ)(m:ℕ):ℝ:=if m=0 then 0 else f (m-1)
lemma mass_stepR(i j:ℕ)(hi : 0 < i) (hj : 0 < j):((i:ℝ)+j)*mass i (j+1)=(j:ℝ)*mass i j:=by
 have I:0<(i:ℝ):=by exact_mod_cast hi
 have J:0<(j:ℝ):=by exact_mod_cast hj
 unfold mass;push_cast
 rw [show (i:ℝ)+((j:ℝ)+1)=((i:ℝ)+(j:ℝ))+1 by ring,Real.Gamma_add_one (s:=(j:ℝ)) J.ne',Real.Gamma_add_one (s:=(i:ℝ)+(j:ℝ)) (add_pos I J).ne']
 field_simp [(add_pos I J).ne',(Real.Gamma_pos_of_pos (add_pos I J)).ne'] <;>ring
lemma mass_sym(i j:ℕ):mass i j=mass j i:=by unfold mass;rw [mul_comm,add_comm]
lemma mass_stepL(i j:ℕ)(hi : 0 < i) (hj : 0 < j):((i:ℝ)+j)*mass (i+1) j=(i:ℝ)*mass i j:=by
 have H:=mass_stepR j i hj hi
 rw [mass_sym j (i+1),mass_sym j i,add_comm] at H;exact H
lemma ratio43(m:ℕ):3*unequalCoef 4 3 m=((m:ℝ)+7)*unequalCoef 4 4 m:=by
 have H:=mass_stepR (4+m) 3 (by omega) (by decide)
 norm_num at H;push_cast at H
 unfold unequalCoef;linear_combination -(bin 4 m)*H
lemma ratio34(m:ℕ):((m:ℝ)+3)*unequalCoef 3 4 m=((m:ℝ)+7)*unequalCoef 4 4 m:=by
 have H:=mass_stepL (3+m) 4 (by omega) (by decide)
 rw [show 3+m+1=4+m by omega] at H;push_cast at H
 unfold unequalCoef;linear_combination -(bin 4 m)*H
lemma bin_step(m:ℕ):((m:ℝ)+1)*bin 4 (m+1)=((m:ℝ)+5)*bin 4 m:=by
 have H:=(Nat.choose_mul_succ_eq (m+4) 4).symm
 rw [show m+4+1-4=m+1 by omega,show m+4+1=m+1+4 by omega] at H
 have E:(m+1)*((m+1+4).choose 4)=(m+5)*((m+4).choose 4):=by
   rw [mul_comm (m+1),mul_comm (m+5),show m+5=m+1+4 by omega];exact H
 unfold bin;exact_mod_cast E
lemma base_step(m:ℕ):((m:ℝ)+1)*(m+8)*base23 (m+1)=((m:ℝ)+5)*(m+4)*base23 m:=by
 have B:=bin_step m
 have M:=mass_stepL (4+m) 4 (by omega) (by decide)
 rw [show 4+m+1=4+(m+1) by omega] at M;push_cast at M
 have E:((m:ℝ)+8)*mass (4+(m+1)) 4=((m:ℝ)+4)*mass (4+m) 4:=by linear_combination M
 have H:=congrArg₂ (fun a b:ℝ=>a*b) B E
 unfold base23 unequalCoef;linear_combination 36*H
theorem first_poly(m:ℕ): -12*((m:ℝ)+3)*firstCoef m=((m:ℝ)^2+43*m+132)*base23 m:=by
 unfold firstCoef base23
 linear_combination 36*((m:ℝ)+3)*ratio43 m+108*ratio34 m
/-- Actual conjugated collinear Casimir D+24 coefficient. -/
theorem actual_transfer(m:ℕ): -12*firstCoef m=cas m*base23 m-((m:ℝ)+4)^2*previous base23 m:=by
 cases m with
 | zero=>have H:=first_poly 0;norm_num [cas,previous] at H ⊢;linarith
 | succ m=>
   have H:=first_poly (m+1)
   have T:=base_step m
   have E:((m:ℝ)+4)*(-12*firstCoef (m+1)-(cas (m+1)*base23 (m+1)-((m:ℝ)+1+4)^2*base23 m))=0:=by
     unfold cas;simp only [Nat.cast_succ] at H ⊢
     linear_combination H-((m:ℝ)+5)*T
   have K:=sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left (by positivity))
   simpa [previous, Nat.cast_succ] using K
def colCoeff(l n:ℕ):ℝ:=if l≤n then coeff ((l:ℝ)+5) (n-l) else 0
lemma col_nonneg(l n:ℕ):0≤colCoeff l n:=by unfold colCoeff;split_ifs;exact (coeff_pos (by positivity) _).le;norm_num
lemma below(l n:ℕ)(h:n<l):colCoeff l n=0:=by simp [colCoeff,not_le.mpr h]
theorem gauss_transfer(l n:ℕ):(cas n-cas l)*colCoeff l n=((n:ℝ)+4)^2*previous (colCoeff l) n:=by
 by_cases L:l≤n
 · by_cases E:l=n
   · subst n;cases l <;>simp [previous,colCoeff]
   · have H:l<n:=lt_of_le_of_ne L E
     let j:=n-l-1
     have J:n=l+j+1:=by unfold j;omega
     rw [J]
     simp only [previous,colCoeff,if_neg (Nat.succ_ne_zero _),if_pos (by omega:l≤l+j+1),if_pos (by omega:l≤l+j+1-1),show l+j+1-l=j+1 by omega,show l+j+1-1-l=j by omega,Nat.cast_succ]
     rw [coeff,step];unfold cas;push_cast
     field_simp [show (j:ℝ)+1≠0 by positivity,show 2*((l:ℝ)+5)+j≠0 by positivity] <;>ring
 · have H:n<l:=lt_of_not_ge L
   have K:n-1<l:=by omega
   rw [below l n H];simp [previous,below l (n-1) K]
#print axioms first_poly
#print axioms actual_transfer
#print axioms gauss_transfer
end AdS5CFT4.Protected.HiddenTen.ThreeSpin
