import AdS5CFT4.Protected.GlobalSpinTwoDerivativeContact
import Mathlib.Data.Nat.Choose.Vandermonde
noncomputable section
namespace AdS5CFT4.Protected.GlobalLeadingSpin
open Real Finset
open scoped Interval
abbrev F (n:ℕ):ℝ:=(n.factorial:ℝ)
abbrev R (h j:ℕ):ℝ:=((h+1).ascFactorial j:ℝ)
def weight (h j:ℕ):ℝ:=F j*R h j
lemma fpos(n:ℕ):0<F n:=by exact_mod_cast Nat.factorial_pos n
lemma rpos(h j:ℕ):0<R h j:=by exact_mod_cast Nat.ascFactorial_pos h j
lemma wpos(h j:ℕ):0<weight h j:=mul_pos (fpos _) (rpos _ _)
lemma fr(h j:ℕ):F h*R h j=F (h+j):=by exact_mod_cast Nat.factorial_mul_ascFactorial h j
lemma choose_read(n k:ℕ)(hk:k≤n):(n.choose k:ℝ)=F n/(F k*F (n-k)):=by
 apply (eq_div_iff (mul_ne_zero (fpos _).ne' (fpos _).ne')).2
 have H:((n.choose k:ℝ)*F k)*F (n-k)=F n:=by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
 simpa only [mul_assoc] using H
lemma conv(h l:ℕ):
 (∑ j∈range (l+1),l.choose j*(2*h+l).choose (h+l-j))=(2*h+2*l).choose (h+l):=by
 have H:=Nat.add_choose_eq l (2*h+l) (h+l)
 rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,show l+(2*h+l)=2*h+2*l by omega] at H
 rw [H]
 apply sum_subset (range_mono (by omega))
 intro j _ hj
 have H:l<j:=by have:=not_lt.mp (show ¬j<l+1 by simpa only [mem_range] using hj);omega
 simp [Nat.choose_eq_zero_of_lt H]
lemma term(h l j:ℕ)(hj:j≤l):1/(weight h j*weight h (l-j))=
 F h^2/(F l*F (2*h+l))*((l.choose j:ℝ)*((2*h+l).choose (h+l-j):ℝ)):=by
 rw [choose_read l j hj,choose_read (2*h+l) (h+l-j) (by omega),show 2*h+l-(h+l-j)=h+j by omega,show h+l-j=h+(l-j) by omega,←fr h j,←fr h (l-j)]
 unfold weight
 field_simp [(fpos _).ne',(rpos _ _).ne'] <;> ring
def normSum(h l:ℕ):ℝ:=∑ j∈range (l+1),1/(weight h j*weight h (l-j))
theorem norm_sum(h l:ℕ):normSum h l=R (2*h+l) l/(F l*(R h l)^2):=by
 unfold normSum
 calc
  _=∑ j∈range (l+1),F h^2/(F l*F (2*h+l))*((l.choose j:ℝ)*((2*h+l).choose (h+l-j):ℝ)):=by
    apply sum_congr rfl;intro j hj;exact term h l j (by simpa using hj)
  _=F h^2/(F l*F (2*h+l))*((2*h+2*l).choose (h+l):ℝ):=by
    rw [←mul_sum];congr 1;exact_mod_cast conv h l
  _=_:=by
    rw [choose_read (2*h+2*l) (h+l) (by omega),show 2*h+2*l-(h+l)=h+l by omega,show 2*h+2*l=(2*h+l)+l by omega,←fr (2*h+l) l,←fr h l]
    field_simp [(fpos _).ne',(rpos _ _).ne'] <;>ring
def measuredRaised(L:ℝ)(h j:ℕ):ℝ:=(R h j)^2*(2*π^2*(∫y in (0:ℝ)..1,y^j))*
 AdS5CFT4.Moduli.GlobalKG.measuredKGnorm L (h+1:ℕ) j 0
lemma gamma_h(h:ℕ)(hh:0<h):Gamma (h:ℝ)=F h/h:=by
 have T:=Gamma_add_one (show (h:ℝ)≠0 by exact_mod_cast hh.ne')
 rw [Gamma_nat_eq_factorial] at T
 exact (eq_div_iff (by exact_mod_cast hh.ne')).2 (by linarith only [T])
theorem actual_measured_raised(L:ℝ)(hL:0<L)(h j:ℕ)(hh:0<h):
 measuredRaised L h j=(2*π^2*L^3/h)*weight h j:=by
 have hp:2≤((h+1:ℕ):ℝ):=by exact_mod_cast (show 2≤h+1 by omega)
 unfold measuredRaised
 rw [(AdS5CFT4.Moduli.GlobalKG.positive_measured_KGnorm hL hp j 0).1,
 AdS5CFT4.Moduli.GlobalKG.closedNorm,AdS5CFT4.Moduli.GlobalKG.generic_norm_base (by positivity) (by linarith) (by linarith),integral_pow]
 unfold AdS5CFT4.Moduli.GlobalKG.omega
 push_cast
 simp only [Nat.cast_zero,mul_zero,add_zero,pow_zero,zero_pow,one_pow,sub_self,pow_one,zero_add,one_mul]
 rw [show (h:ℝ)+1-1=h by ring]
 have G1:Gamma ((j:ℝ)+2)=F (j+1):=by
  rw [show (j:ℝ)+2=((j+1:ℕ):ℝ)+1 by push_cast;ring,Gamma_nat_eq_factorial]
 have G2:Gamma ((j:ℝ)+2+(h:ℝ))=(((j+h:ℕ):ℝ)+1)*F (j+h) := by
  rw [show (j:ℝ)+2+(h:ℝ)=((j+h:ℕ):ℝ)+1+1 by push_cast;ring,Gamma_add_one (show ((j+h:ℕ):ℝ)+1≠0 by positivity),Gamma_nat_eq_factorial]
 have G2' : Gamma ((j:ℝ)+2+(h:ℝ))=(((j+h:ℕ):ℝ)+1)*F (j+h):=G2
 simp only [Nat.cast_add,Nat.cast_one] at *
 rw [G1,G2',gamma_h h hh,show F (j+1)=((j:ℝ)+1)*F j by unfold F;rw [Nat.factorial_succ];push_cast;ring,show j+h=h+j by omega,←fr h j]
 simp only [zero_pow (Nat.succ_ne_zero j),sub_zero]

 unfold weight
 field_simp [(fpos _).ne',(rpos _ _).ne',show (h:ℝ)≠0 by exact_mod_cast hh.ne',show (j:ℝ)+1≠0 by positivity,show ((j+h:ℕ):ℝ)+1≠0 by positivity] <;> push_cast <;>ring
#print axioms norm_sum
#print axioms actual_measured_raised
end AdS5CFT4.Protected.GlobalLeadingSpin
