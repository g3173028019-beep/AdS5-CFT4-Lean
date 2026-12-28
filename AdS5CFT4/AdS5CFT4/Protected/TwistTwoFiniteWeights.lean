import AdS5CFT4.Perturbative.TwistTwoOPEBlockWeight
/-! The true physical tree Gauss coefficient has an independently
measured Legendre weight. Its useful elementary telescoping
coordinates T and L are defined by actual finite products/sums.
No new OPE formula is assumed. -/
noncomputable section
namespace AdS5CFT4.Protected.HighSpin.FiniteOPE
open Finset
open AdS5CFT4.Perturbative.TwistTwoOPE (legWeight)

def tWeight(m j:ℕ):ℝ:=∏i∈range j,((m:ℝ)-i)/((m:ℝ)+i+1)
def lWeight(m j:ℕ):ℝ:=∑i∈range j,1/((m:ℝ)+i+1)
def wDiff(m j:ℕ):ℝ:=tWeight m j-tWeight m (j+1)
def wSlope(m j:ℕ):ℝ:= -tWeight m j*lWeight m j+tWeight m (j+1)*lWeight m (j+1)
def finiteAtom(m j:ℕ):ℝ:=wDiff m j*harmonic2 j-2*wSlope m j*harmonic1 j

@[simp] lemma t_zero_degree(m:ℕ):tWeight m 0=1:=by simp [tWeight]
@[simp] lemma l_zero_degree(m:ℕ):lWeight m 0=0:=by simp [lWeight]
lemma t_next(m j:ℕ):
 tWeight m (j+1)=tWeight m j*((m:ℝ)-j)/((m:ℝ)+j+1):=by
 rw [tWeight,prod_range_succ,←tWeight,mul_div_assoc]
lemma l_next(m j:ℕ):lWeight m (j+1)=lWeight m j+1/((m:ℝ)+j+1):=by rw [lWeight,sum_range_succ,←lWeight]
lemma harmonic1_next(j:ℕ):harmonic1 (j+1)=harmonic1 j+1/((j:ℝ)+1):=by rw [harmonic1,sum_range_succ,←harmonic1]
lemma harmonic2_next(j:ℕ):harmonic2 (j+1)=harmonic2 j+1/((j:ℝ)+1)^2:=by rw [harmonic2,sum_range_succ,←harmonic2]
lemma t_above(m j:ℕ)(h:m<j):tWeight m j=0:=by
 unfold tWeight
 exact prod_eq_zero (mem_range.mpr h) (by simp)

lemma t_factorial(m j:ℕ)(h:j ≤ m):tWeight m j=
 (m.factorial:ℝ)^2/(((m-j).factorial:ℝ)*((m+j).factorial:ℝ)):=by
 induction j with
 | zero=>
   simp
   have H:(m.factorial:ℝ)≠0:=by positivity
   field_simp [H]
 | succ j ih=>
   rw [t_next,ih (by omega)]
   have E:m-j=(m-(j+1))+1:=by omega
   have F:m+(j+1)=(m+j)+1:=by omega
   have G:((m-(j+1):ℕ):ℝ)+1=(m:ℝ)-j:=by rw [Nat.cast_sub (by omega : j+1 ≤ m)];push_cast;ring
   rw [E,F,Nat.factorial_succ,Nat.factorial_succ]
   push_cast
   rw [G]
   have A:0<(m:ℝ)-j:=sub_pos.mpr (by exact_mod_cast (show j < m by omega))
   field_simp [A.ne',show ((m:ℝ)+j+1)≠0 by positivity,
     show (((m-(j+1)).factorial):ℝ)≠0 by positivity,
     show ((m+j).factorial:ℝ)≠0 by positivity]

lemma w_exact(m j:ℕ):
 wDiff m j=(2*(j:ℝ)+1)*tWeight m j/((m:ℝ)+j+1):=by
 rw [wDiff,t_next]
 field_simp [show ((m:ℝ)+j+1)≠0 by positivity]
 ring
lemma w_is_legendre(m j:ℕ)(h:j ≤ m):wDiff m j=legWeight m j:=by
 rw [w_exact,t_factorial m j h,legWeight,Nat.factorial_succ]
 push_cast
 field_simp [show ((m-j).factorial:ℝ)≠0 by positivity,show ((m+j).factorial:ℝ)≠0 by positivity,
  show ((m:ℝ)+j+1)≠0 by positivity]

lemma slope_exact(m j:ℕ):
 wSlope m j=wDiff m j*(1/(2*(j:ℝ)+1)-lWeight m (j+1)):=by
 rw [wSlope,w_exact,t_next,l_next]
 field_simp [show (2*(j:ℝ)+1)≠0 by positivity,show (m:ℝ)+j+1≠0 by positivity]
 ring

#print axioms t_factorial
#print axioms w_is_legendre
#print axioms slope_exact
end AdS5CFT4.Protected.HighSpin.FiniteOPE
