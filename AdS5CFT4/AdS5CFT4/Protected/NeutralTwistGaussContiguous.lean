import AdS5CFT4.SUSY.PositiveGaussKernels
/-! Real-weight contiguous relation for the actual ordinary
collinear Gauss blocks, at arbitrary h>0, rather than only their
free integer-spin specialization. This real extension is needed
when the mother long multiplet acquires an anomalous dimension. -/
noncomputable section
namespace AdS5CFT4.Protected.NeutralTwist
open AdS5CFT4.SUSY.PositiveBlock Finset

def adjRatio(h:ℝ)(n:ℕ):ℝ:=2*(2*h+1)*((n:ℝ)+1)/(h*(2*h+n+1))
def aCoeff(h:ℝ):ℝ:=(h+1)^2/(4*(2*h+1)*(2*h+3))
def sh(f:ℕ→ℝ):ℕ→ℝ
 | 0=>0
 | n+1=>f n

theorem actual_adjacent(h:ℝ)(hh:0<h)(n:ℕ):
 coeff (h+1) n=adjRatio h n*coeff h (n+1):=by
 induction n with
 | zero=>
   simp only [coeff,adjRatio,step,Nat.cast_zero,add_zero,mul_one,one_mul]
   field_simp [hh.ne',show 2*h+1≠0 by positivity]
 | succ n ih=>
   change step (h+1) n*coeff (h+1) n=adjRatio h (n+1)*(step h (n+1)*coeff h (n+1))
   rw [ih]
   unfold step adjRatio
   push_cast
   field_simp [hh.ne',show (n:ℝ)+1≠0 by positivity,show (n:ℝ)+2≠0 by positivity,
     show 2*h+(n:ℝ)+1≠0 by positivity,show 2*h+(n:ℝ)+2≠0 by positivity,
     show 2*(h+1)+(n:ℝ)≠0 by positivity]
   ring

lemma contiguous_high(h:ℝ)(hh:0<h)(k:ℕ):
 coeff (h+1) (k+2)-coeff (h+1) (k+1)/2=
 coeff h (k+2)+aCoeff h*coeff (h+2) k:=by
 rw [actual_adjacent h hh (k+2),actual_adjacent h hh (k+1)]
 have E:coeff (h+2) k=adjRatio (h+1) k*(adjRatio h (k+1)*coeff h (k+2)):=by
  rw [show h+2=(h+1)+1 by ring,actual_adjacent (h+1) (by positivity),actual_adjacent h hh]
 rw [E,show coeff h (k+2+1)=step h (k+2)*coeff h (k+2) by rfl]
 unfold adjRatio aCoeff step
 push_cast
 field_simp [hh.ne',show h+1≠0 by positivity,show 2*h+1≠0 by positivity,show 2*h+3≠0 by positivity,
    show (k:ℝ)+3≠0 by positivity,show 2*h+(k:ℝ)+2≠0 by positivity,
    show 2*h+(k:ℝ)+3≠0 by positivity,show 2*(h+1)+(k:ℝ)+1≠0 by positivity]
 ring

theorem every_contiguous_coeff(h:ℝ)(hh:0<h)(n:ℕ):
 coeff (h+1) n-sh (coeff (h+1)) n/2=coeff h n+aCoeff h*sh (sh (coeff (h+2))) n:=by
 cases n with
 | zero=>simp [coeff,sh]
 | succ n=>
   cases n with
   | zero=>
     simp only [sh,coeff,step,Nat.cast_zero,add_zero,mul_one,one_mul,mul_zero,zero_add,add_zero]
     field_simp [hh.ne',show h+1≠0 by positivity]
     ring
   | succ k=>exact contiguous_high h hh k

#print axioms actual_adjacent
#print axioms every_contiguous_coeff
end AdS5CFT4.Protected.NeutralTwist
