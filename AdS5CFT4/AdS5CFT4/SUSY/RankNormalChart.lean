import Mathlib
/-! Actual S2 spectator normal chart in the round S5. A fixed
unit normal is varied; the remaining two normal coordinates are zero.
The chart calculation holds for any local unit n and tangent dn. -/
noncomputable section
namespace AdS5CFT4.SUSY.RankNormalChart
open BigOperators Real
abbrev V:=Fin 3→ℝ
abbrev E:=Sum (Fin 3) Unit
def dot(n m:V):ℝ:=∑i,n i*m i
def radius(x:ℝ):ℝ:=sqrt (1-x^2)
def point(x:ℝ)(n:V):E→ℝ:=Sum.elim (fun i=>radius x*n i) (fun _=>x)
def vel(x p:ℝ)(n m:V):E→ℝ:=
 Sum.elim (fun i=>radius x*m i-x*p/radius x*n i) (fun _=>p)
theorem actual_tangent(x p:ℝ)(n m:V)(hx:x^2<1)(i:E):
 HasDerivAt (fun t:ℝ=>point (x+t*p) (fun j=>n j+t*m j) i) (vel x p n m i) 0:=by
 have X:HasDerivAt (fun t:ℝ=>x+t*p) p 0:=by
  simpa using ((hasDerivAt_id' (0:ℝ)).mul_const p).const_add x
 have R:HasDerivAt (fun t:ℝ=>radius (x+t*p)) (-x*p/radius x) 0:=by
  have H:HasDerivAt (fun t:ℝ=>1-(x+t*p)^2) (-(2*x*p)) 0:=by
   convert (hasDerivAt_const (0:ℝ) 1).fun_sub (X.pow 2) using 1 <;>simp <;>ring
  have h:(1-(x+0*p)^2)≠0:=by simpa using (sub_pos.mpr hx).ne'
  convert H.sqrt h using 1 <;>simp [radius] <;>ring
 rcases i with i|u
 · have M:HasDerivAt (fun t:ℝ=>n i+t*m i) (m i) 0:=by
    simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (m i)).const_add (n i)
   change HasDerivAt (fun t:ℝ=>radius (x+t*p)*(n i+t*m i)) _ 0
   apply (R.mul M).congr_deriv
   simp [vel]
   ring
 · simpa [point,vel] using X
theorem chart_unit(x:ℝ)(n:V)(hx:x^2<1)(hu:dot n n=1):
 ∑i:E,(point x n i)^2=1:=by
 rw [Fintype.sum_sum_type]
 simp only [point,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,mul_pow]
 rw [←Finset.mul_sum,show (∑i:Fin 3,n i^2)=1 by simpa [dot,pow_two] using hu,
   mul_one,radius,Real.sq_sqrt (sub_nonneg.mpr hx.le)]
 ring
theorem actual_gram(x p q:ℝ)(n m l:V)(hx:x^2<1)(hu:dot n n=1)
 (hm:dot n m=0)(hl:dot n l=0):
 (∑i:E,vel x p n m i*vel x q n l i)=(1-x^2)*dot m l+p*q/(1-x^2):=by
 rw [Fintype.sum_sum_type]
 simp only [vel,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique]
 have A:radius x>0:=Real.sqrt_pos.2 (sub_pos.mpr hx)
 have R:radius x^2=1-x^2:=Real.sq_sqrt (sub_nonneg.mpr hx.le)
 have H:(∑i:Fin 3,(radius x*m i-x*p/radius x*n i)*
     (radius x*l i-x*q/radius x*n i))=
   radius x^2*dot m l-x*q*dot n m-x*p*dot n l+
   (x*p/radius x)*(x*q/radius x)*dot n n:=by
  unfold dot
  simp only [Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _
  field_simp [A.ne'] <;>ring
 rw [H,hu,hm,hl,R]
 rw [show (x*p/radius x)*(x*q/radius x)=x^2*p*q/(1-x^2) by
    rw [←R];ring]
 field_simp [(sub_pos.mpr hx).ne'] <;>ring
#print axioms actual_gram
#print axioms actual_tangent
end AdS5CFT4.SUSY.RankNormalChart
