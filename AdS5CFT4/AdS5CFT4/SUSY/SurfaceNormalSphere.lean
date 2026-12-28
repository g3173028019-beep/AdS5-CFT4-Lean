import Mathlib
/-! The original equatorial S5 normal chart of the Gukov–Witten
D3 probe, four true Cartesian transverse coordinates. The
point is (sqrt(1−|x|²) cos φ,sqrt(1−|x|²) sin φ,x).
This smooth chart avoids degenerate S3 angles at the equator.
Unit radius here; the common L² is reinstated in probe density.
Source fluctuation target arXiv:2402.07881 Eq.2.16–19. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.SurfaceNormal
abbrev X:=Fin 4→ℝ
abbrev E:=Sum (Fin 2) (Fin 4)
def dot(x y:X):ℝ:=∑i,x i*y i
def rad(x:X):ℝ:=Real.sqrt (1-dot x x)
def rvel(x p:X):ℝ:= -(dot x p)/rad x
def cir(φ:ℝ):Fin 2→ℝ:=![cos φ,sin φ]
def tang(φ:ℝ):Fin 2→ℝ:=![-sin φ,cos φ]
def point(x:X)(φ:ℝ):E→ℝ:=Sum.elim (fun i=>rad x*cir φ i) x
def vel(x p:X)(φ w:ℝ):E→ℝ:=Sum.elim (fun i=>rvel x p*cir φ i+rad x*w*tang φ i) p
lemma chart_unit(x:X)(φ:ℝ)(hx:dot x x<1):∑i:E,(point x φ i)^2=1:=by
 unfold point
 rw [Fintype.sum_sum_type]
 simp only [Sum.elim_inl,Sum.elim_inr,Fin.sum_univ_two,cir,Matrix.cons_val_zero,Matrix.cons_val_one,mul_pow]
 have r:rad x^2=1-dot x x:=Real.sq_sqrt (sub_nonneg.mpr hx.le)
 rw [←mul_add,cos_sq_add_sin_sq,mul_one,r]
 unfold dot
 simp_rw [pow_two]
 ring
lemma dot_path(x p:X):HasDerivAt (fun t:ℝ=>dot (fun i=>x i+t*p i) (fun i=>x i+t*p i)) (2*dot x p) 0:=by
 have H(i:Fin 4):HasDerivAt (fun t:ℝ=>x i+t*p i) (p i) 0:=by
  simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (p i)).const_add (x i)
 have K:=HasDerivAt.fun_sum (u:=Finset.univ) (fun i (_:i∈(Finset.univ:Finset (Fin 4)))=> (H i).mul (H i))
 apply K.congr_deriv
 unfold dot
 simp only [zero_mul,add_zero]
 rw [Finset.mul_sum]
 apply Finset.sum_congr rfl;intro i _;ring
lemma rad_path(x p:X)(hx:dot x x<1):
 HasDerivAt (fun t:ℝ=>rad (fun i=>x i+t*p i)) (rvel x p) 0:=by
 have d:HasDerivAt (fun t:ℝ=>1-dot (fun i=>x i+t*p i) (fun i=>x i+t*p i)) (-(2*dot x p)) 0:=by
  simpa using (hasDerivAt_const (0:ℝ) 1).fun_sub (dot_path x p)
 have nz:(1-dot (fun i=>x i+(0:ℝ)*p i) (fun i=>x i+0*p i))≠0:=by
  simpa using (sub_pos.mpr hx).ne'
 apply (d.sqrt nz).congr_deriv
 simp only [rvel,rad,zero_mul,add_zero]
 ring
theorem actual_tangent(x p:X)(φ w:ℝ)(hx:dot x x<1)(i:E):
 HasDerivAt (fun t:ℝ=>point (fun j=>x j+t*p j) (φ+t*w) i) (vel x p φ w i) 0:=by
 rcases i with i|i
 · have H:HasDerivAt (fun t:ℝ=>φ+t*w) w 0:=by simpa using ((hasDerivAt_id' (0:ℝ)).mul_const w).const_add φ
   fin_cases i
   · convert (rad_path x p hx).fun_mul H.cos using 1 <;>simp [point,vel,cir,tang] <;>ring
   · convert (rad_path x p hx).fun_mul H.sin using 1 <;>simp [point,vel,cir,tang] <;>ring
 · change HasDerivAt (fun t:ℝ=>x i+t*p i) (p i) 0
   simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (p i)).const_add (x i)
def inner(v w:E→ℝ):ℝ:=∑i,v i*w i
theorem actual_gram(x p q:X)(φ w z:ℝ)(hx:dot x x<1):
 inner (vel x p φ w) (vel x q φ z)=
   dot p q + dot x p*dot x q/(1-dot x x)+(1-dot x x)*w*z:=by
 unfold inner vel
 rw [Fintype.sum_sum_type]
 have P:0<rad x:=Real.sqrt_pos.2 (sub_pos.mpr hx)
 have S:rad x^2=1-dot x x:=Real.sq_sqrt (sub_nonneg.mpr hx.le)
 have trig:cos φ^2+sin φ^2=1:=cos_sq_add_sin_sq φ
 simp only [Sum.elim_inl,Sum.elim_inr,Fin.sum_univ_two,cir,tang,Matrix.cons_val_zero,Matrix.cons_val_one]
 have L:(rvel x p*cos φ+rad x*w*(-sin φ))*(rvel x q*cos φ+rad x*z*(-sin φ))+
      (rvel x p*sin φ+rad x*w*cos φ)*(rvel x q*sin φ+rad x*z*cos φ)=
        rvel x p*rvel x q+rad x^2*w*z:=by
  linear_combination (rvel x p*rvel x q+rad x^2*w*z)*trig
 rw [L,rvel,rvel,←S]
 change _ + dot p q = _
 field_simp [P.ne'] <;>ring
#print axioms chart_unit
#print axioms actual_tangent
#print axioms actual_gram
end AdS5CFT4.SUSY.SurfaceNormal
