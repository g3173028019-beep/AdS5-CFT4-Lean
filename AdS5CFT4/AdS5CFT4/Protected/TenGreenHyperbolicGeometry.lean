import AdS5CFT4.Protected.TenGreenRadialFlux
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Actual Poincare/hyperboloid and polar tangent quadratic forms.
This checks why a resolved KK coefficient with radial argument
r=exp(−s), cosh(s)=ζ has the volume sinh(s)^4. All formulae are
the literal ambient Lorentz quadratic form, including the extra
fifth spatial coordinate of the hyperboloid embedding. -/
noncomputable section
namespace AdS5CFT4.Protected.TenGreen.Radial.Geometry
open Finset Real
open scoped BigOperators
abbrev U:=Fin 4→ℝ
abbrev V:=Fin 5→ℝ
def sq4(u:U):ℝ:=∑i,u i^2
def dot4(u p:U):ℝ:=∑i,u i*p i
def time (u:U)(z:ℝ):ℝ:=(sq4 u+z^2+1)/(2*z)
def fifth (u:U)(z:ℝ):ℝ:=(sq4 u+z^2-1)/(2*z)
def spatial (u:U)(z:ℝ):U:=fun i=>u i/z
def dt (u p:U)(z v:ℝ):ℝ:=(2*dot4 u p+2*z*v)/(2*z)-(sq4 u+z^2+1)*v/(2*z^2)
def d5 (u p:U)(z v:ℝ):ℝ:=(2*dot4 u p+2*z*v)/(2*z)-(sq4 u+z^2-1)*v/(2*z^2)
def ds (u p:U)(z v:ℝ):U:=fun i=>p i/z-u i*v/z^2
theorem genuine_hyperboloid (u:U){z:ℝ}(hz:0<z):
    -(time u z)^2+sq4 (spatial u z)+(fifth u z)^2= -1:=by
  unfold time fifth sq4 spatial
  simp only [div_pow,←sum_div]
  field_simp [hz.ne'];ring
lemma sq_derivative (u p:U):
    HasDerivAt (fun t:ℝ=>sq4 (fun i=>u i+t*p i)) (2*dot4 u p) 0:=by
  unfold sq4 dot4
  have H(i:Fin 4):HasDerivAt (fun t:ℝ=>(u i+t*p i)^2) (2*(u i*p i)) 0:=by
    convert (((hasDerivAt_const (0:ℝ) (u i)).add ((hasDerivAt_id 0).mul_const (p i))).pow 2) using 1
    · rfl
    · simp <;>ring
  simpa only [←Finset.mul_sum] using HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>H i)
lemma time_derivative (u p:U){z:ℝ}(hz:0<z)(v:ℝ):
    HasDerivAt (fun t:ℝ=>time (fun i=>u i+t*p i) (z+t*v)) (dt u p z v) 0:=by
  have H:= (hasDerivAt_const (0:ℝ) z).add ((hasDerivAt_id 0).mul_const v)
  have E:=((sq_derivative u p).add (H.pow 2)).add (hasDerivAt_const 0 (1:ℝ))
  have Q:=E.div (H.const_mul 2) (by simp [hz.ne'])
  convert Q using 1
  · rfl
  · simp [time,dt] <;>field_simp [hz.ne'] <;>ring
lemma fifth_derivative (u p:U){z:ℝ}(hz:0<z)(v:ℝ):
    HasDerivAt (fun t:ℝ=>fifth (fun i=>u i+t*p i) (z+t*v)) (d5 u p z v) 0:=by
  have H:= (hasDerivAt_const (0:ℝ) z).add ((hasDerivAt_id 0).mul_const v)
  have E:=((sq_derivative u p).add (H.pow 2)).sub (hasDerivAt_const 0 (1:ℝ))
  have Q:=E.div (H.const_mul 2) (by simp [hz.ne'])
  convert Q using 1
  · rfl
  · simp [fifth,d5] <;>field_simp [hz.ne'] <;>ring
lemma space_derivative (u p:U){z:ℝ}(hz:0<z)(v:ℝ)(i:Fin 4):
    HasDerivAt (fun t:ℝ=>spatial (fun i=>u i+t*p i) (z+t*v) i) (ds u p z v i) 0:=by
  have H:= (hasDerivAt_const (0:ℝ) z).add ((hasDerivAt_id 0).mul_const v)
  have E:=(hasDerivAt_const (0:ℝ) (u i)).add ((hasDerivAt_id 0).mul_const (p i))
  convert E.div H (by simp [hz.ne']) using 1
  · rfl
  · simp [spatial,ds] <;>field_simp [hz.ne'] <;>ring
theorem genuine_metric (u p:U){z:ℝ}(hz:0<z)(v:ℝ):
    -(dt u p z v)^2+sq4 (ds u p z v)+(d5 u p z v)^2=(sq4 p+v^2)/z^2:=by
  have E(i:Fin 4):(p i/z-u i*v/z^2)^2=p i^2/z^2-2*v/z^3*(u i*p i)+v^2/z^4*u i^2:=by
    field_simp [hz.ne'];ring
  unfold dt d5 ds sq4 dot4
  simp_rw [E,sum_add_distrib,sum_sub_distrib,←sum_div,←mul_sum]
  field_simp [hz.ne'];ring
def sq5(ω:V):ℝ:=∑i,ω i^2
def dot5(ω τ:V):ℝ:=∑i,ω i*τ i
theorem actual_polar_metric (s a:ℝ)(ω τ:V)(h:sq5 ω=1)(j:dot5 ω τ=0):
    -(sinh s*a)^2+sq5 (fun i=>cosh s*a*ω i+sinh s*τ i)=a^2+sinh s^2*sq5 τ:=by
  have E(i:Fin 5):(cosh s*a*ω i+sinh s*τ i)^2=
      (cosh s*a)^2*ω i^2+2*(cosh s*a)*sinh s*(ω i*τ i)+sinh s^2*τ i^2:=by ring
  unfold sq5 at h ⊢
  unfold dot5 at j
  simp only [E,sum_add_distrib,←mul_sum,h,j,mul_one,mul_zero,add_zero]
  nlinarith [congrArg (fun x:ℝ=>a^2*x) (Real.cosh_sq_sub_sinh_sq s)]
#print axioms genuine_metric
#print axioms actual_polar_metric
end AdS5CFT4.Protected.TenGreen.Radial.Geometry
