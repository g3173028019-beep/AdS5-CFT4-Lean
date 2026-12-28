import Mathlib
noncomputable section
open Real MeasureTheory Set
open scoped Interval
namespace AdS5CFT4.Moduli.LLMEdgeCWZ

def mode(n:ℕ)(a b x:ℝ):ℝ:=a*cos ((n:ℝ)*x)+b*sin ((n:ℝ)*x)
def primitive(n:ℕ)(a b x:ℝ):ℝ:=(a*sin ((n:ℝ)*x)+b*(1-cos ((n:ℝ)*x)))/(n:ℝ)
theorem actual_primitive {n:ℕ}(hn:0<n)(a b x:ℝ):HasDerivAt (primitive n a b) (mode n a b x) x:=by
  have N:(n:ℝ)≠0:=by exact_mod_cast hn.ne'
  have J:HasDerivAt (fun t:ℝ=>(n:ℝ)*t) (n:ℝ) x:=by simpa using (hasDerivAt_id x).const_mul (n:ℝ)
  apply ((((J.sin.const_mul a).add ((J.cos.const_sub 1).const_mul b))).div_const (n:ℝ)).congr_deriv
  unfold mode
  field_simp [N] <;> ring

theorem measured_primitive {n:ℕ}(hn:0<n)(a b x:ℝ):
    (∫t in (0:ℝ)..x,mode n a b t)=primitive n a b x:=by
  have C:Continuous (mode n a b):=by unfold mode;fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>actual_primitive hn a b t) (C.intervalIntegrable ..)]
  simp [primitive]
theorem actual_zero_mean {n:ℕ}(hn:0<n)(a b:ℝ):(∫x in (0:ℝ)..2*π,mode n a b x)=0:=by
  have S:sin ((n:ℝ)*(2*π))=0:=by simpa using sin_nat_mul_two_pi_sub 0 n
  rw [measured_primitive hn,primitive,S,cos_nat_mul_two_pi];simp

theorem square_mode(n:ℕ)(a b x:ℝ):mode n a b x^2=(a^2+b^2)/2+mode (2*n) ((a^2-b^2)/2) (a*b) x:=by
  unfold mode
  rw [Nat.cast_mul,Nat.cast_ofNat,show (2:ℝ)*(n:ℝ)*x=2*((n:ℝ)*x) by ring,cos_two_mul,sin_two_mul]
  linear_combination b^2*sin_sq_add_cos_sq ((n:ℝ)*x)

theorem actual_square {n:ℕ}(hn:0<n)(a b:ℝ):(∫x in (0:ℝ)..2*π,mode n a b x^2)=π*(a^2+b^2):=by
  simp_rw [square_mode]
  have C:Continuous (mode (2*n) ((a^2-b^2)/2) (a*b)):=by unfold mode;fun_prop
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable ..) (C.intervalIntegrable ..),
    actual_zero_mean (by omega : 0<2*n),intervalIntegral.integral_const]
  simp [smul_eq_mul];ring

def CWZ(f g:ℝ→ℝ):ℝ:=1/(4*π)*(∫x in (0:ℝ)..2*π,
    f x*(∫y in (0:ℝ)..x,g y)-g x*(∫y in (0:ℝ)..x,f y))
theorem actual_CWZ {n:ℕ}(hn:0<n)(a b c d:ℝ):CWZ (mode n a b) (mode n c d)= -(a*d-b*c)/(2*(n:ℝ)):=by
  unfold CWZ
  have E:(fun x:ℝ=>mode n a b x*(∫y in (0:ℝ)..x,mode n c d y)-mode n c d x*(∫y in (0:ℝ)..x,mode n a b y))=
      fun x=>(a*d-b*c)/(n:ℝ)*(cos ((n:ℝ)*x)-1):=by
    funext x
    rw [measured_primitive hn,measured_primitive hn]
    unfold mode primitive
    calc _=(a*d-b*c)/(n:ℝ)*(cos ((n:ℝ)*x)-(sin ((n:ℝ)*x)^2+cos ((n:ℝ)*x)^2)):=by ring
      _=_:=by rw [sin_sq_add_cos_sq]
  have C:Continuous (fun x:ℝ=>cos ((n:ℝ)*x)):=by fun_prop
  rw [E,intervalIntegral.integral_const_mul,intervalIntegral.integral_sub (C.intervalIntegrable ..) (continuous_const.intervalIntegrable ..)]
  have Z:(∫x in (0:ℝ)..2*π,cos ((n:ℝ)*x))=0:=by simpa [mode] using actual_zero_mean hn 1 0
  rw [Z,intervalIntegral.integral_const]
  simp [smul_eq_mul]
  field_simp [pi_ne_zero,show (n:ℝ)≠0 by exact_mod_cast hn.ne'] <;>ring

theorem corrected_gravity_factor {κ h:ℝ}(hp:0<h)(hk:κ^2=16*π^5*h^2):
    4*π^4*h^2/κ^2=1/(4*π):=by rw [hk];field_simp [pi_ne_zero,hp.ne'] <;>ring

def radiusSq(h R:ℝ)(n:ℕ)(a b x:ℝ):ℝ:=R^2+2*h*mode n a b x
def area(h R:ℝ)(n:ℕ)(a b:ℝ):ℝ:=(∫x in (0:ℝ)..2*π,radiusSq h R n a b x)/2

theorem actual_area {n:ℕ}(hn:0<n)(h R a b:ℝ):area h R n a b=π*R^2:=by
  unfold area radiusSq
  have C:Continuous (mode n a b):=by unfold mode;fun_prop
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable ..) ((C.const_mul (2*h)).intervalIntegrable ..),
    intervalIntegral.integral_const_mul,actual_zero_mean hn,intervalIntegral.integral_const]
  simp [smul_eq_mul];ring

def energy(h R:ℝ)(n:ℕ)(a b:ℝ):ℝ:=((∫x in (0:ℝ)..2*π,(radiusSq h R n a b x)^2)-2*π*R^4)/(16*π*h^2)
theorem actual_energy {n:ℕ}(hn:0<n){h:ℝ}(hp:0<h)(R a b:ℝ):energy h R n a b=(a^2+b^2)/4:=by
  unfold energy radiusSq
  have E:(fun x:ℝ=>(R^2+2*h*mode n a b x)^2)=fun x=>R^4+4*h*R^2*mode n a b x+4*h^2*mode n a b x^2:=by funext x;ring
  rw [E]
  have C:Continuous (mode n a b):=by unfold mode;fun_prop
  have C1 : Continuous (fun x:ℝ=>R^4+4*h*R^2*mode n a b x) := by fun_prop
  have C2 : Continuous (fun x:ℝ=>4*h^2*mode n a b x^2) := by fun_prop
  have C3 : Continuous (fun x:ℝ=>4*h*R^2*mode n a b x) := by fun_prop
  have I1 := intervalIntegral.integral_add (C1.intervalIntegrable (μ:=volume) 0 (2*π)) (C2.intervalIntegrable (μ:=volume) 0 (2*π))
  have I2 := intervalIntegral.integral_add ((show Continuous (fun _:ℝ=>R^4) by fun_prop).intervalIntegrable (μ:=volume) 0 (2*π)) (C3.intervalIntegrable (μ:=volume) 0 (2*π))
  rw [I1,I2,intervalIntegral.integral_const_mul,actual_zero_mean hn,intervalIntegral.integral_const_mul,actual_square hn,intervalIntegral.integral_const]
  simp [smul_eq_mul];field_simp [hp.ne',pi_ne_zero] <;>ring

theorem actual_Hamilton {n:ℕ}(hn:0<n){h:ℝ}(hp:0<h)(R a b c d:ℝ):
    HasDerivAt (fun ε:ℝ=>energy h R n (a+ε*c) (b+ε*d))
      (CWZ (mode n c d) (mode n ((n:ℝ)*b) (-(n:ℝ)*a))) 0:=by
  simp_rw [actual_energy hn hp]
  rw [actual_CWZ hn]
  have A:=((hasDerivAt_id (0:ℝ)).mul_const c).const_add a
  have B:=((hasDerivAt_id (0:ℝ)).mul_const d).const_add b
  apply (((A.pow 2).add (B.pow 2)).div_const 4).congr_deriv
  simp
  field_simp [show (n:ℝ)≠0 by exact_mod_cast hn.ne'] <;>ring
#print axioms measured_primitive
#print axioms actual_CWZ
#print axioms corrected_gravity_factor
#print axioms actual_area
#print axioms actual_energy
#print axioms actual_Hamilton
end AdS5CFT4.Moduli.LLMEdgeCWZ
