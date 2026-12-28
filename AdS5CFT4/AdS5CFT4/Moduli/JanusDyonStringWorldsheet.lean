import AdS5CFT4.Moduli.JanusDyonStringPotential
noncomputable section
open Real Matrix
namespace AdS5CFT4.Moduli.JanusDyonString
namespace Profile
def localT(B:Profile)(a b u:ℝ):ℝ:=sqrt (a*exp (B.phi u)+b*exp (-B.phi u))
def V(B:Profile)(a b u:ℝ):ℝ:=sqrt (B.W a b u)
theorem actual_tension_factor(B:Profile){a b:ℝ}(ha:0≤a)(hb:0≤b)(u:ℝ):
 B.V a b u=exp (2*B.A u)*B.localT a b u:=by
 have F:B.W a b u=(exp (2*B.A u))^2*(a*exp (B.phi u)+b*exp (-B.phi u)):=by
   unfold W plus minus
   rw [show 4*B.A u-B.phi u=4*B.A u+(-B.phi u) by ring,exp_add,exp_add,pow_two,←exp_add]
   rw [show exp (4*B.A u+B.phi u)=exp (4*B.A u)*exp (B.phi u) by rw [exp_add]]
   rw [show exp (4*B.A u)=exp (2*B.A u)*exp (2*B.A u) by rw [←exp_add];congr 1;ring]
   ring
 rw [V,F,sqrt_mul (sq_nonneg _),sqrt_sq (exp_pos _).le,localT]
theorem V_jet(B:Profile){a b:ℝ}(ha:0≤a)(hb:0≤b)(hn:0<a+b)(u:ℝ):
 HasDerivAt (B.V a b) (B.W1 a b u/(2*B.V a b u)) u:=
 (B.W_jet a b u).sqrt (B.W_pos ha hb hn u).ne'
theorem actual_normal_mass(B:Profile){a b u:ℝ}(ha:0≤a)(hb:0≤b)(hn:0<a+b)(h:B.W1 a b u=0):
 deriv (deriv (B.V a b)) u/(B.V a b u*exp (-2*B.A u))=2+(B.p u)^2/(6*exp (-2*B.A u)):=by
 have P:0<B.V a b u:=sqrt_pos.mpr (B.W_pos ha hb hn u)
 have eq:deriv (B.V a b)=fun t=>B.W1 a b t/(2*B.V a b t):=funext (fun t=>(B.V_jet ha hb hn t).deriv)
 have J:HasDerivAt (fun t=>B.W1 a b t/(2*B.V a b t)) _ u:=
   (B.actual_positive_source a b u).div ((B.V_jet ha hb hn u).const_mul 2) (by positivity)
 rw [eq,J.deriv,h]
 simp only [zero_mul,zero_add,sub_zero]
 have S:(B.V a b u)^2=B.W a b u:=sq_sqrt (B.W_pos ha hb hn u).le
 rw [←S]
 field_simp [P.ne',(exp_pos (-2*B.A u)).ne'] <;>ring
end Profile

def gram(f z e vt vz:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
 !![-f/z^2+e^2*vt^2,e^2*vt*vz;e^2*vt*vz,f/z^2+e^2*vz^2]
def NG(T f z e vt vz:ℝ):ℝ:=T*sqrt (-(gram f z e vt vz).det)
def rankDensity(T f z vt vz s:ℝ):ℝ:=T*sqrt ((f/z^2)^2+s*(f/z^2)*(vz^2-vt^2))
theorem actual_worldsheet_det(f z e vt vz:ℝ):
 -(gram f z e vt vz).det=(f/z^2)^2+e^2*(f/z^2)*(vz^2-vt^2):=by
 rw [gram,det_fin_two_of];ring

theorem actual_worldsheet_action(T f z e vt vz:ℝ):NG T f z e vt vz=rankDensity T f z vt vz (e^2):=by
 rw [NG,actual_worldsheet_det];rfl
/-- Differentiate the actual rank parameter ε², not an invented
normal scalar kinetic density. -/
theorem actual_kinetic_jet {f z:ℝ}(hf:0<f)(hz:0<z)(T vt vz:ℝ):
 HasDerivAt (rankDensity T f z vt vz) (T*(vz^2-vt^2)/2) 0:=by
 have H:HasDerivAt (fun s:ℝ=>(f/z^2)^2+s*(f/z^2)*(vz^2-vt^2)) ((f/z^2)*(vz^2-vt^2)) 0:=by
   convert (((hasDerivAt_id' (0:ℝ)).mul_const (f/z^2)).mul_const (vz^2-vt^2)).const_add ((f/z^2)^2) using 1 <;>simp <;>ring
 have N:= (H.sqrt (by simp only [zero_mul,add_zero]; exact pow_ne_zero 2 (div_pos hf (by positivity : 0<z^2)).ne')).const_mul T
 apply N.congr_deriv
 simp [sqrt_sq (by positivity:0≤f/z^2)]
 field_simp [hf.ne',hz.ne'] <;>ring

theorem actual_fixed_slice(B:Profile){a b:ℝ}(ha:0≤a)(hb:0≤b)(u:ℝ){z:ℝ}(hz:0<z)(vt vz:ℝ):
 NG (B.localT a b u) (exp (2*B.A u)) z 0 vt vz=B.V a b u/z^2:=by
 rw [actual_worldsheet_action,rankDensity]
 simp [sqrt_sq (by positivity:0≤exp (2*B.A u)/z^2)]
 rw [B.actual_tension_factor ha hb]
 ring
/-- The unit-slice normal kinetic normalization V exp(-2A) is T. -/
theorem kinetic_factor(B:Profile){a b:ℝ}(ha:0≤a)(hb:0≤b)(u:ℝ):
 B.V a b u*exp (-2*B.A u)=B.localT a b u:=by
 rw [B.actual_tension_factor ha hb]
 rw [mul_right_comm,←exp_add,show 2*B.A u+ -2*B.A u=0 by ring,exp_zero,one_mul]
def euclideanGram(f a b vt vz:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![f*a+vt^2,vt*vz;vt*vz,f*b+vz^2]
theorem euclidean_graph_bound {f a b T minV:ℝ}(hf:0<f)(ha:0<a)(hb:0<b)(ht:0≤T)(hmin:minV≤T*f)(vt vz:ℝ):
 minV*sqrt (a*b)≤T*sqrt ((euclideanGram f a b vt vz).det):=by
 have E:(euclideanGram f a b vt vz).det=f^2*(a*b)+f*(b*vt^2+a*vz^2):=by rw [euclideanGram,det_fin_two_of];ring
 have H:f^2*(a*b)≤(euclideanGram f a b vt vz).det:=by rw [E];exact le_add_of_nonneg_right (by positivity)
 have J:=sqrt_le_sqrt H
 rw [sqrt_mul (sq_nonneg f),sqrt_sq hf.le] at J
 exact (mul_le_mul_of_nonneg_right hmin (sqrt_nonneg _)).trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left J ht)
#print axioms actual_worldsheet_det
#print axioms actual_kinetic_jet
#print axioms actual_fixed_slice
#print axioms kinetic_factor
#print axioms Profile.actual_normal_mass
#print axioms euclidean_graph_bound
end AdS5CFT4.Moduli.JanusDyonString
