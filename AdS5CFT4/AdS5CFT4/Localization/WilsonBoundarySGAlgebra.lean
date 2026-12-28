import Mathlib
/-! Selected three-soliton boundary sine-Gordon τ function of
Ciavarella arXiv:1011.1440v1 (2.5–2.13), with moving opposite
velocities and one stationary anti-soliton. Use scaled U=x/s,
T=v t/s, s²+v²=1. Here k=tanh(rapidity/2)^2=(1−s)/(1+s).
The complete bilinear PDE polynomial, not just the asymptotic
delay, is checked for arbitrary actual exponential amplitudes. -/
noncomputable section
open Real
namespace AdS5CFT4.Localization.WilsonBoundarySG

def K(s:ℝ):ℝ:=(1-s)/(1+s)
def vv(s:ℝ):ℝ:=1-s^2
def r(s k u w z:ℝ):ℝ:=1-vv s*u*w-k*z*(u+w)
def i(s k u w z:ℝ):ℝ:=u+w+z-vv s*k^2*u*w*z
def rt(k u w z:ℝ):ℝ:=k*z*(u-w)
def rtt(k u w z:ℝ):ℝ:= -k*z*(u+w)
def rx(s k u w z:ℝ):ℝ:=2*vv s*u*w+k*(1+s)*z*(u+w)
def rxx(s k u w z:ℝ):ℝ:= -4*vv s*u*w-k*(1+s)^2*z*(u+w)
def it(u w:ℝ):ℝ:=w-u
def itt(u w:ℝ):ℝ:=u+w
def ix(s k u w z:ℝ):ℝ:= -(u+w)-s*z+vv s*k^2*(2+s)*u*w*z
def ixx(s k u w z:ℝ):ℝ:=u+w+s^2*z-vv s*k^2*(2+s)^2*u*w*z

lemma re_certificate(s k u w z:ℝ):
    r s k u w z*(vv s*rtt k u w z-rxx s k u w z)-i s k u w z*(vv s*itt u w-ixx s k u w z)-
    vv s*((rt k u w z)^2-(it u w)^2)+((rx s k u w z)^2-(ix s k u w z)^2)=
    2*s*z*(u+w)*(k*s^2*u*w-k*u*w+1)*(k*s+k+s-1):=by
  unfold r i rtt rxx itt ixx rt it rx ix vv
  ring
lemma im_certificate(s k u w z:ℝ):
    r s k u w z*(vv s*itt u w-ixx s k u w z)+i s k u w z*(vv s*rtt k u w z-rxx s k u w z)-
    2*vv s*rt k u w z*it u w+2*rx s k u w z*ix s k u w z+s^2*r s k u w z*i s k u w z=
    -4*u*w*z*(k-1)*(s-1)*(s+1)*(k*s+k+s-1):=by
  unfold r i rtt rxx itt ixx rt it rx ix vv
  ring

lemma K_pos{s:ℝ}(S:0<s)(H:s<1):0<K s:=div_pos (sub_pos.2 H) (by linarith)
lemma K_relation{s:ℝ}(S:0<s):K s*s+K s+s-1=0:=by
  unfold K
  field_simp [show 1+s≠0 by linarith]
  ring

theorem tau_bilinear_re{s:ℝ}(S:0<s)(u w z:ℝ):
    r s (K s) u w z*(vv s*rtt (K s) u w z-rxx s (K s) u w z)-
    i s (K s) u w z*(vv s*itt u w-ixx s (K s) u w z)-
    vv s*((rt (K s) u w z)^2-(it u w)^2)+((rx s (K s) u w z)^2-(ix s (K s) u w z)^2)=0:=by
  rw [re_certificate,K_relation S,mul_zero]

theorem tau_bilinear_im{s:ℝ}(S:0<s)(u w z:ℝ):
    r s (K s) u w z*(vv s*itt u w-ixx s (K s) u w z)+
    i s (K s) u w z*(vv s*rtt (K s) u w z-rxx s (K s) u w z)-
    2*vv s*rt (K s) u w z*it u w+2*rx s (K s) u w z*ix s (K s) u w z=
      -s^2*r s (K s) u w z*i s (K s) u w z:=by
  have J:=im_certificate s (K s) u w z
  rw [K_relation S,mul_zero] at J
  linarith

#print axioms tau_bilinear_re
#print axioms tau_bilinear_im
end AdS5CFT4.Localization.WilsonBoundarySG
