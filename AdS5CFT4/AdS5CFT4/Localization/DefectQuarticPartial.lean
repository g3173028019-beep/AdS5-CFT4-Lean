import AdS5CFT4.Localization.DefectQuarticTopRaw
/-! # Exact fracSum fractions of the actual topology-projected contact
Use w=z²>0. All coefficients are real rational functions of w.
This is checked by polynomial multiplication of the original
rational integrand; no symbolic integration oracle is an assumption.
The odd first-power terms are kept as an opposite-shift pair,
because neither is integrable individually.
-/
open Real
noncomputable section
namespace AdS5CFT4.Localization.DefectQuarticPartial
open DefectQuarticTopRaw

def a0(w:ℝ):ℝ:=w*(16*w^2+9)/(2*(4*w+1)^3)
def b0(w:ℝ):ℝ:= -2*w^2*(2*w+3)/(4*w+1)^2
def a1(w:ℝ):ℝ:=-w*(80*w^5+312*w^4+645*w^3+368*w^2+54*w-9)/(8*(w+1)^3*(4*w+1)^3)
def b1(w:ℝ):ℝ:=-3*w*(16*w^5+72*w^4+177*w^3+94*w^2-9)/(8*(w+1)^3*(4*w+1)^3)
def a2(w:ℝ):ℝ:=w^2*(20*w^3+55*w^2+11*w-6)/(4*(w+1)^2*(4*w+1)^2)
def b2(w:ℝ):ℝ:=-3*w^2*(w+4)*(2*w+1)/(2*(w+1)^2*(4*w+1)^2)
def fracSum(w x:ℝ):ℝ:=
  a0 w*(1/M w x)+b0 w*(1/(M w x)^2)+a1 w*(1/A w x+1/rightDen w x)+
  b1 w*((x+1)/A w x-(x-1)/rightDen w x)+a2 w*(1/(A w x)^2+1/(rightDen w x)^2)+
  b2 w*((x+1)/(A w x)^2-(x-1)/(rightDen w x)^2)

def numerator(w x:ℝ):ℝ:=w*(-3*w^3+3*w^2*x^2-14*w^2+15*w*x^4-24*w*x^2-3*w+9*x^6-18*x^4+9*x^2)/2

theorem original_numerator {w:ℝ}(W:0<w)(x:ℝ):
    rational w x=numerator w x/((A w x)^2*(M w x)^2*(rightDen w x)^2):=by
  have H:=denominators W x
  unfold rational base numerator
  field_simp [H.1.ne',H.2.1.ne',H.2.2.ne']
  unfold A M rightDen
  ring

set_option maxHeartbeats 700000 in
theorem partial_fraction {w:ℝ}(W:0<w)(x:ℝ):rational w x=fracSum w x:=by
  have H:=denominators W x
  have P:0<4*w+1:=by positivity
  have Q:0<w+1:=by positivity
  rw [original_numerator W]
  unfold numerator fracSum a0 b0 a1 b1 a2 b2
  field_simp [H.1.ne',H.2.1.ne',H.2.2.ne',P.ne',Q.ne']
  unfold A M rightDen
  ring

def radial(z:ℝ):ℝ:=
  -7*z/(4*z^2+1)^2+10*z/(4*z^2+1)^3+z/(4*(z^2+1)^2)-z/(z^2+1)^3

theorem radial_fraction {z:ℝ}(Z:0<z):
    (a0 (z^2)+2*a1 (z^2))/z+(b0 (z^2)+2*a2 (z^2))/(2*z^3)=radial z:=by
  have P:0<4*z^2+1:=by positivity
  have Q:0<z^2+1:=by positivity
  unfold a0 a1 a2 b0 radial
  field_simp [Z.ne',P.ne',Q.ne'] <;>ring

#print axioms original_numerator
#print axioms partial_fraction
#print axioms radial_fraction
end AdS5CFT4.Localization.DefectQuarticPartial
