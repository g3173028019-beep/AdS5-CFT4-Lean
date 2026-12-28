import AdS5CFT4.Gauge.R4CurrentLowRows
/-! Selected lightlike limit of the two actual higher-derivative
coupled equations (3.72),(3.73) of arXiv:1804.01912. s=ωhat²=qhat².
Write the O(γ) jets at fixed T, hence the frequency-rescaling
term 265/8 s*u/d²*A0 in both equations. All other coefficients
here are the exact q=w specialization of the two displayed rows.
Real coefficients separately act on real and imaginary parts.
The inner scale ε=ωhat^(-2/3), u=ε*x, is a singular perturbation;
convergence of actual global solutions is NOT assumed or proved. -/
noncomputable section
namespace AdS5CFT4.Gauge.R4Current
open Real Filter Set
open scoped Topology

def T72(u:ℝ):ℝ:= -3900+73507*u^2-145342*u^4+75735*u^6+15*(520-1061*u^2+435*u^4)
def T73(u:ℝ):ℝ:= -3900+116931*u^2-260414*u^4+147383*u^6+3*(2600-10969*u^2+7839*u^4)
def P72(s u:ℝ):ℝ:=3900-23846*u^2-23040*s*u^3+675*u^4
def P73(s u:ℝ):ℝ:=3900-36702*u^2-32480*s*u^3+20895*u^4
def principal(s u A B D:ℝ):ℝ:=D+2*u/d u*B+s*u/(d u)^2*A
def waveSrc(s u A B:ℝ)(T:ℝ→ℝ)(R:ℝ→ℝ→ℝ):ℝ:=
  ((265/8)*(s*u/(d u)^2)+u*(-9216*s^2*u^3*d u+s*T u)/(48*(d u)^2))*A-
     u*R s u*B/24
def exact72(s u A0 B0 A1 B1 D1 C:ℝ):ℝ:=
  principal s u A1 B1 D1+waveSrc s u A0 B0 T72 P72-4*C/(u^2*d u)
def exact73(s u A0 B0 A1 B1 D1 C CD CDD:ℝ):ℝ:=
  principal s u A1 B1 D1+waveSrc s u A0 B0 T73 P73+
  (2*d u+s*u^3)*C/(u^2*d u^2)+2*u/d u*CD+CDD

def SP72(e x:ℝ):ℝ:=3900-23846*(e*x)^2-23040*x^3+675*(e*x)^4
def SP73(e x:ℝ):ℝ:=3900-36702*(e*x)^2-32480*x^3+20895*(e*x)^4
def scaledPrincipal(e x A B D:ℝ):ℝ:=
  D+2*e^2*x/d (e*x)*B+x/(d (e*x))^2*A
def scaledSrc(e x A B:ℝ)(T:ℝ→ℝ)(R:ℝ→ℝ→ℝ):ℝ:=
  ((265/8)*(x/(d (e*x))^2)-192*x^4/d (e*x)+x*T (e*x)/(48*(d (e*x))^2))*A-
      e^2*x*R e x*B/24
def scaled72(e x A0 B0 A1 B1 D1 C:ℝ):ℝ:=
  scaledPrincipal e x A1 B1 D1+scaledSrc e x A0 B0 T72 SP72-4*C/(x^2*d (e*x))
def scaled73(e x A0 B0 A1 B1 D1 C CD CDD:ℝ):ℝ:=
  scaledPrincipal e x A1 B1 D1+scaledSrc e x A0 B0 T73 SP73+
    (2*d (e*x)+x^3)*C/(x^2*d (e*x)^2)+2*e^2*x/d (e*x)*CD+CDD

theorem true_scaled_rows {e x:ℝ}(he:e≠0)(hx:x≠0)(hd:d (e*x)≠0)
    (A0 B0 A1 B1 D1 C CD CDD:ℝ):
    e^2*exact72 (1/e^3) (e*x) A0 (B0/e) A1 (B1/e) (D1/e^2) C=
       scaled72 e x A0 B0 A1 B1 D1 C ∧
    e^2*exact73 (1/e^3) (e*x) A0 (B0/e) A1 (B1/e) (D1/e^2) C (CD/e) (CDD/e^2)=
       scaled73 e x A0 B0 A1 B1 D1 C CD CDD:=by
  constructor
  · unfold exact72 scaled72 principal scaledPrincipal waveSrc scaledSrc P72 SP72
    field_simp [he,hx,hd] <;>ring
  · unfold exact73 scaled73 principal scaledPrincipal waveSrc scaledSrc P73 SP73
    field_simp [he,hx,hd] <;>ring

def forcing(x:ℝ):ℝ:=915*x/8+192*x^4
def leading72(x A0 A1 D1 C:ℝ):ℝ:=D1+x*A1+forcing x*A0+4*C/x^2
def leadingRR(x C CDD:ℝ):ℝ:=CDD+(x-6/x^2)*C
theorem actual_inner_coefficients {x:ℝ}(hx:x≠0)(A0 B0 A1 B1 D1 C CD CDD:ℝ):
    scaled72 0 x A0 B0 A1 B1 D1 C=leading72 x A0 A1 D1 C ∧
    scaled73 0 x A0 B0 A1 B1 D1 C CD CDD-
      scaled72 0 x A0 B0 A1 B1 D1 C=leadingRR x C CDD:=by
  unfold scaled72 scaled73 scaledPrincipal scaledSrc leading72 leadingRR forcing
  constructor <;>norm_num [d,T72,T73] <;>field_simp [hx] <;>ring

/-- At the endpoint all remaining denominators are nonsingular
for fixed positive x. The exact rescaled formulas consequently
have a continuous pointwise interpretation there; the full
coefficient-limit packaging and global radial limit are not checked
here. -/
theorem actual_endpoint_regular {x:ℝ}(hx:0<x):
    d (0*x)≠0 ∧ x^2*d (0*x)^2≠0 :=by
  norm_num [d,hx.ne']
#print axioms true_scaled_rows
#print axioms actual_inner_coefficients
#print axioms actual_endpoint_regular
end AdS5CFT4.Gauge.R4Current
