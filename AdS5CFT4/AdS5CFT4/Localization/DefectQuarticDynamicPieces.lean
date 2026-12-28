import AdS5CFT4.Localization.DefectQuarticDynamicZ
/-! # Literal piecewise rational horizontal integral
After z integration the three absolute distances are elementary
affine functions on four intervals. The exact partial fractions
in x use positive lengths, so no pole is inside the relevant
interval. The three first-order tail coefficients sum to zero;
the paired logarithmic tail must be integrated as a whole.
-/
open Real Set
noncomputable section
namespace AdS5CFT4.Localization.DefectQuarticDynamicPieces
open DefectQuarticDynamicZ DefectQuarticZClosed

def a1(t:ℝ):ℝ:=(t^2-2*t+2)/(2*(1-t)^2)
def a2(t:ℝ):ℝ:=t^2*(t-2)/(4*(1-t)^2)
def a3(t:ℝ):ℝ:= -t^2/(2*(1-t))
def v1(t:ℝ):ℝ:=(4*t^2-5*t+2)/(2*t^3*(1-t)^2)
def v2(t:ℝ):ℝ:=(t^2-4*t+2)/(4*t^3*(1-t)^2)
def v3(t:ℝ):ℝ:=1/(2*t^2)
def w1(t:ℝ):ℝ:= -(1-t)*(t^2+t+2)/(2*t^3)
def w2(t:ℝ):ℝ:=(1-t)^2*(t^2-2)/(4*t^3)
def w3(t:ℝ):ℝ:=(1-t)^2/(2*t^2)
def kL(t:ℝ):ℝ:=(t^2-2)/(4*t^3)
def kR(t:ℝ):ℝ:=(t-2)/(4*(1-t)^2)
def R(c d e s:ℝ):ℝ:=c/s+d/s^2+e/s^3
def left(t x:ℝ):ℝ:=R (a1 t) (-a2 t) (a3 t) (t-2*x)+
  R (-v1 t) (v2 t) (-v3 t) (1-2*x)+R (-w1 t) (w2 t) (-w3 t) (t+1-2*x)
def midL(t x:ℝ):ℝ:=R (-w1 t) (w2 t) (-w3 t) (t+1-2*x)+kL t
def midR(t x:ℝ):ℝ:=R (a1 t) (a2 t) (a3 t) (2*x-t)+kR t
def right(t x:ℝ):ℝ:=R (a1 t) (a2 t) (a3 t) (2*x-t)+
  R (-v1 t) (-v2 t) (-v3 t) (2*x-1)+R (-w1 t) (-w2 t) (-w3 t) (2*x-t-1)
def radialAbs(t x:ℝ):ℝ:=radial t |x| |x-t| |x-1|
theorem cancellation{t:ℝ}(T0:0<t)(T1:t<1):a1 t-v1 t-w1 t=0:=by
  unfold a1 v1 w1;field_simp [T0.ne',(sub_pos.mpr T1).ne'];ring

set_option maxHeartbeats 1500000 in
theorem eq_left{t x:ℝ}(T0:0<t)(T1:t<1)(X:x≤0):radialAbs t x=left t x:=by
  have A:0<t-2*x:=by linarith
  have B:0<1-2*x:=by linarith
  have C:0<t+1-2*x:=by linarith
  unfold radialAbs
  rw [abs_of_nonpos X,abs_of_nonpos (by linarith: x-t≤0),abs_of_nonpos (by linarith:x-1≤0)]
  unfold radial v111 v211 v212 v222 left R a1 a2 a3 v1 v2 v3 w1 w2 w3
  simp only [show -x+-(x-t)=t-2*x by ring,show -(x-t)+ -x=t-2*x by ring,
    show -x+-(x-1)=1-2*x by ring,show -(x-1)+ -x=1-2*x by ring,
    show -(x-t)+-(x-1)=t+1-2*x by ring,show -(x-1)+-(x-t)=t+1-2*x by ring]
  field_simp [T0.ne',(sub_pos.mpr T1).ne',A.ne',B.ne',C.ne'] <;>ring

set_option maxHeartbeats 1500000 in
theorem eq_midL{t x:ℝ}(T0:0<t)(T1:t<1)(X0:0≤x)(X1:x≤t):
    radialAbs t x=midL t x:=by
  have C:0<t+1-2*x:=by linarith
  unfold radialAbs
  rw [abs_of_nonneg X0,abs_of_nonpos (by linarith:x-t≤0),abs_of_nonpos (by linarith:x-1≤0)]
  unfold radial v111 v211 v212 v222 midL R w1 w2 w3 kL
  simp only [show x+-(x-t)=t by ring,show -(x-t)+x=t by ring,
    show x+-(x-1)=1 by ring,show -(x-1)+x=1 by ring,
    show -(x-t)+-(x-1)=t+1-2*x by ring,show -(x-1)+-(x-t)=t+1-2*x by ring]
  field_simp [T0.ne',C.ne'] <;>ring

set_option maxHeartbeats 1500000 in
theorem eq_midR{t x:ℝ}(T0:0<t)(T1:t<1)(X0:t≤x)(X1:x≤1):
    radialAbs t x=midR t x:=by
  have A:0<2*x-t:=by linarith
  unfold radialAbs
  rw [abs_of_nonneg (T0.le.trans X0),abs_of_nonneg (sub_nonneg.mpr X0),abs_of_nonpos (sub_nonpos.mpr X1)]
  unfold radial v111 v211 v212 v222 midR R a1 a2 a3 kR
  simp only [show x+(x-t)=2*x-t by ring,show (x-t)+x=2*x-t by ring,
    show x+-(x-1)=1 by ring,show -(x-1)+x=1 by ring,
    show (x-t)+-(x-1)=1-t by ring,show -(x-1)+(x-t)=1-t by ring]
  field_simp [(sub_pos.mpr T1).ne',A.ne'] <;>ring

set_option maxHeartbeats 1500000 in
theorem eq_right{t x:ℝ}(T0:0<t)(T1:t<1)(X:1≤x):
    radialAbs t x=right t x:=by
  have A:0<2*x-t:=by linarith
  have B:0<2*x-1:=by linarith
  have C:0<2*x-t-1:=by linarith
  unfold radialAbs
  rw [abs_of_nonneg (by linarith:0≤x),abs_of_nonneg (by linarith:0≤x-t),abs_of_nonneg (sub_nonneg.mpr X)]
  unfold radial v111 v211 v212 v222 right R a1 a2 a3 v1 v2 v3 w1 w2 w3
  simp only [show x+(x-t)=2*x-t by ring,show (x-t)+x=2*x-t by ring,
    show x+(x-1)=2*x-1 by ring,show (x-1)+x=2*x-1 by ring,
    show (x-t)+(x-1)=2*x-t-1 by ring,show (x-1)+(x-t)=2*x-t-1 by ring]
  field_simp [T0.ne',(sub_pos.mpr T1).ne',A.ne',B.ne',C.ne'] <;>ring

#print axioms cancellation
#print axioms eq_left
#print axioms eq_midL
#print axioms eq_midR
#print axioms eq_right
end AdS5CFT4.Localization.DefectQuarticDynamicPieces
