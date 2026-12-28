import AdS5CFT4.Localization.SusyRenyiBolt
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
/-! Selected type-IIB uplift, Crossley–Dyer–Sonner 1409.0542
§3.5, Eqs (3.7–9),(3.33–44). The half-charged branch of the
previous actual STU solution is the SU(2)×U(1) truncation.
At the internal pole ξ=π/2, the S³ fiber shrinks and its
connection drops out; constant dilaton and the string-frame
uplift are physical inputs. Unlike the five-dimensional
Einstein-frame pullback, the true ten-dimensional string
worldsheet volume in (t,r) has unit density. -/
noncomputable section
open Real Matrix
namespace AdS5CFT4.Localization.SusyRenyiWilson
open SusyRenyiHyperbolic SusyRenyiBolt
def w : Weights:=⟨1/2,1/2,0,by norm_num,by norm_num,by norm_num,by norm_num⟩
def v(q:ℝ):ℝ:=(q+1)/(2*q)
def chargeParam(L q:ℝ):ℝ:=L^2*v q*(1-v q)
def H(L q r:ℝ):ℝ:=1+chargeParam L q/r^2
theorem v_pos{q:ℝ}(Q:0<q):0<v q:=by unfold v;positivity
theorem x_a{q:ℝ}(Q:0<q):x q w.a=v q:=by unfold x w v;field_simp [Q.ne'];ring
theorem x_b{q:ℝ}(Q:0<q):x q w.b=v q:=x_a Q
theorem x_c(q:ℝ):x q w.c=1:=by simp [x,w]
theorem horizon(L:ℝ){q:ℝ}(Q:0<q):rh L w q=L*v q:=by
  unfold rh X;rw [x_a Q,x_b Q,x_c,mul_one,←pow_two,sqrt_sq (v_pos Q).le]
theorem charge_a(L:ℝ){q:ℝ}(Q:0<q):charge L w q w.a=chargeParam L q:=by
  rw [charge,kap,x_a Q,horizon L Q]
  unfold chargeParam
  field_simp [(v_pos Q).ne']
  <;> ring
theorem charge_b(L:ℝ){q:ℝ}(Q:0<q):charge L w q w.b=chargeParam L q:=charge_a L Q
theorem charge_c(L q:ℝ):charge L w q w.c=0:=by simp [charge,kap,x_c]
theorem harm_a(L:ℝ){q:ℝ}(Q:0<q)(r:ℝ):harm L w q w.a r=H L q r:=by
  rw [harm,charge_a L Q];rfl
theorem harm_b(L:ℝ){q:ℝ}(Q:0<q)(r:ℝ):harm L w q w.b r=H L q r:=by
  rw [harm,charge_b L Q];rfl
theorem harm_c(L q r:ℝ):harm L w q w.c r=1:=by simp [harm,charge_c]
theorem actual_P(L:ℝ){q:ℝ}(Q:0<q)(r:ℝ):P L w q r=(H L q r)^2:=by
  rw [P,harm_a L Q,harm_b L Q,harm_c,mul_one,pow_two]
theorem H_pos{L q r:ℝ}(L0:0<L)(Q:0<q)(R:rh L w q≤r):0<H L q r:=by
  rw [←harm_a L Q]
  exact harm_pos L0 Q (ax Q w) w R

/-- r-dependent internal scalar X_s = H^(-1/3); identify it
directly with the already checked charged 5d metric scalar. -/
def A(L q r:ℝ):ℝ:=sqrt (h L w q r)
def Xs(L q r:ℝ):ℝ:=1/A L q r
def Delta(L q r xi:ℝ):ℝ:=(Xs L q r) ^ (-2:ℤ) * sin xi^2+Xs L q r*cos xi^2
theorem A_pos(L q r:ℝ):0<A L q r:=sqrt_pos.mpr (h_pos L w q r)
theorem A_sq(L q r:ℝ):(A L q r)^2=h L w q r:=sq_sqrt (h_pos L w q r).le
theorem A_cube{L q r:ℝ}(L0:0<L)(Q:0<q)(R:rh L w q≤r):(A L q r)^3=H L q r:=by
  have S:=h_cube L0 Q w R
  rw [actual_P L Q] at S
  have E:((A L q r)^3)^2=(H L q r)^2:=by
    rw [show ((A L q r)^3)^2=((A L q r)^2)^3 by ring,A_sq,S]
  have B:=A_pos L q r
  have D:=H_pos L0 Q R
  exact (pow_left_inj₀ (show 0≤(A L q r)^3 by positivity) D.le (by norm_num : (2:ℕ)≠0)).mp E
theorem pole_warp(L q r:ℝ):sqrt (Delta L q r (π/2))=A L q r:=by
  have E:A L q r≠0:=(A_pos L q r).ne'
  unfold Delta Xs
  rw [sin_pi_div_two,cos_pi_div_two]
  simp [_root_.zpow_neg,inv_pow,sqrt_sq (A_pos L q r).le]
/-- Actual pulled coordinate metric; internal/H³ directions
fixed, collapsed S³ fiber contributes zero at ξ=π/2. -/
def metric5(L q r:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  !![f L w q r/(h L w q r)^2,0;0,h L w q r/f L w q r]
def metric10(L q r xi:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  sqrt (Delta L q r xi) • metric5 L q r
def density5(L q r:ℝ):ℝ:=sqrt (metric5 L q r).det
def density10(L q r:ℝ):ℝ:=sqrt (metric10 L q r (π/2)).det
theorem det5{L q r:ℝ}(L0:0<L)(Q:0<q)(R:rh L w q<r):
    (metric5 L q r).det=1/(h L w q r):=by
  simp [metric5,det_fin_two]
  field_simp [(actual_exterior L0 Q w R).ne',(h_pos L w q r).ne']
theorem det10{L q r:ℝ}(L0:0<L)(Q:0<q)(R:rh L w q<r):
    (metric10 L q r (π/2)).det=1:=by
  rw [metric10,pole_warp,Matrix.det_smul,det5 L0 Q R,Fintype.card_fin,A_sq]
  field_simp [(h_pos L w q r).ne']
theorem actual_5{L q r:ℝ}(L0:0<L)(Q:0<q)(R:rh L w q<r):density5 L q r=1/A L q r:=by
  unfold density5 A
  rw [det5 L0 Q R,sqrt_div (by norm_num : (0:ℝ)≤1),sqrt_one]
theorem actual_10{L q r:ℝ}(L0:0<L)(Q:0<q)(R:rh L w q<r):density10 L q r=1:=by
  unfold density10
  rw [det10 L0 Q R,sqrt_one]
#print axioms A_cube
#print axioms actual_5
#print axioms actual_10
end AdS5CFT4.Localization.SusyRenyiWilson
