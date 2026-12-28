import AdS5CFT4.Protected.D3Induced
import AdS5CFT4.Protected.KKScalarMixing
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! Variation of the spherical probe density with unit background radius on the interior chart. See arXiv:1103.4079. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantHHL
open Real Matrix Finset
/-- Hessian coefficient uses the trace-free Hessian of a light scalar
obeying the checked KG mass Δ(Δ−4), in five AdS dimensions. -/
def timeResponse (L K D:ℝ):ℝ:=-(6*L/5)*K+4/(L+1)*(D-KK.light L*K/5)
theorem tracefree (L K D:ℝ)(h:0<L):timeResponse L K D=
 4/(L+1)*D-2*L*(L-1)/(L+1)*K:=by
 unfold timeResponse KK.light;field_simp <;> ring
/- Related conventions in arXiv:2103.16580. -/
theorem trace_coefficient_check (L K D:ℝ):
 -(5*L/6)*K+4/(L+1)*(D-KK.light L*K/5)-timeResponse L K D=11*L*K/30:=by
 unfold timeResponse;ring
def dt (L s K D Y:ℝ):ℝ:=(timeResponse L K D-2*L*s^2*K)*Y
def ds (L K Y:ℝ):ℝ:=2*L*K*Y
def pulled (s c a b L K D Y ε:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=
 diagonal ![1-s^2+ε*dt L s K D Y,c^2*(1+ε*ds L K Y),
 c^2*(1+ε*ds L K Y)*a^2,c^2*(1+ε*ds L K Y)*b^2]
lemma det_read(s c a b L K D Y ε:ℝ):(pulled s c a b L K D Y ε).det=
 (1-s^2+ε*dt L s K D Y)*(c^2*(1+ε*ds L K Y))^3*a^2*b^2:=by
 unfold pulled;rw [det_diagonal,Fin.prod_univ_four];simp;ring
def dbiRate (L s K D:ℝ):ℝ:=4/(L+1)*D+(6*L-8*L*s^2-2*L*(L-1)/(L+1))*K
theorem original_dbi {s c a b L K D Y:ℝ}(hL:0<L)(hc:0<c)(ha:0<a)(hb:0<b)(h:s^2+c^2=1):
 HasDerivAt (fun ε=>sqrt ((pulled s c a b L K D Y ε).det)) (c^2*a*b/2*(dbiRate L s K D)*Y) 0:=by
 simp_rw [det_read]
 let t:=dt L s K D Y;let d:=ds L K Y
 have h₁:HasDerivAt (fun e:ℝ=>1-s^2+e*t) t 0:=by convert ((hasDerivAt_id' 0).mul_const t).const_add (1-s^2) using 1 <;> simp
 have h₂:HasDerivAt (fun e:ℝ=>c^2*(1+e*d)) (c^2*d) 0:=by
   convert (((hasDerivAt_id' 0).mul_const d).const_add 1).const_mul (c^2) using 1 <;> simp
 have A:=((h₁.mul (h₂.pow 3)).mul_const (a^2)).mul_const (b^2)
 have e:1-s^2=c^2:=by linarith
 have base:(1-s^2+0*t)*(c^2*(1+0*d))^3*a^2*b^2=(c^4*a*b)^2:=by rw [e];ring
 have B:=A.sqrt (by change (1-s^2+0*t)*(c^2*(1+0*d))^3*a^2*b^2≠0;rw [base];positivity)
 convert B using 1
 change _=(t*(c^2*(1+0*d))^3+(1-s^2+0*t)*(3*(c^2*(1+0*d))^2*(c^2*d)))*a^2*b^2/(2*sqrt ((1-s^2+0*t)*(c^2*(1+0*d))^3*a^2*b^2))
 rw [base,Real.sqrt_sq (by positivity)]
 dsimp [t,d,dt,ds,dbiRate];rw [tracefree _ _ _ hL,e]
 rw [show s^2=1-c^2 by linarith]
 field_simp [hc.ne',ha.ne',hb.ne',(by linarith: L+1≠0)] <;> ring
def sphereMetric (s c a b:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=
 diagonal ![1,s^2,c^2,c^2*a^2,c^2*b^2]
lemma sphereVolume {s c a b:ℝ}(hs:0≤s)(hc:0≤c)(ha:0≤a)(hb:0≤b):
 sqrt (sphereMetric s c a b).det=s*c^3*a*b:=by
 unfold sphereMetric;rw [det_diagonal,Fin.prod_univ_succ,Fin.prod_univ_four]
 simp;rw [←Real.sqrt_sq (show 0≤s*c^3*a*b by positivity)];congr 1;ring
/-- Oriented φχ₁χ₂χ₃ slot of 4s_KK ε_{φχ₁χ₂χ₃θ}∇^θY from the
RR fluctuation. The brane's unit angular speed pulls this slot back. -/
def fourForm (s c a b K dY:ℝ):ℝ:=4*sqrt (sphereMetric s c a b).det*K*dY
theorem original_wz {s c a b:ℝ}(hs:0≤s)(hc:0≤c)(ha:0≤a)(hb:0≤b)(K dY:ℝ):
 fourForm s c a b K dY=c^2*a*b/2*(8*c*s*K*dY):=by rw [fourForm,sphereVolume hs hc ha hb];ring
end AdS5CFT4.Protected.GiantHHL
#print axioms AdS5CFT4.Protected.GiantHHL.original_dbi
#print axioms AdS5CFT4.Protected.GiantHHL.original_wz
