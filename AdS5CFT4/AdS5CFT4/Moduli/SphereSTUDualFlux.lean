import AdS5CFT4.Moduli.SphereSTUDualProbe
/-! Relevant polar RR pullback of the actual IIB STU G₅ ansatz
(hep-th/9903214 eq.2.8). Orientation dt∧dr∧Ω₃. Its external
component and d(μ₁²)∧dφ₁∧Ω₃ component determine the two C₄
coefficients. Pullback of *G₅ to the t,r,μ₁,φ₁,S³ sheet vanishes
by internal rank (at most two independent vertical tangents;
*G₅ has 3,4 or 5 internal indices). Gauge choices: time primitive
zero at the horizon on the selected pole, angular primitive
zero at μ₁²=0 where that circle shrinks. -/
noncomputable section
namespace AdS5CFT4.Moduli.SphereSTUDualProbe
open Real SphereSTUOne
open scoped BigOperators

def extVolume(q r:ℝ):ℝ:=R q r^2*r^3
def gFiveExternal(L q r:ℝ):ℝ:=
  (2/L)*((∑i:Fin 3,(X q r i)^2*muSq i)-delta q r*(∑i:Fin 3,X q r i))*extVolume q r
theorem original_G5_external(L q r:ℝ):gFiveExternal L q r= -4*r^3/L:=by
  unfold gFiveExternal extVolume
  rw [delta_pole]
  simp [X,muSq,Fin.sum_univ_three]
  field_simp [(R_pos q r).ne'] <;>ring

/-- *F evaluated on the three round-sphere tangents: F_tr is
−A', and F^tr is minus the oriented radial F^rt. -/
def weightedStar(L q h r:ℝ):ℝ:=
  -extVolume q r*(X q r 0)⁻¹^2*raisedRT L q h r
theorem measured_weightedStar{q r:ℝ}(qp:0≤q)(rp:0<r)(L h:ℝ):
    weightedStar L q h r=2*aAt L q h:=by
  have E:=actual_flux qp rp L h
  unfold weightedStar extVolume electricFlux at *
  linear_combination -E

def gFiveAngular(L q h r:ℝ):ℝ:=L^2/2*weightedStar L q h r
theorem original_G5_angular{q r:ℝ}(qp:0≤q)(rp:0<r)(L h:ℝ):
    gFiveAngular L q h r=L^2*aAt L q h:=by
  rw [gFiveAngular,measured_weightedStar qp rp];ring

/-- Explicit elementary rank check for the dual part: any 3×3
Gram of internal tangent projections in only two independent
directions has zero determinant. This also makes every ≥3
internal wedge evaluation vanish on the selected sheet. -/
theorem vertical_three_rank_zero(A:Matrix (Fin 3) (Fin 2) ℝ)(B:Matrix (Fin 2) (Fin 3) ℝ):
    (A*B).det=0:=by
  rw [Matrix.det_fin_three]
  simp [Matrix.mul_apply,Fin.sum_univ_two]
  ring

def Ct(L h r:ℝ):ℝ:=(r^4-h^4)/L
def Cphi(L q h s:ℝ):ℝ:=L^2*aAt L q h*s
theorem measured_Ct(L q h r:ℝ):
    HasDerivAt (Ct L h) (-gFiveExternal L q r) r:=by
  rw [original_G5_external]
  apply (((hasDerivAt_pow 4 r).sub_const (h^4)).div_const L).congr_deriv
  norm_num;ring
theorem measured_Cphi{q r:ℝ}(qp:0≤q)(rp:0<r)(L h s:ℝ):
    HasDerivAt (Cphi L q h) (gFiveAngular L q h r) s:=by
  rw [original_G5_angular qp rp]
  change HasDerivAt (fun z=>L^2*aAt L q h*z) _ s
  simpa using (hasDerivAt_id' s).const_mul (L^2*aAt L q h)
theorem regular_time_gauge(L h:ℝ):Ct L h h=0:=by unfold Ct;ring
theorem regular_angle_gauge(L q h:ℝ):Cphi L q h 0=0:=by unfold Cphi;ring

/-- Actual selected orbit pullback of C₄ on external S³ volume. -/
def WZ(L q h r ω:ℝ):ℝ:=Ct L h r+Cphi L q h 1*ω
theorem actual_WZ(L q h r ω:ℝ):
    WZ L q h r ω=(r^4-h^4)/L+L^2*aAt L q h*ω:=by
  simp [WZ,Ct,Cphi]

#print axioms original_G5_external
#print axioms original_G5_angular
#print axioms vertical_three_rank_zero
#print axioms measured_Ct
#print axioms measured_Cphi
end AdS5CFT4.Moduli.SphereSTUDualProbe
