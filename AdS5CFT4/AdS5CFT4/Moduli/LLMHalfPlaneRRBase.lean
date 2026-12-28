import AdS5CFT4.Moduli.LLMHalfPlaneMetric
/-! Local LLM RR five-form ingredients on the actual half-plane
solution. Use standard LLM two-form ansatz
F=d(B_t(dt+V))+dBhat, dBhat=−y³/4 *_flat d((z+1/2)/y²)
and analogous tilded z−1/2 form. The physical RR normalization
4/g_s is the same as the independently matched D3 flux. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.HalfPlane
open Real Filter Set
open scoped Topology

def U(x y:ℝ):ℝ:=distance x y+x
def W(x y:ℝ):ℝ:=distance x y-x
theorem distance_strict {y:ℝ}(yp:0<y)(x:ℝ):|x|<distance x y:=by
  apply (sq_lt_sq₀ (abs_nonneg _) (distance_pos yp x).le).1
  rw [sq_abs,distance_sq]
  nlinarith [sq_pos_of_pos yp]
theorem U_pos {y:ℝ}(yp:0<y)(x:ℝ):0<U x y:=by unfold U;linarith [neg_le_abs x,distance_strict yp x]
theorem W_pos {y:ℝ}(yp:0<y)(x:ℝ):0<W x y:=by unfold W;linarith [le_abs_self x,distance_strict yp x]
theorem UW(x y:ℝ):U x y*W x y=y^2:=by
  unfold U W
  nlinarith only [distance_sq x y]

def actualZ(x y:ℝ):ℝ:=zfield black ⟨0,x⟩ y
def actualV(x y:ℝ):ℝ:=fieldX black ⟨0,x⟩ y
def plusBt(x y:ℝ):ℝ:=-(y^2/4)*((1+2*actualZ x y)/(1-2*actualZ x y))
def minusBt(x y:ℝ):ℝ:=-(y^2/4)*((1-2*actualZ x y)/(1+2*actualZ x y))
def plusSource(x y:ℝ):ℝ:=(actualZ x y+1/2)/y^2
def minusSource(x y:ℝ):ℝ:=(actualZ x y-1/2)/y^2
def plusGauge(x y:ℝ):ℝ:=plusBt x y*actualV x y
def minusGauge(x y:ℝ):ℝ:=minusBt x y*actualV x y

theorem actual_plus_Bt {y:ℝ}(yp:0<y)(x:ℝ):plusBt x y= -(U x y)^2/4:=by
  have d:=distance_pos yp x
  have v:=W_pos yp x
  unfold plusBt actualZ
  rw [actual_halfplane_z _ yp]
  change -(y^2/4)*((1+2*(x/(2*distance x y)))/(1-2*(x/(2*distance x y))))=_
  have E:1+2*(x/(2*distance x y))=U x y/distance x y:=by unfold U;field_simp [d.ne'] <;>ring
  have F:1-2*(x/(2*distance x y))=W x y/distance x y:=by unfold W;field_simp [d.ne'] <;>ring
  rw [E,F,←UW x y]
  field_simp [d.ne',v.ne'] <;>ring
theorem actual_minus_Bt {y:ℝ}(yp:0<y)(x:ℝ):minusBt x y= -(W x y)^2/4:=by
  have d:=distance_pos yp x
  have u:=U_pos yp x
  unfold minusBt actualZ
  rw [actual_halfplane_z _ yp]
  change -(y^2/4)*((1-2*(x/(2*distance x y)))/(1+2*(x/(2*distance x y))))=_
  have E:1+2*(x/(2*distance x y))=U x y/distance x y:=by unfold U;field_simp [d.ne'] <;>ring
  have F:1-2*(x/(2*distance x y))=W x y/distance x y:=by unfold W;field_simp [d.ne'] <;>ring
  rw [E,F,←UW x y]
  field_simp [d.ne',u.ne'] <;>ring

theorem actual_sources {y:ℝ}(yp:0<y)(x:ℝ):
    plusSource x y=1/(2*distance x y*W x y) ∧
    minusSource x y= -1/(2*distance x y*U x y):=by
  have d:=distance_pos yp x
  have u:=U_pos yp x
  have v:=W_pos yp x
  unfold plusSource minusSource actualZ
  rw [actual_halfplane_z _ yp]
  change (x/(2*distance x y)+1/2)/y^2=_ ∧ (x/(2*distance x y)-1/2)/y^2=_
  rw [←UW x y]
  constructor <;> unfold U W <;>
    field_simp [d.ne',show distance x y+x≠0 from u.ne',show distance x y-x≠0 from v.ne'] <;>ring

theorem actual_gauges {y:ℝ}(yp:0<y)(x:ℝ):
    plusGauge x y=(U x y)^2/(8*distance x y) ∧
    minusGauge x y=(W x y)^2/(8*distance x y):=by
  unfold plusGauge minusGauge actualV
  rw [actual_plus_Bt yp,actual_minus_Bt yp,actual_halfplane_X _ yp]
  constructor <;> change _=_ <;>ring

def directionD(x y a b:ℝ):ℝ:=(x*a+y*b)/distance x y
theorem distance_direction {x y:ℝ}(yp:0<y)(a b:ℝ):
    HasDerivAt (fun t=>distance (x+t*a) (y+t*b)) (directionD x y a b) 0:=by
  have X:HasDerivAt (fun t:ℝ=>x+t*a) a 0:=by simpa using ((hasDerivAt_id' (0:ℝ)).mul_const a).const_add x
  have Y:HasDerivAt (fun t:ℝ=>y+t*b) b 0:=by simpa using ((hasDerivAt_id' (0:ℝ)).mul_const b).const_add y
  have D:= (X.pow 2).fun_add (Y.pow 2)
  have nz: (x+0*a)^2+(y+0*b)^2≠0:=by simpa using (show 0<x^2+y^2 by positivity).ne'
  apply (D.sqrt nz).congr_deriv
  unfold directionD
  simp [distance, Pi.pow_apply, Nat.reduceSub]
  ring

#print axioms actual_plus_Bt
#print axioms actual_minus_Bt
#print axioms actual_sources
#print axioms actual_gauges
#print axioms distance_direction
end AdS5CFT4.Moduli.LLM.HalfPlane
