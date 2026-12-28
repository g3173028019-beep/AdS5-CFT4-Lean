import AdS5CFT4.Moduli.LLMHalfPlaneFields
import AdS5CFT4.Moduli.LLMCircularGeometry
import AdS5CFT4.Perturbative.PenroseMetric
/-! Actual half-plane LLM metric and independent Brinkmann
coordinate pullback. The two measured round three-spheres are
retained, with lightcone conventions identical to the independent
global AdS5×S5 Penrose limit (−2 dx+dx−). -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.HalfPlane
open Real AdS5CFT4.Perturbative.Penrose
open AdS5CFT4.Perturbative
open scoped BigOperators

def transverseX(r s:ℝ):ℝ:=(r^2-s^2)/2
def height(r s:ℝ):ℝ:=r*s
def warpSum(r s:ℝ):ℝ:=r^2+s^2

theorem true_distance(r s:ℝ):
    distance (transverseX r s) (height r s)=warpSum r s/2:=by
  apply (sq_eq_sq₀ (sqrt_nonneg _) (by unfold warpSum;positivity)).1
  change (distance (transverseX r s) (height r s))^2=(warpSum r s/2)^2
  rw [distance_sq]
  unfold transverseX height warpSum
  ring

def point(r s:ℝ):ℂ:=⟨0,transverseX r s⟩
theorem fields_in_chart {r s:ℝ}(rp:0<r)(sp:0<s):
    zfield black (point r s) (height r s)=(r^2-s^2)/(2*warpSum r s) ∧
    fieldX black (point r s) (height r s)= -1/warpSum r s ∧
    fieldY black (point r s) (height r s)=0:=by
  have H:0<height r s:=mul_pos rp sp
  have P:0<warpSum r s:=by unfold warpSum;positivity
  rw [actual_halfplane_z _ H,actual_halfplane_X _ H,actual_halfplane_Y _ H]
  change transverseX r s/(2*distance (transverseX r s) (height r s))=_ ∧
    -1/(2*distance (transverseX r s) (height r s))=_ ∧ 0=0
  rw [true_distance]
  constructor
  · unfold transverseX;ring
  · constructor <;>ring

theorem warp_factors {r s:ℝ}(rp:0<r)(sp:0<s):
    hInv (height r s) (zfield black (point r s) (height r s))=warpSum r s ∧
    spherePlus (height r s) (zfield black (point r s) (height r s))=r^2 ∧
    sphereMinus (height r s) (zfield black (point r s) (height r s))=s^2:=by
  have C:=fields_in_chart rp sp
  have Z:0<warpSum r s:=by unfold warpSum;positivity
  rw [C.1]
  have plus:1+2*((r^2-s^2)/(2*warpSum r s))=2*r^2/warpSum r s:=by
    unfold warpSum;field_simp;ring
  have minus:1-2*((r^2-s^2)/(2*warpSum r s))=2*s^2/warpSum r s:=by
    unfold warpSum;field_simp;ring
  have sqt:1-4*((r^2-s^2)/(2*warpSum r s))^2=(2*r*s/warpSum r s)^2:=by
    unfold warpSum;field_simp;ring
  refine ⟨?_,?_,?_⟩
  · rw [hInv,sqt,sqrt_sq (by positivity)]
    unfold height
    field_simp [rp.ne',sp.ne']
  · rw [spherePlus,plus,minus,show 2*r^2/warpSum r s/(2*s^2/warpSum r s)=(r/s)^2 by
      field_simp [Z.ne',sp.ne'] <;>ring,sqrt_sq (by positivity)]
    unfold height;field_simp [sp.ne']
  · rw [sphereMinus,plus,minus,show 2*s^2/warpSum r s/(2*r^2/warpSum r s)=(s/r)^2 by
      field_simp [Z.ne',rp.ne'] <;>ring,sqrt_sq (by positivity)]
    unfold height;field_simp [rp.ne']

def dX(r s dr ds:ℝ):ℝ:=r*dr-s*ds
def dHeight(r s dr ds:ℝ):ℝ:=s*dr+r*ds

theorem actual_coord_jet (r s:ℝ→ℝ)(t p q:ℝ)(R:HasDerivAt r p t)(S:HasDerivAt s q t):
    HasDerivAt (fun a=>transverseX (r a) (s a)) (dX (r t) (s t) p q) t ∧
    HasDerivAt (fun a=>height (r a) (s a)) (dHeight (r t) (s t) p q) t:=by
  constructor
  · apply (((R.pow 2).fun_sub (S.pow 2)).div_const 2).congr_deriv;unfold dX;ring
  · apply (R.fun_mul S).congr_deriv;unfold dHeight;ring

/-- Original Cartesian LLM pair for arbitrary tangent directions in
time, both plane coordinates, height, and both actual S3 factors. -/
def metricPair(y z V₁ V₂:ℝ)(t x₁ x₂ dy T X₁ X₂ DY:ℝ)(u v U V:Four):ℝ:=
  -hInv y z*(t+V₁*x₁+V₂*x₂)*(T+V₁*X₁+V₂*X₂)+
    (x₁*X₁+x₂*X₂+dy*DY)/hInv y z+
    spherePlus y z*d4 u U+sphereMinus y z*d4 v V

def actualHalfPair(r s:ℝ)(v w:Vel):ℝ:=
  metricPair (height r s) (zfield black (point r s) (height r s))
    (fieldX black (point r s) (height r s)) (fieldY black (point r s) (height r s))
    v.p (-v.q) (dX r s v.dr v.dy) (dHeight r s v.dr v.dy)
    w.p (-w.q) (dX r s w.dr w.dy) (dHeight r s w.dr w.dy)
    v.dn v.dk w.dn w.dk

theorem halfplane_pair {r s:ℝ}(rp:0<r)(sp:0<s)(v w:Vel):
    actualHalfPair r s v w=
      -(v.p*w.q+v.q*w.p)-warpSum r s*v.p*w.p+
      v.dr*w.dr+v.dy*w.dy+r^2*d4 v.dn w.dn+s^2*d4 v.dk w.dk:=by
  have C:=fields_in_chart rp sp
  have W:=warp_factors rp sp
  have Z:0<warpSum r s:=by unfold warpSum;positivity
  unfold actualHalfPair metricPair
  rw [W.1,W.2.1,W.2.2,C.2.1,C.2.2]
  unfold dX dHeight
  field_simp [Z.ne']
  unfold warpSum
  ring

theorem actual_brinkmann {r s:ℝ}(rp:0<r)(sp:0<s)(n k:Four)(v w:Vel)
    (hn:d4 n n=1)(hk:d4 k k=1)(hvn:d4 n v.dn=0)(hwn:d4 n w.dn=0)
    (hvk:d4 k v.dk=0)(hwk:d4 k w.dk=0):
    actualHalfPair r s v w=
      PPWave.metric (transverse r s n k) (tangent r s n k v) (tangent r s n k w):=by
  rw [halfplane_pair rp sp,←regular_zero r s n k v w hn hk hvn hwn hvk hwk]
  simp [regular,scaled,warpSum]
  ring

#print axioms fields_in_chart
#print axioms warp_factors
#print axioms actual_coord_jet
#print axioms actual_brinkmann
end AdS5CFT4.Moduli.LLM.HalfPlane
