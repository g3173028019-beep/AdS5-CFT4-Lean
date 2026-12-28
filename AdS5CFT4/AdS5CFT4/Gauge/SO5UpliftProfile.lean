import AdS5CFT4.Gauge.SO5UpliftWarpRadial
/-! Eq.(1),(4),(5) of the original SO(6) truncation ansatz
(hep-th/0003103), with g=1, A=0, constant T=(a,a,a,a,a,3a).
This is the non-supersymmetric SO(5) critical point, not the round vacuum.
Use an actual unit S4 angular direction n and Y=(sin θ n,cos θ).
The physical inverse scalar tensor is diag(1/a,...,1/a,1/(3a)). -/
noncomputable section
namespace AdS5CFT4.Gauge.SO5Uplift
open Real Set
open scoped BigOperators
def Delta(a t:ℝ):ℝ:=a*(1+2*cos t^2)
def LA(a t:ℝ):ℝ:=log (Delta a t)/4
def LB(a t:ℝ):ℝ:=LA a t-log a-log 3/2
def LC(a t:ℝ):ℝ:=log (sin t)-log a/2-LA a t
def AP(a t:ℝ):ℝ:= -a*sin t*cos t/Delta a t
def BP(a t:ℝ):ℝ:=AP a t
def CP(a t:ℝ):ℝ:=cos t/sin t-AP a t
def APP(a t:ℝ):ℝ:= -a*(cos t^2-sin t^2)/Delta a t-
    4*a^2*sin t^2*cos t^2/(Delta a t)^2
def CPP(a t:ℝ):ℝ:= -(sin t^2)⁻¹-APP a t
theorem Delta_pos {a:ℝ}(ha:0<a)(t:ℝ):0<Delta a t:=by
  unfold Delta;positivity
theorem sine_pos {t:ℝ}(ht:t∈Ioo 0 π):0<sin t:=sin_pos_of_pos_of_lt_pi ht.1 ht.2
theorem Delta_jet(a t:ℝ):HasDerivAt (Delta a) (-4*a*sin t*cos t) t:=by
  unfold Delta
  apply (((hasDerivAt_cos t).pow 2).const_mul 2 |>.const_add 1 |>.const_mul a).congr_deriv
  ring
theorem LA_jet {a:ℝ}(ha:0<a)(t:ℝ):HasDerivAt (LA a) (AP a t) t:=by
  unfold LA AP
  apply (((Delta_jet a t).log (Delta_pos ha t).ne').div_const 4).congr_deriv
  ring
theorem LB_jet {a:ℝ}(ha:0<a)(t:ℝ):HasDerivAt (LB a) (BP a t) t:=by
  unfold LB BP
  exact ((LA_jet ha t).sub_const (log a)).sub_const (log 3/2)
theorem LC_jet {a t:ℝ}(ha:0<a)(ht:t∈Ioo 0 π):HasDerivAt (LC a) (CP a t) t:=by
  unfold LC CP
  exact (((hasDerivAt_sin t).log (sine_pos ht).ne').sub_const (log a/2)).sub (LA_jet ha t)
theorem AP_jet {a:ℝ}(ha:0<a)(t:ℝ):HasDerivAt (AP a) (APP a t) t:=by
  unfold AP APP
  apply ((((hasDerivAt_sin t).const_mul (-a)).mul (hasDerivAt_cos t)).div
    (Delta_jet a t) (Delta_pos ha t).ne').congr_deriv
  simp only [Pi.mul_apply];field_simp [(Delta_pos ha t).ne'];ring
theorem CP_jet {a t:ℝ}(ha:0<a)(ht:t∈Ioo 0 π):HasDerivAt (CP a) (CPP a t) t:=by
  unfold CP CPP
  apply (((hasDerivAt_cos t).div (hasDerivAt_sin t) (sine_pos ht).ne').sub (AP_jet ha t)).congr_deriv
  field_simp [(sine_pos ht).ne']
  nlinarith [sin_sq_add_cos_sq t]

def sphereDot (n m:Fin 5→ℝ):ℝ:=∑i,n i*m i
/-- Actual decomposed ambient tangent vectors; final coordinate is
stored separately so no Fin6 numeral expansion is required. -/
def Y(t:ℝ)(n:Fin 5→ℝ):=(fun i=>sin t*n i,cos t)
def thetaTangent(t:ℝ)(n:Fin 5→ℝ):=(fun i=>cos t*n i,-sin t)
def angularTangent(t:ℝ)(v:Fin 5→ℝ):=(fun i=>sin t*v i,(0:ℝ))
def weightedPair(a:ℝ)(u v:(Fin 5→ℝ)×ℝ):ℝ:=sphereDot u.1 v.1/a+u.2*v.2/(3*a)
def scalarPair(a:ℝ)(u v:(Fin 5→ℝ)×ℝ):ℝ:=a*sphereDot u.1 v.1+3*a*u.2*v.2
theorem sphereDot_scaled(b c:ℝ)(u v:Fin 5→ℝ):
    sphereDot (fun i=>b*u i) (fun i=>c*v i)=b*c*sphereDot u v:=by
  unfold sphereDot;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
theorem actual_polar_delta(a t:ℝ)(n:Fin 5→ℝ)(hn:sphereDot n n=1):
    scalarPair a (Y t n) (Y t n)=Delta a t:=by
  unfold scalarPair Y Delta;dsimp
  rw [sphereDot_scaled,hn];linear_combination a * (sin_sq_add_cos_sq t)
theorem actual_tangents {a t:ℝ}(ha:0<a)(n v w:Fin 5→ℝ)
    (hn:sphereDot n n=1)(hv:sphereDot n v=0):
    weightedPair a (thetaTangent t n) (thetaTangent t n)=Delta a t/(3*a^2) ∧
    weightedPair a (thetaTangent t n) (angularTangent t v)=0 ∧
    weightedPair a (angularTangent t v) (angularTangent t w)=sin t^2/a*sphereDot v w:=by
  unfold weightedPair thetaTangent angularTangent;dsimp
  rw [sphereDot_scaled,hn,sphereDot_scaled,hv,sphereDot_scaled]
  refine ⟨?_,by ring,by ring⟩
  unfold Delta
  field_simp [ha.ne'];nlinarith [sin_sq_add_cos_sq t]
theorem actual_theta_Y(t:ℝ)(n:Fin 5→ℝ)(i:Fin 5):
    HasDerivAt (fun x=>(Y x n).1 i) ((thetaTangent t n).1 i) t ∧
    HasDerivAt (fun x=>(Y x n).2) ((thetaTangent t n).2) t:=by
  exact ⟨(hasDerivAt_sin t).mul_const _,hasDerivAt_cos t⟩

#print axioms actual_tangents
#print axioms AP_jet
#print axioms CP_jet
end AdS5CFT4.Gauge.SO5Uplift
