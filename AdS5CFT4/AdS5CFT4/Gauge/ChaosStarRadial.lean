import AdS5CFT4.Gauge.ChaosStarNormal
/-! # Closed-interval forced radial inverse at the chaos frequency
This single *inhomogeneous* inverse constructs both boundary data, not
two local series that may fail to reach the horizon. The horizon is an
ordinary one-sided C² point of both compact solutions. -/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos.Star
open Real Complex Set Filter MeasureTheory
open AdS5CFT4.Gauge.BulkSound
open AdS5CFT4.Gauge.ShearVolterra (Seg clip)
open scoped Topology
def inhom (R:S) (b:ℂ):S:=ContinuousMap.const _ b+primitive (leftOp R)
def sol (R:S) (b:ℂ):S:=Ring.inverse (1-op:EndS) (inhom R b)
def rhs (R:S) (b:ℂ):S:=R-pot*(sol R b)
def slope (R:S) (b:ℂ):S:=leftOp (rhs R b)
theorem solve_law (R:S) (b:ℂ):sol R b=ContinuousMap.const _ b+primitive (slope R b):=by
  have h : ((1-op)*Ring.inverse (1-op):EndS)=1:=by rw [NormedRing.inverse_one_sub op good];exact (Units.oneSub op good).mul_inv
  have a:=congrArg (fun T:EndS=>T (inhom R b)) h
  change sol R b-(-primitive (leftOp (pot*sol R b)))=inhom R b at a
  rw [slope,rhs,map_sub,map_sub];unfold inhom at a;abel_nf at a ⊢;linear_combination a
def soln (R:S) (b:ℂ) (u:ℝ):=b-∫t in u..1,extn (slope R b) t
theorem agrees (R:S) (b:ℂ) (u:Seg):soln R b u=sol R b u:=by
  have a:=congrArg (fun X:S=>X u) (solve_law R b)
  change sol R b u=b+primitive (slope R b) u at a
  rw [a,primitive_exact];rfl
theorem soln_d (R:S) (b:ℂ) (t:ℝ):HasDerivAt (soln R b) (extn (slope R b) t) t:=by
  have a:=ext_cont (slope R b)
  apply ((hasDerivAt_const t b).fun_sub (intervalIntegral.integral_hasDerivAt_left (a:=t) (b:=1) (a.intervalIntegrable t 1) (a.stronglyMeasurableAtFilter ..) a.continuousAt)).congr_deriv;simp
def flux (R:S) (b:ℂ) (u:ℝ):=∫ t in 0..u, (t:ℂ)^2*extn (rhs R b) t
def rate (R:S) (b:ℂ) (u:ℝ):=flux R b u/(u:ℂ)^3
theorem flux_d (R:S) (b:ℂ) (u:ℝ):HasDerivAt (flux R b) ((u:ℂ)^2*extn (rhs R b) u) u:=by
  have a:Continuous (fun t:ℝ=>(t:ℂ)^2*extn (rhs R b) t):=(Complex.continuous_ofReal.pow 2).mul (ext_cont _)
  exact intervalIntegral.integral_hasDerivAt_right (a:=0) (b:=u) (a.intervalIntegrable 0 u) (a.stronglyMeasurableAtFilter ..) a.continuousAt
theorem rate_eq (R:S) (b:ℂ) (u:Seg) (p:0<(u:ℝ)):rate R b u=slope R b u:=by
  rw [rate,div_eq_iff (pow_ne_zero 3 (ofReal_ne_zero.mpr p.ne')),mul_comm];exact (left_integral (rhs R b) u).symm
def accel (R:S) (b:ℂ) (u:ℝ):=(extn (rhs R b) u-3*rate R b u)/(u:ℂ)
theorem rate_d (R:S) (b:ℂ) {u:ℝ} (p:0<u):HasDerivAt (rate R b) (accel R b u) u:=by
  have UD:HasDerivAt (fun t:ℝ=>(t:ℂ)) (1:ℂ) u:=(hasDerivAt_id' u).ofReal_comp
  have n:((u:ℂ))≠0:=ofReal_ne_zero.mpr p.ne'
  apply ((flux_d R b u).div (UD.pow 3) (pow_ne_zero 3 n)).congr_deriv
  simp only [Pi.pow_apply];unfold accel rate;field_simp [n];ring
theorem slope_C2 (R:S) (b:ℂ) {u:ℝ} (p:u∈Ioc (0:ℝ) 1):
    HasDerivWithinAt (extn (slope R b)) (accel R b u) (Ioc (0:ℝ) 1) u:=by
  have eq (v:ℝ) (hv:v∈Ioc (0:ℝ) 1):extn (slope R b) v=rate R b v:=by
    let x:Seg:=⟨v,hv.1.le,hv.2⟩
    exact (ext_val (slope R b) x).trans (rate_eq R b x hv.1).symm
  exact (rate_d R b p.1).hasDerivWithinAt.congr eq (eq u p)
theorem pot_V (u:Seg): pot u=V ((u:ℝ):ℂ):=by
  change (↑(vR (u:ℝ)):ℂ)=_;unfold vR V;push_cast;ring
set_option maxHeartbeats 500000 in
theorem radial_eqn (R:S) (b:ℂ) (u:Seg) (p:0<(u:ℝ)):
    3*((u:ℝ):ℂ)^2*(slope R b u)+((u:ℝ):ℂ)^3*accel R b u=((u:ℝ):ℂ)^2*(R u - V (u:ℝ) * soln R b u):=by
  have n:((u:ℝ):ℂ)≠0:=ofReal_ne_zero.mpr p.ne'
  have e:extn (rhs R b) u=R u - V (u:ℝ)*sol R b u:=by rw [ext_val];change R u-pot u*sol R b u=_;rw [pot_V]
  rw [accel,rate_eq R b u p,e,agrees];field_simp [n];ring
theorem normalized_sol:sol 0 1=profile:=by simp [sol,profile,inhom]
#print axioms slope_C2
#print axioms radial_eqn
end AdS5CFT4.Gauge.Chaos.Star
