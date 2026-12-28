import AdS5CFT4.Localization.ReplicaBlackHole
import AdS5CFT4.Protected.KKVectorSourceUnit
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! Ordinary q=1 Euclidean ball modular thermal problem. This is
pure AdS5 in its actual hyperbolic slicing, not the planar black-D3
charge-diffusion problem or a supersymmetric Rényi holonomy.
Small real Euclidean holonomy θ corresponds to imaginary Lorentzian
chemical potential; the selected quadratic Maxwell on-shell
coefficient at fixed background does not include nonlinear metric
backreaction (which enters higher θ orders). -/
noncomputable section
namespace AdS5CFT4.Gauge.OrdinaryCharge
open Real Matrix Finset Filter Set MeasureTheory
open scoped Topology BigOperators
open AdS5CFT4.Localization.ReplicaBlackHole (f H mass one exterior no_cone)
def hyperF(r:ℝ):ℝ:=f (mass (H 1)) r
theorem vacuum_lapse(r:ℝ):hyperF r=r^2-1:=by
  unfold hyperF;rw [one];norm_num [mass,f]
theorem exterior_lapse {r:ℝ}(hr:1<r):0<hyperF r:=by
  exact exterior (by norm_num) (by rw [one];exact hr)
abbrev Ix:=Fin 5
def metric(r:ℝ):Matrix Ix Ix ℝ:=diagonal fun i=>if i=0 then 1/hyperF r
    else if i=4 then hyperF r else r^2
def inverse(r:ℝ):Matrix Ix Ix ℝ:=diagonal fun i=>if i=0 then hyperF r
    else if i=4 then 1/hyperF r else 1/r^2
def volume(r:ℝ):ℝ:=sqrt ((metric r).det)
theorem actual_geometry {r:ℝ}(hr:1<r):metric r*inverse r=1∧volume r=r^3:=by
  have F:0<hyperF r:=exterior_lapse hr
  have R:0<r:=by linarith
  constructor
  · rw [metric,inverse,diagonal_mul_diagonal]
    ext i j
    by_cases E:i=j
    · subst j;fin_cases i <;>norm_num [Matrix.one_apply,F.ne',R.ne']
    · simp [E,Matrix.one_apply]
  · have E:(metric r).det=(r^3)^2:=by
      rw [metric,det_diagonal];norm_num [Fin.prod_univ_succ]
      field_simp [F.ne'] <;>ring
    rw [volume,E,sqrt_sq (by positivity)]
def potential(μ r:ℝ):ℝ:=μ*(1-1/r^2)
def pd(μ r:ℝ):ℝ:=2*μ/r^3
theorem actual_potential_jet {r:ℝ}(hr:0<r)(μ:ℝ):HasDerivAt (potential μ) (pd μ r) r:=by
  have X:=hasDerivAt_id' r
  have J:=((hasDerivAt_const r (1:ℝ)).sub
       ((hasDerivAt_const r (1:ℝ)).div (X.pow 2) (pow_ne_zero 2 hr.ne'))).const_mul μ
  convert J using 1
  · rfl
  · unfold pd;simp only [Pi.pow_apply,id_eq];field_simp [hr.ne'];ring
def field(p:ℝ)(i j:Ix):ℝ:=
  if i=0∧j=4 then p else if j=0∧i=4 then -p else 0
def density(r p:ℝ):ℝ:=volume r/4*∑i:Ix,∑j:Ix,inverse r i i*inverse r j j*(field p i j)^2
theorem actual_maxwell_density {r:ℝ}(hr:1<r)(p:ℝ):
    density r p=r^3*p^2/2:=by
  unfold density
  rw [(actual_geometry hr).2]
  norm_num [inverse,field,Fin.sum_univ_succ]
  field_simp [(exterior_lapse hr).ne'];ring
def current(r p:ℝ):ℝ:=volume r*inverse r 0 0*inverse r 4 4*p
theorem actual_current {r:ℝ}(hr:1<r)(μ:ℝ):
    current r (deriv (potential μ) r)=2*μ:=by
  rw [(actual_potential_jet (by linarith) μ).deriv]
  unfold current
  rw [(actual_geometry hr).2]
  norm_num [inverse,pd]
  field_simp [(exterior_lapse hr).ne',show r≠0 by linarith] <;>ring
theorem actual_maxwell_equation {r:ℝ}(hr:1<r)(μ:ℝ):
    HasDerivAt (fun z=>current z (deriv (potential μ) z)) 0 r:=by
  have H:(fun z=>current z (deriv (potential μ) z))=ᶠ[𝓝 r] (fun _=>2*μ):=by
    filter_upwards [eventually_gt_nhds hr] with z hz;exact actual_current hz μ
  exact (hasDerivAt_const r (2*μ)).congr_of_eventuallyEq H

theorem actual_boundary(μ:ℝ):potential μ 1=0 ∧ Tendsto (potential μ) atTop (𝓝 μ):=by
  constructor
  · norm_num [potential]
  · have I:Tendsto (fun r:ℝ=>r^2) atTop atTop:=tendsto_pow_atTop (by decide)
    have J:=I.const_div_atTop (1:ℝ)
    have E:potential μ=(fun r:ℝ=>μ*(1-(r^2)⁻¹)):=by
      funext r;unfold potential;rw [one_div]
    rw [E]
    simpa only [sub_zero,mul_one,one_div] using ((tendsto_const_nhds (x:=(1:ℝ))).sub J).const_mul μ
/-- In the smooth bolt variable r=1+s², Aτ is proportional to s²;
the polar one-form coefficient therefore vanishes smoothly rather
than inserting an arbitrary constant Wilson line at the horizon. -/
theorem actual_bolt_smooth(μ s:ℝ):
    potential μ (1+s^2)=s^2*(μ*(2+s^2)/(1+s^2)^2):=by
  unfold potential;field_simp [show 1+s^2≠0 by positivity];ring
def bulkAction(β K μ:ℝ):ℝ:=β*K*(∫r in Ioi (1:ℝ),density r (pd μ r))
theorem actual_static_action(β K μ:ℝ):bulkAction β K μ=β*K*μ^2:=by
  have E:(∫r in Ioi (1:ℝ),density r (pd μ r))=
     ∫r in Ioi (1:ℝ),2*μ^2*r^(-3:ℝ):=by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    change density r (pd μ r)=2*μ^2*r^(-3:ℝ)
    rw [actual_maxwell_density hr]
    have R:0<r:=by linarith [hr.out]
    rw [rpow_neg R.le,show (3:ℝ)=(3:ℕ) by norm_num,rpow_natCast]
    unfold pd;field_simp [R.ne'] <;>ring
  unfold bulkAction
  rw [E,integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
  have Z:2*μ^2*((1:ℝ)/2)=μ^2:=by ring
  norm_num [Z]
def bulkMoment(K θ:ℝ):ℝ:= -bulkAction (2*π) K (θ/(2*π))
theorem actual_holonomy(K θ:ℝ):bulkMoment K θ= -K*θ^2/(2*π):=by
  rw [bulkMoment,actual_static_action]
  field_simp [pi_ne_zero] <;>ring
theorem true_bulk_variance(K:ℝ): -(deriv (deriv (bulkMoment K)) 0)=K/π:=by
  have E:∀θ:ℝ,HasDerivAt (bulkMoment K) (-K*θ/π) θ:=by
    intro θ
    have A:=((hasDerivAt_pow 2 θ).const_mul (-K)).div_const (2*π)
    convert A using 1
    · funext t;exact actual_holonomy K t
    · norm_num;ring
  have F:deriv (bulkMoment K)=(fun θ=> -K*θ/π):=funext fun θ=>(E θ).deriv
  rw [F,(((hasDerivAt_id' (0:ℝ)).const_mul (-K)).div_const π).deriv];ring
theorem independently_measured_D3 {gs α G10 G r:ℝ}(hg:0<gs)(ha:0<α)(h10:0<G10)
    (hG:0<G)(hr:0<r)(N:ℕ)
    (flux:Moduli.magneticFiveFlux gs 1 ((1:ℝ)^4) r=(2*π)^4*α^2*N)
    (iib:16*π*G10=(2*π)^7*gs^2*α^4)(red:Moduli.EHZeroModeMatches 1 G10 G):
    -(deriv (deriv (bulkMoment (Protected.KK.RVector.inverseCoupling 1 G))) 0)=
      (N:ℝ)^2/(8*π^3):=by
  rw [true_bulk_variance,(Protected.KK.RVector.physical_source hg ha (by norm_num) h10 hG hr N flux iib red).1]
  field_simp [pi_ne_zero]
#print axioms actual_maxwell_equation
#print axioms actual_static_action
#print axioms true_bulk_variance
#print axioms independently_measured_D3
end AdS5CFT4.Gauge.OrdinaryCharge
