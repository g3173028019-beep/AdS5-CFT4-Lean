import AdS5CFT4.Gauge.STUIncoherentUV
/-! Spectral Wronskian of the actual homogeneous three-current
dynamical Maxwell rows after imposing their common momentum constraint.
The induced rank-one mass is symmetric even for three unequal charges;
it cancels only after summing the current powers. Eulerian EF frequency
is real and no optical pole existence is assumed. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUIncoherent
open Real Filter Set MeasureTheory AdS5CFT4.Moduli.STU
open scoped Topology BigOperators
def alpha(Q:Charge)(r:ℝ)(i:Fin 3):ℝ:=AdS5CFT4.Gauge.STUCritical.fluxH (Z Q r i) (X Q r)
def massAction(Q:Charge)(M r:ℝ)(a:Vec)(i:Fin 3):ℝ:=
  density Q M r i*(∑j:Fin 3,coefficient Q M r j*a j)
theorem physical_mass_action {Q:Charge}{M r:ℝ}(mp:0<M)(rp:0<r)(qp:∀i,0≤Q i)(a:Vec)(i:Fin 3):
    massAction Q M r a i=4*M*r/P Q r*sqrt (Q i)*overlap Q a:=by
  unfold massAction
  rw [(physical_coefficients mp rp qp i).1]
  have A(j:Fin 3):coefficient Q M r j*a j=2*r*sqrt M/P Q r*(sqrt (Q j)*a j):=by
    rw [(physical_coefficients mp rp qp j).2.1];ring
  simp_rw [A]
  rw [←Finset.mul_sum,←overlap]
  calc
    _=4*(sqrt M)^2*r/P Q r*sqrt (Q i)*overlap Q a:=by ring
    _=_:=by rw [sq_sqrt mp.le]
structure Mode(Q:Charge)(M h ω:ℝ) where
  u:ℝ→Vec
  v:ℝ→Vec
  du:ℝ→Vec
  dv:ℝ→Vec
  uj:∀r≥h,∀i,HasDerivAt (fun s=>u s i) (du r i) r
  vj:∀r≥h,∀i,HasDerivAt (fun s=>v s i) (dv r i) r
  jR:∀r≥h,∀i,HasDerivAt (fun s=>kinetic Q M s i*du s i+ω*alpha Q s i*v s i)
    (massAction Q M r (u r) i-ω*alpha Q r i*dv r i) r
  jI:∀r≥h,∀i,HasDerivAt (fun s=>kinetic Q M s i*dv s i-ω*alpha Q s i*u s i)
    (massAction Q M r (v r) i+ω*alpha Q r i*du r i) r
def legPower {Q:Charge}{M h ω:ℝ}(a:Mode Q M h ω)(r:ℝ)(i:Fin 3):ℝ:=
  a.u r i*(kinetic Q M r i*a.dv r i-ω*alpha Q r i*a.u r i)-
  a.v r i*(kinetic Q M r i*a.du r i+ω*alpha Q r i*a.v r i)
def power {Q:Charge}{M h ω:ℝ}(a:Mode Q M h ω)(r:ℝ):ℝ:=∑i:Fin 3,legPower a r i
theorem actual_leg_deriv {Q:Charge}{M h ω r:ℝ}(a:Mode Q M h ω)(hr:h≤r)(i:Fin 3):
    HasDerivAt (fun s=>legPower a s i)
      (a.u r i*massAction Q M r (a.v r) i-a.v r i*massAction Q M r (a.u r) i) r:=by
  unfold legPower
  apply (((a.uj r hr i).fun_mul (a.jI r hr i)).fun_sub ((a.vj r hr i).fun_mul (a.jR r hr i))).congr_deriv
  ring
theorem total_mass_cancels {Q:Charge}{M r:ℝ}(mp:0<M)(rp:0<r)(qp:∀i,0≤Q i)(u v:Vec):
    (∑i:Fin 3,(u i*massAction Q M r v i-v i*massAction Q M r u i))=0:=by
  simp_rw [physical_mass_action mp rp qp]
  unfold overlap
  norm_num [Fin.sum_univ_succ]
  ring
theorem actual_power_deriv {Q:Charge}{M h ω r:ℝ}(a:Mode Q M h ω)(hr:h≤r)(mp:0<M)(hp:0<h)(qp:∀i,0≤Q i):
    HasDerivAt (power a) 0 r:=by
  have T:HasDerivAt (power a)
      (∑i:Fin 3,(a.u r i*massAction Q M r (a.v r) i-a.v r i*massAction Q M r (a.u r) i)) r:=by
    unfold power
    simp only [Fin.sum_univ_three]
    exact ((actual_leg_deriv a hr 0).add (actual_leg_deriv a hr 1)).add (actual_leg_deriv a hr 2)
  rwa [total_mass_cancels mp (lt_of_lt_of_le hp hr) qp] at T
theorem actual_horizon_power {Q:Charge}{h ω r:ℝ}(a:Mode Q (horizonM Q h) h ω)(hr:h≤r)(hp:0<h)(qp:∀i,0≤Q i):
    power a r= -ω*(∑i:Fin 3,alpha Q h i *(a.u h i^2+a.v h i^2)):=by
  have mp:0<horizonM Q h:=by unfold horizonM;positivity [Ppos hp qp]
  have H:power a r=power a h:=by
    have X:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=h) (b:=r) (f:=power a) (f':=fun _=>0)
      (fun t ht=>actual_power_deriv a (by rw [uIcc_of_le hr] at ht;exact ht.1) mp hp qp) intervalIntegrable_const
    exact sub_eq_zero.mp (by simpa using X.symm)
  rw [H]
  unfold power legPower
  have K(i:Fin 3):kinetic Q (horizonM Q h) h i=0:=(horizon_momenta hp qp (a.u h) i).2
  simp_rw [K]
  norm_num [Fin.sum_univ_succ]
  ring
#print axioms actual_power_deriv
#print axioms actual_horizon_power
end AdS5CFT4.Gauge.STUIncoherent
