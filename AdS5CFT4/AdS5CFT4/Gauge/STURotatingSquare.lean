import AdS5CFT4.Gauge.STURotatingMatch
/-! Complete the actual quadratic squares of the rotated D3 throat.
The scalar weights, lapse, radial measure and all three independent
dt·dφ couplings are compared with the physical STU uplift.
No matching by merely naming both metrics as the same solution. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUUplift.Rot
open Real Finset AdS5CFT4.Moduli.STU
open scoped BigOperators Topology
variable {L h r:ℝ}{ell μ:Charge}
def D0(ell:Charge)(r:ℝ)(μ:Charge):ℝ:=sqrt (STUUplift.delta (qOf ell) r μ)
def Wthroat(ell:Charge)(L h r:ℝ)(μ:Charge):ℝ:=W ell (mass ell h) (boost ell L h) r μ 0
theorem geometry_factors (lp:0<L)(hp:0<h)(rp:0<r)
    (dp:0<AdS5CFT4.Moduli.STU.D (qOf ell) (mass ell h) r)(unit:∑i:Fin 3,μ i^2=1):
    1/Wthroat ell L h r μ=D0 ell r μ*xEF (qOf ell) L r ∧
    Wthroat ell L h r μ*rotDelta ell r μ/black ell (mass ell h) r=
      D0 ell r μ*cEF (qOf ell) r^2/fEF (qOf ell) (mass ell h) L r ∧
    (∀i:Fin 3,Wthroat ell L h r μ*r^2*Hi ell r i=
      L^2/(D0 ell r μ*scalarX (qOf ell) r i)):=by
  have R:=root_pos (qOf ell) r
  have Δ:=delta_pos rp (q_nonneg ell) unit
  have A:=sqrt_pos.mpr Δ
  unfold Wthroat D0
  rw [W0 lp hp rp ell unit]
  refine ⟨?_,?_,?_⟩
  · unfold xEF
    field_simp [lp.ne',R.ne',A.ne'] <;>ring
  · rw [original_delta_bridge rp,black_D rp]
    unfold cEF fEF
    field_simp [lp.ne',rp.ne',R.ne',A.ne',dp.ne']
    rw [sq_sqrt Δ.le]
  · intro i
    rw [Hi_B rp]
    unfold scalarX
    field_simp [lp.ne',rp.ne',R.ne',A.ne',(Bpos rp (q_nonneg ell) i).ne'] <;>ring
theorem angular_shift_square (lp:0<L)(hp:0<h)(rp:0<r)(pos:∀i,0≤ell i)
    (unit:∑i:Fin 3,μ i^2=1):
    L^2/D0 ell r μ*(∑i:Fin 3,μ i^2*nonrotGauge (qOf ell) L h r i^2/scalarX (qOf ell) r i)=
      mass ell h/(L^2*rootP (qOf ell) r^2*D0 ell r μ)*
       (1-r^2*STUUplift.delta (qOf ell) r μ/rootP (qOf ell) r^2):=by
  have E(i:Fin 3):μ i^2*nonrotGauge (qOf ell) L h r i^2/scalarX (qOf ell) r i=
    mass ell h/(L^4*rootP (qOf ell) r^2)*(μ i^2*qOf ell i/B (qOf ell) r i):=by
    rw [gauge_value lp hp rp ell pos]
    unfold scalarX qOf
    rw [div_pow,neg_sq,mul_pow,sq_sqrt (mass_pos ell hp).le]
    field_simp [lp.ne',(root_pos (qOf ell) r).ne',(Bpos rp (q_nonneg ell) i).ne'] <;>ring
  simp_rw [E,←Finset.mul_sum]
  rw [actual_shift_identity rp ell unit]
  have A:0<D0 ell r μ:=sqrt_pos.mpr (delta_pos rp (q_nonneg ell) unit)
  field_simp [lp.ne',A.ne',(root_pos (qOf ell) r).ne'] <;>ring
theorem actual_time_square (lp:0<L)(hp:0<h)(rp:0<r)(pos:∀i,0≤ell i)(unit:∑i:Fin 3,μ i^2=1):
    -(1/Wthroat ell L h r μ)*(1-mass ell h/(r^4*rotDelta ell r μ))=
    -D0 ell r μ*fEF (qOf ell) (mass ell h) L r+
       L^2/D0 ell r μ*(∑i:Fin 3,μ i^2*nonrotGauge (qOf ell) L h r i^2/scalarX (qOf ell) r i):=by
  rw [angular_shift_square lp hp rp pos unit]
  unfold Wthroat D0 fEF AdS5CFT4.Moduli.STU.D
  rw [W0 lp hp rp ell unit,original_delta_bridge rp,←root_six rp (q_nonneg ell)]
  have Δ:=delta_pos rp (q_nonneg ell) unit
  have R:=root_pos (qOf ell) r
  field_simp [lp.ne',rp.ne',R.ne',Δ.ne',(sqrt_pos.mpr Δ).ne']
  rw [sq_sqrt Δ.le]
  ring
theorem actual_cross_square (lp:0<L)(hp:0<h)(rp:0<r)(pos:∀i,0≤ell i)(unit:∑i:Fin 3,μ i^2=1)(v:Tangent):
    -2*mass ell h*boost ell L h/(r^4*rotDelta ell r μ*Wthroat ell L h r μ)*Jrot ell μ v =
      L^2/D0 ell r μ*(∑i:Fin 3,2*μ i^2*v.dφ i*nonrotGauge (qOf ell) L h r i/scalarX (qOf ell) r i):=by
  have Δ:=delta_pos rp (q_nonneg ell) unit
  have R:=root_pos (qOf ell) r
  have E(i:Fin 3):2*μ i^2*v.dφ i*nonrotGauge (qOf ell) L h r i/scalarX (qOf ell) r i=
      (-2*sqrt (mass ell h)/(L^2*rootP (qOf ell) r^2))*(ell i*μ i^2*v.dφ i):=by
    rw [gauge_value lp hp rp ell pos]
    unfold scalarX
    field_simp [lp.ne',R.ne',(Bpos rp (q_nonneg ell) i).ne'] <;>ring
  simp_rw [E,←Finset.mul_sum]
  change _ = L^2/D0 ell r μ*((-2*sqrt (mass ell h)/(L^2*rootP (qOf ell) r^2))*Jrot ell μ v)
  unfold Wthroat D0
  rw [W0 lp hp rp ell unit,original_delta_bridge rp]
  unfold boost
  have M:=mass_pos ell hp
  field_simp [lp.ne',rp.ne',R.ne',Δ.ne',(sqrt_pos.mpr Δ).ne',(sqrt_pos.mpr M).ne']
  rw [sq_sqrt Δ.le,sq_sqrt M.le]
theorem actual_round_angular_coeff (lp:0<L)(hp:0<h)(rp:0<r)
    (dp:0<AdS5CFT4.Moduli.STU.D (qOf ell) (mass ell h) r)(unit:∑i:Fin 3,μ i^2=1)(v:Tangent):
    Wthroat ell L h r μ*r^2*angleNorm ell r μ v=
      L^2/D0 ell r μ*(∑i:Fin 3,(v.dμ i^2+μ i^2*v.dφ i^2)/scalarX (qOf ell) r i):=by
  unfold angleNorm
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←mul_assoc,(geometry_factors lp hp rp dp unit).2.2 i]
  ring
theorem true_throat_metric (lp:0<L)(hp:0<h)(rp:0<r)
    (dp:0<AdS5CFT4.Moduli.STU.D (qOf ell) (mass ell h) r)(pos:∀i,0≤ell i)(unit:∑i:Fin 3,μ i^2=1)(v:Tangent):
    scaledMetric ell (mass ell h) (boost ell L h) r μ v 0=staticUplift (qOf ell) L h r μ v:=by
  unfold scaledMetric
  rw [zero_pow (by decide:4≠0),zero_add,sqrt_sq (boost_pos ell lp hp).le]
  simp only [zero_mul,zero_div,add_zero]
  change 1/Wthroat ell L h r μ*(-(1-mass ell h/(r^4*rotDelta ell r μ))*v.time^2+worldNorm v)+
    Wthroat ell L h r μ*(rotDelta ell r μ/black ell (mass ell h) r*v.radial^2+r^2*angleNorm ell r μ v)-
    2*mass ell h*boost ell L h/(r^4*rotDelta ell r μ*Wthroat ell L h r μ)*v.time*Jrot ell μ v=_
  have A:=geometry_factors lp hp rp dp unit
  calc
    _= (-(1/Wthroat ell L h r μ)*(1-mass ell h/(r^4*rotDelta ell r μ)))*v.time^2+
      (1/Wthroat ell L h r μ)*worldNorm v+
      (Wthroat ell L h r μ*rotDelta ell r μ/black ell (mass ell h) r)*v.radial^2+
      Wthroat ell L h r μ*r^2*angleNorm ell r μ v+
      (-2*mass ell h*boost ell L h/(r^4*rotDelta ell r μ*Wthroat ell L h r μ)*Jrot ell μ v)*v.time:=by ring
    _=_:=by
      rw [actual_time_square lp hp rp pos unit,A.1,A.2.1,actual_round_angular_coeff lp hp rp dp unit,
          actual_cross_square lp hp rp pos unit]
      unfold staticUplift covAngle D0 mass
      norm_num [Fin.sum_univ_three]
      ring
theorem independent_rotating_D3_STU_limit (lp:0<L)(hp:0<h)(rp:0<r)
    (dp:0<AdS5CFT4.Moduli.STU.D (qOf ell) (mass ell h) r)(pos:∀i,0≤ell i)(unit:∑i:Fin 3,μ i^2=1)(v:Tangent):
    Filter.Tendsto (pullback ell (mass ell h) (boost ell L h) r μ v)
      (𝓝[>] (0:ℝ)) (𝓝 (staticUplift (qOf ell) L h r μ v)):=by
  rw [←true_throat_metric lp hp rp dp pos unit]
  exact genuine_decoupling (mass_pos ell hp) (boost_pos ell lp hp) rp ell unit v
#print axioms actual_time_square
#print axioms actual_cross_square
#print axioms independent_rotating_D3_STU_limit
end AdS5CFT4.Gauge.STUUplift.Rot
