import AdS5CFT4.Gauge.STURotatingPullback
/-! Independent comparison between the pulled rotating D3 throat and
the three-charge STU fields. Q_i=ℓ_i², M=2m, L⁴=M sinh²α. The original
negative dt·dφ orientation is precisely the boundary-nonrotating
gauge used by the actual horizon; changing all angular orientations
changes the sign convention, not the solution. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUUplift.Rot
open Real AdS5CFT4.Moduli.STU
open scoped BigOperators
theorem q_nonneg(ell:Charge):∀i,0≤qOf ell i:=fun i=>sq_nonneg (ell i)
def mass(ell:Charge)(h:ℝ):ℝ:=horizonM (qOf ell) h
def boost(ell:Charge)(L h:ℝ):ℝ:=L^2/sqrt (mass ell h)
theorem mass_pos(ell:Charge){h:ℝ}(hp:0<h):0<mass ell h:=horizonM_pos hp (q_nonneg ell)
theorem boost_pos(ell:Charge){L h:ℝ}(lp:0<L)(hp:0<h):0<boost ell L h:=by
  unfold boost;positivity [mass_pos ell hp]
theorem measured_scale(ell:Charge){L h:ℝ}(lp:0<L)(hp:0<h):mass ell h*(boost ell L h)^2=L^4:=by
  unfold boost
  rw [div_pow,sq_sqrt (mass_pos ell hp).le]
  field_simp [(mass_pos ell hp).ne'] <;>ring
theorem Hi_B {r:ℝ}(rp:0<r)(ell:Charge)(i:Fin 3):Hi ell r i=B (qOf ell) r i/r^2:=by
  unfold Hi B qOf
  field_simp [rp.ne'] <;>ring
theorem Hprod_P {r:ℝ}(rp:0<r)(ell:Charge):prodH ell r=P (qOf ell) r/r^6:=by
  unfold prodH P
  simp_rw [Hi_B rp]
  simp only [Fin.prod_univ_three]
  field_simp [rp.ne'] <;>ring
theorem black_D {r:ℝ}(rp:0<r)(ell:Charge)(M:ℝ):black ell M r=AdS5CFT4.Moduli.STU.D (qOf ell) M r/r^6:=by
  unfold black AdS5CFT4.Moduli.STU.D
  rw [Hprod_P rp]
  field_simp [rp.ne'] <;>ring
theorem original_delta_bridge {r:ℝ}(rp:0<r)(ell μ:Charge):
    rotDelta ell r μ=rootP (qOf ell) r^4/r^4*STUUplift.delta (qOf ell) r μ:=by
  unfold rotDelta STUUplift.delta scalarX
  rw [Hprod_P rp,←root_six rp (q_nonneg ell)]
  simp_rw [Hi_B rp]
  norm_num [Fin.sum_univ_three]
  have b0:=Bpos rp (q_nonneg ell) 0
  have b1:=Bpos rp (q_nonneg ell) 1
  have b2:=Bpos rp (q_nonneg ell) 2
  field_simp [rp.ne',b0.ne',b1.ne',b2.ne'] <;>ring
theorem W0 {L h r:ℝ}(lp:0<L)(hp:0<h)(rp:0<r)(ell:Charge){μ:Charge}(unit:∑i,μ i^2=1):
    W ell (mass ell h) (boost ell L h) r μ 0=L^2/(rootP (qOf ell) r^2*sqrt (STUUplift.delta (qOf ell) r μ)):=by
  have P:=delta_pos rp (q_nonneg ell) unit
  have R:=root_pos (qOf ell) r
  unfold W
  rw [measured_scale ell lp hp,original_delta_bridge rp]
  norm_num
  apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  rw [div_pow,mul_pow,sq_sqrt P.le]
  field_simp [lp.ne',rp.ne',R.ne',P.ne'] <;>ring
theorem gauge_value {L h r:ℝ}(lp:0<L)(hp:0<h)(rp:0<r)(ell:Charge)(pos:∀i,0≤ell i)(i:Fin 3):
    nonrotGauge (qOf ell) L h r i= -(sqrt (mass ell h)*ell i)/(L^2*B (qOf ell) r i):=by
  unfold nonrotGauge omega boundaryChem chem j0 A0 mass qOf w
  rw [sqrt_mul (horizonM_pos (Q:=fun j=>ell j^2) hp (fun j=>sq_nonneg (ell j))).le,sqrt_sq (pos i)]
  have b0:B (fun j=>ell j^2) h i≠0:=(Bpos hp (q_nonneg ell) i).ne'
  have b1:B (fun j=>ell j^2) r i≠0:=(Bpos rp (q_nonneg ell) i).ne'
  field_simp [lp.ne',b0,b1] <;>ring
theorem actual_shift_identity {r:ℝ}(rp:0<r)(ell:Charge){μ:Charge}(unit:∑i,μ i^2=1):
    (∑i:Fin 3,μ i^2*(qOf ell i)/B (qOf ell) r i)=
      1-r^2*STUUplift.delta (qOf ell) r μ/rootP (qOf ell) r^2:=by
  unfold STUUplift.delta scalarX
  have A:∀i:Fin 3,μ i^2*qOf ell i/B (qOf ell) r i=
      μ i^2-r^2*μ i^2/B (qOf ell) r i:=by
    intro i
    field_simp [(Bpos rp (q_nonneg ell) i).ne']
    unfold B;ring
  simp_rw [A,Finset.sum_sub_distrib,unit]
  rw [sub_right_inj]
  norm_num [Fin.sum_univ_three]
  field_simp [(root_pos (qOf ell) r).ne',(Bpos rp (q_nonneg ell) 0).ne',
    (Bpos rp (q_nonneg ell) 1).ne',(Bpos rp (q_nonneg ell) 2).ne'] <;>ring
def staticUplift(Q:Charge)(L h r:ℝ)(μ:Charge)(v:Tangent):ℝ:=
    sqrt (STUUplift.delta Q r μ)*(-fEF Q (horizonM Q h) L r*v.time^2+
      cEF Q r^2/fEF Q (horizonM Q h) L r*v.radial^2+xEF Q L r*worldNorm v)+
    L^2/sqrt (STUUplift.delta Q r μ)*(∑i:Fin 3,(v.dμ i^2+μ i^2*covAngle Q L h r v i^2)/scalarX Q r i)
theorem true_static_EF {Q:Charge}{L h r:ℝ}(lp:0<L)(hp:0<h)(hr:h<r)(qp:∀i,0≤Q i)(tp:0<Temp Q L h)
    (μ:Charge)(v:Tangent):
    gram Q L h r μ
      ⟨v.time+cEF Q r/fEF Q (horizonM Q h) L r*v.radial,v.radial,v.dx,v.dμ,
        fun i=>v.dφ i-nonrotGauge Q L h r i*cEF Q r/fEF Q (horizonM Q h) L r*v.radial⟩
      ⟨v.time+cEF Q r/fEF Q (horizonM Q h) L r*v.radial,v.radial,v.dx,v.dμ,
        fun i=>v.dφ i-nonrotGauge Q L h r i*cEF Q r/fEF Q (horizonM Q h) L r*v.radial⟩=
      staticUplift Q L h r μ v:=by
  have F:0<fEF Q (horizonM Q h) L r:=by
    have D:=AdS5CFT4.Gauge.STUTensor.actual_full_exterior lp hp hr qp ((AdS5CFT4.Gauge.STUTensor.physical_nonextremality_iff lp hp qp).mp tp)
    unfold fEF;positivity [root_pos Q r]
  unfold gram staticUplift covAngle worldNorm
  simp
  have E(i:Fin 3):v.dφ i-nonrotGauge Q L h r i*cEF Q r/fEF Q (horizonM Q h) L r*v.radial+
      nonrotGauge Q L h r i*(v.time+cEF Q r/fEF Q (horizonM Q h) L r*v.radial)=
      v.dφ i+nonrotGauge Q L h r i*v.time:=by ring
  simp_rw [E]
  field_simp [F.ne'] <;>ring
#print axioms original_delta_bridge
#print axioms W0
#print axioms gauge_value
#print axioms true_static_EF
end AdS5CFT4.Gauge.STUUplift.Rot
