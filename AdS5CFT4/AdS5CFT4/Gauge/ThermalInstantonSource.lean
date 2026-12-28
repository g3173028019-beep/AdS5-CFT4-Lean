import AdS5CFT4.Gauge.ThermalInstantonWeakComplex
/-! Original weak dilaton and axion source terms bound to
the same D(-1) coordinate density using actual test-function
integration. No products of distributions: both currents
are ordinary smooth fields on each side with finite jumps. -/
noncomputable section
namespace AdS5CFT4.Gauge.ThermalInstanton
open Real Filter Set MeasureTheory
open scoped Topology
theorem actual_weak_axion {gs Q L H a left right:ℝ}(hg:0<gs)(hQ:0≤Q)(hL:0<L)(hH:0<H)
    (ha:H<a)(hl:H<left)(hla:left<a)(har:a<right)
    {ψ dψ:ℝ→ℝ}(C:Continuous dψ)(D:∀r:ℝ,HasDerivAt ψ (dψ r) r)
    (boundary:ψ right=0):
    (∫r in left..right,axionCurrent gs Q L H a r*dψ r)=Q*ψ a:=by
  rw [←actual_weak_source hL hH ha hl hla har C D boundary]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [volume.ae_ne a] with r hr _
  rw [(nonlinear_currents hg hQ hL hH ha hr).2]
-- The exact outer derivative gives the finite weak dilaton source.
def exteriorWork(gs Q L H:ℝ)(ψ:ℝ→ℝ)(r:ℝ):ℝ:=
    -Q/exteriorH gs Q L H r*ψ r
def exteriorWorkJet(gs Q L H:ℝ)(ψ dψ:ℝ→ℝ)(r:ℝ):ℝ:=
    -Q/exteriorH gs Q L H r*dψ r-Q^2/(P L H r*(exteriorH gs Q L H r)^2)*ψ r
theorem actual_work_jet {gs Q L H r:ℝ}(hg:0<gs)(hQ:0≤Q)(hL:0<L)(hH:0<H)(hr:H<r)
    {ψ dψ:ℝ→ℝ}(D:HasDerivAt ψ (dψ r) r):
    HasDerivAt (exteriorWork gs Q L H ψ) (exteriorWorkJet gs Q L H ψ dψ r) r:=by
  unfold exteriorWork exteriorWorkJet
  convert (exterior_phi_current_jet hg hQ hL hH hr).mul D using 1 <;>ring
theorem exteriorWork_contOn {gs Q L H a b:ℝ}(hg:0<gs)(hQ:0≤Q)(hL:0<L)(hH:0<H)(ha:H<a)
    {ψ dψ:ℝ→ℝ}(C:Continuous dψ)(D:∀r:ℝ,HasDerivAt ψ (dψ r) r):
    ContinuousOn (exteriorWorkJet gs Q L H ψ dψ) (Icc a b):=by
  have Hc:ContinuousOn (exteriorH gs Q L H) (Icc a b):=by
    intro r hr
    exact (exteriorH_jet hL hH (lt_of_lt_of_le ha hr.1)).continuousAt.continuousWithinAt
  have N:∀r∈Icc a b,exteriorH gs Q L H r≠0:=fun r hr=>(exteriorH_pos hg hQ hL hH (lt_of_lt_of_le ha hr.1)).ne'
  have M:∀r∈Icc a b,P L H r*(exteriorH gs Q L H r)^2≠0:=
    fun r hr=>mul_ne_zero (P_pos hL hH (lt_of_lt_of_le ha hr.1)).ne' (pow_ne_zero _ (N r hr))
  have Pc:Continuous (P L H):=by unfold P;fun_prop
  have Ψ:Continuous ψ:=continuous_iff_continuousAt.mpr (fun r=>(D r).continuousAt)
  unfold exteriorWorkJet
  exact ((continuousOn_const.div Hc N).mul C.continuousOn).sub
    ((continuousOn_const.div (Pc.continuousOn.mul (Hc.pow 2)) M).mul Ψ.continuousOn)
theorem actual_weak_dilaton {gs Q L H a left right:ℝ}(hg:0<gs)(hQ:0≤Q)(hL:0<L)(hH:0<H)
    (ha:H<a)(hl:H<left)(hla:left<a)(har:a<right)
    {ψ dψ:ℝ→ℝ}(C:Continuous dψ)(D:∀r:ℝ,HasDerivAt ψ (dψ r) r)
    (boundary:ψ right=0):
    (∫r in left..right,phiCurrent gs Q L H a r*dψ r-axionSquare gs Q L H a r*ψ r)=
      Q/(field gs Q L H a a)*ψ a:=by
  let f:ℝ→ℝ:=fun r=>phiCurrent gs Q L H a r*dψ r-axionSquare gs Q L H a r*ψ r
  have E1:EqOn (fun _:ℝ=>0) f (Ioo left a):=by
    intro r hr;unfold f
    have A:=inner_currents hg hQ hL hH ha hr.2
    rw [A.1,A.2.2];ring
  have E2:EqOn (exteriorWorkJet gs Q L H ψ dψ) f (Ioo a right):=by
    intro r hr;unfold f exteriorWorkJet
    have A:=outer_currents hg hQ hL hH ha hr.1
    rw [A.1,A.2.2]
  have I0:IntervalIntegrable (exteriorWorkJet gs Q L H ψ dψ) volume a right:=
    (exteriorWork_contOn hg hQ hL hH ha C D).intervalIntegrable_of_Icc har.le
  have I1:IntervalIntegrable f volume left a:=
    (intervalIntegrable_const (c:=(0:ℝ))).congr_uIoo (by simpa [uIoo_of_le hla.le] using E1)
  have I2:IntervalIntegrable f volume a right:=
    I0.congr_uIoo (by simpa [uIoo_of_le har.le] using E2)
  change (∫r in left..right,f r)=_
  rw [←intervalIntegral.integral_add_adjacent_intervals I1 I2,
    intervalIntegral.integral_congr_Ioo_of_le hla.le E1.symm,
    intervalIntegral.integral_congr_Ioo_of_le har.le E2.symm,intervalIntegral.integral_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=exteriorWork gs Q L H ψ)
      (fun r hr=>actual_work_jet hg hQ hL hH (by rw [uIcc_of_le har.le] at hr;exact lt_of_lt_of_le ha hr.1) (D r)) I0,
    exteriorWork,exteriorWork,boundary,outer (gs:=gs) (Q:=Q) (L:=L) (H:=H) (show a≤a from le_rfl)]
  unfold exteriorH
  ring
def physicalCharge(G density:ℝ):ℝ:=32*π^2*G*density
theorem source_variation {G density gs Q L H a:ℝ}(hG:0<G)
    (charge:Q=physicalCharge G density)(z:ℝ):
    (1/(16*π*G))*Q*z=2*π*density*z ∧
    (1/(16*π*G))*(Q/field gs Q L H a a)*z=2*π*density/(field gs Q L H a a)*z:=by
  rw [charge]
  unfold physicalCharge
  constructor <;>field_simp [hG.ne',pi_ne_zero] <;>ring
def realSource(density φ a:ℝ):ℝ:=2*π*density*(exp (-φ)+a)
theorem actual_source_jet(density φ a u v:ℝ):
    HasDerivAt (fun t:ℝ=>realSource density (φ+t*u) (a+t*v))
      (2*π*density*(-exp (-φ)*u+v)) 0:=by
  have A:=(((hasDerivAt_id (0:ℝ)).mul_const u).const_add φ).neg.exp
  have B:=((hasDerivAt_id (0:ℝ)).mul_const v).const_add a
  convert (A.add B).const_mul (2*π*density) using 1 <;>simp [realSource] <;>ring
#print axioms actual_source_jet
#print axioms actual_weak_dilaton
#print axioms actual_weak_axion
#print axioms source_variation
end AdS5CFT4.Gauge.ThermalInstanton
