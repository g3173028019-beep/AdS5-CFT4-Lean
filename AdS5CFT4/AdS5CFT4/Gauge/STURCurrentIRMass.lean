import AdS5CFT4.Gauge.STURCurrentIRGeometry
/-! True near-horizon quadratic kinetic coefficient and induced
Einstein-Maxwell rank-one mixing. Canonical rescaling by sqrt(p2_i)
gives the invariant AdS2 mass-squared matrix, for arbitrary unequal
extremal allowed charges rather than merely the equal-charge solution. -/
noncomputable section
namespace AdS5CFT4.Gauge.STURCurrentIR
open Real Filter Set Finset AdS5CFT4.Moduli.STU
open AdS5CFT4.Gauge.STUIncoherent
open scoped Topology BigOperators

def p2(Q:Charge)(h:ℝ)(i:Fin 3):ℝ:=B Q h i^2*d2 Q h/(h*P Q h)
def m0(Q:Charge)(h:ℝ):ℝ:=4*horizonM Q h*h/P Q h
def ac(Q:Charge)(h:ℝ)(i:Fin 3):ℝ:=B Q h i^2/rootP Q h^3
def w2(Q:Charge)(h:ℝ)(i:Fin 3):ℝ:=(ac Q h i)^2/p2 Q h i
def v(Q:Charge)(h:ℝ)(i:Fin 3):ℝ:=sqrt (Q i)/sqrt (p2 Q h i)

theorem p2_positive {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(i:Fin 3):0<p2 Q h i:=by
  unfold p2;positivity [Bpos hp qp i,d2_positive hp qp,Ppos hp qp]

theorem m0_positive {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i):0<m0 Q h:=by
  unfold m0;positivity [horizonM_pos hp qp,Ppos hp qp]

theorem actual_alpha_value {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(i:Fin 3):
    STUIncoherent.alpha Q r i=ac Q r i:=by
  unfold STUIncoherent.alpha STUCritical.fluxH STUIncoherent.Z STUIncoherent.X ac
  rw [STUDC.gaugeWeight_value rp qp i,STUDC.spatial_root (Q:=Q) (r:=r) (by norm_num:0<(1:ℝ))]
  field_simp [(root_pos Q r).ne']

theorem actual_p2_limit {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (ext:extremal Q h)(i:Fin 3):
    Tendsto (fun r=>kinetic Q (horizonM Q h) r i/(r-h)^2) (𝓝[>] h) (𝓝 (p2 Q h i)):=by
  have C:Continuous (fun r=>B Q r i^2*dHat Q h r):=by unfold B dHat;fun_prop
  have V:Continuous (fun r=>r*P Q r):=by unfold P B;fun_prop
  have E:ContinuousAt (fun r=>B Q r i^2*dHat Q h r/(r*P Q r)) h:=
    C.continuousAt.div V.continuousAt (mul_ne_zero hp.ne' (Ppos hp qp).ne')
  apply (E.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi h))).congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr:h<r)
  have rp:=hp.trans hr
  rw [(physical_coefficients (horizonM_pos hp qp) rp qp i).2.2,double_root hp qp ext r]
  field_simp [sub_ne_zero.mpr hr.ne'] <;>ring

theorem actual_alpha_limit {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(i:Fin 3):
    Tendsto (fun r=>STUIncoherent.alpha Q r i) (𝓝[>] h) (𝓝 (ac Q h i)):=by
  have G:ContinuousAt (rootP Q) h:=by
    unfold rootP
    exact Real.continuous_exp.continuousAt.comp (((P_jet hp qp).continuousAt.log (Ppos hp qp).ne').div_const 6)
  have C:ContinuousAt (fun r=>ac Q r i) h:=by
    unfold ac
    exact ((B_jet Q h i).continuousAt.pow 2).div (G.pow 3) (pow_ne_zero _ (root_pos Q h).ne')
  apply (C.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi h))).congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr:h<r)
  exact (actual_alpha_value (hp.trans hr) qp i).symm

theorem actual_w2_limit {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (ext:extremal Q h)(i:Fin 3):
    Tendsto (fun r=>(r-h)^2*(STUIncoherent.alpha Q r i)^2/kinetic Q (horizonM Q h) r i)
      (𝓝[>] h) (𝓝 (w2 Q h i)):=by
  have C:=((actual_alpha_limit hp qp i).pow 2).div (actual_p2_limit hp qp ext i) (p2_positive hp qp i).ne'
  apply C.congr
  intro r
  change (STUIncoherent.alpha Q r i)^2/(kinetic Q (horizonM Q h) r i/(r-h)^2)=
    (r-h)^2*(STUIncoherent.alpha Q r i)^2/kinetic Q (horizonM Q h) r i
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem actual_time_ratio {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(i:Fin 3):
    w2 Q h i/p2 Q h i=(timeScale Q h)^2:=by
  have E:=root_six hp qp
  have d:=d2_positive hp qp
  have R:=root_pos Q h
  have Bp:=Bpos hp qp i
  unfold w2 p2 ac timeScale cEF f2
  rw [←E]
  field_simp [hp.ne',d.ne',R.ne',Bp.ne'] <;>ring

theorem extreme_qs {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(ext:extremal Q h):
    qs Q h=2*h^2*bsum Q h/P Q h:=by
  have C: c Q h=1/h^2:=(extremal_mass hp qp ext).2
  rw [←qs_identity hp qp]
  have B: c Q h^2-c2 Q h=2*bsum Q h/P Q h:=by
    apply (eq_div_iff (Ppos hp qp).ne').mpr
    rw [mul_comm,bsum_identity hp qp]
  calc
    _=h^2*(c Q h^2-c2 Q h):=by rw [C];field_simp [hp.ne'] <;>ring
    _=_:=by rw [B];ring

theorem actual_nonzero_eigenvalue {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (ext:extremal Q h):
    m0 Q h*(∑i:Fin 3,(v Q h i)^2)=2:=by
  have E(i:Fin 3):(v Q h i)^2=Q i/p2 Q h i:=by
    unfold v
    rw [div_pow,sq_sqrt (qp i),sq_sqrt (p2_positive hp qp i).le]
  have F(i:Fin 3):Q i/p2 Q h i=(h*P Q h/d2 Q h)*(Q i*(w Q h i)^2):=by
    unfold p2 w
    field_simp [hp.ne',(Bpos hp qp i).ne',(Ppos hp qp).ne',(d2_positive hp qp).ne'] <;>ring
  simp_rw [E,F]
  rw [←Finset.mul_sum,show (∑i:Fin 3,Q i*(w Q h i)^2)=qs Q h by norm_num [qs,Fin.sum_univ_three],extreme_qs hp qp ext]
  unfold m0 horizonM d2 dHat
  have A:bsum Q h=3*h^2+totalQ Q:=by unfold bsum B totalQ;ring
  rw [A]
  field_simp [hp.ne',(Ppos hp qp).ne',show 3*h^2+totalQ Q≠0 by unfold totalQ;positivity [qp 0,qp 1,qp 2]]
  <;> try ring
  field_simp [show h^2*3+totalQ Q≠0 by unfold totalQ;positivity [qp 0,qp 1,qp 2]]
  <;>ring

#print axioms actual_p2_limit
#print axioms actual_time_ratio
#print axioms actual_nonzero_eigenvalue
end AdS5CFT4.Gauge.STURCurrentIR
