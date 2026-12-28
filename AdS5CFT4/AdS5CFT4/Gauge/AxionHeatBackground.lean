import AdS5CFT4.Gauge.AxionHeatKK
/-! Actual mass equation for the thermal-source redshift profile.
The background time-versus-axion-direction Einstein rows imply
(K C′)′=a² Y/z². This is crucial for the heat current to be
conserved even though the longitudinal KK vector is massive. -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionHeat
open Real Filter Set AdS5CFT4.Gauge.MagneticWall AdS5CFT4.Gauge.MagneticHot
open AdS5CFT4.Gauge.AxionPlasma (Regular OnShell source dilGradient axGradient actual_volume_jet axMass)
open scoped Topology
def K(m:Warp)(r:ℝ):ℝ:=Kpoint (m.n r) (m.z r) (m.w r)
def Y(m:Warp)(φ:ℝ→ℝ)(r:ℝ):ℝ:=Ypoint (m.n r) (m.z r) (m.w r) (φ r)
def redshift(m:Warp)(r:ℝ):ℝ:=(m.n r/m.z r)^2
def redshiftD(m:Warp)(r:ℝ):ℝ:=2*redshift m r*(lnD m.n r-lnD m.z r)
def sourceFlux(m:Warp)(r:ℝ):ℝ:=2*heat m r
def areaH(m:Warp):ℝ:=m.z 0*(m.w 0)^2
def kappaH(m:Warp):ℝ:=deriv m.n 0

theorem redshift_jet {m:Warp}{φ:ℝ→ℝ}{r:ℝ}(reg:Regular m φ)(rp:0<r):
    HasDerivAt (redshift m) (redshiftD m r) r:=by
  obtain ⟨N,Z,W⟩:=reg.positive r rp
  obtain ⟨A,B,_,_⟩:=reg.jets r rp
  unfold redshiftD redshift
  apply (((jet N A).div (jet Z B) Z.ne').pow 2).congr_deriv
  simp only [Pi.div_apply]
  field_simp [Z.ne'] <;>ring_nf <;>field_simp [Z.ne'] <;>ring

theorem actual_KC {m:Warp}{φ:ℝ→ℝ}{r:ℝ}(reg:Regular m φ)(rp:0<r):
    K m r*redshiftD m r=sourceFlux m r:=by
  obtain ⟨N,Z,W⟩:=reg.positive r rp
  unfold K Kpoint redshiftD redshift sourceFlux heat lnD
  field_simp [N.ne',Z.ne'] <;>ring

theorem time_z_Einstein_difference {L a r:ℝ}{m:Warp}{φ:ℝ→ℝ}
    (h:OnShell L m φ a)(rp:0<r):
    deriv (lnD m.n) r-deriv (lnD m.z) r=
      axMass m φ a r/2-theta m r*(lnD m.n r-lnD m.z r):=by
  obtain ⟨n,z,w⟩:=h.reg.positive r rp
  have A:=h.einstein r rp (some 0) (some 0)
  have B:=h.einstein r rp (some 1) (some 1)
  have T:(∑j:Ax,slopes m r j)=theta m r:=by simp [slopes,theta,Fin.sum_univ_four];ring
  rw [ricci_ff,T] at A B
  simp [AxionPlasma.source,AxionPlasma.dilGradient,AxionPlasma.axGradient,factors,slopes,acceleration,grid,diag] at A B
  have A':deriv (lnD m.n) r+theta m r*lnD m.n r=4/L^2:=by
    apply mul_right_cancel₀ (b:=(m.n r)^2) (pow_ne_zero _ n.ne')
    linear_combination A
  have B':deriv (lnD m.z) r+theta m r*lnD m.z r=4/L^2-axMass m φ a r/2:=by
    apply mul_right_cancel₀ (b:=(m.z r)^2) (pow_ne_zero _ z.ne')
    change -(m.z r^2*(deriv (lnD m.z) r+theta m r*lnD m.z r))+4/L^2*m.z r^2=exp (2*φ r)*a*a/2 at B
    calc
      _=4/L^2*m.z r^2-exp (2*φ r)*a*a/2:=by linear_combination -B
      _=_:=by unfold axMass;field_simp [z.ne']
  linear_combination A'-B'

theorem sourceFlux_eq {m:Warp}{φ:ℝ→ℝ}{r:ℝ}(reg:Regular m φ)(rp:0<r):
    sourceFlux m r=2*volume4 m r*(lnD m.n r-lnD m.z r):=by
  obtain ⟨n,z,w⟩:=reg.positive r rp
  unfold sourceFlux heat volume4 lnD
  field_simp [n.ne',z.ne'] <;>ring

theorem actual_sourceFlux_jet {L a r:ℝ}{m:Warp}{φ:ℝ→ℝ}
    (h:OnShell L m φ a)(rp:0<r):
    HasDerivAt (sourceFlux m) (a^2*Y m φ r/(m.z r)^2) r:=by
  obtain ⟨N,Z,W⟩:=h.reg.positive r rp
  obtain ⟨A,B,_,_⟩:=h.reg.jets r rp
  have P:=((actual_volume_jet h.reg rp).mul ((dj N A).hasDerivAt.sub (dj Z B).hasDerivAt)).const_mul 2
  apply (P.congr_deriv ?_).congr_of_eventuallyEq
  · filter_upwards [eventually_gt_nhds rp] with t ht
    rw [sourceFlux_eq h.reg ht]
    simp only [Pi.mul_apply,Pi.sub_apply]
    ring
  · change 2*(volume4 m r*theta m r*(lnD m.n r-lnD m.z r)+
      volume4 m r*(deriv (lnD m.n) r-deriv (lnD m.z) r))=_
    rw [time_z_Einstein_difference h rp]
    unfold axMass Y Ypoint volume4
    ring

theorem substitute_C_equation {L a r:ℝ}{m:Warp}{φ:ℝ→ℝ}
    (h:OnShell L m φ a)(rp:0<r):
    HasDerivAt (fun r=>K m r*redshiftD m r) (a^2*Y m φ r*redshift m r/(m.n r)^2) r:=by
  have N:0<m.n r:=(h.reg.positive r rp).1
  apply ((actual_sourceFlux_jet h rp).congr_deriv ?_).congr_of_eventuallyEq
  · exact (eventually_gt_nhds rp).mono (fun t ht=>actual_KC h.reg ht)
  · unfold redshift
    field_simp [N.ne'] <;>ring

theorem sourceFlux_horizon {m:Warp}(H:Horizon m):
    ContinuousAt (sourceFlux m) 0∧sourceFlux m 0=2*kappaH m*areaH m:=by
  refine ⟨(horizon_continuity H).1.const_mul 2,?_⟩
  unfold sourceFlux heat kappaH areaH
  rw [H.zero]
  ring
#print axioms actual_KC
#print axioms time_z_Einstein_difference
#print axioms substitute_C_equation
#print axioms sourceFlux_horizon
end AdS5CFT4.Gauge.AxionHeat
