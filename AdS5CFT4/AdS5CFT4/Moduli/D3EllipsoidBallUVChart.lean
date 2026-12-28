import AdS5CFT4.Moduli.D3EllipsoidBallArea
import AdS5CFT4.Moduli.D3EllipsoidBallUV
/-! Transport the exact variance expansion to the physical area
coordinate. The UV limit is the actual inverse chart, not an
identification of r and 1/z made only to leading guessed order. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid
open Real Set Filter Finset
open scoped BigOperators Topology

theorem q_UV_formula {a:R6}(an:∀i,0≤a i){r:ℝ}(rp:0<r):
    q a r=r^2*exp (logQ0 a (r^2)⁻¹):=by
  have e(i:Fin 6):log (axis a r i)=log (r^2)+log (1+a i*(r^2)⁻¹):=by
    rw [←log_mul (by positivity : r^2≠0) (by positivity [an i]:1+a i*(r^2)⁻¹≠0)]
    congr 1
    unfold axis
    field_simp [rp.ne'] <;>ring
  unfold q logQ0
  simp_rw [e,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num only [Nat.cast_ofNat]
  rw [show (6*log (r^2)+(∑i:Fin 6,log (1+a i*(r^2)⁻¹)))/6=
      log (r^2)+(∑i:Fin 6,log (1+a i*(r^2)⁻¹))/6 by ring,exp_add,exp_log (sq_pos_of_pos rp)]

theorem W_actual_UV {a:R6}(an:∀i,0≤a i){r:ℝ}(rp:0<r):
    W a r=W0 a (r^2)⁻¹:=by
  unfold W W0
  simp_rw [←actual_b0 an rp,eig_exp an rp]

theorem radius_to_infty {L:ℝ}{a:R6}(Lp:0<L)(an:∀i,0≤a i)(az:∃i,a i=0):
    Tendsto (areaRadius L a) (𝓝[>]0) atTop:=by
  rw [tendsto_atTop]
  intro M
  let u:=max M 1
  have up:0<u:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have z:=areaZ_pos Lp a u
  filter_upwards [(eventually_lt_nhds z).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with v hv vp
  have p:0<v:=vp
  have R:=areaRadius_spec Lp an az p
  have U:u≤areaRadius L a v:=by
    by_contra! g
    have E:areaZ L a u<areaZ L a (areaRadius L a v):=areaZ_anti Lp an R.1 up g
    rw [R.2] at E
    linarith
  exact (le_max_left _ _).trans U

def areaUVv (L:ℝ)(a:R6)(z:ℝ):ℝ:=((areaRadius L a z)^2)⁻¹

theorem areaUVv_limit {L:ℝ}{a:R6}(Lp:0<L)(an:∀i,0≤a i)(az:∃i,a i=0):
    Tendsto (areaUVv L a) (𝓝[>]0) (𝓝[>]0):=by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · exact tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide:2≠0)).comp (radius_to_infty Lp an az))
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with z zp
    have rp:0<areaRadius L a z:=(areaRadius_spec Lp an az zp).1
    exact inv_pos.mpr (sq_pos_of_pos rp)

theorem true_v_to_z2 {L z:ℝ}{a:R6}(Lp:0<L)(an:∀i,0≤a i)(az:∃i,a i=0)(zp:0<z):
    areaUVv L a z/z^2=exp (logQ0 a (areaUVv L a z))/L^4:=by
  have R:=areaRadius_spec Lp an az zp
  have q:=areaZ_sq L a (areaRadius L a z)
  rw [R.2,q_UV_formula an R.1] at q
  unfold areaUVv
  have E:0<exp (logQ0 a (((areaRadius L a z)^2)⁻¹)):=exp_pos _
  have F:=q
  field_simp [R.1.ne',E.ne'] at F
  field_simp [zp.ne',Lp.ne',R.1.ne']
  linarith

theorem physical_B_var_limit {L:ℝ}{a:R6}(Lp:0<L)(an:∀i,0≤a i)(az:∃i,a i=0):
    Tendsto (fun z=>(areaBz L a z-1)/z^4) (𝓝[>]0)
      (𝓝 (-axisVariance a/L^8)):=by
  have V:=areaUVv_limit Lp an az
  have G: Tendsto (fun z=>exp (logQ0 a (areaUVv L a z))) (𝓝[>]0) (𝓝 1):=by
    have c:=((logQ0_jet a).exp.continuousAt.tendsto).comp (V.mono_right nhdsWithin_le_nhds)
    simpa [Function.comp_def,logQ0] using c
  have K:=G.div_const (L^4)
  have K':Tendsto (fun z=>areaUVv L a z/z^2) (𝓝[>]0) (𝓝 (1/L^4)):=by
    apply K.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with z zp
    exact (true_v_to_z2 Lp an az zp).symm
  have T:=((actual_B0_variance an).comp V).mul (K'.pow 2)
  have U: -axisVariance a*(1/L^4)^2= -axisVariance a/L^8:=by ring
  rw [U] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with z zp
  have p:0<z:=zp
  have r:0<areaRadius L a z:=(areaRadius_spec Lp an az p).1
  unfold Function.comp areaBz radialB B0
  rw [W_actual_UV an r]
  have v:0<areaUVv L a z:=inv_pos.mpr (sq_pos_of_pos r)
  change ((6/W0 a (areaUVv L a z))^2-1)/(areaUVv L a z)^2*(areaUVv L a z/z^2)^2=((6/W0 a (areaUVv L a z))^2-1)/z^4
  field_simp [p.ne',v.ne'] <;> ring

#print axioms radius_to_infty
#print axioms true_v_to_z2
#print axioms physical_B_var_limit
end AdS5CFT4.Moduli.Ellipsoid
