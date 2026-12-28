import AdS5CFT4.Gauge.AxionPlasmaGeometry
import AdS5CFT4.Moduli.D3Maxwell
import AdS5CFT4.Moduli.D3BlackEinstein
/-! Actual neutral D3 radial scalar equation at first order in ε=a².
Metric variations multiply the zero background dilaton gradient and
therefore do not enter this order. The coefficient is solved from the
original neutral metric, zero regular-horizon flux and zero UV source,
not taken from the series value in the literature. -/
noncomputable section
namespace AdS5CFT4.Gauge.AxionPlasma
open Real Set Filter AdS5CFT4.Moduli.Black AdS5CFT4.Moduli.Charge
open scoped Topology
def neutralVolume(L r:ℝ):ℝ:=(r/L)^3
def neutralFlux(L H:ℝ)(φ:ℝ→ℝ)(r:ℝ):ℝ:=neutralVolume L r*lapse L H r*deriv φ r
def weakSource(L r:ℝ):ℝ:=r/L
theorem original_neutral_weights {L H r:ℝ}(lp:0<L)(rp:0<r):
    fiveVol L r (lapse L H r)*inverse L r (lapse L H r) AdS5CFT4.Moduli.Black.Ix.r AdS5CFT4.Moduli.Black.Ix.r=
      neutralVolume L r*lapse L H r ∧
    fiveVol L r (lapse L H r)*inverse L r (lapse L H r) (AdS5CFT4.Moduli.Black.Ix.x 0) (AdS5CFT4.Moduli.Black.Ix.x 0)=weakSource L r:=by
  rw [fiveVol_eq lp rp]
  constructor
  · simp [neutralVolume,inverse]
  · simp [inverse,weakSource];field_simp [lp.ne',rp.ne']
def weakPhi(L H r:ℝ):ℝ:= -L^4/(4*H^2)*log (1+H^2/r^2)
def weakD(L H r:ℝ):ℝ:=L^4/(2*r*(r^2+H^2))
theorem weak_phi_jet {L H r:ℝ}(hp:0<H)(rp:0<r):
    HasDerivAt (weakPhi L H) (weakD L H r) r:=by
  have A:HasDerivAt (fun r:ℝ=>1+H^2/r^2) (-2*H^2/r^3) r:=by
    apply ((((hasDerivAt_const r (H^2)).div ((hasDerivAt_id' r).pow 2) (pow_ne_zero _ rp.ne'))).const_add 1).congr_deriv
    simp only [Pi.pow_apply]
    field_simp [rp.ne'];ring
  have P:0<1+H^2/r^2:=by positivity
  apply (((Real.hasDerivAt_log P.ne').comp r A).const_mul (-L^4/(4*H^2))).congr_deriv
  unfold weakD
  field_simp [hp.ne',rp.ne',P.ne'];ring
theorem weak_flux_exact {L H r:ℝ}(lp:0<L)(hp:0<H)(rp:0<r):
    neutralFlux L H (weakPhi L H) r=(r^2-H^2)/(2*L):=by
  rw [neutralFlux,(weak_phi_jet hp rp).deriv]
  unfold neutralVolume lapse weakD
  field_simp [lp.ne',rp.ne',show r^2+H^2≠0 by positivity];ring
theorem weak_flux_jet {L H r:ℝ}(lp:0<L)(hp:0<H)(rp:0<r):
    HasDerivAt (neutralFlux L H (weakPhi L H)) (weakSource L r) r:=by
  have D:=(((hasDerivAt_id' r).pow 2).sub_const (H^2)).div_const (2*L)
  have E: (neutralFlux L H (weakPhi L H))=ᶠ[𝓝 r](fun s=>(s^2-H^2)/(2*L)):=
    (eventually_gt_nhds rp).mono (fun s sp=>weak_flux_exact lp hp sp)
  apply (D.congr_deriv (by unfold weakSource;field_simp [lp.ne'] <;>norm_num)).congr_of_eventuallyEq
  exact E
theorem weak_H_value(L:ℝ){H:ℝ}(hp:0<H):
    weakPhi L H H= -L^4*log 2/(4*H^2):=by
  unfold weakPhi
  rw [div_self (pow_ne_zero _ hp.ne')]
  ring
theorem weak_UV(L H:ℝ):Tendsto (weakPhi L H) atTop (𝓝 0):=by
  have D:Tendsto (fun r:ℝ=>H^2/r^2) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide:2≠0))
  have E:Tendsto (fun r:ℝ=>1+H^2/r^2) atTop (𝓝 1):=by simpa using D.const_add 1
  have T:=continuousAt_log (by norm_num:(1:ℝ)≠0)
  change Tendsto (fun r=> -L^4/(4*H^2)*log (1+H^2/r^2)) atTop (𝓝 0)
  simpa using (T.tendsto.comp E).const_mul (-L^4/(4*H^2))
theorem neutral_lapse_positive {L H r:ℝ}(lp:0<L)(hp:0<H)(rp:H<r):0<lapse L H r:=by
  have R:0<r:=hp.trans rp
  unfold lapse
  have E:r^4>H^4:=pow_lt_pow_left₀ rp hp.le (by decide)
  have Q: r^2-H^4/r^2=(r^4-H^4)/r^2:=by field_simp [R.ne']
  rw [Q]
  positivity [sub_pos.mpr E]
theorem weak_unique {L H:ℝ}(lp:0<L)(hp:0<H)(φ:ℝ→ℝ)
    (reg:∀r>H,DifferentiableAt ℝ φ r)
    (eq:∀r>H,HasDerivAt (neutralFlux L H φ) (weakSource L r) r)
    (hor:Tendsto (neutralFlux L H φ) (𝓝[>] H) (𝓝 0))
    (uv:Tendsto φ atTop (𝓝 0)):
    ∀r>H,φ r=weakPhi L H r:=by
  let D:=fun r=>neutralFlux L H φ r-neutralFlux L H (weakPhi L H) r
  have Dj {r:ℝ}(rp:H<r):HasDerivAt D 0 r:=by
    simpa [D] using (eq r rp).fun_sub (weak_flux_jet lp hp (hp.trans rp))
  have K {r s:ℝ}(rp:H<r)(sp:H<s):D r=D s:=
    isOpen_Ioi.is_const_of_deriv_eq_zero (s:=Ioi H) isPreconnected_Ioi
      (fun t ht=>(Dj ht).differentiableAt.differentiableWithinAt) (fun t ht=>(Dj ht).deriv) rp sp
  have W:Tendsto (neutralFlux L H (weakPhi L H)) (𝓝[>] H) (𝓝 0):=by
    have C:ContinuousAt (fun r:ℝ=>(r^2-H^2)/(2*L)) H:=by fun_prop
    have T:Tendsto (fun r:ℝ=>(r^2-H^2)/(2*L)) (𝓝[>] H) (𝓝 0):=by simpa using C.tendsto.mono_left nhdsWithin_le_nhds
    apply T.congr'
    filter_upwards [self_mem_nhdsWithin] with r rp
    exact (weak_flux_exact lp hp (hp.trans rp)).symm
  have D0 {r:ℝ}(rp:H<r):D r=0:=by
    have T:Tendsto D (𝓝[>] H) (𝓝 (D r)):=by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin] with s sp;exact (K sp rp).symm
    exact tendsto_nhds_unique T (by simpa [D] using hor.sub W)
  have E(r:ℝ)(rp:H<r):deriv φ r=deriv (weakPhi L H) r:=by
    have C:=D0 rp
    unfold D neutralFlux at C
    have P:0<neutralVolume L r*lapse L H r:=by
      exact mul_pos (by unfold neutralVolume;positivity [hp.trans rp]) (neutral_lapse_positive lp hp rp)
    apply mul_left_cancel₀ P.ne'
    exact sub_eq_zero.mp C
  let D2:=fun r=>φ r-weakPhi L H r
  have D2j {r:ℝ}(rp:H<r):HasDerivAt D2 0 r:=by
    apply (((reg r rp).hasDerivAt).fun_sub (weak_phi_jet hp (hp.trans rp))).congr_deriv
    rw [E r rp,(weak_phi_jet hp (hp.trans rp)).deriv];ring
  have K2 {r s:ℝ}(rp:H<r)(sp:H<s):D2 r=D2 s:=
    isOpen_Ioi.is_const_of_deriv_eq_zero (s:=Ioi H) isPreconnected_Ioi
      (fun t ht=>(D2j ht).differentiableAt.differentiableWithinAt) (fun t ht=>(D2j ht).deriv) rp sp
  intro r rp
  have T:Tendsto D2 atTop (𝓝 (D2 r)):=by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop H] with s sp;exact (K2 sp rp).symm
  exact sub_eq_zero.mp (tendsto_nhds_unique T (by simpa [D2] using uv.sub (weak_UV L H)))
#print axioms original_neutral_weights
#print axioms weak_flux_exact
#print axioms weak_unique
end AdS5CFT4.Gauge.AxionPlasma
