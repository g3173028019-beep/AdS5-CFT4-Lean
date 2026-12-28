import AdS5CFT4.Moduli.LocalizedSphere8
/-! The independent ten-dimensional asymptotically flat
Schwarzschild–Tangherlini thermodynamic comparator, with actual
S⁸ area, surface-gravity temperature and flat-reference Brown–York
radial mass. This is the leading local model for a small horizon
localized near a point of the AdS₅×S⁵ background, not the full
localized IIB solution or proof that that branch exists. -/
noncomputable section
namespace AdS5CFT4.Moduli.Localized
open Real Matrix Filter Set MeasureTheory
open scoped Topology BigOperators

def omega8:ℝ:=sphere8Measure.real univ
theorem omega8_exact:omega8=32*π^4/105:=sphere8_area
theorem omega8_pos:0<omega8:=by rw [omega8_exact];positivity

def lapse(H r:ℝ):ℝ:=1-H^7/r^7
def lapseD(H r:ℝ):ℝ:=7*H^7/r^8
def lapseDD(H r:ℝ):ℝ:= -56*H^7/r^9
theorem lapse_jet {r:ℝ}(rp:0<r)(H:ℝ):HasDerivAt (lapse H) (lapseD H r) r:=by
  apply (((hasDerivAt_const r (H^7)).div (hasDerivAt_pow 7 r) (pow_ne_zero _ rp.ne')).const_sub 1).congr_deriv
  unfold lapseD
  field_simp [rp.ne'];ring
theorem lapse_second {r:ℝ}(rp:0<r)(H:ℝ):HasDerivAt (lapseD H) (lapseDD H r) r:=by
  apply ((hasDerivAt_const r (7*H^7)).div (hasDerivAt_pow 8 r) (pow_ne_zero _ rp.ne')).congr_deriv
  unfold lapseDD
  field_simp [rp.ne'];ring
theorem at_horizon {H:ℝ}(hp:0<H):lapse H H=0∧lapseD H H=7/H:=by
  unfold lapse lapseD
  field_simp [hp.ne']
  <;>simp
theorem exterior_pos {H r:ℝ}(hp:0<H)(hr:H<r):0<lapse H r:=by
  have rp:=hp.trans hr
  have p:0<H/r:=div_pos hp rp
  have l:H/r<1:=(div_lt_one rp).mpr hr
  unfold lapse
  rw [←div_pow]
  exact sub_pos.mpr (pow_lt_one₀ p.le l (by decide:7≠0))

def angularGram(r:ℝ):Matrix (Fin 8) (Fin 8) ℝ:=(r^2)•1
def horizonArea(r:ℝ):ℝ:=omega8*sqrt (angularGram r).det
theorem measured_horizonArea {r:ℝ}(rp:0<r):horizonArea r=omega8*r^8:=by
  unfold horizonArea angularGram
  rw [Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin,←pow_mul,
    show 2*8=16 by decide,show r^16=(r^8)^2 by ring,sqrt_sq (by positivity)]
def entropy(G H:ℝ):ℝ:=horizonArea H/(4*G)
def temperature(H:ℝ):ℝ:=7/(4*π*H)
def surfaceGravity(H:ℝ):ℝ:=lapseD H H/2
theorem horizon_temperature {H:ℝ}(hp:0<H):
    temperature H=surfaceGravity H/(2*π):=by
  unfold surfaceGravity temperature
  rw [(at_horizon hp).2]
  ring

def normalExtrinsic(r f:ℝ):Matrix (Fin 8) (Fin 8) ℝ:=fun i j=>
  sqrt f/2*deriv (fun s=>angularGram s i j) r
def inverseAngular(r:ℝ):Matrix (Fin 8) (Fin 8) ℝ:=(1/r^2)•1
def measuredCurv(r f:ℝ):ℝ:=∑i:Fin 8,∑j:Fin 8,inverseAngular r i j*normalExtrinsic r f j i

theorem angularMetric_jet(r:ℝ)(i j:Fin 8):
    HasDerivAt (fun s=>angularGram s i j) (2*r*(if i=j then 1 else 0)) r:=by
  have e:(fun s:ℝ=>angularGram s i j)=fun s=>s^2*(if i=j then 1 else 0):=by funext s;simp [angularGram,Matrix.one_apply]
  rw [e]
  apply ((hasDerivAt_pow 2 r).mul_const _).congr_deriv
  norm_num

theorem actual_normalExtrinsic(r f:ℝ)(i j:Fin 8):
    normalExtrinsic r f i j=sqrt f*r*(if i=j then 1 else 0):=by
  unfold normalExtrinsic;rw [(angularMetric_jet r i j).deriv]
  ring
theorem actual_measuredCurv {r:ℝ}(rp:0<r)(f:ℝ):measuredCurv r f=8*sqrt f/r:=by
  unfold measuredCurv inverseAngular
  simp_rw [actual_normalExtrinsic,Matrix.smul_apply,Matrix.one_apply]
  simp [ite_mul,mul_ite,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.sum_const]
  field_simp [rp.ne']

def flatBYEnergy(G H r:ℝ):ℝ:=horizonArea r*(measuredCurv r 1-measuredCurv r (lapse H r))/(8*π*G)
theorem measured_BYEnergy {H r:ℝ}(hp:0<H)(hr:H<r)(G:ℝ):
    flatBYEnergy G H r=omega8/(π*G)*r^7*(1-sqrt (lapse H r)):=by
  have rp:=hp.trans hr
  unfold flatBYEnergy
  rw [measured_horizonArea rp,actual_measuredCurv rp,actual_measuredCurv rp,sqrt_one]
  by_cases h:G=0
  · simp [h]
  · field_simp [rp.ne',h,pi_ne_zero]
theorem rationalize_BY {H r:ℝ}(hp:0<H)(hr:H<r):
    r^7*(1-sqrt (lapse H r))=H^7/(1+sqrt (lapse H r)):=by
  have rp:=hp.trans hr
  have ne:0<1+sqrt (lapse H r):=by positivity
  apply (eq_div_iff ne.ne').mpr
  calc
    _=r^7*(1-(sqrt (lapse H r))^2):=by ring
    _=H^7:=by
      rw [sq_sqrt (exterior_pos hp hr).le]
      unfold lapse;field_simp [rp.ne'];ring

def flatMass(G H:ℝ):ℝ:=omega8*H^7/(2*π*G)
theorem lapse_atTop(H:ℝ):Tendsto (lapse H) atTop (𝓝 1):=by
  have e:Tendsto (fun r:ℝ=>H^7/r^7) atTop (𝓝 0):=by
    have h:=((tendsto_inv_atTop_zero:Tendsto (fun r:ℝ=>r⁻¹) atTop (𝓝 0)).pow 7).const_mul (H^7)
    simpa [div_eq_mul_inv,inv_pow] using h
  change Tendsto (fun r:ℝ=>1-H^7/r^7) atTop (𝓝 1)
  simpa using e.const_sub 1
theorem actual_flat_ADM {H:ℝ}(hp:0<H)(G:ℝ):
    Tendsto (flatBYEnergy G H) atTop (𝓝 (flatMass G H)):=by
  have e:Tendsto (fun r=>sqrt (lapse H r)) atTop (𝓝 1):=by
    simpa only [Function.comp_def,sqrt_one] using continuous_sqrt.continuousAt.tendsto.comp (lapse_atTop H)
  have h:Tendsto (fun r:ℝ=>H^7) atTop (𝓝 (H^7)):=tendsto_const_nhds
  have ee:=(h.div (e.const_add 1) (by norm_num : (1+1:ℝ)≠0)).const_mul (omega8/(π*G))
  have L:Tendsto (fun r:ℝ=>omega8/(π*G)*(H^7/(1+sqrt (lapse H r)))) atTop (𝓝 (flatMass G H)):=by
    have val:omega8/(π*G)*(H^7/(1+1))=flatMass G H:=by unfold flatMass;ring
    rw [←val]
    exact ee
  apply L.congr'
  filter_upwards [eventually_gt_atTop H] with r hr
  rw [measured_BYEnergy hp hr,←rationalize_BY hp hr]
  ring
theorem true_first_law {G H:ℝ}(gp:0<G)(hp:0<H):
    deriv (flatMass G) H=temperature H*deriv (entropy G) H:=by
  have m:HasDerivAt (flatMass G) (omega8*7*H^6/(2*π*G)) H:=by
    apply (((hasDerivAt_pow 7 H).const_mul omega8).div_const (2*π*G)).congr_deriv
    norm_num;ring
  have e:(entropy G)=ᶠ[𝓝 H] fun H=>omega8*H^8/(4*G):=by
    filter_upwards [eventually_gt_nhds hp] with R rp
    unfold entropy;rw [measured_horizonArea rp]
  have d:HasDerivAt (entropy G) (omega8*8*H^7/(4*G)) H:=by
    have j:=(((hasDerivAt_pow 8 H).const_mul omega8).div_const (4*G)).congr_deriv
      (show omega8*(8*H^7)/(4*G)=omega8*8*H^7/(4*G) by ring)
    exact j.congr_of_eventuallyEq e
  rw [m.deriv,d.deriv]
  unfold temperature
  field_simp [gp.ne',hp.ne',pi_ne_zero];ring

#print axioms measured_horizonArea
#print axioms actual_measuredCurv
#print axioms actual_flat_ADM
#print axioms true_first_law
end AdS5CFT4.Moduli.Localized
