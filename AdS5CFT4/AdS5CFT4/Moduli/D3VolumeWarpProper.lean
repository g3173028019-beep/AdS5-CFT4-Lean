import AdS5CFT4.Moduli.D3VolumeWarpFullMetric
import Mathlib.Analysis.Calculus.Deriv.Inverse
/-! Genuine global proper Einstein-frame radius for the original full
D3 harmonic trajectory. Its primitive is defined via the actual
positive metric lapse. Strict monotonicity and surjectivity onto ℝ
give a continuous, actually differentiable inverse, so first-order
flow identities in r are promoted to genuine proper-coordinate
solutions of all selected 10d metric equations. -/
noncomputable section
namespace AdS5CFT4.Moduli.VolumeWarp
open Real Set Filter MeasureTheory
open scoped Topology Interval

def fullProper(L r:ℝ):ℝ:=∫t in L..r,properSlope L t
theorem properSlope_cont {L r:ℝ}(lp:0<L)(rp:0<r):ContinuousAt (properSlope L) r:=by
  unfold properSlope
  exact ((continuousAt_const (x:=r) (y:=L)).div continuous_id.continuousAt rp.ne').mul
    (Real.continuous_exp.continuousAt.comp (((fullU_jet lp rp).continuousAt.const_mul 8).div_const 3))
theorem fullProper_jet {L r:ℝ}(lp:0<L)(rp:0<r):
    HasDerivAt (fullProper L) (properSlope L r) r:=by
  have mi:Measurable (properSlope L):=by unfold properSlope fullU;fun_prop
  have ii:IntervalIntegrable (properSlope L) volume L r:=by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    exact (properSlope_cont lp ((lt_min lp rp).trans_le ht.1)).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right ii mi.stronglyMeasurable.stronglyMeasurableAtFilter
    (properSlope_cont lp rp)
theorem fullProper_strict {L:ℝ}(lp:0<L):StrictMonoOn (fullProper L) (Ioi 0):=by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · intro r hr;exact (fullProper_jet lp hr).continuousAt.continuousWithinAt
  · intro r hr
    have rp:0<r:=interior_subset hr
    rw [(fullProper_jet lp rp).deriv]
    exact properSlope_pos lp rp
theorem properSlope_ge {L r:ℝ}(lp:0<L)(rp:0<r):L/r≤properSlope L r:=by
  unfold properSlope
  have e:1≤exp (8*fullU L r/3):=one_le_exp_iff.mpr (by positivity [fullU_nonneg lp rp])
  exact le_mul_of_one_le_right (by positivity) e

def logBaseline(L r:ℝ):ℝ:=L*log (r/L)
theorem logBaseline_jet {L r:ℝ}(lp:0<L)(rp:0<r):HasDerivAt (logBaseline L) (L/r) r:=by
  have d:=(((hasDerivAt_id r).div_const L).log (show r/L≠0 by positivity)).const_mul L
  apply d.congr_deriv
  simp only [id_eq]
  field_simp [lp.ne',rp.ne']
theorem proper_log_monotone {L:ℝ}(lp:0<L):
    MonotoneOn (fun r=>fullProper L r-logBaseline L r) (Ioi 0):=by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi _)
  · intro r hr;exact ((fullProper_jet lp hr).sub (logBaseline_jet lp hr)).continuousAt.continuousWithinAt
  · intro r hr
    have rp:0<r:=interior_subset hr
    exact ((fullProper_jet lp rp).sub (logBaseline_jet lp rp)).differentiableAt.differentiableWithinAt
  · intro r hr
    have rp:0<r:=interior_subset hr
    change 0≤deriv (fullProper L-logBaseline L) r
    rw [((fullProper_jet lp rp).sub (logBaseline_jet lp rp)).deriv]
    exact sub_nonneg.mpr (properSlope_ge lp rp)
theorem log_baseline_L {L:ℝ}(lp:0<L):logBaseline L L=0:=by simp [logBaseline,lp.ne']
theorem proper_L(L:ℝ):fullProper L L=0:=by simp [fullProper]
theorem proper_beyond_log {L r:ℝ}(lp:0<L)(rp:0<r):
    (r≤L→fullProper L r≤logBaseline L r)∧(L≤r→logBaseline L r≤fullProper L r):=by
  have m:=proper_log_monotone lp
  constructor
  · intro h
    have e:=m rp lp h
    dsimp only at e
    rw [log_baseline_L lp,proper_L] at e
    linarith
  · intro h
    have e:=m lp rp h
    dsimp only at e
    rw [log_baseline_L lp,proper_L] at e
    linarith

theorem proper_surj {L:ℝ}(lp:0<L)(y:ℝ):∃r>0,fullProper L r=y:=by
  let a:=L*exp (-(|y|+1)/L)
  let b:=L*exp ((|y|+1)/L)
  have ap:0<a:=by dsimp [a];positivity
  have bp:0<b:=by dsimp [b];positivity
  have al:a≤L:=by
    dsimp [a]
    have h:exp (-(|y|+1)/L)≤1:=exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) lp.le)
    exact mul_le_of_le_one_right lp.le h
  have lb:L≤b:=by
    dsimp [b]
    apply le_mul_of_one_le_right lp.le
    exact one_le_exp_iff.mpr (by positivity)
  have baseA:logBaseline L a= -(|y|+1):=by
    unfold logBaseline
    dsimp [a]
    rw [mul_div_cancel_left₀ _ lp.ne',log_exp];field_simp [lp.ne']
  have baseB:logBaseline L b= |y|+1:=by
    unfold logBaseline
    dsimp [b]
    rw [mul_div_cancel_left₀ _ lp.ne',log_exp];field_simp [lp.ne']
  have ha:fullProper L a<y:=by
    have z:fullProper L a≤logBaseline L a:=(proper_beyond_log lp ap).1 al
    rw [baseA] at z;linarith [neg_abs_le y]
  have hb:y<fullProper L b:=by
    have z:logBaseline L b≤fullProper L b:=(proper_beyond_log lp bp).2 lb
    rw [baseB] at z;linarith [le_abs_self y]
  have c:ContinuousOn (fullProper L) (Icc a b):=fun t ht=>(fullProper_jet lp (ap.trans_le ht.1)).continuousAt.continuousWithinAt
  obtain ⟨r,hr,e⟩:=intermediate_value_Icc (al.trans lb) c ⟨ha.le,hb.le⟩
  exact ⟨r,ap.trans_le hr.1,e⟩

def properInv(L y:ℝ):ℝ:=if h:0<L then Classical.choose (proper_surj h y) else 0
theorem inv_spec {L:ℝ}(lp:0<L)(y:ℝ):0<properInv L y∧fullProper L (properInv L y)=y:=by
  unfold properInv;rw [dif_pos lp];exact Classical.choose_spec (proper_surj lp y)
theorem inv_cont {L:ℝ}(lp:0<L)(u:ℝ):ContinuousAt (properInv L) u:=by
  have x:=inv_spec lp u
  let S:=fullProper_strict lp
  apply tendsto_order.2
  constructor
  · intro b hb
    let c:ℝ:=(max b 0+properInv L u)/2
    have m:max b 0<properInv L u:=max_lt_iff.mpr ⟨hb,x.1⟩
    have cp:0<c:=by dsimp [c];linarith [le_max_right b 0,x.1]
    have cu:c<properInv L u:=by dsimp [c];linarith
    have bc:b<c:=by dsimp [c];linarith [le_max_left b 0]
    have lc:fullProper L c<u:=by rw [←x.2];exact S cp x.1 cu
    filter_upwards [eventually_gt_nhds lc] with v hv
    have xv:=inv_spec lp v
    have cb:c<properInv L v:=(S.lt_iff_lt cp xv.1).mp (by change fullProper L c<fullProper L (properInv L v);rw [xv.2];exact hv)
    exact bc.trans cb
  · intro b hb
    let c:ℝ:=(b+properInv L u)/2
    have cu:properInv L u<c:=by dsimp [c];linarith
    have cp:0<c:=x.1.trans cu
    have cb:c<b:=by dsimp [c];linarith
    have lc:u<fullProper L c:=by rw [←x.2];exact S x.1 cp cu
    filter_upwards [eventually_lt_nhds lc] with v hv
    have xv:=inv_spec lp v
    have cv:properInv L v<c:=(S.lt_iff_lt xv.1 cp).mp (by change fullProper L (properInv L v)<fullProper L c;rw [xv.2];exact hv)
    exact cv.trans cb
theorem inv_jet {L:ℝ}(lp:0<L)(u:ℝ):
    HasDerivAt (properInv L) (properSlope L (properInv L u))⁻¹ u:=by
  have x:=inv_spec lp u
  have e:∀ᶠ v in 𝓝 u,fullProper L (properInv L v)=v:=Filter.Eventually.of_forall (fun v=>(inv_spec lp v).2)
  exact HasDerivAt.of_local_left_inverse (inv_cont lp u) (fullProper_jet lp x.1)
    (properSlope_pos lp x.1).ne' e

def properU(L y:ℝ):ℝ:=fullU L (properInv L y)
def properA(L y:ℝ):ℝ:=fullA L (properInv L y)
theorem properU_jet {L:ℝ}(lp:0<L)(y:ℝ):
    HasDerivAt (properU L) (Uflow L (properU L y)) y:=by
  have x:=inv_spec lp y
  apply ((fullU_jet lp x.1).comp y (inv_jet lp y)).congr_deriv
  rw [(fullD3_flow lp x.1).1]
  unfold properU
  field_simp [(properSlope_pos lp x.1).ne']
theorem properA_jet {L:ℝ}(lp:0<L)(y:ℝ):
    HasDerivAt (properA L) (Aflow L (properU L y)) y:=by
  have x:=inv_spec lp y
  apply ((fullA_jet lp x.1).comp y (inv_jet lp y)).congr_deriv
  rw [(fullD3_flow lp x.1).2]
  unfold properU
  field_simp [(properSlope_pos lp x.1).ne']

theorem proper_D3_exact_IIB {L:ℝ}(lp:0<L)(y:ℝ):
    physicalEinsteinEq L (properA L) (properU L) y:=by
  have j:=any_actual_first_order_trajectory (properA_jet lp y) (properU_jet lp y)
  exact (physical_reduction_iff lp (show y-1<y by linarith) (fun t _=>properA_jet lp t)
    (fun t _=>properU_jet lp t) j.1 j.2.1).mpr j.2.2
#print axioms fullProper_jet
#print axioms inv_jet
#print axioms proper_D3_exact_IIB
end AdS5CFT4.Moduli.VolumeWarp
