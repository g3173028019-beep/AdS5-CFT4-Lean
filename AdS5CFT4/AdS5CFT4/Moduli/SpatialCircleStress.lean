import AdS5CFT4.Moduli.SpatialCircleAction
import AdS5CFT4.Moduli.D3BoundaryFluid
/-! Brown–York stress of the actual Lorentzian neutral soliton.
Outward radial unit normal is √F∂r; the fourth direction caps in
space, not time. The divergent pieces cancel using the same flat
counterterm as the independently checked black membrane.
Thus the temporal energy is negative, the circle pressure negative
and the two noncompact pressures positive. Sign and normalization
are read from the literal metric derivatives, not fitted thermodynamics. -/
noncomputable section
namespace AdS5CFT4.Moduli.SpatialCircle
open Real Filter Set
open scoped Topology BigOperators

def lDiag(L H r:ℝ)(i:Fin 4):ℝ:=metricDiag L H r i.castSucc
def lD(L H r:ℝ)(i:Fin 4):ℝ:=metricD L H r i.castSucc
def lK(L H r:ℝ)(i:Fin 4):ℝ:=sqrt (F L H r)/2*lD L H r i
def lTrace(L H r:ℝ):ℝ:=∑i:Fin 4,lK L H r i/lDiag L H r i

theorem l_trace_is_euclidean (L H r:ℝ):
    lTrace L H r=extrinsicTrace L H r:=by
  unfold lTrace extrinsicTrace
  apply Finset.sum_congr rfl
  intro i hi
  unfold lK lD lDiag extrinsic inducedD inducedDiag
  rw [(euclid_lorentz_sign L H r i.castSucc).1,(euclid_lorentz_sign L H r i.castSucc).2.1]
  split_ifs <;> ring

def solitonStress(L H G r:ℝ)(i:Fin 4):ℝ:=
  (r/L)^2*(-lK L H r i+(lTrace L H r-3/L)*lDiag L H r i)/(8*π*G)

private def sigma(i:Fin 4):ℝ:=if i=0 then -1 else 1

theorem soliton_cutoff {L H G r:ℝ}(lp:0<L)(hp:0<H)(gp:0<G)(hr:H<r)(i:Fin 4):
    let w:=Black.wcut H r
    solitonStress L H G r i =
      if i=3 then -(3*H^4/(8*π*G*L^5))*(w^2/(1+w))
      else sigma i*(H^4/(8*π*G*L^5))*((2-w)/(w*(1+w))):=by
  have rp:=hp.trans hr
  let w:=Black.wcut H r
  have wp:0<w:=Black.wcut_pos hp hr
  obtain ⟨h4,hf,hs,hd⟩:=Black.black_cutoff_jet lp hp hr
  change H^4=r^4*(1-w^2) at h4
  change F L H r=(r/L*w)^2 at hf
  change sqrt (F L H r)=r/L*w at hs
  change FD L H r=(2*r/L^2)*(2-w^2) at hd
  rw [solitonStress,l_trace_is_euclidean,actual_extrinsic_trace lp hp hr]
  fin_cases i <;>
    norm_num [sigma,lK,lD,lDiag,metricDiag,metricD,
      AdS5CFT4.SUSY.SpatialSoliton.gDiag,AdS5CFT4.SUSY.SpatialSoliton.dgDiag]
  all_goals rw [hs,hd]
  all_goals try rw [hf]
  all_goals rw [show Black.wcut H r=w by rfl,h4]
  all_goals field_simp [lp.ne',rp.ne',gp.ne',pi_ne_zero,wp.ne',show 1+w≠0 by positivity]
  all_goals ring

theorem double_wick_stress {L H G r:ℝ}(lp:0<L)(hp:0<H)(gp:0<G)(hr:H<r):
    solitonStress L H G r 0 = -Black.stressB L H G r (.y 0) (.y 0) ∧
    solitonStress L H G r 1 = Black.stressB L H G r (.y 0) (.y 0) ∧
    solitonStress L H G r 2 = Black.stressB L H G r (.y 0) (.y 0) ∧
    solitonStress L H G r 3 = -Black.stressB L H G r .t .t:=by
  obtain ⟨bt,bs⟩:=Black.actual_cutoff_stress lp hp gp hr
  rw [soliton_cutoff lp hp gp hr 0,soliton_cutoff lp hp gp hr 1,
    soliton_cutoff lp hp gp hr 2,soliton_cutoff lp hp gp hr 3,bt,bs]
  norm_num [sigma]
  <;>ring

/-- Genuine UV component limits and the negative soliton vacuum
density. The free-energy and Brown–York energy agree independently. -/
theorem soliton_uv {L H G:ℝ}(lp:0<L)(hp:0<H)(gp:0<G):
    Tendsto (fun r=>solitonStress L H G r 0) atTop (𝓝 (fineAction L G H)) ∧
    Tendsto (fun r=>solitonStress L H G r 1) atTop (𝓝 (Black.pressure L H G)) ∧
    Tendsto (fun r=>solitonStress L H G r 2) atTop (𝓝 (Black.pressure L H G)) ∧
    Tendsto (fun r=>solitonStress L H G r 3) atTop (𝓝 (-(Black.energy L H G))):=by
  obtain ⟨bt,bs⟩:=Black.stress_uv lp hp gp
  have e: fineAction L G H= -(Black.pressure L H G):=by unfold fineAction Black.pressure;ring
  rw [e]
  refine ⟨?_,?_,?_,?_⟩
  · apply ((bs 0).neg).congr'
    filter_upwards [eventually_gt_atTop H] with r hr
    exact (double_wick_stress lp hp gp hr).1.symm
  · apply (bs 0).congr'
    filter_upwards [eventually_gt_atTop H] with r hr
    exact (double_wick_stress lp hp gp hr).2.1.symm
  · apply (bs 0).congr'
    filter_upwards [eventually_gt_atTop H] with r hr
    exact (double_wick_stress lp hp gp hr).2.2.1.symm
  · apply bt.neg.congr'
    filter_upwards [eventually_gt_atTop H] with r hr
    exact (double_wick_stress lp hp gp hr).2.2.2.symm

theorem renormalized_trace (L H G:ℝ):
    -(fineAction L G H)+2*Black.pressure L H G-Black.energy L H G=0:=by
  unfold fineAction Black.energy Black.pressure
  ring

#print axioms soliton_cutoff
#print axioms soliton_uv
end AdS5CFT4.Moduli.SpatialCircle
