import AdS5CFT4.Moduli.SpatialCircleEuclidean
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
/-! Actual Euclidean bare Einstein–Hilbert, Gibbons–Hawking and
flat-boundary-volume counterterm for either neutral cigar filling.
The radial integral and cutoff normal deformation are evaluated with
the literal original metric, not inferred from the known thermal
free energy. A common β×ℓ×V₂ coordinate volume can multiply both
fillings; its normalization is the same asymptotic conformal boundary.
No inner bolt boundary term on the smooth cigar. -/
noncomputable section
namespace AdS5CFT4.Moduli.SpatialCircle
open Real Matrix MeasureTheory Filter Set
open scoped Topology BigOperators Interval

def inducedDiag(L H r:ℝ)(i:Fin 4):ℝ:=eDiag L H r i.castSucc
def inducedMetric(L H r:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=diagonal (inducedDiag L H r)
def inducedD(L H r:ℝ)(i:Fin 4):ℝ:=eD L H r i.castSucc

/-- Actual outward unit-normal derivative of the induced metric /2. -/
def extrinsic(L H r:ℝ)(i:Fin 4):ℝ:=sqrt (F L H r)/2*inducedD L H r i

def extrinsicTrace(L H r:ℝ):ℝ:=∑i:Fin 4,extrinsic L H r i/inducedDiag L H r i

theorem actual_induced_derivative {L H r:ℝ}(lp:0<L)(hp:0<H)(hr:H<r)(i:Fin 4):
    HasDerivAt (fun t:ℝ=>inducedDiag L H t i) (inducedD L H r i) r:=
  actual_euclid_first lp hp hr i.castSucc

theorem induced_volume {L H r:ℝ}(lp:0<L)(hp:0<H)(hr:H<r):
    sqrt (inducedMetric L H r).det=(r/L)^3*sqrt (F L H r):=by
  have fp:=lapse_pos lp hp hr
  rw [inducedMetric,det_diagonal]
  norm_num [Fin.prod_univ_succ,inducedDiag,eDiag,DiagonalRadial.cigarG]
  have h:(r^2/L^2)*(r^2/L^2*((r^2/L^2)*F L H r))=((r/L)^3)^2*F L H r:=by ring
  rw [h,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (pow_nonneg (div_nonneg (hp.trans hr).le lp.le) _)]

theorem actual_extrinsic_trace {L H r:ℝ}(lp:0<L)(hp:0<H)(hr:H<r):
    extrinsicTrace L H r=3*sqrt (F L H r)/r+FD L H r/(2*sqrt (F L H r)):=by
  have fp:=lapse_pos lp hp hr
  have sp:=Real.sqrt_pos.mpr fp
  have hs:=Real.sq_sqrt fp.le
  norm_num [extrinsicTrace,extrinsic,inducedDiag,inducedD,eDiag,eD,
    DiagonalRadial.cigarG,DiagonalRadial.cigarD,Fin.sum_univ_succ]
  rw [←hs,Real.sqrt_sq sp.le]
  field_simp [lp.ne',(hp.trans hr).ne',sp.ne']
  <;>ring

def bulkDensity(L G H r:ℝ):ℝ:= -(eScalar L H r+12/L^2)*sqrt (eMetric L H r).det/(16*π*G)
def bulkAction(L G H R:ℝ):ℝ:=∫ r in H..R,bulkDensity L G H r

def gibbonsHawking(L G H R:ℝ):ℝ:=
  -sqrt (inducedMetric L H R).det*extrinsicTrace L H R/(8*π*G)

def counterterm(L G H R:ℝ):ℝ:=
  3*sqrt (inducedMetric L H R).det/(8*π*G*L)

def regulatedAction(L G H R:ℝ):ℝ:=
  bulkAction L G H R+gibbonsHawking L G H R+counterterm L G H R

theorem actual_bulk_integral {L G H R:ℝ}(lp:0<L)(hp:0<H)(gp:0<G)(hr:H<R):
    bulkAction L G H R=(R^4-H^4)/(8*π*G*L^5):=by
  unfold bulkAction
  have eq (t:ℝ)(ht:t∈Ioo H R):bulkDensity L G H t=(1/(2*π*G*L^5))*t^3:=by
    rw [bulkDensity,euclid_scalar lp hp ht.1,actual_volume lp hp ht.1]
    field_simp [lp.ne',gp.ne',pi_ne_zero]
    <;>ring
  rw [intervalIntegral.integral_congr_Ioo_of_le hr.le eq,intervalIntegral.integral_const_mul]
  rw [integral_pow]
  norm_num
  ring

theorem exact_GH {L G H R:ℝ}(lp:0<L)(hp:0<H)(gp:0<G)(hr:H<R):
    gibbonsHawking L G H R= -(4*R^4-2*H^4)/(8*π*G*L^5):=by
  have fp:=lapse_pos lp hp hr
  have sp:=Real.sqrt_pos.mpr fp
  rw [gibbonsHawking,induced_volume lp hp hr,actual_extrinsic_trace lp hp hr]
  have e:(R/L)^3*sqrt (F L H R)*(3*sqrt (F L H R)/R+FD L H R/(2*sqrt (F L H R)))=
      (4*R^4-2*H^4)/L^5:=by
    calc
      _=(R/L)^3*(3*F L H R/R+FD L H R/2):=by
        rw [←Real.sq_sqrt fp.le,Real.sqrt_sq sp.le]
        field_simp [sp.ne',(hp.trans hr).ne']
        <;>ring
      _=_:=by unfold F FD Black.lapse Black.lapseD;field_simp [lp.ne',(hp.trans hr).ne'];ring
  rw [neg_mul,e]
  ring

theorem exact_counterterm {L G H R:ℝ}(lp:0<L)(hp:0<H)(gp:0<G)(hr:H<R):
    counterterm L G H R=3*R^4*Black.wcut H R/(8*π*G*L^5):=by
  rw [counterterm,induced_volume lp hp hr,(Black.black_cutoff_jet lp hp hr).2.2.1]
  ring

theorem actual_action_cutoff {L G H R:ℝ}(lp:0<L)(hp:0<H)(gp:0<G)(hr:H<R):
    regulatedAction L G H R=H^4/(8*π*G*L^5)*(1-3/(1+Black.wcut H R)):=by
  rw [regulatedAction,actual_bulk_integral lp hp gp hr,exact_GH lp hp gp hr,
    exact_counterterm lp hp gp hr]
  have hw:=Black.wcut_pos hp hr
  have h4: H^4=R^4*(1-(Black.wcut H R)^2):=(Black.black_cutoff_jet lp hp hr).1
  rw [h4]
  field_simp [show 1+Black.wcut H R≠0 by positivity]
  <;>ring

/-- Renormalized Euclidean on-shell action density per common coordinate
time and all three spatial lengths; the answer follows from the genuine
cutoff action. -/
def fineAction(L G H:ℝ):ℝ:= -H^4/(16*π*G*L^5)

theorem action_uv {L G H:ℝ}(lp:0<L)(hp:0<H)(gp:0<G):
    Tendsto (regulatedAction L G H) atTop (𝓝 (fineAction L G H)):=by
  have hs:Tendsto (fun r:ℝ=>H/r) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
  have hw:Tendsto (Black.wcut H) atTop (𝓝 1):=by
    change Tendsto (fun r:ℝ=>sqrt (1-(H/r)^4)) _ _
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub (hs.pow 4)).sqrt
  have hc:ContinuousAt (fun w:ℝ=>H^4/(8*π*G*L^5)*(1-3/(1+w))) 1:=by
    fun_prop (disch := norm_num)
  have h:=hc.tendsto.comp hw
  have e:H^4/(8*π*G*L^5)*(1-3/(1+1))=fineAction L G H:=by unfold fineAction;ring
  rw [e] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop H] with R hr
  exact (actual_action_cutoff lp hp gp hr).symm

#print axioms actual_bulk_integral
#print axioms actual_action_cutoff
#print axioms action_uv
end AdS5CFT4.Moduli.SpatialCircle
