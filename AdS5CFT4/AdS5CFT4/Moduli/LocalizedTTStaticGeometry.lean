import AdS5CFT4.Moduli.LocalizedWarpGeometry
import AdS5CFT4.Moduli.D3GlobalProfile
/-! Static Euclidean chart of the uniform Schwarzschild–AdS5 factor,
away from the smooth bolt f=0. The S³ metric is the same genuine round
graph metric already used in the sphere derivation. The actual jets
below are taken at the angular chart origin, not with flat S³. This
will serve as local geometric input to the static TT perturbation. -/
noncomputable section
namespace AdS5CFT4.Moduli.Localized.GL
open Localized.Ix
open scoped BigOperators

abbrev Idx:=Localized.Ix 3
open Localized

def diagMetric(u f:ℝ):Idx→Idx→ℝ
  | v,v=>f
  | r,r=>1/f
  | a i,a j=>δ i j*u^2
  | _,_=>0
def diagInverse(u f:ℝ):Idx→Idx→ℝ
  | v,v=>1/f
  | r,r=>f
  | a i,a j=>δ i j/u^2
  | _,_=>0
def diagMetricFull(u f:ℝ)(y:Ang 3):Idx→Idx→ℝ
  | a i,a j=>u^2*graphMetric y i j
  | i,j=>diagMetric u f i j

theorem diag_metric_origin(u f:ℝ)(i j:Idx):
    diagMetricFull u f 0 i j=diagMetric u f i j:=by
  cases i<;>cases j<;>simp [diagMetricFull,diagMetric,graphMetric,ysq]<;>ring
theorem diag_metric_angular_jet(u f:ℝ)(k:Fin 3)(i j:Idx):
    HasDerivAt (fun t=>diagMetricFull u f (ypath (0:Ang 3) k t) i j) 0 0:=by
  cases i<;>cases j<;>simp only [diagMetricFull]
  all_goals first
    | exact hasDerivAt_const _ _
    | skip
  rename_i i j
  have d:=graphMetric_jet (y:=(0:Ang 3)) (by simp [ysq]) k i j
  apply (d.const_mul (u^2)).congr_deriv
  rw [(graph_origin i j k).2,mul_zero]
theorem diag_actual_inverse {u f:ℝ}(up:0<u)(fp:0<f)(i j:Idx):
    sumIx (fun k=>diagInverse u f i k*diagMetric u f k j)=idMetric i j:=by
  cases i<;>cases j<;>simp [sumIx,diagInverse,diagMetric,idMetric,δ,ite_mul,mul_ite,ite_div,div_ite,
    Finset.sum_ite_eq,Finset.sum_ite_eq']
  all_goals try split_ifs
  all_goals try simp_all
  all_goals field_simp [up.ne',fp.ne']

def diagMetricD(u f df:ℝ):Idx→Idx→ℝ
  | v,v=>df
  | r,r=> -df/f^2
  | a i,a j=>δ i j*2*u
  | _,_=>0
theorem diag_metric_jet {F:ℝ→ℝ}{u df:ℝ}(fp:0<F u)(d:HasDerivAt F df u)(i j:Idx):
    HasDerivAt (fun t=>diagMetric t (F t) i j) (diagMetricD u (F u) df i j) u:=by
  cases i<;>cases j<;>simp only [diagMetric,diagMetricD]
  all_goals first
    | exact d
    | exact hasDerivAt_const _ _
    | exact (hasDerivAt_const u (1:ℝ)).div d fp.ne' |>.congr_deriv (by ring)
    | skip
  apply ((hasDerivAt_pow 2 u).const_mul _).congr_deriv
  norm_num;ring

def diagSymbols(u f df:ℝ):Idx→Idx→Idx→ℝ
  | v,r,v|v,v,r=>df/(2*f)
  | r,v,v=> -f*df/2
  | r,r,r=> -df/(2*f)
  | r,a i,a j=> -f*u*δ i j
  | a i,r,a j|a i,a j,r=>δ i j/u
  | _,_,_=>0
def diagConnection(F:ℝ→ℝ)(u:ℝ)(k i j:Idx):ℝ:=
  sumIx (fun p=>diagInverse u (F u) k p/2*(
    partialR i (fun t=>diagMetric t (F t) p j) u+
    partialR j (fun t=>diagMetric t (F t) p i) u-
    partialR p (fun t=>diagMetric t (F t) i j) u))
theorem diag_actual_connection {F:ℝ→ℝ}{u df:ℝ}(up:0<u)(fp:0<F u)
    (d:HasDerivAt F df u)(k i j:Idx):
    diagConnection F u k i j=diagSymbols u (F u) df k i j:=by
  unfold diagConnection partialR
  have h(a b:Idx):deriv (fun t=>diagMetric t (F t) a b) u=
      diagMetricD u (F u) df a b:=(diag_metric_jet fp d a b).deriv
  simp only [h]
  cases k<;>cases i<;>cases j<;>simp [diagSymbols,diagInverse,diagMetricD,sumIx,δ,
    ite_mul,mul_ite,ite_div,div_ite,Finset.sum_ite_eq,Finset.sum_ite_eq']
  all_goals try split_ifs
  all_goals try simp_all
  all_goals field_simp [up.ne',fp.ne'] <;>ring

theorem exterior_lapse_pos {L H u:ℝ}(lp:0<L)(hp:0<H)(up:H<u):
    0<Global.F L (Global.mass L H) u:=by
  have uu:0<u:=hp.trans up
  have e:Global.F L (Global.mass L H) u =
      (u^2-H^2)*(1+(u^2+H^2)/L^2)/u^2:=by
    unfold Global.F Global.mass
    field_simp [lp.ne',uu.ne'];ring
  rw [e]
  exact div_pos (mul_pos (by nlinarith [mul_pos (sub_pos.mpr up) (show 0<u+H by positivity)]) (by positivity)) (by positivity)
theorem uniform_static_connection {L H u:ℝ}(lp:0<L)(hp:0<H)(up:H<u)(k i j:Idx):
    diagConnection (Global.F L (Global.mass L H)) u k i j=
      diagSymbols u (Global.F L (Global.mass L H) u) (Global.FD L (Global.mass L H) u) k i j:=
  diag_actual_connection (hp.trans up) (exterior_lapse_pos lp hp up) (Global.dF _ _ (hp.trans up)) _ _ _
#print axioms uniform_static_connection
#print axioms diag_metric_angular_jet
end AdS5CFT4.Moduli.Localized.GL
