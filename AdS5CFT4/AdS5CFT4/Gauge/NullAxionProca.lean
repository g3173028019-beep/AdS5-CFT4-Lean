import AdS5CFT4.Gauge.NullAxionStueckelberg
/-! Actual reduced Lifshitz massive-vector equation and constant
scalar stationarity. Original KK kinetic term Z=S³ follows from
the EH curvature term (physical input Eq30 of 1105.0612).
The field strength, metric contractions, divergence and scalar
jets below are independent of the Lifshitz solution formulas. -/
noncomputable section
namespace AdS5CFT4.Gauge.NullAxion
open Real Matrix Filter Set
open scoped Topology
def A4(L S z:ℝ)(i:J):ℝ:=if i=1 then pot L S z else 0
def coordD4(f:ℝ→ℝ)(z:ℝ)(i:J):ℝ:=if i=0 then deriv f z else deriv (fun _:ℝ=>f z) 0
def F4(L S z:ℝ)(i j:J):ℝ:=
    coordD4 (fun t=>A4 L S t j) z i-coordD4 (fun t=>A4 L S t i) z j
theorem actual_pot_jet {L S z:ℝ}(hs:0<S)(hz:0<z):
    HasDerivAt (pot L S) (2*L^2/(S^2*z^3)) z:=by
  unfold pot
  apply ((hasDerivAt_const z (-L^2)).div
    ((hasDerivAt_pow 2 z).const_mul (S^2)) (mul_ne_zero (pow_ne_zero _ hs.ne') (pow_ne_zero _ hz.ne'))).congr_deriv
  field_simp [hs.ne',hz.ne'] <;>ring
theorem actual_F4 {L S z:ℝ}(hs:0<S)(hz:0<z)(i j:J):
    F4 L S z i j=2*L^2/(S^2*z^3)*
      ((if i=0 ∧ j=1 then 1 else 0)-(if j=0 ∧ i=1 then 1 else 0)):=by
  fin_cases i <;>fin_cases j <;>simp [F4,coordD4,A4,(actual_pot_jet hs hz).deriv]
def raisedA(L S z:ℝ)(i:J):ℝ:=∑j:J,inv4 L S z i j*A4 L S z j
def raisedF(L S z:ℝ)(i j:J):ℝ:=
    ∑u:J,∑v:J,inv4 L S z i u*inv4 L S z j v*F4 L S z u v
theorem actual_raisedA {L S z:ℝ}(hl:0<L)(hs:0<S)(hz:0<z)(i:J):
    raisedA L S z i=if i=1 then z^2/(S*L^2) else 0:=by
  fin_cases i <;>norm_num [raisedA,inv4,A4,pot,Fin.sum_univ_succ] <;>
    field_simp [hl.ne',hs.ne',hz.ne'] <;>ring
theorem actual_raisedF {L S z:ℝ}(hl:0<L)(hs:0<S)(hz:0<z)(i j:J):
    raisedF L S z i j= -2*z^3/(S^2*L^4)*
      ((if i=0 ∧ j=1 then 1 else 0)-(if j=0 ∧ i=1 then 1 else 0)):=by
  unfold raisedF
  simp_rw [actual_F4 hs hz]
  fin_cases i <;>fin_cases j <;>norm_num [inv4,Fin.sum_univ_succ] <;>
    field_simp [hl.ne',hs.ne',hz.ne'] <;>ring
def A2(L S z:ℝ):ℝ:=∑i:J,raisedA L S z i*A4 L S z i
def F2(L S z:ℝ):ℝ:=∑i:J,∑j:J,raisedF L S z i j*F4 L S z i j
theorem actual_invariants {L S z:ℝ}(hl:0<L)(hs:0<S)(hz:0<z):
    A2 L S z= -1/S^3 ∧ F2 L S z= -8/(S^4*L^2):=by
  unfold A2 F2
  simp_rw [actual_raisedA hl hs hz,actual_raisedF hl hs hz,actual_F4 hs hz]
  constructor <;>norm_num [A4,pot,Fin.sum_univ_succ] <;>
    field_simp [hl.ne',hs.ne',hz.ne'] <;>ring
def Fflux(L S z:ℝ)(i j:J):ℝ:=lowerVolume L S z*S^3*raisedF L S z i j
def Aflux(L S k φ z:ℝ)(i:J):ℝ:=lowerVolume L S z*W k φ*raisedA L S z i
theorem actual_Fflux {L S z:ℝ}(hl:0<L)(hs:0<S)(hz:0<z)(i j:J):
    Fflux L S z i j= -2*S^2*L/z^2*
      ((if i=0 ∧ j=1 then 1 else 0)-(if j=0 ∧ i=1 then 1 else 0)):=by
  unfold Fflux
  rw [actual_lower_volume hl hs hz,actual_raisedF hl hs hz]
  field_simp [hl.ne',hs.ne',hz.ne'] <;>ring
theorem Fflux_jet {L S z:ℝ}(hl:0<L)(hs:0<S)(hz:0<z)(j:J):
    HasDerivAt (fun t=>Fflux L S t 0 j) (if j=1 then 4*S^2*L/z^3 else 0) z:=by
  have E:=((hasDerivAt_const z (-2*S^2*L)).div (hasDerivAt_pow 2 z) (pow_ne_zero _ hz.ne')).mul_const
    (if j=1 then (1:ℝ) else 0)
  apply (E.congr_deriv (by split_ifs <;>field_simp [hz.ne'] <;>ring)).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hz] with r hr
  rw [actual_Fflux hl hs hr]
  simp
theorem actual_Proca {L S z k φ:ℝ}(hl:0<L)(hs:0<S)(hz:0<z)(hS:S^2=sourceQ L k φ)(j:J):
    (∑i:J,coordD4 (fun t=>Fflux L S t i j) z i)=Aflux L S k φ z j:=by
  unfold coordD4 Aflux
  rw [actual_lower_volume hl hs hz,actual_raisedA hl hs hz]
  norm_num [Fin.sum_univ_succ,(Fflux_jet hl hs hz j).deriv]
  have Q:W k φ=4*S^2/L^2:=(eq_div_iff (pow_ne_zero _ hl.ne')).mpr (actual_radius_equation hl hs hS)
  rw [Q]
  by_cases E:j=1
  · simp [E]
    field_simp [hl.ne',hs.ne',hz.ne'] <;>ring
  · simp [E]
theorem actual_Stueckelberg_divergence {L S z k φ:ℝ}(hl:0<L)(hs:0<S)(hz:0<z):
    (∑i:J,coordD4 (fun t=>Aflux L S k φ t i) z i)=0:=by
  have E:(fun t=>Aflux L S k φ t 0)=ᶠ[𝓝 z](fun _=>0):=by
    filter_upwards [eventually_gt_nhds hz] with t ht
    unfold Aflux
    rw [actual_raisedA hl hs ht]
    norm_num
  unfold coordD4
  norm_num [Fin.sum_univ_succ,E.deriv_eq]
def scalarDensity(L Fsq Asq k S φ:ℝ):ℝ:= -S^3*Fsq/4-W k φ*Asq/2-V L S k φ
theorem radius_jet {L S:ℝ}(hl:0<L)(hs:0<S)(Fsq Asq k φ:ℝ):
    HasDerivAt (fun t=>scalarDensity L Fsq Asq k t φ)
      (-3*S^2*Fsq/4+3*W k φ/(2*S^4)-12/(S^2*L^2)) S:=by
  have A:=((hasDerivAt_pow 3 S).mul_const (-Fsq/4))
  have B:=hasDerivAt_const S (-W k φ*Asq/2)
  have C:HasDerivAt (fun t:ℝ=>2*t^3) (2*(3*S^2)) S:=by
    exact (hasDerivAt_pow 3 S).const_mul 2
  have D:HasDerivAt (fun t:ℝ=>t*L^2) (L^2) S:=by
    simpa using (hasDerivAt_id' S).mul_const (L^2)
  have G:=((hasDerivAt_const S (W k φ)).div C (by positivity : 2*S^3≠0))
  have H:=((hasDerivAt_const S (12:ℝ)).div D (mul_ne_zero hs.ne' (pow_ne_zero _ hl.ne')))
  convert (((A.add B).sub G).add H) using 1
  · ext;unfold scalarDensity V;simp only [Pi.add_apply,Pi.sub_apply,Pi.div_apply];ring
  · field_simp [hs.ne',hl.ne'] <;>ring
theorem dilaton_jet(L Fsq Asq k S φ:ℝ):
    HasDerivAt (fun t=>scalarDensity L Fsq Asq k S t)
      (-W k φ*Asq-W k φ/S^3) φ:=by
  have A:=((hasDerivAt_exp (2*φ)).comp φ ((hasDerivAt_id' φ).const_mul 2)).const_mul (k^2)
  have B:= (A.mul_const (-Asq/2-1/(2*S^3))).add_const (-S^3*Fsq/4+12/(S*L^2))
  convert B using 1
  · ext;unfold scalarDensity V W;simp only [Function.comp_apply];ring
  · unfold W
    ring
theorem actual_scalar_stationarity {L S z k φ:ℝ}(hl:0<L)(hs:0<S)(hz:0<z)(hS:S^2=sourceQ L k φ):
    HasDerivAt (fun t=>scalarDensity L (F2 L S z) (A2 L S z) k t φ) 0 S ∧
      HasDerivAt (fun t=>scalarDensity L (F2 L S z) (A2 L S z) k S t) 0 φ:=by
  have E:=actual_invariants hl hs hz
  rw [E.1,E.2]
  constructor
  · apply (radius_jet hl hs (-8/(S^4*L^2)) (-1/S^3) k φ).congr_deriv
    have Q:W k φ=4*S^2/L^2:=(eq_div_iff (pow_ne_zero _ hl.ne')).mpr (actual_radius_equation hl hs hS)
    rw [Q]
    field_simp [hl.ne',hs.ne'] <;>ring
  · apply (dilaton_jet L (-8/(S^4*L^2)) (-1/S^3) k S φ).congr_deriv
    ring
#print axioms actual_F4
#print axioms actual_invariants
#print axioms actual_Proca
#print axioms actual_Stueckelberg_divergence
#print axioms actual_scalar_stationarity
end AdS5CFT4.Gauge.NullAxion
