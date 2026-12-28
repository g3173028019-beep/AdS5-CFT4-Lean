import AdS5CFT4.Moduli.GlobalRNEuclidean
/-! Genuine finite-cutoff Euclidean bulk and Gibbons–Hawking action
from the positive-signature spherical D=5 metric and complex electric
field. The horizon is regular on the nonextremal branch, with beta
chosen separately. No thermodynamic energy or entropy used here. -/
noncomputable section
namespace AdS5CFT4.Moduli.Global.RN
open Real Matrix MeasureTheory Filter Set
open scoped Topology Interval BigOperators

def euclideanGram(L m a r:ℝ):Matrix (Fin 5) (Fin 5) ℝ:=
    diagonal ![lapse L m a r,(lapse L m a r)⁻¹,r^2,r^2,r^2]
def edgeCoeff(L m a r:ℝ):Fin 4→ℝ:=![lapse L m a r,r^2,r^2,r^2]
def edgeGram(L m a r:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=diagonal (edgeCoeff L m a r)
def euclideanK(L m a r:ℝ):ℝ:=sqrt (lapse L m a r)/2*∑i:Fin 4,
    deriv (fun u=>edgeCoeff L m a u i) r/edgeCoeff L m a r i

theorem actual_gram_volumes {L m a r:ℝ}(rp:0<r)(fp:0<lapse L m a r):
    sqrt (euclideanGram L m a r).det=r^3 ∧
    sqrt (edgeGram L m a r).det=sqrt (lapse L m a r)*r^3:=by
  have f:=actual_cutoff_lapse (L:=L) (m:=m) (a:=a) rp
  have J:=Global.determinants (m:=effectiveMass m a r) rp (f ▸ fp)
  have he:euclideanGram L m a r=Global.eGram L (effectiveMass m a r) r:=by
    unfold euclideanGram Global.eGram
    rw [f]
  have hb:edgeGram L m a r=Global.edgeGram L (effectiveMass m a r) r:=by
    unfold edgeGram edgeCoeff Global.edgeGram Global.edgeCoeff
    rw [f]
  rw [he,hb,f]
  exact J

theorem actual_GH_density {L m a r:ℝ}(rp:0<r)(fp:0<lapse L m a r):
    sqrt (edgeGram L m a r).det*euclideanK L m a r=
      r^3*Charge.jetF L m a r/2+3*r^2*lapse L m a r:=by
  have du:deriv (fun v:ℝ=>v^2) r=2*r:=by simpa using ((hasDerivAt_id r).pow 2).deriv
  rw [(actual_gram_volumes rp fp).2]
  simp [euclideanK,edgeCoeff,Fin.sum_univ_succ,(actual_lapse_jet L m a rp).deriv,du]
  have hs:=sq_sqrt fp.le
  field_simp [rp.ne',fp.ne']
  ring_nf
  rw [hs]
  ring

def originalEuclideanAction(L G β H a c:ℝ):ℝ:=
    -(β*(2*Real.pi^2))/(16*Real.pi*G)*
      (∫r in H..c,originalEDensity L (mass L H a) H a r*
        sqrt (euclideanGram L (mass L H a) a r).det)-
    (β*(2*Real.pi^2))/(8*Real.pi*G)*sqrt (edgeGram L (mass L H a) a c).det*
      euclideanK L (mass L H a) a c

def bulkPrimitive(L a r:ℝ):ℝ:= -2*r^4/L^2-2*qSq a/r^2

theorem actual_bulk_primitive {r:ℝ}(rp:0<r)(L a:ℝ):
    HasDerivAt (bulkPrimitive L a) (-8*r^3/L^2+4*qSq a/r^3) r:=by
  have J:=((((hasDerivAt_id r).pow 4).const_mul (-2)).div_const (L^2)).sub
    ((hasDerivAt_const r (2*qSq a)).div ((hasDerivAt_id r).pow 2) (pow_ne_zero _ rp.ne'))
  apply J.congr_deriv
  norm_num [Pi.pow_apply]
  field_simp [rp.ne'] <;>ring

theorem actual_finite_bulk {L H a c:ℝ}(Lp:0<L)(Hp:0<H)(hc:H<c)(h:0≤horizonBracket L H a):
    (∫r in H..c,originalEDensity L (mass L H a) H a r*
        sqrt (euclideanGram L (mass L H a) a r).det)=bulkPrimitive L a c-bulkPrimitive L a H:=by
  have C:ContinuousOn (fun r:ℝ=> -8*r^3/L^2+4*qSq a/r^3) (Icc H c):=by
    have C1:Continuous (fun r:ℝ=> -8*r^3/L^2):=by fun_prop
    have C2:Continuous (fun r:ℝ=>r^3):=by fun_prop
    exact C1.continuousOn.add ((continuous_const (y:=4*qSq a)).continuousOn.div C2.continuousOn
      (fun r hr=>pow_ne_zero _ (Hp.trans_le hr.1).ne'))
  calc
    _=∫r in H..c, -8*r^3/L^2+4*qSq a/r^3:=by
      apply intervalIntegral.integral_congr_Ioo_of_le hc.le
      intro r hr
      have rp:=Hp.trans hr.1
      have fp:=exterior_positive Lp Hp hr.1 h
      dsimp only
      rw [on_shell_density Lp rp fp,(actual_gram_volumes rp fp).1]
      field_simp [Lp.ne',rp.ne'] <;>ring
    _=_:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc.le
      (fun r hr=>(actual_bulk_primitive (Hp.trans_le hr.1) L a).continuousAt.continuousWithinAt)
      (fun r hr=>actual_bulk_primitive (Hp.trans hr.1) L a) (C.intervalIntegrable_of_Icc hc.le)

theorem exact_finite_euclidean {L G H a c:ℝ}(Lp:0<L)(Gp:0<G)(Hp:0<H)(hc:H<c)
    (h:0≤horizonBracket L H a)(β:ℝ):
    originalEuclideanAction L G β H a c=β*(2*Real.pi^2)/(8*Real.pi*G)*
        (-3*c^4/L^2-3*c^2+2*mass L H a-H^4/L^2-qSq a/H^2):=by
  unfold originalEuclideanAction
  rw [actual_finite_bulk Lp Hp hc h]
  have K:=actual_GH_density (Hp.trans hc) (exterior_positive Lp Hp hc h)
  rw [show β*(2*Real.pi^2)/(8*Real.pi*G)*sqrt (edgeGram L (mass L H a) a c).det*euclideanK L (mass L H a) a c=
    β*(2*Real.pi^2)/(8*Real.pi*G)*(sqrt (edgeGram L (mass L H a) a c).det*euclideanK L (mass L H a) a c) by ring,K]
  unfold bulkPrimitive lapse Charge.blackF Charge.jetF qSq
  field_simp [Lp.ne',Gp.ne',(Hp.trans hc).ne',Hp.ne',pi_ne_zero] <;>ring

#print axioms actual_gram_volumes
#print axioms actual_GH_density
#print axioms actual_finite_bulk
#print axioms exact_finite_euclidean
end AdS5CFT4.Moduli.Global.RN
