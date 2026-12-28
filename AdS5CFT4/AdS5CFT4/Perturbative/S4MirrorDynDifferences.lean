import AdS5CFT4.Perturbative.S4MirrorDynReadout
import AdS5CFT4.Perturbative.S4MirrorCentralSum
/-! Exact rational trace readout takes a first difference and a
remaining known kinematic boundary term. This is obtained from the
actual inverse-factor and cubic-coefficient certificates; no assumption
of pairwise or all-sector dynamical-pole cancellation is used. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.S4Mirror
open Complex Finset
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
def dynH(q:ℂ):ℂ:=
  245*q*(4865*q^2+2911)/(8856*denG q)+5*q*(163975*q^2+569549)/(8856*denH q)
def dynJ(q:ℂ):ℂ:=
    410*(560*q^2+560*q+113)/(3*denB q^4)
    -5*(980*q^2+980*q+36587)/(108*denB q^2)
    +5*(1610*q^2+1610*q+263)/(72*denB q)
    +5*(18270*q^2+18270*q+7351)/(3*denB q^3)
def scaleQ(q:ℂ):ℂ:=q*(q+1)/(35^4*8575^2)
def clearedPlus(q:ℂ):ℂ:=
  scaleQ q*(
    denB q^4*(
      245*(q+1)*(4865*(q+1)^2+2911)/8856*denG q*denH q*denH (q+1)
      +5*(q+1)*(163975*(q+1)^2+569549)/8856*denG q*denH q*denG (q+1)
      -245*q*(4865*q^2+2911)/8856*denH q*denG (q+1)*denH (q+1)
      -5*q*(163975*q^2+569549)/8856*denG q*denG (q+1)*denH (q+1))
    +denG q*denH q*denG (q+1)*denH (q+1)*(
      410*(560*q^2+560*q+113)/3
      -5*(980*q^2+980*q+36587)/108*denB q^2
      +5*(1610*q^2+1610*q+263)/72*denB q^3
      +5*(18270*q^2+18270*q+7351)/3*denB q))
theorem coefficient_readout(q:ℂ):32*q^2*((12/35:ℂ)*(dynStage7 q).c3)=I*clearedPlus q:=by
  unfold dynStage7 clearedPlus scaleQ denB denH denG
  ring
theorem plusDen_factored(q:ℂ):plusDen q=
    scaleQ q*denB q^4*denG q*denH q*denG (q+1)*denH (q+1):=by
  unfold plusDen scaleQ
  rw [dynD_den_factor,dynLden,dynM_den_factor,dynR_den_factor]
  ring
theorem cleared_identity(q:ℝ):clearedPlus q=
    plusDen q*(dynH ((q:ℂ)+1)-dynH q+dynJ q):=by
  rw [plusDen_factored]
  unfold clearedPlus dynH dynJ
  have B:=denB_ne q
  have H:=denH_ne q
  have G:=denG_ne q
  have A:denH ((q:ℂ)+1)≠0:=by simpa only [Complex.ofReal_add,Complex.ofReal_one] using denH_ne (q+1)
  have E:denG ((q:ℂ)+1)≠0:=by simpa only [Complex.ofReal_add,Complex.ofReal_one] using denG_ne (q+1)
  field_simp [B,H,G,A,E]
  ring
theorem plus_trace_difference(q:ℝ)(N:q≠0)(M:q≠ -1):
    (∑i:Fin 4,plusRes q (root4 i))=I*(dynH ((q:ℂ)+1)-dynH q+dynJ q):=by
  rw [plus_root_sum q N M]
  calc
    _=32*(q:ℂ)^2*((12/35:ℂ)*(dynStage7 q).c3)/plusDen q:=by ring
    _=I*clearedPlus q/plusDen q:=by rw [coefficient_readout]
    _=_:=by rw [cleared_identity];field_simp [plusDen_ne q N M]
theorem H_odd(q:ℂ):dynH (-q)= -dynH q:=by unfold dynH denH denG;ring
theorem J_reflect(q:ℂ):dynJ (-q)=dynJ (q-1):=by
  unfold dynJ denB;ring
end AdS5CFT4.Perturbative.QSC.S4Mirror
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.plus_trace_difference
