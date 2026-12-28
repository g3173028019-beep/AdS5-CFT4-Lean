import AdS5CFT4.Perturbative.S4MirrorOnePoleSet
import AdS5CFT4.Perturbative.S4MirrorActualPartialIntegral
/-! Exceptional physical Q=1 true integral via the independently
constructed monic proper rational expansion, not the historical
explicit root antiderivative. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.S4Mirror
open Complex Polynomial Finset MeasureTheory
open AdS5CFT4.Perturbative.MirrorPolePeriod
set_option backward.isDefEq.respectTransparency false
def oneNum:Polynomial ℂ:=C (64/(35/192)^2)
abbrev oneOrders:=poleOrder 1
theorem one_den_eval(z:ℂ):
    (poleDen oneSites oneOrders).eval z=
      D 1 z^4*P (z/2+Complex.I)*P (z/2-Complex.I)/(35/192)^2:=by
  rw [poleDen_eval,oneSites,prod_image (fun a _ b _ E=>oneSite_inj E),Fintype.prod_sum_type]
  simp only [oneSite,Sum.elim_inl,Sum.elim_inr,oneOrders,site_order_center,one_shift_order,pow_one]
  rw [Fin.prod_univ_two,Fintype.prod_prod_type]
  have C0:centerSite 1 0=Complex.I:=by simp [centerSite]
  have C1:centerSite 1 1= -Complex.I:=by simp [centerSite]
  rw [C0,C1]
  have C:(z-Complex.I)^4*(z-(-Complex.I))^4=D 1 z^4:=by
    rw [←mul_pow]
    congr 1
    unfold D;ring_nf;rw [I_sq];ring
  rw [C]
  have E(j:Fin 2):(∏i:Fin 4,(z-shiftedSite 1 (Fin.castLE (by norm_num:2≤4) j) i))=
      P ((z-Complex.I*(shiftLayer 1 (Fin.castLE (by norm_num:2≤4) j):ℂ))/2)/(35/192):=by
    rw [shifted_root_product];ring
  simp_rw [E]
  rw [Fin.prod_univ_two,one_shiftLayer,one_shiftLayer]
  norm_num
  rw [show (z-Complex.I*2)/2=z/2-Complex.I by ring,show (z+Complex.I*2)/2=z/2+Complex.I by ring]
  ring
theorem one_ratio(z:ℂ):oneKernel z=oneNum.eval z/(poleDen oneSites oneOrders).eval z:=by
  rw [one_den_eval,oneNum,eval_C]
  unfold oneKernel;ring
theorem one_proper:oneNum.degree<(poleDen oneSites oneOrders).degree:=by
  rw [degree_eq_natDegree (poleDen_monic _ _).ne_zero,one_den_degree]
  unfold oneNum
  exact degree_C_le.trans_lt (by norm_num)
def OneExpansion(c:(p:ℂ)→Fin (oneOrders p)→ℂ):Prop:=
    oneNum=∑p∈oneSites,∑j:Fin (oneOrders p),C (c p j)*lin p^j.val*poleDen (oneSites.erase p) oneOrders
theorem one_expansion_exists:∃c,OneExpansion c:=proper_linear_expansion _ _ _ one_proper
theorem one_partial_integrable:Integrable (fun x:ℝ=>oneNum.eval (x:ℂ)/(poleDen oneSites oneOrders).eval (x:ℂ)):=by
  have L:=filled_integrable (by norm_num:0<1)
  have E:filled 1=fun x:ℝ=>oneKernel x:=by funext x;simp [filled]
  rw [E] at L
  apply L.congr
  exact ae_of_all _ fun x=>one_ratio (x:ℂ)
theorem one_actual_period(c:(p:ℂ)→Fin (oneOrders p)→ℂ)(F:OneExpansion c):
    (∫q:ℝ,rawKernel 1 q)=2*(Real.pi:ℂ)*Complex.I*
      ∑p∈oneSites.filter (fun p=>0<p.im),firstCoefficient oneOrders c p:=by
  have A:=partial_period _ _ _ c F one_nonreal one_partial_integrable
  have D:oneNum.natDegree<(poleDen oneSites oneOrders).natDegree-1:=by
    rw [one_den_degree,oneNum,natDegree_C];norm_num
  have N:=all_first_coeff_zero _ _ _ c F D
  rw [signed_period_upper _ _ _ N] at A
  have E:filled 1=fun x:ℝ=>oneKernel x:=by funext x;simp [filled]
  rw [actual_integral (by norm_num:0<1),E]
  calc
    _=∫x:ℝ,oneNum.eval (x:ℂ)/(poleDen oneSites oneOrders).eval (x:ℂ):=
      integral_congr_ae (ae_of_all _ fun x=>one_ratio (x:ℂ))
    _=_:=A
end AdS5CFT4.Perturbative.QSC.S4Mirror
#print axioms AdS5CFT4.Perturbative.QSC.S4Mirror.one_actual_period
