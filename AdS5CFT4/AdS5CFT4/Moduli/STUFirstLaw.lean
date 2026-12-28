import AdS5CFT4.Moduli.STUThermoState
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! Actual differential first law for arbitrary radial and independent
three-charge variations of a positive horizon. Keep the common density
factor out. The standard energy convention is the one in STUThermoState;
no arbitrary variation is replaced by the equal-charge restriction. -/
noncomputable section
namespace AdS5CFT4.Moduli.STU
open Real
def pathQ(Q dQ:Charge)(t:ℝ):Charge:=fun i=> Q i+t*dQ i
def pathH(h dh t:ℝ):ℝ:=h+t*dh
@[simp] theorem pathQ_zero(Q dQ:Charge):pathQ Q dQ 0=Q:=by funext i;simp [pathQ]
@[simp] theorem pathH_zero(h dh:ℝ):pathH h dh 0=h:=by simp [pathH]
def Bvar(h dh:ℝ)(dQ:Charge)(i:Fin 3):ℝ:=2*h*dh+dQ i
def avar(Q dQ:Charge)(h dh:ℝ):ℝ:=Bvar h dh dQ 0/B Q h 0+
  Bvar h dh dQ 1/B Q h 1+Bvar h dh dQ 2/B Q h 2
def mvar(Q dQ:Charge)(h dh:ℝ):ℝ:=horizonM Q h*(avar Q dQ h dh-2*dh/h)
def sVar(Q dQ:Charge)(h dh:ℝ):ℝ:=2*π*entropy0 Q h*avar Q dQ h dh
def qVar(Q dQ:Charge)(L h dh:ℝ)(i:Fin 3):ℝ:=
  (mvar Q dQ h dh*Q i+horizonM Q h*dQ i)/(L*j0 Q h i)
theorem pathB_jet(Q dQ:Charge)(h dh:ℝ)(i:Fin 3):
    HasDerivAt (fun t=>B (pathQ Q dQ t) (pathH h dh t) i) (Bvar h dh dQ i) 0:=by
  apply (((((hasDerivAt_id (0:ℝ)).mul_const dh).const_add h).pow 2).add
    (((hasDerivAt_id (0:ℝ)).mul_const (dQ i)).const_add (Q i))).congr_deriv
  unfold Bvar;simp
theorem pathP_jet {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(dQ:Charge)(dh:ℝ):
    HasDerivAt (fun t=>P (pathQ Q dQ t) (pathH h dh t)) (P Q h*avar Q dQ h dh) 0:=by
  apply (((pathB_jet Q dQ h dh 0).fun_mul (pathB_jet Q dQ h dh 1)).fun_mul
    (pathB_jet Q dQ h dh 2)).congr_deriv
  unfold P avar pathQ pathH
  simp only [zero_mul,add_zero]
  field_simp [(Bpos hp qp 0).ne',(Bpos hp qp 1).ne',(Bpos hp qp 2).ne'] <;>ring
theorem actual_mvar {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(dQ:Charge)(dh:ℝ):
    HasDerivAt (fun t=>horizonM (pathQ Q dQ t) (pathH h dh t)) (mvar Q dQ h dh) 0:=by
  apply ((pathP_jet hp qp dQ dh).div
    ((((hasDerivAt_id (0:ℝ)).mul_const dh).const_add h).pow 2)
    (by simp [hp.ne'])).congr_deriv
  unfold mvar horizonM pathQ pathH
  simp only [Pi.pow_apply,zero_mul,add_zero,id_eq]
  field_simp [hp.ne'] <;>ring
theorem actual_sVar {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(dQ:Charge)(dh:ℝ):
    HasDerivAt (fun t=>stateEntropy (pathQ Q dQ t) (pathH h dh t)) (sVar Q dQ h dh) 0:=by
  apply (((pathP_jet hp qp dQ dh).sqrt
    (show P (pathQ Q dQ 0) (pathH h dh 0)≠0 by simpa only [pathQ_zero,pathH_zero] using (Ppos hp qp).ne')).const_mul (4*π)).congr_deriv
  have sp:=sqrt_pos.mpr (Ppos hp qp)
  have sq:=sq_sqrt (Ppos hp qp).le
  simp only [pathQ_zero,pathH_zero,zero_mul,add_zero,sVar,entropy0]
  field_simp [sp.ne']
  linear_combination -4*avar Q dQ h dh*sq
theorem actual_qVar {Q:Charge}{h L:ℝ}(hp:0<h)(lp:0<L)(qp:∀i,0<Q i)(dQ:Charge)(dh:ℝ)(i:Fin 3):
    HasDerivAt (fun t=>stateCharge (pathQ Q dQ t) L (pathH h dh t) i)
      (qVar Q dQ L h dh i) 0:=by
  have pos:0<horizonM Q h*Q i:=mul_pos (horizonM_pos hp (fun j=>(qp j).le)) (qp i)
  have d:=((actual_mvar hp (fun j=>(qp j).le) dQ dh).fun_mul
    (((hasDerivAt_id (0:ℝ)).mul_const (dQ i)).const_add (Q i)))
  have e:HasDerivAt (fun t=>horizonM (pathQ Q dQ t) (pathH h dh t)*pathQ Q dQ t i) _ 0:=d
  apply ((((e.sqrt (by simpa only [pathQ_zero,pathH_zero] using pos.ne')).const_mul 2).div_const L)).congr_deriv
  unfold qVar j0
  simp only [pathQ_zero,pathH_zero,pathQ,pathH,zero_mul,add_zero,id_eq]
  field_simp [lp.ne',(sqrt_pos.mpr pos).ne'] <;>ring
theorem actual_eVar {Q:Charge}{h L:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(dQ:Charge)(dh:ℝ):
    HasDerivAt (fun t=>stateEnergy (pathQ Q dQ t) L (pathH h dh t))
      (3*mvar Q dQ h dh/L^2) 0:=by
  apply (((actual_mvar hp qp dQ dh).const_mul 3).div_const (L^2)).congr_deriv;rfl
theorem first_law {Q:Charge}{L h:ℝ}(lp:0<L)(hp:0<h)(qp:∀i,0<Q i)(dQ:Charge)(dh:ℝ):
    deriv (fun t=>stateEnergy (pathQ Q dQ t) L (pathH h dh t)) 0 =
      Temp Q L h*deriv (fun t=>stateEntropy (pathQ Q dQ t) (pathH h dh t)) 0+
      ∑i:Fin 3,chem Q L h i*deriv (fun t=>stateCharge (pathQ Q dQ t) L (pathH h dh t) i) 0:=by
  have qn:∀i,0≤Q i:=fun i=>(qp i).le
  rw [(actual_eVar hp qn dQ dh).deriv,(actual_sVar hp qn dQ dh).deriv]
  simp_rw [(actual_qVar hp lp qp dQ dh _).deriv]
  have m:=horizonM_pos hp qn
  have sp:=sqrt_pos.mpr (Ppos hp qn)
  have c1(i:Fin 3):chem Q L h i*qVar Q dQ L h dh i=
      (mvar Q dQ h dh*Q i+horizonM Q h*dQ i)/(L^2*B Q h i):=by
    unfold chem qVar
    have z:j0 Q h i≠0:=(sqrt_pos.mpr (mul_pos m (qp i))).ne'
    field_simp [lp.ne',z,(Bpos hp qn i).ne'] <;>ring
  simp_rw [c1]
  rw [show (∑i:Fin 3,(mvar Q dQ h dh*Q i+horizonM Q h*dQ i)/(L^2*B Q h i))=
    (mvar Q dQ h dh*Q 0+horizonM Q h*dQ 0)/(L^2*B Q h 0)+
    (mvar Q dQ h dh*Q 1+horizonM Q h*dQ 1)/(L^2*B Q h 1)+
    (mvar Q dQ h dh*Q 2+horizonM Q h*dQ 2)/(L^2*B Q h 2) by
      simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
      change (mvar Q dQ h dh*Q 0+horizonM Q h*dQ 0)/(L^2*B Q h 0)+
        ((mvar Q dQ h dh*Q 1+horizonM Q h*dQ 1)/(L^2*B Q h 1)+
        (mvar Q dQ h dh*Q 2+horizonM Q h*dQ 2)/(L^2*B Q h 2))=_
      ring]
  unfold Temp sVar mvar avar Bvar horizonM c w
  have sn:entropy0 Q h≠0:=sp.ne'
  field_simp [lp.ne',hp.ne',pi_ne_zero,sn,(Bpos hp qn 0).ne',(Bpos hp qn 1).ne',(Bpos hp qn 2).ne']
  unfold B P;ring
#print axioms actual_mvar
#print axioms actual_sVar
#print axioms actual_qVar
#print axioms first_law
end AdS5CFT4.Moduli.STU
