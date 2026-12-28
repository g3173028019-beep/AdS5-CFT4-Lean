import AdS5CFT4.Moduli.STUParameters
/-! Three-charge STU homogeneous thermal state in horizon variables.
The common density normalization is 1/(16πG₅L³), with dimensionless
auxiliary s=√P and jᵢ=√(M qᵢ). The standard renormalized energy convention
is E=3M/L² times the common normalization. Its nonlinear state function
is recovered exactly, rather than taking a Hessian of the equal-charge
restriction. -/
noncomputable section
namespace AdS5CFT4.Moduli.STU
open Real Filter Set
open scoped Topology BigOperators
def horizonM(Q:Charge)(h:ℝ):ℝ:= P Q h/h^2
def entropy0(Q:Charge)(h:ℝ):ℝ:=sqrt (P Q h)
def j0(Q:Charge)(h:ℝ)(i:Fin 3):ℝ:=sqrt (horizonM Q h*Q i)
def energy0(s:ℝ)(j:Charge):ℝ:=exp ((log (s^2+j 0^2)+log (s^2+j 1^2)+log (s^2+j 2^2)-2*log s)/3)
theorem horizonM_pos {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i):0<horizonM Q h:=by unfold horizonM;positivity [Ppos hp qp]
theorem horizon_zero {Q:Charge}{h:ℝ}(hp:0<h):D Q (horizonM Q h) h=0:=by
  unfold D horizonM;field_simp [hp.ne'] <;>ring
theorem state_relation {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(i:Fin 3):
    entropy0 Q h^2+j0 Q h i^2=horizonM Q h*B Q h i:=by
  unfold entropy0 j0
  rw [sq_sqrt (Ppos hp qp).le,sq_sqrt (by positivity [horizonM_pos hp qp,qp i])]
  unfold horizonM B
  field_simp [hp.ne'] <;>ring
theorem true_energy0 {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i):
    energy0 (entropy0 Q h) (j0 Q h)=horizonM Q h:=by
  have mp:=horizonM_pos hp qp
  have sp:0<entropy0 Q h:=sqrt_pos.mpr (Ppos hp qp)
  have e:log (B Q h 0)+log (B Q h 1)+log (B Q h 2)=log (P Q h):=by
    unfold P
    rw [log_mul (mul_ne_zero (Bpos hp qp 0).ne' (Bpos hp qp 1).ne') (Bpos hp qp 2).ne',
      log_mul (Bpos hp qp 0).ne' (Bpos hp qp 1).ne']
  have hs:log (P Q h)=2*log (entropy0 Q h):=by
    have eq:entropy0 Q h^2=P Q h:=sq_sqrt (Ppos hp qp).le
    rw [←eq,log_pow];norm_num
  unfold energy0
  rw [state_relation hp qp 0,state_relation hp qp 1,state_relation hp qp 2,
    log_mul mp.ne' (Bpos hp qp 0).ne',log_mul mp.ne' (Bpos hp qp 1).ne',log_mul mp.ne' (Bpos hp qp 2).ne']
  have G:log (B Q h 0)+log (B Q h 1)+log (B Q h 2)=2*log (entropy0 Q h):=e.trans hs
  rw [show (log (horizonM Q h)+log (B Q h 0)+(log (horizonM Q h)+log (B Q h 1))+
      (log (horizonM Q h)+log (B Q h 2))-2*log (entropy0 Q h))/3=log (horizonM Q h) by linarith]
  exact exp_log mp
theorem charge_ratio {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(i:Fin 3):
    (j0 Q h i/entropy0 Q h)^2=Q i/h^2:=by
  unfold j0 entropy0
  rw [div_pow,sq_sqrt (by positivity [horizonM_pos hp qp,qp i]),sq_sqrt (Ppos hp qp).le]
  unfold horizonM;field_simp [(Ppos hp qp).ne',hp.ne'] <;>ring
def Temp(Q:Charge)(L h:ℝ):ℝ:=(P Q h*c Q h-horizonM Q h)/(2*π*L^2*entropy0 Q h)
def chem(Q:Charge)(L h:ℝ)(i:Fin 3):ℝ:=j0 Q h i/(L*B Q h i)
def stateEnergy(Q:Charge)(L h:ℝ):ℝ:=3*horizonM Q h/L^2
def stateEntropy(Q:Charge)(h:ℝ):ℝ:=4*π*entropy0 Q h
def stateCharge(Q:Charge)(L h:ℝ)(i:Fin 3):ℝ:=2*j0 Q h i/L
theorem equal_temperature_sign {L h q:ℝ}(lp:0<L)(hp:0<h)(qp:0≤q)(q2:q<2*h^2):
    0<Temp (fun _=>q) L h:=by
  let Q:Charge:=fun _=>q
  have bp:0<h^2+q:=by positivity
  have eq:P Q h*c Q h-horizonM Q h=(h^2+q)^2*(2*h^2-q)/h^2:=by
    unfold horizonM P c w B Q
    field_simp [hp.ne',bp.ne'] <;>ring
  unfold Temp
  change 0<(P Q h*c Q h-horizonM Q h)/(2*π*L^2*entropy0 Q h)
  rw [eq]
  have n:0<(h^2+q)^2*(2*h^2-q)/h^2:=div_pos (mul_pos (sq_pos_of_pos bp) (sub_pos.mpr q2)) (sq_pos_of_pos hp)
  have d:0<entropy0 Q h:=sqrt_pos.mpr (Ppos hp (fun i=>qp))
  exact div_pos n (by positivity)
#print axioms state_relation
#print axioms true_energy0
#print axioms charge_ratio
#print axioms equal_temperature_sign
end AdS5CFT4.Moduli.STU
