import AdS5CFT4.Gauge.STUDCProjection
import AdS5CFT4.Moduli.STUFullHessian
/-! Actual STU charge-to-entropy ratio coordinates on the positive
temperature thermodynamic state chart. The physical source is μ_R/T,
not μ_R alone. Work with the independently verified state function and
actual horizon source, rather than assuming a charge susceptibility. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUDC
open AdS5CFT4.Moduli.STU Real
open scoped BigOperators

def ratio(Q:Charge)(h:ℝ):Vec:=fun i=>j0 Q h i/entropy0 Q h
def invWeight(x:Vec)(i:Fin 3):ℝ:=1/(1+x i^2)
def tempFactor(x:Vec):ℝ:=(∑i:Fin 3,invWeight x i)-1
def beta(x:Vec)(i:Fin 3):ℝ:=2*π*x i*invWeight x i/tempFactor x

theorem ratio_invWeight {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(i:Fin 3):
    invWeight (ratio Q h) i=h^2/B Q h i:=by
  unfold invWeight ratio
  rw [charge_ratio hp qp]
  unfold B
  field_simp [hp.ne',(Bpos hp qp i).ne']
theorem actual_temperature_factor {Q:Charge}{L h:ℝ}(hp:0<h)(qp:∀i,0≤Q i):
    Temp Q L h=horizonM Q h*tempFactor (ratio Q h)/(2*π*L^2*entropy0 Q h):=by
  unfold Temp tempFactor
  simp_rw [ratio_invWeight hp qp]
  have E:P Q h=horizonM Q h*h^2:=by unfold horizonM;field_simp [hp.ne']
  congr 1
  rw [E]
  unfold c w
  simp [Fin.sum_univ_three,div_eq_mul_inv]
  ring
theorem tempFactor_pos {Q:Charge}{L h:ℝ}(lp:0<L)(hp:0<h)(qp:∀i,0≤Q i)(tp:0<Temp Q L h):
    0<tempFactor (ratio Q h):=by
  rw [actual_temperature_factor hp qp] at tp
  have sp:0<entropy0 Q h:=sqrt_pos.mpr (Ppos hp qp)
  have d:0<2*π*L^2*entropy0 Q h:=by positivity
  exact (mul_pos_iff_of_pos_left (horizonM_pos hp qp)).mp ((div_pos_iff_of_pos_right d).mp tp)
theorem actual_beta {Q:Charge}{L h:ℝ}(lp:0<L)(hp:0<h)(qp:∀i,0≤Q i)(tp:0<Temp Q L h)(i:Fin 3):
    boundaryChem Q L h i/Temp Q L h=beta (ratio Q h) i:=by
  have sp:0<entropy0 Q h:=sqrt_pos.mpr (Ppos hp qp)
  have mp:=horizonM_pos hp qp
  have dp:=tempFactor_pos lp hp qp tp
  rw [actual_temperature_factor hp qp]
  unfold beta
  rw [ratio_invWeight hp qp]
  unfold boundaryChem chem ratio
  have eq:entropy0 Q h^2=horizonM Q h*h^2:=by
    unfold entropy0 horizonM
    rw [sq_sqrt (Ppos hp qp).le]
    field_simp [hp.ne']
  field_simp [lp.ne',hp.ne',sp.ne',mp.ne',dp.ne',(Bpos hp qp i).ne',pi_ne_zero]
  rw [eq]
  ring
#print axioms actual_temperature_factor
#print axioms tempFactor_pos
#print axioms actual_beta
end AdS5CFT4.Gauge.STUDC
