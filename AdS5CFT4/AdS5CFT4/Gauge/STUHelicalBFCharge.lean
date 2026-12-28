import AdS5CFT4.Gauge.STURCurrentIRMass
import AdS5CFT4.Gauge.STUHelicalBFDet
/-! The physical three-charge extremal electric fields entering
the planar helicity equation. L=1 coordinates, electric orientation
chosen consistently (all-sign reversal only exchanges helicities).
The norms are computed from actual ED and actual AdS2 radius. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUHelicalBF
open Real Finset AdS5CFT4.Moduli.STU
open AdS5CFT4.Gauge.STURCurrentIR
open scoped BigOperators
def Xphys(Q:Charge)(h:ℝ)(i:Fin 3):ℝ:=rootP Q h^2/B Q h i
def Ephys(Q:Charge)(h:ℝ)(i:Fin 3):ℝ:=ED Q (horizonM Q h) 1 h i/cEF Q h
def unitE(Q:Charge)(h:ℝ):Vec:=fun i=>sqrt (radius2 Q h)*Ephys Q h i/Xphys Q h i
def timeShare(Q:Charge)(h:ℝ)(i:Fin 3):ℝ:=h^2/B Q h i
def pairShare(Q:Charge)(h:ℝ):ℝ:=
  timeShare Q h 0*timeShare Q h 1+timeShare Q h 0*timeShare Q h 2+timeShare Q h 1*timeShare Q h 2

theorem X_positive {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(i:Fin 3):0<Xphys Q h i:=by
  unfold Xphys;positivity [root_pos Q h,Bpos hp qp i]

theorem X_product {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i):
    Xphys Q h 0*Xphys Q h 1*Xphys Q h 2=1:=by
  have R:=root_six hp qp
  unfold Xphys
  field_simp [(Bpos hp qp 0).ne',(Bpos hp qp 1).ne',(Bpos hp qp 2).ne']
  unfold P at R
  linear_combination R

theorem actual_electric_norm {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(i:Fin 3):
    unitE Q h i^2=m0 Q h*(v Q h i)^2:=by
  have M:=horizonM_pos hp qp
  have p:=p2_positive hp qp i
  have R:=root_six hp qp
  have Rpos:=root_pos Q h
  have Bp:=Bpos hp qp i
  have d:=d2_positive hp qp
  have Pp:=Ppos hp qp
  have rp:=radius_positive hp qp
  unfold unitE
  rw [div_pow,mul_pow,sq_sqrt rp.le]
  unfold Ephys Xphys v
  simp only [div_pow,sq_sqrt (qp i),sq_sqrt p.le]
  unfold ED radius2 f2 cEF m0 p2 w
  norm_num
  simp only [mul_pow,sq_sqrt (mul_nonneg M.le (qp i))]
  field_simp [hp.ne',Rpos.ne',Bp.ne',d.ne',Pp.ne'] <;> ring

theorem timeShare_positive {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(i:Fin 3):
    0<timeShare Q h i:=by unfold timeShare;positivity [Bpos hp qp i]

theorem timeShare_sum {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(ext:extremal Q h):
    timeShare Q h 0+timeShare Q h 1+timeShare Q h 2=1:=by
  have H:= (extremal_mass hp qp ext).2
  have E:h^2*c Q h=1:=by rw [H];field_simp [hp.ne']
  unfold c w at E
  unfold timeShare
  simp only [div_eq_mul_inv]
  linear_combination E

theorem pairShare_positive {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i):
    0<pairShare Q h:=by
  unfold pairShare;positivity [timeShare_positive hp qp 0,timeShare_positive hp qp 1,timeShare_positive hp qp 2]

theorem pairShare_actual {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i):
    pairShare Q h=h^4*bsum Q h/P Q h:=by
  unfold pairShare timeShare bsum P
  field_simp [(Bpos hp qp 0).ne',(Bpos hp qp 1).ne',(Bpos hp qp 2).ne'] <;>ring

theorem electric_share {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (ext:extremal Q h)(i:Fin 3):
    unitE Q h i^2=timeShare Q h i*(1-timeShare Q h i)/pairShare Q h:=by
  rw [actual_electric_norm hp qp i,pairShare_actual hp qp]
  unfold v
  rw [div_pow,sq_sqrt (qp i),sq_sqrt (p2_positive hp qp i).le]
  unfold m0 p2 timeShare horizonM
  have E:d2 Q h=4*h^2*bsum Q h:=by unfold d2 dHat bsum B totalQ;ring
  rw [E]
  have Hb:0<bsum Q h:=by unfold bsum;positivity [Bpos hp qp 0,Bpos hp qp 1,Bpos hp qp 2]
  have NB:(h^2+Q i)≠0:=(Bpos hp qp i).ne'
  rw [show B Q h i=h^2+Q i from rfl]
  field_simp [hp.ne',(Ppos hp qp).ne',NB,Hb.ne'] <;>ring

theorem electric_constraints {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(ext:extremal Q h):
    normSq (unitE Q h)=2 ∧ ∀i,0<gap (unitE Q h) i:=by
  constructor
  · unfold normSq
    rw [actual_electric_norm hp qp 0,actual_electric_norm hp qp 1,actual_electric_norm hp qp 2]
    have E:=actual_nonzero_eigenvalue hp qp ext
    rw [Fin.sum_univ_three] at E
    linear_combination E
  · intro i
    unfold gap
    rw [electric_share hp qp ext]
    have S:=pairShare_positive hp qp
    have H:=timeShare_sum hp qp ext
    have P0:=timeShare_positive hp qp 0
    have P1:=timeShare_positive hp qp 1
    have P2:=timeShare_positive hp qp 2
    rw [sub_pos]
    apply (div_lt_iff₀ S).mpr
    unfold pairShare
    fin_cases i
    · change timeShare Q h 0*(1-timeShare Q h 0)<1*(timeShare Q h 0*timeShare Q h 1+
          timeShare Q h 0*timeShare Q h 2+timeShare Q h 1*timeShare Q h 2)
      nlinarith [mul_pos P1 P2, congrArg (fun x:ℝ=>timeShare Q h 0*x) H]
    · change timeShare Q h 1*(1-timeShare Q h 1)<1*(timeShare Q h 0*timeShare Q h 1+
          timeShare Q h 0*timeShare Q h 2+timeShare Q h 1*timeShare Q h 2)
      nlinarith [mul_pos P0 P2, congrArg (fun x:ℝ=>timeShare Q h 1*x) H]
    · change timeShare Q h 2*(1-timeShare Q h 2)<1*(timeShare Q h 0*timeShare Q h 1+
          timeShare Q h 0*timeShare Q h 2+timeShare Q h 1*timeShare Q h 2)
      nlinarith [mul_pos P0 P1, congrArg (fun x:ℝ=>timeShare Q h 2*x) H]

#print axioms X_product
#print axioms actual_electric_norm
#print axioms electric_constraints
end AdS5CFT4.Gauge.STUHelicalBF
