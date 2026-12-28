import AdS5CFT4.Gauge.STULongFuchsSeed
import AdS5CFT4.Gauge.STULongFuchsOperator
import AdS5CFT4.Gauge.FuchsTaylorInverse
/-! Original arbitrary unequal positive-temperature STU Fuchs
residue: six independent admissible horizon values, full
positive order invertibility, and exact bounded Taylor inverse
operators. Stronger than a formal count of ingoing channels. -/
noncomputable section
namespace AdS5CFT4.Gauge.STULongDual
open Real Complex AdS5CFT4.Moduli.STU
open AdS5CFT4.Gauge.FuchsTaylor
def physicalSeed(Q:Charge)(h:ℝ)(s k:ℂ)(a:Fin 6→ℂ):State15:=
  horizonSeed (physicalHor Q h h) s (Complex.I*k) (horNu Q h s) a
set_option maxHeartbeats 600000 in
theorem physical_seed_in_kernel{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)(a:Fin 6→ℂ):
    fuchsOperator Q h s (k:ℂ) h (physicalSeed Q h s (k:ℂ) a)=0:=by
  rw [actual_fuchs_operator_horizon hp qp temp hs hk]
  let J:=physicalHor Q h h
  let ν:=horNu Q h s
  have vp:0<ν.re:=horNu_positive hp qp temp hs
  have ns:s≠0:=by intro H;rw [H] at hs;norm_num at hs
  have n1:ν+1≠0:=by intro H;have P:=congrArg Complex.re H;norm_num [Complex.add_re] at P;linarith
  have nh:ν+1/2≠0:=by
    intro H;have P:=congrArg Complex.re H;norm_num [Complex.add_re,Complex.div_re,Complex.normSq] at P;linarith
  have C:=horizon_coefficients hp qp temp s
  have B:=horizon_bg_forces hp qp temp
  rw [physicalFuchs, sub_self, ofReal_zero, physicalSeed]
  change horRHS J 0 s (k:ℂ) ν (horizonSeed J s (Complex.I*(k:ℂ)) ν a)=0
  exact horizon_seed_solves J s (k:ℂ) ν a
    (ofReal_ne_zero.mpr (horizonA_pos hp qp temp).ne') (ofReal_ne_zero.mpr (Ppos hp qp).ne')
    (true_hor_det_nonzero hp qp temp hs hk) ns n1 nh C.1 C.2.1 C.2.2.1 C.2.2.2 B.1 B.2
theorem physical_shift_unit{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0)
    (n:ℕ)(np:1≤n):IsUnit (FuchsTaylor.shift (fuchsOperator Q h s (k:ℂ) h) n):=by
  apply end_unit_of_injective
  apply shift_injective
  intro v V
  rw [actual_fuchs_operator_horizon hp qp temp hs hk] at V
  have CC:=horizon_coefficients hp qp temp s
  let ν:=horNu Q h s
  have E:∀i:Fin 15,horRHS (physicalHor Q h h) 0 s (k:ℂ) ν v i=(n:ℂ)*v i:=by
    intro i
    have H:=congrArg (fun a:State15=>a i) V
    simpa [physicalFuchs,Pi.smul_apply,smul_eq_mul,ν] using H
  exact all_positive_taylor_orders (physicalHor Q h h) s (k:ℂ) ν v
    (ofReal_ne_zero.mpr (horizonA_pos hp qp temp).ne') (ofReal_ne_zero.mpr (Ppos hp qp).ne')
    (true_hor_det_nonzero hp qp temp hs hk) CC.1 CC.2.1 CC.2.2.1 CC.2.2.2
    (horNu_positive hp qp temp hs) n (by omega) E
theorem physical_fuchs_inverse_bound{Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h){s:ℂ}(hs:0<s.re){k:ℝ}(hk:k≠0):
    ∃K:ℝ,1≤K∧∀n:ℕ,‖invShift (fuchsOperator Q h s (k:ℂ) h) n‖≤K:=
  inv_shift_uniform _ (physical_shift_unit hp qp temp hs hk)
#print axioms physical_seed_in_kernel
#print axioms physical_shift_unit
#print axioms physical_fuchs_inverse_bound
end AdS5CFT4.Gauge.STULongDual
