import AdS5CFT4.Gauge.CoulombDiskCurrentKinetic
import AdS5CFT4.Moduli.RGDiskConformal
/-! Actual conformal Maxwell weight of two distinct preserved
currents: K₄=x² and K₂=x⁻⁴ from the original matrix action.
Metric conformal factor supplies e^A, not e^{3A} as in the
tensor channel. The two vector Schr potentials are identical,
although the metric/current boundary normalization is different. -/
noncomputable section
namespace AdS5CFT4.Gauge.CoulombDiskCurrent
open Real Filter Set
open AdS5CFT4.Moduli.RGWall.Disk.CB
open scoped Topology

def p(q:ℝ):ℝ:=(1-2*q)/3
def logW(L a q z:ℝ):ℝ:=AC L a z+q*log (xc L a z)
def W(L a q z:ℝ):ℝ:=exp (logW L a q z)
def logW1(L a q z:ℝ):ℝ:=k L a*(p q*(sinh (k L a*z)/cosh (k L a*z))-
  cosh (k L a*z)/sinh (k L a*z))
def logW2(L a q z:ℝ):ℝ:=k L a^2*(p q/cosh (k L a*z)^2+1/sinh (k L a*z)^2)
def schV(L a q z:ℝ):ℝ:=logW2 L a q z/2+(logW1 L a q z)^2/4

theorem original_weights(L a z:ℝ):
    W L a 2 z=exp (AC L a z)*xc L a z^2 ∧
    W L a (-4) z=exp (AC L a z)/(xc L a z)^4:=by
  unfold W logW
  rw [exp_add,exp_add]
  have H(n:ℕ):exp ((n:ℝ)*log (xc L a z))=xc L a z^n:=by
    rw [exp_nat_mul,exp_log (xc_pos L a z)]
  constructor
  · rw [show (2:ℝ)=(2:ℕ) by norm_num,H]
  · rw [show (-4:ℝ)*log (xc L a z)= -((4:ℕ):ℝ)*log (xc L a z) by norm_num,
      neg_mul,exp_neg,H,div_eq_mul_inv]

theorem actual_logW {L a z:ℝ}(hl:0<L)(ha:0<a)(hz:0<z)(q:ℝ):
    HasDerivAt (logW L a q) (logW1 L a q z) z:=by
  unfold logW logW1 p
  apply ((AC_jet hl ha hz).add (((xc_jet L a z).log (xc_pos L a z).ne').const_mul q)).congr_deriv
  unfold AC1
  field_simp [(xc_pos L a z).ne']
  ring

theorem actual_logW1 {L a z:ℝ}(hl:0<L)(ha:0<a)(hz:0<z)(q:ℝ):
    HasDerivAt (logW1 L a q) (logW2 L a q z) z:=by
  have sp:=sinh_pos_iff.mpr (mul_pos (kpos hl ha) hz)
  have cp:=cosh_pos (k L a*z)
  have ch:=((hasDerivAt_id z).const_mul (k L a)).cosh
  have sh:=((hasDerivAt_id z).const_mul (k L a)).sinh
  unfold logW1 logW2
  apply (((sh.div ch cp.ne').const_mul (p q)).sub (ch.div sh sp.ne') |>.const_mul (k L a)).congr_deriv
  simp only [id_eq]
  field_simp [cp.ne',sp.ne']
  have H:=cosh_sq_sub_sinh_sq (k L a*z)
  linear_combination k L a^2*(p q*sinh (k L a*z)^2+cosh (k L a*z)^2)*H

theorem actual_W {L a z:ℝ}(hl:0<L)(ha:0<a)(hz:0<z)(q:ℝ):
    HasDerivAt (W L a q) (W L a q z*logW1 L a q z) z:=(actual_logW hl ha hz q).exp

theorem physical_potential {L a z:ℝ}(hl:0<L)(ha:0<a)(hz:0<z)(q:ℝ):
    schV L a q z=k L a^2*((p q-1)^2/4+3/(4*sinh (k L a*z)^2)+
      (2*p q-(p q)^2)/(4*cosh (k L a*z)^2)):=by
  have sp:=sinh_pos_iff.mpr (mul_pos (kpos hl ha) hz)
  have cp:=cosh_pos (k L a*z)
  unfold schV logW1 logW2
  have S: (cosh (k L a*z)/sinh (k L a*z))^2=1+1/sinh (k L a*z)^2:=by
    field_simp [sp.ne']
    nlinarith [cosh_sq_sub_sinh_sq (k L a*z)]
  have C: (sinh (k L a*z)/cosh (k L a*z))^2=1-1/cosh (k L a*z)^2:=by
    field_simp [cp.ne']
    nlinarith [cosh_sq_sub_sinh_sq (k L a*z)]
  have E:(p q*(sinh (k L a*z)/cosh (k L a*z))-cosh (k L a*z)/sinh (k L a*z))^2=
      (p q)^2*(1-1/cosh (k L a*z)^2)-2*p q+1+1/sinh (k L a*z)^2:=by
    calc _=(p q)^2*(sinh (k L a*z)/cosh (k L a*z))^2-2*p q+
            (cosh (k L a*z)/sinh (k L a*z))^2:=by field_simp [cp.ne',sp.ne'] <;>ring
      _=_:=by rw [S,C];ring
  rw [mul_pow,E]
  ring

def commonV(L a z:ℝ):ℝ:=k L a^2*(1+3/(4*sinh (k L a*z)^2*cosh (k L a*z)^2))

theorem same_potential {L a z:ℝ}(hl:0<L)(ha:0<a)(hz:0<z):
    schV L a 2 z=commonV L a z ∧ schV L a (-4) z=commonV L a z:=by
  have sp:=sinh_pos_iff.mpr (mul_pos (kpos hl ha) hz)
  have cp:=cosh_pos (k L a*z)
  rw [physical_potential hl ha hz 2,physical_potential hl ha hz (-4)]
  have E:3/(4*sinh (k L a*z)^2)-3/(4*cosh (k L a*z)^2)=
      3/(4*sinh (k L a*z)^2*cosh (k L a*z)^2):=by
    field_simp [sp.ne',cp.ne']
    nlinarith [cosh_sq_sub_sinh_sq (k L a*z)]
  have J:k L a^2*(1+3/(4*sinh (k L a*z)^2)-3/(4*cosh (k L a*z)^2))=commonV L a z:=by
    unfold commonV
    rw [←E]
    ring
  constructor <;> convert J using 1 <;>unfold p <;>ring

theorem common_gap {L a z:ℝ}(hl:0<L)(ha:0<a)(hz:0<z):k L a^2<commonV L a z:=by
  unfold commonV
  have s:=sinh_pos_iff.mpr (mul_pos (kpos hl ha) hz)
  have t:0<3/(4*sinh (k L a*z)^2*cosh (k L a*z)^2):=by positivity
  nlinarith [mul_pos (sq_pos_of_pos (kpos hl ha)) t]

#print axioms original_weights
#print axioms actual_logW1
#print axioms actual_W
#print axioms physical_potential
#print axioms same_potential
#print axioms common_gap
end AdS5CFT4.Gauge.CoulombDiskCurrent
