import AdS5CFT4.Moduli.TorusCenterTransition
import AdS5CFT4.Moduli.TorusCenterChernWeil
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-! The actual same torus curvature gives a nonintegral Chern–Weil
charge when the determinant-one transitions close only modulo center.
The selected topological weight is exp(i θ Q), so the theta shift
has the corresponding center-background phase. This does not define
the interacting path integral on arbitrary PSU(N) bundles. -/
noncomputable section
namespace AdS5CFT4.Moduli.TorusCenter
open Complex Matrix Finset
open scoped BigOperators

def total {N:ℕ}(m:Fin N→ℤ):ℤ:=∑a,m a
def pairInt {N:ℕ}(m n:Fin N→ℤ):ℤ:=∑a,m a*n a

def nonintegerNumber {N:ℕ}(m n:Fin N→ℤ):ℝ:=
    instantonNumber (centered (integerCharges m)) (centered (integerCharges n))

theorem integer_number {N:ℕ}(m n:Fin N→ℤ):
    instantonNumber (integerCharges m) (integerCharges n)=(pairInt m n:ℝ):=by
  unfold integerCharges pairInt
  rw [actual_number]
  unfold chargePair
  push_cast
  rfl

theorem actual_fractional_number {N:ℕ}(hp:0<N)(m n:Fin N→ℤ):
    nonintegerNumber m n=(pairInt m n:ℝ)-(total m:ℝ)*(total n:ℝ)/(N:ℝ):=by
  rw [nonintegerNumber,projected_number hp,integer_number]
  unfold integerCharges total
  push_cast
  rfl

def thetaWeight (θ Q:ℝ):ℂ:=Complex.exp (Complex.I*((θ*Q:ℝ):ℂ))

theorem weight_add_angle(q θ η:ℝ):
    thetaWeight (θ+η) q=thetaWeight θ q*thetaWeight η q:=by
  unfold thetaWeight
  rw [←Complex.exp_add]
  congr 1
  push_cast;ring

theorem weight_period_phase(q:ℝ):thetaWeight (2*Real.pi) q=phase q 1:=by
  unfold thetaWeight phase
  congr 1
  push_cast;ring

theorem theta_shift_actual {N:ℕ}(hp:0<N)(m n:Fin N→ℤ)(θ:ℝ):
    thetaWeight (θ+2*Real.pi) (nonintegerNumber m n)=
      thetaWeight θ (nonintegerNumber m n) *
        phase (-(total m:ℝ)*(total n:ℝ)/(N:ℝ)) 1:=by
  rw [weight_add_angle,weight_period_phase,actual_fractional_number hp]
  rw [show (pairInt m n:ℝ)-(total m:ℝ)*(total n:ℝ)/(N:ℝ)=
      (pairInt m n:ℝ)+(-(total m:ℝ)*(total n:ℝ)/(N:ℝ)) by ring]
  rw [phase_add_charge,phase_integer,one_mul]

theorem thetaPhase_equals_centerPair {N:ℕ}(hp:0<N)(m n:Fin N→ℤ):
    phase (-(total m:ℝ)*(total n:ℝ)/(N:ℝ)) 1=(centerPhase m)^(total n):=by
  unfold centerPhase phase mean integerCharges total
  rw [←Complex.exp_intCast_mul]
  congr 1
  push_cast;ring

theorem thetaPhase_rank_period {N:ℕ}(hp:0<N)(m n:Fin N→ℤ):
    thetaWeight (2*Real.pi*(N:ℝ)) (nonintegerNumber m n)=1:=by
  unfold thetaWeight
  rw [actual_fractional_number hp]
  convert Complex.exp_int_mul_two_pi_mul_I (N*(pairInt m n)-total m*total n) using 2
  push_cast
  field_simp [show (N:ℂ)≠0 by exact_mod_cast hp.ne'] <;>ring

def unitFlux (N:ℕ):Fin (N+1)→ℤ:=fun a=>if a=0 then 1 else 0

theorem unit_total (N:ℕ):total (unitFlux N)=1:=by simp [total,unitFlux]
theorem unit_pair (N:ℕ):pairInt (unitFlux N) (unitFlux N)=1:=by simp [pairInt,unitFlux]

theorem unit_fractional (N:ℕ):
    nonintegerNumber (unitFlux N) (unitFlux N)=1-1/((N:ℝ)+1):=by
  rw [actual_fractional_number (Nat.succ_pos _),unit_total,unit_pair]
  push_cast
  ring

theorem unit_theta_shift (N:ℕ)(θ:ℝ):
    thetaWeight (θ+2*Real.pi) (nonintegerNumber (unitFlux N) (unitFlux N))=
      thetaWeight θ (nonintegerNumber (unitFlux N) (unitFlux N))*phase (-1/((N:ℝ)+1)) 1:=by
  rw [theta_shift_actual (Nat.succ_pos _),unit_total]
  push_cast
  ring

theorem unit_phase_order (N k:ℕ):
    (phase (-1/((N:ℝ)+1)) 1)^k=1 ↔ (N+1)∣k:=by
  unfold phase
  rw [←Complex.exp_natCast_mul]
  have E:(k:ℂ)*(((2*Real.pi*1:ℝ):ℂ)*Complex.I*((-1/((N:ℝ)+1):ℝ):ℂ))=
      -(2*Real.pi*Complex.I*(k:ℂ)/((N:ℂ)+1)):=by
    push_cast
    ring
  rw [E,Complex.exp_neg,inv_eq_one]
  have J:=Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k:=k) (N:=N+1) (Nat.succ_ne_zero N)
  push_cast at J
  exact J

#print axioms actual_fractional_number
#print axioms theta_shift_actual
#print axioms thetaPhase_equals_centerPair
#print axioms thetaPhase_rank_period
#print axioms unit_phase_order
end AdS5CFT4.Moduli.TorusCenter
