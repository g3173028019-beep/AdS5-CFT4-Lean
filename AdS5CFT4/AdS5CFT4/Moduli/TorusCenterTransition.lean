import AdS5CFT4.Moduli.TorusCenterConnection

/-! Genuine diagonal transition functions on fundamental cycles of the
unit four-torus. For integer charges the U(N) lifts are periodic and
commute, while removing their trace gives determinant-one transitions
with central mismatch in the opposite edge. This proves the actual
selected pair of 't Hooft cocycles, not a general bundle classification. -/
noncomputable section
namespace AdS5CFT4.Moduli.TorusCenter
open Matrix Finset Complex
open scoped BigOperators

def integerCharges {N:ℕ}(m:Fin N→ℤ):Charges N:=fun a=>(m a:ℝ)
def phase (q t:ℝ):ℂ:=Complex.exp ((2*Real.pi*t:ℝ)*Complex.I*(q:ℂ))
def transition {N:ℕ}(q:Charges N)(t:ℝ):Color N:=diagonal (fun a=>phase (q a) t)

theorem phase_norm (q t:ℝ):‖phase q t‖=1:=by
  simp [phase,Complex.norm_exp,Complex.mul_re]

theorem phase_jet (q t:ℝ):
    HasDerivAt (phase q) (2*Real.pi*Complex.I*(q:ℂ)*phase q t) t:=by
  have h:=((hasDerivAt_id t).const_mul (2*Real.pi)).ofReal_comp.mul_const (Complex.I*(q:ℂ))
  convert h.cexp using 1
  · funext s;unfold phase;congr 1;simp only [id_eq];push_cast;ring
  · simp [phase];ring

theorem phase_derivative_connection (q t:ℝ):
    -Complex.I*(deriv (phase q) t)*starRingEnd ℂ (phase q t)=2*Real.pi*(q:ℂ):=by
  rw [(phase_jet q t).deriv]
  have E:phase q t*starRingEnd ℂ (phase q t)=1:=by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_norm]
    norm_num
  calc
    _=(2*Real.pi*(q:ℂ))*(phase q t*starRingEnd ℂ (phase q t)):=by
      linear_combination -(2*Real.pi*(q:ℂ))*phase q t*starRingEnd ℂ (phase q t)*Complex.I_sq
    _=_:=by rw [E,mul_one]

theorem phase_add_time (q s t:ℝ):phase q (s+t)=phase q s*phase q t:=by
  unfold phase
  rw [←Complex.exp_add]
  congr 1
  push_cast;ring

theorem phase_add_charge (a b t:ℝ):phase (a+b) t=phase a t*phase b t:=by
  unfold phase
  rw [←Complex.exp_add]
  congr 1
  push_cast;ring

theorem phase_integer (n:ℤ):phase (n:ℝ) 1=1:=by
  unfold phase
  convert Complex.exp_int_mul_two_pi_mul_I n using 2
  push_cast;ring

theorem transition_unitary {N:ℕ}(q:Charges N)(t:ℝ):
    transition q t*(transition q t)ᴴ=1:=by
  ext a b
  by_cases h:a=b
  · subst b
    simp [transition,Matrix.mul_apply,Matrix.diagonal_apply,Matrix.conjTranspose_apply,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,phase_norm]
  · simp [transition,Matrix.mul_apply,Matrix.diagonal_apply,Matrix.conjTranspose_apply,h,Ne.symm h]

theorem transition_commute {N:ℕ}(q p:Charges N)(s t:ℝ):
    Commute (transition q s) (transition p t):=
  Matrix.commute_diagonal _ _

theorem integer_period {N:ℕ}(m:Fin N→ℤ)(t:ℝ):
    transition (integerCharges m) (t+1)=transition (integerCharges m) t:=by
  unfold transition integerCharges
  congr 1
  funext a
  rw [phase_add_time,phase_integer,mul_one]

theorem determinant_transition {N:ℕ}(q:Charges N)(t:ℝ):
    (transition q t).det=phase (∑a,q a) t:=by
  unfold transition phase
  rw [Matrix.det_diagonal,←Complex.exp_sum]
  congr 1
  push_cast
  rw [mul_sum]

theorem det_centered_transition {N:ℕ}(hp:0<N)(q:Charges N)(t:ℝ):
    (transition (centered q) t).det=1:=by
  rw [determinant_transition,centered_sum hp]
  simp [phase]

def centerPhase {N:ℕ}(m:Fin N→ℤ):ℂ:=phase (-mean (integerCharges m)) 1

theorem centered_period {N:ℕ}(m:Fin N→ℤ)(t:ℝ):
    transition (centered (integerCharges m)) (t+1)=
      centerPhase m • transition (centered (integerCharges m)) t:=by
  ext a b
  by_cases h:a=b
  · subst b
    simp only [transition,Matrix.diagonal_apply_eq,Matrix.smul_apply,smul_eq_mul]
    rw [phase_add_time]
    have E:phase (centered (integerCharges m) a) 1=centerPhase m:=by
      unfold centered centerPhase integerCharges
      rw [sub_eq_add_neg,phase_add_charge,phase_integer,one_mul]
    rw [E,mul_comm]
  · simp [transition,Matrix.diagonal_apply,h]

theorem center_root_of_unity {N:ℕ}(hp:0<N)(m:Fin N→ℤ):
    (centerPhase m)^N=1:=by
  unfold centerPhase phase mean integerCharges
  rw [←Complex.exp_natCast_mul]
  -- rewrite the exponent as an integer multiple of the genuine period
  convert Complex.exp_int_mul_two_pi_mul_I (-(∑a,m a)) using 2
  push_cast
  field_simp [show (N:ℂ)≠0 by exact_mod_cast hp.ne'] <;>ring

/-- Shift by one in x0 or x2 and the actual phase derivative produce
precisely the inhomogeneous part of the Hermitian gauge connection. -/
theorem shift_cycle0 {N:ℕ}(q p:Charges N)(x:X)(a:Fin N):
    A q p (Function.update x 0 (x 0+1)) 1 a a-A q p x 1 a a=
      -Complex.I*(deriv (phase (q a)) (x 1))*starRingEnd ℂ (phase (q a) (x 1)):=by
  rw [phase_derivative_connection]
  simp [A,diagCharge,Function.update_apply,Matrix.smul_apply,Complex.real_smul,
    Complex.ofReal_mul,Complex.ofReal_add]
  ring

theorem shift_cycle2 {N:ℕ}(q p:Charges N)(x:X)(a:Fin N):
    A q p (Function.update x 2 (x 2+1)) 3 a a-A q p x 3 a a=
      -Complex.I*(deriv (phase (p a)) (x 3))*starRingEnd ℂ (phase (p a) (x 3)):=by
  rw [phase_derivative_connection]
  simp [A,diagCharge,Function.update_apply,Matrix.smul_apply,Complex.real_smul,
    Complex.ofReal_mul,Complex.ofReal_add]
  ring

#print axioms phase_derivative_connection
#print axioms integer_period
#print axioms det_centered_transition
#print axioms centered_period
#print axioms center_root_of_unity
#print axioms shift_cycle0
#print axioms shift_cycle2
end AdS5CFT4.Moduli.TorusCenter
