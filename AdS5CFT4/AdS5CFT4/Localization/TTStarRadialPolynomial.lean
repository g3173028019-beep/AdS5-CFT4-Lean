import AdS5CFT4.Localization.TTStarRadialMeasure
/-! # Exact polynomial expectation and radial Stein equation
Use polynomials of the rescaled physical radius y Tr(A²). Their
normalized expectations are independent of y because all actual
moments of the finite-rank Hermitian Gaussian were measured. The
Stein identity below is an identity of real measured integrals for
every polynomial (including curvature-mixing subtractions).
-/
noncomputable section
open Real Polynomial MeasureTheory Finset
namespace AdS5CFT4.Localization.TTStarRadialPolynomial
open TTStarRadialMeasure JanusGaugeFrame

def integrand{N:ℕ}(y:ℝ)(p:ℝ[X])(u:SU N):ℝ:=p.eval (y*‖u‖^2)*exp (-y*‖u‖^2)
theorem monomial_integrand{N:ℕ}(y c:ℝ)(k:ℕ)(u:SU N):
    integrand y (monomial k c) u=(c*y^k)*(‖u‖^(2*k)*exp (-y*‖u‖^2)):=by
  unfold integrand
  rw [eval_monomial,mul_pow,←pow_mul]
  ring
theorem integrable_poly{N:ℕ}(H:1<N){y:ℝ}(Y:0<y)(p:ℝ[X]):
    Integrable (integrand (N:=N) y p) volume:=by
  induction p using Polynomial.induction_on' with
  | add p q ip iq =>
    have E:integrand (N:=N) y (p+q)=integrand y p+integrand y q:=by
      funext u;unfold integrand;simp [mul_add,add_mul]
    rw [E];exact ip.add iq
  | monomial k c =>
    simp_rw [show integrand (N:=N) y (monomial k c)=fun u↦(c*y^k)*(‖u‖^(2*k)*exp (-y*‖u‖^2)) from funext (monomial_integrand y c k)]
    exact (raw_integrable H k Y).const_mul _

def measured{N:ℕ}(y:ℝ)(p:ℝ[X]):ℝ:=(∫u:SU N,integrand y p u)/raw N 0 y

def read{N:ℕ}(H:1<N){y:ℝ}(Y:0<y):ℝ[X] →ₗ[ℝ] ℝ where
  toFun p:=measured (N:=N) y p
  map_add' p q:=by
    unfold measured
    have E:integrand (N:=N) y (p+q)=integrand y p+integrand y q:=by
      funext u;unfold integrand;simp [add_mul]
    simp_rw [E,Pi.add_apply]
    rw [integral_add (integrable_poly H Y p) (integrable_poly H Y q),add_div]
  map_smul' c p:=by
    unfold measured
    have E:integrand (N:=N) y (c•p)=fun u↦c*integrand y p u:=by
      funext u;unfold integrand;simp [eval_smul,smul_eq_mul,mul_assoc]
    rw [E,integral_const_mul]
    simp [smul_eq_mul,mul_div_assoc]

theorem monomial_read{N:ℕ}(H:1<N){y:ℝ}(Y:0<y)(k:ℕ)(c:ℝ):
    read H Y (monomial k c)=c*rising (shape N) k:=by
  change measured (N:=N) y (monomial k c)=_
  unfold measured
  simp_rw [monomial_integrand]
  rw [integral_const_mul,mul_div_assoc]
  change (c*y^k)*(raw N k y/raw N 0 y)=_
  rw [normalized_radial H k Y]
  field_simp [Y.ne']
  <;>ring
theorem power_read{N:ℕ}(H:1<N){y:ℝ}(Y:0<y)(k:ℕ):
    read H Y (X^k)=rising (shape N) k:=by
  simpa [←Polynomial.C_mul_X_pow_eq_monomial] using monomial_read H Y k 1

theorem one_read{N:ℕ}(H:1<N){y:ℝ}(Y:0<y):read H Y 1=1:=by
  simpa [rising] using power_read H Y 0

theorem read_scaling{N:ℕ}(H:1<N){y z:ℝ}(Y:0<y)(Z:0<z)(p:ℝ[X]):
    read H Y p=read H Z p:=by
  induction p using Polynomial.induction_on' with
  | add p q ip iq=>rw [map_add,map_add,ip,iq]
  | monomial k c=>rw [monomial_read,monomial_read]

theorem stein{N:ℕ}(H:1<N){y:ℝ}(Y:0<y)(p:ℝ[X]):
    read H Y (X*p)=shape N*read H Y p+read H Y (X*p.derivative):=by
  induction p using Polynomial.induction_on' with
  | add p q ip iq=>
    simp only [mul_add,map_add,derivative_add,ip,iq]
    ring
  | monomial k c=>
    rw [X_mul_monomial,monomial_read,monomial_read,derivative_monomial]
    cases k with
    | zero=>simp [rising,mul_comm]
    | succ k=>
      rw [Nat.succ_sub_one,X_mul_monomial,monomial_read,rising_succ]
      push_cast
      ring
#print axioms monomial_read
#print axioms read_scaling
#print axioms stein
end AdS5CFT4.Localization.TTStarRadialPolynomial
