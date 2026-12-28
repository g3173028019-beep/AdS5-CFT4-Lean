import AdS5CFT4.Localization.TTStarLaguerreTower
/-! # The selected normalized tt* Toda chain
The physical highest insertion is (Tr(A²)/2)^n after the fixed
coupling-independent convention for the marginal-source factor.
The subtraction polynomial P_n(y Tr(A²))/(2y)^n has that highest
term and is orthogonal to all earlier radial insertions. The actual
normalized sphere integral gives the tower norms, from which the
literal y-derivatives and tt* nearest-neighbor relation follow.
4d localization/flat-space Ward identification and nonrenormalization
are external physical input, as in arXiv:1602.05971 and 1409.4212.
This is the single radial tower; other same-degree primaries and
nonradial mixing in a larger chiral ring are not proven by it.
-/
noncomputable section
open Real MeasureTheory Filter Polynomial
open scoped Topology
namespace AdS5CFT4.Localization.TTStarToda
open TTStarRadialMeasure TTStarRadialPolynomial TTStarLaguerreTower JanusGaugeFrame

def insertion{N:ℕ}(n:ℕ)(y:ℝ)(u:SU N):ℝ:=(P (shape N) n).eval (y*‖u‖^2)/(2*y)^n
def metric(N n:ℕ)(y:ℝ):ℝ:=(∫u:SU N,(insertion n y u)^2*exp (-y*‖u‖^2))/raw N 0 y
def norm(N n:ℕ)(y:ℝ):ℝ:=(n.factorial:ℝ)*rising (shape N) n/(2*y)^(2*n)

theorem actual_metric{N:ℕ}(H:1<N)(n:ℕ){y:ℝ}(Y:0<y):
    metric N n y=norm N n y:=by
  unfold metric insertion
  simp_rw [div_pow,←pow_mul,show n*2=2*n by omega]
  have E:∀u:SU N,((P (shape N) n).eval (y*‖u‖^2))^2/(2*y)^(2*n)*exp (-y*‖u‖^2)=
      integrand y ((P (shape N) n)^2) u/(2*y)^(2*n):=by
    intro u
    unfold integrand
    rw [eval_pow]
    ring
  simp_rw [E]
  rw [integral_div]
  have A:(raw N 0 y)≠0:=(raw_positive H 0 Y).ne'
  rw [show (∫u:SU N,integrand y ((P (shape N) n)^2) u)/(2*y)^(2*n)/raw N 0 y=
    ((∫u:SU N,integrand y ((P (shape N) n)^2) u)/raw N 0 y)/(2*y)^(2*n) by ring]
  change read H Y ((P (shape N) n)^2)/(2*y)^(2*n)=_
  rw [actual_norm H Y]
  rfl
theorem true_orthogonality{N:ℕ}(H:1<N){m n:ℕ}(E:m≠n){y:ℝ}(Y:0<y):
    (∫u:SU N,insertion m y u*insertion n y u*exp (-y*‖u‖^2))/raw N 0 y=0:=by
  have F:∀u:SU N,insertion m y u*insertion n y u*exp (-y*‖u‖^2)=
      integrand y (P (shape N) m*P (shape N) n) u/((2*y)^m*(2*y)^n):=by
    intro u;unfold insertion integrand;rw [eval_mul];ring
  simp_rw [F]
  rw [integral_div,show (∫u:SU N,integrand y (P (shape N) m*P (shape N) n) u)/((2*y)^m*(2*y)^n)/raw N 0 y=
    ((∫u:SU N,integrand y (P (shape N) m*P (shape N) n) u)/raw N 0 y)/((2*y)^m*(2*y)^n) by ring]
  change read H Y (P (shape N) m*P (shape N) n)/((2*y)^m*(2*y)^n)=0
  rw [orthogonality H Y E,zero_div]

theorem norm_positive{N:ℕ}(H:1<N)(n:ℕ){y:ℝ}(Y:0<y):0<norm N n y:=by
  unfold norm
  have R:=rising_positive (shape_positive H) n
  exact div_pos (mul_pos (by exact_mod_cast Nat.factorial_pos n) R) (by positivity)
theorem norm_zero(N:ℕ)(y:ℝ):norm N 0 y=1:=by simp [norm,rising]
theorem norm_one(N:ℕ)(y:ℝ):norm N 1 y=shape N/(4*y^2):=by
  simp [norm,rising]
  rw [mul_pow]
  norm_num
theorem ratio{N:ℕ}(H:1<N)(n:ℕ){y:ℝ}(Y:0<y):
    norm N (n+1) y/norm N n y=((n:ℝ)+1)*(shape N+n)/(4*y^2):=by
  unfold norm
  rw [Nat.factorial_succ,rising_succ,show 2*(n+1)=2*n+2 by omega,pow_add]
  push_cast
  have R:=rising_positive (shape_positive H) n
  field_simp [R.ne',Y.ne',Nat.factorial_ne_zero]
  <;>ring

def logNorm(N n:ℕ)(y:ℝ):ℝ:=log (norm N n y)
theorem logD{N:ℕ}(H:1<N)(n:ℕ){y:ℝ}(Y:0<y):
    HasDerivAt (logNorm N n) (-(2*(n:ℝ))/y) y:=by
  let K:ℝ:=(n.factorial:ℝ)*rising (shape N) n
  have K0:0<K:=mul_pos (by exact_mod_cast Nat.factorial_pos n) (rising_positive (shape_positive H) n)
  have D:=((hasDerivAt_log (show 2*y≠0 by positivity)).comp y ((hasDerivAt_id' y).const_mul 2)).const_mul (2*(n:ℝ))
  have E:= (hasDerivAt_const y (log K)).sub D
  have F:HasDerivAt (fun t:ℝ↦log K-(2*(n:ℝ))*log (2*t)) (-(2*(n:ℝ))/y) y:=by
    convert E using 1
    · ext t;simp only [Function.comp_def,Pi.sub_apply] <;> ring
    · field_simp [Y.ne'] <;> ring
  apply F.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds Y] with t T
  unfold logNorm norm
  rw [log_div K0.ne' (by positivity),log_pow]
  push_cast
  ring
theorem actual_second{N:ℕ}(H:1<N)(n:ℕ){y:ℝ}(Y:0<y):
    HasDerivAt (deriv (logNorm N n)) (2*(n:ℝ)/y^2) y:=by
  have D:= (hasDerivAt_const y (-(2*(n:ℝ)))).div (hasDerivAt_id' y) Y.ne'
  have F:HasDerivAt (fun t:ℝ↦ -(2*(n:ℝ))/t) (2*(n:ℝ)/y^2) y:=by
    convert D using 1 <;>simp <;>ring
  apply F.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds Y] with t T
  exact (logD H n T).deriv

/-- In this purely y-dependent family ∂τ∂barτ = 1/4 ∂y².
Use actual normalizations, with the identity norm g₀=1. -/
theorem true_Toda{N:ℕ}(H:1<N)(n:ℕ){y:ℝ}(Y:0<y):
    deriv (deriv (logNorm N (n+1))) y/4=
      norm N (n+2) y/norm N (n+1) y-norm N (n+1) y/norm N n y-norm N 1 y:=by
  rw [(actual_second H (n+1) Y).deriv,show n+2=n+1+1 by omega,ratio H (n+1) Y,ratio H n Y,norm_one]
  push_cast
  ring
theorem measured_Toda{N:ℕ}(H:1<N)(n:ℕ){y:ℝ}(Y:0<y):
    deriv (deriv (fun t↦log (metric N (n+1) t))) y/4=
      metric N (n+2) y/metric N (n+1) y-metric N (n+1) y/metric N n y-metric N 1 y:=by
  have E:(fun t↦log (metric N (n+1) t))=ᶠ[𝓝 y] logNorm N (n+1):=by
    filter_upwards [eventually_gt_nhds Y] with t T
    rw [actual_metric H (n+1) T]
    rfl
  have D:=E.deriv
  rw [D.deriv_eq,actual_metric H _ Y,actual_metric H _ Y,actual_metric H _ Y,actual_metric H _ Y]
  exact true_Toda H n Y
#print axioms actual_metric
#print axioms true_orthogonality
#print axioms actual_second
#print axioms measured_Toda
end AdS5CFT4.Localization.TTStarToda
