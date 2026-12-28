import AdS5CFT4.SUSY.ShiftedGaussMinors
import Mathlib.Algebra.Ring.GeomSum

/-! # Positive Schur expansion of the finite Gauss alternants
The divided difference for a>b is the ordinary two-variable Schur
polynomial: its coefficients are nonnegative and its absolute value is
maximal when both points lie on the positive radius. -/
noncomputable section
namespace AdS5CFT4.SUSY.Schur
open AdS5CFT4.SUSY.PositiveBlock Finset

def basis (a b:ℕ) (x y:ℂ) := (x*y)^b*∑ j ∈range (a-b),x^j*y^(a-b-1-j)
def envelope (a b:ℕ) (r:ℝ) := ((a-b:ℕ):ℝ)*r^(a+b-1)

theorem basis_identity {a b:ℕ} (ba:b<a) (x y:ℂ) :
    (x-y)*basis a b x y=x^a*y^b-y^a*x^b := by
  have h:=geom_sum₂_mul x y (a-b)
  have g : b+(a-b)=a := by omega
  calc
    _=(x*y)^b*(x^(a-b)-y^(a-b)) := by rw [← h];unfold basis;ring
    _=x^(b+(a-b))*y^b-y^(b+(a-b))*x^b := by rw [mul_pow,pow_add,pow_add];ring
    _=_ := by rw [g]

theorem norm_basis {a b:ℕ} (ba:b<a) {x y:ℂ} {r:ℝ} (hx:‖x‖≤r) (hy:‖y‖≤r) :
    ‖basis a b x y‖≤envelope a b r := by
  have r0:0≤r:=(norm_nonneg _).trans hx
  have termle (j:ℕ) (hj:j∈range (a-b)) : ‖x^j*y^(a-b-1-j)‖≤r^(a-b-1) := by
    rw [norm_mul,norm_pow,norm_pow]
    calc
      _≤r^j*r^(a-b-1-j) := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx _)
        (pow_le_pow_left₀ (norm_nonneg _) hy _) (by positivity) (by positivity)
      _=_ := by rw [←pow_add];congr 1;have:=mem_range.mp hj;omega
  have S:=norm_sum_le_of_le (s:=range (a-b)) (n:=fun _=>r^(a-b-1)) termle
  have P:‖(x*y)^b‖≤r^b*r^b := by
    rw [norm_pow,norm_mul,mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx _) (pow_le_pow_left₀ (norm_nonneg _) hy _)
      (by positivity) (by positivity)
  unfold basis envelope; rw [norm_mul]
  calc
    _≤(r^b*r^b)*(((a-b:ℕ):ℝ)*r^(a-b-1)) := mul_le_mul P (by simpa using S) (norm_nonneg _) (by positivity)
    _=((a-b:ℕ):ℝ)*r^((b+b)+(a-b-1)) := by rw [pow_add,pow_add];ring
    _=_ := by congr 2;omega

def polSum (L:ℝ) (k:ℕ) (x y:ℂ) : ℕ→ℂ
 | 0 => 0
 | n+1 => polSum L k x y n+∑ b∈range n,(schurWeight L k n b:ℂ)*basis n b x y

def major (L:ℝ) (k:ℕ) (r:ℝ) : ℕ→ℝ
 | 0 => 0
 | n+1 => major L k r n+∑ b∈range n,schurWeight L k n b*envelope n b r

theorem norm_partial {L:ℝ} (L0:0<L) {k:ℕ} (k1:0<k) {x y:ℂ} {r:ℝ} (hx:‖x‖≤r) (hy:‖y‖≤r) (n:ℕ) :
    ‖polSum L k x y n‖≤major L k r n := by
  induction n with
  | zero => simp [polSum,major]
  | succ n ih =>
    rw [polSum,major]
    apply (norm_add_le ..).trans (add_le_add ih ?_)
    apply (norm_sum_le ..).trans (sum_le_sum (fun i hi ↦ ?_))
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (schurWeight_nonneg L0 k1 (mem_range.mp hi).le)]
    exact mul_le_mul_of_nonneg_left (norm_basis (mem_range.mp hi) hx hy) (schurWeight_nonneg L0 k1 (mem_range.mp hi).le)

def seedSum (F:ℕ→ℝ) (x:ℂ) (n:ℕ) := ∑ a∈range n,x^a*(F a:ℂ)

theorem partial_identity (L:ℝ) (k:ℕ) (x y:ℂ) (n:ℕ) :
    (x-y)*polSum L k x y n=seedSum (shifted (L+k) k) x n*seedSum (coeff L) y n-
      seedSum (shifted (L+k) k) y n*seedSum (coeff L) x n := by
  let A:=shifted (L+k) k;let B:=coeff L
  change _=seedSum A x n*seedSum B y n-seedSum A y n*seedSum B x n
  induction n with
  | zero => simp [polSum,seedSum]
  | succ n ih =>
    rw [polSum,mul_add,ih,mul_sum]
    have T: (∑ b ∈range n,(x-y)*((schurWeight L k n b:ℂ)*basis n b x y))=
        (x^n*(A n:ℂ)*seedSum B y n+seedSum A x n*(y^n*(B n:ℂ))-
          y^n*(A n:ℂ)*seedSum B x n-seedSum A y n*(x^n*(B n:ℂ))) := by
      simp only [seedSum,mul_sum,sum_mul,←sum_add_distrib,←sum_sub_distrib]
      apply sum_congr rfl; intro i hi
      rw [mul_left_comm (x-y),basis_identity (mem_range.mp hi)]
      change ((A n*B i-A i*B n:ℝ):ℂ)*_=_
      push_cast;ring
    rw [T];simp only [seedSum,sum_range_succ];ring

#print axioms norm_partial
#print axioms partial_identity
end AdS5CFT4.SUSY.Schur
