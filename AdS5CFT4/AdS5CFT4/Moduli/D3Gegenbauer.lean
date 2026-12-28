import AdS5CFT4.Moduli.D3MulticenterHarmonic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-! Solid order-two Gegenbauer coefficients in the R⁶ D3 Green kernel.
The construction is over a commutative ring, so the same *polynomial*
obtained from a real geometric multipole can be evaluated on a complex
null polarization. It is not a fitted coefficient table. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multipoles
open Finset Polynomial
open scoped BigOperators Polynomial
variable {R:Type*} [CommRing R]
def geom2 (n:ℕ) (x:R) := ∑k∈range (n+1),((k:ℕ)+1:R)*x^k

theorem finite_double_geometric (n:ℕ) (x:R) :
    1-(1-x)^2*geom2 n x=x^(n+1)*((n+2:R)-(n+1:R)*x) := by
  induction n with
  | zero => simp [geom2]; ring
  | succ n ih =>
    have s:geom2 (n+1) x=geom2 n x+((n:R)+2)*x^(n+1) := by
      simp [geom2,Finset.sum_range_succ,Nat.cast_add]; ring
    rw [s]; push_cast; rw [pow_succ (n:=n+1)]
    linear_combination (norm:=ring_nf) ih

def arg (b c:R):R[X] := C (2*b)*X-C c*X^2
def approxG (n:ℕ) (b c:R):R[X] := geom2 n (arg b c)
def gegen (n:ℕ) (b c:R) := (approxG n b c).coeff n

theorem approx_remainder (n:ℕ) (b c:R):
    X^(n+1) ∣ 1-(1-arg b c)^2*approxG n b c := by
  rw [approxG,finite_double_geometric]
  apply dvd_mul_of_dvd_left
  apply pow_dvd_pow_of_dvd
  exact ⟨C (2*b)-C c*X,by unfold arg; ring⟩

def rootTrunc (n:ℕ) (z:R) : R[X] := geom2 n (C z*X)
theorem root_remainder (n:ℕ) (z:R) :
    X^(n+1) ∣ 1-(1-C z*X)^2*rootTrunc n z := by
  rw [rootTrunc,finite_double_geometric]
  apply dvd_mul_of_dvd_left; exact pow_dvd_pow_of_dvd (dvd_mul_left _ _) _

theorem root_coeff {j n:ℕ} (le:j≤n) (z:R) : (rootTrunc n z).coeff j=(j+1:R)*z^j := by
  have term (i:ℕ) : (((i:R[X])+1)*(C z*X)^i).coeff j=if j=i then ((i:R)+1)*z^i else 0 := by
    rw [mul_pow,←mul_assoc]
    have we:((i:R[X])+1)*C z^i=C (((i:R)+1)*z^i) := by simp
    rw [we,coeff_C_mul_X_pow]
  unfold rootTrunc geom2; rw [finsetSum_coeff]
  calc
    _ = ∑i∈range (n+1), (if j=i then ((i:R)+1)*z^i else 0) := by
      apply Finset.sum_congr rfl; intro i _; simpa only [Nat.cast_add,Nat.cast_one] using term i
    _ = _ := by simp [Finset.mem_range,le]


/-- Cauchy-pair expression when the quadratic factors over an extension.
No field division, including coincident-root division, is needed. -/
theorem roots_G (n:ℕ) (b c z w:R) (sum:z+w=2*b) (prod:z*w=c):
    gegen n b c=∑kl∈antidiagonal n,((kl.1+1:R)*z^kl.1)*((kl.2+1:R)*w^kl.2) := by
  let A:=rootTrunc n z; let B:=rootTrunc n w; let C₀:=approxG n b c
  let D: R[X] := (1-arg b c)^2
  have factor:(1-arg b c)=(1-C z*X)*(1-C w*X) := by
    unfold arg; rw [←sum,←prod,map_add,map_mul]; ring
  have cand:X^(n+1) ∣ 1-D*(A*B) := by
    have ea:=root_remainder n z; have eb:=root_remainder n w
    convert dvd_add ea (dvd_mul_of_dvd_right eb ((1-C z*X)^2*A)) using 1
    dsimp [D,A,B]; rw [factor]; ring
  have base:X^(n+1) ∣ 1-D*C₀:=approx_remainder n b c
  have diff:X^(n+1) ∣ C₀-A*B := by
    convert dvd_sub (dvd_mul_of_dvd_right cand C₀) (dvd_mul_of_dvd_right base (A*B)) using 1 <;> ring
  have co := (Polynomial.X_pow_dvd_iff.mp diff) n (by omega)
  rw [coeff_sub,sub_eq_zero] at co
  rw [gegen,show (approxG n b c).coeff n=(A*B).coeff n from co,coeff_mul]
  apply Finset.sum_congr rfl; intro kl h
  have h':kl.1+kl.2=n:=Finset.mem_antidiagonal.mp h
  rw [show A.coeff kl.1=(kl.1+1:R)*z^kl.1 from root_coeff (by omega) z,
    show B.coeff kl.2=(kl.2+1:R)*w^kl.2 from root_coeff (by omega) w]

theorem null_gegen (n:ℕ) (b:R) : gegen n b 0=(n+1:R)*(2*b)^n := by
  simp only [gegen,approxG,arg,map_zero,zero_mul,sub_zero]
  exact root_coeff le_rfl (2*b)

#print axioms roots_G
#print axioms null_gegen
end AdS5CFT4.Moduli.Multipoles
