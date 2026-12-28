import AdS5CFT4.Localization.GapBorelRecursion
import AdS5CFT4.Localization.GapBorelEvenPoly
/-! # Constructed all-rank Borel density from the original Gaussian gap
Use the actual finite Hermite polynomial's even coefficients and
true monomial Gaussian recurrence. The resulting rational function
depends on rank and t only. Equality to the independently proposed
Jacobi polynomial is a separate algebraic problem.
-/
noncomputable section
open Real MeasureTheory Finset Polynomial
namespace AdS5CFT4.Localization.GapBorel
open DGWThreeIBP JointHermite

def D(h:ℕ)(t:ℝ):ℝ:=K h 1 3 t-K h 2 3 t
def delta(Z:ℝ)(h:ℕ)(r:ℝ):ℝ:=w Z (2*(h+1)) 4 r-w Z (2*(h+2)) 4 r
def c(n h:ℕ):ℝ:=(gapPolynomial (n+2)).coeff (2*h)*4^h
def indices(n:ℕ):Finset ℕ:=range ((gapPolynomial (n+2)).natDegree+1)
def generatedB(n:ℕ)(t:ℝ):ℝ:=3/2*∑h∈indices n,c n h*D h t

theorem D_int{Z:ℝ}(H:0 < Z)(h:ℕ):
    Integrable (fun r:ℝ↦e Z r*D h (r^2)):=by
  apply ((K_int H h 1 3).sub (K_int H h 2 3)).congr
  filter_upwards with r
  change e Z r*K h 1 3 (r^2)-e Z r*K h 2 3 (r^2)=e Z r*D h (r^2)
  unfold D;ring

theorem delta_int{Z:ℝ}(H:0 < Z)(h:ℕ):Integrable (delta Z h):=
  (integrable_w H _ _).sub (integrable_w H _ _)

theorem D_measured{Z:ℝ}(H:0 < Z)(h:ℕ):
    (∫r:ℝ,e Z r*D h (r^2))=Z^h*∫r:ℝ,delta Z h r:=by
  rw [show (fun r:ℝ↦e Z r*D h (r^2))=
    (fun r:ℝ↦e Z r*K h 1 3 (r^2)-e Z r*K h 2 3 (r^2)) by funext r;unfold D;ring,
    integral_sub (K_int H h 1 3) (K_int H h 2 3),←K_measured H h 1 3,←K_measured H h 2 3]
  unfold delta
  rw [integral_sub (integrable_w H _ _) (integrable_w H _ _)]
  unfold I;ring

theorem generated_integrable{Z:ℝ}(H:0 < Z)(n:ℕ):
    Integrable (fun r:ℝ↦e Z r*generatedB n (r^2)):=by
  have M:Integrable (fun r:ℝ↦∑h∈indices n,c n h*(e Z r*D h (r^2))):=
    integrable_finsetSum _ (fun h Hh↦(D_int H h).const_mul (c n h))
  apply (M.const_mul (3/2)).congr
  filter_upwards with r
  change 3/2*(∑h∈indices n,c n h*(e Z r*D h (r^2)))=e Z r*generatedB n (r^2)
  have E:(∑h∈indices n,c n h*(e Z r*D h (r^2)))=e Z r*(∑h∈indices n,c n h*D h (r^2)):=by
    rw [mul_sum]
    apply sum_congr rfl
    intro h _
    ring
  rw [E,generatedB]
  ring

theorem generated_measured{Z:ℝ}(H:0 < Z)(n:ℕ):
    (∫r:ℝ,e Z r*generatedB n (r^2))=
      3/2*(∑h∈indices n,c n h*Z^h*(∫r:ℝ,delta Z h r)):=by
  have E:(fun r:ℝ↦e Z r*generatedB n (r^2))=
    (fun r:ℝ↦3/2*(∑h∈indices n,c n h*(e Z r*D h (r^2)))):=by
    funext r
    unfold generatedB
    rw [←mul_assoc,mul_comm (e Z r) (3/2),mul_assoc,mul_sum]
    congr 1
    apply sum_congr rfl
    intro h _
    ring
  rw [E,integral_const_mul,integral_finsetSum _ (fun h _↦(D_int H h).const_mul _)]
  congr 1
  apply sum_congr rfl
  intro h _
  rw [integral_const_mul,D_measured H]
  ring
#print axioms generated_measured
end AdS5CFT4.Localization.GapBorel
