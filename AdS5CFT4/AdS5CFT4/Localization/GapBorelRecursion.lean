import AdS5CFT4.Localization.DGWThreeGaussianIBP
/-! # General rank-independent measured Borel transform
Repeated true Gaussian IBP removes arbitrary powers of Z from each
even polynomial monomial, leaving a coupling-independent rational
kernel. This is an actual integral recursion, not a formal Taylor
transform or an asserted equality to the independent Jacobi family.
-/
noncomputable section
open Real MeasureTheory
namespace AdS5CFT4.Localization.GapBorel
open DGWThreeIBP

def K:ℕ→ℕ→ℕ→ℝ→ℝ
| 0,n,m,t=>t^n/(1+t)^(m+1)
| h+1,n,m,t=>((h:ℝ)+n+1/2)*K h n m t-(m+1:ℝ)*K h (n+1) (m+1) t

theorem base(Z:ℝ)(n m:ℕ)(r:ℝ):
    e Z r*K 0 n m (r^2)=w Z (2*n) (m+1) r:=by
  unfold K w den
  rw [pow_mul]
  ring

theorem K_int{Z:ℝ}(H:0 < Z)(h n m:ℕ):
    Integrable (fun r:ℝ↦e Z r*K h n m (r^2)):=by
  induction h generalizing n m with
  | zero=>simpa only [base] using integrable_w H (2*n) (m+1)
  | succ h ih=>
    apply (((ih n m).const_mul ((h:ℝ)+n+1/2)).sub
      ((ih (n+1) (m+1)).const_mul (m+1:ℝ))).congr
    filter_upwards with r
    change ((h:ℝ)+n+1/2)*(e Z r*K h n m (r^2))-(m+1:ℝ)*(e Z r*K h (n+1) (m+1) (r^2))=_
    rw [K];ring

theorem K_step{Z:ℝ}(H:0 < Z)(h n m:ℕ):
    (∫r:ℝ,e Z r*K (h+1) n m (r^2))=
       ((h:ℝ)+n+1/2)*(∫r:ℝ,e Z r*K h n m (r^2))-
       (m+1:ℝ)*(∫r:ℝ,e Z r*K h (n+1) (m+1) (r^2)):=by
  rw [show (fun r:ℝ↦e Z r*K (h+1) n m (r^2))=
    (fun r:ℝ↦((h:ℝ)+n+1/2)*(e Z r*K h n m (r^2))-
      (m+1:ℝ)*(e Z r*K h (n+1) (m+1) (r^2))) by funext r;rw [K];ring,
    integral_sub ((K_int H h n m).const_mul _)
      ((K_int H h (n+1) (m+1)).const_mul _),integral_const_mul,integral_const_mul]

/-- Actual derivative recurrence with all Gaussian tails controlled,
for arbitrary powers, independent of any rank or choice of matrix polynomial. -/
theorem K_measured{Z:ℝ}(H:0 < Z)(h n m:ℕ):
    Z^h*I Z (2*(h+n)) (m+1)=∫r:ℝ,e Z r*K h n m (r^2):=by
  induction h generalizing n m with
  | zero=>simp only [pow_zero,one_mul,zero_add,base,I]
  | succ h ih=>
    rw [K_step H,←ih n m,←ih (n+1) (m+1)]
    have L:=recurrence H (2*(h+n)) m
    have E:2*(h+1+n)=2*(h+n)+2:=by omega
    have E':2*(h+(n+1))=2*(h+n)+2:=by omega
    rw [E,E',pow_succ,mul_assoc,L]
    push_cast
    ring
#print axioms K_int
#print axioms K_measured
end AdS5CFT4.Localization.GapBorel
