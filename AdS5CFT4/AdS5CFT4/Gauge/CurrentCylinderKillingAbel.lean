import AdS5CFT4.Gauge.CurrentCylinderKillingNorm
/-! Transverse ℓ=1 projected spectral Abel continuation.
Unlike the longitudinal constant weights, here the true
measured Maxwell weights grow quadratically in n. The actual
complex rational profile and period Fourier tests are both
checked with absolute geometric moments at positive regulator. -/
noncomputable section
namespace AdS5CFT4.Gauge.CurrentCylinder.Killing.AbelVector
open Real Complex Filter Set MeasureTheory Finset
open AdS5CFT4.Gauge.CurrentCylinder.Abel (char char_norm char_pow char_cont z term term_norm E actual_term_moment packet)
open scoped Topology Interval BigOperators
def w(n:ℕ):ℝ:=((n:ℝ)+1)*(n+3)
def weightedTerm(A e:ℝ)(n:ℕ)(sign:ℤ)(t:ℝ):ℂ:=(w n:ℂ)*term A e 2 n sign t
def weightedKernel(A e:ℝ)(sign:ℤ)(t:ℝ):ℂ:=
    (A:ℂ)*z sign e t^4*(3-z sign e t^2)/(1-z sign e t^2)^3
lemma z_bound {e:ℝ}(ep:0<e)(sign:ℤ)(t:ℝ):‖z sign e t‖<1:=by
  unfold z
  rw [norm_mul,char_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_lt_one_iff.mpr (by linarith)
theorem actual_weighted_geometric {e:ℝ}(ep:0<e)(A:ℝ)(sign:ℤ)(t:ℝ):
    HasSum (fun n=>weightedTerm A e n sign t) (weightedKernel A e sign t):=by
  have Z:‖z sign e t^2‖<1:=by
    rw [norm_pow];nlinarith [z_bound ep sign t,norm_nonneg (z sign e t)]
  let q:=z sign e t^2
  have Q:q≠1:=by
    intro H
    have K:‖q‖=1:=by rw [H,norm_one]
    exact (not_lt_of_ge K.ge) Z
  have A2:HasSum (fun n:ℕ=>(n:ℂ)^2*q^n) (q*(1+q)/(1-q)^3):=hasSum_sq_mul_geometric_of_norm_lt_one Z
  have B:HasSum (fun n:ℕ=>(n:ℂ)*q^n) (q/(1-q)^2):=hasSum_coe_mul_geometric_of_norm_lt_one Z
  have H:=((A2.add (B.mul_left 4)).add ((hasSum_geometric_of_norm_lt_one Z).mul_left 3)).mul_left ((A:ℂ)*z sign e t^4)
  convert H using 1
  · funext n
    unfold weightedTerm term w E z q
    push_cast
    rw [←pow_mul]
    have W:(Complex.exp (-(e:ℂ))*char sign t)^(2+2+2*n)=
        Complex.exp (-(e:ℂ))^(2+2+2*n)*char (sign*(↑(2+2+2*n):ℤ)) t:=by
      rw [mul_pow,char_pow]
    push_cast at W
    rw [mul_assoc (A:ℂ),←W,pow_add _ (2+2) (2*n)]
    unfold z
    push_cast
    simp only [←pow_mul]
    norm_num
    ring
  · unfold weightedKernel q
    field_simp [sub_ne_zero.mpr (Ne.symm Q)] <;>ring

#print axioms actual_weighted_geometric
end AdS5CFT4.Gauge.CurrentCylinder.Killing.AbelVector
