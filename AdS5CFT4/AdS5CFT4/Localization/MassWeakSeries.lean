import AdS5CFT4.Localization.MassLaplacianKernel
import Mathlib.Analysis.SpecificLimits.Normed
/-! # True all-order power series of the original rational Matsubara mode
No weak expansion is claimed outside its disk of absolute
convergence. The source Barnes response is the prior literal
mass/coupling Laplacian J, not a separately postulated series.
-/
noncomputable section
open Real Filter Finset
open scoped Topology
namespace AdS5CFT4.Localization.MassWeakSeries
open MassKernel MassLaplacianKernel

def c(k:ℕ):ℝ:=(k+3).choose 3
def d(k:ℕ):ℝ:=(k+2).choose 3
def A(k:ℕ):ℝ:=3*(c k+d k)
theorem A_nonneg(k:ℕ):0 ≤ A k:=by unfold A c d;positivity
theorem c_sum{r:ℝ}(R0:0 ≤ r)(R1:r<1):
    HasSum (fun k↦c k*(-r)^k) (1/(1+r)^4):=by
  have H:=hasSum_choose_mul_geometric_of_norm_lt_one (𝕜:=ℝ) 3 (r:= -r)
    (by rw [Real.norm_eq_abs,abs_neg,abs_of_nonneg R0];exact R1)
  simpa [c,sub_neg_eq_add] using H
theorem d_zero:d 0=0:=by norm_num [d]
theorem d_succ(k:ℕ):d (k+1)=c k:=by unfold d c;rfl
theorem d_sum{r:ℝ}(R0:0 ≤ r)(R1:r<1):
    HasSum (fun k↦d k*(-r)^k) ((-r)/(1+r)^4):=by
  have H:HasSum (fun k↦d (k+1)*(-r)^(k+1)) ((-r)/(1+r)^4):=by
    convert (c_sum R0 R1).mul_left (-r) using 1
    · funext k;rw [d_succ,pow_succ];ring
    · ring
  have E:HasSum (fun k↦d k*(-r)^k) ((-r)/(1+r)^4+∑k∈range 1,d k*(-r)^k):=
    (hasSum_nat_add_iff' 1).mp (by simpa using H)
  simpa [d_zero] using E

theorem rational_sum{r:ℝ}(R0:0 ≤ r)(R1:r<1):
    HasSum (fun k↦A k*(-r)^k) (3*(1-r)/(1+r)^4):=by
  convert ((c_sum R0 R1).add (d_sum R0 R1)).mul_left 3 using 1
  · funext k;unfold A;ring
  · ring

def coeff(j k:ℕ)(x:ℝ):ℝ:=(-1)^k*A k*x^(2*(k+1))/(p j)^(2*k+3)
theorem term_series(j:ℕ){x:ℝ}(X:|x|<p j):
    HasSum (fun k↦coeff j k x) (term j x):=by
  let z:=x^2/(p j)^2
  have P:=p_pos j
  have Z0:0≤z:=by unfold z;positivity
  have Z1:z<1:=by
    unfold z;apply (div_lt_one (by positivity)).2
    have E:=pow_lt_pow_left₀ X (abs_nonneg x) (by decide:(2:ℕ)≠0)
    simpa [sq_abs] using E
  convert (rational_sum Z0 Z1).mul_left (z/p j) using 1
  · funext k
    unfold coeff z
    rw [show -(x^2/(p j)^2)=(-1:ℝ)*(x^2/(p j)^2) by ring,mul_pow,div_pow,←pow_mul,←pow_mul]
    rw [show 2*(k+1)=2*k+2 by omega,show 2*k+3=2*k+2+1 by omega,pow_add,pow_succ,pow_add]
    field_simp [P.ne'] <;>ring
  · unfold term z;field_simp [P.ne'] <;>ring

theorem positive_sum{r:ℝ}(R0:0 ≤ r)(R1:r<1):
    Summable (fun k↦A k*r^k):=by
  have H:=hasSum_choose_mul_geometric_of_norm_lt_one (𝕜:=ℝ) 3 (r:=r)
    (by rw [Real.norm_eq_abs,abs_of_nonneg R0];exact R1)
  have D:Summable (fun k↦d k*r^k):=by
    apply (summable_nat_add_iff 1).mp
    convert H.summable.mul_left r using 1
    funext k;rw [d_succ,pow_succ];unfold c;ring
  convert (H.summable.add D).mul_left (3:ℝ) using 1
  funext k;unfold A c;ring

theorem p_ge_one(j:ℕ):1≤p j:=by unfold p;linarith [Nat.cast_nonneg (α:=ℝ) j]
theorem coefficient_abs(j k:ℕ)(x:ℝ):
    |coeff j k x|=A k*|x|^(2*(k+1))/(p j)^(2*k+3):=by
  unfold coeff
  simp [abs_div,abs_mul,abs_pow,abs_of_nonneg (A_nonneg k),abs_of_pos (p_pos j)]

theorem abs_bound(j k:ℕ){x R:ℝ}(B:|x|≤R):
    |coeff j k x|≤(A k*R^2*(R^2)^k)*(1/(p j)^3):=by
  have R0:= (abs_nonneg x).trans B
  have P:=p_pos j
  rw [coefficient_abs]
  calc
    _≤A k*R^(2*(k+1))/(p j)^(2*k+3):=by gcongr <;>exact A_nonneg k
    _≤A k*R^(2*(k+1))/(p j)^3:=by
      apply div_le_div_of_nonneg_left (mul_nonneg (A_nonneg k) (pow_nonneg R0 _)) (by positivity)
      exact pow_le_pow_right₀ (p_ge_one j) (by omega)
    _=_:=by rw [pow_mul,pow_succ];ring

theorem k_majorant {R:ℝ}(R0:0 ≤ R)(R1:R<1):
    Summable (fun k↦A k*R^2*(R^2)^k):=by
  have P:0≤R^2:=by positivity
  have Q:R^2<1:=by nlinarith
  convert (positive_sum P Q).mul_right (R^2) using 1
  funext k;ring
#print axioms term_series
#print axioms abs_bound
#print axioms k_majorant
end AdS5CFT4.Localization.MassWeakSeries
