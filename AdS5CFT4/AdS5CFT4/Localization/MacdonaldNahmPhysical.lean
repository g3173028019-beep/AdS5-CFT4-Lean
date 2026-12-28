import AdS5CFT4.Localization.MacdonaldLineVacuum
import AdS5CFT4.Localization.DefectIndexThetaResidue
/-! # Independent original Higgsed Nahm-pole half-index normalization
Hatsuda–Okazaki arXiv:2505.14962 Eq.(3.38),(3.42). In these
expressions let t=q^{1/2}u_R² be the product parameter after the
electric/magnetic R-fugacity exchange. The original infinite products
are convergent and nonzero for |q|,|t|<1. Their measured meromorphic
ratio reduces to the same arbitrary-rank minuscule return coefficient.
The identification of Higgsing with the actual line half-index and
its N=4 boundary S-duality are external physical inputs. -/
open Finset Complex
noncomputable section
namespace AdS5CFT4.Localization.MacdonaldLine
open DefectIndexTheta

def nahmVacuum(q t:ℂ)(N:ℕ):ℂ:=
    ∏ k∈range N,poch q (q*t^k)/poch q (t^(k+1))
def nahmFund(q t:ℂ)(n:ℕ):ℂ:=
    poch q q*poch q (q*t)*poch q (q*q*t^n)/
      (poch q t*poch q (q*q)*poch q (q*t^(n+1)))*nahmVacuum q t n
theorem small_argument_nonzero{q z:ℂ}(hq:‖q‖<1)(hz:‖z‖<1):poch q z≠0:=by
  apply poch_nonzero hq
  intro n E
  have H:‖z*q^n‖<1:=by
    rw [norm_mul,norm_pow]
    exact (mul_le_of_le_one_right (norm_nonneg z) (pow_le_one₀ (norm_nonneg q) hq.le)).trans_lt hz
  rw [E,norm_one] at H
  exact lt_irrefl 1 H
theorem q_times_power{q t:ℂ}(hq:‖q‖<1)(ht:‖t‖<1)(n:ℕ):‖q*t^n‖<1:=by
  rw [norm_mul,norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg q) (pow_le_one₀ (norm_nonneg t) ht.le)).trans_lt hq
theorem power_small{t:ℂ}(ht:‖t‖<1)(n:ℕ):‖t^(n+1)‖<1:=by
  rw [norm_pow];exact pow_lt_one₀ (norm_nonneg t) ht (by omega)
theorem nahm_vacuum_ne{q t:ℂ}(hq:‖q‖<1)(ht:‖t‖<1)(N:ℕ):
    nahmVacuum q t N≠0:=by
  unfold nahmVacuum
  apply prod_ne_zero_iff.mpr
  intro k _
  exact div_ne_zero (small_argument_nonzero hq (q_times_power hq ht k)) (small_argument_nonzero hq (power_small ht k))
theorem normalized_nahm_fundamental{q t:ℂ}(hq:‖q‖<1)(ht:‖t‖<1)(n:ℕ):
    nahmFund q t n/nahmVacuum q t (n+1)=(1-t^(n+1))*(1-q)/((1-t)*(1-q*t^n)):=by
  have Q:‖q*q‖<1:=by simpa only [pow_one] using q_times_power hq hq 1
  have P:=small_argument_nonzero hq (q_times_power hq ht (n+1))
  have R:=small_argument_nonzero hq (q_times_power Q ht n)
  have T:=small_argument_nonzero hq (show ‖q*t‖<1 by simpa using q_times_power hq ht 1)
  have U:=small_argument_nonzero hq Q
  have X:=nahm_vacuum_ne hq ht n
  have Z(t:ℂ)(H:‖t‖<1):1-t≠0:=by
    intro E
    have J:t=1:=by linear_combination -E
    rw [J,norm_one] at H;exact (lt_irrefl 1 H)
  have ZT:=Z t ht
  have ZQ:=Z (q*t^n) (q_times_power hq ht n)
  have E:nahmVacuum q t (n+1)=nahmVacuum q t n*(poch q (q*t^n)/poch q (t^(n+1))):=by
    unfold nahmVacuum;rw [prod_range_succ]
  rw [nahmFund,E,show poch q q=(1-q)*poch q (q*q) by rw [split hq q],
      show poch q t=(1-t)*poch q (q*t) by rw [split hq t,mul_comm t q],
      show poch q (q*t^n)=(1-q*t^n)*poch q (q*q*t^n) by rw [split hq (q*t^n)];congr 2;ring,
      show poch q (t^(n+1))=(1-t^(n+1))*poch q (q*t^(n+1)) by rw [split hq (t^(n+1)),mul_comm (t^(n+1)) q]]
  have ZN:=Z (t^(n+1)) (power_small ht n)
  have U':poch q (q^2)≠0:=by simpa [pow_two] using U
  have R':poch q (q^2*t^n)≠0:=by simpa [pow_two] using R
  field_simp [P,R,T,U,U',R',X,ZT,ZQ,ZN] <;> ring
theorem dual_fundamental_real{q t:ℝ}(hq:0<q)(hq1:q<1)(ht:0<t)(ht1:t<1)(n:ℕ):
    nahmFund (q:ℂ) (t:ℂ) n/nahmVacuum (q:ℂ) (t:ℂ) (n+1)=
      ((zeroShift (n+1) q t (vacuum t):ℝ):ℂ):=by
  rw [normalized_nahm_fundamental (by simpa [abs_of_pos hq] using hq1)
      (by simpa [abs_of_pos ht] using ht1),fundamental_regular_return hq hq1 ht ht1]
  push_cast <;> rfl
#print axioms normalized_nahm_fundamental
#print axioms dual_fundamental_real
end AdS5CFT4.Localization.MacdonaldLine
