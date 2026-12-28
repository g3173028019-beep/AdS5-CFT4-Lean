import AdS5CFT4.Localization.JointHermiteOneMoment
/-! # Factorization of actual joint Wigner-scaled polynomial moments
The exchange correction is controlled by the true normalized
single-trace moments, with an explicit vanishing 1/N bound. The
pair measure is nevertheless the original correlated finite-rank
measure at every N; no independent eigenvalue hypothesis.
-/
noncomputable section
open Real MeasureTheory Finset Filter
open scoped Topology
namespace AdS5CFT4.Localization.JointHermite

def exchangeMoment(N r s:ℕ):ℝ:=
  (∫p:ℝ×ℝ,(scale N*p.1)^r*(scale N*p.2)^s*exchangeKernel N p ∂plane)/(N:ℝ)^2
def productMoment(N r s:ℕ):ℝ:=
  (∫p:ℝ×ℝ,(scale N*p.1)^r*(scale N*p.2)^s*pairKernel N p.1 p.2 ∂plane)/(N:ℝ)^2

theorem exchange_moment_bound{N:ℕ}(hN:0 < N)(r s:ℕ):
    |exchangeMoment N r s|≤(diagMoment N (2*r)+diagMoment N (2*s))/(2*(N:ℝ)):=by
  let u:=scale N
  let f:=fun p:ℝ×ℝ↦(u*p.1)^r*(u*p.2)^s*exchangeKernel N p
  have I:Integrable f plane:=exchange_integrable N _ (monomial_admissible N r s u u)
  have A:Integrable (fun p:ℝ×ℝ↦(u*p.1)^(2*r)*exchangeKernel N p) plane:=by
    simpa using exchange_integrable N _ (monomial_admissible N (2*r) 0 u 0)
  have B:Integrable (fun p:ℝ×ℝ↦(u*p.2)^(2*s)*exchangeKernel N p) plane:=by
    simpa using exchange_integrable N _ (monomial_admissible N 0 (2*s) 0 u)
  have C:∀p:ℝ×ℝ,‖f p‖≤((u*p.1)^(2*r)*exchangeKernel N p+(u*p.2)^(2*s)*exchangeKernel N p)/2:=by
    intro p
    unfold f
    have H:0 ≤ exchangeKernel N p:=sq_nonneg _
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg H]
    have D:|(u*p.1)^r| * |(u*p.2)^s|≤((u*p.1)^(2*r)+(u*p.2)^(2*s))/2:=by
      rw [show 2*r=r*2 by omega,show 2*s=s*2 by omega,pow_mul,pow_mul,←sq_abs ((u*p.1)^r),←sq_abs ((u*p.2)^s)]
      nlinarith [sq_nonneg (|(u*p.1)^r| - |(u*p.2)^s|)]
    exact (mul_le_mul_of_nonneg_right D H).trans_eq (by ring)
  have Q:=integral_mono I.norm ((A.add B).div_const 2) C
  rw [integral_div,integral_add' A B,exchange_power_x,exchange_power_y] at Q
  have P:|∫p:ℝ×ℝ,f p ∂plane|≤(∫x:ℝ,(u*x)^(2*r)*HermiteKernel.kernel N x x ∂stdGaussian+
    ∫x:ℝ,(u*x)^(2*s)*HermiteKernel.kernel N x x ∂stdGaussian)/2:=
      (abs_integral_le_integral_abs.trans Q)
  change |(∫p:ℝ×ℝ,f p ∂plane)/(N:ℝ)^2|≤_
  rw [abs_div,abs_of_nonneg (sq_nonneg (N:ℝ))]
  have R:0<(N:ℝ):=by exact_mod_cast hN
  apply (div_le_iff₀ (sq_pos_of_ne_zero R.ne')).mpr
  unfold diagMoment
  convert P using 1 <;> field_simp [R.ne'] <;> ring

theorem exchange_moment_limit(r s:ℕ):
    Tendsto (fun n:ℕ↦exchangeMoment (n+2) r s) atTop (𝓝 0):=by
  have N: Tendsto (fun n:ℕ↦(n+2:ℝ)⁻¹) atTop (𝓝 0):=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  have H:=(((diagMoment_limit (2*r)).add (diagMoment_limit (2*s))).mul N).const_mul (1/2:ℝ)
  simp only [mul_zero] at H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (H.neg) H
  · filter_upwards with n
    have B:=abs_le.mp (exchange_moment_bound (N:=n+2) (by omega) r s)
    simpa [div_eq_mul_inv,Nat.cast_add,Nat.cast_ofNat,mul_assoc,mul_comm,mul_left_comm] using B.1
  · filter_upwards with n
    have B:=abs_le.mp (exchange_moment_bound (N:=n+2) (by omega) r s)
    simpa [div_eq_mul_inv,Nat.cast_add,Nat.cast_ofNat,mul_assoc,mul_comm,mul_left_comm] using B.2

theorem product_moment_split{N:ℕ}(hN:0 < N)(r s:ℕ):
    productMoment N r s=diagMoment N r*diagMoment N s-exchangeMoment N r s:=by
  let u:=scale N
  let f:=fun p:ℝ×ℝ↦(u*p.1)^r*(u*p.2)^s
  have F:=monomial_admissible N r s u u
  have K(p:ℝ×ℝ):f p*pairKernel N p.1 p.2=f p*directKernel N p-f p*exchangeKernel N p:=by
    unfold pairKernel directKernel exchangeKernel
    ring
  change (∫p,f p*pairKernel N p.1 p.2 ∂plane)/(N:ℝ)^2=_
  simp_rw [K]
  rw [integral_sub (direct_integrable N f F) (exchange_integrable N f F)]
  unfold f
  rw [direct_power]
  unfold diagMoment exchangeMoment u
  ring

theorem product_moment_limit(r s:ℕ):
    Tendsto (fun n:ℕ↦productMoment (n+2) r s) atTop
      (𝓝 (semicircle (fun x↦x^r)*semicircle (fun y↦y^s))):=by
  have H:=((diagMoment_limit r).mul (diagMoment_limit s)).sub (exchange_moment_limit r s)
  rw [sub_zero] at H
  apply H.congr
  intro n
  exact (product_moment_split (N:=n+2) (by omega) r s).symm
#print axioms exchange_moment_bound
#print axioms product_moment_limit
end AdS5CFT4.Localization.JointHermite
