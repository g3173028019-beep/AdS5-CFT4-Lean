import AdS5CFT4.Moduli.D3ThermalGas

/-! The actual Bose/Fermi first radial moments needed by weak
high-temperature scalar and electric screening. They are obtained
from positive exponential modes and ζ(2), independently of the
already checked massless energy density (which uses ζ(4)). -/
noncomputable section
namespace AdS5CFT4.Moduli.WeakThermal
open Real Set MeasureTheory Filter
open scoped BigOperators Topology

def bose1(k p:ℝ):ℝ:=p/(exp (k*p)-1)
def fermi1(k p:ℝ):ℝ:=p/(exp (k*p)+1)
def momentMode(k:ℝ)(n:ℕ)(p:ℝ):ℝ:=p*exp (-(((n:ℝ)+1)*k*p))

theorem moment_mode_integral {k:ℝ}(hk:0<k)(n:ℕ):
    (∫p in Ioi (0:ℝ),momentMode k n p)=(1/k^2)*(1/((n:ℝ)+1)^2):=by
  have H:=Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (r:=((n:ℝ)+1)*k)
    (by norm_num) (by positivity)
  norm_num [Real.Gamma_nat_eq_factorial] at H
  unfold momentMode
  rw [H]
  field_simp

theorem moment_mode_hasSum {k p:ℝ}(hk:0<k)(hp:0<p):
    HasSum (fun n:ℕ=>momentMode k n p) (bose1 k p):=by
  let q:=exp (-(k*p))
  have hq:0<q:=exp_pos _
  have hlt:q<1:=exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hk hp))
  have L(n:ℕ):p*q*q^n=momentMode k n p:=by
    unfold momentMode q
    rw [←exp_natCast_mul,mul_assoc,←exp_add]
    congr 2;ring
  have H:=(hasSum_geometric_of_lt_one hq.le hlt).mul_left (p*q)
  simp_rw [L] at H
  convert H using 1
  unfold bose1 q
  rw [exp_neg]
  have X:1<exp (k*p):=one_lt_exp_iff.mpr (mul_pos hk hp)
  field_simp [show exp (k*p)≠0 from (exp_pos _).ne']
  <;>ring

theorem bose_first_moment {k:ℝ}(hk:0<k):
    (∫p in Ioi (0:ℝ),bose1 k p)=π^2/(6*k^2):=by
  have hsum:HasSum (fun n:ℕ=>1/((n:ℝ)+1)^2) (π^2/6):=by
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  have hm:∀n:ℕ,Integrable (momentMode k n) (volume.restrict (Ioi 0)):=by
    intro n
    apply Integrable.of_integral_ne_zero
    rw [moment_mode_integral hk]
    positivity
  have hn(n:ℕ):(∫p in Ioi (0:ℝ),‖momentMode k n p‖)=(1/k^2)*(1/((n:ℝ)+1)^2):=by
    rw [←moment_mode_integral hk]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro p hp
    dsimp only
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold momentMode;exact mul_nonneg (show 0<p from hp).le (exp_pos _).le)]
  have he:=hasSum_integral_of_summable_integral_norm hm
    (by simpa only [hn] using (hsum.mul_left (1/k^2)).summable)
  have E:(∫p in Ioi (0:ℝ),∑'n:ℕ,momentMode k n p)=∫p in Ioi (0:ℝ),bose1 k p:=
    setIntegral_congr_fun measurableSet_Ioi (fun p hp=>(moment_mode_hasSum hk hp).tsum_eq)
  rw [E] at he
  simp only [moment_mode_integral hk] at he
  rw [he.unique (hsum.mul_left (1/k^2))]
  ring

theorem bose1_int {k:ℝ}(hk:0<k):IntegrableOn (bose1 k) (Ioi 0):=by
  apply Integrable.of_integral_ne_zero
  rw [bose_first_moment hk]
  positivity

theorem fermi_decomp {k p:ℝ}(hk:0<k)(hp:0<p):fermi1 k p=bose1 k p-2*bose1 (2*k) p:=by
  have e:exp ((2*k)*p)=exp (k*p)^2:=by rw [sq,←exp_add];congr 1 <;>ring
  unfold fermi1 bose1
  rw [e]
  have h:1<exp (k*p):=one_lt_exp_iff.mpr (mul_pos hk hp)
  generalize exp (k*p)=X at h ⊢
  rw [show X^2-1=(X-1)*(X+1) by ring]
  field_simp [ne_of_gt (sub_pos.mpr h),show X+1≠0 by linarith] <;>ring

theorem fermi_first_moment {k:ℝ}(hk:0<k):
    (∫p in Ioi (0:ℝ),fermi1 k p)=π^2/(12*k^2):=by
  have k2:0<2*k:=by positivity
  rw [setIntegral_congr_fun measurableSet_Ioi (fun p hp=>fermi_decomp hk hp),
    integral_sub (bose1_int hk) ((bose1_int k2).const_mul 2),integral_const_mul,
    bose_first_moment hk,bose_first_moment k2]
  ring

theorem fermi1_int {k:ℝ}(hk:0<k):IntegrableOn (fermi1 k) (Ioi 0):=by
  apply Integrable.of_integral_ne_zero
  rw [fermi_first_moment hk]
  positivity

theorem combined_first_moment {k:ℝ}(hk:0<k):
    (∫p in Ioi (0:ℝ),bose1 k p+fermi1 k p)=π^2/(4*k^2):=by
  rw [integral_add (bose1_int hk) (fermi1_int hk),bose_first_moment hk,fermi_first_moment hk]
  ring

#print axioms bose_first_moment
#print axioms fermi_first_moment
#print axioms combined_first_moment
end AdS5CFT4.Moduli.WeakThermal
