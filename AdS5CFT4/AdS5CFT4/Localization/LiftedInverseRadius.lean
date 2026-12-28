import AdS5CFT4.Localization.InstantonShell
/-! # True inverse-radius moments for embedding-fermion insertions
The radial concentration theorem alone cannot justify unbounded inverse
radius observables. Obtain the inverse-square moment and integrability
from the actual finite-rank gamma integral. -/
open Real MeasureTheory Set
noncomputable section
namespace AdS5CFT4.Localization.LiftedInverseRadius
open InstantonChiRadial InstantonShell
def invR (n:ℕ) (ρ r:ℝ):=√(N n)/(ρ*r)
theorem inv_sq {ρ:ℝ} (h:0<ρ) (m:ℕ):
    expect (m+1) ρ (fun r ↦1/r^2)=ρ^2/(m+2) := by
  have M:(∫r in Ioi (0:ℝ),1/r^2*w (m+1) ρ r)=moment m 1 ρ := by
    unfold moment;apply setIntegral_congr_fun measurableSet_Ioi;intro r hr
    have nz:r≠0:=ne_of_gt hr
    dsimp only;unfold w;rw [show 4*(m+1)+5=(4*m+5)+4 by omega,pow_add];norm_num;field_simp [nz] <;>ring
  rw [expect,M,exact_moment h,exact_moment h]
  rw [show 2*m+2+1=(2*m+3) by omega,show 2*m+3+1=2*m+4 by omega,
    show 2*(m+1)+2+0=(2*m+3)+1 by omega,show 2*(m+1)+3+0=(2*m+4)+1 by omega]
  rw [Nat.factorial_succ (2*m+3),pow_succ (2*ρ^2) (2*m+4)];push_cast;field_simp (disch:=positivity) <;>ring
theorem l1_inv_sq {ρ:ℝ} (h:0<ρ) (m:ℕ):
    IntegrableOn (fun r ↦1/r^2*w (m+1) ρ r) (Ioi 0) := by
  have K:=inv_sq h m;have P:=pos h (m+1) 0
  apply Integrable.of_integral_ne_zero
  intro bad;unfold expect at K;rw [bad,zero_div] at K
  exact (by positivity:0<ρ^2/((m:ℝ)+2)).ne K
theorem true_inverse {ρ:ℝ} (h:0<ρ) (m:ℕ):
    expect (m+1) ρ (fun r ↦invR (m+1) ρ r^2)=N (m+1)/((m:ℝ)+2) := by
  have R (r:ℝ):invR (m+1) ρ r^2*w (m+1) ρ r=(N (m+1)/ρ^2)*(1/r^2*w (m+1) ρ r) := by
    rw [invR,div_pow,sq_sqrt (by unfold N;positivity),mul_pow];ring
  unfold expect;simp_rw [R];rw [integral_const_mul,mul_div_assoc];change N (m+1)/ρ^2*expect (m+1) ρ _=_
  rw [inv_sq h];field_simp [h.ne'] <;>ring
theorem true_radius {ρ:ℝ} (h:0<ρ) (n:ℕ):
    expect n ρ (fun r ↦scaled n ρ r^2)=1-1/(2*N n) := by
  have E (r:ℝ):scaled n ρ r^2*w n ρ r=(ρ^2/N n)*(r^(2*1)*w n ρ r) := by
    rw [norm_sq,Y];norm_num;ring
  unfold expect;simp_rw [E];rw [integral_const_mul];change (ρ^2/N n*moment n 1 ρ)/moment n 0 ρ=_
  rw [exact_moment h,exact_moment h];simp only [Nat.add_zero,Nat.factorial_succ,pow_succ,N]
  push_cast;field_simp (disch:=positivity) <;>ring
#print axioms true_inverse
#print axioms true_radius
end AdS5CFT4.Localization.LiftedInverseRadius


