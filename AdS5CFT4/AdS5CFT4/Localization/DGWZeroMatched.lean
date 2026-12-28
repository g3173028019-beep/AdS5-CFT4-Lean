import AdS5CFT4.Localization.DGWZeroPoisson
import AdS5CFT4.Localization.DGWZeroOrbit
/-! # Coupling-exact zero-mode test for the signed SU(2) lattice proposal
The axion average of the entire absolutely convergent modular observable
equals the actual coupling Laplacian of the real zero-instanton massive
localization partition function. This compares independently defined, convergent
quantities, not a finite truncation in inverse coupling. -/
open Real MeasureTheory Set
noncomputable section
namespace AdS5CFT4.Localization.DGWZeroMatched
open DGWZeroBorel DGWZeroGauge DGWZeroOrbit DGWZeroPoisson DGWRadial MassModular

theorem period_eq {y : ℝ} (hy : 0<y) : mean y hy=G 2 (rho y) := by
  let S := ∑' n : ℤ,V (π*y*(n:ℝ)^2)
  have D : 1/2+axis y=sqrt y*S := horizontal hy
  have Q : mean y hy=sqrt y*S := by rw [orbit hy (V_sum hy)];change 1/4+1/2*(axis y+sqrt y*S)=_;linarith only [D]
  have T : S=2*∑' j : ℕ,V ((MassKernel.p j)^2*(π*y)) := by
    unfold S
    rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (fun n ↦by simp) (V_sum hy)]
    simp only [Int.cast_zero,zero_pow (by decide : 2≠0),mul_zero,v0,zero_add,Int.cast_natCast]
    rw [tsum_pnat_eq_tsum_succ (f:=fun n : ℕ ↦V (π*y*(n:ℝ)^2))]
    simp only [nsmul_eq_mul,Nat.cast_ofNat]
    apply congrArg (fun u : ℝ ↦2*u)
    apply tsum_congr;intro j
    apply congrArg V;unfold MassKernel.p;push_cast;ring
  have R : rho y=1/(2*sqrt (π*y)) := by unfold rho;rw [sqrt_mul (by norm_num : 0≤(4:ℝ)),sqrt_mul pi_pos.le];norm_num;ring
  have P : pref (π*y)=sqrt y := by unfold pref;rw [sqrt_mul pi_pos.le];field_simp [(sqrt_pos.2 pi_pos).ne']
  rw [Q,R,zero_gauge (mul_pos pi_pos hy),P,T];ring

theorem actual_partition {y : ℝ} (hy : 0<y) :
    y^2/4*deriv (deriv (fun u ↦deriv (deriv (fun m ↦log (MassHessian.Z 2 (rho u) m))) 0)) y=
      ∫x in (0:ℝ)..1,DGWLattice.theta (IIBR4Lattice.point x y hy) :=
  (operator 2 hy).trans (period_eq hy).symm

#print axioms period_eq
#print axioms actual_partition
end AdS5CFT4.Localization.DGWZeroMatched
