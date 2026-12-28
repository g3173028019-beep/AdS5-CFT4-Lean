import AdS5CFT4.Localization.CoulombTorusKernelJets
import AdS5CFT4.Localization.CircleImageJets
/-! Reuse the previous genuine scalar image-jet bounds on
c+x² by replacing the old transverse-radius square by c.
The actual lattice here is arbitrary; both local derivative
bounds must hold on an open preconnected neighborhood before
extracting the second derivative of the sum. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.CoulombTorus

theorem shared_kernel(k:ℕ){c:ℝ}(C:0≤c)(x:ℝ):
    CircleImageKernel.kernel k (sqrt c) x=powerKernel k c x:=by
  unfold CircleImageKernel.kernel powerKernel
  rw [sq_sqrt C,Real.rpow_neg_natCast,zpow_neg,zpow_natCast,one_div]

theorem jet_bound{a c x:ℝ}(A:0 < a)(C:0≤c)(H:a^2≤c+x^2):
    ‖jet 7 c x‖≤(14/a)*powerKernel 7 c x:=by
  have E:a^2≤CircleImageJets.denom (sqrt c) x:=by unfold CircleImageJets.denom;rw [sq_sqrt C];exact H
  have T:=CircleImageJets.first_bound (p:=(7:ℝ)) (by norm_num) A E
  unfold CircleImageJets.jet1 at T
  rw [show (7:ℝ)+1=(8:ℕ) by norm_num,shared_kernel 8 C] at T
  have K7:CircleImageKernel.kernel (7:ℝ) (sqrt c) x=powerKernel 7 c x:=by simpa using shared_kernel 7 C x
  rw [K7] at T
  have J:jet 7 c x= -2*7*x*powerKernel 8 c x:=by unfold jet powerKernel;norm_num;ring
  rw [Real.norm_eq_abs,J]
  norm_num at T ⊢
  exact T

theorem jet2_bound{a c x:ℝ}(A:0 < a)(C:0≤c)(H:a^2≤c+x^2):
    ‖jet2 7 c x‖≤(238/a^2)*powerKernel 7 c x:=by
  have E:a^2≤CircleImageJets.denom (sqrt c) x:=by unfold CircleImageJets.denom;rw [sq_sqrt C];exact H
  have T:=CircleImageJets.second_bound (p:=(7:ℝ)) (by norm_num) A E
  unfold CircleImageJets.jet2 at T
  rw [show (7:ℝ)+1=(8:ℕ) by norm_num,show (7:ℝ)+2=(9:ℕ) by norm_num,
    shared_kernel 8 C,shared_kernel 9 C] at T
  have K7:CircleImageKernel.kernel (7:ℝ) (sqrt c) x=powerKernel 7 c x:=by simpa using shared_kernel 7 C x
  rw [K7] at T
  rw [Real.norm_eq_abs]
  convert T using 1 <;>simp only [jet2,powerKernel] <;>norm_num <;>ring


#print axioms jet_bound
#print axioms jet2_bound
end AdS5CFT4.Localization.CoulombTorus
