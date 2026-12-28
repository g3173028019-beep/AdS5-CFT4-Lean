import AdS5CFT4.Perturbative.XXXCountingDensity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
/-! # Full finite-chain counting mass, independently of the half-filled
sech Fourier calculation. Even before assuming a continuum limit, the
literal differentiated counting function has integral 1-M/L. -/
noncomputable section
namespace AdS5CFT4.Perturbative.XXX.Counting
open Real Finset MeasureTheory
set_option backward.isDefEq.respectTransparency false
theorem rescale_kernel {a:ℝ} (A:0<a) (u:ℝ):
    kernel a u=(a⁻¹*π⁻¹)*(1+(a⁻¹*u)^2)⁻¹:=by
  unfold kernel
  field_simp [A.ne',pi_ne_zero,show a^2+u^2≠0 by positivity,show 1+(a⁻¹*u)^2≠0 by positivity] <;>ring
theorem kernel_L1 {a:ℝ} (A:0<a):Integrable (kernel a):=by
  rw [show kernel a=(fun u=> (a⁻¹*π⁻¹)*(1+(a⁻¹*u)^2)⁻¹) from funext (rescale_kernel A)]
  exact (integrable_inv_one_add_mul_sq (inv_ne_zero A.ne')).const_mul _
theorem kernel_mass {a:ℝ} (A:0<a):(∫u:ℝ,kernel a u)=1:=by
  simp_rw [rescale_kernel A]
  rw [integral_const_mul,integral_univ_inv_one_add_mul_sq,abs_of_pos (inv_pos.mpr A)]
  field_simp [pi_ne_zero,A.ne']
theorem shifted_L1 {a:ℝ} (A:0<a) (r:ℝ):Integrable (fun u=>kernel a (u-r)):=by
  simpa only [sub_eq_add_neg] using (kernel_L1 A).comp_add_right (-r)
theorem shifted_mass {a:ℝ} (A:0<a) (r:ℝ):(∫u:ℝ,kernel a (u-r))=1:=by
  simp_rw [sub_eq_add_neg]
  rw [integral_add_right_eq_self,kernel_mass A]
theorem density_L1 (L M:ℕ) (roots:Fin M→ℝ):Integrable (countDensity L M roots):=by
  have S:Integrable (fun x:ℝ=>∑ j:Fin M,kernel 1 (x-roots j)):=integrable_finsetSum _ fun j _=>shifted_L1 one_pos _
  unfold countDensity
  exact (kernel_L1 (by norm_num: (0:ℝ)<1/2)).sub (S.div_const (L:ℝ))
theorem actual_count_mass (L M:ℕ) (roots:Fin M→ℝ):
    (∫u:ℝ,countDensity L M roots u)=1-(M:ℝ)/(L:ℝ):=by
  unfold countDensity
  have K:∀ j:Fin M,Integrable (fun x:ℝ=>kernel 1 (x-roots j)):=fun j=>shifted_L1 one_pos _
  have S:Integrable (fun x:ℝ=>∑ j:Fin M,kernel 1 (x-roots j)):=integrable_finsetSum _ fun j _=>K j
  rw [integral_sub (kernel_L1 (by norm_num: (0:ℝ)<1/2)) (S.div_const _),kernel_mass (by norm_num: (0:ℝ)<1/2),integral_div,integral_finsetSum _ (fun j _=>K j)]
  simp [shifted_mass one_pos]
theorem no_holes_mass_iff {L M:ℕ} (HL:0<L) (roots:Fin M→ℝ):
    (∫u:ℝ,countDensity L M roots u)=(M:ℝ)/(L:ℝ)↔2*M=L:=by
  rw [actual_count_mass]
  have H:(L:ℝ)≠0:=Nat.cast_ne_zero.mpr HL.ne'
  constructor
  · intro E
    field_simp [H] at E
    exact_mod_cast (show 2*(M:ℝ)=L by linarith)
  · intro E
    have E':(2*(M:ℝ))=L:=by exact_mod_cast E
    field_simp [H]
    linarith
end AdS5CFT4.Perturbative.XXX.Counting
#print axioms AdS5CFT4.Perturbative.XXX.Counting.actual_count_mass
#print axioms AdS5CFT4.Perturbative.XXX.Counting.no_holes_mass_iff
