import AdS5CFT4.SUSY.BoundaryFreeSpinImage
import Mathlib.Analysis.Matrix.Normed
/-! Genuine local free spinor kernel differential equation,
including its canonical normalization as −Γ·∂G. Actual
matrix-valued coordinate derivatives are checked off the
contact singularity, not merely an assigned inverse slash. -/
noncomputable section
open Matrix BigOperators Real
open scoped Matrix.Norms.Elementwise
namespace AdS5CFT4.SUSY.BoundaryFree
open IIBSpin EuInstanton NSBoundary
lemma slash_update(q:Fin 4→ℝ)(i:Fin 4)(t:ℝ):
 euSlash (Function.update q i t)=euSlash q+((t-q i:ℝ):ℂ) • euGamma i:=by
 unfold euSlash
 have E:∀j:Fin 4,((Function.update q i t j:ℝ):ℂ) • euGamma j=
  (q j:ℂ) • euGamma j+if j=i then ((t-q i:ℝ):ℂ) • euGamma i else 0:=by
  intro j;by_cases h:j=i
  · subst j
    simp only [Function.update_self,if_true,Complex.ofReal_sub,←add_smul]
    congr 1;ring
  · simp [Function.update,h]
 simp only [E,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
theorem actual_slash_derivative(q:Fin 4→ℝ)(i:Fin 4):
 HasDerivAt (fun t=>euSlash (Function.update q i t)) (euGamma i) (q i):=by
 have H:HasDerivAt (fun t:ℝ=>t-q i) 1 (q i):=(hasDerivAt_id _).sub_const _
 have D:HasDerivAt (fun t=>euSlash q+((t-q i:ℝ):ℂ) • euGamma i)
  (euGamma i) (q i):=by
  convert (hasDerivAt_const (q i) (euSlash q)).add (H.ofReal_comp.smul_const (euGamma i)) using 1
  · rfl
  · simp
 rw [show (fun t=>euSlash (Function.update q i t))=fun t=>euSlash q+((t-q i:ℝ):ℂ) • euGamma i from funext (slash_update q i)]
 exact D
def spinPref(q:Fin 4→ℝ):ℝ:=2*c4/(norm4 q)^2
lemma actual_spin_pref_derivative(q:Fin 4→ℝ)(h:norm4 q≠0)(i:Fin 4):
 HasDerivAt (fun t=>spinPref (Function.update q i t)) (-8*c4*q i/(norm4 q)^3) (q i):=by
 let d:=norm4 q-q i^2
 have E: (fun t=>spinPref (Function.update q i t))=fun t=>2*c4/(d+t^2)^2:=by
  funext t;unfold spinPref;rw [actual_coordinate_norm]
 rw [E]
 have H:d+q i^2=norm4 q:=by unfold d;ring
 have D:HasDerivAt (fun t:ℝ=>d+t^2) (2*q i) (q i):=by
  convert (hasDerivAt_const (q i) d).add (hasDerivAt_pow 2 (q i)) using 1 <;>norm_num
 have nz:d+(q i)^2≠0:=by rwa [H]
 have G:=(hasDerivAt_const (q i) (2*c4)).div (D.pow 2) (pow_ne_zero _ nz)
 convert G using 1
 simp only [Pi.pow_apply,Nat.cast_ofNat]
 rw [H]
 field_simp [h] <;>ring
def spinJet(q:Fin 4→ℝ)(i:Fin 4):M32:=
 ((-8*c4*q i/(norm4 q)^3:ℝ):ℂ) • euSlash q+(spinPref q:ℂ) • euGamma i
theorem actual_spin_kernel_derivative(q:Fin 4→ℝ)(h:norm4 q≠0)(i:Fin 4):
 HasDerivAt (fun t=>spinKernel (Function.update q i t)) (spinJet q i) (q i):=by
 have D:=(actual_spin_pref_derivative q h i).ofReal_comp.smul (actual_slash_derivative q i)
 rw [Function.update_eq_self] at D
 convert D using 1 <;> first | rfl | (unfold spinJet;rw [add_comm])
theorem actual_spin_from_scalar(q:Fin 4→ℝ)(h:norm4 q≠0):
 spinKernel q= -(∑i:Fin 4,((deriv (fun t=>green (Function.update q i t)) (q i):ℝ):ℂ) • euGamma i):=by
 simp_rw [(true_green_first q h _).deriv]
 unfold spinKernel euSlash
 rw [Finset.smul_sum,←Finset.sum_neg_distrib]
 apply Finset.sum_congr rfl
 intro i _
 rw [smul_smul,←neg_smul]
 congr 1
 push_cast
 ring
theorem actual_free_dirac(q:Fin 4→ℝ)(h:norm4 q≠0):
 (∑i:Fin 4,euGamma i*deriv (fun t=>spinKernel (Function.update q i t)) (q i))=0:=by
 simp_rw [(actual_spin_kernel_derivative q h _).deriv,spinJet,mul_add,mul_smul_comm,euGamma_sq]
 rw [Finset.sum_add_distrib]
 have A:(∑i:Fin 4,((-8*c4*q i/(norm4 q)^3:ℝ):ℂ) • (euGamma i*euSlash q))=
  ((-8*c4/(norm4 q)^3:ℝ):ℂ) • (euSlash q*euSlash q):=by
  conv_rhs=>rw [show euSlash q*euSlash q=(∑i:Fin 4,(q i:ℂ) • euGamma i)*euSlash q by rfl]
  rw [Matrix.sum_mul,Finset.smul_sum]
  simp only [smul_mul_assoc,smul_smul]
  apply Finset.sum_congr rfl;intro i _
  congr 1
  push_cast;ring
 rw [A,physical_slash_sq,smul_smul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,←Nat.cast_smul_eq_nsmul ℂ,smul_smul,←add_smul]
 have H:(norm4 q:ℂ)≠0:=by exact_mod_cast h
 unfold spinPref
 push_cast
 rw [show (-8*(c4:ℂ)/(norm4 q:ℂ)^3)*(norm4 q:ℂ)+4*(2*(c4:ℂ)/(norm4 q:ℂ)^2)=0 by
  field_simp [H];ring,zero_smul]
#print axioms actual_slash_derivative
#print axioms actual_spin_kernel_derivative
#print axioms actual_spin_from_scalar
#print axioms actual_free_dirac
end AdS5CFT4.SUSY.BoundaryFree
