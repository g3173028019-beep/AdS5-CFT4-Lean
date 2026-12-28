import AdS5CFT4.SUSY.SFoldInitial
import AdS5CFT4.SUSY.ModularSpinOrderSix

/-! Selected k=3,4,6 local S-fold rotations and their actual
compensating half-phase at the elliptic SL2Z fixed background.
Reference arXiv:1512.06434 and arXiv:1602.08638 §2.
These are local combined spin action/counts, not a global quotient
construction or a proof of a quantum N=3 SCFT. -/
noncomputable section
open Matrix UpperHalfPlane
open scoped MatrixGroups UpperHalfPlane
namespace AdS5CFT4.SUSY.SFold
open IIBSpin ModularGroup

def foldOrder(k:Fin 3):ℕ:=![3,4,6] k
def ax(k:Fin 3):ℝ:=![1/2,Real.sqrt 2/2,Real.sqrt 3/2] k
def bx(k:Fin 3):ℝ:=![-Real.sqrt 3/2,-Real.sqrt 2/2,-1/2] k
def monodromy(k:Fin 3):SL(2,ℤ):=![IIBSpin.ST*IIBSpin.ST,S,IIBSpin.ST] k
def fixedTau(k:Fin 3):ℍ:=![rho,UpperHalfPlane.I,rho] k

lemma actual_fixed_tau(k:Fin 3):monodromy k • fixedTau k=fixedTau k:=by
 fin_cases k
 · change (IIBSpin.ST*IIBSpin.ST) • rho=rho;rw [mul_smul,ST_fixed,ST_fixed]
 · exact S_fixed
 · exact ST_fixed

lemma norm_half_angle(k:Fin 3):ax k^2+bx k^2=1:=by
 have H2:=Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
 have H3:=Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
 fin_cases k <;> simp [ax,bx] <;> nlinarith

lemma true_half_angle(k:Fin 3):
 ax k=Real.cos (Real.pi/foldOrder k)∧bx k= -Real.sin (Real.pi/foldOrder k):=by
 fin_cases k <;> norm_num [ax,bx,foldOrder,Real.cos_pi_div_three,Real.sin_pi_div_three,
    Real.cos_pi_div_four,Real.sin_pi_div_four,Real.cos_pi_div_six,Real.sin_pi_div_six] <;> ring

lemma sqrt2_sq:((Real.sqrt 2:ℝ):ℂ)^2=2:=by exact_mod_cast Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
lemma sqrt3_sq:((Real.sqrt 3:ℝ):ℂ)^2=3:=by exact_mod_cast Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
lemma h6_square:hphase (ax 2) (bx 2)^2=hphase (ax 0) (bx 0):=by
 simp [hphase,ax,bx]
 push_cast
 linear_combination (sqrt3_sq+Complex.I_sq)/4
lemma h3_square:hphase (ax 0) (bx 0)^2=(-1/2:ℂ)-((Real.sqrt 3:ℝ):ℂ)/2*Complex.I:=by
 simp [hphase,ax,bx]
 push_cast
 have H:((Real.sqrt 3:ℝ):ℂ)^2*Complex.I^2= -3:=by rw [sqrt3_sq,Complex.I_sq];norm_num
 linear_combination H/4
lemma h3_cube:hphase (ax 0) (bx 0)^3= -1:=by
 rw [pow_succ,h3_square]
 simp [hphase,ax,bx]
 push_cast
 have H:((Real.sqrt 3:ℝ):ℂ)^2*Complex.I^2= -3:=by rw [sqrt3_sq,Complex.I_sq];norm_num
 linear_combination H/4
lemma h4_square:hphase (ax 1) (bx 1)^2= -Complex.I:=by
 simp [hphase,ax,bx]
 push_cast
 have H:((Real.sqrt 2:ℝ):ℂ)^2*Complex.I^2= -2:=by rw [sqrt2_sq,Complex.I_sq];norm_num
 linear_combination H/4+(1/4-Complex.I/2)*sqrt2_sq

lemma h6_spin:IsSpinLift IIBSpin.ST rho (hphase (ax 2) (bx 2)):=by
 unfold IsSpinLift modularSpinSq unitPhase
 rw [denom_ST_norm,Complex.ofReal_one,div_one,denom_ST_rho,h6_square]
 apply eq_inv_of_mul_eq_one_left
 simp [hphase,ax,bx,rho]
 push_cast
 have H:((Real.sqrt 3:ℝ):ℂ)^2*Complex.I^2= -3:=by rw [sqrt3_sq,Complex.I_sq];norm_num
 linear_combination -H/4

lemma h3_spin:IsSpinLift (IIBSpin.ST*IIBSpin.ST) rho (hphase (ax 0) (bx 0)):=by
 have K:IsSpinLift IIBSpin.ST (IIBSpin.ST • rho) (hphase (ax 2) (bx 2)):=by
   rw [ST_fixed]
   exact h6_spin
 have J:=lift_compose K h6_spin
 rwa [show hphase (ax 2) (bx 2)*hphase (ax 2) (bx 2)=hphase (ax 0) (bx 0) by rw [←pow_two,h6_square]] at J
lemma h4_spin:IsSpinLift S UpperHalfPlane.I (hphase (ax 1) (bx 1)):=by
 unfold IsSpinLift
 rw [S_spin_sq,h4_square]

theorem correct_physical_lift(k:Fin 3):
 IsSpinLift (monodromy k) (fixedTau k) (hphase (ax k) (bx k)):=by
 fin_cases k
 · exact h3_spin
 · exact h4_spin
 · exact h6_spin

lemma broken_singlet(k:Fin 3):hphase (ax k) (bx k)^4≠1:=by
 fin_cases k
 · change hphase (ax 0) (bx 0)^4≠1
   rw [pow_succ,h3_cube]
   intro E
   have J:=congrArg Complex.re E
   norm_num [hphase,ax,bx,Complex.mul_re] at J
 · change hphase (ax 1) (bx 1)^4≠1
   intro E
   have H:=S_lift_fourth h4_spin
   rw [H] at E
   norm_num at E
 · change hphase (ax 2) (bx 2)^4≠1
   rw [show hphase (ax 2) (bx 2)^4=(hphase (ax 2) (bx 2)^2)^2 by ring,h6_square,h3_square]
   intro E
   have J:=congrArg Complex.re E
   norm_num [Complex.mul_re] at J

theorem selected_fold(k:Fin 3)(v:IIBSpin.V16):
 sK (combined (ax k) (bx k)) *ᵥ v=v↔v∈tripletData:=physical_fixed (norm_half_angle k) (broken_singlet k) v
#print axioms actual_fixed_tau
#print axioms true_half_angle
#print axioms correct_physical_lift
#print axioms selected_fold
end AdS5CFT4.SUSY.SFold
