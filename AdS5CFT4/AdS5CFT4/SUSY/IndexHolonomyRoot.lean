import AdS5CFT4.SUSY.IndexSupercharge
import AdS5CFT4.SUSY.IndexEntropy
/-! Actual compact PSU odd-root holonomy for the three
SO6 rotation charges and two SO4 rotations. The physical
plane spins are J1=jL+jR, J2=jL−jR in the single compact
twistor frame. The chosen lowering root is the already
checked IndexQ.Q. Its adjoint has inverse phase.
Complex chemical weights as in the independent entropy
sheet d.x+d.y+d.z−d.u−d.v. This is the actual Cartan
matrix conjugation, not an imposed half-charge fugacity.
-/
noncomputable section
open scoped Matrix
namespace AdS5CFT4.SUSY.IndexHolonomy
open SharedGrading Super Super.BPS IndexQ IndexEntropy
def jRight:SMat:=(1/2:ℂ) • (diagEntry (tP 0)-diagEntry (tP 1))
def rAxis(k:Fin 3):SMat:=evenM 0 (rot (Pi.single k 1))
def angles(d:Chem):SMat:=
 (d.u+d.v) • jL+(d.u-d.v) • jRight+
 d.x • rAxis 0+d.y • rAxis 1+d.z • rAxis 2
def angleWeight(d:Chem)(i:IX):ℂ:=angles d i i
theorem actual_cartan(d:Chem):angles d=Matrix.diagonal (angleWeight d):=by
 ext i j
 by_cases h:i=j
 · subst j;simp [angleWeight]
 · rcases i with (i|i)|i <;>rcases j with (j|j)|j <;>fin_cases i <;>fin_cases j <;>
    simp [angles,jL,jRight,rAxis,rot,evenM,diagEntry,tP,tM,Matrix.diagonal_apply,
      Matrix.single_apply,angleWeight] at h ⊢
theorem weight_twistor(d:Chem):angleWeight d (tM 0)=(d.u+d.v)/2:=by
 norm_num [angleWeight,angles,jL,jRight,rAxis,rot,evenM,diagEntry,tP,tM,
   Matrix.single_apply,Matrix.diagonal_apply,smul_eq_mul]
 ring
theorem weight_internal(d:Chem):angleWeight d (.inr 0)=(d.x+d.y+d.z)/2:=by
 norm_num [angleWeight,angles,jL,jRight,rAxis,rot,evenM,diagEntry,tP,tM,spinW,
   Matrix.single_apply,Matrix.diagonal_apply,smul_eq_mul,Fin.sum_univ_three,Pi.single_apply]
 ring
theorem true_root_gap(d:Chem):
 -angleWeight d (tM 0)+angleWeight d (.inr 0)=sheet d/2:=by
 rw [weight_twistor,weight_internal]
 unfold sheet
 ring
def H(d:Chem):SMat:=Matrix.diagonal fun i=>Complex.exp (-(angleWeight d i))
def Hinv(d:Chem):SMat:=Matrix.diagonal fun i=>Complex.exp (angleWeight d i)
theorem actual_hol_inverse(d:Chem):H d*Hinv d=1∧Hinv d*H d=1:=by
 constructor <;>unfold H Hinv <;>rw [Matrix.diagonal_mul_diagonal] <;>
 ext i j <;>by_cases h:i=j <;>simp [Matrix.diagonal_apply,Matrix.one_apply,h,←Complex.exp_add]
theorem actual_root_action(d:Chem):H d*IndexQ.Q*Hinv d=Complex.exp (sheet d/2) • IndexQ.Q:=by
 ext i j
 simp only [H,Hinv,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul,Q,
   Matrix.single_apply]
 by_cases h:i=tM 0 <;>by_cases k:j=(Sum.inr (0:Fin 4) : IX) <;>
 simp [h,k,eq_comm,←Complex.exp_add,true_root_gap]
theorem actual_adjoint_action(d:Chem):H d*IndexQ.Qadj*Hinv d=Complex.exp (-(sheet d/2)) • IndexQ.Qadj:=by
 ext i j
 simp only [H,Hinv,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.smul_apply,smul_eq_mul,Qadj,
    Matrix.neg_apply,Matrix.single_apply]
 by_cases h:i=(Sum.inr (0:Fin 4) : IX) <;>by_cases k:j=tM 0 <;>
 simp [h,k,eq_comm]
 rw [←Complex.exp_add]
 congr 1
 have E:=true_root_gap d
 linear_combination E
theorem actual_phase_iff(d:Chem)(s:ℂ):
 H d*IndexQ.Q*Hinv d=s • IndexQ.Q↔Complex.exp (sheet d/2)=s:=by
 rw [actual_root_action]
 constructor
 · intro E
   have G:=congrArg (fun M:SMat=>M (tM 0) (.inr 0)) E
   simpa [Q,Matrix.single_apply] using G
 · intro E;rw [E]
#print axioms actual_cartan
#print axioms true_root_gap
#print axioms actual_hol_inverse
#print axioms actual_root_action
#print axioms actual_adjoint_action
#print axioms actual_phase_iff
end AdS5CFT4.SUSY.IndexHolonomy
