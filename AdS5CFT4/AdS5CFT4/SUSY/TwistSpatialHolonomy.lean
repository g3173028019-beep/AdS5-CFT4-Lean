import AdS5CFT4.SUSY.TwistSpatialWeights
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
/-! The actual diagonal Spin(6) holonomy of the spatial-circle
quotient at QR=1/3. The rotor sign corresponds to the geometric
shift by -2π/3 in each internal plane. Its only anti-periodic
positive-half spinor eigenline is the SU(3)-singlet line. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.SpatialTwist
open IIBSpin
def rotor(i:Fin 3)(θ:ℝ):M:=
 ((Real.cos (θ/2):ℝ):ℂ) • (1:M)+((Real.sin (θ/2):ℝ):ℂ) • rB i
def aStep(i:Fin 3):M:=rotor i (2*π/3)
def p:ℂ:=1/2+Complex.I*(Real.sqrt 3:ℝ)/2
def m:ℂ:=1/2-Complex.I*(Real.sqrt 3:ℝ)/2
def phase(s t:Bool):ℂ:=if s=true ∧ t=true then -1 else m
lemma sqrt3C:((Real.sqrt 3:ℝ):ℂ)^2=3:=by exact_mod_cast Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)
lemma p_mul_m:p*m=1:=by
 unfold p m
 ring_nf
 rw [sqrt3C,pow_two Complex.I,Complex.I_mul_I]
 ring
lemma p_square:p^2=p-1:=by
 unfold p
 ring_nf
 rw [sqrt3C,pow_two Complex.I,Complex.I_mul_I]
 ring
lemma p_cube:p*p*p= -1:=by
 rw [←pow_two,p_square,sub_mul,one_mul,←pow_two,p_square]
 ring
lemma m_nonminus:m≠ -1:=by
 intro H
 have E:=congrArg Complex.re H
 norm_num [m,Complex.mul_re] at E
lemma step_formula(i:Fin 3):
 aStep i=(1/2:ℂ) • (1:M)+(((Real.sqrt 3:ℝ):ℂ)/2) • rB i:=by
 unfold aStep rotor
 rw [show (2*π/3)/2=π/3 by ring,Real.cos_pi_div_three,Real.sin_pi_div_three]
 push_cast
 congr 1 <;>ring
def val(w:ℂ):ℂ:=1/2+((Real.sqrt 3:ℝ):ℂ)/2*(Complex.I*w)
lemma val_one:val 1=p:=by unfold val p;ring
lemma val_neg_one:val (-1)=m:=by unfold val m;ring
lemma step_eigen(s t:Bool)(i:Fin 3):
 aStep i *ᵥ basis s t=val (weights s t i) • basis s t:=by
 rw [step_formula,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
     weight_eigen,smul_smul,←add_smul,val]
def mono:M:=aStep 0*aStep 1*aStep 2
lemma phase_vals(s t:Bool):
 val (weights s t 2)*val (weights s t 1)*val (weights s t 0)=phase s t:=by
 have MP:m*p=1:=by rw [mul_comm,p_mul_m]
 have MMP:m*m*p=m:=by rw [mul_assoc,MP,mul_one]
 cases s<;>cases t<;>simp [weights,eSign,val_one,val_neg_one,phase,MP,MMP,p_mul_m,p_cube]
theorem mono_basis(s t:Bool):mono *ᵥ basis s t=phase s t • basis s t:=by
 unfold mono
 rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,step_eigen,Matrix.mulVec_smul,step_eigen,
     Matrix.mulVec_smul,Matrix.mulVec_smul,step_eigen,smul_smul,smul_smul,phase_vals]
lemma coef_add(u v:V4)(s t:Bool):coef (u+v) s t=coef u s t+coef v s t:=by
 simp [coef,Pi.add_apply];ring
lemma coef_smul(z:ℂ)(u:V4)(s t:Bool):coef (z • u) s t=z*coef u s t:=by
 simp [coef,Pi.smul_apply,smul_eq_mul];ring
theorem mono_decompose(u:V4):
 mono *ᵥ u=∑s:Bool,∑t:Bool,(phase s t*coef u s t) • basis s t:=by
 calc
  _=mono *ᵥ (∑s:Bool,∑t:Bool,coef u s t • basis s t):=by rw [basis_complete]
  _=_:=by simp only [Matrix.mulVec_sum,Matrix.mulVec_smul,mono_basis,smul_smul];simp [mul_comm]
theorem mono_coefficient(u:V4)(s t:Bool):
 coef (mono *ᵥ u) s t=phase s t*coef u s t:=by
 rw [mono_decompose]
 simp_rw [bool_sum,coef_add,coef_smul,coefficient_test]
 cases s<;>cases t<;>simp
theorem anti_singlet(u:V4):
 mono *ᵥ u= -u ↔ ∃c:ℂ,u=c • basis true true:=by
 constructor
 · intro H
   have E(s t:Bool):phase s t*coef u s t= -(coef u s t):=by
    have Q:=mono_coefficient u s t
    rw [H,←neg_one_smul ℂ u,coef_smul,neg_one_mul] at Q
    exact Q.symm
   have Z(s t:Bool)(hs:¬(s=true ∧ t=true)):coef u s t=0:=by
    have Q:=E s t;rw [phase,if_neg hs] at Q
    have V:(m+1)*coef u s t=0:=by rw [add_mul,Q,one_mul,neg_add_cancel]
    exact (mul_eq_zero.mp V).resolve_left (fun a=>m_nonminus (eq_neg_of_add_eq_zero_left a))
   refine ⟨coef u true true,?_⟩
   calc
    u=∑s:Bool,∑t:Bool,coef u s t • basis s t:=(basis_complete u).symm
    _=_:=by simp_rw [bool_sum];simp [Z]
 · rintro ⟨c,rfl⟩
   rw [Matrix.mulVec_smul,mono_basis,phase]
   simp
#print axioms mono_basis
#print axioms mono_coefficient
#print axioms anti_singlet
end AdS5CFT4.SUSY.SpatialTwist
