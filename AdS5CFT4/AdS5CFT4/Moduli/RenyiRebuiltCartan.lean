import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic
/-! Reconstructed actual SL(6)/SO(6) Cartan slice of the 20′ gauged
action, not a fitted mass term. Source action convention:
V=Tr(T²)−(Tr T)²/2 and K=Tr[(T⁻¹dT)²]/4 (L=1).
The nonlinear consistent ten-dimensional truncation is an input. -/
noncomputable section
namespace AdS5CFT4.Moduli.RenyiRebuilt
open Real Matrix
def T(u:ℝ):Matrix (Fin 6) (Fin 6) ℝ:=diagonal ![exp u,exp (-u),1,1,1,1]
def invT(u:ℝ):Matrix (Fin 6) (Fin 6) ℝ:=diagonal ![exp (-u),exp u,1,1,1,1]
def dT(u v:ℝ):Matrix (Fin 6) (Fin 6) ℝ:=diagonal ![v*exp u,-v*exp (-u),0,0,0,0]
theorem determinant(u:ℝ):(T u).det=1:=by
  rw [T,det_diagonal];simp [Fin.prod_univ_succ,exp_neg]
theorem inverse(u:ℝ):T u*invT u=1:=by
  unfold T invT;rw [diagonal_mul_diagonal]
  ext i j;fin_cases i <;>fin_cases j <;>norm_num [diagonal_apply,one_apply,exp_neg]
theorem actual_entry_jet(u v:ℝ)(i j:Fin 6):
    HasDerivAt (fun t=>(T (u+t*v)) i j) ((dT u v) i j) 0:=by
  have d:=((hasDerivAt_id (0:ℝ)).mul_const v).const_add u
  have p:HasDerivAt (fun t:ℝ=>exp (u+t*v)) (v*exp u) 0:=by simpa [mul_comm] using d.exp
  have n:HasDerivAt (fun t:ℝ=>exp (-(u+t*v))) (-v*exp (-u)) 0:=by simpa [mul_comm] using d.neg.exp
  fin_cases i <;>fin_cases j <;>simp [T,dT,diagonal_apply]
  all_goals first | exact p | exact n | simpa [neg_add,neg_mul] using n | exact hasDerivAt_const _ _

theorem actual_kinetic(u v:ℝ):
    ((invT u*dT u v)^2).trace/4=v^2/2:=by
  unfold invT dT;rw [diagonal_mul_diagonal,pow_two,diagonal_mul_diagonal,trace_diagonal]
  simp [Fin.sum_univ_succ,exp_neg,Pi.mul_apply];field_simp [(exp_pos u).ne'] <;>ring
def physicalV(u:ℝ):ℝ:=((T u)^2).trace-((T u).trace)^2/2
theorem physical_potential(u:ℝ):physicalV u=2*cosh u^2-8*cosh u-6:=by
  have e:(T u).trace=exp u+exp (-u)+4:=by rw [T,trace_diagonal];simp [Fin.sum_univ_succ];ring
  have g:((T u)^2).trace=(exp u)^2+(exp (-u))^2+4:=by
    unfold T;rw [pow_two,diagonal_mul_diagonal,trace_diagonal]
    simp [Fin.sum_univ_succ,Pi.mul_apply];ring
  rw [physicalV,e,g,Real.cosh_eq,exp_neg];field_simp [(exp_pos u).ne'] <;>ring

def Vd(u:ℝ):ℝ:=4*cosh u*sinh u-8*sinh u
theorem potential_jet(u:ℝ):HasDerivAt physicalV (Vd u) u:=by
  rw [funext physical_potential]
  apply (((((hasDerivAt_cosh u).pow 2).const_mul 2).sub ((hasDerivAt_cosh u).const_mul 8)).sub_const 6).congr_deriv
  simp [Vd];ring
theorem true_BF_mass:physicalV 0= -12 ∧ deriv physicalV 0=0 ∧
    HasDerivAt (deriv physicalV) (-4) 0:=by
  refine ⟨by rw [physical_potential];norm_num,by rw [(potential_jet 0).deriv];norm_num [Vd],?_⟩
  rw [show deriv physicalV=Vd from funext (fun u=>(potential_jet u).deriv)]
  unfold Vd
  convert ((((hasDerivAt_cosh (0:ℝ)).mul (hasDerivAt_sinh 0)).const_mul 4).sub ((hasDerivAt_sinh 0).const_mul 8)) using 1
  · funext u;simp only [Pi.sub_apply,Pi.mul_apply];ring
  · norm_num
#print axioms actual_entry_jet
#print axioms actual_kinetic
#print axioms true_BF_mass
end AdS5CFT4.Moduli.RenyiRebuilt
