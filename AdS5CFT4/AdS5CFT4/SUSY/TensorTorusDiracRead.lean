import AdS5CFT4.SUSY.TensorTorusWeylEquation
import Mathlib.Analysis.Complex.Basic
/-! The six-dimensional chiral equation reduces to the
actual four-dimensional Pauli/adjugate Pauli Dirac
equations with complex mass η. Removing its unit phase
gives the ordinary real massive Dirac operator. -/
noncomputable section
open Matrix
namespace AdS5CFT4.SUSY.TensorSpin

def adjPauli(p:FourMomentum):Bispinor:=
 !![pauli p 1 1,-pauli p 0 1;-pauli p 1 0,pauli p 0 0]
theorem actual_adjPauli(p:FourMomentum):adjPauli p=
 !![↑(p.E-p.z),-(p.x:ℂ)+p.y*Complex.I;-(p.x:ℂ)-p.y*Complex.I,↑(p.E+p.z)]:=by
 ext i j;fin_cases i <;>fin_cases j <;>simp [adjPauli,pauli] <;>ring
theorem actual_adj_eps(p:FourMomentum):adjPauli p= -eps2*(pauli p)ᵀ*eps2:=by
 ext i j;fin_cases i <;>fin_cases j <;>simp [adjPauli,eps2,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
theorem actual_complex_dirac(p:Momentum6)(U V:W2):
 z6 p *ᵥ joinW U V=0↔
 eta p • (eps2 *ᵥ U)+pauli p.p *ᵥ V=0 ∧
 adjPauli p.p *ᵥ (eps2 *ᵥ U)+etaBar p • V=0:=by
 rw [actual_weyl_conditions]
 change (eta p • (eps2 *ᵥ U)+pauli p.p *ᵥ V=0 ∧ lowerEq p U V=0)↔_
 constructor
 · intro E
   refine ⟨E.1,?_⟩
   have A:=congrFun E.2 0;have B:=congrFun E.2 1
   simp [lowerEq,eps2,Matrix.mulVec,dotProduct,Fin.sum_univ_two] at A B
   funext a;fin_cases a <;>
    simp [adjPauli,eps2,Matrix.mulVec,Matrix.vecMul,dotProduct,Fin.sum_univ_two] <;>
    first | linear_combination A | linear_combination -A | linear_combination B | linear_combination -B
 · intro E
   refine ⟨E.1,?_⟩
   have A:=congrFun E.2 0;have B:=congrFun E.2 1
   simp [adjPauli,eps2,Matrix.mulVec,Matrix.vecMul,dotProduct,Fin.sum_univ_two] at A B
   funext a;fin_cases a <;>
    simp [lowerEq,eps2,Matrix.mulVec,dotProduct,Fin.sum_univ_two] <;>
    first | linear_combination A | linear_combination -A | linear_combination B | linear_combination -B

lemma eta_product(p:Momentum6):eta p*etaBar p=(Complex.normSq (eta p):ℂ):=by
 simp [eta,etaBar,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
 ring_nf;rw [Complex.I_sq];ring

def mass(p:Momentum6):ℝ:=‖eta p‖
def phaseW(p:Momentum6)(U:W2):W2:= (eta p/(mass p:ℂ)) • (eps2 *ᵥ U)
theorem actual_real_mass_dirac(p:Momentum6)(H:eta p≠0)(U V:W2)
 (E:z6 p *ᵥ joinW U V=0):
 (mass p:ℂ) • phaseW p U+pauli p.p *ᵥ V=0 ∧
 adjPauli p.p *ᵥ phaseW p U+(mass p:ℂ) • V=0:=by
 obtain ⟨A,B⟩:=(actual_complex_dirac p U V).1 E
 have M:(mass p:ℂ)≠0:=by exact_mod_cast norm_ne_zero_iff.mpr H
 have Q:eta p/(mass p:ℂ)*etaBar p=(mass p:ℂ):=by
  field_simp [M]
  rw [eta_product,←Complex.sq_norm,mass]
  push_cast;ring
 constructor
 · unfold phaseW
   have F:(mass p:ℂ)*(eta p/(mass p:ℂ))=eta p:=by field_simp [M]
   rw [smul_smul,F,A]
 · calc
    _ = (eta p/(mass p:ℂ)) • (adjPauli p.p *ᵥ (eps2 *ᵥ U)+etaBar p • V) := by
      unfold phaseW
      rw [Matrix.mulVec_smul,smul_add,smul_smul,Q]
    _ = 0 := by rw [B,smul_zero]
#print axioms actual_complex_dirac
#print axioms actual_real_mass_dirac
end AdS5CFT4.SUSY.TensorSpin
