import AdS5CFT4.SUSY.TensorTorusSupertranslation
import Mathlib.Tactic.LinearCombination
/-! Actual free six-dimensional chiral massless Weyl
symbol Z_AB χ^B=0, in the same frame as the checked
superalgebra. For a nonzero compact orthonormal momentum
η the two 4d Weyl components obey a coupled Dirac-type
system. The lower spinor determines the entire solution
iff the real six-momentum is null. Source: free chiral
fermion equation of the (2,0) tensor multiplet, with
no interactions or extended-object charges. -/
noncomputable section
open Matrix
namespace AdS5CFT4.SUSY.TensorSpin

abbrev W2:=Fin 2→ℂ
abbrev W4:=Fin 4→ℂ
def eps2:Bispinor:=!![0,1;-1,0]
def joinW(U V:W2):W4:=![U 0,U 1,V 0,V 1]
def upperW(w:W4):W2:=fun a=>w (undot a)
def lowerW(w:W4):W2:=fun a=>w (dot a)
theorem read_upper(U V:W2):upperW (joinW U V)=U:=by
 funext a;fin_cases a <;>rfl
theorem read_lower(U V:W2):lowerW (joinW U V)=V:=by
 funext a;fin_cases a <;>rfl
theorem join_read(w:W4):joinW (upperW w) (lowerW w)=w:=by
 funext a;fin_cases a <;>rfl

def upperEq(p:Momentum6)(U V:W2):W2:=
 eta p • (eps2 *ᵥ U)+pauli p.p *ᵥ V
def lowerEq(p:Momentum6)(U V:W2):W2:=
 -(pauli p.p)ᵀ *ᵥ U+etaBar p • (eps2 *ᵥ V)
theorem actual_weyl_block(p:Momentum6)(U V:W2):
 z6 p *ᵥ joinW U V=joinW (upperEq p U V) (lowerEq p U V):=by
 funext a
 fin_cases a <;>simp [z6,skew,joinW,upperEq,lowerEq,eps2,Matrix.mulVec,Matrix.vecMul,dotProduct,
  Fin.sum_univ_four,Fin.sum_univ_two] <;>ring
theorem actual_weyl_conditions(p:Momentum6)(U V:W2):
 z6 p *ᵥ joinW U V=0↔upperEq p U V=0 ∧ lowerEq p U V=0:=by
 rw [actual_weyl_block]
 constructor
 · intro H;constructor
   · have E:=congrArg upperW H
     rw [read_upper] at E;exact E
   · have E:=congrArg lowerW H
     rw [read_lower] at E;exact E
 · rintro ⟨hH,hL⟩
   rw [hH,hL]
   funext a;fin_cases a <;>rfl

def transfer(p:Momentum6)(V:W2):W2:= (eta p)⁻¹ • (eps2 *ᵥ (pauli p.p *ᵥ V))
theorem actual_solve_upper(p:Momentum6)(H:eta p≠0)(U V:W2):
 upperEq p U V=0↔U=transfer p V:=by
 constructor
 · intro E
   have E0:=congrFun E 0
   have E1:=congrFun E 1
   simp [upperEq,eps2,Matrix.mulVec,Matrix.vecMul,dotProduct,Fin.sum_univ_two] at E0 E1
   funext a
   fin_cases a <;>simp [transfer,eps2,Matrix.mulVec,Matrix.vecMul,dotProduct,Fin.sum_univ_two] <;>
    field_simp [H] <;>first | linear_combination E1 | linear_combination -E0 | linear_combination -E1 | linear_combination E0
 · intro E;subst U
   funext a
   fin_cases a <;>simp [upperEq,transfer,eps2,Matrix.mulVec,Matrix.vecMul,dotProduct,Fin.sum_univ_two] <;>
   field_simp [H] <;>ring
lemma det_relation(p:Momentum6)(N:sq6 p=0):
 (pauli p.p).det=eta p*etaBar p:=by
 have E:=actual_pf6 p
 rw [N,Complex.ofReal_zero,z6,actual_skew_pf] at E
 rw [Matrix.det_fin_two]
 linear_combination -E
theorem actual_solve_lower(p:Momentum6)(H:eta p≠0)(N:sq6 p=0)(V:W2):
 lowerEq p (transfer p V) V=0:=by
 have E:=det_relation p N
 rw [Matrix.det_fin_two] at E
 funext a
 fin_cases a <;>simp [lowerEq,transfer,eps2,Matrix.mulVec,Matrix.vecMul,dotProduct,Fin.sum_univ_two] <;>
 field_simp [H] <;>first | linear_combination V 0*E | linear_combination -(V 0)*E |
  linear_combination V 1*E | linear_combination -(V 1)*E
theorem actual_nonzero_KK_solution(p:Momentum6)(H:eta p≠0)(N:sq6 p=0)(U V:W2):
 z6 p *ᵥ joinW U V=0↔U=transfer p V:=by
 rw [actual_weyl_conditions,actual_solve_upper p H]
 constructor
 · exact And.left
 · intro E;subst U;exact ⟨rfl,actual_solve_lower p H N V⟩
#print axioms actual_weyl_block
#print axioms actual_nonzero_KK_solution
end AdS5CFT4.SUSY.TensorSpin
