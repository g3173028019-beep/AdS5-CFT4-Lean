import AdS5CFT4.SUSY.SurfaceNormalRadial
import AdS5CFT4.SUSY.KapustinWittenEmbedding
/-! Actual four equator-normal flavours are the (2,2) off-diagonal
block under the previously checked SU2×SU2 in the six of SU4.
Choose the real quaternionic four-vector form explicitly; its
complexification spans all four independent 2×2 entries. The
two charged singlet directions are the orthogonal internal
equatorial plane. The n=0 no-log Dirichlet BF branch has
(h,hbar)=(1/2,1/2), matching its measured compact highest weights.
This is a selected short-representation weight match, not a
proof of a full interacting quantum displacement multiplet. -/
noncomputable section
open Matrix BigOperators Complex
namespace AdS5CFT4.SUSY.SurfaceNormal
open KapustinWitten

def qMat(x:Fin 4→ℂ):TwoMat:=
 !![x 0+Complex.I*x 1,x 2+Complex.I*x 3;-x 2+Complex.I*x 3,x 0-Complex.I*x 1]
def qInv(M:TwoMat):Fin 4→ℂ:=
 ![(M 0 0+M 1 1)/2,(M 0 0-M 1 1)/(2*Complex.I),
   (M 0 1-M 1 0)/2,(M 0 1+M 1 0)/(2*Complex.I)]
lemma qInv_qMat(x:Fin 4→ℂ):qInv (qMat x)=x:=by
 ext i;fin_cases i <;>norm_num [qInv,qMat] <;>field_simp [Complex.I_ne_zero] <;>ring
lemma qMat_qInv(M:TwoMat):qMat (qInv M)=M:=by
 ext i j;fin_cases i <;>fin_cases j <;>norm_num [qInv,qMat] <;>field_simp [Complex.I_ne_zero] <;>ring
theorem actual_real_norm(x:X):(qMat (fun i=>(x i:ℂ))).det=(dot x x:ℂ):=by
 rw [qMat,Matrix.det_fin_two]
 norm_num [dot,Fin.sum_univ_four]
 linear_combination (-(x 1:ℂ)^2-(x 3:ℂ)^2)*Complex.I_mul_I
def rCartan:TwoMat:=diagonal ![(1/2:ℂ),-1/2]
def rRaise:TwoMat:=!![0,1;0,0]
def rLower:TwoMat:=!![0,0;1,0]
def e(i j:Fin 2):TwoMat:=fun a b=>if a=i∧b=j then 1 else 0
def weight(i:Fin 2):ℂ:=if i=0 then 1/2 else -1/2
theorem actual_R_weights(i j:Fin 2):
 rCartan*e i j=weight i • e i j ∧ e i j*rCartanᵀ=weight j • e i j:=by
 constructor <;>ext a b <;>fin_cases i <;>fin_cases j <;>fin_cases a <;>fin_cases b <;>
 norm_num [rCartan,e,weight,Matrix.mul_apply,Fin.sum_univ_two,Matrix.diagonal_apply,Matrix.smul_apply]
theorem highest_and_ladders:
 rRaise*e 0 0=0 ∧ e 0 0*rRaiseᵀ=0 ∧
 rLower*e 0 0=e 1 0 ∧ e 0 0*rLowerᵀ=e 0 1 ∧ rLower*e 0 1=e 1 1:=by
 refine ⟨?_,?_,?_,?_,?_⟩ <;>ext i j <;>fin_cases i <;>fin_cases j <;>
 norm_num [rRaise,rLower,e,Matrix.mul_apply,Fin.sum_univ_two]
theorem actual_polar_action(L R:TwoMat)(hl:special2 L)(hr:special2 R)(x:Fin 4→ℂ):
 spinR L R*polar 0 0 (qMat x)*(spinR L R)ᵀ=
 polar 0 0 (L*qMat x*Rᵀ):=polar_spin4 L R (qMat x) 0 0 hl hr
theorem actual_equator_neutral(a:ℂ)(ha:a≠0)(x:Fin 4→ℂ):
 phaseR a*polar 0 0 (qMat x)*(phaseR a)ᵀ=polar 0 0 (qMat x):=by
 rw [scalar_charges a 0 0 _ ha,mul_zero,mul_zero]
theorem selected_Dirichlet_short:
 dimension 0/2=1/2 ∧
 rCartan*e 0 0=((dimension 0/2:ℝ):ℂ) • e 0 0 ∧
 e 0 0*rCartanᵀ=((dimension 0/2:ℝ):ℂ) • e 0 0:=by
 have D:dimension 0/2=1/2:=by norm_num [dimension]
 have H:=actual_R_weights 0 0
 rw [D]
 refine ⟨rfl,?_,?_⟩
 · norm_num [weight] at H ⊢;exact H.1
 · norm_num [weight] at H ⊢;exact H.2
#print axioms actual_real_norm
#print axioms qMat_qInv
#print axioms actual_R_weights
#print axioms highest_and_ladders
#print axioms selected_Dirichlet_short
end AdS5CFT4.SUSY.SurfaceNormal
