import AdS5CFT4.SUSY.KapustinWittenEmbedding
import AdS5CFT4.SUSY.OnShell
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-! The two scalar generators of the complexified Poincare algebra
under the actual GL diagonal SU(2)_l×SU(2)_r. The pseudoreal Weyl basis
identifies the dual internal spinor with the ordinary SU2 spinor.
A charge coefficient is a matrix of intertwiners; diagonal blocks
carry Hom(2_l,2_l) and Hom(2_r,2_r), while off-diagonal blocks carry
different group factors. Derive the complete fixed locus by genuine
matrix conditions, rather than stipulate its dimension. -/
noncomputable section
open scoped Matrix
namespace AdS5CFT4.SUSY.KapustinWitten

def diagI:TwoMat:=!![Complex.I,0;0,-Complex.I]
lemma one_special:special2 (1:TwoMat):=by simp [special2]
lemma neg_special:special2 (-1:TwoMat):=by
 simp [special2,Matrix.det_neg,Fintype.card_fin]
lemma eps_special:special2 singletEps:=by
 constructor
 · ext i j;fin_cases i <;>fin_cases j <;>
   norm_num [singletEps,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,
    Matrix.one_apply]
 · norm_num [singletEps,Matrix.det_fin_two]
lemma diagI_special:special2 diagI:=by
 constructor
 · ext i j;fin_cases i <;>fin_cases j <;>
   norm_num [diagI,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,
    Matrix.one_apply,Complex.I_mul_I,Complex.star_def]
 · norm_num [diagI,Matrix.det_fin_two,Complex.I_mul_I]

lemma same_spin_fixed (X:TwoMat)
 (H:∀g,special2 g→g*X=X*g):X=X 0 0 • (1:TwoMat):=by
 have h01:=congrArg (fun M:TwoMat=>M 0 1) (H diagI diagI_special)
 have h10:=congrArg (fun M:TwoMat=>M 1 0) (H diagI diagI_special)
 have hd:=congrArg (fun M:TwoMat=>M 0 1) (H singletEps eps_special)
 norm_num [diagI,Matrix.mul_apply,Fin.sum_univ_two] at h01 h10
 norm_num [singletEps,Matrix.mul_apply,Fin.sum_univ_two] at hd
 have h01':(2*Complex.I)*X 0 1=0:=by linear_combination h01
 have h10':(2*Complex.I)*X 1 0=0:=by linear_combination -h10
 have z01:X 0 1=0:=(mul_eq_zero.mp h01').resolve_left (by simp [Complex.I_ne_zero])
 have z10:X 1 0=0:=(mul_eq_zero.mp h10').resolve_left (by simp [Complex.I_ne_zero])
 ext i j;fin_cases i <;>fin_cases j <;>
 simp [Matrix.smul_apply,Matrix.one_apply,z01,z10,hd]

def scalarFixed (X Y Z W:TwoMat):Prop:=
 ∀L R,special2 L→special2 R→
  L*X=X*L ∧ L*Y=Y*R ∧ R*Z=Z*L ∧ R*W=W*R

theorem from_actual_spin_action (X Y Z W:TwoMat):
 scalarFixed X Y Z W ↔ ∀L R,special2 L→special2 R→
 spinR L R*Matrix.fromBlocks X Y Z W=Matrix.fromBlocks X Y Z W*spinR L R:=by
 unfold scalarFixed
 constructor
 · intro h L R hl hr
   rcases h L R hl hr with ⟨a,b,c,d⟩
   simp [spinR,Matrix.fromBlocks_multiply,a,b,c,d]
 · intro h L R hl hr
   have k:=h L R hl hr
   simp only [spinR,Matrix.fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add] at k
   exact Matrix.fromBlocks_inj.mp k

theorem exactly_two_scalar_blocks (X Y Z W:TwoMat):
 scalarFixed X Y Z W ↔ ∃u v:ℂ,
   X=u • (1:TwoMat) ∧ Y=0 ∧ Z=0 ∧ W=v • (1:TwoMat):=by
 constructor
 · intro h
   have fx:∀L,special2 L→L*X=X*L:=fun L hl=>(h L 1 hl one_special).1
   have fw:∀R,special2 R→R*W=W*R:=fun R hr=>(h 1 R one_special hr).2.2.2
   have hy:(-1:TwoMat)*Y=Y*1:=(h (-1) 1 neg_special one_special).2.1
   have hz:Z= -Z:=by simpa using (h (-1) 1 neg_special one_special).2.2.1
   have hy':-Y=Y:=by simpa using hy
   have yy:(2:ℂ) • Y=0:=by calc _=Y-(-Y):=by module
                                    _=0:=by rw [hy',sub_self]
   have zz:(2:ℂ) • Z=0:=by calc _=Z-(-Z):=by module
                                    _=0:=by rw [←hz,sub_self]
   exact ⟨X 0 0,W 0 0,same_spin_fixed X fx,
    (smul_eq_zero.mp yy).resolve_left (by norm_num),
    (smul_eq_zero.mp zz).resolve_left (by norm_num),same_spin_fixed W fw⟩
 · rintro ⟨u,v,rfl,rfl,rfl,rfl⟩ L R hl hr
   simp [Matrix.mul_smul,Matrix.smul_mul]

/-- The actual nontrivial scalar Q_l combination of left Weyl slots
uses the left internal two flavors; Q_r uses the complementary right
flavors, in the complex massless on-shell representation with
independent undotted/dotted momenta. -/
def seedL (u:Weyl):RVector:=![u 0,u 1,0,0]
def seedR (v:Weyl):Module.Dual ℂ RVector:=
 v 0 • rCovector 2+v 1 • rCovector 3
lemma seeds_pair (u v:Weyl):seedR v (seedL u)=0:=by
 simp [seedR,seedL,rCovector]
def scalarQ (u v:Weyl)(s t:ℂ)(Ψ:Multiplet):Multiplet:=
 s • wedge (seedL u) Ψ+t • insert (seedR v) Ψ
lemma wedge_sq (x:RVector)(Ψ:Multiplet):wedge x (wedge x Ψ)=0:=by
 unfold wedge
 rw [←mul_assoc,ExteriorAlgebra.ι_sq_zero,zero_mul]
lemma insert_sq (f:Module.Dual ℂ RVector)(Ψ:Multiplet):insert f (insert f Ψ)=0:=by
 exact CliffordAlgebra.contractLeft_contractLeft f Ψ
theorem actual_scalar_nilpotence (u v:Weyl)(s t:ℂ)(Ψ:Multiplet):
 scalarQ u v s t (scalarQ u v s t Ψ)=0:=by
 unfold scalarQ
 have wa (P Q:Multiplet):wedge (seedL u) (P+Q)=wedge (seedL u) P+wedge (seedL u) Q:=by
   simp [wedge,mul_add]
 simp only [wa,map_add,wedge_smul,map_smul,wedge_sq,insert_sq,smul_zero,zero_add,add_zero,smul_smul]
 rw [mul_comm t s,←smul_add,wedge_insert,seeds_pair,zero_smul,smul_zero]
/-- The two seeds are independent operators as one varies the two
Weyl momenta. They do not define the interacting BRST complex. -/
theorem scalarQ_two_directions (s t:ℂ)
 (h:∀u v Ψ,scalarQ u v s t Ψ=0):s=0 ∧ t=0:=by
 have hS:=h ![1,0] 0 1
 have hs:s=0:=by
  have W:seedL ![1,0]=rBasis 0:=by funext i;fin_cases i <;>simp [seedL,rBasis]
  have V:seedR (0:Weyl)=0:=by simp [seedR]
  rw [scalarQ,W,V,show insert 0 (1:Multiplet)=0 by simp [insert],smul_zero,add_zero] at hS
  have ih:=congrArg (insert (rCovector 0)) hS
  rw [map_smul,contract_one_particle,map_zero,if_pos rfl] at ih
  exact (smul_eq_zero.mp ih).resolve_right one_ne_zero
 have hT:=h 0 ![1,0] (wedge (rBasis 2) 1)
 have ht:t=0:=by
  have W:seedR ![1,0]=rCovector 2:=by simp [seedR]
  rw [scalarQ,hs,zero_smul,zero_add,W,contract_one_particle,if_pos rfl] at hT
  exact (smul_eq_zero.mp hT).resolve_right one_ne_zero
 exact ⟨hs,ht⟩
#print axioms exactly_two_scalar_blocks
#print axioms actual_scalar_nilpotence
#print axioms scalarQ_two_directions
end AdS5CFT4.SUSY.KapustinWitten
