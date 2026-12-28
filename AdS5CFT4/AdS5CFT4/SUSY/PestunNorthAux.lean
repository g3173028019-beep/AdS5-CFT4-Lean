import AdS5CFT4.SUSY.PestunRealClifford
/-! North-pole localization spinors and the auxiliary frame in a common spin transport. See arXiv:0712.2824v3. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.PestunLocal

def basis(a:S16):V:=Pi.single a 1
lemma gam_basis(i:Fin 9)(b:S16):
 gam i *ᵥ basis b=(sign i b:ℝ) • basis (perm i b):=by
 funext a
 rw [actual_gam_vec]
 by_cases H:a=perm i b
 · subst a
   rw [perm_inv,sign_inv]
   simp [basis]
 · have E:perm i a≠b:=by intro E;apply H;rw [←E,perm_inv]
   simp [basis,Pi.single_apply,H,E,Ne.symm H,Ne.symm E]
lemma basis_inner(a b:S16):basis a ⬝ᵥ basis b=(if a=b then 1 else 0):=by
 simp [basis,Pi.single_apply,eq_comm]
def north:V:=basis (true,0)
def worldChiral:M:=gam 0*gam 1*gam 2*gam 3
def rChiral:M:=gam 4*gam 5*gam 6*gam 7
theorem actual_north_chirality:
 gam 8 *ᵥ north= -north ∧ worldChiral *ᵥ north= -north ∧ rChiral *ᵥ north=north:=by
 unfold north worldChiral rChiral
 simp only [←Matrix.mulVec_mulVec,gam_basis,Matrix.mulVec_smul]
 norm_num [sign,perm,ep,es]
def nu0(i:Fin 7):V:=gam (i.castAdd 2) *ᵥ (gam 7 *ᵥ north)
def auxCoord(i:Fin 7):S16:=(true,(![7,6,5,4,3,2,1]:Fin 7→I8) i)
def auxSign(i:Fin 7):ℤ:=![ -1,-1,1,1,-1,-1,1] i
theorem actual_aux_basis(i:Fin 7):
 nu0 i=(auxSign i:ℝ) • basis (auxCoord i):=by
 unfold nu0 north
 simp only [gam_basis,Matrix.mulVec_smul]
 fin_cases i <;>norm_num [Fin.castAdd,sign,perm,ep,es,auxCoord,auxSign]
lemma aux_coord_ne(i:Fin 7):auxCoord i≠(true,0):=by fin_cases i <;>decide
lemma aux_coord_inj(i j:Fin 7):auxCoord i=auxCoord j↔i=j:=by fin_cases i <;>fin_cases j <;>decide
lemma aux_sign_sq(i:Fin 7):(auxSign i:ℝ)*(auxSign i:ℝ)=1:=by
 fin_cases i <;>norm_num [auxSign]
theorem actual_north_norm:north ⬝ᵥ north=1:=by simp [north,basis_inner]
theorem actual_north_aux_orth(i:Fin 7):north ⬝ᵥ nu0 i=0:=by
 rw [actual_aux_basis,north,dotProduct_smul,basis_inner]
 simp [Ne.symm (aux_coord_ne i)]
theorem actual_aux_orth(i j:Fin 7):nu0 i ⬝ᵥ nu0 j=(if i=j then 1 else 0):=by
 rw [actual_aux_basis i,actual_aux_basis j,smul_dotProduct,dotProduct_smul,basis_inner]
 simp only [aux_coord_inj]
 by_cases H:i=j
 · subst j;simp [aux_sign_sq]
 · simp [H]
theorem actual_bottom_gamma(i:Fin 9)(a b:I8):
 basis (true,a) ⬝ᵥ (gam i *ᵥ basis (true,b))=
 if i=8 then -(if a=b then 1 else 0) else 0:=by
 rw [gam_basis,dotProduct_smul,basis_inner]
 fin_cases i <;>simp [perm,sign] <;>split_ifs <;>simp
theorem actual_aux_spatial_orth(i:Fin 7)(j:Fin 9):
 north ⬝ᵥ (gam j *ᵥ nu0 i)=0:=by
 rw [actual_aux_basis,north,Matrix.mulVec_smul,dotProduct_smul]
 change _ * (basis (true,0) ⬝ᵥ (gam j *ᵥ basis (true,(auxCoord i).2)))=_
 rw [actual_bottom_gamma]
 have H:(0:I8)≠(auxCoord i).2:=by
  intro E;apply aux_coord_ne i;apply Prod.ext;rfl;exact E.symm
 simp [H]
theorem actual_aux_spatial_gram(i k:Fin 7)(j:Fin 9):
 nu0 i ⬝ᵥ (gam j *ᵥ nu0 k)=(if i=k then north ⬝ᵥ (gam j *ᵥ north) else 0):=by
 rw [actual_aux_basis i,actual_aux_basis k,north,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul]
 change (auxSign i:ℝ)*((auxSign k:ℝ)*(basis (true,(auxCoord i).2) ⬝ᵥ (gam j *ᵥ basis (true,(auxCoord k).2))))=_
 rw [actual_bottom_gamma,actual_bottom_gamma]
 have E:(auxCoord i).2=(auxCoord k).2↔i=k:=by
  constructor
  · intro H;apply (aux_coord_inj i k).1;exact Prod.ext rfl H
  · intro H;rw [H]
 simp only [E]
 by_cases H:i=k
 · subst k;by_cases J:j=8 <;>simp [J,mul_neg,←mul_assoc,aux_sign_sq]
 · simp [H]

 
 
def alternateNorth(_:Fin 7):V:=north
theorem north_frame_distinction(i:Fin 7):
 north ⬝ᵥ alternateNorth i=1 ∧ north ⬝ᵥ nu0 i=0 ∧ alternateNorth i≠nu0 i:=by
 refine ⟨actual_north_norm,actual_north_aux_orth i,?_⟩
 intro H
 have E:=actual_north_norm
 have F:=actual_north_aux_orth i
 change north=nu0 i at H
 rw [←H,E] at F
 norm_num at F
#print axioms actual_north_chirality
#print axioms actual_aux_orth
#print axioms actual_aux_spatial_gram
#print axioms north_frame_distinction
end AdS5CFT4.SUSY.PestunLocal
