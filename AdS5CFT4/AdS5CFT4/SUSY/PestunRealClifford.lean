import AdS5CFT4.SUSY.TensorTorusCliffordPolarization
/-! Literal real chiral gamma blocks of Pestun 0712.2824v3
Appendix A.11--A.19. E_i is left multiplication by the
octonion unit e_i, e_1=1, Fano triples
(234),(256),(357),(458),(836),(647),(728).
We use zero-based indices; Γ^1...Γ^8 act by the E_i
off-diagonal blocks and Γ^9=diag(I,-I).
Γ^0=I, tildeΓ^0=-I in the Lorentzian 9+1
chiral blocks. All Clifford signs below are checked
from the literal signed permutations, not assumed.
-/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.PestunLocal

abbrev I8:=Fin 8
abbrev S16:=Bool×I8
abbrev V:=S16→ℝ
abbrev M:=Matrix S16 S16 ℝ
def ep(i j:I8):I8:=
 (![![0,1,2,3,4,5,6,7],![1,0,3,2,5,4,7,6],![2,3,0,1,6,7,4,5],
 ![3,2,1,0,7,6,5,4],![4,5,6,7,0,1,2,3],![5,4,7,6,1,0,3,2],
 ![6,7,4,5,2,3,0,1],![7,6,5,4,3,2,1,0]]:I8→I8→I8) i j
def es(i j:I8):ℤ:=
 (![![1,1,1,1,1,1,1,1],![1,-1,1,-1,1,-1,-1,1],![1,-1,-1,1,1,1,-1,-1],
 ![1,1,-1,-1,1,-1,1,-1],![1,-1,-1,-1,-1,1,1,1],![1,1,-1,1,-1,-1,-1,1],
 ![1,1,1,-1,-1,1,-1,-1],![1,-1,1,1,-1,-1,1,-1]]:I8→I8→ℤ) i j
def perm(i:Fin 9)(a:S16):S16:=
 if H:i.val<8 then (!a.1,ep ⟨i.val,H⟩ a.2) else a
def sign(i:Fin 9)(a:S16):ℤ:=
 if H:i.val<8 then
  if a.1 then es ⟨i.val,H⟩ (ep ⟨i.val,H⟩ a.2) else es ⟨i.val,H⟩ a.2
 else if a.1 then -1 else 1
-- The first definition above reads input-column signs.
-- The symmetric γ block has exactly the same row sign.
lemma perm_inv(i:Fin 9):∀a:S16,perm i (perm i a)=a:=by fin_cases i <;>decide
lemma sign_inv(i:Fin 9):∀a:S16,sign i (perm i a)=sign i a:=by fin_cases i <;>decide
lemma sign_sq(i:Fin 9):∀a:S16,sign i a*sign i a=1:=by fin_cases i <;>decide
lemma anti_perm(i j:Fin 9):∀a:S16,perm j (perm i a)=perm i (perm j a):=by
 fin_cases i <;>fin_cases j <;>decide
lemma anti_sign(i j:Fin 9):∀a:S16,i≠j→
 sign i a*sign j (perm i a)= -(sign j a*sign i (perm j a)):=by
 fin_cases i <;>fin_cases j <;>decide

def gam(i:Fin 9):M:=fun a b=>if b=perm i a then (sign i a:ℝ) else 0
theorem actual_gam_vec(i:Fin 9)(v:V)(a:S16):
 (gam i *ᵥ v) a=(sign i a:ℝ)*v (perm i a):=by
 simp [gam,Matrix.mulVec,dotProduct,ite_mul]
theorem actual_gam_sym(i:Fin 9):(gam i)ᵀ=gam i:=by
 ext a b
 change (if a=perm i b then (sign i b:ℝ) else 0)=(if b=perm i a then (sign i a:ℝ) else 0)
 by_cases H:b=perm i a
 · subst b;rw [perm_inv,sign_inv];simp
 · have E:a≠perm i b:=by intro E;apply H;rw [E,perm_inv]
   simp [H,E]
lemma gam_product_entry(i j:Fin 9)(a b:S16):
 (gam i*gam j) a b=(sign i a:ℝ)*(gam j (perm i a) b):=by
 exact actual_gam_vec i (fun k=>gam j k b) a
theorem actual_gam_sq(i:Fin 9):gam i*gam i=1:=by
 ext a b
 rw [gam_product_entry]
 unfold gam
 rw [perm_inv,sign_inv]
 have H:(sign i a:ℝ)*(sign i a:ℝ)=1:=by exact_mod_cast sign_sq i a
 by_cases E:b=a
 · subst b;simp [H]
 · simp [E,Ne.symm E,Matrix.one_apply]
theorem actual_gam_anti(i j:Fin 9)(H:i≠j):gam i*gam j+gam j*gam i=0:=by
 ext a b
 simp only [Matrix.add_apply,Matrix.zero_apply,gam_product_entry,gam,anti_perm i j a]
 have E:(sign i a:ℝ)*(sign j (perm i a):ℝ)= -((sign j a:ℝ)*(sign i (perm j a):ℝ)):=by
  exact_mod_cast anti_sign i j a H
 by_cases B:b=perm i (perm j a)
 · rw [if_pos B,if_pos B]
   rw [E];ring
 · simp [B]
#print axioms actual_gam_sym
#print axioms actual_gam_sq
#print axioms actual_gam_anti
end AdS5CFT4.SUSY.PestunLocal
