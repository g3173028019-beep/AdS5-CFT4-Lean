import AdS5CFT4.SUSY.RankHardIntertwiner
/-! Cartesian angular-momentum commutation and Casimir centrality
for the actual ladder representation used by the coupled hard
operator. These identities permit the subsequent gauge/ghost
differential intertwiner in the original four fields. -/
noncomputable section
namespace AdS5CFT4.SUSY.RankHard
open Matrix Complex BigOperators
variable {V:Type*}[AddCommGroup V][Module ℂ V]
variable (E F Z:Op V)
def LX:Op V:=cart E F Z 0
def LY:Op V:=cart E F Z 1
def LZ:Op V:=cart E F Z 2
theorem cart12(hEF:∀v,E (F v)=F (E v)+(2:ℂ)•Z v)(x:V):
 LX E F Z (LY E F Z x)-LY E F Z (LX E F Z x)=I•LZ E F Z x:=by
 simp [LX,LY,LZ,cart,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,
   map_add,map_sub,map_smul,smul_add,smul_sub,smul_smul,hEF]
 match_scalars <;>ring_nf
theorem cart23(hE:∀v,Z (E v)=E (Z v)+E v)
 (hF:∀v,Z (F v)=F (Z v)-F v)(x:V):
 LY E F Z (LZ E F Z x)-LZ E F Z (LY E F Z x)=I•LX E F Z x:=by
 simp [LX,LY,LZ,cart,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,
   map_add,map_sub,map_smul,smul_add,smul_sub,smul_smul,hE,hF]
 module
theorem cart31(hE:∀v,Z (E v)=E (Z v)+E v)
 (hF:∀v,Z (F v)=F (Z v)-F v)(x:V):
 LZ E F Z (LX E F Z x)-LX E F Z (LZ E F Z x)=I•LY E F Z x:=by
 simp [LX,LY,LZ,cart,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,
   map_add,map_sub,map_smul,smul_add,smul_sub,smul_smul,hE,hF]
 match_scalars <;>ring_nf <;>norm_num [Complex.I_sq]
theorem orbital_cart(hEF:∀v,E (F v)=F (E v)+(2:ℂ)•Z v)(x:V):
 orbital E F Z x=LX E F Z (LX E F Z x)+LY E F Z (LY E F Z x)+LZ E F Z (LZ E F Z x):=by
 simp [LX,LY,LZ,cart,orbital,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sub_apply,
   map_add,map_sub,map_smul,smul_add,smul_sub,smul_smul,hEF]
 match_scalars <;>ring_nf <;>norm_num [Complex.I_sq]
lemma Casimir_first(A B C:Op V)
 (hAB:∀v,A (B v)-B (A v)=I•C v)
 (hCA:∀v,C (A v)-A (C v)=I•B v)(x:V):
 A (A (A x))+B (B (A x))+C (C (A x))=
 A (A (A x)+B (B x)+C (C x)):=by
 have H(v:V):B (A v)=A (B v)-I•C v:=by rw [←hAB];abel
 have J(v:V):C (A v)=A (C v)+I•B v:=(sub_eq_iff_eq_add.mp (hCA v)).trans (add_comm _ _)
 rw [H x,J x,map_sub,map_add,map_smul,map_smul,H (B x),J (C x)]
 simp only [map_add]
 module
theorem orbital_comm_x(hE:∀v,Z (E v)=E (Z v)+E v)
 (hF:∀v,Z (F v)=F (Z v)-F v)
 (hEF:∀v,E (F v)=F (E v)+(2:ℂ)•Z v)(x:V):
 orbital E F Z (LX E F Z x)=LX E F Z (orbital E F Z x):=by
 rw [orbital_cart E F Z hEF,orbital_cart E F Z hEF x]
 exact Casimir_first _ _ _ (cart12 E F Z hEF) (cart31 E F Z hE hF) x
theorem orbital_comm_y(hE:∀v,Z (E v)=E (Z v)+E v)
 (hF:∀v,Z (F v)=F (Z v)-F v)
 (hEF:∀v,E (F v)=F (E v)+(2:ℂ)•Z v)(x:V):
 orbital E F Z (LY E F Z x)=LY E F Z (orbital E F Z x):=by
 rw [orbital_cart E F Z hEF,orbital_cart E F Z hEF x]
 have H:=Casimir_first _ _ _ (cart23 E F Z hE hF) (cart12 E F Z hEF) x
 rw [←show LX E F Z (LX E F Z (LY E F Z x))+
    LY E F Z (LY E F Z (LY E F Z x))+LZ E F Z (LZ E F Z (LY E F Z x))=
      LY E F Z (LY E F Z (LY E F Z x))+LZ E F Z (LZ E F Z (LY E F Z x))+LX E F Z (LX E F Z (LY E F Z x)) by abel] at H
 rw [H]
 simp only [map_add]
 abel
theorem orbital_comm_z(hE:∀v,Z (E v)=E (Z v)+E v)
 (hF:∀v,Z (F v)=F (Z v)-F v)
 (hEF:∀v,E (F v)=F (E v)+(2:ℂ)•Z v)(x:V):
 orbital E F Z (LZ E F Z x)=LZ E F Z (orbital E F Z x):=by
 rw [orbital_cart E F Z hEF,orbital_cart E F Z hEF x]
 have H:=Casimir_first _ _ _ (cart31 E F Z hE hF) (cart23 E F Z hE hF) x
 rw [←show LX E F Z (LX E F Z (LZ E F Z x))+
    LY E F Z (LY E F Z (LZ E F Z x))+LZ E F Z (LZ E F Z (LZ E F Z x))=
      LZ E F Z (LZ E F Z (LZ E F Z x))+LX E F Z (LX E F Z (LZ E F Z x))+LY E F Z (LY E F Z (LZ E F Z x)) by abel] at H
 rw [H]
 simp only [map_add]
 abel
#print axioms cart12
#print axioms cart23
#print axioms cart31
#print axioms orbital_cart
#print axioms orbital_comm_x
#print axioms orbital_comm_y
#print axioms orbital_comm_z
end AdS5CFT4.SUSY.RankHard
