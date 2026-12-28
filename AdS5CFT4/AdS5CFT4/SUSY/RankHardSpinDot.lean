import Mathlib
/-! Exact spin-orbit operator after the two physical flavour
doublets have been unitarily resolved. E,F,Z denote *actual*
SU(2) linear actions, not scalar labels. Pauli σ·L on the doublet
is [Z F;E −Z], so its quadratic minimal polynomial follows from
the original raising/lowering commutators on the module. -/
noncomputable section
namespace AdS5CFT4.SUSY.RankHard
variable {V:Type*}[AddCommGroup V][Module ℂ V]
abbrev Op(V:Type*)[AddCommGroup V][Module ℂ V]:=V→ₗ[ℂ]V
def spinDot (E F Z:Op V):Op (V×V) where
 toFun x:=(Z x.1+F x.2,E x.1-Z x.2)
 map_add' x y:=by
  ext <;>simp <;>abel
 map_smul' s x:=by
  ext <;>simp [smul_add,smul_sub]
def orbital (E F Z:Op V):Op V:=Z.comp Z+F.comp E+Z
def doubleOrbital (E F Z:Op V):Op (V×V) :=
 LinearMap.prodMap (orbital E F Z) (orbital E F Z)
def hardMass(E F Z:Op V):Op (V×V):=doubleOrbital E F Z-(2:ℂ)•spinDot E F Z
theorem true_spin_square(E F Z:Op V)
 (hE:∀v,Z (E v)=E (Z v)+E v)
 (hF:∀v,Z (F v)=F (Z v)-F v)
 (hEF:∀v,E (F v)=F (E v)+(2:ℂ) • Z v)
 (x:V×V):
 spinDot E F Z (spinDot E F Z x)+spinDot E F Z x=doubleOrbital E F Z x:=by
 ext
 · simp [spinDot,doubleOrbital,orbital,map_add,map_sub]
   rw [hF]
   abel
 · simp [spinDot,doubleOrbital,orbital,map_add,map_sub]
   rw [hE,hEF]
   module
def projHi(A:Op V)(l:ℂ)(x:V):V:=(2*l+1)⁻¹ • (A x+(l+1)•x)
def projLo(A:Op V)(l:ℂ)(x:V):V:=(2*l+1)⁻¹ • (l•x-A x)
theorem projection_sum(A:Op V)(l:ℂ)(h:2*l+1≠0)(x:V):
 projHi A l x+projLo A l x=x:=by
 unfold projHi projLo
 rw [←smul_add,show A x+(l+1)•x+(l•x-A x)=(2*l+1)•x by module,
  smul_smul,inv_mul_cancel₀ h,one_smul]
theorem high_eigen(A:Op V)(l:ℂ)(x:V)(H:A (A x)+A x=(l*(l+1))•x):
 A (projHi A l x)=l•projHi A l x:=by
 unfold projHi
 rw [map_smul,map_add,map_smul,show A (A x)= (l*(l+1))•x-A x from by rw [←H];abel]
 simp only [smul_add,smul_sub,smul_smul]
 module
theorem low_eigen(A:Op V)(l:ℂ)(x:V)(H:A (A x)+A x=(l*(l+1))•x):
 A (projLo A l x)=(-(l+1))•projLo A l x:=by
 unfold projLo
 rw [map_smul,map_sub,map_smul,show A (A x)= (l*(l+1))•x-A x from by rw [←H];abel]
 simp only [smul_add,smul_sub,smul_smul]
 module
theorem mass_eigen(E F Z:Op V)
 (hE:∀v,Z (E v)=E (Z v)+E v)
 (hF:∀v,Z (F v)=F (Z v)-F v)
 (hEF:∀v,E (F v)=F (E v)+(2:ℂ) • Z v)
 (x:V×V)(a:ℂ)(H:spinDot E F Z x=a•x):
 hardMass E F Z x=(a*(a-1))•x:=by
 unfold hardMass
 simp only [LinearMap.sub_apply,LinearMap.smul_apply,←true_spin_square E F Z hE hF hEF,H,map_smul,smul_smul]
 module
theorem actual_two_branches(E F Z:Op V)
 (hE:∀v,Z (E v)=E (Z v)+E v)
 (hF:∀v,Z (F v)=F (Z v)-F v)
 (hEF:∀v,E (F v)=F (E v)+(2:ℂ) • Z v)
 (x:V×V)(l:ℂ)(hl:2*l+1≠0)(H:doubleOrbital E F Z x=(l*(l+1))•x):
 let A:=spinDot E F Z
 x=projHi A l x+projLo A l x ∧
 hardMass E F Z (projHi A l x)= (l*(l-1))•projHi A l x ∧
 hardMass E F Z (projLo A l x)= ((l+1)*(l+2))•projLo A l x:=by
 dsimp
 have J:spinDot E F Z (spinDot E F Z x)+spinDot E F Z x=(l*(l+1))•x:=by
  rw [true_spin_square E F Z hE hF hEF,H]
 refine ⟨(projection_sum _ l hl x).symm,mass_eigen E F Z hE hF hEF _ l (high_eigen _ l x J),?_⟩
 rw [mass_eigen E F Z hE hF hEF _ _ (low_eigen _ l x J)]
 congr 1
 ring
#print axioms true_spin_square
#print axioms projection_sum
#print axioms actual_two_branches
end AdS5CFT4.SUSY.RankHard
