import AdS5CFT4.SUSY.AnalyticOddGeneric
/-! Five-point leading odd orbit. Keep the previous actual
four-point generic determinant and add the independent
fifth response from the literal fractional supermatrix.
Each 20-dimensional odd block splits into a genuine 16
parameter orbit plus four independent residual directions.
This is only the leading bosonic-locus quotient, not a
construction of a full quantum five-point invariant.
-/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.AnalyticWard.Five
open AnalyticWard
variable {R:Type*}[Field R]
abbrev EndVec(R:Type*):=Fin 4→R
abbrev Block(R:Type*):=Params R × EndVec R
def entryPair(k:Fin 4):Fin 2×Fin 2:=finProdFinEquiv.symm k
def responseAt(X Y:M2 R)(U:Params R):M2 R:=
 asMat U 0+asMat U 1*Y+X*asMat U 2+X*asMat U 3*Y
theorem literal_response_at(X Y:M2 R)(U V:Params R):
 delta (bosonic X Y) (odd (asMat U 1) (asMat V 1))
 (odd (asMat U 0) (asMat V 0)) (odd (asMat U 3) (asMat V 3))
 (odd (asMat U 2) (asMat V 2))=
 odd (responseAt X Y U) (responseAt Y X V):=actual_delta_at_body .. 
def fifthLin(X Y:M2 R):Params R→ₗ[R]EndVec R where
 toFun U:=fun k=>responseAt X Y U (entryPair k).1 (entryPair k).2
 map_add':=by
  intro U V;funext k
  have H:∀j:Fin 4,asMat (U+V) j=asMat U j+asMat V j:=fun j=>rfl
  change responseAt X Y (U+V) _ _=responseAt X Y U _ _+responseAt X Y V _ _
  unfold responseAt
  simp only [H,add_mul,mul_add,Matrix.add_apply]
  abel
 map_smul':=by
  intro c U;funext k
  have H:∀j:Fin 4,asMat (c • U) j=c • asMat U j:=fun j=>rfl
  change responseAt X Y (c • U) _ _=c*responseAt X Y U _ _
  unfold responseAt
  simp only [H,smul_mul_assoc,mul_smul_comm,←smul_add,Matrix.smul_apply,smul_eq_mul]
def oldInverse(x y:Points R)(v:Params R):Params R:=(orbitMatrix x y)⁻¹ *ᵥ v
lemma inverse_add(x y:Points R)(a b:Params R):
 oldInverse x y (a+b)=oldInverse x y a+oldInverse x y b:=by
 simp [oldInverse,Matrix.mulVec_add]
lemma inverse_smul(x y:Points R)(a:R)(v:Params R):
 oldInverse x y (a • v)=a • oldInverse x y v:=by simp [oldInverse,Matrix.mulVec_smul]
lemma inverse_zero(x y:Points R):oldInverse x y 0=0:=by simp [oldInverse]
lemma inverse_left(x y:Points R)(h:(orbitMatrix x y).det≠0)(U:Params R):
 oldInverse x y (orbitLin x y U)=U:=by
 rw [oldInverse,←orbit_matrix_actual,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),Matrix.one_mulVec]
lemma inverse_right(x y:Points R)(h:(orbitMatrix x y).det≠0)(v:Params R):
 orbitLin x y (oldInverse x y v)=v:=by
 rw [←orbit_matrix_actual,oldInverse,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),Matrix.one_mulVec]
def orbit5(x y:Points R)(X Y:M2 R)(U:Params R):Block R:=(orbitLin x y U,fifthLin X Y U)
def residual(x y:Points R)(X Y:M2 R):Block R→ₗ[R]EndVec R where
 toFun v:=v.2-fifthLin X Y (oldInverse x y v.1)
 map_add':=by intro a b;change _+_ - fifthLin X Y (oldInverse x y (a.1+b.1))=_;simp [inverse_add];abel
 map_smul':=by intro a b;change a • b.2-fifthLin X Y (oldInverse x y (a • b.1))=_;
               simp [inverse_smul,smul_sub]
lemma actual_residual(x y:Points R)(X Y:M2 R)(h:(orbitMatrix x y).det≠0)(U:Params R):
 residual x y X Y (orbit5 x y X Y U)=0:=by
 change fifthLin X Y U-fifthLin X Y (oldInverse x y (orbitLin x y U))=0
 rw [inverse_left _ _ h,sub_self]
lemma residual_on_last(x y:Points R)(X Y:M2 R)(v:EndVec R):
 residual x y X Y (0,v)=v:=by
 change v-fifthLin X Y (oldInverse x y 0)=v
 simp [inverse_zero]
theorem exact_residual(x y:Points R)(X Y:M2 R)(h:(orbitMatrix x y).det≠0)(v:Block R):
 residual x y X Y v=0↔∃U,orbit5 x y X Y U=v:=by
 constructor
 · intro E
   refine ⟨oldInverse x y v.1,Prod.ext (inverse_right _ _ h _) ?_⟩
   exact (sub_eq_zero.mp E).symm
 · rintro ⟨U,rfl⟩
   exact actual_residual _ _ _ _ h U
def splitting(x y:Points R)(X Y:M2 R):Block R≃ₗ[R]Block R where
 toFun v:=(v.1,residual x y X Y v)
 invFun v:=(v.1,v.2+fifthLin X Y (oldInverse x y v.1))
 left_inv v:=by
  apply Prod.ext
  · rfl
  · change v.2-fifthLin X Y (oldInverse x y v.1)+fifthLin X Y (oldInverse x y v.1)=v.2
    abel
 right_inv v:=by
  apply Prod.ext
  · rfl
  · change v.2+fifthLin X Y (oldInverse x y v.1)-fifthLin X Y (oldInverse x y v.1)=v.2
    abel
 map_add' :=by intro a b;apply Prod.ext
               · rfl
               · exact map_add (residual x y X Y) a b
 map_smul' :=by intro a b;apply Prod.ext
                · rfl
                · exact map_smul (residual x y X Y) a b
theorem splitting_orbit(x y:Points R)(X Y:M2 R)(h:(orbitMatrix x y).det≠0)(U:Params R):
 splitting x y X Y (orbit5 x y X Y U)=(orbitLin x y U,0):=by
 apply Prod.ext
 · rfl
 · exact actual_residual _ _ _ _ h U
theorem full_odd_residual(x y:Points R)(X Y:M2 R)
 (h:(orbitMatrix x y).det≠0)(g:(orbitMatrix y x).det≠0)(v:Block R×Block R):
 (residual x y X Y v.1,residual y x Y X v.2)=0 ↔
 ∃u:Params R×Params R,(orbit5 x y X Y u.1,orbit5 y x Y X u.2)=v:=by
 constructor
 · intro E
   obtain ⟨u,A⟩:∃U,orbit5 x y X Y U=v.1:=(exact_residual _ _ _ _ h _).mp (congrArg Prod.fst E)
   obtain ⟨w,B⟩:∃U,orbit5 y x Y X U=v.2:=(exact_residual _ _ _ _ g _).mp (congrArg Prod.snd E)
   exact ⟨(u,w),Prod.ext A B⟩
 · rintro ⟨u,rfl⟩
   exact Prod.ext (actual_residual _ _ _ _ h _) (actual_residual _ _ _ _ g _)
#print axioms literal_response_at
#print axioms actual_residual
#print axioms exact_residual
#print axioms splitting_orbit
#print axioms full_odd_residual
end AdS5CFT4.SUSY.AnalyticWard.Five
