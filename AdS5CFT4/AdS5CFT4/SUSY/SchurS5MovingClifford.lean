import AdS5CFT4.SUSY.SchurS5RotatingFrame
import AdS5CFT4.SUSY.SchurS5Opposite
/-! The explicit local rotor preserves Clifford chirality, and its
conjugation takes the north volume convention to every point of
the real sphere minus the antipode. Tangent orthonormality is
read directly from the actual Clifford anticommutators. -/
noncomputable section
open Matrix
namespace AdS5CFT4.SUSY.SphereSpin
lemma move_add(x:Vec)(A B:Mat6):move x (A+B)=move x A+move x B:=by simp [move,mul_add,add_mul,smul_add]
lemma move_smul(x:Vec)(z:ℂ)(A:Mat6):move x (z • A)=z • move x A:=by
 simp [move,mul_smul_comm,smul_mul_assoc,smul_smul,mul_left_comm,mul_comm]
lemma move_zero(x:Vec):move x 0=0:=by simp [move]
theorem movingGram(x:Vec)(h:inner x x=1)(hx:1+x 0≠0)(i j:Fin 5):
 inner (movingFrame x i) (movingFrame x j)=if i=j then 1 else 0:=by
 -- Use the actual algebra homomorphism on each product.
 have C:slash (movingFrame x i)*slash (movingFrame x j)+
    slash (movingFrame x j)*slash (movingFrame x i)=
    if i=j then (2:ℂ) • (1:Mat6) else 0:=by
  rw [←move_tangent x i h hx,←move_tangent x j h hx,
     move_mul x _ _ h hx,move_mul x _ _ h hx,←move_add,cliff]
  by_cases H:i=j
  · subst j;rw [if_pos rfl,if_pos rfl,move_smul,move_one x h hx]
  · have J:i.succ≠j.succ:=fun e=>H (Fin.succ_injective _ e)
    rw [if_neg H,if_neg J,move_zero]
 rw [cliff_symbol] at C
 let a:Spin6:=Sum.inl (Sum.inl 0)
 have Q:=congrArg (fun A:Mat6=>A a a) C
 by_cases H:i=j
 · simp [H,Matrix.one_apply,a] at Q ⊢;exact Q
 · simp [H,Matrix.one_apply,a] at Q ⊢;exact Q
theorem movingTangent(x:Vec)(h:inner x x=1)(hx:1+x 0≠0)(i:Fin 5):
 inner x (movingFrame x i)=0:=by
 have C:slash x*slash (movingFrame x i)+slash (movingFrame x i)*slash x=0:=by
  rw [←move_normal x h hx,←move_tangent x i h hx,move_mul x _ _ h hx,move_mul x _ _ h hx,←move_add,nslash,nvec,slash_axis,cliff,
      if_neg (Ne.symm (Fin.succ_ne_zero i)),move_zero]
 rw [cliff_symbol] at C
 let a:Spin6:=Sum.inl (Sum.inl 0)
 have Q:=congrArg (fun A:Mat6=>A a a) C
 simp [Matrix.one_apply,a] at Q
 exact Q
def even(A:Mat6):Prop:=χ*A=A*χ
lemma even_mul(A B:Mat6)(hA:even A)(hB:even B):even (A*B):=by
 unfold even at *
 rw [←mul_assoc,hA,mul_assoc,hB,←mul_assoc]
lemma even_add(A B:Mat6)(hA:even A)(hB:even B):even (A+B):=by
 unfold even at *;rw [mul_add,hA,hB,add_mul]
lemma even_one:even 1:=by simp [even]
lemma even_slash_product(x v:Vec):even (slash x*slash v):=by
 unfold even
 rw [←mul_assoc,normal_chiral x,neg_mul,mul_assoc,normal_chiral v,mul_neg,neg_neg,←mul_assoc]
lemma rot_even(x:Vec):even (rot x):=even_add _ _ even_one (even_slash_product x nvec)
lemma back_even(x:Vec):even (rotBack x):=even_add _ _ even_one (even_slash_product nvec x)
lemma c_even(x v:Vec):even (c x v):=even_slash_product x v
lemma even_off(A:Mat6)(h:even A)(i j:SchurKK.Spin):A (Sum.inl i) (Sum.inr j)=0:=by
 have E:=congrArg (fun B:Mat6=>B (Sum.inl i) (Sum.inr j)) h
 simp [χ,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply] at E
 linear_combination E/2
lemma even_upper_mul(A B:Mat6)(hA:even A):
 IIBSpin.upper (A*B)=IIBSpin.upper A*IIBSpin.upper B:=by
 ext i j
 simp [IIBSpin.upper,Matrix.mul_apply,Fintype.sum_sum_type,even_off A hA]
lemma upper_move(x:Vec)(A:Mat6)(hA:even A):
 IIBSpin.upper (move x A)=(rotScale x)⁻¹ • (IIBSpin.upper (rot x)*IIBSpin.upper A*IIBSpin.upper (rotBack x)):=by
 unfold move
 have E:IIBSpin.upper ((rotScale x)⁻¹ • (rot x*A*rotBack x))=
  (rotScale x)⁻¹ • IIBSpin.upper (rot x*A*rotBack x):=rfl
 rw [E,even_upper_mul _ _ (even_mul _ _ (rot_even x) hA),even_upper_mul _ _ (rot_even x)]
#print axioms movingTangent
#print axioms movingGram
#print axioms upper_move
end AdS5CFT4.SUSY.SphereSpin
