import AdS5CFT4.SUSY.ClassicalSYMFermionPair
import AdS5CFT4.SUSY.MWFierzIdentity

/-! Color part of the actual cubic gaugino variation from
δA in the classical fermion covariant kinetic term. Both ψ
and the infinitesimal SUSY parameter are literal exterior
generators. We derive the odd triple trace's cyclic sign and
the trace of the genuine even δA commutator. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.MWCubic
open ClassicalSYM
variable {V:Type*}[AddCommGroup V][Module ℂ V]{N:ℕ}
abbrev E:=Grass ℂ V
abbrev Mat(N:ℕ)(V:Type*)[AddCommGroup V][Module ℂ V]:=Matrix (Fin N) (Fin N) (E (V:=V))
def iota(v:V):E (V:=V):=ExteriorAlgebra.ι ℂ v
lemma swap(u v:V):iota u*iota v= -(iota v*iota u):=
 eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R:=ℂ) u v)
lemma three_cycle(u v w:V):iota u*iota v*iota w=iota v*iota w*iota u:=by
 calc
  _= -(iota v*(iota u*iota w)):=by rw [swap u v];noncomm_ring
  _=_:=by rw [swap u w];noncomm_ring

def tr3(X Y Z:OddColor N V):E (V:=V):=Matrix.trace (oddEmbed X*oddEmbed Y*oddEmbed Z)
theorem tr3_cycle(X Y Z:OddColor N V):tr3 X Y Z=tr3 Y Z X:=by
 unfold tr3
 simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Finset.sum_mul]
 conv_lhs=>enter [2,i];rw [Finset.sum_comm]
 conv_lhs=>rw [Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro i _
 apply Finset.sum_congr rfl
 intro j _
 apply Finset.sum_congr rfl
 intro k _
 exact three_cycle _ _ _

def leftE(e:V)(X:Mat N V):Mat N V:=fun a b=>iota e*X a b
lemma left_mul(e:V)(X Y:Mat N V):leftE e X*Y=leftE e (X*Y):=by
 ext a b
 simp only [leftE,Matrix.mul_apply,Finset.mul_sum,mul_assoc]
lemma odd_left_anti(e:V)(X:OddColor N V)(Y:Mat N V):
 oddEmbed X*leftE e Y= -(leftE e (oddEmbed X*Y)):=by
 ext a b
 simp only [Matrix.mul_apply,leftE,Matrix.neg_apply,Finset.mul_sum,←Finset.sum_neg_distrib]
 apply Finset.sum_congr rfl
 intro k _
 rw [←mul_assoc]
 change (iota (X a k)*iota e)*Y k b= -(iota e*(iota (X a k)*Y k b))
 rw [swap (X a k) e,neg_mul,mul_assoc]
lemma left_neg(e:V)(X:Mat N V):leftE e (-X)= -leftE e X:=by ext a b;simp [leftE]
lemma trace_left(e:V)(X:Mat N V):Matrix.trace (leftE e X)=iota e*Matrix.trace X:=by
 unfold Matrix.trace Matrix.diag leftE
 simp [Finset.mul_sum]

def baseVertex(X Z:OddColor N V)(B:Mat N V):E (V:=V):=
 Matrix.trace (oddEmbed X*(B*oddEmbed Z-oddEmbed Z*B))
theorem actual_color_vertex(e:V)(X Y Z:OddColor N V):
 baseVertex X Z (leftE e (oddEmbed Y))= -(iota e*(tr3 X Y Z+tr3 X Z Y)):=by
 unfold baseVertex
 rw [mul_sub,Matrix.trace_sub,left_mul,odd_left_anti,Matrix.trace_neg,trace_left,
   ←mul_assoc,odd_left_anti,mul_neg,odd_left_anti,neg_neg,trace_left]
 unfold tr3
 rw [mul_assoc,mul_assoc,mul_add]
 abel
def vertexMap(X Z:OddColor N V):Mat N V→ₗ[ℂ] E (V:=V) where
 toFun:=baseVertex X Z
 map_add':=by
  intro A B
  unfold baseVertex
  simp only [add_mul,mul_add,mul_sub,Matrix.trace_sub,Matrix.trace_add]
  abel
 map_smul':=by
  intro c B
  unfold baseVertex
  simp only [Matrix.smul_mul,Matrix.mul_smul,←smul_sub,Matrix.trace_smul,RingHom.id_apply]

#print axioms tr3_cycle
#print axioms actual_color_vertex
end AdS5CFT4.SUSY.MWCubic
