import AdS5CFT4.SUSY.SchurS5Connection
/-! Actual global projected frame resolution. This is a Parseval
resolution of the tangent plane using six redundant projected axes.
The null highest-weight polarizing spinor is explicit and chiral. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.SphereSpin
lemma inner_tangent(w x:Vec)(i:Fin 6):
 inner w (tangent x i)=w i-x i*inner w x:=by
 simp [inner,tangent,mul_sub,axis,mul_ite,Finset.sum_sub_distrib]
 simp [Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm]
theorem projection_resolution(x w:Vec)(h:inner x x=1):
 ∑i,inner w (tangent x i) • tangent x i=w-inner w x • x:=by
 funext j
 simp_rw [inner_tangent]
 simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,tangent,Pi.sub_apply,sub_mul,mul_sub,
   Finset.sum_sub_distrib]
 simp only [axis,ite_mul,mul_ite,one_mul,mul_one,zero_mul,mul_zero,Finset.sum_ite_eq',
  Finset.mem_univ,if_true]
 have E:(∑i,w i*(x i*x j))=inner w x*x j:=by
  simp [inner,Finset.sum_mul,mul_assoc]
 have F:(∑i,x i*inner w x*(x i*x j))=inner w x*x j:=by
  calc
   _=∑i,(x i*x i)*(inner w x*x j):=by apply Finset.sum_congr rfl;intro i hi;ring
   _=inner x x*(inner w x*x j):=by rw [←Finset.sum_mul];rfl
   _=_:=by rw [h,one_mul]
 rw [E,F]
 simp [Finset.sum_ite_eq]
 ring
lemma slash_sum {I:Type*}(s:Finset I)(v:I→Vec):
 slash (∑i∈s,v i)=∑i∈s,slash (v i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp [slash]
 | insert a s h ih=>simp [Finset.sum_insert,h,slash_add,ih]
theorem projected_symbol(x w:Vec)(h:inner x x=1):
 ∑i,inner w (tangent x i) • slash (tangent x i)=slash w-inner w x • slash x:=by
 simp_rw [←slash_smul]
 rw [←slash_sum,projection_resolution x w h,slash_sub,slash_smul]
def pol:Vec:=axis 0+Complex.I • axis 1
lemma polarized_phase(x:Vec):inner pol x=x 0+Complex.I*x 1:=by
 simp [pol,inner,axis,add_mul,ite_mul,Finset.sum_add_distrib,mul_assoc,←Finset.mul_sum]
/-- A genuine nonzero null-polarization spinor in the positive
ambient half. It satisfies (γ₀+iγ₁)v=0. -/
def v4:SchurKK.Spin→ℂ:=Sum.elim ![1,0] ![0,Complex.I]
def v0:Spin6→ℂ:=Sum.elim v4 0
lemma v_nonzero:v0≠0:=by
 intro H
 have E:=congrArg (fun v:Spin6→ℂ=>v (Sum.inl (Sum.inl 0))) H
 norm_num [v0,v4] at E
lemma null_polarized:slash pol *ᵥ v0=0:=by
 rw [pol,slash_add,slash_smul,slash_axis,slash_axis]
 rw [show (0:Fin 6)=(0:Fin 5).castSucc from rfl,show (1:Fin 6)=(1:Fin 5).castSucc from rfl,gamma_cast,gamma_cast]
 ext i
 rcases i with i|i <;>rcases i with i|i <;>fin_cases i <;>
  norm_num [v0,v4,γ,lift,SchurKK.Γ,SchurKK.radial,SchurKK.off,SchurKK.sig,pauli,
    Matrix.mulVec, dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.one_apply,Complex.I_mul_I]
lemma positive_chiral:χ *ᵥ v0=v0:=by
 ext i
 rcases i with i|i <;>rcases i with i|i <;>fin_cases i <;>
  norm_num [v0,v4,χ,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.one_apply]
#print axioms projection_resolution
#print axioms projected_symbol
#print axioms v_nonzero
#print axioms null_polarized
#print axioms positive_chiral
end AdS5CFT4.SUSY.SphereSpin
