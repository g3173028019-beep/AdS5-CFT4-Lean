import AdS5CFT4.Protected.ProcaSourceMass
/-! Actual measure-preserving two-plane 45° reflection in E⁴.
It relates the diagonal fourth moment to three times the mixed
fourth moment without assuming independent Cartesian coordinates
under the spherical power-law kernel. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.TensorSource
open Real MeasureTheory Filter
abbrev Idx:=Fin 4
def q:ℝ:=sqrt 2
lemma q_pos:0<q:=sqrt_pos.mpr (by norm_num)
lemma q_sq:q^2=2:=sq_sqrt (by norm_num)
def rotate(u:E4):E4:=WithLp.toLp 2 ![(u 0+u 1)/q,(u 0-u 1)/q,u 2,u 3]
lemma rotate_read(u:E4):rotate u 0=(u 0+u 1)/q ∧ rotate u 1=(u 0-u 1)/q ∧ rotate u 2=u 2 ∧ rotate u 3=u 3:=⟨rfl,rfl,rfl,rfl⟩
lemma rotate_twice(u:E4):rotate (rotate u)=u:=by
 ext j;fin_cases j <;>simp [rotate,←PiLp.toLp_apply] <;>field_simp [q_pos.ne'] <;>rw [q_sq] <;>ring
def rot :E4≃ₗᵢ[ℝ] E4 where
 toLinearEquiv:=
  {toFun:=rotate
   invFun:=rotate
   left_inv:=rotate_twice
   right_inv:=rotate_twice
   map_add':=by intro u v;ext j;fin_cases j <;>simp [rotate,PiLp.add_apply,←PiLp.toLp_apply] <;>ring
   map_smul':=by intro c u;ext j;fin_cases j <;>simp [rotate,PiLp.smul_apply,←PiLp.toLp_apply,smul_eq_mul] <;>ring}
 norm_map':=by
   intro u
   apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
   rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
   change (∑ j:Idx,(rotate u j)^2)=_
   simp [Fin.sum_univ_four,rotate,←PiLp.toLp_apply]
   field_simp [q_pos.ne']
   have h:=q_sq
   linear_combination -(u 0^2+u 1^2)*h
lemma rotation_mass(f:E4→ℝ):(∫u,f (rotate u))=∫u,f u:=
 rot.measurePreserving.integral_comp rot.toHomeomorph.measurableEmbedding f
end AdS5CFT4.Protected.Witten.TensorSource
#print axioms AdS5CFT4.Protected.Witten.TensorSource.rotation_mass
