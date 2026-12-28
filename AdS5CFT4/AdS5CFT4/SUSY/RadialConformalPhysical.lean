import AdS5CFT4.SUSY.RadialConformalGram

/-! Selected physical current conservation null vectors in
the actual spinor-coordinate contraction convention. At
j_e=1/2 the two components are v,J_-v; at j_e=j_w=1/2
the four vector-bispinor components are the two compact
lowering ladders. The following sums are the literal
epsilon-contracted translations (overall epsilon sign
only a convention). The state-operator correspondence
and the identification of these supplied states as local
primary fields are physical inputs, not derived here. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialConformal
open BigOperators
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℂ V]
variable (R:Rep V)

def epsilon(i a:Fin 2):ℂ:=if i=1∧a=0 then 1 else if i=0∧a=1 then -1 else 0
def spinorComponent(v:V)(a:Fin 2):V:=if a=0 then v else L R false v
def vectorComponent(v:V)(a b:Fin 2):V:=
 if a=0 then (if b=0 then v else L R true v)
 else if b=0 then L R false v else L R false (L R true v)
def spinorDivergence(v:V):V:=
 ∑i:Fin 2,∑a:Fin 2,epsilon i a • P R i 0 (spinorComponent R v a)
def vectorDivergence(v:V):V:=
 ∑i:Fin 2,∑j:Fin 2,∑a:Fin 2,∑b:Fin 2,
   (epsilon i a*epsilon j b) • P R i j (vectorComponent R v a b)

theorem actual_spinor_contraction(v:V):spinorDivergence R v=oneLow R v (1/2):=by
 norm_num [spinorDivergence,spinorComponent,epsilon,oneLow,Fin.sum_univ_two]
 abel
theorem actual_vector_contraction(v:V):vectorDivergence R v=bothLow R v (1/2) (1/2):=by
 norm_num [vectorDivergence,vectorComponent,epsilon,bothLow,Fin.sum_univ_two]
 abel

variable {R}{v:V}{d:ℝ}

theorem physical_weyl_norm(p:Primary R v d (1/2) 0):
 ‖spinorDivergence R v‖^2=2*(d-3/2)*‖v‖^2:=by
 rw [actual_spinor_contraction,one_low_norm p]
 unfold oneGap;ring
theorem physical_current_norm(p:Primary R v d (1/2) (1/2)):
 ‖vectorDivergence R v‖^2=4*(d-3)*‖v‖^2:=by
 rw [actual_vector_contraction,both_low_norm p]
 unfold bothGap;ring
theorem physical_stress_norm(p:Primary R v d 1 1):
 ‖bothLow R v 1 1‖^2=36*(d-4)*‖v‖^2:=by
 rw [both_low_norm p]
 unfold bothGap;ring

theorem free_weyl_null(p:Primary R v (3/2) (1/2) 0):spinorDivergence R v=0:=by
 rw [actual_spinor_contraction]
 exact weyl_null_at_wall p rfl (by norm_num)
theorem conserved_current_null(p:Primary R v 3 (1/2) (1/2)):vectorDivergence R v=0:=by
 rw [actual_vector_contraction]
 exact mixed_null_at_wall p (by norm_num)
theorem conserved_stress_null(p:Primary R v 4 1 1):bothLow R v 1 1=0:=
 mixed_null_at_wall p (by norm_num)

theorem physical_weyl_bound(p:Primary R v d (1/2) 0)(hv:v≠0):3/2≤d:=by
 have G:=weyl_gap p hv (by norm_num) rfl
 linarith
theorem physical_current_bound(p:Primary R v d (1/2) (1/2))(hv:v≠0):3≤d:=by
 have G:=mixed_gap p hv (by norm_num) (by norm_num)
 linarith
theorem physical_stress_bound(p:Primary R v d 1 1)(hv:v≠0):4≤d:=by
 have G:=mixed_gap p hv (by norm_num) (by norm_num)
 linarith

#print axioms actual_spinor_contraction
#print axioms actual_vector_contraction
#print axioms physical_weyl_norm
#print axioms physical_current_norm
#print axioms physical_stress_norm
#print axioms free_weyl_null
#print axioms conserved_current_null
#print axioms conserved_stress_null
end AdS5CFT4.SUSY.RadialConformal
