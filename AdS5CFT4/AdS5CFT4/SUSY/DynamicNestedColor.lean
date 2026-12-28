import AdS5CFT4.Localization.MixedColorCasimir
/-! Source Beisert hep-th/0307015 Eq(5.24), cubic scalar to
fermion-pair normal-ordered nested adjoint variation. Derive
the entire original finite-color tensor, not a planar rooted
replacement. Reuse the independently measured matrix-unit
dual trace and exact adjoint quadratic commutator (Localization).
Overall physical loop coefficient is not fixed by Eq(5.24)'s ∼. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.DynamicNested
open AdS5CFT4.Localization.MixedColor
def brL{N:ℕ}(A:M N):M N→ₗ[ℂ]M N where
 toFun B:=br A B
 map_add' B C:=by unfold br;rw [mul_add,add_mul];abel
 map_smul' c B:=by unfold br;rw [mul_smul_comm,smul_mul_assoc,smul_sub];rfl
def brR{N:ℕ}(B:M N):M N→ₗ[ℂ]M N where
 toFun A:=br A B
 map_add' A C:=by unfold br;rw [mul_add,add_mul];abel
 map_smul' c A:=by unfold br;rw [mul_smul_comm,smul_mul_assoc,smul_sub];rfl
def coeff{N:ℕ}(p q r:UnitIndex N):ℂ:=trace (unit p*br (unit q) (unit r))
lemma br_swap{N:ℕ}(A B:M N):br A B= -br B A:=by unfold br;abel
lemma coeff_swap{N:ℕ}(p q r:UnitIndex N):coeff p q r= -coeff p r q:=by
 unfold coeff;rw [br_swap (unit q) (unit r),mul_neg,Matrix.trace_neg]
lemma coeff_trace{N:ℕ}(p q r:UnitIndex N):coeff p q r=trace (br (unit p) (unit q)*unit r):=by
 let A:=unit p
 let B:=unit q
 let C:=unit r
 change trace (A*(B*C-C*B))=trace ((A*B-B*A)*C)
 rw [mul_sub,sub_mul,Matrix.trace_sub,Matrix.trace_sub,←mul_assoc A B C,←mul_assoc A C B,
  Matrix.trace_mul_cycle A C B]
lemma coeff_prev{N:ℕ}(p q r:UnitIndex N):coeff p q r=coeff r p q:=by
 calc
  _=trace (br (unit p) (unit q)*unit r):=coeff_trace p q r
  _=trace (unit r*br (unit p) (unit q)):=Matrix.trace_mul_comm _ _
  _=_:=rfl
lemma coeff_cycle{N:ℕ}(p q r:UnitIndex N):coeff p q r=coeff q r p:=
 (coeff_prev p q r).trans (coeff_prev r p q)
theorem dual_read{N:ℕ}(A:M N):∑p:UnitIndex N,trace (A*unit p) • unit (dual p)=A:=by
 simp_rw [trace_unit]
 ext i j
 simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,unit,dual,E,Fintype.sum_prod_type]
 simp [Matrix.single,ite_mul,mul_ite,ite_and,Finset.sum_ite_eq,Finset.sum_ite_eq']
theorem coeff_dual{N:ℕ}(p q:UnitIndex N):∑r:UnitIndex N,coeff p q r • unit (dual r)=br (unit p) (unit q):=by
 simp_rw [coeff_trace]
 exact dual_read _
lemma Jacobi_actual{N:ℕ}(A B C:M N):br A (br B C)-br B (br A C)=br (br A B) C:=by
 unfold br
 noncomm_ring
def K2{N:ℕ}(p:UnitIndex N)(Y:M N):M N:=
 ∑q:UnitIndex N,∑r:UnitIndex N,coeff p q r • br (unit (dual q)) (br (unit (dual r)) Y)
def K2flip{N:ℕ}(p:UnitIndex N)(Y:M N):M N:=
 ∑q:UnitIndex N,∑r:UnitIndex N,coeff p q r • br (unit (dual r)) (br (unit (dual q)) Y)
lemma antisym_nested{N:ℕ}(p:UnitIndex N)(Y:M N):K2flip p Y= -K2 p Y:=by
 unfold K2flip K2
 rw [Finset.sum_comm]
 have E(q r:UnitIndex N):coeff p r q • br (unit (dual q)) (br (unit (dual r)) Y)=
  -(coeff p q r • br (unit (dual q)) (br (unit (dual r)) Y)):=by
  rw [coeff_swap p r q,neg_smul]
 simp_rw [E,Finset.sum_neg_distrib]
lemma total_nested_br{N:ℕ}(p:UnitIndex N):
 (∑q:UnitIndex N,∑r:UnitIndex N,coeff p q r • br (unit (dual q)) (unit (dual r)))=
  -((2*(N:ℂ)) • unit p-(2*(unit p).trace) • (1:M N)):=by
 have E(q:UnitIndex N):
  (∑r:UnitIndex N,coeff p q r • br (unit (dual q)) (unit (dual r)))=
    br (unit (dual q)) (br (unit p) (unit q)):=by
  change (∑r:UnitIndex N,coeff p q r • brL (unit (dual q)) (unit (dual r)))=_
  rw [←show brL (unit (dual q)) (∑r:UnitIndex N,coeff p q r • unit (dual r))=
    ∑r:UnitIndex N,coeff p q r • brL (unit (dual q)) (unit (dual r)) from by simp only [map_sum,map_smul]]
  rw [coeff_dual];rfl
 simp_rw [E]
 have H(q:UnitIndex N):br (unit (dual q)) (br (unit p) (unit q))=
   -(br (unit (dual q)) (br (unit q) (unit p))) :=by
  rw [br_swap (unit p) (unit q)]
  change brL (unit (dual q)) (-br (unit q) (unit p))=_
  rw [map_neg];rfl
 simp_rw [H,Finset.sum_neg_distrib]
 rw [actual_reversed_double]
theorem K2_measured{N:ℕ}(p:UnitIndex N)(Y:M N):K2 p Y= -(N:ℂ) • br (unit p) Y:=by
 have J:(2:ℂ) • K2 p Y=
    ∑q:UnitIndex N,∑r:UnitIndex N,coeff p q r • br (br (unit (dual q)) (unit (dual r))) Y:=by
  calc
   _=K2 p Y-K2flip p Y:=by rw [antisym_nested,sub_neg_eq_add,two_smul]
   _=_:=by
    unfold K2 K2flip
    simp only [←Finset.sum_sub_distrib,←smul_sub,Jacobi_actual]
 have T:(∑q:UnitIndex N,∑r:UnitIndex N,coeff p q r • br (br (unit (dual q)) (unit (dual r))) Y)=
   br (∑q:UnitIndex N,∑r:UnitIndex N,coeff p q r • br (unit (dual q)) (unit (dual r))) Y:=by
  change _=brR Y _
  simp only [map_sum,map_smul]
  rfl
 rw [T,total_nested_br] at J
 change (2:ℂ) • K2 p Y=brR Y (-((2*(N:ℂ)) • unit p-(2*(unit p).trace) • (1:M N))) at J
 rw [map_neg,map_sub,map_smul,map_smul] at J
 have Z:brR Y (1:M N)=0:=by change br 1 Y=0;unfold br;simp
 rw [Z,smul_zero,sub_zero] at J
 apply smul_right_injective (M N) (by norm_num:(2:ℂ)≠0)
 change (2:ℂ) • K2 p Y=(2:ℂ) • (-(N:ℂ) • br (unit p) Y)
 rw [J]
 change -((2*(N:ℂ)) • br (unit p) Y)=_
 module
def K{N:ℕ}(Y:M N):M N:=∑p:UnitIndex N,br (unit (dual p)) (K2 p Y)
theorem actual_nested_color{N:ℕ}(Y:M N):K Y= -(2*(N:ℂ)^2) • Y+(2*(N:ℂ)*Y.trace) • (1:M N):=by
 unfold K
 simp_rw [K2_measured]
 have E(p:UnitIndex N):br (unit (dual p)) (-(N:ℂ) • br (unit p) Y)=
   -(N:ℂ) • br (unit (dual p)) (br (unit p) Y):=by
  change brL (unit (dual p)) (-(N:ℂ) • br (unit p) Y)=_
  rw [map_smul];rfl
 simp_rw [E]
 rw [←Finset.smul_sum,actual_reversed_double,smul_sub,smul_smul,smul_smul]
 module
#print axioms coeff_dual
#print axioms K2_measured
#print axioms actual_nested_color
end AdS5CFT4.SUSY.DynamicNested
