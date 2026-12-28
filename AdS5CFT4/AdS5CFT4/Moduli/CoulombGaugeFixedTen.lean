import AdS5CFT4.Gauge.Noether
import AdS5CFT4.Gauge.BackgroundYMQuadratic
/-! Background-field Feynman gauge for the *actual* ten-label
reduced bosonic action with all six scalar backgrounds, including
noncommuting fields. The internal derivative slots are zero but their
covariant action is not. Every local divergence is retained; the
functional determinant prescription is not inferred by dropping terms.
The compact anti-Hermitian convention uses −Tr F²/(4g²).
-/
namespace AdS5CFT4.Moduli.CoulombBlock
open Gauge Matrix
open scoped BigOperators
variable {R:Type*}[CommRing R]{N:ℕ}
variable (p:Chart R)(C a:Bosons N R)
local notation "D"=>coupled p C
local notation "F"=>tensor p C

def fixDiv:Colour N R:=∑i,D i (a i)
def Q4:R:=-(∑i,∑j,(2*pair (F i j) (bracket (a i) (a j))+pair (tangentTensor p C a i j) (tangentTensor p C a i j)))-
    2*pair (fixDiv p C a) (fixDiv p C a)
/-- The coefficient extracted from the original action and the
background divergence gauge-fixing term, with all higher powers exact. -/
theorem literal_action_shift(t:R)(ht:∀μ,p.partialD μ t=0):
    density p (-1) (fun _=>1) (Gauge.shift C a t)-density p (-1) (fun _=>1) C-
      t*firstDensity p (-1) (fun _=>1) C a-2*t^2*pair (fixDiv p C a) (fixDiv p C a)=
    t^2*(Q4 p C a+(-2*t)*(∑i,∑j,pair (tangentTensor p C a i j) (bracket (a i) (a j)))-
      t^2*(∑i,∑j,pair (bracket (a i) (a j)) (bracket (a i) (a j)))):=by
  rw [density_shift p (-1) (fun _=>1) C a t ht]
  unfold Q4
  simp only [mul_one,one_mul,pair_add_left,pair_add_right,pair_smul_left,pair_smul_right]
  simp_rw [fun i j=>pair_symm (bracket (a i) (a j)) (tangentTensor p C a i j)]
  simp only [Finset.sum_add_distrib,←Finset.mul_sum]
  ring

theorem curvature_pair(i j:Label):pair (F i j) (bracket (a i) (a j))=pair (a j) (bracket (F i j) (a i)):=by
  have H:=pair_bracket_invariant (a i) (F i j) (a j)
  have E:bracket (a i) (F i j)= -(bracket (F i j) (a i)):=by unfold bracket;abel
  rw [E,pair_neg_left,pair_symm (bracket (F i j) (a i)) (a j)] at H
  exact (eq_of_neg_add_eq_zero H).symm

def divTerm(i j:Label):R:=
    -(baseD p i (pair (a j) (D i (a j))))+baseD p i (pair (a j) (D j (a i)))-
      baseD p j (pair (a j) (D i (a i)))
theorem literal_hessian_row(i j:Label):
    -(pair (D i (a j)) (D i (a j))-pair (D i (a j)) (D j (a i))+
      pair (D j (a j)) (D i (a i))+pair (F i j) (bracket (a i) (a j)))=
    pair (a j) (D i (D i (a j))-2 • bracket (F i j) (a i))+divTerm p C a i j:=by
  have H:=pair_sub_right (a j) (D i (D j (a i))) (D j (D i (a i)))
  rw [coupled_commutator p C i j] at H
  unfold divTerm
  rw [trace_product_rule p C,trace_product_rule p C,trace_product_rule p C,
    curvature_pair p C a,pair_sub_right,two_smul,pair_add_right,H]
  abel

theorem original_quadratic:
    Q4 p C a= -(2*(∑i,∑j,(pair (D i (a j)) (D i (a j))-pair (D i (a j)) (D j (a i))+
      pair (D j (a j)) (D i (a i))+pair (F i j) (bracket (a i) (a j))))):=by
  let K:=fun i j=>pair (D i (a j)) (D i (a j))
  let Cx:=fun i j=>pair (D i (a j)) (D j (a i))
  have S:(∑i,∑j,K j i)=(∑i,∑j,K i j):=Finset.sum_comm
  have H(i j:Label):pair (tangentTensor p C a i j) (tangentTensor p C a i j)=K i j-2*Cx i j+K j i:=by
    unfold tangentTensor K Cx
    rw [pair_sub_right,pair_symm (D i (a j)-D j (a i)) (D i (a j)),
      pair_symm (D i (a j)-D j (a i)) (D j (a i)),pair_sub_right,pair_sub_right,
      pair_symm (D j (a i)) (D i (a j))]
    ring
  unfold Q4 fixDiv
  have G:(∑i,∑j,pair (D i (a i)) (D j (a j)))=(∑i,∑j,pair (D j (a j)) (D i (a i))):=Finset.sum_comm
  simp_rw [H,Gauge.Background.pair_sum_left,Gauge.Background.pair_sum_right]
  rw [G]
  change -(∑i,∑j,(2*pair (F i j) (bracket (a i) (a j))+(K i j-2*Cx i j+K j i)))-_ =
    -(2*(∑i,∑j,(K i j-Cx i j+pair (D j (a j)) (D i (a i))+pair (F i j) (bracket (a i) (a j)))))
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,S]
  ring

def actualBox(i:Label)(X:Colour N R):Colour N R:=D i (D i X)
def vectorEnd(j:Label):Colour N R:=∑i,(actualBox p C i (a j)-2 • bracket (F i j) (a i))
/-- All original scalar, vector and mixed entries, not just spacetime
F, in the local gauge-fixed quadratic generator. -/
theorem full_vector_hessian:
    Q4 p C a=2*((∑j,pair (a j) (vectorEnd p C a j))+(∑i,∑j,divTerm p C a i j)):=by
  rw [original_quadratic,←mul_neg]
  simp_rw [←Finset.sum_neg_distrib,literal_hessian_row,Finset.sum_add_distrib]
  unfold vectorEnd actualBox
  simp_rw [Gauge.Background.pair_sum_right]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun i j=>pair (a j) (D i (D i (a j))-2 • bracket (F i j) (a i)))]
/-- Ghost variation of the actual reduced background gauge condition. -/
theorem ghost_operator(ω:Colour N R):
    fixDiv p C (fun i=>D i ω)=∑i,actualBox p C i ω:=rfl
#print axioms literal_action_shift
#print axioms full_vector_hessian
#print axioms ghost_operator
end AdS5CFT4.Moduli.CoulombBlock
