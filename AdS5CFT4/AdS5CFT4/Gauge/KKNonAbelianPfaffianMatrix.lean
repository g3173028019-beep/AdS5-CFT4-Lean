import AdS5CFT4.Gauge.KKNonAbelianPfaffianSum
import AdS5CFT4.Gauge.KKNonAbelianCovariantForms
/-! Actual determinant PFaffian two-index coefficient. All six
Cartesian indices of the source are retained, including
non-Cartan combinations. The angular bilinear is a genuine
skew matrix pairing with its 1/4 epsilon contraction proved
from the row multilinearity of the orientation determinant.
-/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix
open scoped BigOperators

theorem update4(u v r s a b z:Vec):
    Function.update (![u,v,r,s,a,b]:I→Vec) 4 z=![u,v,r,s,z,b]:=by
  funext i
  fin_cases i <;> norm_num [Function.update]
theorem update5(u v r s a b z:Vec):
    Function.update (![u,v,r,s,a,b]:I→Vec) 5 z=![u,v,r,s,a,z]:=by
  funext i
  fin_cases i <;> norm_num [Function.update]
theorem det_fifth_add(u v r s a b c:Vec):
    det6 ![u,v,r,s,a+b,c]=det6 ![u,v,r,s,a,c]+det6 ![u,v,r,s,b,c]:=by
  rw [←update4 u v r s a c (a+b),det6_update_add,update4,update4]
theorem det_fifth_smul(u v r s a b:Vec)(t:ℝ):
    det6 ![u,v,r,s,t•a,b]=t*det6 ![u,v,r,s,a,b]:=by
  rw [←update4 u v r s a b (t•a),det6_update_smul,update4]
theorem det_sixth_add(u v r s a b c:Vec):
    det6 ![u,v,r,s,a,b+c]=det6 ![u,v,r,s,a,b]+det6 ![u,v,r,s,a,c]:=by
  rw [←update5 u v r s a b (b+c),det6_update_add,update5,update5]
theorem det_sixth_smul(u v r s a b:Vec)(t:ℝ):
    det6 ![u,v,r,s,a,t•b]=t*det6 ![u,v,r,s,a,b]:=by
  rw [←update5 u v r s a b (t•b),det6_update_smul,update5]

def pfFirst(A B:Mat)(b:Vec):Vec→ₗ[ℝ] ℝ where
  toFun a:=pfaffianMixed A B a b
  map_add' u v:=by
    unfold pfaffianMixed
    simp_rw [det_fifth_add,mul_add,Finset.sum_add_distrib]
  map_smul' t u:=by
    unfold pfaffianMixed
    simp only [smul_eq_mul,RingHom.id_apply]
    simp_rw [det_fifth_smul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    ring
def pfSecond(A B:Mat)(a:Vec):Vec→ₗ[ℝ] ℝ where
  toFun b:=pfaffianMixed A B a b
  map_add' u v:=by
    unfold pfaffianMixed
    simp_rw [det_sixth_add,mul_add,Finset.sum_add_distrib]
  map_smul' t u:=by
    unfold pfaffianMixed
    simp only [smul_eq_mul,RingHom.id_apply]
    simp_rw [det_sixth_smul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    ring

theorem actual_cart_resolution(y:Vec):(∑i:I,y i•cartAxis i)=y:=by
  funext j
  simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,cartAxis,mul_ite,Finset.sum_ite_eq']
theorem actual_linear_cart(f:Vec→ₗ[ℝ]ℝ)(y:Vec):f y=∑i:I,y i*f (cartAxis i):=by
  have H:=congrArg f (actual_cart_resolution y)
  simpa [map_sum,map_smul,smul_eq_mul] using H.symm

def pfMatrix(A B:Mat):Mat:=fun i j=>pfaffianMixed A B (cartAxis i) (cartAxis j)
theorem actual_pf_matrix_pair(A B:Mat)(a b:Vec):
    pfaffianMixed A B a b=matPair (pfMatrix A B) a b:=by
  have J:=actual_linear_cart (pfFirst A B b) a
  change pfaffianMixed A B a b=∑i:I,a i*pfaffianMixed A B (cartAxis i) b at J
  rw [J]
  have H (i:I):pfaffianMixed A B (cartAxis i) b=∑j:I,b j*pfMatrix A B i j:=by
    exact actual_linear_cart (pfSecond A B (cartAxis i)) b
  simp_rw [H]
  unfold matPair dot action Matrix.mulVec dotProduct
  simp_rw [mul_comm (b _) (pfMatrix A B _ _)]

theorem actual_pf_matrix_skew(A B:Mat):skew (pfMatrix A B):=by
  intro i j
  unfold pfMatrix pfaffianMixed
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro q _
  rw [swap45 (cartAxis p.1) (cartAxis p.2) (cartAxis q.1) (cartAxis q.2) (cartAxis j) (cartAxis i)]
  ring

def eps6(i j k l m n:I):ℝ:=det6 ![cartAxis i,cartAxis j,cartAxis k,cartAxis l,cartAxis m,cartAxis n]
theorem eps_pair_rotate_last(i j k l m n:I):eps6 i j k l m n=eps6 i j m n k l:=by
  unfold eps6
  have E1:=swap34 (cartAxis i) (cartAxis j) (cartAxis k) (cartAxis l) (cartAxis m) (cartAxis n)
  have E2:=swap23 (cartAxis i) (cartAxis j) (cartAxis k) (cartAxis m) (cartAxis l) (cartAxis n)
  have E3:=swap45 (cartAxis i) (cartAxis j) (cartAxis m) (cartAxis k) (cartAxis l) (cartAxis n)
  have E4:=swap34 (cartAxis i) (cartAxis j) (cartAxis m) (cartAxis k) (cartAxis n) (cartAxis l)
  linarith
theorem eps_pair_cycle(i j k l m n:I):eps6 i j k l m n=eps6 m n i j k l:=by
  rw [eps_pair_rotate_last]
  exact pair_swap _ _ _ _ _ _

def epsContract(A B:Mat)(m n:I):ℝ:=∑p:Pair,∑q:Pair,
    eps6 m n p.1 p.2 q.1 q.2*A p.1 p.2*B q.1 q.2
theorem actual_epsilon_pf_matrix(A B:Mat)(hA:skew A)(hB:skew B)(m n:I):
    pfMatrix A B m n=epsContract A B m n/4:=by
  unfold pfMatrix pfaffianMixed epsContract
  simp_rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  unfold pairWeight
  rw [hA p.2 p.1,hB q.2 q.1]
  change (-A p.1 p.2/2)*(-B q.1 q.2/2)*eps6 p.1 p.2 q.1 q.2 m n=_
  rw [eps_pair_cycle p.1 p.2 q.1 q.2 m n]
  ring

theorem epsContract_comm(A B:Mat)(m n:I):epsContract A B m n=epsContract B A m n:=by
  unfold epsContract
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  rw [eps_pair_rotate_last m n q.1 q.2 p.1 p.2]
  ring
#print axioms actual_pf_matrix_pair
#print axioms actual_pf_matrix_skew
#print axioms actual_epsilon_pf_matrix
end AdS5CFT4.Gauge.KKNonAbelian
