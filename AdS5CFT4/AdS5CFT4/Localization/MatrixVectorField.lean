import AdS5CFT4.Localization.MatrixStein
import Mathlib.Algebra.Ring.GeomSum
/-! # Vandermonde collision-safe loop variation
The polynomial vector field V_k=Σ_i X_i^k∂ᵢ differentiates both Vandermonde
copies. Its exact divided difference is a polynomial, never a division by
a coordinate gap; the resulting identities hold on the collision locus. -/
open MvPolynomial Finset
noncomputable section
namespace AdS5CFT4.Localization.MatrixVectorField
open MatrixStein

def V {N} (k : ℕ) (p : Poly N) : Poly N := ∑ i,(X i)^k*pderiv i p
def T (N k : ℕ) : Poly N := ∑ i,(X i)^k
def G {N} (k : ℕ) (i j : Fin N) : Poly N := ∑ l∈range k,(X i)^l*(X j)^(k-1-l)
def A (N k : ℕ) : Poly N := ∑ i,∑ j∈Finset.Ioi i,G k i j

theorem v_mul {N} (k : ℕ) (p q : Poly N) : V k (p*q)=V k p*q+p*V k q := by
  simp only [V,pderiv_mul,mul_add,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intro i _ <;> ring
theorem v_sub {N} (k : ℕ) (p q : Poly N) : V k (p-q)=V k p-V k q := by simp [V,map_sub,mul_sub,sum_sub_distrib]
@[simp] theorem v_one (N k : ℕ) : V k (1 : Poly N)=0 := by simp [V,pderiv_one]
theorem v_X {N} (i : Fin N) (k : ℕ) : V k (X i : Poly N)=X i^k := by
  unfold V;rw [sum_eq_single i]
  · simp
  · intro j _ n;rw [pderiv_X_of_ne (Ne.symm n),mul_zero]
  · simp
theorem v_prod {N ι} (k : ℕ) (s : Finset ι) (f g : ι→Poly N) (H : ∀ i∈s,V k (f i)=f i*g i) :
    V k (∏ i∈s,f i)=(∏ i∈s,f i)*(∑ i∈s,g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s h ih =>
    rw [prod_insert h,sum_insert h,v_mul,H i (mem_insert_self ..),ih (fun j hj ↦H j (mem_insert_of_mem hj))];ring
theorem v_delta (N k : ℕ) : V k (delta N)=delta N*A N k := by
  apply v_prod
  intro i _
  apply v_prod
  intro j _
  rw [v_sub,v_X,v_X]
  exact (geom_sum₂_mul (X j : Poly N) (X i) k).symm.trans (by rw [geom_sum₂_comm];unfold G;ring)

theorem v_z (N k : ℕ) : V k (z N)=z N*(2*A N k) := by
  rw [z,pow_two,v_mul,v_delta];ring

theorem all_pairs (N k : ℕ) : (∑ i,∑ j,G k (N:=N) i j)=(∑ l∈range k,T N l*T N (k-1-l)) := by
  unfold G T
  calc
    _=∑ i : Fin N,∑ l∈range k,∑ j : Fin N,(X i)^l*(X j)^(k-1-l) := sum_congr rfl (fun i _ ↦sum_comm)
    _=∑ l∈range k,∑ i : Fin N,∑ j : Fin N,(X i)^l*(X j)^(k-1-l) := sum_comm
    _=_ := by
      apply sum_congr rfl;intro l _
      rw [Finset.sum_mul];apply sum_congr rfl;intro i _;rw [Finset.mul_sum]

theorem split_pairs (N k : ℕ) :
    (∑ l∈range k,T N l*T N (k-1-l))=2*A N k+(k : Poly N)*T N (k-1) := by
  let f := fun i j : Fin N ↦ if i<j then G k i j else 0
  have F (i j : Fin N) : G k i j=f i j+f j i+(if j=i then G k i i else 0) := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [f,h,not_lt_of_ge h.le,h.ne']
    · simp [f]
    · simp [f,h,not_lt_of_ge h.le,h.ne];exact geom_sum₂_comm _ _ _
  have H (i : Fin N) : ∑ j,f i j=∑ j∈Finset.Ioi i,G k i j := by
    unfold f;rw [←Finset.sum_filter];congr 1;ext j;simp
  have L : ∑ i,∑ j,G k i j=∑ i,∑ j,(f i j+f j i+(if j=i then G k i i else 0)) :=
    sum_congr rfl (fun i _ ↦sum_congr rfl (fun j _ ↦F i j))
  have Q : (k : Poly N)*T N (k-1)=∑ i : Fin N,(k : Poly N)*(X i)^(k-1) := Finset.mul_sum ..
  rw [←all_pairs,L,Q]
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,if_true,sum_comm (f:=fun i j ↦f j i),H,A,G,geom_sum₂_self]
  ring
#print axioms split_pairs
end AdS5CFT4.Localization.MatrixVectorField
