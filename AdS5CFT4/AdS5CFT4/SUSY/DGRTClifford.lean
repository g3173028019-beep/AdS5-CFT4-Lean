import AdS5CFT4.SUSY.DInstantonEuclideanSlash

/-! DGRT arXiv:0711.3226, S² Cartesian version (unit radius).
We take the external axes 1,2,3 and the internal scalar labels
1,2,3 in their displayed orientation. The actual local complex
Wilson variation is i Γ(t) + R(x×t). No real MW condition in the
Euclidean problem, and no claim that all particular loops have
only the universal supersymmetries. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.DGRT
open IIBSpin EuInstanton
abbrev X:=Fin 3→ℝ
abbrev V:=S32→ℂ

def e(i:Fin 3):X:=fun j=>if i=j then 1 else 0
def dot(x t:X):ℝ:=x 0*t 0+x 1*t 1+x 2*t 2
def cross(x t:X):X:=![x 1*t 2-x 2*t 1,x 2*t 0-x 0*t 2,x 0*t 1-x 1*t 0]
lemma dot_neg(x t:X):dot (-x) t= -dot x t:=by simp [dot];ring
lemma dot_self_neg(x:X):dot (-x) (-x)=dot x x:=by simp [dot]
lemma cross_neg(x t:X):cross (-x) t= -cross x t:=by
 funext i
 fin_cases i <;> simp [cross] <;> ring
theorem cross_norm(x t:X):dot (cross x t) (cross x t)=dot x x*dot t t-(dot x t)^2:=by
 simp [dot,cross]
 ring

def G(i:Fin 3):M32:=EΓ (Sum.inl (Fin.succ (Fin.castLE (by decide:3≤4) i)))
def R(i:Fin 3):M32:=EΓ (Sum.inr (Fin.castLE (by decide:3≤5) i))
lemma G_sq(i:Fin 3):G i*G i=1:=EΓ_sq _
lemma R_sq(i:Fin 3):R i*R i=1:=EΓ_sq _
lemma G_anti(i j:Fin 3)(h:i≠j):G i*G j= -(G j*G i):=by
 unfold G
 apply EΓ_anti
 intro E;apply h
 simpa using E
lemma R_anti(i j:Fin 3)(h:i≠j):R i*R j= -(R j*R i):=by
 unfold R
 apply EΓ_anti
 intro E;apply h
 simpa using E
lemma GR_anti(i j:Fin 3):G i*R j= -(R j*G i):=by
 unfold G R
 exact EΓ_anti _ _ (by simp)
def xs(x:X):M32:=∑i:Fin 3,(x i:ℂ) • G i
def rs(x:X):M32:=∑i:Fin 3,(x i:ℂ) • R i
lemma xs_neg(x:X):xs (-x)= -xs x:=by
 unfold xs;push_cast
 simp
lemma rs_neg(x:X):rs (-x)= -rs x:=by
 unfold rs;push_cast
 simp
lemma xs_e(i:Fin 3):xs (e i)=G i:=by
 classical
 unfold xs e
 simp [apply_ite Complex.ofReal,ite_smul,eq_comm]
lemma rs_e(i:Fin 3):rs (e i)=R i:=by
 classical
 unfold rs e
 simp [apply_ite Complex.ofReal,ite_smul,eq_comm]

lemma dot_comm(x t:X):dot x t=dot t x:=by unfold dot;ring
/-- A reusable finite three-axis Clifford multiplication, not a
table claiming that the physical spinor itself has dimension 3. -/
lemma coeff_product {A:Type*}[Ring A][Algebra ℂ A](g:Fin 3→A)
 (sq:∀i,g i*g i=1)(anti:∀i j,i≠j→g i*g j= -(g j*g i))(x t:X):
 (∑i:Fin 3,(t i:ℂ) • g i)*(∑j:Fin 3,(x j:ℂ) • g j)=
 (dot x t:ℂ) • (1:A)+(cross x t 0:ℂ) • (g 2*g 1)+
 (cross x t 1:ℂ) • (g 0*g 2)+(cross x t 2:ℂ) • (g 1*g 0):=by
 rw [Fin.sum_univ_three,Fin.sum_univ_three]
 simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,sq,
  anti 0 1 (by decide),anti 1 2 (by decide),anti 2 0 (by decide),smul_neg]
 simp [dot,cross,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul]
 module

theorem actual_tangent_product(x t:X):xs t*xs x=
 (dot x t:ℂ) • (1:M32)+(cross x t 0:ℂ) • (G 2*G 1)+
 (cross x t 1:ℂ) • (G 0*G 2)+(cross x t 2:ℂ) • (G 1*G 0):=
 coeff_product G G_sq G_anti x t
lemma cross_self(x:X):cross x x=0:=by
 funext i;fin_cases i <;> simp [cross,mul_comm]
theorem xs_sq(x:X):xs x*xs x=(dot x x:ℂ) • (1:M32):=by
 rw [actual_tangent_product]
 simp [cross_self]
theorem rs_sq(x:X):rs x*rs x=(dot x x:ℂ) • (1:M32):=by
 unfold rs
 rw [coeff_product R R_sq R_anti]
 simp [cross_self]
theorem xr_anti(x t:X):xs x*rs t= -(rs t*xs x):=by
 unfold xs rs
 simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,Finset.smul_sum,smul_smul,GR_anti,smul_neg,Finset.sum_neg_distrib]
 rw [Finset.sum_comm]
 simp only [mul_comm]
#print axioms cross_norm
#print axioms actual_tangent_product
#print axioms xs_sq
#print axioms rs_sq
#print axioms xr_anti
end AdS5CFT4.SUSY.DGRT
