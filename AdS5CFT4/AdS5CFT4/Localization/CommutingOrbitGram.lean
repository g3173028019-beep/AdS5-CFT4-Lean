import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic
/-! # Genuine orbit Jacobian of the six-commuting-matrix truncation
Berenstein hep-th/0507203 and Berenstein–Dzienkowski
arXiv:1007.5284 §2. The physical restriction to commuting scalar
zero modes is an effective minisuperspace input, not a theorem
about the full interacting SYM Hilbert space. In the simultaneous
eigenvalue chart, calculate the actual Hermitian commutator
tangents of the unitary orbit. Two real directions per distinct
unordered pair give the multi-dimensional Vandermonde density.
The factor 1/2 in the orbit tangent metric is a fixed convention
removing an eigenvalue-independent constant.
-/
open Matrix Finset Real Complex
open scoped ComplexConjugate
noncomputable section
namespace AdS5CFT4.Localization.CommutingOrbitGram

abbrev V(n:ℕ):=EuclideanSpace ℝ (Fin n×Fin 6)
def Pair(n:ℕ):= {p:Fin n×Fin n // p.1<p.2}
instance(n:ℕ):Fintype (Pair n):=by unfold Pair;infer_instance
instance(n:ℕ):DecidableEq (Pair n):=by unfold Pair;infer_instance
def lo{n:ℕ}(p:Pair n):Fin n:=p.val.1
def hi{n:ℕ}(p:Pair n):Fin n:=p.val.2
theorem ordered{n:ℕ}(p:Pair n):lo p<hi p:=p.property
theorem pair_ext{n:ℕ}{p q:Pair n}(L:lo p=lo q)(H:hi p=hi q):p=q:=Subtype.ext (Prod.ext L H)
def jacobian{n:ℕ}(x:V n):ℝ:=∏p:Pair n,∑i:Fin 6,(x (hi p,i)-x (lo p,i))^2
def diff{n:ℕ}(x:V n)(p:Pair n)(i:Fin 6):ℝ:=x (hi p,i)-x (lo p,i)
def dist2{n:ℕ}(x:V n)(p:Pair n):ℝ:=∑i:Fin 6,(diff x p i)^2
theorem jac_eq{n:ℕ}(x:V n):jacobian x=∏p:Pair n,dist2 x p:=rfl
theorem nonneg{n:ℕ}(x:V n)(p:Pair n):0≤dist2 x p:=sum_nonneg (fun _ _ ↦sq_nonneg _)
theorem jac_nonneg{n:ℕ}(x:V n):0≤jacobian x:=prod_nonneg (fun _ _ ↦nonneg x _)

def eig{n:ℕ}(x:V n)(i:Fin 6):Matrix (Fin n) (Fin n) ℂ:=diagonal (fun a ↦(x (a,i):ℂ))
def phase(k:Fin 2):ℂ:=if k=0 then 1 else I
def gen{n:ℕ}(p:Pair n)(k:Fin 2):Matrix (Fin n) (Fin n) ℂ:=
  single (lo p) (hi p) (phase k)-single (hi p) (lo p) (conj (phase k))
def kick{n:ℕ}(x:V n)(p:Pair n)(k:Fin 2)(i:Fin 6):Matrix (Fin n) (Fin n) ℂ:=
  gen p k*eig x i-eig x i*gen p k
def kickForm{n:ℕ}(x:V n)(p:Pair n)(k:Fin 2)(i:Fin 6):Matrix (Fin n) (Fin n) ℂ:=
  single (lo p) (hi p) ((diff x p i:ℂ)*phase k)+
  single (hi p) (lo p) ((diff x p i:ℂ)*conj (phase k))

theorem actual_kick{n:ℕ}(x:V n)(p:Pair n)(k:Fin 2)(i:Fin 6):
    kick x p k i=kickForm x p k i:=by
  ext a b;unfold kick eig
  simp only [Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
  unfold gen kickForm diff
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.of_apply,Matrix.single_apply,Complex.ofReal_sub]
  by_cases H:lo p=a ∧ hi p=b
  · have N:¬(hi p=a ∧lo p=b):=by
      intro N;exact (ordered p).ne (H.1.trans N.1.symm)
    rcases H with ⟨h1,h2⟩
    subst a;subst b
    simp [N] <;>ring
  · by_cases K:hi p=a ∧lo p=b
    · rcases K with ⟨h1,h2⟩
      subst a;subst b
      simp [H] <;>ring
    · simp [H,K]

theorem trace_units{n:ℕ}(a b c d:Fin n)(u v:ℂ):
    trace (single a b u*single c d v)=if b=c ∧a=d then u*v else 0:=by
  by_cases H:b=c
  · subst c;rw [Matrix.single_mul_single_same]
    by_cases J:a=d
    · subst d;simp [Matrix.trace_single_eq_same]
    · simp [J,Matrix.trace_single_eq_of_ne a d _ J]
  · rw [Matrix.single_mul_single_of_ne u a b c H v];simp [H]

theorem trace_pair{n:ℕ}(x:V n)(p q:Pair n)(k l:Fin 2)(i:Fin 6):
    (trace (kick x p k i*kick x q l i)).re=
      if p=q ∧k=l then 2*(diff x p i)^2 else 0:=by
  rw [actual_kick,actual_kick]
  unfold kickForm
  simp only [add_mul,mul_add,Matrix.trace_add,trace_units]
  have C:¬(hi p=lo q ∧lo p=hi q):=by
    intro H
    have P:=ordered p;have Q:=ordered q
    rw [H.1,H.2] at P
    exact (not_lt_of_ge Q.le) P
  have C':¬(lo p=hi q ∧hi p=lo q):=fun H ↦C ⟨H.2,H.1⟩
  simp only [if_neg C,if_neg C',zero_add,add_zero]
  by_cases E:p=q
  · subst q;fin_cases k <;>fin_cases l <;>simp [phase,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im] <;>ring
  · have N:¬(hi p=hi q ∧lo p=lo q):=fun H ↦E (pair_ext H.2 H.1)
    have M:¬(lo p=lo q ∧hi p=hi q):=fun H ↦E (pair_ext H.1 H.2)
    simp [N,M,E]

abbrev Tang(n:ℕ):=Pair n×Fin 2
def metric{n:ℕ}(x:V n):Matrix (Tang n) (Tang n) ℝ:=
  fun p q ↦(∑i:Fin 6,(trace (kick x p.1 p.2 i*kick x q.1 q.2 i)).re)/2
theorem actual_gram{n:ℕ}(x:V n):metric x=diagonal (fun p:Tang n ↦dist2 x p.1):=by
  ext p q
  unfold metric diagonal
  simp only [trace_pair]
  by_cases E:p=q
  · subst q;simp [dist2,←Finset.mul_sum] <;>ring
  · have N:¬(p.1=q.1 ∧p.2=q.2):=fun H ↦E (Prod.ext H.1 H.2)
    simp [E,N]

theorem orbit_density{n:ℕ}(x:V n):Real.sqrt (metric x).det=jacobian x:=by
  rw [actual_gram,Matrix.det_diagonal,Fintype.prod_prod_type]
  simp only [Fin.prod_univ_two,←sq,Finset.prod_pow,jac_eq]
  exact Real.sqrt_sq (Finset.prod_nonneg (fun p _ ↦nonneg x p))

#print axioms actual_kick
#print axioms trace_pair
#print axioms actual_gram
#print axioms orbit_density
end AdS5CFT4.Localization.CommutingOrbitGram
