import AdS5CFT4.Protected.IndependentLightSquareCovariance
/-! Actual covariance of every linear functional of X².
Its off-diagonal color part is N copies of the ordinary
covariance; the extra mode is the scalar identity matrix. -/
noncomputable section
namespace AdS5CFT4.Protected.IndependentLight
open Finset MeasureTheory Gaussian
open scoped Classical ComplexConjugate
variable {n:ℕ}
abbrev ColorFunc(n:ℕ):=Fin n×Fin n→ℂ
def squarePacket(c:ColorFunc n)(x:ColorFunc n):ℂ:=packet c (fun e=>squareEntry x e.1 e.2)

theorem actual_square_packet(c d:ColorFunc n):
 Integrable (fun x=>conj (squarePacket c x)*squarePacket d x) (ensemble (Fin n×Fin n)) ∧
 (∫x,conj (squarePacket c x)*squarePacket d x ∂ensemble (Fin n×Fin n))=
 (n:ℂ)*(∑a,conj (c a)*d a)+(∑i:Fin n,conj (c (i,i)))*(∑j:Fin n,d (j,j)):=by
 have E(x:ColorFunc n):conj (squarePacket c x)*squarePacket d x=
    ∑a:Fin n×Fin n,∑b:Fin n×Fin n,(conj (c a)*d b)*(conj (squareEntry x a.1 a.2)*squareEntry x b.1 b.2):=by
   unfold squarePacket packet
   rw [map_sum,sum_mul]
   simp_rw [map_mul,mul_sum]
   apply sum_congr rfl;intro a _
   apply sum_congr rfl;intro b _;ring
 simp_rw [E]
 have I(a b:Fin n×Fin n):=
   ((actual_square_covariance a.1 a.2 b.1 b.2).1).const_mul (conj (c a)*d b)
 refine ⟨integrable_finsetSum _ (fun a _=>integrable_finsetSum _ (fun b _=>I a b)),?_⟩
 rw [integral_finsetSum _ (fun a _=>integrable_finsetSum _ (fun b _=>I a b))]
 simp_rw [integral_finsetSum _ (fun b _=>I _ b),integral_const_mul,
   (actual_square_covariance _ _ _ _).2,mul_add,sum_add_distrib,←Prod.ext_iff]
 have A:(∑a:Fin n×Fin n,∑b:Fin n×Fin n,
    (conj (c a)*d b)*(if a=b then (n:ℂ) else 0))=(n:ℂ)*(∑a,conj (c a)*d a):=by
   simp [mul_ite,←sum_mul,mul_comm,eq_comm,mul_sum]
 have B:(∑a:Fin n×Fin n,∑b:Fin n×Fin n,
    (conj (c a)*d b)*(if a.1=a.2∧b.1=b.2 then (1:ℂ) else 0))=
    (∑i:Fin n,conj (c (i,i)))*(∑j:Fin n,d (j,j)):=by
   simp only [Fintype.sum_prod_type,mul_ite,ite_and,mul_one,mul_zero]
   rw [sum_mul]
   simp_rw [mul_sum]
   simp
 rw [A,B]

#print axioms actual_square_packet
end AdS5CFT4.Protected.IndependentLight
