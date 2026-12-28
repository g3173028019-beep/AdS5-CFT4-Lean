import AdS5CFT4.Localization.SphereGaussianPair
/-! # Shared actual finite-colour product measure identities
Extracted verbatim from SphereGaussianColor, generalizing only the
scalar codomain from real to RCLike. The same real probability
measure supports both real Wilson flux variables and complex
holomorphic local insertions; independent-colour factorization is
proved once. -/
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace AdS5CFT4.Localization.SphereGaussianColor
open SphereGaussianPair
variable {L:Type*} [RCLike L]
abbrev State(D:ℕ):Type:=Fin D→P
abbrev measure(D:ℕ):Measure (State D):=Measure.pi (fun _ ↦μ)
def mark {D:ℕ}(i j:Fin D)(f g:P→L)(k:Fin D)(p:P):L:=if k=i then f p else if k=j then g p else 1
theorem marked_product {D:ℕ}{i j:Fin D}(H:i≠j)(f g:P→L)(p:State D):f (p i)*g (p j)=∏k,mark i j f g k (p k):=by
  classical
  have L(k:Fin D):(mark i j f g k (p k))=(if k=i then f (p k) else 1)*(if k=j then g (p k) else 1):=by
    by_cases A:k=i
    · have B:k≠j:=fun Z ↦H (A.symm.trans Z)
      simp [mark,A,B,H,H.symm]
    · by_cases B:k=j <;> simp [mark,A,B,H,H.symm]
  simp_rw [L,prod_mul_distrib]
  have I:(∏k:Fin D,if k=i then f (p k) else 1)=f (p i):=by
    rw [prod_eq_single i]
    · simp
    · intro k _ K;simp [K]
    · simp
  have J:(∏k:Fin D,if k=j then g (p k) else 1)=g (p j):=by
    rw [prod_eq_single j]
    · simp
    · intro k _ K;simp [K]
    · simp
  rw [I,J]
theorem independent {D:ℕ}{i j:Fin D}(H:i≠j){f g:P→L}(F:Integrable f μ)(G:Integrable g μ):
    (∫p:State D,f (p i)*g (p j) ∂measure D)=(∫p,f p ∂μ)*(∫p,g p ∂μ):=by
  classical
  let w:=mark i j f g
  have E(p:State D):f (p i)*g (p j)=∏k,w k (p k):=marked_product H f g p
  simp_rw [E]
  rw [integral_fintype_prod_eq_prod]
  have Q(k:Fin D):(∫p,w k p ∂μ)=
      (if k=i then ∫p,f p ∂μ else 1)*(if k=j then ∫p,g p ∂μ else 1):=by
    by_cases A:k=i
    · have B:k≠j:=fun Z ↦H (A.symm.trans Z)
      simp [w,mark,A,B,H,H.symm]
    · by_cases B:k=j <;>simp [w,mark,A,B,H,H.symm]
  simp_rw [Q,prod_mul_distrib]
  have I:(∏k:Fin D,if k=i then ∫p,f p ∂μ else 1)=∫p,f p ∂μ:=by
    rw [prod_eq_single i]
    · simp
    · intro k _ K;simp [K]
    · simp
  have J:(∏k:Fin D,if k=j then ∫p,g p ∂μ else 1)=∫p,g p ∂μ:=by
    rw [prod_eq_single j]
    · simp
    · intro k _ K;simp [K]
    · simp
  rw [I,J]
theorem independent_i {D:ℕ}{i j:Fin D}(H:i≠j){f g:P→L}(F:Integrable f μ)(G:Integrable g μ):
    Integrable (fun p:State D ↦f (p i)*g (p j)) (measure D):=by
  classical
  let w:=mark i j f g
  have W(k:Fin D):Integrable (w k) μ:=by unfold w mark;split_ifs <;>first | exact F | exact G | exact integrable_const _
  have E(p:State D):f (p i)*g (p j)=∏k,w k (p k):=marked_product H f g p
  simp_rw [E]
  exact Integrable.fintype_prod W
theorem coord_integral {D:ℕ}(i:Fin D)(f:P→L)(F:Integrable f μ):
    (∫p:State D,f (p i) ∂measure D)=∫p,f p ∂μ:=
  integral_comp_eval (μ:=fun _:Fin D ↦μ) (i:=i) (f:=f) F.aestronglyMeasurable
theorem coord_i {D:ℕ}(i:Fin D)(f:P→L)(F:Integrable f μ):
    Integrable (fun p:State D ↦f (p i)) (measure D):=
  integrable_comp_eval (μ:=fun _:Fin D ↦μ) (i:=i) (f:=f) F
#print axioms independent
end AdS5CFT4.Localization.SphereGaussianColor
