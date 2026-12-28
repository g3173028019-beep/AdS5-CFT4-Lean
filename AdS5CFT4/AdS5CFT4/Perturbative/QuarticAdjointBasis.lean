import AdS5CFT4.Perturbative.QuarticAdjointNetwork

/-! # The SU(N) trace-normalized generator basis

We do not assume a U(N) generator norm equals the SU(N) one: actual
commutator insertion annihilates the center. Derive the trace-dual
resolution on the traceless space from any trace-orthogonal spanning
basis in the standard normalization Tr(Tᵃ Tᵇ)=δᵃᵇ/2.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.QuarticAdjoint
open Matrix Finset AdjointBox
open scoped BigOperators
variable {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem project_trace {N : ℕ} (hn : 0<N) (A : M N) : (project A).trace=0 := by
  have E : (N:ℂ)≠0 := by exact_mod_cast hn.ne'
  simp [project,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,E]

theorem trace_project_preserved (A B : M N) (h : A.trace=0) :
    (A*project B).trace=(A*B).trace := by
  simp [project,mul_sub,Matrix.mul_smul,Matrix.trace_sub,Matrix.trace_smul,h]

/-- Normalization and spanning conditions for actual complexified su(N).
These conditions do not assume any value of a quartic invariant. -/
structure TraceBasis (N : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  T : ι→M N
  traceless : ∀ a,(T a).trace=0
  orthogonal : ∀ a b,(T a*T b).trace=if a=b then 1/2 else 0
  spans : ∀ A : M N,A.trace=0→∃ c : ι→ℂ,A=∑ a,c a • T a

theorem basis_resolution {N : ℕ} (hn : 0<N) (B : TraceBasis N ι) (A : M N) :
    project A=∑ a,(2*(B.T a*A).trace) • B.T a := by
  obtain ⟨c,hc⟩:=B.spans (project A) (project_trace hn A)
  have E (a : ι) : 2*(B.T a*A).trace=c a := by
    rw [←trace_project_preserved (B.T a) A (B.traceless a),hc,Matrix.mul_sum,Matrix.trace_sum]
    simp_rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,B.orthogonal,mul_ite,mul_zero]
    simp [Finset.sum_ite_eq,Finset.sum_ite_eq',mul_assoc]
    ring
  simp_rw [E]
  exact hc

theorem unit_resolution (A : M N) :
    (∑ p : Fin N×Fin N,A p.1 p.2 • unit p.1 p.2)=A := by
  ext i j
  simp [Fintype.sum_prod_type,Matrix.sum_apply,unit,Matrix.smul_apply,Matrix.single_apply,
    smul_eq_mul,ite_and,mul_ite]

def unpackColors (N : ℕ) : (Slot→Fin N×Fin N) ≃ Color N×Color N where
  toFun r := (fun a=>(r a).1,fun a=>(r a).2)
  invFun p a := (p.1 a,p.2 a)
  left_inv r := by funext a; exact Prod.eta (r a)
  right_inv p := rfl

theorem matrix_D_expansion (X : Slot→M N) :
    D N X=∑ i : Color N,∑ j : Color N,
      (∏ a,X a (i a) (j a))*colorD i j := by
  calc
    D N X = D N (fun a=>∑ p : Fin N×Fin N,X a p.1 p.2 • unit p.1 p.2) := by
      simp_rw [unit_resolution]
    _ = ∑ r : Slot→Fin N×Fin N,
        D N (fun a=>X a (r a).1 (r a).2 • unit (r a).1 (r a).2) :=
      (D N).map_sum _
    _ = ∑ r : Slot→Fin N×Fin N, (∏ a,X a (r a).1 (r a).2)*
        D N (fun a=>unit (r a).1 (r a).2) := by
      apply Finset.sum_congr rfl
      intro r _
      rw [(D N).map_smul_univ]
      rfl
    _ = ∑ p : Color N×Color N, (∏ a,X a (p.1 a) (p.2 a))*colorD p.1 p.2 :=
      Fintype.sum_equiv (unpackColors N) _ _ (fun _=>rfl)
    _ = _ := Fintype.sum_prod_type _

def genD (B : TraceBasis N ι) (a : Slot→ι) := D N (fun k=>B.T (a k))

theorem basis_D_expansion {N : ℕ} (hn : 0<N) (B : TraceBasis N ι) (X : Slot→M N) :
    D N X=∑ a : Slot→ι,(∏ k,2*(B.T (a k)*X k).trace)*genD B a := by
  calc
    D N X = D N (fun k=>project (X k)) := (D_project X).symm
    _ = D N (fun k=>∑ a,(2*(B.T a*X k).trace) • B.T a) := by
      simp_rw [basis_resolution hn B]
    _ = ∑ a : Slot→ι,D N (fun k=>(2*(B.T (a k)*X k).trace) • B.T (a k)) :=
      (D N).map_sum _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      rw [(D N).map_smul_univ]
      rfl

theorem unit_basis_expansion {N : ℕ} (hn : 0<N) (B : TraceBasis N ι) (i j : Color N) :
    colorD i j=∑ a : Slot→ι,(∏ k,2*B.T (a k) (j k) (i k))*genD B a := by
  unfold colorD
  rw [basis_D_expansion hn B]
  simp [unit,Matrix.trace_mul_single,MulOpposite.op_one,one_smul]

#print axioms basis_resolution
#print axioms matrix_D_expansion
#print axioms unit_basis_expansion
end AdS5CFT4.Perturbative.QuarticAdjoint
