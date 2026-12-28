import AdS5CFT4.Perturbative.XXXABAOffShellAlgebra

/-! Off-shell action of either diagonal monodromy entry on an
arbitrary finite set of distinct Bethe roots. Finite-set induction
uses the true B operator product, certified RTT exchange, and the
independent scalar combination of the two histories for each root.
The external spectral parameter need only avoid the set. -/
noncomputable section
namespace AdS5CFT4.Perturbative.XXX.ABA
open Matrix Finset

def wanted(c:Bool)(n:ℕ)(u:ℂ)(s:Finset ℂ):M n:=
    fProd c u s • (bProd n s*diagOp c u n)
def unwanted(c:Bool)(n:ℕ)(u:ℂ)(s:Finset ℂ):M n:=
    ∑w∈s,offTerm c n u s w

theorem distribute_action {n:ℕ}(a:ℂ)(B T:M n)(s:Finset ℂ)(F:ℂ→M n):
    a • (B*(T+∑w∈s,F w))=
      a • (B*T)+∑w∈s,a • (B*F w):=by
  rw [Matrix.mul_add,smul_add,Finset.mul_sum,smul_sum]

theorem actual_diag_offshell(c:Bool)(n:ℕ)(s:Finset ℂ)(u:ℂ)(U:u∉s):
    diagOp c u n*bProd n s=wanted c n u s+unwanted c n u s:=by
  induction s using Finset.induction_on generalizing u with
  | empty=>simp [wanted,unwanted]
  | @insert v s V ih=>
    have UV:u≠v:=fun E=>U (E.symm ▸ mem_insert_self v s)
    have U':u∉s:=fun E=>U (mem_insert_of_mem E)
    have H:=ih u U'
    have J:=ih v V
    rw [bProd_insert n V,←Matrix.mul_assoc,diag_exchange c UV n,
      Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,
      Matrix.mul_assoc (bOp v n) (diagOp c u n),Matrix.mul_assoc (bOp u n) (diagOp c v n),H,J]
    unfold unwanted
    rw [distribute_action,distribute_action]
    unfold wanted
    rw [wanted_join c n u V,head_join c n u V]
    rw [Finset.sum_insert V]
    have E:(∑w∈s,fc c u v • (bOp v n*offTerm c n u s w))+
          (∑w∈s,gc c u v • (bOp u n*offTerm c n v s w))=
          ∑w∈s,offTerm c n u (insert v s) w:=by
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro w W
      exact actual_unwanted_join c n V W UV (fun H=>U' (H.symm ▸ W))
    calc
      _=wanted c n u (insert v s)+(offTerm c n u (insert v s) v+
        ((∑w∈s,fc c u v • (bOp v n*offTerm c n u s w))+
        (∑w∈s,gc c u v • (bOp u n*offTerm c n v s w)))):=by unfold wanted;abel
      _=_:=by rw [E];rfl

#print axioms actual_diag_offshell
end AdS5CFT4.Perturbative.XXX.ABA
