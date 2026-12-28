import AdS5CFT4.Perturbative.XXXABAComponent

/-! Original finite-chain all-Z state, not an assumed ABA
pseudovacuum. Triangularity and A/D eigenvalues follow by actual
ordered local R multiplication. B genuinely creates the first-site
one-magnon amplitude u^(L−1). -/
noncomputable section
namespace AdS5CFT4.Perturbative.XXX.ABA
open Matrix
set_option backward.isDefEq.respectTransparency false

def vacuumRow:(n:ℕ)→Row n
  | 0=>()
  | n+1=>(false,vacuumRow n)
def vacuumVec(n:ℕ):Row n→ℂ:=fun x=>if x=vacuumRow n then 1 else 0

theorem actual_vacuum_mono(u:ℂ)(n:ℕ)(x:Row n):
    monoAt u n x (vacuumRow n) false false=(u+1)^n*(vacuumVec n x) ∧
    monoAt u n x (vacuumRow n) true true=u^n*(vacuumVec n x) ∧
    monoAt u n x (vacuumRow n) true false=0:=by
  induction n with
  | zero=>
    have E:x=vacuumRow 0:=@Subsingleton.elim Unit inferInstance _ _
    simp [monoAt,vacuumVec,E,Matrix.one_apply]
  | succ n ih=>
    rcases x with ⟨p,x⟩
    have H:=ih x
    rcases H with ⟨A,D,C⟩
    change (vertex u p false*monoAt u n x (vacuumRow n)) false false=
      (u+1)^(n+1)*(if (p,x)=(false,vacuumRow n) then 1 else 0) ∧
      (vertex u p false*monoAt u n x (vacuumRow n)) true true=
      u^(n+1)*(if (p,x)=(false,vacuumRow n) then 1 else 0) ∧
      (vertex u p false*monoAt u n x (vacuumRow n)) true false=0
    cases p <;>simp [vertex,Matrix.mul_apply,Fintype.sum_bool,A,D,C,vacuumVec,Prod.mk.injEq,pow_succ,mul_comm]
    <;>ring

theorem vacuum_column(u:ℂ)(n:ℕ)(a b:Bool)(x:Row n):
    (entry u n a b*ᵥvacuumVec n) x=monoAt u n x (vacuumRow n) a b:=by
  simp [Matrix.mulVec,dotProduct,entry,vacuumVec,mul_ite]

theorem actual_A_vacuum(u:ℂ)(n:ℕ):aOp u n*ᵥvacuumVec n=(u+1)^n • vacuumVec n:=by
  funext x;unfold aOp;rw [vacuum_column,(actual_vacuum_mono u n x).1];rfl

theorem actual_D_vacuum(u:ℂ)(n:ℕ):dOp u n*ᵥvacuumVec n=u^n • vacuumVec n:=by
  funext x;unfold dOp;rw [vacuum_column,(actual_vacuum_mono u n x).2.1];rfl

theorem actual_C_vacuum(u:ℂ)(n:ℕ):cOp u n*ᵥvacuumVec n=0:=by
  funext x;unfold cOp;rw [vacuum_column,(actual_vacuum_mono u n x).2.2];rfl

theorem actual_first_impurity(u:ℂ)(n:ℕ):
    (bOp u (n+1)*ᵥvacuumVec (n+1)) ((true,vacuumRow n):Row (n+1))=u^n:=by
  unfold bOp;rw [vacuum_column]
  change (vertex u true false*monoAt u n (vacuumRow n) (vacuumRow n)) false true=u^n
  simp [vertex,Matrix.mul_apply,Fintype.sum_bool,(actual_vacuum_mono u n (vacuumRow n)).2.1,vacuumVec]

theorem genuine_B_nonzero {u:ℂ}(U:u≠0)(n:ℕ):
    bOp u (n+1)*ᵥvacuumVec (n+1)≠0:=by
  intro E
  have H:=congrArg (fun f:Row (n+1)→ℂ=>f ((true,vacuumRow n):Row (n+1))) E
  rw [actual_first_impurity] at H
  exact pow_ne_zero n U H

#print axioms actual_vacuum_mono
#print axioms actual_A_vacuum
#print axioms genuine_B_nonzero
end AdS5CFT4.Perturbative.XXX.ABA
