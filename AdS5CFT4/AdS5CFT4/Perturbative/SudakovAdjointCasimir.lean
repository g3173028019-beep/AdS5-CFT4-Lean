import AdS5CFT4.Perturbative.ThermalHardColor

/-! Exact finite SU(N) adjoint quadratic and sandwich
identities from the actual fundamental commutator action.
No abstract Casimir value is inserted. The gl(N) color
matrix insertion annihilates the center and its square
acts on genuine matrix coordinates as N times the trace
projection. This leaves the physical adjoint invariant
subspace, even at finite rank. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SudakovColor
open Matrix Finset
open AdS5CFT4.Perturbative.AdjointBox AdS5CFT4.Perturbative.QuarticAdjoint
open AdS5CFT4.Perturbative.WilsonWeb AdS5CFT4.Perturbative.ThermalHard
open scoped BigOperators
variable {N:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]

theorem insertion_sub (A B:M N):insertion (A-B)=insertion A-insertion B:=by
  rw [sub_eq_add_neg,insertion_add,show -B=(-1:ℂ) • B by simp,insertion_smul,neg_smul,one_smul,sub_eq_add_neg]

theorem insertion_bracket (A B:M N):
    insertion (bracket A B)=insertion A*insertion B-insertion B*insertion A:=by
  unfold bracket
  rw [insertion_sub]
  unfold insertion
  simp only [mul_sub,sub_mul,lr_mul,mul_one,one_mul]
  abel

theorem insertion_sum {κ:Type*}(s:Finset κ)(A:κ→M N):
    insertion (∑a∈s,A a)=∑a∈s,insertion (A a):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [insertion,lr]
  | insert a s H ih=>rw [sum_insert H,sum_insert H,insertion_add,ih]

theorem fundamental_double_bracket (h:0 < N)(B:TraceBasis N ι)(X:M N):
    (∑a:ι,bracket (B.T a) (bracket (B.T a) X))=(N:ℂ) • X-X.trace • (1:M N):=by
  have E(a:ι):bracket (B.T a) (bracket (B.T a) X)=
      (B.T a*B.T a)*X+X*(B.T a*B.T a)-2•(B.T a*X*B.T a):=by
    unfold bracket
    simp only [mul_sub,sub_mul,Matrix.mul_assoc,two_nsmul]
    abel
  simp_rw [E,sum_sub_distrib,sum_add_distrib,two_nsmul,sum_add_distrib,←Matrix.sum_mul,←Matrix.mul_sum]
  rw [actual_quadratic h B,sandwich h B,Matrix.smul_mul,Matrix.mul_smul,mul_one,one_mul]
  have Z:(2:ℂ)*CF N+1/(N:ℂ)=N:=by
    unfold CF
    field_simp [show (N:ℂ)≠0 by exact_mod_cast h.ne']
    <;>ring
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  have Y:=congrArg (fun c:ℂ=>c*X i j) Z
  linear_combination Y

def quad (B:TraceBasis N ι):K N:=∑a:ι,insertion (B.T a)*insertion (B.T a)

theorem actual_quad_vec (h:0 < N)(B:TraceBasis N ι)(X:M N)(i j:Fin N):
    (quad B).mulVec (fun p=>X p.1 p.2) (i,j)=(N:ℂ)*X i j-X.trace*(1:M N) i j:=by
  unfold quad
  rw [Matrix.sum_mulVec]
  rw [show (∑a:ι,(insertion (B.T a)*insertion (B.T a)).mulVec (fun p=>X p.1 p.2)) (i,j)=
      (∑a:ι,bracket (B.T a) (bracket (B.T a) X)) i j by
    simp only [Finset.sum_apply,Matrix.sum_apply,←Matrix.mulVec_mulVec]
    apply sum_congr rfl
    intro a _
    have E:(insertion (B.T a)).mulVec (fun p=>X p.1 p.2)=
        fun p=>bracket (B.T a) X p.1 p.2:=by
      funext p;exact actual_insertion _ X p.1 p.2
    rw [E]
    exact actual_insertion _ (bracket (B.T a) X) i j]
  rw [fundamental_double_bracket h B]
  rfl

theorem quad_left (h:0 < N)(B:TraceBasis N ι)(X:M N):
    quad B*insertion X=(N:ℂ) • insertion X:=by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  funext p
  let A:M N:=fun i j=>v (i,j)
  rw [←Matrix.mulVec_mulVec]
  have E:(insertion X).mulVec v=fun p=>bracket X A p.1 p.2:=by
    funext p;exact actual_insertion X A p.1 p.2
  rw [E,actual_quad_vec h B,trace_bracket,zero_mul,sub_zero,Matrix.smul_mulVec]
  have K:=congrFun E p
  change _= (N:ℂ)*(insertion X).mulVec v p
  rw [K]

theorem quad_right (h:0 < N)(B:TraceBasis N ι)(X:M N):
    insertion X*quad B=(N:ℂ) • insertion X:=by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  funext p
  let A:M N:=fun i j=>v (i,j)
  rw [←Matrix.mulVec_mulVec]
  have E:(quad B).mulVec v=fun p=>((N:ℂ) • A-A.trace • (1:M N)) p.1 p.2:=by
    funext p;exact actual_quad_vec h B A p.1 p.2
  rw [E,actual_insertion,Matrix.smul_mulVec]
  have H:bracket X ((N:ℂ) • A-A.trace • (1:M N))=(N:ℂ) • bracket X A:=by
    unfold bracket
    simp only [mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul,smul_sub]
    abel
  change bracket X ((N:ℂ) • A-A.trace • (1:M N)) p.1 p.2 =
    (N:ℂ)*(insertion X).mulVec v p
  rw [H,Matrix.smul_apply,actual_insertion X A]
  rfl

#print axioms fundamental_double_bracket
#print axioms quad_left
#print axioms quad_right
end AdS5CFT4.Perturbative.SudakovColor
