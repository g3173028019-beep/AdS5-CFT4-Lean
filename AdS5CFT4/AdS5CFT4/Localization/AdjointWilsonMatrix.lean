import AdS5CFT4.Localization.AdjointWilsonWeights
import Mathlib.Data.Matrix.Basis
/-! # The genuine traceless adjoint matrix action and its weight trace
The selected weight set omits (0,0) only. Use actual matrix units
E_ij off diagonal and E_ii−E₀₀ on diagonal (i≠0). Their retained
entries recover the coefficients, and together with the trace they
reconstruct every matrix. In this coordinate basis the true Cartan
conjugation acts by the independently defined root exponent.
-/
open Matrix Finset Real
noncomputable section
namespace AdS5CFT4.Localization.AdjointWilsonMatrix
open AdjointWilsonWeights
variable (N:ℕ) [NeZero N]

abbrev Mat:=Matrix (Fin N) (Fin N) ℝ
def E(i j:Fin N):Mat N:=Matrix.single i j 1
def B(p:Fin N×Fin N):Mat N:=E N p.1 p.2-if p.1=p.2 then E N 0 0 else 0

theorem B00:B N (0,0)=0:=by simp [B]
theorem B_trace(p:Fin N×Fin N):(B N p).trace=0:=by
  unfold B
  by_cases Q:p.1=p.2
  · rw [if_pos Q,Matrix.trace_sub]
    simp [E,Matrix.trace,Matrix.single_apply,Q]
  · rw [if_neg Q,sub_zero]
    simp [E,Matrix.trace,Matrix.single_apply,Q,show ∀ k:Fin N,¬(p.1=k ∧ p.2=k) from fun k h ↦Q (h.1.trans h.2.symm)]

theorem coordinate (p q:Fin N×Fin N)(Q:q∈weights N):
    B N p q.1 q.2=if p=q then 1 else 0:=by
  have H:q≠(0,0):=Finset.ne_of_mem_erase Q
  have T:¬((0:Fin N)=q.1 ∧ (0:Fin N)=q.2):=by
    intro A
    exact H (Prod.ext A.1.symm A.2.symm)
  unfold B
  by_cases D:p.1=p.2
  · simp [D,E,Matrix.single_apply,T,Prod.ext_iff]
  · simp [D,E,Matrix.single_apply,←Prod.ext_iff]

theorem entry_sum (X:Mat N)(i j:Fin N):
    (∑p:Fin N×Fin N,X p.1 p.2*E N p.1 p.2 i j)=X i j:=by
  rw [Fintype.sum_prod_type]
  simp only [E,Matrix.single_apply, mul_ite,mul_one,mul_zero]
  have H(a b:Fin N):(if a=i ∧ b=j then X a b else 0)=(if a=i then if b=j then X a b else 0 else 0):=by
    by_cases A:a=i <;> simp [A]
  simp [H]

theorem trace_sum (X:Mat N):
    (∑p:Fin N×Fin N,if p.1=p.2 then X p.1 p.2 else 0)=X.trace:=by
  rw [Fintype.sum_prod_type]
  simp [Matrix.trace]

theorem reconstruction(X:Mat N):
    (∑p∈weights N,X p.1 p.2 • B N p)+X.trace • E N 0 0=X:=by
  have H: (∑p∈weights N,X p.1 p.2 • B N p)=∑p:Fin N×Fin N,X p.1 p.2 • B N p:=by
    have Q:=sum_erase_add (s:=univ) (f:=fun p:Fin N×Fin N ↦X p.1 p.2 • B N p) (mem_univ (0,0))
    simpa [weights,B00] using Q
  rw [H]
  ext i j
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply]
  have F(p:Fin N×Fin N):X p.1 p.2*B N p i j =
      X p.1 p.2*E N p.1 p.2 i j-(if p.1=p.2 then X p.1 p.2 else 0)*E N 0 0 i j:=by
    by_cases P:p.1=p.2 <;> simp [B,P,mul_sub]
  simp_rw [F,sum_sub_distrib,←sum_mul,entry_sum,trace_sum]
  ring

theorem traceless_expansion (X:Mat N)(T:X.trace=0):
    (∑p∈weights N,X p.1 p.2 • B N p)=X:=by simpa [T] using reconstruction N X

def D(t:ℝ)(x:cartan N):Mat N:=diagonal (fun i ↦exp (t*x i))
def act(t:ℝ)(x:cartan N)(X:Mat N):Mat N:=D N t x*X*D N (-t) x

theorem act_entry(t:ℝ)(x:cartan N)(X:Mat N)(i j:Fin N):
    act N t x X i j=exp (t*weight N (i,j) x)*X i j:=by
  unfold act D
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  rw [←show exp (t*x i)*exp (-t*x j)=exp (t*weight N (i,j) x) by
    rw [←exp_add];congr 1;unfold weight;simp;ring]
  ring

def representation(t:ℝ)(x:cartan N):Matrix {p // p∈weights N} {p // p∈weights N} ℝ:=
  fun q p ↦act N t x (B N p.val) q.val.1 q.val.2

theorem diagonal_representation(t:ℝ)(x:cartan N):
    representation N t x=diagonal (fun p:{q // q∈weights N} ↦exp (t*weight N p.val x)):=by
  ext q p
  rw [representation,act_entry,coordinate N p.val q.val q.property,Matrix.diagonal_apply]
  by_cases H:p=q
  · subst q;simp
  · have K:p.val≠q.val:=fun Q ↦H (Subtype.ext Q)
    simp [K,Ne.symm H]

theorem adjoint_trace(t:ℝ)(x:cartan N):
    (representation N t x).trace=character N t x:=by
  rw [diagonal_representation,Matrix.trace_diagonal]
  unfold character
  exact Finset.sum_coe_sort (weights N) (fun p ↦exp (t*weight N p x))

#print axioms traceless_expansion
#print axioms adjoint_trace
end AdS5CFT4.Localization.AdjointWilsonMatrix
