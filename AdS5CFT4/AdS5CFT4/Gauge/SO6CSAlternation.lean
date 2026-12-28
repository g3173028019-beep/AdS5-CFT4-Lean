import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic
/-! The actual oriented top-form on five coordinates, with matrix products
allowed in each summand. These are the signed 5! permutations, not an
assumed graded cyclic trace. A permuted word gets its precise orientation. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO6CS
open scoped BigOperators
abbrev Ix:=Fin 5
abbrev Perm:=Equiv.Perm Ix
def eps(σ:Perm):ℂ:=((↑(Equiv.Perm.sign σ):ℤ):ℂ)
theorem eps_mul(σ τ:Perm):eps (σ*τ)=eps σ*eps τ:=by
  simp [eps,Equiv.Perm.sign_mul]
theorem eps_sq(τ:Perm):eps τ*eps τ=1:=by
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h|h
  · simp [eps,h]
  · simp [eps,h]

def alt {V:Type*}[AddCommMonoid V][Module ℂ V](f:Perm→V):V:=∑σ:Perm,eps σ•f σ
theorem alt_add {V:Type*}[AddCommMonoid V][Module ℂ V](f g:Perm→V):
    alt (fun σ=>f σ+g σ)=alt f+alt g:=by
  simp [alt,smul_add,Finset.sum_add_distrib]
theorem alt_zero {V:Type*}[AddCommMonoid V][Module ℂ V]:
    alt (fun _:Perm=>(0:V))=0:=by simp [alt]
theorem alt_smul {V:Type*}[AddCommMonoid V][Module ℂ V](a:ℂ)(f:Perm→V):
    alt (fun σ=>a•f σ)=a•alt f:=by
  unfold alt
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [smul_smul,smul_smul,mul_comm a]
theorem alt_sub {V:Type*}[AddCommGroup V][Module ℂ V](f g:Perm→V):
    alt (fun σ=>f σ-g σ)=alt f-alt g:=by
  simp [alt,smul_sub,Finset.sum_sub_distrib]
theorem alt_reindex {V:Type*}[AddCommMonoid V][Module ℂ V](f:Perm→V)(τ:Perm):
    alt (fun σ=>f (σ*τ))=eps τ•alt f:=by
  have H:=Equiv.sum_comp (Equiv.mulRight τ) (fun σ:Perm=>eps σ•f σ)
  change (∑σ:Perm,eps (σ*τ)•f (σ*τ))=alt f at H
  calc
    alt (fun σ=>f (σ*τ))=eps τ•(∑σ:Perm,eps (σ*τ)•f (σ*τ)):=by
      unfold alt
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      rw [smul_smul,eps_mul,mul_comm (eps σ),←mul_assoc,eps_sq,one_mul]
    _=eps τ•alt f:=by rw [H]
def cyc3:Perm:=Equiv.swap 0 1*Equiv.swap 1 2
def cyc5:Perm:=Equiv.swap 0 1*Equiv.swap 1 2*Equiv.swap 2 3*Equiv.swap 3 4
theorem cyc3_values:cyc3 0=1∧cyc3 1=2∧cyc3 2=0∧cyc3 3=3∧cyc3 4=4:=by decide
theorem cyc3_sign:eps cyc3=1:=by norm_num [cyc3,eps,Equiv.Perm.sign_mul,Equiv.Perm.sign_swap]
theorem cyc5_values:cyc5 0=1∧cyc5 1=2∧cyc5 2=3∧cyc5 3=4∧cyc5 4=0:=by decide
theorem cyc5_sign:eps cyc5=1:=by norm_num [cyc5,eps,Equiv.Perm.sign_mul,Equiv.Perm.sign_swap]
theorem alt_cyc3 {V:Type*}[AddCommMonoid V][Module ℂ V](f:Perm→V):
    alt (fun σ=>f (σ*cyc3))=alt f:=by rw [alt_reindex,cyc3_sign,one_smul]
theorem alt_cyc5 {V:Type*}[AddCommMonoid V][Module ℂ V](f:Perm→V):
    alt (fun σ=>f (σ*cyc5))=alt f:=by rw [alt_reindex,cyc5_sign,one_smul]
theorem alt_swap {V:Type*}[AddCommGroup V][Module ℂ V](f:Perm→V)(i j:Ix)(h:i≠j):
    alt (fun σ=>f (σ*Equiv.swap i j))= -alt f:=by
  rw [alt_reindex]
  have E:eps (Equiv.swap i j)=-1:=by norm_num [eps,Equiv.Perm.sign_swap h]
  rw [E,neg_one_smul]
#print axioms alt_reindex
#print axioms alt_cyc3
#print axioms alt_swap
end AdS5CFT4.Gauge.SO6CS
