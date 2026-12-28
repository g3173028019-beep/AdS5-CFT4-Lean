import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic

/-! Signed radial boundary tomography needs ONLY the generic Newton
recurrence, not the D3 transverse null-polarization machinery. The
real-field specialization of the recurrence below is extracted
from Moduli.D3NewtonProbes (same Mathlib kernel), whose unrelated
eight-module missing cache closure is not rebuilt here. Lagrange
interpolation then tests arbitrary functions on the finite support,
including half-open interval membership and oriented boundary atoms. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.BoundaryMoments
open Finset MvPolynomial Polynomial
open scoped BigOperators Polynomial
variable {N:ℕ}
def readSym(x:Fin N→ℝ):MvPolynomial (Fin N) ℝ →+* ℝ:=MvPolynomial.eval x
abbrev power(N k:ℕ):MvPolynomial (Fin N) ℝ:=MvPolynomial.psum (Fin N) ℝ k
abbrev elementary(N k:ℕ):MvPolynomial (Fin N) ℝ:=MvPolynomial.esymm (Fin N) ℝ k
theorem read_power(x:Fin N→ℝ)(k:ℕ):readSym x (power N k)=∑a,x a^k :=by
  simp [readSym,power,psum]
theorem read_zero(x:Fin N→ℝ):readSym x (elementary N 0)=1 :=by simp [readSym,elementary,esymm]
theorem beyond(x:Fin N→ℝ)(k:ℕ)(hk:N<k):readSym x (elementary N k)=0 :=by
  have hn:(univ:Finset (Fin N)).card<k:=by simpa using hk
  simp [readSym,elementary,esymm,Finset.powersetCard_eq_empty.mpr hn]
theorem newton_determines (x y:Fin N→ℝ)(obs:∀k≤N,∑a,x a^k=∑a,y a^k):
    ∀k,readSym x (power N k)=readSym y (power N k) ∧
      readSym x (elementary N k)=readSym y (elementary N k) :=by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases z:k=0
    · subst k;simp [read_zero,read_power]
    have pos:0<k:=by omega
    have tab (w:Fin N→ℝ):=congrArg (readSym w) (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin N) ℝ k pos)
    simp only [map_sub,map_sum,map_mul,map_pow,map_neg,map_one,map_natCast] at tab
    have eqsum:
        (∑ a ∈ antidiagonal k with a.1 ∈ Set.Ioo 0 k,
          (-1:ℝ)^a.1*readSym x (elementary N a.1)*readSym x (power N a.2))=
        ∑ a ∈ antidiagonal k with a.1 ∈ Set.Ioo 0 k,
          (-1:ℝ)^a.1*readSym y (elementary N a.1)*readSym y (power N a.2) :=by
      apply sum_congr rfl;intro a ha
      obtain ⟨ha,lo,hi⟩:=mem_filter.mp ha
      have ad:=mem_antidiagonal.mp ha
      rw [(ih _ hi).2,(ih a.2 (by omega)).1]
    by_cases small:k≤N
    · have eqp: readSym x (power N k)=readSym y (power N k):=by
        simpa only [read_power] using obs k small
      refine ⟨eqp,mul_left_cancel₀ (a:=(-1:ℝ)^(k+1)*(k:ℝ)) ?_ ?_⟩
      · exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast z)
      · linear_combination (tab y)-(tab x)+eqp+eqsum
    · have ex:=beyond x k (by omega); have ey:=beyond y k (by omega)
      refine ⟨?_,ex.trans ey.symm⟩
      rw [tab x,tab y,ex,ey,eqsum]


theorem all_powers(x y:Fin N→ℝ)(obs:∀k≤N,∑a,x a^k=∑a,y a^k):
    ∀k,∑a,x a^k=∑a,y a^k:=by
  intro k
  simpa only [read_power] using (newton_determines x y obs k).1

theorem all_polynomials(x y:Fin N→ℝ)(obs:∀k≤N,∑a,x a^k=∑a,y a^k)(p:ℝ[X]):
    (∑a,p.eval (x a))=∑a,p.eval (y a):=by
  have hd:p.natDegree<p.natDegree+1:=Nat.lt_succ_self _
  simp_rw [Polynomial.eval_eq_sum_range' hd]
  rw [Finset.sum_comm,Finset.sum_comm (s:=univ)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [←mul_sum,←mul_sum,all_powers x y obs k]

theorem arbitrary_finite_tests(x y:Fin N→ℝ)(obs:∀k≤N,∑a,x a^k=∑a,y a^k)(F:ℝ→ℝ):
    (∑a,F (x a))=∑a,F (y a):=by
  classical
  let S:Finset ℝ:=univ.image x∪univ.image y
  let p:ℝ[X]:=Lagrange.interpolate S id F
  have read(z:ℝ)(H:z∈S):p.eval z=F z:=by
    unfold p
    exact Lagrange.eval_interpolate_at_node F (fun a ha b hb K=>K) H
  have a(i:Fin N):p.eval (x i)=F (x i):=read _ (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
  have b(i:Fin N):p.eval (y i)=F (y i):=read _ (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
  have E:=all_polynomials x y obs p
  simpa only [a,b] using E

#print axioms arbitrary_finite_tests
end AdS5CFT4.Moduli.LLM.BoundaryMoments
