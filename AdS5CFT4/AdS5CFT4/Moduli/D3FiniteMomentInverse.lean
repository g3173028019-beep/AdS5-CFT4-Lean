import AdS5CFT4.Moduli.D3MomentSeparation
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Logic.Equiv.Basic

/-! Power sums through degree 2N−1 determine an unordered size-N
atomic spectrum (a sufficient bound; optimality is not asserted).
This counts repeated branes via their *multiplicities*, not only their
sets of positions. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multipoles.Tomography
open Finset Polynomial
open scoped BigOperators Polynomial
variable {N:ℕ}
def supS (x y:Fin N→ℂ):Finset ℂ:=univ.image x∪univ.image y
theorem support_card (x y:Fin N→ℂ):(supS x y).card≤2*N :=by
  calc
    _ ≤ (univ.image x).card+(univ.image y).card:=card_union_le ..
    _ ≤ (univ:Finset (Fin N)).card+univ.card :=Nat.add_le_add card_image_le card_image_le
    _ = _ :=by simp; omega
def test (S:Finset ℂ)(c:ℂ):ℂ[X] :=∏j∈S.erase c,(X-C j)
theorem test_deg {S:Finset ℂ} {c:ℂ} (hc:c∈S):(test S c).natDegree<S.card :=by
  have d:=Polynomial.natDegree_prod_le (S.erase c) (fun j:ℂ↦(X-C j:ℂ[X]))
  have e : (test S c).natDegree ≤ (S.erase c).card := by simpa [test] using d
  exact e.trans_lt (card_erase_lt_of_mem hc)
theorem test_nonzero (S:Finset ℂ)(c:ℂ):(test S c).eval c≠0 :=by
  simp only [test,eval_prod,eval_sub,eval_X,eval_C]
  exact Finset.prod_ne_zero_iff.mpr fun a ha↦sub_ne_zero.mpr (Finset.mem_erase.mp ha).1.symm
theorem test_read {S:Finset ℂ} {w c:ℂ} (hw:w∈S) :
    (test S c).eval w=if w=c then (test S c).eval c else 0 :=by
  by_cases e:w=c
  · subst w; simp
  · rw [if_neg e,test,eval_prod]; exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨e,hw⟩) (by simp)

theorem all_polynomials (x y:Fin N→ℂ)
    (obs:∀k<2*N,∑a,x a^k=∑a,y a^k) {p:ℂ[X]} (hd:p.natDegree<2*N):
    ∑a,p.eval (x a)=∑a,p.eval (y a) :=by
  simp_rw [eval_eq_sum_range' hd]
  rw [Finset.sum_comm,Finset.sum_comm (s:=univ)]
  apply Finset.sum_congr rfl; intro k hk
  rw [←mul_sum,←mul_sum,obs k (mem_range.mp hk)]

theorem fiber_count (x y:Fin N→ℂ) (obs:∀k<2*N,∑a,x a^k=∑a,y a^k) (c:ℂ) :
    Fintype.card {a // x a=c}=Fintype.card {a // y a=c} :=by
  classical
  have mx(a:Fin N):x a∈supS x y:=mem_union_left _ (mem_image_of_mem _ (mem_univ a))
  have my(a:Fin N):y a∈supS x y:=mem_union_right _ (mem_image_of_mem _ (mem_univ a))
  rw [Fintype.card_subtype,Fintype.card_subtype]
  by_cases hc:c∈supS x y
  · have h:=all_polynomials x y obs ((test_deg hc).trans_le (support_card x y))
    simp only [test_read (c:=c) (mx _),test_read (c:=c) (my _),←Finset.sum_filter] at h
    simp only [Finset.sum_const,nsmul_eq_mul] at h
    exact_mod_cast (mul_right_cancel₀ (test_nonzero (supS x y) c) h)
  · have nx(a:Fin N):x a≠c:=fun e↦hc (e ▸ mx a)
    have ny(a:Fin N):y a≠c:=fun e↦hc (e ▸ my a)
    simp [nx,ny]

theorem perm_of_moments (x y:Fin N→ℂ) (obs:∀k<2*N,∑a,x a^k=∑a,y a^k) :
    ∃σ:Equiv.Perm (Fin N),∀a,x (σ a)=y a :=by
  classical
  let fibers (c:ℂ):{a // y a=c}≃{a // x a=c} :=
    Fintype.equivOfCardEq (fiber_count x y obs c).symm
  exact ⟨Equiv.ofFiberEquiv fibers,Equiv.ofFiberEquiv_map fibers⟩

theorem positions_from_curve (x y:Positions N)
    (obs:∀t:ℕ,∀k<2*N,∑a,polarRoot (curve t) (x a)^k=∑a,polarRoot (curve t) (y a)^k):
    ∃σ:Equiv.Perm (Fin N),∀a,x (σ a)=y a :=by
  classical
  let S:=univ.image x∪univ.image y
  obtain ⟨t,inj⟩:=pick_direction S
  obtain ⟨σ,e⟩:=perm_of_moments _ _ (obs t)
  exact ⟨σ,fun a↦inj (mem_union_left _ (mem_image_of_mem _ (mem_univ (σ a))))
    (mem_union_right _ (mem_image_of_mem _ (mem_univ a))) (e a)⟩

#print axioms positions_from_curve
end AdS5CFT4.Moduli.Multipoles.Tomography
