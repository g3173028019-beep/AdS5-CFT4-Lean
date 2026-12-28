import AdS5CFT4.Moduli.D3FiniteMomentInverse
/-! Shifted moments recover nonzero finite atoms including multiplicity. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multipoles.Tomography
open Finset Polynomial
open scoped BigOperators Polynomial
variable {N:ℕ}
theorem weighted_polynomials (x y:Fin N→ℂ)
    (obs:∀k<2*N,∑a,x a^(k+2)=∑a,y a^(k+2)) {p:ℂ[X]} (hd:p.natDegree<2*N):
    ∑a,x a^2*p.eval (x a)=∑a,y a^2*p.eval (y a) :=by
  have E(z:Fin N→ℂ):(∑a,z a^2*p.eval (z a))=
    ∑k∈range (2*N),p.coeff k*(∑a,z a^(k+2)):=by
    simp_rw [eval_eq_sum_range' hd,mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl;intro k hk
    apply sum_congr rfl;intro j hj
    rw [pow_add];ring
  rw [E,E]
  apply sum_congr rfl;intro k hk
  rw [obs k (mem_range.mp hk)]
theorem shifted_fiber_count (x y:Fin N→ℂ) (hx:∀a,x a≠0)(hy:∀a,y a≠0)
    (obs:∀k<2*N,∑a,x a^(k+2)=∑a,y a^(k+2)) (c:ℂ) :
    Fintype.card {a // x a=c}=Fintype.card {a // y a=c} :=by
  classical
  have mx(a:Fin N):x a∈supS x y:=mem_union_left _ (mem_image_of_mem _ (mem_univ a))
  have my(a:Fin N):y a∈supS x y:=mem_union_right _ (mem_image_of_mem _ (mem_univ a))
  rw [Fintype.card_subtype,Fintype.card_subtype]
  by_cases hc:c∈supS x y
  · have c0:c≠0:=by
      intro e;subst c
      rcases mem_union.mp hc with h|h
      · obtain ⟨a,_,ha⟩:=mem_image.mp h;exact hx a ha
      · obtain ⟨a,_,ha⟩:=mem_image.mp h;exact hy a ha
    have h:=weighted_polynomials x y obs ((test_deg hc).trans_le (support_card x y))
    have X(a:Fin N):x a^2*(test (supS x y) c).eval (x a)=if x a=c then c^2*(test (supS x y) c).eval c else 0:=by
      rw [test_read (c:=c) (mx a)];split_ifs with e <;> simp [e]
    have Y(a:Fin N):y a^2*(test (supS x y) c).eval (y a)=if y a=c then c^2*(test (supS x y) c).eval c else 0:=by
      rw [test_read (c:=c) (my a)];split_ifs with e <;> simp [e]
    simp_rw [X,Y,←Finset.sum_filter] at h
    simp only [Finset.sum_const,nsmul_eq_mul] at h
    exact_mod_cast (mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ c0) (test_nonzero (supS x y) c)) h)
  · have nx(a:Fin N):x a≠c:=fun e↦hc (e ▸ mx a)
    have ny(a:Fin N):y a≠c:=fun e↦hc (e ▸ my a)
    simp [nx,ny]
theorem perm_of_shifted_moments (x y:Fin N→ℂ) (hx:∀a,x a≠0)(hy:∀a,y a≠0)
    (obs:∀k<2*N,∑a,x a^(k+2)=∑a,y a^(k+2)) :
    ∃σ:Equiv.Perm (Fin N),∀a,x (σ a)=y a :=by
  classical
  let F(c:ℂ):{a // y a=c}≃{a // x a=c}:= 
    Fintype.equivOfCardEq (shifted_fiber_count x y hx hy obs c).symm
  exact ⟨Equiv.ofFiberEquiv F,Equiv.ofFiberEquiv_map F⟩
#print axioms perm_of_shifted_moments
end AdS5CFT4.Moduli.Multipoles.Tomography
