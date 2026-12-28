import AdS5CFT4.Perturbative.QSCHahnSymmetry
/-! # Actual regular rational Bethe equations at arbitrary spin
The endpoint normalization excludes x=0,1 roots; two roots separated
by one would propagate through the literal difference equation to an
infinite arithmetic ray, contradicting the true nonzero polynomial.
This proves the required denominator regularity without assuming
all roots real or simple, or Bethe completeness. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Complex Polynomial

theorem root_endpoint(S:ℕ){x:ℂ}(H:f S x=0):x≠0∧x≠1:=by
  constructor
  · intro E;rw [E,f_zero] at H;norm_num at H
  · intro E;rw [E,f_one] at H;exact (pow_ne_zero S (by norm_num:(-1:ℂ)≠0)) H

theorem lower_root(S:ℕ){x:ℂ}(H:f S x=0)(J:f S (x+1)=0):f S (x-1)=0:=by
  have E:=eigen S x
  rw [D,H,J,sub_zero,mul_zero,zero_add] at E
  simp only [sub_zero,mul_zero] at E
  exact (mul_eq_zero.mp E).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr (root_endpoint S H).2))

theorem not_neighbor(S:ℕ){x:ℂ}(H:f S x=0):f S (x+1)≠0:=by
  intro J
  have chain:∀n:ℕ,f S (x-(n:ℂ))=0∧f S (x-(n:ℂ)+1)=0:=by
    intro n
    induction n with
    | zero=>simpa using And.intro H J
    | succ n ih=>
      have E:=lower_root S ih.1 ih.2
      push_cast
      rw [show x-((n:ℂ)+1)=x-(n:ℂ)-1 by ring,
        show x-(n:ℂ)-1+1=x-(n:ℂ) by ring]
      exact ⟨E,ih.1⟩
  apply f_nonzero S
  apply Polynomial.eq_zero_of_infinite_isRoot
  have inj:Function.Injective (fun n:ℕ=>x-(n:ℂ)):=by
    intro j k E
    have X:(j:ℂ)=k:=by linear_combination -E
    exact_mod_cast X
  apply (Set.infinite_range_of_injective inj).mono
  rintro y ⟨n,rfl⟩
  change (fPoly S).eval (x-(n:ℂ))=0
  rw [f_eval]
  exact (chain n).1

theorem Bethe(S:ℕ){u:ℂ}(H:q S u=0):
    ((u+I/2)/(u-I/2))^2= -q S (u-I)/q S (u+I):=by
  have M:u-I/2≠0:=by intro E;rw [sub_eq_zero.mp E,q_plus] at H;exact (pow_ne_zero S (by norm_num:(-1:ℂ)≠0)) H
  have P:q S (u+I)≠0:=by
    unfold q at H ⊢
    rw [rapidity_plus]
    exact not_neighbor S H
  have E:=actual_baxter S u
  rw [H,mul_zero] at E
  rw [div_pow]
  apply (div_eq_div_iff (pow_ne_zero 2 M) P).2
  linear_combination E

end AdS5CFT4.Perturbative.QSC.Hahn
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.Bethe
