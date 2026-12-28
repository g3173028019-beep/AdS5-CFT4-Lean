import AdS5CFT4.Localization.RankJumpMPWeyl
/-! All actual fixed-degree monomial traces of the original finite-rank
MP Weyl density are genuine one-orbital moments: rank arbitrary and
degree arbitrary, not a chosen finite subset. -/
noncomputable section
open Finset Polynomial MeasureTheory
namespace AdS5CFT4.Localization.RankJumpMP
private theorem marked_diff_away{N:ℕ}(p q:Equiv.Perm (Fin N))(D:p ≠ q)(j:Fin N):
    ∃i,i ≠ j∧p i ≠ q i:=by
  by_contra! H
  apply D
  apply Equiv.ext;intro i
  by_cases I:i=j
  · subst i
    by_contra HN
    let k:=p.symm (q j)
    have HK:k ≠ j:=by
      intro E;exact HN (by rw [←E];exact (p.apply_symm_apply _).trans (congrArg q E).symm)
    have E:q k=q j:=by rw [←H k HK];exact p.apply_symm_apply _
    exact HK (q.injective E)
  · exact H i I

def powerMark{N:ℕ}(r:ℕ)(j:Fin N)(i:Fin N):ℝ[X]:=if i=j then X^r else 1

def orbitalPower(odd:Bool)(m n r:ℕ):ℝ:=
    measured odd m (P (exponent odd m) n*P (exponent odd m) n*X^r)/norm odd m n

theorem power_offdiag{N:ℕ}(odd:Bool)(m r:ℕ)(p q:Equiv.Perm (Fin N))(D:p ≠ q)(j:Fin N):
    (∏i,measured odd m (P (exponent odd m) (p i)*P (exponent odd m) (q i)*powerMark r j i))=0:=by
  obtain ⟨i,J,I⟩:=marked_diff_away p q D j
  apply prod_eq_zero (mem_univ i)
  simp [powerMark,J,gram_zero odd m _ _ (Fin.val_ne_of_ne I)]

theorem power_diag{N:ℕ}(odd:Bool)(m r:ℕ)(p:Equiv.Perm (Fin N))(j:Fin N):
    (∏i,measured odd m (P (exponent odd m) (p i)*P (exponent odd m) (p i)*powerMark r j i))=
      orbitalPower odd m (p j) r*normProduct N odd m:=by
  have E:(∏i,norm odd m (p i))=normProduct N odd m:=Equiv.prod_comp p (fun i:Fin N=>norm odd m i)
  rw [←E,←mul_prod_erase univ (fun i=>norm odd m (p i)) (mem_univ j),
    ←mul_prod_erase univ (fun i=>measured odd m (P (exponent odd m) (p i)*P (exponent odd m) (p i)*powerMark r j i)) (mem_univ j)]
  have F:(∏i∈univ.erase j,measured odd m (P (exponent odd m) (p i)*P (exponent odd m) (p i)*powerMark r j i))=
      ∏i∈univ.erase j,norm odd m (p i):=by
    apply prod_congr rfl
    intro i I
    simp [powerMark,ne_of_mem_erase I,gram_norm]
  rw [F,←mul_assoc,orbitalPower,div_mul_cancel₀ _ (norm_pos odd m (p j)).ne']
  simp [powerMark]

theorem source_power{N:ℕ}(odd:Bool)(m r:ℕ)(j:Fin N):
    source N odd m (powerMark r j)=∑p:Equiv.Perm (Fin N),orbitalPower odd m (p j) r*normProduct N odd m:=by
  rw [actual_source]
  apply sum_congr rfl
  intro p _
  rw [sum_eq_single p]
  · rw [eps_self,one_mul,power_diag]
  · intro q _ Q
    rw [power_offdiag odd m r p q Q.symm j,mul_zero]
  · simp

theorem measured_power(N:ℕ)(odd:Bool)(m r:ℕ):
    (∑j:Fin N,source N odd m (powerMark r j))/(source N odd m fun _=>1)=
      ∑j:Fin N,orbitalPower odd m j r:=by
  simp_rw [source_power]
  rw [sum_comm,partition_exact]
  have E(p:Equiv.Perm (Fin N)):
      (∑j:Fin N,orbitalPower odd m (p j) r*normProduct N odd m)=
      (∑j:Fin N,orbitalPower odd m j r)*normProduct N odd m:=by
    rw [←sum_mul,Equiv.sum_comp p (fun j:Fin N=>orbitalPower odd m j r)]
  simp only [E,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  have H:(N.factorial:ℝ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero N
  have Z: normProduct N odd m ≠ 0:=(normProduct_pos N odd m).ne'
  rw [show (N.factorial:ℝ)*((∑j:Fin N,orbitalPower odd m j r)*normProduct N odd m)=
      (∑j:Fin N,orbitalPower odd m j r)*((N.factorial:ℝ)*normProduct N odd m) by ring,
      mul_div_cancel_right₀ _ (mul_ne_zero H Z)]

#print axioms measured_power
end AdS5CFT4.Localization.RankJumpMP
