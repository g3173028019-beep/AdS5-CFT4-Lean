import AdS5CFT4.Localization.RankJumpMPWeyl
/-! The actual one-coordinate second moment follows from the
two independent neighboring monic orbitals. There is no
large-rank saddle substitution in the finite-color Gram. -/
noncomputable section
open Finset Polynomial MeasureTheory
namespace AdS5CFT4.Localization.RankJumpMP

def normalizedSecond(odd:Bool)(m n:ℕ):ℝ:=
    measured odd m (P (exponent odd m) n*P (exponent odd m) n*X^2)/norm odd m n

theorem orbital_second(odd:Bool)(m n:ℕ):
    normalizedSecond odd m n=beta (exponent odd m) n+beta (exponent odd m) (n+1):=by
  unfold normalizedSecond
  let d:=exponent odd m
  change measured odd m (P d n*P d n*X^2)/norm odd m n=_
  have E:P d n*P d n*X^2=(X*P d n)*(X*P d n):=by ring
  rw [E]
  cases n with
  | zero=>
    rw [show X*P d 0=P d 1 by simp [P]]
    rw [gram_norm,norm_step]
    rw [mul_div_cancel_right₀ _ (norm_pos odd m 0).ne']
    simp [beta]
  | succ n=>
    have F:(X*P d (n+1))*(X*P d (n+1))=
      P d (n+2)*P d (n+2)+
      C (2*beta d (n+1))*(P d (n+2)*P d n)+
      C ((beta d (n+1))^2)*(P d n*P d n):=by
      rw [recurrence_mul]
      simp only [map_mul,map_pow, map_ofNat]
      ring
    rw [F,measured_add,measured_add,measured_scale,measured_scale]
    change (measured odd m (P (exponent odd m) (n+2)*P (exponent odd m) (n+2))+
      (2*beta (exponent odd m) (n+1))*measured odd m (P (exponent odd m) (n+2)*P (exponent odd m) n)+
      (beta (exponent odd m) (n+1))^2*measured odd m (P (exponent odd m) n*P (exponent odd m) n))/
        norm odd m (n+1)=_
    rw [gram_norm,gram_norm,gram_zero odd m (n+2) n (by omega),mul_zero,add_zero,norm_step]
    have H:norm odd m (n+1)=beta (exponent odd m) (n+1)*norm odd m n:=norm_step odd m n
    rw [show (beta (exponent odd m) (n+1))^2*norm odd m n=
      beta (exponent odd m) (n+1)*norm odd m (n+1) by rw [H];ring]
    field_simp [(norm_pos odd m (n+1)).ne']
    ring

private theorem diff_away{N:ℕ}(p q:Equiv.Perm (Fin N))(D:p ≠ q)(j:Fin N):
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

def marked{N:ℕ}(j:Fin N)(i:Fin N):ℝ[X]:=if i=j then X^2 else 1

theorem marked_offdiag{N:ℕ}(odd:Bool)(m:ℕ)(p q:Equiv.Perm (Fin N))(D:p ≠ q)(j:Fin N):
    (∏i,measured odd m (P (exponent odd m) (p i)*P (exponent odd m) (q i)*marked j i))=0:=by
  obtain ⟨i,J,I⟩:=diff_away p q D j
  apply prod_eq_zero (mem_univ i)
  simp [marked,J,gram_zero odd m _ _ (Fin.val_ne_of_ne I)]

theorem marked_diag{N:ℕ}(odd:Bool)(m:ℕ)(p:Equiv.Perm (Fin N))(j:Fin N):
    (∏i,measured odd m (P (exponent odd m) (p i)*P (exponent odd m) (p i)*marked j i))=
      normalizedSecond odd m (p j)*normProduct N odd m:=by
  have E:(∏i,norm odd m (p i))=normProduct N odd m:=Equiv.prod_comp p (fun i:Fin N=>norm odd m i)
  rw [←E,←mul_prod_erase univ (fun i=>norm odd m (p i)) (mem_univ j),
    ←mul_prod_erase univ (fun i=>measured odd m (P (exponent odd m) (p i)*P (exponent odd m) (p i)*marked j i)) (mem_univ j)]
  have F:(∏i∈univ.erase j,measured odd m (P (exponent odd m) (p i)*P (exponent odd m) (p i)*marked j i))=
      ∏i∈univ.erase j,norm odd m (p i):=by
    apply prod_congr rfl
    intro i I
    simp [marked,ne_of_mem_erase I,gram_norm]
  rw [F,←mul_assoc,normalizedSecond,div_mul_cancel₀ _ (norm_pos odd m (p j)).ne']
  simp [marked]

theorem source_marked{N:ℕ}(odd:Bool)(m:ℕ)(j:Fin N):
    source N odd m (marked j)=∑p:Equiv.Perm (Fin N),normalizedSecond odd m (p j)*normProduct N odd m:=by
  rw [actual_source]
  apply sum_congr rfl
  intro p _
  rw [sum_eq_single p]
  · rw [eps_self,one_mul,marked_diag]
  · intro q _ Q
    rw [marked_offdiag odd m p q Q.symm j,mul_zero]
  · simp

theorem sum_second(N:ℕ)(d:ℕ):
    (∑i∈range N,(beta d i+beta d (i+1)))=
      (N:ℝ)*(2*(N:ℝ)^2+3*((d:ℝ)-1)*N+1)/12:=by
  induction N with
  | zero=>simp
  | succ N IH=>
    rw [sum_range_succ,IH,beta,beta]
    push_cast
    ring

theorem measured_trace(N:ℕ)(odd:Bool)(m:ℕ):
    (∑j:Fin N,source N odd m (marked j))/(source N odd m fun _=>1)=
      (N:ℝ)*(2*(N:ℝ)^2+3*((exponent odd m:ℝ)-1)*N+1)/12:=by
  simp_rw [source_marked]
  rw [sum_comm,partition_exact]
  have E(p:Equiv.Perm (Fin N)):
      (∑j:Fin N,normalizedSecond odd m (p j)*normProduct N odd m)=
      (∑j:Fin N,normalizedSecond odd m j)*normProduct N odd m:=by
    rw [←sum_mul,Equiv.sum_comp p (fun j:Fin N=>normalizedSecond odd m j)]
  simp only [E,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
  have H:(N.factorial:ℝ) ≠ 0:=by exact_mod_cast Nat.factorial_ne_zero N
  have Z: normProduct N odd m ≠ 0:=(normProduct_pos N odd m).ne'
  rw [show (N.factorial:ℝ)*((∑j:Fin N,normalizedSecond odd m j)*normProduct N odd m)=
      (∑j:Fin N,normalizedSecond odd m j)*((N.factorial:ℝ)*normProduct N odd m) by ring,
      mul_div_cancel_right₀ _ (mul_ne_zero H Z)]
  simp_rw [orbital_second]
  rw [Fin.sum_univ_eq_sum_range (fun j:ℕ=>beta (exponent odd m) j+beta (exponent odd m) (j+1)),sum_second]

#print axioms orbital_second
#print axioms measured_trace
end AdS5CFT4.Localization.RankJumpMP
