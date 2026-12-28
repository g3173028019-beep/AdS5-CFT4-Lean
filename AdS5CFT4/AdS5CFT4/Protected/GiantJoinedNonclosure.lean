import AdS5CFT4.Protected.GiantJoinedDiagonalRead
/-! Spectator eigenvalue witness of literal nonclosure at every
finite N≥3. The two original candidate ratios P/d and Q/d are
unchanged between two actual matrices; H(Q)/d is not. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantLoop
open MvPolynomial Finset
open AdS5CFT4.Perturbative
open scoped Classical
variable {N:ℕ}

def spectatorProbe(b c:Fin N)(u:ℂ)(i:Fin N):ℂ:=if i=b then 2 else if i=c then u else 1
lemma probe_nonzero(b c:Fin N)(u:ℂ)(h:u≠0):∀i,spectatorProbe b c u i≠0:=by
 intro i;unfold spectatorProbe;split_ifs <;>norm_num [h]
lemma probe_at_a(a b c:Fin N)(ab:a≠b)(ac:a≠c)(u:ℂ):spectatorProbe b c u a=1:=by
 simp [spectatorProbe,ab,ac]
lemma probe_at_b(b c:Fin N)(u:ℂ):spectatorProbe b c u b=2:=by simp [spectatorProbe]
lemma inverse_trace_change(b c:Fin N)(H:b≠c):
 diagInvSum (spectatorProbe b c 1)-diagInvSum (spectatorProbe b c 2)=(1/2:ℂ):=by
 unfold diagInvSum
 rw [←Finset.sum_sub_distrib,Finset.sum_eq_single c]
 · norm_num [spectatorProbe,H.symm]
 · intro i _ hi
   by_cases J:i=b <;>simp [spectatorProbe,J,hi]
 · simp

theorem actual_nonclosure_fin3plus(N:ℕ)(hN:3≤N):
 ¬∃α β:ℂ,oneLoop (joined N)=C α*pairState N+C β*joined N:=by
 rintro ⟨α,β,E⟩
 let a:Fin N:=⟨0,by omega⟩
 let b:Fin N:=⟨1,by omega⟩
 let c:Fin N:=⟨2,by omega⟩
 have ab:a≠b:=by intro H;have J:=congrArg Fin.val H;simp [a,b] at J
 have ac:a≠c:=by intro H;have J:=congrArg Fin.val H;simp [a,c] at J
 have bc:b≠c:=by intro H;have J:=congrArg Fin.val H;simp [b,c] at J
 have L(u:ℂ)(U:u≠0):
   ((N:ℂ)-5/2+3*diagInvSum (spectatorProbe b c u))=2*α+(5/2:ℂ)*β:=by
   let z:=spectatorProbe b c u
   have z0:∀i,z i≠0:=probe_nonzero b c u U
   have A:z a=1:=probe_at_a a b c ab ac u
   have B:z b=2:=probe_at_b b c u
   have F:=congrArg (diagonalEval z a b) E
   have HC(q:ℂ):diagonalEval z a b (C q)=q:=by simp [diagonalEval]
   simp only [map_add,map_mul,HC,actual_diag_joined_energy z a b ab z0 A B,
     diag_pair_state z a b ab,diag_joined_state z a b ab z0 A B] at F
   apply mul_left_cancel₀ (diagonal_det_nonzero z z0)
   linear_combination F
 have L1:=L 1 one_ne_zero
 have L2:=L 2 (by norm_num)
 have S:=inverse_trace_change b c bc
 have Z:(3/2:ℂ)=0:=by linear_combination L1-L2-3*S
 norm_num at Z

#print axioms actual_nonclosure_fin3plus
end AdS5CFT4.Protected.GiantLoop
