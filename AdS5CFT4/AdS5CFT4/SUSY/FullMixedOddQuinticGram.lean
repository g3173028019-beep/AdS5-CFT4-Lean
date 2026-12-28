import AdS5CFT4.SUSY.FullMixedOddQuinticLoops
/-! The original all-rank graded Wick formula with its actual
signed 120 color routes gives the exact unit-entry norm of the
length-five single polarized gaugino trace. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.FullMixed
set_option backward.isDefEq.respectTransparency false

def quinticState(N:ℕ):Mix 0 1 N:=permTrace (fun _:Fin 5=>singleOddLabel) quinticCycle

lemma quintic_count_le(p:TracePerm 5):loopCount (wickLoop quinticCycle quinticCycle p)≤5:=by
  rw [actual_loop_minimum_count]
  unfold orbitMinCount
  simpa using Finset.card_le_univ (Finset.univ.filter (orbitLeast (wickLoop quinticCycle quinticCycle p)))

lemma quintic_power_split(p:TracePerm 5)(x:ℂ):
    (∑c:Fin 6,(if loopCount (wickLoop quinticCycle quinticCycle p)=c.val then (1:ℂ) else 0)*x^c.val)=
      x^(loopCount (wickLoop quinticCycle quinticCycle p)):=by
  let c:Fin 6:=⟨loopCount (wickLoop quinticCycle quinticCycle p),by have E:=quintic_count_le p; omega⟩
  rw [Finset.sum_eq_single c]
  · simp [c]
  · intro d _ h
    have E:loopCount (wickLoop quinticCycle quinticCycle p)≠d.val:=by
      intro H;apply h;apply Fin.ext;exact H.symm
    simp [E]
  · simp

theorem actual_quintic_signed_polynomial(x:ℂ):
    ∑p:TracePerm 5,((p.sign:ℤ):ℂ)*x^(loopCount (wickLoop quinticCycle quinticCycle p))=
      5*x*(x^2-1)*(x^2-4):=by
  calc
    _=∑p:TracePerm 5,∑c:Fin 6,(((p.sign:ℤ):ℂ)*
      (if loopCount (wickLoop quinticCycle quinticCycle p)=c.val then (1:ℂ) else 0))*x^c.val:=by
      apply Finset.sum_congr rfl;intro p _
      rw [←quintic_power_split p x,Finset.mul_sum]
      apply Finset.sum_congr rfl;intro c _
      ring
    _=∑c:Fin 6,(quinticCoeff c:ℂ)*x^c.val:=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl;intro c _
      rw [←Finset.sum_mul]
      congr 1
      rw [quinticCoeff_read,Int.cast_sum]
      apply Finset.sum_congr rfl;intro p _
      rw [Int.cast_mul]
      split_ifs <;>simp
    _=_:=by
      simp [actual_quintic_coeff,Fin.sum_univ_succ]
      ring

theorem actual_quintic_free_norm(N:ℕ):
    gram (quinticState N) (quinticState N)=5*(N:ℂ)*((N:ℂ)^2-1)*((N:ℂ)^2-4):=by
  unfold quinticState
  rw [actual_graded_trace_gram]
  simp only [actual_single_odd_route_sign,Function.comp_def,if_true]
  exact actual_quintic_signed_polynomial (N:ℂ)

theorem actual_quintic_nonzero{N:ℕ}(h:3≤N):quinticState N≠0:=by
  intro E
  have J:=actual_quintic_free_norm N
  rw [E,gram_zero_left] at J
  have P:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  have Q:2<(N:ℝ):=by exact_mod_cast (show 2<N by omega)
  have K:0<5*(N:ℝ)*((N:ℝ)^2-1)*((N:ℝ)^2-4):=
    mul_pos (mul_pos (by positivity) (by nlinarith)) (by nlinarith)
  have H:(5*(N:ℂ)*((N:ℂ)^2-1)*((N:ℂ)^2-4))≠0:=by exact_mod_cast K.ne'
  exact H J.symm

#print axioms actual_quintic_signed_polynomial
#print axioms actual_quintic_free_norm
#print axioms actual_quintic_nonzero
end AdS5CFT4.SUSY.FullMixed
