import AdS5CFT4.Protected.GiantMarkedWordTwo

/-! The two selected single-mark words have equal measured diagonal
norms, so their normalized overlap is the direct cross/diagonal
ratio. It is not a comparison of differently normalized operators
or a planar ansatz. The rank-one degeneracy is exact. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantCofactor

def overlap(n:ℕ):ℂ:=
 jointInner (word (N:=n+1) .openChain) (word .factorized)/
 jointInner (word (N:=n+1) .openChain) (word .openChain)

theorem exact_overlap(n:ℕ):overlap n=(2*((n+1:ℕ):ℂ))/(((n+1:ℕ):ℂ)^2+1):=by
 unfold overlap
 rw [two_word_gram,two_word_gram]
 simp only [reduceCtorEq,if_false,if_true]
 have N:((n+1:ℕ):ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
 have K:(n.factorial:ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
 have D:((n+1:ℕ):ℂ)^2+1≠0:=by
  have H:0<((n+1:ℕ):ℝ)^2+1:=by positivity
  exact_mod_cast H.ne'
 rw [show ((n+1:ℕ):ℂ)^3+(n+1:ℕ)=((n+1:ℕ):ℂ)*(((n+1:ℕ):ℂ)^2+1) by ring]
 field_simp [N,K,D] <;>ring

theorem rank_one:overlap 0=1:=by rw [exact_overlap];norm_num

theorem independent_for_rank_gt_one(n:ℕ)(h:0<n):(overlap n).re<1:=by
 rw [exact_overlap]
 have E:(2*((n+1:ℕ):ℂ))/(((n+1:ℕ):ℂ)^2+1)=(((2*((n+1:ℕ):ℝ))/(((n+1:ℕ):ℝ)^2+1):ℝ):ℂ):=by push_cast <;>rfl
 rw [E,Complex.ofReal_re]
 apply (div_lt_one (by positivity)).2
 have H:1<((n+1:ℕ):ℝ):=by exact_mod_cast (show 1<n+1 by omega)
 nlinarith [sq_pos_of_ne_zero (show ((n+1:ℕ):ℝ)-1≠0 by linarith)]

#print axioms exact_overlap
#print axioms independent_for_rank_gt_one
end AdS5CFT4.Protected.GiantCofactor
