import AdS5CFT4.SUSY.HooftLineAngularSource
/-! Actual allowed regular polynomial mode labels at fixed magnetic
charge and angular shell. The north integer m has a unique Jacobi
degree n' for the chosen j. All 2j+1 labels are recovered explicitly;
this counts actual regular separated modes, not a postulated spin
character or a proof of all global self-adjoint extensions. -/
noncomputable section
namespace AdS5CFT4.SUSY.HooftLine
lemma abs_cast_pos(m:ℤ)(h:0≤m):(a m:ℤ)=m:=Int.natAbs_of_nonneg h
lemma abs_cast_neg(m:ℤ)(h:m≤0):(a m:ℤ)= -m:=by
 have E:=Int.natAbs_of_nonneg (neg_nonneg.mpr h)
 simpa [a,Int.natAbs_neg] using E
lemma b_cast_pos(p m:ℤ)(h:p≤m):(b p m:ℤ)=m-p:=Int.natAbs_of_nonneg (sub_nonneg.mpr h)
lemma b_cast_neg(p m:ℤ)(h:m≤p):(b p m:ℤ)=p-m:=by
 have E:=abs_cast_neg (m-p) (sub_nonpos.mpr h)
 simpa [a,b,neg_sub] using E
theorem integer_labels(p n:ℕ)(m:ℤ):
 (∃k:ℕ,(a m:ℤ)+(b (p:ℤ) m:ℤ)+2*(k:ℤ)=(p:ℤ)+2*(n:ℤ))↔
 -(n:ℤ)≤m∧m≤(p:ℤ)+n:=by
 by_cases hm:m<0
 · have A:=abs_cast_neg m hm.le
   have B:=b_cast_neg (p:ℤ) m (by omega)
   rw [A,B]
   constructor
   · rintro ⟨k,h⟩;omega
   · intro h
     exact ⟨n-a m,by omega⟩
 · by_cases hp:m≤p
   · have A:=abs_cast_pos m (by omega)
     have B:=b_cast_neg (p:ℤ) m hp
     rw [A,B]
     constructor
     · rintro ⟨k,h⟩;omega
     · intro h;exact ⟨n,by omega⟩
   · have A:=abs_cast_pos m (by omega)
     have B:=b_cast_pos (p:ℤ) m (by omega)
     rw [A,B]
     constructor
     · rintro ⟨k,h⟩;omega
     · intro h;exact ⟨n-b (p:ℤ) m,by omega⟩
theorem actual_shell_labels(p n:ℕ)(m:ℤ):
 (∃k:ℕ,j (p:ℤ) m k=(p:ℝ)/2+n)↔
 -(n:ℤ)≤m∧m≤(p:ℤ)+n:=by
 rw [←integer_labels p n m]
 constructor
 · rintro ⟨k,h⟩
   unfold j shell at h
   have E:(a m:ℝ)+(b (p:ℤ) m:ℝ)+2*(k:ℝ)=(p:ℝ)+2*(n:ℝ):=by linarith
   exact ⟨k,by exact_mod_cast E⟩
 · rintro ⟨k,h⟩
   have E:(a m:ℝ)+(b (p:ℤ) m:ℝ)+2*(k:ℝ)=(p:ℝ)+2*(n:ℝ):=by exact_mod_cast h
   exact ⟨k,by unfold j shell;linarith⟩
theorem unique_degree(p m:ℤ)(k l:ℕ)(H:j p m k=j p m l):k=l:=by
 unfold j shell at H
 exact_mod_cast (show (k:ℝ)=(l:ℝ) by linarith)
def labelRange(p n:ℕ):Type:={m:ℤ// -(n:ℤ)≤m∧m≤(p:ℤ)+n}
def labelCount(p n:ℕ):Fin (p+2*n+1)≃labelRange p n where
 toFun k:=⟨(k.val:ℤ)-(n:ℤ),by have H:=k.isLt;omega⟩
 invFun m:=⟨(m.val+n).toNat,by have H:=m.property;omega⟩
 left_inv k:=by
  apply Fin.ext
  change ((k.val:ℤ)-(n:ℤ)+(n:ℤ)).toNat=k.val
  omega
 right_inv m:=by
  apply Subtype.ext
  change ((m.val+(n:ℤ)).toNat:ℤ)-(n:ℤ)=m.val
  have H:=m.property;omega
theorem charge_reversal(p m:ℤ)(n:ℕ):j (-p) (-m) n=j p m n:=by
 unfold j shell a b
 rw [Int.natAbs_neg,show -m- -p= -(m-p) by omega,Int.natAbs_neg]
theorem actual_mode_patch(p m:ℤ)(n:ℕ)(u φ:ℝ):
 fullMode p m n u φ=phase p φ*((azimuthMode p m n u:ℂ)*phase (m-p) φ):=by
 unfold fullMode
 rw [patch_transition p m φ];ring
#print axioms actual_shell_labels
#print axioms labelCount
#print axioms charge_reversal
#print axioms actual_mode_patch
end AdS5CFT4.SUSY.HooftLine
