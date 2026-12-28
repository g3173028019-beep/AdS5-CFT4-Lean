import AdS5CFT4.Protected.TraceWordJoin

/-! The actual original finite-color matrix Laplacian sends
the entire homogeneous trace word span of degree J to the
entire span of degree J−2. The self-trace terms are genuine
cyclic cuts, the mixed terms are true neighboring trace joins.
The finite-rank trace identities are retained by working in
the original measured matrix polynomial space. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle
open MvPolynomial Finset Matrix
open AdS5CFT4.Protected.TraceSplit (P tr mat lap cut derivative_trace)
open scoped Classical
variable {N:ℕ}

lemma lap_trace_one(N:ℕ):lap (tr N 1)=0:=by
 have E(i j:Fin N):pderiv (i,j) (tr N 1)=if j=i then 1 else 0:=by
  simpa [pow_zero,Matrix.one_apply] using (derivative_trace (N:=N) i j 0)
 unfold lap
 simp_rw [E]
 have H(i j:Fin N):pderiv (j,i) (if j=i then (1:P N) else 0)=0:=by split_ifs <;>simp
 simp_rw [H,sum_const_zero]

lemma lap_one(N:ℕ):lap (1:P N)=0:=by simp [lap]

theorem lap_trace_mem(k:ℕ)(hk:0<k):lap (tr N k)∈wordSpan N (k-2):=by
 by_cases h:k=1
 · subst k;rw [lap_trace_one];exact Submodule.zero_mem _
 · obtain ⟨d,rfl⟩:∃d,k=d+2:=⟨k-2,by omega⟩
   rw [cut]
   simp only [Nat.add_sub_cancel,nsmul_eq_mul]
   rw [←show C (((d+2:ℕ):ℂ))=((d+2:ℕ):P N) by simp [map_ofNat],←smul_eq_C_mul]
   apply (wordSpan N d).smul_mem
   apply (wordSpan N d).sum_mem
   intro a ha
   have ha':a≤d:=by have H:=mem_range.mp ha;omega
   have E:=times_wordSpan_all a (d-a) (tr N (d-a)) (tr_mem_word_all N (d-a))
   rwa [show a+(d-a)=d by omega] at E

lemma word_sum_one(ks:List ℕ)(hp:∀k∈ks,0<k)(h:ks.sum=1):ks=[1]:=by
 cases ks with
 | nil=>simp at h
 | cons a ks=>
  have ha:=hp a (by simp)
  have hs:∀k∈ks,0<k:=fun k hk=>hp k (by simp [hk])
  simp only [List.sum_cons] at h
  have T:ks.sum=0:=by omega
  have A:a=1:=by omega
  rw [A,word_sum_zero_nil ks hs T]

lemma lap_word_small(ks:List ℕ)(hp:∀k∈ks,0<k)(h:ks.sum<2):lap (word N ks)=0:=by
 by_cases H:ks.sum=0
 · rw [word_sum_zero_nil ks hp H,show word N []=1 by rfl,lap_one]
 · have E:ks.sum=1:=by omega
   rw [word_sum_one ks hp E]
   change lap (tr N 1*1)=0
   rw [mul_one,lap_trace_one]

theorem lap_word_mem(ks:List ℕ)(hp:∀k∈ks,0<k):
 lap (word N ks)∈wordSpan N (ks.sum-2):=by
 induction ks with
 | nil=>
  rw [show word N []=1 by rfl,lap_one]
  exact Submodule.zero_mem _
 | cons a ks IH=>
  have ha:=hp a (by simp)
  have hs:∀k∈ks,0<k:=fun k hk=>hp k (by simp [hk])
  rw [word_cons,AdS5CFT4.Protected.OneBridge.lap_product]
  change lap (tr N a)*word N ks+2*traceGradient (tr N a) (word N ks)+tr N a*lap (word N ks)∈_
  apply (wordSpan N ((a::ks).sum-2)).add_mem
  · apply (wordSpan N ((a::ks).sum-2)).add_mem
    · by_cases h:a=1
      · subst a;rw [lap_trace_one,zero_mul];exact Submodule.zero_mem _
      · have E:=word_times_span ks hs (a-2) (lap (tr N a)) (lap_trace_mem a ha)
        rw [show ks.sum+(a-2)=(a::ks).sum-2 by simp;omega] at E
        simpa only [mul_comm] using E
    · have E:=gradient_trace_word (N:=N) a ha ks hs
      change traceGradient (tr N a) (word N ks)∈wordSpan N ((a::ks).sum-2) at E
      rw [←show C (2:ℂ)=(2:P N) by exact map_ofNat C 2,←smul_eq_C_mul]
      exact (wordSpan N ((a::ks).sum-2)).smul_mem _ E
  · by_cases h:ks.sum<2
    · rw [lap_word_small ks hs h,mul_zero];exact Submodule.zero_mem _
    · have E:=times_wordSpan ha _ (IH hs)
      rwa [show a+(ks.sum-2)=(a::ks).sum-2 by simp;omega] at E

def lapLin(N:ℕ):P N→ₗ[ℂ]P N where
 toFun:=lap
 map_add' F G:=by simp [lap,sum_add_distrib]
 map_smul' c F:=by simp [smul_eq_C_mul,AdS5CFT4.Protected.OneBridge.lap_scale]

theorem lap_span_mem{J:ℕ}(F:P N)(h:F∈wordSpan N J):
 lap F∈wordSpan N (J-2):=by
 have E:wordSpan N J≤(wordSpan N (J-2)).comap (lapLin N):=by
  apply Submodule.span_le.mpr
  rintro G ⟨ks,hp,hc,rfl⟩
  change lap (word N ks)∈wordSpan N (J-2)
  rw [←hc]
  exact lap_word_mem ks hp
 exact E h

theorem lap_hom_mem{J:ℕ}(F:GramHom N J):lap F.val∈GramHom N (J-2):=
 wordSpan_le_hom N (J-2) (lap_span_mem F.val (hom_le_wordSpan N J F.property))

#print axioms lap_word_mem
#print axioms lap_hom_mem
end AdS5CFT4.Protected.SingleParticle
