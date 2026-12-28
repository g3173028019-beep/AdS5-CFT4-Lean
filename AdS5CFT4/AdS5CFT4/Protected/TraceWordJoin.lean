import AdS5CFT4.Protected.TracelessSixMixedGram

/-! The original finite-color adjacency/joining differential acts on
actual matrix trace words. For positive trace powers a,b the crossed
coordinate gradient contracts to ab Tr(Z^{a+b−2}), including trace
zero when a=b=1. Acting on any literal product of traces preserves
the full positive-degree homogeneous trace word span. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle
open MvPolynomial Finset Matrix
open AdS5CFT4.Protected.TraceSplit (P tr mat derivative_trace)
open AdS5CFT4.Protected.GiantHHL.Color (zeroTrace)
open scoped Classical
variable {N:ℕ}

def traceGradient(F G:P N):P N:=∑i:Fin N,∑j:Fin N,pderiv (i,j) F*pderiv (j,i) G

lemma gradient_product_right(F G H:P N):traceGradient F (G*H)=traceGradient F G*H+G*traceGradient F H:=by
 unfold traceGradient
 have E(i j:Fin N):pderiv (i,j) F*pderiv (j,i) (G*H)=
  (pderiv (i,j) F*pderiv (j,i) G)*H+G*(pderiv (i,j) F*pderiv (j,i) H):=by rw [pderiv_mul];ring
 simp only [E,sum_add_distrib,←sum_mul,←mul_sum]

lemma gradient_one_right(F:P N):traceGradient F 1=0:=by simp [traceGradient]

theorem gradient_two_traces(a b:ℕ)(ha:0<a)(hb:0<b):
 traceGradient (tr N a) (tr N b)=C ((a:ℂ)*b)*tr N (a+b-2):=by
 obtain ⟨a,rfl⟩:∃k,a=k+1:=⟨a-1,by omega⟩
 obtain ⟨b,rfl⟩:∃k,b=k+1:=⟨b-1,by omega⟩
 unfold traceGradient
 simp_rw [derivative_trace,nsmul_eq_mul]
 have E(i j:Fin N):((a+1:ℕ):P N)*(mat N^a) j i*(((b+1:ℕ):P N)*(mat N^b) i j)=
  C (((a+1:ℕ):ℂ)*((b+1:ℕ):ℂ))*((mat N^a) j i*(mat N^b) i j):=by
   simp only [map_mul,map_natCast];ring
 simp only [E,←mul_sum]
 have H:(∑i:Fin N,∑j:Fin N,(mat N^a) j i*(mat N^b) i j)=tr N (a+b):=by
  rw [tr,pow_add]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  rw [sum_comm]
 rw [H]
 rw [show a+1+(b+1)-2=a+b by omega]

lemma tr_mem_word_all(N k:ℕ):tr N k∈wordSpan N k:=by
 by_cases h:k=0
 · subst k;rw [zero_trace,←mul_one (C (N:ℂ):P N),←smul_eq_C_mul]
   simpa using (wordSpan N 0).smul_mem (N:ℂ) (word_zero_one N)
 · exact tr_mem_word N k (Nat.pos_of_ne_zero h)

lemma times_wordSpan_all(k d:ℕ)(F:P N)(h:F∈wordSpan N d):
 tr N k*F∈wordSpan N (k+d):=by
 by_cases H:k=0
 · subst k;rw [zero_trace,←smul_eq_C_mul,zero_add]
   exact (wordSpan N d).smul_mem _ h
 · exact times_wordSpan (Nat.pos_of_ne_zero H) F h

lemma word_times_span(ks:List ℕ)(hp:∀k∈ks,0<k)(d:ℕ)(F:P N)(h:F∈wordSpan N d):
 word N ks*F∈wordSpan N (ks.sum+d):=by
 induction ks with
 | nil=>simpa [word] using h
 | cons k ks IH=>
  have hk:0<k:=hp k (by simp)
  have hs:∀l∈ks,0<l:=fun l hl=>hp l (by simp [hl])
  rw [word_cons,mul_assoc]
  have E:=times_wordSpan hk (word N ks*F) (IH hs)
  simpa [List.sum_cons,add_assoc] using E

theorem gradient_trace_word(a:ℕ)(ha:0<a)(ks:List ℕ)(hp:∀k∈ks,0<k):
 traceGradient (tr N a) (word N ks)∈wordSpan N (a+ks.sum-2):=by
 induction ks with
 | nil=>
  rw [show word N []=1 by rfl,gradient_one_right]
  exact Submodule.zero_mem _
 | cons b ks IH=>
  have hb:0<b:=hp b (by simp)
  have hs:∀k∈ks,0<k:=fun k hk=>hp k (by simp [hk])
  have W:=word_mem_wordSpan N ks hs
  rw [word_cons,gradient_product_right,gradient_two_traces a b ha hb]
  apply (wordSpan N (a+(b::ks).sum-2)).add_mem
  · have E:=times_wordSpan_all (a+b-2) ks.sum (word N ks) W
    rw [show a+b-2+ks.sum=a+(b::ks).sum-2 by simp;omega] at E
    rw [mul_assoc,←smul_eq_C_mul]
    exact (wordSpan N (a+(b::ks).sum-2)).smul_mem _ E
  · by_cases h:ks.sum=0
    · rw [word_sum_zero_nil ks hs h,show word N []=1 by rfl,gradient_one_right,mul_zero]
      exact Submodule.zero_mem _
    · have E:=times_wordSpan hb _ (IH hs)
      rwa [show b+(a+ks.sum-2)=a+(b::ks).sum-2 by simp;omega] at E

#print axioms gradient_two_traces
#print axioms gradient_trace_word
end AdS5CFT4.Protected.SingleParticle
