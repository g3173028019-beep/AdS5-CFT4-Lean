import AdS5CFT4.Protected.TraceWordJoin
import AdS5CFT4.Protected.SingleParticleExtremal

/-! Genuine crossed trace-gradient join is a symmetric biderivation.
 On the full positive-degree trace-word spaces it raises/lowers
 the exact combined charge by two. If both charges are at least
 two and either input is a multiparticle trace combination, its
 image is strictly in the outgoing multiparticle span. This is
 the actual ideal-like property needed by the one-line bridge;
 no assertion is made for higher mixed derivatives. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle
set_option maxHeartbeats 500000
open MvPolynomial Finset Matrix
open AdS5CFT4.Protected.TraceSplit (P tr)
open scoped Classical
variable {N:ℕ}

lemma gradient_symm(F G:P N):traceGradient F G=traceGradient G F:=by
 unfold traceGradient
 rw [sum_comm]
 apply sum_congr rfl;intro i hi;apply sum_congr rfl;intro j hj;ring

lemma gradient_product_left(F G H:P N):traceGradient (F*G) H=traceGradient F H*G+F*traceGradient G H:=by
 rw [gradient_symm (F*G) H,gradient_product_right,gradient_symm H F,gradient_symm H G]

lemma gradient_one_left(F:P N):traceGradient 1 F=0:=by rw [gradient_symm,gradient_one_right]

def gradientLinL(G:P N):P N→ₗ[ℂ]P N where
 toFun F:=traceGradient F G
 map_add' F H:=by
  simp only [traceGradient,map_add,add_mul,sum_add_distrib]
 map_smul' c F:=by
  simp only [traceGradient,smul_eq_C_mul,RingHom.id_apply,pderiv_C_mul,mul_sum]
  apply sum_congr rfl;intro i hi;apply sum_congr rfl;intro j hj;ring

def gradientLinR(F:P N):P N→ₗ[ℂ]P N where
 toFun G:=traceGradient F G
 map_add' G H:=by
  simp only [traceGradient,map_add,mul_add,sum_add_distrib]
 map_smul' c G:=by
  simp only [traceGradient,smul_eq_C_mul,RingHom.id_apply,pderiv_C_mul,mul_sum]
  apply sum_congr rfl;intro i hi;apply sum_congr rfl;intro j hj;ring

lemma gradient_two_words(ks ls:List ℕ)(hk:∀a∈ks,0<a)(hl:∀b∈ls,0<b)(hks:0<ks.sum)(hls:0<ls.sum):
 traceGradient (word N ks) (word N ls)∈wordSpan N (ks.sum+ls.sum-2):=by
 induction ks with
 | nil=>simp at hks
 | cons a ks IH=>
  have ha:=hk a (by simp)
  have htail:∀k∈ks,0<k:=fun k hm=>hk k (by simp [hm])
  rw [word_cons,gradient_product_left]
  apply (wordSpan N ((a::ks).sum+ls.sum-2)).add_mem
  · have E:=word_times_span (N:=N) ks htail (a+ls.sum-2) _ (gradient_trace_word (N:=N) a ha ls hl)
    rw [show ks.sum+(a+ls.sum-2)=(a::ks).sum+ls.sum-2 by simp;omega,mul_comm] at E
    exact E
  · by_cases H:ks.sum=0
    · rw [word_sum_zero_nil ks htail H,show word N []=1 by rfl,gradient_one_left,mul_zero]
      exact Submodule.zero_mem _
    · have E:=times_wordSpan ha _ (IH htail (by omega))
      rwa [show a+(ks.sum+ls.sum-2)=(a::ks).sum+ls.sum-2 by simp;omega] at E

theorem gradient_all_words{a b:ℕ}(ha:0<a)(hb:0<b)(F G:P N)(hf:F∈wordSpan N a)(hg:G∈wordSpan N b):
 traceGradient F G∈wordSpan N (a+b-2):=by
 have A:wordSpan N a≤(wordSpan N (a+b-2)).comap (gradientLinL G):=by
  apply Submodule.span_le.mpr
  rintro X ⟨ks,hks,hs,rfl⟩
  have B:wordSpan N b≤(wordSpan N (a+b-2)).comap (gradientLinR (word N ks)):=by
   apply Submodule.span_le.mpr
   rintro X ⟨ls,hls,hs',rfl⟩
   change traceGradient (word N ks) (word N ls)∈wordSpan N (a+b-2)
   rw [←hs,←hs']
   exact gradient_two_words ks ls hks hls (by omega) (by omega)
  have R:=B hg
  change traceGradient (word N ks) G∈wordSpan N (a+b-2) at R
  exact R
 exact A hf

lemma gradient_multi_generator{b:ℕ}(hb:2≤b)(ks:List ℕ)(hk:∀a∈ks,0<a)(hl:2≤ks.length)
 (G:P N)(hg:G∈wordSpan N b):traceGradient (word N ks) G∈multiSpan N (ks.sum+b-2):=by
 cases ks with
 | nil=>simp at hl
 | cons a ks=>
  have ha:=hk a (by simp)
  have htail:∀k∈ks,0<k:=fun k hm=>hk k (by simp [hm])
  have hs:0<ks.sum:=by
   cases ks with
   | nil=>simp at hl
   | cons k ls=>have H:=htail k (by simp);simp only [List.sum_cons];omega
  have M1:traceGradient (tr N a) G∈wordSpan N (a+b-2):=
   gradient_all_words ha (by omega) _ _ (tr_mem_word N a ha) hg
  have M2:traceGradient (word N ks) G∈wordSpan N (ks.sum+b-2):=
   gradient_all_words hs (by omega) _ _ (word_mem_wordSpan N ks htail) hg
  rw [word_cons,gradient_product_left]
  apply (multiSpan N ((a::ks).sum+b-2)).add_mem
  · have E:=pair_product_multi (show 0<a+b-2 by omega) hs
     (⟨traceGradient (tr N a) G,wordSpan_le_hom _ _ M1⟩:GramHom N (a+b-2))
     (⟨word N ks,word_mem_gram N ks.sum ks htail rfl⟩:GramHom N ks.sum)
    change traceGradient (tr N a) G*word N ks∈multiSpan N ((a+b-2)+ks.sum) at E
    rwa [show a+b-2+ks.sum=(a::ks).sum+b-2 by simp;omega] at E
  · have E:=times_multiSpan (N:=N) (k:=a) (d:=ks.sum+b-2) ha (by omega) _ M2
    rwa [show a+(ks.sum+b-2)=(a::ks).sum+b-2 by simp;omega] at E

theorem gradient_multi_left{a b:ℕ}(hb:2≤b)(F G:P N)(hf:F∈multiSpan N a)(hg:G∈wordSpan N b):
 traceGradient F G∈multiSpan N (a+b-2):=by
 have M:multiSpan N a≤(multiSpan N (a+b-2)).comap (gradientLinL G):=by
  apply Submodule.span_le.mpr
  rintro X ⟨ks,hk,hs,hl,rfl⟩
  change traceGradient (word N ks) G∈multiSpan N (a+b-2)
  rw [←hs]
  exact gradient_multi_generator hb ks hk hl G hg
 exact M hf

theorem gradient_multi_right{a b:ℕ}(ha:2≤a)(F G:P N)(hf:F∈wordSpan N a)(hg:G∈multiSpan N b):
 traceGradient F G∈multiSpan N (a+b-2):=by
 rw [gradient_symm,add_comm a b]
 exact gradient_multi_left ha _ _ hg hf

#print axioms gradient_all_words
#print axioms gradient_multi_left
#print axioms gradient_multi_right
end AdS5CFT4.Protected.SingleParticle
