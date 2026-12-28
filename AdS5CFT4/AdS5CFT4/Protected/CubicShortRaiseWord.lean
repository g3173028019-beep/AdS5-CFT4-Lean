import AdS5CFT4.Protected.CubicShortRaiseMeasure
import AdS5CFT4.Protected.TraceWordJoin
import AdS5CFT4.Protected.SingleParticleExtremal

/-! The genuine finite-color raising differential sends Tr Z^j to
 j Tr Z^{j+1}, preserves the trace algebra, and sends every actual
 multi-trace to multi-trace at the next degree. The latter does not
 assume an independent trace basis and includes rank identities. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open Matrix MvPolynomial Finset
open AdS5CFT4.Protected.TraceSplit (mat tr derivative_trace)
open AdS5CFT4.Protected.SingleParticle
open scoped Classical ComplexConjugate
variable {N:ℕ}

lemma raise_matrix_read(F:P N):rawRaise F=
 ∑i:Fin N,∑k:Fin N,(mat N^2) k i*pderiv (k,i) F:=by
 unfold rawRaise
 apply sum_congr rfl;intro i hi
 rw [sum_comm]
 apply sum_congr rfl;intro k hk
 rw [pow_two,Matrix.mul_apply,sum_mul]
 apply sum_congr rfl;intro j hj
 unfold mat;ring

def raiseLin(N:ℕ):P N→ₗ[ℂ]P N where
 toFun:=rawRaise
 map_add' F G:=by
  simp only [raise_matrix_read,map_add,mul_add,sum_add_distrib]
 map_smul' c F:=by
  simp only [raise_matrix_read,smul_eq_C_mul,RingHom.id_apply,pderiv_C_mul,mul_sum]
  apply sum_congr rfl;intro i hi;apply sum_congr rfl;intro k hk;ring

lemma raise_product(F G:P N):rawRaise (F*G)=rawRaise F*G+F*rawRaise G:=by
 simp only [raise_matrix_read,sum_mul,mul_sum,pderiv_mul,←sum_add_distrib]
 apply sum_congr rfl;intro i hi;apply sum_congr rfl;intro k hk;ring

lemma raise_one(N:ℕ):rawRaise (1:P N)=0:=by simp [raise_matrix_read]

theorem raise_trace(a:ℕ)(ha:0<a):rawRaise (tr N a)=C (a:ℂ)*tr N (a+1):=by
 obtain ⟨a,rfl⟩:∃k,a=k+1:=⟨a-1,by omega⟩
 rw [raise_matrix_read]
 simp_rw [derivative_trace,nsmul_eq_mul]
 have E(i k:Fin N):(mat N^2) k i*(((a+1:ℕ):P N)*(mat N^a) i k)=
  C (((a+1:ℕ):ℂ))*((mat N^a) i k*(mat N^2) k i):=by
   simp only [map_natCast];ring
 simp_rw [E,←mul_sum]
 have H:(∑i:Fin N,∑k:Fin N,(mat N^a) i k*(mat N^2) k i)=tr N (a+2):=by
  rw [tr,pow_add]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
 rw [H]

theorem raise_word_mem(ks:List ℕ)(hp:∀k∈ks,0<k):rawRaise (word N ks)∈wordSpan N (ks.sum+1):=by
 induction ks with
 | nil=>simpa [word,raise_one] using (wordSpan N 1).zero_mem
 | cons a ks IH=>
  have ha:=hp a (by simp)
  have hks:∀k∈ks,0<k:=fun k hk=>hp k (by simp [hk])
  rw [word_cons,raise_product,raise_trace a ha]
  apply (wordSpan N ((a::ks).sum+1)).add_mem
  · have M:=times_wordSpan (show 0<a+1 by omega) _ (word_mem_wordSpan N ks hks)
    rw [show a+1+ks.sum=(a::ks).sum+1 by simp;omega] at M
    rw [mul_assoc,←smul_eq_C_mul]
    exact (wordSpan N ((a::ks).sum+1)).smul_mem _ M
  · have M:=times_wordSpan ha _ (IH hks)
    rwa [show a+(ks.sum+1)=(a::ks).sum+1 by simp;omega] at M

theorem raise_wordSpan(p:ℕ)(F:P N)(h:F∈wordSpan N p):rawRaise F∈wordSpan N (p+1):=by
 have M:wordSpan N p≤(wordSpan N (p+1)).comap (raiseLin N):=by
  apply Submodule.span_le.mpr
  rintro G ⟨ks,hp,hc,rfl⟩
  change rawRaise (word N ks)∈wordSpan N (p+1)
  rw [←hc]
  exact raise_word_mem ks hp
 exact M h

theorem raise_multiWord(ks:List ℕ)(hp:∀k∈ks,0<k)(hl:2≤ks.length):
 rawRaise (word N ks)∈multiSpan N (ks.sum+1):=by
 cases ks with
 | nil=>simp at hl
 | cons a ks=>
  have ha:=hp a (by simp)
  have hks:∀k∈ks,0<k:=fun k hk=>hp k (by simp [hk])
  have hsum:0<ks.sum:=by
   cases ks with
   | nil=>simp at hl
   | cons b ls=>have K:=hks b (by simp);simp only [List.sum_cons];omega
  rw [word_cons,raise_product,raise_trace a ha]
  apply (multiSpan N ((a::ks).sum+1)).add_mem
  · have E:=times_multiSpan (N:=N) (k:=a+1) (d:=ks.sum) (by omega) hsum _ (word_mem_wordSpan N ks hks)
    rw [show a+1+ks.sum=(a::ks).sum+1 by simp;omega] at E
    rw [mul_assoc,←smul_eq_C_mul]
    exact (multiSpan N ((a::ks).sum+1)).smul_mem _ E
  · have E:=times_multiSpan (N:=N) (k:=a) (d:=ks.sum+1) ha (by omega) _ (raise_word_mem ks hks)
    rwa [show a+(ks.sum+1)=(a::ks).sum+1 by simp;omega] at E

theorem raise_multiSpan(p:ℕ)(F:P N)(h:F∈multiSpan N p):rawRaise F∈multiSpan N (p+1):=by
 have M:multiSpan N p≤(multiSpan N (p+1)).comap (raiseLin N):=by
  apply Submodule.span_le.mpr
  rintro G ⟨ks,hp,hc,hl,rfl⟩
  change rawRaise (word N ks)∈multiSpan N (p+1)
  rw [←hc]
  exact raise_multiWord ks hp hl
 exact M h

#print axioms raise_trace
#print axioms raise_wordSpan
#print axioms raise_multiSpan
end AdS5CFT4.Protected.OneBridge
