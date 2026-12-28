import AdS5CFT4.Protected.SingleParticleMultiSpan

/-! Newton identities act inside the actual graded trace-product
span. This connects the previously proved symmetric polynomial
generator cutoff to the full multiparticle span on the measured
matrix Hilbert sector. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle
open MvPolynomial Finset
open AdS5CFT4.Protected.TraceSplit (P tr eval_tr)
open AdS4CFT3.M2ActualProtectedTracePolynomialEvaluation (Mat readMatrix)
open AdS4CFT3.M2ActualProtectedDiagonalTraceSpace (DiagPoly diagonalRestrict eval_diagonalRestrict)
open scoped Classical

def wordGenerators(N J:ℕ):Set (P N):={F | ∃ks:List ℕ,(∀k∈ks,0<k)∧ks.sum=J∧F=word N ks}
def wordSpan(N J:ℕ):Submodule ℂ (P N):=Submodule.span ℂ (wordGenerators N J)
def diagLin(N:ℕ):P N→ₗ[ℂ] DiagPoly N:=(diagonalRestrict (N:=N)).toLinearMap
def diagWordSpan(N J:ℕ):Submodule ℂ (DiagPoly N):=(wordSpan N J).map (diagLin N)
def diagMultiSpan(N J:ℕ):Submodule ℂ (DiagPoly N):=(multiSpan N J).map (diagLin N)

lemma wordSpan_le_hom(N J:ℕ):wordSpan N J≤GramHom N J:=by
 apply Submodule.span_le.mpr
 rintro F ⟨ks,hp,hc,rfl⟩
 exact word_mem_gram N J ks hp hc
lemma tr_mem_word(N k:ℕ)(hk:0<k):tr N k∈wordSpan N k:=by
 apply Submodule.subset_span
 exact ⟨[k],by simpa using hk,by simp,by simp [word]⟩
lemma word_zero_one(N:ℕ):(1:P N)∈wordSpan N 0:=by
 apply Submodule.subset_span
 exact ⟨[],by simp,by simp,rfl⟩

def timesTrace(N k:ℕ):P N→ₗ[ℂ] P N where
 toFun F:=tr N k*F
 map_add' F G:=mul_add _ _ _
 map_smul' c F:=by simp only [smul_eq_C_mul,RingHom.id_apply];ring

lemma times_wordSpan{N d k:ℕ}(hk:0<k)(F:P N)(h:F∈wordSpan N d):
 tr N k*F∈wordSpan N (k+d):=by
 have E:wordSpan N d≤(wordSpan N (k+d)).comap (timesTrace N k):=by
  apply Submodule.span_le.mpr
  rintro F ⟨ks,hp,hc,rfl⟩
  change tr N k*word N ks∈wordSpan N (k+d)
  rw [←word_cons]
  apply Submodule.subset_span
  refine ⟨k::ks,?_,by simp [hc],rfl⟩
  intro j hj;rcases List.mem_cons.mp hj with rfl|hj;exact hk;exact hp j hj
 exact E h

lemma times_multiSpan{N d k:ℕ}(hk:0<k)(hd:0<d)(F:P N)(h:F∈wordSpan N d):
 tr N k*F∈multiSpan N (k+d):=by
 have E:wordSpan N d≤(multiSpan N (k+d)).comap (timesTrace N k):=by
  apply Submodule.span_le.mpr
  rintro F ⟨ks,hp,hc,rfl⟩
  change tr N k*word N ks∈multiSpan N (k+d)
  rw [←word_cons]
  apply Submodule.subset_span
  refine ⟨k::ks,?_,by simp [hc],?_,rfl⟩
  · intro j hj;rcases List.mem_cons.mp hj with rfl|hj;exact hk;exact hp j hj
  · cases ks with
    | nil=>simp at hc;omega
    | cons j js=>simp
 exact E h

lemma restrict_tr(N k:ℕ):diagLin N (tr N k)=psum (Fin N) ℂ k:=by
 change diagonalRestrict (tr N k)=_
 apply MvPolynomial.funext
 intro v
 rw [eval_diagonalRestrict,eval_tr,Matrix.diagonal_pow,Matrix.trace_diagonal]
 simp [psum,Pi.pow_apply]

lemma psum_mem_diag(N k:ℕ)(hk:0<k):psum (Fin N) ℂ k∈diagWordSpan N k:=by
 refine ⟨tr N k,tr_mem_word N k hk,?_⟩
 exact restrict_tr N k

lemma diag_times_word{N d k:ℕ}(hk:0<k)(F:DiagPoly N)(h:F∈diagWordSpan N d):
 psum (Fin N) ℂ k*F∈diagWordSpan N (k+d):=by
 obtain ⟨p,hp,E⟩:=h
 refine ⟨tr N k*p,times_wordSpan hk p hp,?_⟩
 change diagonalRestrict p=F at E
 change diagonalRestrict (tr N k*p)=_
 rw [map_mul,show diagonalRestrict (tr N k)=psum (Fin N) ℂ k from restrict_tr N k,E]

lemma diag_times_multi{N d k:ℕ}(hk:0<k)(hd:0<d)(F:DiagPoly N)(h:F∈diagWordSpan N d):
 psum (Fin N) ℂ k*F∈diagMultiSpan N (k+d):=by
 obtain ⟨p,hp,E⟩:=h
 refine ⟨tr N k*p,times_multiSpan hk hd p hp,?_⟩
 change diagonalRestrict p=F at E
 change diagonalRestrict (tr N k*p)=_
 rw [map_mul,show diagonalRestrict (tr N k)=psum (Fin N) ℂ k from restrict_tr N k,E]

lemma cast_neg_one(N k:ℕ):(-1:DiagPoly N)^k=C ((-1:ℂ)^k):=by
 simp [map_pow]

lemma newton_term_word{N J:ℕ}(a:ℕ×ℕ)(ha:a∈antidiagonal J)
 (hpos:0<a.2)(he:esymm (Fin N) ℂ a.1∈diagWordSpan N a.1):
 (-1)^a.1*esymm (Fin N) ℂ a.1*psum (Fin N) ℂ a.2∈diagWordSpan N J:=by
 have E: a.2+a.1=J:=by have H:=mem_antidiagonal.mp ha;omega
 have H:=diag_times_word hpos _ he
 rw [E] at H
 have L:((-1:ℂ)^a.1) • (psum (Fin N) ℂ a.2*esymm (Fin N) ℂ a.1)=
  (-1)^a.1*esymm (Fin N) ℂ a.1*psum (Fin N) ℂ a.2:=by rw [smul_eq_C_mul,cast_neg_one];ring
 rw [←L];exact (diagWordSpan N J).smul_mem _ H

theorem elementary_in_wordSpan(N J:ℕ):esymm (Fin N) ℂ J∈diagWordSpan N J:=by
 induction J using Nat.strong_induction_on with
 | ind J IH=>
  by_cases hJ:J=0
  · subst J
    refine ⟨1,word_zero_one N,?_⟩
    change diagonalRestrict (1:P N)=_
    simp
  have P:0<J:=Nat.pos_of_ne_zero hJ
  let R:DiagPoly N:=∑a∈antidiagonal J with a.1∈Set.Ioo 0 J,
   (-1)^a.1*esymm (Fin N) ℂ a.1*psum (Fin N) ℂ a.2
  have H:R∈diagWordSpan N J:=by
   apply (diagWordSpan N J).sum_mem
   intro a ha
   have H1:=mem_filter.mp ha
   have H2:=mem_antidiagonal.mp H1.1
   have H3:0<a.1∧a.1<J:=H1.2
   exact newton_term_word a H1.1 (by omega) (IH a.1 H1.2.2)
  have E:=psum_eq_mul_esymm_sub_sum (Fin N) ℂ J P
  change psum (Fin N) ℂ J=(-1)^(J+1)*(J:DiagPoly N)*esymm (Fin N) ℂ J-R at E
  let c:ℂ:=(-1)^(J+1)*(J:ℂ)
  have hc:c≠0:=by unfold c;exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast hJ)
  have G:c • esymm (Fin N) ℂ J=psum (Fin N) ℂ J+R:=by
   rw [smul_eq_C_mul]
   have W:C c=(-1)^(J+1)*(J:DiagPoly N):=by simp [c]
   rw [W,E];ring
  have Y:= (diagWordSpan N J).add_mem (psum_mem_diag N J P) H
  rw [←G] at Y
  have Z:=(diagWordSpan N J).smul_mem c⁻¹ Y
  simpa only [smul_smul,inv_mul_cancel₀ hc,one_smul] using Z

#print axioms elementary_in_wordSpan
#print axioms times_multiSpan
end AdS5CFT4.Protected.SingleParticle
