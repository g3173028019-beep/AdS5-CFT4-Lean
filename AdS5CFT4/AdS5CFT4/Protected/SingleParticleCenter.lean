import AdS5CFT4.Protected.SingleParticleNewtonSpan

/-! The true center of U(N) is one independent Bargmann oscillator.
For J≥2, the exact single-particle primary is its ground state:
the center annihilator vanishes, because its adjoint multiplication
by Tr Z sends EVERY positive-charge trace state into the already
orthogonal multiparticle subspace. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle
open MvPolynomial Finset
open AdS5CFT4.Protected.TraceSplit (P tr mat centerDeriv center_first)
open AdS5CFT4.Protected.TraceSector
open AdS5CFT4.Perturbative.BargmannTransport (actual_adjoint inner_sum_left inner_sum_right inner_conj)
open AdS4CFT3.M2ActualProtectedTracePolynomialFeatures (literalOperator)
open scoped Classical ComplexConjugate

lemma hom_le_wordSpan(N J:ℕ):GramHom N J≤wordSpan N J:=by
 intro F hF
 obtain ⟨a,E⟩:=hF
 rw [←E]
 change literalOperator (N:=N) a∈_
 unfold literalOperator
 apply (wordSpan N J).sum_mem
 intro s hs
 apply (wordSpan N J).smul_mem
 rw [←orbitList_product]
 apply Submodule.subset_span
 exact ⟨orbitList s,orbitList_pos s,orbitList_sum s,rfl⟩

lemma center_mul{N:ℕ}(F G:P N):centerDeriv (F*G)=centerDeriv F*G+F*centerDeriv G:=by
 unfold centerDeriv
 simp only [pderiv_mul,sum_add_distrib,sum_mul,mul_sum]

lemma center_C{N:ℕ}(c:ℂ):centerDeriv (C c:P N)=0:=by simp [centerDeriv]
lemma center_one{N:ℕ}:centerDeriv (1:P N)=0:=by rw [←map_one C];exact center_C 1

def centerLin(N:ℕ):P N→ₗ[ℂ] P N where
 toFun:=centerDeriv
 map_add' F G:=by simp [centerDeriv,sum_add_distrib]
 map_smul' c F:=by simp [centerDeriv,smul_eq_C_mul,pderiv_C_mul,mul_sum]

lemma word_mem_wordSpan(N:ℕ)(ks:List ℕ)(hp:∀k∈ks,0<k):word N ks∈wordSpan N ks.sum:=
 Submodule.subset_span ⟨ks,hp,rfl,rfl⟩

lemma word_sum_zero_nil(ks:List ℕ)(hp:∀k∈ks,0<k)(h0:ks.sum=0):ks=[]:=by
 cases ks with
 | nil=>rfl
 | cons k ks=>
  have h:=hp k (by simp)
  simp only [List.sum_cons] at h0
  omega

lemma center_trace_pos{N k:ℕ}(hk:0<k):
 centerDeriv (tr N k)=C (k:ℂ)*tr N (k-1):=by
 obtain ⟨k,rfl⟩:∃d,k=d+1:=⟨k-1,by omega⟩
 rw [center_first]
 simp only [Nat.add_sub_cancel, nsmul_eq_mul]
 simp

lemma zero_trace(N:ℕ):tr N 0=C (N:ℂ):=by simp [tr]

lemma center_word_mem(N:ℕ)(ks:List ℕ)(hp:∀k∈ks,0<k):
 centerDeriv (word N ks)∈wordSpan N (ks.sum-1):=by
 induction ks with
 | nil=>
  have E:word N []=1:=rfl
  rw [E,center_one]
  exact Submodule.zero_mem _
 | cons k ks IH=>
  have hk:=hp k (by simp)
  have hs:∀l∈ks,0<l:=fun l h=>hp l (by simp [h])
  have W:=word_mem_wordSpan N ks hs
  rw [word_cons,center_mul,center_trace_pos hk]
  apply (wordSpan N ((k::ks).sum-1)).add_mem
  · by_cases h:k=1
    · subst k
      simp only [Nat.cast_one,map_one,one_mul,Nat.reduceSub,zero_trace,List.sum_cons]
      rw [show 1+ks.sum-1=ks.sum by omega,←smul_eq_C_mul]
      exact (wordSpan N ks.sum).smul_mem _ W
    · have H:0<k-1:=by omega
      have E:=times_wordSpan H (word N ks) W
      have K:k-1+ks.sum=(k::ks).sum-1:=by simp;omega
      rw [K] at E
      rw [mul_assoc,←smul_eq_C_mul]
      exact (wordSpan N ((k::ks).sum-1)).smul_mem _ E
  · by_cases h:ks.sum=0
    · rw [word_sum_zero_nil ks hs h,show word N []=1 by rfl,center_one,mul_zero]
      exact Submodule.zero_mem _
    · have E:=times_wordSpan hk _ (IH hs)
      rwa [show k+(ks.sum-1)=(k::ks).sum-1 by simp;omega] at E

lemma center_hom_mem{N J:ℕ}(F:GramHom N J):centerDeriv F.val∈GramHom N (J-1):=by
 apply wordSpan_le_hom N (J-1)
 have E:wordSpan N J≤(wordSpan N (J-1)).comap (centerLin N):=by
  apply Submodule.span_le.mpr
  rintro G ⟨ks,hp,hc,rfl⟩
  change centerDeriv (word N ks)∈wordSpan N (J-1)
  rw [←hc]
  exact center_word_mem N ks hp
 exact E (hom_le_wordSpan N J F.property)

lemma center_adjoint_actual{N:ℕ}(F G:P N):
 Gaussian.inner (tr N 1*F) G=Gaussian.inner F (centerDeriv G):=by
 have E:tr N 1=∑i:Fin N,X (i,i):=by simp [tr,mat,Matrix.trace,Matrix.diag_apply]
 rw [E,sum_mul,inner_sum_left,centerDeriv,inner_sum_right]
 apply sum_congr rfl
 intro i hi
 exact actual_adjoint _ _ _

theorem single_particle_center_ground{N J:ℕ}(hN:J≤N)(hJ:2≤J):
 centerDeriv (particle N J)=0:=by
 let F:=centerDeriv (particle N J)
 have L:F∈GramHom N (J-1):=center_hom_mem (inverseGramVector N J)
 have M:tr N 1*F∈multiSpan N J:=by
  have E:=times_multiSpan (N:=N) (d:=J-1) (k:=1) (by norm_num) (by omega) _ (hom_le_wordSpan _ _ L)
  have T:1+(J-1)=J:=by omega
  rwa [T] at E
 have Z:Gaussian.inner (particle N J) (tr N 1*F)=0:=by
  have H:=exact_reproduces ⟨tr N 1*F,multiSpan_le_hom N J M⟩
  change Gaussian.inner (particle N J) (tr N 1*F)=value N J (tr N 1*F) at H
  have W:=multiSpan_le_kernel hN M
  change valueLin N J (tr N 1*F)=0 at W
  rw [valueLin_read] at W
  exact H.trans W
 have E:Gaussian.inner F F=0:=by
  rw [←center_adjoint_actual,←inner_conj,Z,map_zero]
 exact (Gaussian.inner_self_zero_iff _).mp E

theorem projected_center_ground{N J:ℕ}(hN:J≤N)(hJ:2≤J):
 centerDeriv (projectedSingle N J)=0:=by
 rw [projectedSingle,center_mul,center_C,single_particle_center_ground hN hJ,zero_mul,mul_zero,add_zero]

#print axioms center_hom_mem
#print axioms single_particle_center_ground
#print axioms projected_center_ground
end AdS5CFT4.Protected.SingleParticle
