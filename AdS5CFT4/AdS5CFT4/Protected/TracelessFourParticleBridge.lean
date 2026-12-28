import AdS5CFT4.Protected.TracelessFourSPO
import AdS5CFT4.Protected.SingleParticleMultiSpan
import AdS5CFT4.Protected.SingleParticleCenterShift

/-! The selected degree-four centered Gram-Schmidt trace is
exactly the existing whole homogeneous trace-sector single-particle
projection for N≥4. At degree four every positive multipartition
without a degree-one trace must be 2+2. Orthogonality to all other
literal products follows from actual center projection. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial
open AdS5CFT4.Protected.TraceSplit (tr)
open AdS5CFT4.Protected.SingleParticle (word word_cons multiSpan multiGenerators projectedSingle projection_residual_in_multi projection_orthogonal_span)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarR)
open scoped Classical ComplexConjugate

lemma trace1_centered{N:ℕ}(hN:0<N):tTrace N 1=0:=by
 apply MvPolynomial.funext;intro z
 rw [eval_tTrace,pow_one,tracelessPart_trace hN.ne',map_zero]

lemma projected_spo4{N:ℕ}(hN:0<N):Traceless.project N (spo4 N)=spo4 N:=by
 unfold spo4 double2 tTrace
 simp only [map_sub,map_mul,centered_idempotent hN]
 rw [show Traceless.project N (C (spoCoefficient N))=C (spoCoefficient N) by simp [Traceless.project]]
lemma projected_word_has_one{N:ℕ}(hN:0<N)(ks:List ℕ)(h:1∈ks):Traceless.project N (word N ks)=0:=by
 induction ks with
 | nil=>simp at h
 | cons a ks ih=>
  rw [word_cons,map_mul]
  rcases List.mem_cons.mp h with h|h
  · subst a;change tTrace N 1*_=0;rw [trace1_centered hN,zero_mul]
  · rw [ih h,mul_zero]
lemma partition_four(ks:List ℕ)(hp:∀k∈ks,0<k)(hs:ks.sum=4)(hl:2≤ks.length)(h1:1∉ks):ks=[2,2]:=by
 cases ks with
 | nil=>simp at hl
 | cons a ks=>
  cases ks with
  | nil=>simp at hl
  | cons b ks=>
   have A:2≤a:=by
    have h:=hp a (by simp)
    have h':a≠1:=by intro E;exact h1 (by simp [E])
    omega
   have B:2≤b:=by
    have h:=hp b (by simp)
    have h':b≠1:=by intro E;exact h1 (by simp [E])
    omega
   simp only [List.sum_cons] at hs
   have E:a=2∧b=2∧ks.sum=0:=by omega
   obtain ⟨rfl,rfl,h0⟩:=E
   cases ks with
   | nil=>rfl
   | cons c cs=>
    have hc:=hp c (by simp)
    simp only [List.sum_cons] at h0
    omega

theorem spo_all_multiparts{N:ℕ}(hN:0<N)(ks:List ℕ)(hp:∀k∈ks,0<k)(hs:ks.sum=4)(hl:2≤ks.length):
 Gaussian.inner (spo4 N) (word N ks)=0:=by
 calc _=Gaussian.inner (Traceless.project N (spo4 N)) (word N ks):=by rw [projected_spo4 hN]
      _=Gaussian.inner (spo4 N) (Traceless.project N (word N ks)):=centered_self_adjoint _ _ _
      _=_:=by
       by_cases h:1∈ks
       · rw [projected_word_has_one hN ks h];simp [Gaussian.inner_coeff]
       · rw [partition_four ks hp hs hl h]
         change Gaussian.inner (spo4 N) (Traceless.project N (tr N 2*(tr N 2*1)))=_
         rw [mul_one,map_mul]
         exact orthogonal_double hN

theorem spo_orth_span{N:ℕ}(hN:0<N)(F:P N)(h:F∈multiSpan N 4):Gaussian.inner (spo4 N) F=0:=by
 let G:P N→ₗ[ℂ] ℂ:={
   toFun:=fun F=>Gaussian.inner (spo4 N) F
   map_add' F H:=Perturbative.BargmannTransport.inner_add_right _ _ _
   map_smul' c F:=by simpa [smul_eq_C_mul] using inner_scalarR c (spo4 N) F }
 have E:multiSpan N 4≤LinearMap.ker G:=by
  apply Submodule.span_le.mpr
  rintro F ⟨ks,hp,hs,hl,rfl⟩
  change Gaussian.inner (spo4 N) (word N ks)=0
  exact spo_all_multiparts hN ks hp hs hl
 exact E h

lemma mem_multi13(N:ℕ):tr N 1*tr N 3∈multiSpan N 4:=by
 apply Submodule.subset_span
 refine ⟨[1,3],?_,by norm_num,by norm_num,?_⟩
 · intro k hk; simp at hk;omega
 · simp [word]
lemma mem_multi112(N:ℕ):tr N 1^2*tr N 2∈multiSpan N 4:=by
 apply Submodule.subset_span
 refine ⟨[1,1,2],?_,by norm_num,by norm_num,?_⟩
 · intro k hk; simp at hk;omega
 · simp [word];ring
lemma mem_multi1111(N:ℕ):tr N 1^4∈multiSpan N 4:=by
 apply Submodule.subset_span
 refine ⟨[1,1,1,1],?_,by norm_num,by norm_num,?_⟩
 · intro k hk; simp at hk;omega
 · simp [word,pow_succ];ring
lemma mem_multi22(N:ℕ):tr N 2*tr N 2∈multiSpan N 4:=by
 apply Submodule.subset_span
 refine ⟨[2,2],?_,by norm_num,by norm_num,?_⟩
 · intro k hk;simp at hk;omega
 · simp [word]

theorem spo_residual_multi{N:ℕ}(hN:0<N):tr N 4-spo4 N∈multiSpan N 4:=by
 let M:=multiSpan N 4
 have E:tr N 4-spo4 N=C (4/(N:ℂ))*(tr N 1*tr N 3)-C (6/(N:ℂ)^2)*(tr N 1^2*tr N 2)+
  C (3/(N:ℂ)^3)*tr N 1^4+C (spoCoefficient N)*(tr N 2*tr N 2-C (2/(N:ℂ))*(tr N 1^2*tr N 2)+C (1/(N:ℂ)^2)*tr N 1^4):=by
  unfold spo4 double2
  rw [expanded_t4 hN,expanded_t22 hN];ring
 rw [E]
 simp only [←smul_eq_C_mul]
 apply M.add_mem
 · apply M.add_mem
   · exact M.sub_mem (M.smul_mem _ (mem_multi13 N)) (M.smul_mem _ (mem_multi112 N))
   · exact M.smul_mem _ (mem_multi1111 N)
 · apply M.smul_mem
   exact M.add_mem (M.sub_mem (mem_multi22 N) (M.smul_mem _ (mem_multi112 N))) (M.smul_mem _ (mem_multi1111 N))

theorem exact_existing_particle{N:ℕ}(hN:4≤N):spo4 N=projectedSingle N 4:=by
 let d:=spo4 N-projectedSingle N 4
 have H:0<N:=by omega
 have E:d=(tr N 4-projectedSingle N 4)-(tr N 4-spo4 N):=by unfold d;ring
 have hd:d∈multiSpan N 4:=by rw [E];exact (multiSpan N 4).sub_mem (projection_residual_in_multi hN (by norm_num)) (spo_residual_multi H)
 have A:=spo_orth_span H d hd
 have B:=projection_orthogonal_span hN d hd
 have Z:Gaussian.inner d d=0:=by
  change Gaussian.inner (spo4 N-projectedSingle N 4) d=_
  rw [Perturbative.BargmannTransport.inner_sub_left,A,B,sub_self]
 exact sub_eq_zero.mp ((Gaussian.inner_self_zero_iff _).mp Z)

#print axioms spo_all_multiparts
#print axioms exact_existing_particle
end AdS5CFT4.Protected.OneBridge
