import AdS5CFT4.Protected.SingleParticleNewtonSpan

/-! Exact finite-rank exclusion for the *whole* measured single-
particle complement, not just algebraic dependence of the
isolated Tr Z^J label. Above N, Newton's identities put the true
single trace inside the same-charge multiparticle span; all
permutation words are then in that span, so its orthogonal
complement is zero. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle
open MvPolynomial Finset
open AdS5CFT4.Protected.TraceSplit (P tr literal_cycle)
open AdS5CFT4.Protected.TraceSector
open AdS5CFT4.Protected.ColorLoops (cycles)
open AdS5CFT4.Perturbative.BargmannTransport (inner_add_right)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarR)
open AdS4CFT3.M2AllRankTraceGram (TraceType)
open AdS4CFT3.M2ActualProtectedTracePolynomialFeatures (literalTrace literalOperator)
open AdS4CFT3.M2ActualProtectedDiagonalTraceSpace (diagMap diagMap_zero_iff_literal diagonalRestrict)
open scoped Classical

lemma diag_hom_injective(N J:ℕ)(F G:GramHom N J)(h:diagLin N F.val=diagLin N G.val):F=G:=by
 obtain ⟨a,ha⟩:=F.property
 obtain ⟨b,hb⟩:=G.property
 have E:diagMap N J (a-b)=0:=by
  rw [map_sub]
  change diagLin N (literalMap N J a)-diagLin N (literalMap N J b)=0
  rw [ha,hb,h,sub_self]
 have Q:literalMap N J (a-b)=0:=(diagMap_zero_iff_literal (a-b)).mp E
 rw [map_sub,ha,hb] at Q
 exact Subtype.ext (sub_eq_zero.mp Q)

lemma cutoff_diag{N J:ℕ}(h:N<J):psum (Fin N) ℂ J∈diagMultiSpan N J:=by
 have hJ:0<J:=by omega
 have A:esymm (Fin N) ℂ J=0:=by
  unfold esymm
  rw [Finset.powersetCard_eq_empty.mpr (by simpa using h)]
  simp
 rw [psum_eq_mul_esymm_sub_sum (Fin N) ℂ J hJ,A,mul_zero,zero_sub]
 apply (diagMultiSpan N J).neg_mem
 apply (diagMultiSpan N J).sum_mem
 intro a ha
 have H:=mem_filter.mp ha
 have H1:=mem_antidiagonal.mp H.1
 have H2:0<a.1∧a.1<J:=H.2
 have B:0<a.2:=by omega
 have E:a.2+a.1=J:=by omega
 have T:=diag_times_multi B H2.1 _ (elementary_in_wordSpan N a.1)
 rw [E] at T
 have L:((-1:ℂ)^a.1) • (psum (Fin N) ℂ a.2*esymm (Fin N) ℂ a.1)=
  (-1)^a.1*esymm (Fin N) ℂ a.1*psum (Fin N) ℂ a.2:=by rw [smul_eq_C_mul,cast_neg_one];ring
 rw [←L];exact (diagMultiSpan N J).smul_mem _ T

theorem above_rank_trace_multi{N J:ℕ}(h:N<J):tr N J∈multiSpan N J:=by
 obtain ⟨F,hF,E⟩:=cutoff_diag h
 have hJ:0<J:=by omega
 have hT:tr N J∈GramHom N J:=by rw [literal_cycle N J hJ];exact literal_mem_gram N J _
 have hQ:F∈GramHom N J:=multiSpan_le_hom N J hF
 have H:diagLin N F=diagLin N (tr N J):=E.trans (restrict_tr N J).symm
 have Q:=diag_hom_injective N J ⟨F,hQ⟩ ⟨tr N J,hT⟩ H
 have W:F=tr N J:=congrArg Subtype.val Q
 rwa [←W]

theorem above_rank_all_multi{N J:ℕ}(h:N<J):GramHom N J=multiSpan N J:=by
 apply le_antisymm _ (multiSpan_le_hom N J)
 intro F hF
 obtain ⟨a,H⟩:=hF
 rw [←H]
 change literalOperator (N:=N) a∈_
 unfold literalOperator
 apply (multiSpan N J).sum_mem
 intro s hs
 apply (multiSpan N J).smul_mem
 by_cases hS:cycles s=1
 · rw [literal_single s hS];exact above_rank_trace_multi h
 · have hlen:2≤(orbitList s).length:=by rw [orbitList_length];have K:=positive_cycles s (by omega);omega
   rw [←orbitList_product]
   apply Submodule.subset_span
   exact ⟨orbitList s,orbitList_pos s,orbitList_sum s,hlen,rfl⟩

theorem zero_complement_above_rank{N J:ℕ}(h:N<J)(F:GramHom N J):
 orthMulti F↔F=0:=by
 constructor
 · intro H
   let L:P N→ₗ[ℂ] ℂ:={
    toFun:=fun G=>Gaussian.inner F.val G
    map_add' G K:=inner_add_right _ _ _
    map_smul' c G:=by simpa [smul_eq_C_mul] using inner_scalarR c F.val G }
   have E:multiSpan N J≤LinearMap.ker L:=by
    apply Submodule.span_le.mpr
    rintro G ⟨ks,hp,hc,hl,rfl⟩
    exact H ks hp hc hl
   have hF:F.val∈multiSpan N J:=by rw [←above_rank_all_multi h];exact F.property
   have K:Gaussian.inner F.val F.val=0:=E hF
   apply Subtype.ext
   exact (Gaussian.inner_self_zero_iff _).mp K
 · rintro rfl
   intro ks hp hc hl
   change Gaussian.inner 0 (word N ks)=0
   simp [Gaussian.inner_coeff]

#print axioms above_rank_trace_multi
#print axioms above_rank_all_multi
#print axioms zero_complement_above_rank
end AdS5CFT4.Protected.SingleParticle
