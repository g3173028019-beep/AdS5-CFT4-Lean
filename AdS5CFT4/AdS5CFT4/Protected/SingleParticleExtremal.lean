import AdS5CFT4.Protected.SingleParticleCenter

/-! Exact finite-N extremal selection rule in the true single-
particle basis. The product of ANY two positive-charge
holomorphic trace states is in the entire multiparticle span.
Consequently every extremal three-point with one true particle
and two positive-charge incoming states vanishes. In contrast,
the raw single trace has the already computed nonzero extremal
coefficient. This is an actual measured basis change and clarifies
the choice of operator in the bulk extremal-boundary prescription. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle
open MvPolynomial Finset
open AdS5CFT4.Protected.TraceSplit (P tr)
open AdS5CFT4.Protected.TraceSector
open AdS5CFT4.Perturbative.BargmannTransport (inner_conj)
open scoped Classical

lemma word_append(N:ℕ)(ks ls:List ℕ):word N (ks++ls)=word N ks*word N ls:=by
 simp [word,List.map_append,List.prod_append]

lemma positive_sum_nonempty(ks:List ℕ)(h:0<ks.sum):0<ks.length:=by
 cases ks with
 | nil=>simp at h
 | cons k ks=>simp

def multiplyPoly{N:ℕ}(F:P N):P N→ₗ[ℂ] P N where
 toFun G:=F*G
 map_add' G H:=mul_add _ _ _
 map_smul' c G:=by simp [smul_eq_C_mul];ring

lemma products_of_generators{N q r:ℕ}(hq:0<q)(hr:0<r)(ks ls:List ℕ)
 (hk:∀k∈ks,0<k)(hl:∀l∈ls,0<l)(hks:ks.sum=q)(hls:ls.sum=r):
 word N ks*word N ls∈multiSpan N (q+r):=by
 rw [←word_append]
 apply Submodule.subset_span
 refine ⟨ks++ls,?_,by simp [hks,hls],?_,rfl⟩
 · intro k hk';rcases List.mem_append.mp hk' with h|h
   · exact hk k h
   · exact hl k h
 · have A:=positive_sum_nonempty ks (by omega)
   have B:=positive_sum_nonempty ls (by omega)
   rw [List.length_append];omega

lemma generator_times_span{N q r:ℕ}(hq:0<q)(hr:0<r)(ks:List ℕ)
 (hk:∀k∈ks,0<k)(hks:ks.sum=q)(G:P N)(hG:G∈wordSpan N r):
 word N ks*G∈multiSpan N (q+r):=by
 have E:wordSpan N r≤(multiSpan N (q+r)).comap (multiplyPoly (word N ks)):=by
  apply Submodule.span_le.mpr
  rintro F ⟨ls,hl,hls,rfl⟩
  exact products_of_generators hq hr ks ls hk hl hks hls
 exact E hG

theorem pair_product_multi{N q r:ℕ}(hq:0<q)(hr:0<r)(F:GramHom N q)(G:GramHom N r):
 F.val*G.val∈multiSpan N (q+r):=by
 have E:wordSpan N q≤(multiSpan N (q+r)).comap (multiplyPoly G.val):=by
  apply Submodule.span_le.mpr
  rintro H ⟨ks,hk,hks,rfl⟩
  change G.val*word N ks∈multiSpan N (q+r)
  rw [mul_comm]
  exact generator_times_span hq hr ks hk hks _ (hom_le_wordSpan _ _ G.property)
 -- apply the inclusion on the first factor
 have H:(multiplyPoly G.val) F.val∈multiSpan N (q+r):=E (hom_le_wordSpan _ _ F.property)
 change G.val*F.val∈_ at H
 simpa only [mul_comm G.val F.val] using H

theorem extremal_vanishes{N q r:ℕ}(hN:q+r≤N)(hq:0<q)(hr:0<r)(F:GramHom N q)(G:GramHom N r):
 Gaussian.inner (projectedSingle N (q+r)) (F.val*G.val)=0:=
 projection_orthogonal_span hN _ (pair_product_multi hq hr F G)

theorem three_single_extremal{N q r:ℕ}(hN:q+r≤N)(hq:0<q)(hr:0<r):
 Gaussian.inner (projectedSingle N (q+r)) (projectedSingle N q*projectedSingle N r)=0:=
 extremal_vanishes hN hq hr ⟨projectedSingle N q,projected_mem N q⟩ ⟨projectedSingle N r,projected_mem N r⟩

#print axioms pair_product_multi
#print axioms extremal_vanishes
#print axioms three_single_extremal
end AdS5CFT4.Protected.SingleParticle
