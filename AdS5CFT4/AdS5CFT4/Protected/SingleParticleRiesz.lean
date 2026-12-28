/- Pending source candidate: full LLMAllYoungMetric closure not fresh in this recovered workspace; no new OLean receipt. SingleParticleGram and Projection implement the independently verified exact inverse measured Gram instead. -/
import AdS5CFT4.Protected.SingleParticleProbe
import AdS5CFT4.Moduli.LLMAllYoungMetric
import AdS5CFT4.Protected.NormalLinearIsometry

/-! The exact inverse-Gram single-particle vector at finite rank.
The evaluation functional of the actual root-of-unity matrix is
represented in the measured, full homogeneous trace sector by
the inverse of each true Young norm. Consequently its pairing
with every same-charge product of two or more positive traces
vanishes, with the single trace it is exactly J. This is the free
holomorphic Gaussian sector; generic interacting protection is
not imported. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle
open Matrix MvPolynomial Finset
open AdS5CFT4.Protected.TraceSector
open AdS5CFT4.Protected.TraceSplit (P tr literal_cycle)
open AdS5CFT4.Perturbative.BargmannTransport (inner_sum_left inner_sum_right)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR)
open AdS5CFT4.Moduli.LLM.Edge (field reprezent)
open AdS5CFT4.Moduli.LLM.Radial (contentNorm all_young_gram)
open AdS4CFT3.D4FluxHalfBPSFermiSea (GNO boxes)
open AdS4CFT3.D4FluxActualSingleFlavorFixedSector (Labels)
open AdS4CFT3.M2AllRankTraceGram (TraceType)
open AdS4CFT3.M2ActualProtectedTracePolynomialFeatures (literalOperator literalTrace)
open scoped Classical ComplexConjugate

abbrev Hom(N J:ℕ):=LinearMap.range (literalMap N J)
def exactBasis(N J:ℕ):Module.Basis (Labels N J) ℂ (Hom N J):=
 (schurBasis N J).map (literalMap N J).quotKerEquivRange

lemma exactBasis_field(N J:ℕ)(m:Labels N J):
 ((exactBasis N J m).val:P N)=field m.val:=by
 rcases m with ⟨m,rfl⟩
 have H:Submodule.Quotient.mk (reprezent m)=
    (schurBasis N (boxes m) ⟨m,rfl⟩:Sector N (boxes m)):=Classical.choose_spec
    ((LinearMap.ker (literalMap N (boxes m))).mkQ_surjective (schurBasis N (boxes m) ⟨m,rfl⟩))
 unfold exactBasis
 rw [Module.Basis.map_apply,←H,LinearMap.quotKerEquivRange_apply_mk]
 rfl

lemma content_ne{N:ℕ}(m:GNO N):contentNorm m≠0:=by
 unfold contentNorm
 apply Finset.prod_ne_zero_iff.mpr
 intro i hi
 apply div_ne_zero <;>exact_mod_cast Nat.factorial_ne_zero _

def riesz(N J:ℕ):P N:=
 ∑m:Labels N J,C (conj (value N J (field m.val)/contentNorm m.val))*field m.val

theorem riesz_in_hom(N J:ℕ):riesz N J∈Hom N J:=by
 unfold riesz
 apply (Hom N J).sum_mem
 intro m hm
 have E:(field m.val:P N)∈Hom N J:=by rw [←exactBasis_field N J m];exact (exactBasis N J m).property
 simpa only [smul_eq_C_mul] using (Hom N J).smul_mem (conj (value N J (field m.val)/contentNorm m.val)) E

theorem pair_field{N J:ℕ}(m:Labels N J):
 Gaussian.inner (riesz N J) (field m.val)=value N J (field m.val):=by
 unfold riesz
 rw [inner_sum_left]
 simp_rw [inner_scalarL,all_young_gram]
 have I:(∑k:Labels N J,conj (conj (value N J (field k.val)/contentNorm k.val))*
    (if k.val=m.val then contentNorm k.val else 0))=
    conj (conj (value N J (field m.val)/contentNorm m.val))*contentNorm m.val:=by
  rw [Finset.sum_eq_single m]
  · simp
  · intro k hk he;have E:k.val≠m.val:=fun h=>he (Subtype.ext h);simp [E]
  · simp
 rw [I,starRingEnd_self_apply,div_mul_cancel₀ _ (content_ne m.val)]

lemma exact_decomposition(N J:ℕ)(F:Hom N J):
 (F.val:P N)=∑m:Labels N J,C ((exactBasis N J).repr F m)*field m.val:=by
 have H:=congrArg Subtype.val ((exactBasis N J).sum_repr F)
 change ((∑m:Labels N J,(exactBasis N J).repr F m • exactBasis N J m:Hom N J).val:P N)=F.val at H
 rw [Submodule.coe_sum] at H
 simp_rw [Submodule.coe_smul,smul_eq_C_mul,exactBasis_field] at H
 exact H.symm

/-- Riesz reproducing property on the full actual finite-color
degree sector, not only on a sampled list of operators. -/
theorem reproduces{N J:ℕ}(F:Hom N J):
 Gaussian.inner (riesz N J) F.val=value N J F.val:=by
 rw [exact_decomposition N J F,inner_sum_right]
 simp_rw [inner_scalarR,pair_field]
 unfold value
 simp [map_sum,map_mul,eval_C]

lemma literal_mem(N J:ℕ)(s:TraceType J):
 literalTrace (N:=N) s∈Hom N J:=by
 refine ⟨fun t=>if t=s then 1 else 0,?_⟩
 change literalOperator (N:=N) (fun t:TraceType J=>if t=s then 1 else 0)=_
 unfold literalOperator
 rw [Finset.sum_eq_single s]
 · simp
 · intro t _ h;simp [h]
 · simp

lemma word_mem(N J:ℕ)(ks:List ℕ)(hp:∀k∈ks,0<k)(hc:ks.sum=J):word N ks∈Hom N J:=by
 subst J
 rw [actual_word_literal N ks hp]
 exact literal_mem N _ _

theorem all_multitrace_orthogonal{N J:ℕ}(hN:J≤N)(ks:List ℕ)
 (hp:∀k∈ks,0<k)(hc:ks.sum=J)(hl:2≤ks.length):
 Gaussian.inner (riesz N J) (word N ks)=0:=by
 rw [reproduces ⟨word N ks,word_mem N J ks hp hc⟩]
 exact all_multipart_trace_zero hN ks hp hc hl

theorem single_pair{N J:ℕ}(hN:J≤N)(hJ:0<J):
 Gaussian.inner (riesz N J) (tr N J)=(J:ℂ):=by
 have H:tr N J∈Hom N J:=by rw [literal_cycle N J hJ];exact literal_mem N J _
 rw [reproduces ⟨tr N J,H⟩]
 exact single_trace_read hN hJ

theorem nonzero{N J:ℕ}(hN:J≤N)(hJ:0<J):riesz N J≠0:=by
 intro H
 have E:=single_pair hN hJ
 rw [H] at E
 have Z:Gaussian.inner 0 (tr N J)=0:=by simp [Gaussian.inner]
 rw [Z] at E
 exact (show (J:ℂ)≠0 by exact_mod_cast hJ.ne') E.symm

/-- Exact (positive real) norm, without a planar expansion. -/
theorem measured_norm(N J:ℕ):
 Gaussian.inner (riesz N J) (riesz N J)=
 ∑m:Labels N J,conj (value N J (field m.val)/contentNorm m.val)*value N J (field m.val):=by
 rw [reproduces ⟨riesz N J,riesz_in_hom N J⟩]
 unfold riesz value
 simp [map_sum,map_mul,eval_C]

#print axioms exactBasis_field
#print axioms reproduces
#print axioms all_multitrace_orthogonal
#print axioms single_pair
#print axioms measured_norm
end AdS5CFT4.Protected.SingleParticle
