import AdS5CFT4.Protected.SingleParticleTraceOrbits

/-! Exact finite-rank single-particle projection: because EVERY
literal permutation trace decomposes by its true orbits, the
orthogonal complement of all same-charge multiparticle trace
products is precisely the one-dimensional Riesz line for 1≤J≤N.
No generic finite-N primary mixing theorem outside the free
half-BPS holomorphic trace algebra is assumed. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle
open MvPolynomial Finset
open AdS5CFT4.Protected.TraceSector
open AdS5CFT4.Protected.TraceSplit (P tr)
open AdS5CFT4.Perturbative.BargmannTransport (inner_sum_right inner_conj inner_sub_right)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR)
open AdS5CFT4.Protected.ColorLoops (cycles)
open AdS4CFT3.M2AllRankTraceGram (TraceType)
open AdS4CFT3.M2ActualProtectedTracePolynomialFeatures (literalTrace literalOperator)
open scoped Classical ComplexConjugate

def orthMulti{N J:ℕ}(F:GramHom N J):Prop:=
 ∀ks:List ℕ, (∀k∈ks,0<k)→ks.sum=J→2≤ks.length→Gaussian.inner F.val (word N ks)=0

lemma pair_literal{N J:ℕ}(hN:J≤N)(hJ:0<J)(F:GramHom N J)(h:orthMulti F)(s:TraceType J):
 Gaussian.inner F.val (literalTrace (N:=N) s)=
 (Gaussian.inner F.val (tr N J)/(J:ℂ))*value N J (literalTrace (N:=N) s):=by
 by_cases hs:cycles s=1
 · rw [literal_single s hs,single_trace_read hN hJ]
   field_simp [show (J:ℂ)≠0 by exact_mod_cast hJ.ne']
 · have hlen:2≤(orbitList s).length:=by rw [orbitList_length];have H:=positive_cycles s hJ;omega
   rw [←orbitList_product,h _ (orbitList_pos s) (orbitList_sum s) hlen,
    all_multipart_trace_zero hN _ (orbitList_pos s) (orbitList_sum s) hlen,mul_zero]

theorem all_pairs{N J:ℕ}(hN:J≤N)(hJ:0<J)(F:GramHom N J)(h:orthMulti F)(G:GramHom N J):
 Gaussian.inner F.val G.val=(Gaussian.inner F.val (tr N J)/(J:ℂ))*value N J G.val:=by
 obtain ⟨a,ha⟩:=G.property
 change literalOperator (N:=N) a=G.val at ha
 rw [←ha]
 unfold literalOperator
 simp_rw [smul_eq_C_mul]
 rw [inner_sum_right]
 simp_rw [inner_scalarR,pair_literal hN hJ F h]
 unfold value
 simp only [map_sum,map_mul,eval_C,Finset.mul_sum]
 apply sum_congr rfl;intro s hs;ring

/-- Exactly one nonzero line survives the entire multi-trace
orthogonality condition, as expected for the finite-rank primitive
at a charge at most N. -/
theorem unique_single_line{N J:ℕ}(hN:J≤N)(hJ:0<J)(F:GramHom N J):
 orthMulti F ↔ ∃c:ℂ,F=c • inverseGramVector N J:=by
 constructor
 · intro h
   let c:=conj (Gaussian.inner F.val (tr N J)/(J:ℂ))
   refine ⟨c,?_⟩
   apply gram_injective N J
   rw [map_smul]
   funext m
   change Gaussian.inner (gramBasis N J m).val F.val=c*Gaussian.inner (gramBasis N J m).val (particle N J)
   calc _=conj (Gaussian.inner F.val (gramBasis N J m).val):=(inner_conj _ _).symm
        _=c*conj (value N J (gramBasis N J m).val):=by rw [all_pairs hN hJ F h,map_mul]
        _=_:=by rw [←pair_basis,inner_conj]
 · rintro ⟨c,rfl⟩
   intro ks hk hs hl
   change Gaussian.inner (c • particle N J) (word N ks)=_
   rw [smul_eq_C_mul,inner_scalarL,orthogonal_all_multi hN ks hk hs hl,mul_zero]

def particleNorm(N J:ℕ):ℂ:=Gaussian.inner (particle N J) (particle N J)
lemma norm_ne{N J:ℕ}(hN:J≤N)(hJ:0<J):particleNorm N J≠0:=by
 exact fun H=>particle_nonzero hN hJ ((Gaussian.inner_self_zero_iff _).mp H)
lemma norm_pos{N J:ℕ}(hN:J≤N)(hJ:0<J):0<(particleNorm N J).re:=
 Gaussian.self_pos _ (particle_nonzero hN hJ)
lemma norm_real(N J:ℕ):conj (particleNorm N J)=particleNorm N J:=inner_conj _ _
def projectedSingle(N J:ℕ):P N:=C ((J:ℂ)/particleNorm N J)*particle N J

theorem projection_orthogonal{N J:ℕ}(hN:J≤N)(hJ:0<J):
 Gaussian.inner (particle N J) (tr N J-projectedSingle N J)=0:=by
 rw [AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,nonzero_single_pair hN hJ,projectedSingle,inner_scalarR]
 change (J:ℂ)-(J:ℂ)/particleNorm N J*particleNorm N J=0
 rw [div_mul_cancel₀ _ (norm_ne hN hJ),sub_self]

theorem projection_norm{N J:ℕ}(hN:J≤N)(hJ:0<J):
 Gaussian.inner (projectedSingle N J) (projectedSingle N J)=(J:ℂ)^2/particleNorm N J:=by
 unfold projectedSingle
 rw [inner_scalarL,inner_scalarR]
 change conj ((J:ℂ)/particleNorm N J)*((J:ℂ)/particleNorm N J*particleNorm N J)=_
 rw [map_div₀,map_natCast,norm_real,div_mul_cancel₀ _ (norm_ne hN hJ)]
 ring

theorem projection_all_multi{N J:ℕ}(hN:J≤N)(ks:List ℕ)
 (hp:∀k∈ks,0<k)(hc:ks.sum=J)(hl:2≤ks.length):
 Gaussian.inner (projectedSingle N J) (word N ks)=0:=by
 rw [projectedSingle,inner_scalarL,orthogonal_all_multi hN ks hp hc hl,mul_zero]

#print axioms all_pairs
#print axioms unique_single_line
#print axioms projection_orthogonal
#print axioms projection_norm
end AdS5CFT4.Protected.SingleParticle
