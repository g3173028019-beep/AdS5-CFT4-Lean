import AdS5CFT4.Protected.SingleParticleProbe
import AdS5CFT4.Protected.UnitaryTraceSector
import AdS5CFT4.Protected.NormalLinearIsometry

/-! Exact finite-dimensional Riesz construction on the actual
measured holomorphic trace sector. This route is independent of
the orthogonal full-Young integral: it inverts the *measured*
Gram on the true quotient, where positivity proves invertibility.
It thereby handles all multiparticle trace products in the
finite-rank Hilbert space, and is not a planar approximation. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle
open Matrix MvPolynomial Finset
open AdS5CFT4.Protected.TraceSector
open AdS5CFT4.Protected.TraceSplit (P tr literal_cycle)
open AdS5CFT4.Perturbative.BargmannTransport (inner_sum_left inner_sum_right inner_add_right inner_sub_right inner_conj)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR)
open AdS4CFT3.D4FluxActualSingleFlavorFixedSector (Labels)
open AdS4CFT3.M2AllRankTraceGram (TraceType)
open AdS4CFT3.M2ActualProtectedTracePolynomialFeatures (literalOperator literalTrace)
open scoped Classical ComplexConjugate

abbrev GramHom(N J:ℕ):=LinearMap.range (literalMap N J)
def gramBasis(N J:ℕ):Module.Basis (Labels N J) ℂ (GramHom N J):=
 (schurBasis N J).map (literalMap N J).quotKerEquivRange

def gramCoordinates(N J:ℕ):GramHom N J →ₗ[ℂ] (Labels N J→ℂ) where
 toFun F:=fun m=>Gaussian.inner (gramBasis N J m).val F.val
 map_add' F G:=by ext m;exact inner_add_right _ _ _
 map_smul' c F:=by ext m;simpa only [Submodule.coe_smul,smul_eq_C_mul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply] using inner_scalarR c (gramBasis N J m).val F.val

def gramEnd(N J:ℕ):GramHom N J →ₗ[ℂ] GramHom N J:=
 (gramBasis N J).equivFun.symm.toLinearMap.comp (gramCoordinates N J)

lemma gram_decomposition(N J:ℕ)(F:GramHom N J):
 (F.val:P N)=∑m:Labels N J,C ((gramBasis N J).repr F m)*(gramBasis N J m).val:=by
 have H:=congrArg Subtype.val ((gramBasis N J).sum_repr F)
 change ((∑m:Labels N J,(gramBasis N J).repr F m • gramBasis N J m:GramHom N J).val:P N)=F.val at H
 rw [Submodule.coe_sum] at H
 simp_rw [Submodule.coe_smul,smul_eq_C_mul] at H
 exact H.symm

lemma pair_zero_iff(N J:ℕ)(F:GramHom N J):
 gramCoordinates N J F=0 ↔ F=0:=by
 constructor
 · intro h
   have E(m:Labels N J):Gaussian.inner (gramBasis N J m).val F.val=0:=congrArg (fun f=>f m) h
   have H:Gaussian.inner F.val F.val=0:=by
    calc _=Gaussian.inner (∑m:Labels N J,C ((gramBasis N J).repr F m)*(gramBasis N J m).val) F.val:=by rw [←gram_decomposition N J F]
         _=0:=by rw [inner_sum_left];simp_rw [inner_scalarL,E,mul_zero];simp
   apply Subtype.ext
   exact (Gaussian.inner_self_zero_iff _).mp H
 · intro h;rw [h,map_zero]

lemma gram_injective(N J:ℕ):Function.Injective (gramCoordinates N J):=by
 intro F G E
 have H:gramCoordinates N J (F-G)=0:=by rw [map_sub,E,sub_self]
 exact sub_eq_zero.mp ((pair_zero_iff N J (F-G)).mp H)

lemma gramEnd_injective(N J:ℕ):Function.Injective (gramEnd N J):=
 (gramBasis N J).equivFun.symm.injective.comp (gram_injective N J)

local instance finDimGram(N J:ℕ):FiniteDimensional ℂ (GramHom N J):=(gramBasis N J).finiteDimensional_of_finite

def gramIso(N J:ℕ):GramHom N J ≃ₗ[ℂ] GramHom N J:=
 LinearEquiv.ofBijective (gramEnd N J) ⟨gramEnd_injective N J,
  LinearMap.surjective_of_injective (gramEnd_injective N J)⟩

def targetCoordinate(N J:ℕ)(m:Labels N J):ℂ:=conj (value N J (gramBasis N J m).val)
def inverseGramVector(N J:ℕ):GramHom N J:=
 (gramIso N J).symm ((gramBasis N J).equivFun.symm (targetCoordinate N J))
def particle(N J:ℕ):P N:=(inverseGramVector N J).val

lemma pair_basis(N J:ℕ)(m:Labels N J):
 Gaussian.inner (particle N J) (gramBasis N J m).val=value N J (gramBasis N J m).val:=by
 have H:(gramEnd N J) (inverseGramVector N J)=(gramBasis N J).equivFun.symm (targetCoordinate N J):=
  (gramIso N J).apply_symm_apply _
 have E:gramCoordinates N J (inverseGramVector N J)=targetCoordinate N J:=
  (gramBasis N J).equivFun.symm.injective H
 have G:=congrArg (fun f=>f m) E
 change Gaussian.inner (gramBasis N J m).val (particle N J)=conj (value N J (gramBasis N J m).val) at G
 rw [←inner_conj,G];exact Complex.conj_conj _

/-- The actual inverse finite-rank Gram reproduces every original
same-charge trace polynomial, as a functional (not just pairwise
orthogonality against a finite chosen subset). -/
theorem exact_reproduces{N J:ℕ}(F:GramHom N J):
 Gaussian.inner (particle N J) F.val=value N J F.val:=by
 rw [gram_decomposition N J F,inner_sum_right]
 simp_rw [inner_scalarR,pair_basis]
 unfold value
 simp [map_sum,map_mul,eval_C]

lemma literal_mem_gram(N J:ℕ)(s:TraceType J):
 literalTrace (N:=N) s∈GramHom N J:=by
 refine ⟨fun t=>if t=s then 1 else 0,?_⟩
 change literalOperator (N:=N) (fun t:TraceType J=>if t=s then 1 else 0)=_
 unfold literalOperator
 rw [Finset.sum_eq_single s]
 · simp
 · intro t ht hne;simp [hne]
 · simp

lemma word_mem_gram(N J:ℕ)(ks:List ℕ)(hp:∀k∈ks,0<k)(hc:ks.sum=J):
 word N ks∈GramHom N J:=by
 subst J;rw [actual_word_literal N ks hp];exact literal_mem_gram N _ _

theorem orthogonal_all_multi{N J:ℕ}(hN:J≤N)(ks:List ℕ)
 (hp:∀k∈ks,0<k)(hc:ks.sum=J)(hl:2≤ks.length):
 Gaussian.inner (particle N J) (word N ks)=0:=by
 exact (exact_reproduces ⟨word N ks,word_mem_gram N J ks hp hc⟩).trans
  (all_multipart_trace_zero hN ks hp hc hl)

theorem nonzero_single_pair{N J:ℕ}(hN:J≤N)(hJ:0<J):
 Gaussian.inner (particle N J) (tr N J)=(J:ℂ):=by
 have H:tr N J∈GramHom N J:=by rw [literal_cycle N J hJ];exact literal_mem_gram N J _
 exact (exact_reproduces ⟨tr N J,H⟩).trans (single_trace_read hN hJ)

theorem particle_nonzero{N J:ℕ}(hN:J≤N)(hJ:0<J):particle N J≠0:=by
 intro h
 have H:=nonzero_single_pair hN hJ
 rw [h] at H
 have Z:Gaussian.inner 0 (tr N J)=0:=by simp [Gaussian.inner]
 rw [Z] at H
 exact (show (J:ℂ)≠0 by exact_mod_cast hJ.ne') H.symm

theorem metric_unique{N J:ℕ}(F:GramHom N J)
 (h:∀G:GramHom N J,Gaussian.inner F.val G.val=value N J G.val):
 F=inverseGramVector N J:=by
 apply gram_injective N J
 funext m
 change Gaussian.inner (gramBasis N J m).val F.val=Gaussian.inner (gramBasis N J m).val (particle N J)
 calc _=conj (Gaussian.inner F.val (gramBasis N J m).val):=(inner_conj _ _).symm
      _=conj (value N J (gramBasis N J m).val):=by rw [h]
      _=_:=by rw [←inner_conj,pair_basis]

#print axioms gram_injective
#print axioms exact_reproduces
#print axioms orthogonal_all_multi
#print axioms nonzero_single_pair
#print axioms metric_unique
end AdS5CFT4.Protected.SingleParticle
