import AdS5CFT4.Protected.SingleParticleProjection

/-! Algebraic complement of the actual finite-N particle:
the kernel of the root-of-unity probe within the whole degree
sector is precisely the span of all literal multiparticle trace
products. Therefore the normalized inverse-Gram particle differs
from Tr Z^J only by multiparticle operators, and is the exact
orthogonal projection of that trace onto their complement. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle
open MvPolynomial Finset
open AdS5CFT4.Protected.TraceSector
open AdS5CFT4.Protected.TraceSplit (P tr)
open AdS5CFT4.Perturbative.BargmannTransport (inner_sum_right inner_add_right inner_sub_right)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarR)
open AdS5CFT4.Protected.ColorLoops (cycles)
open AdS4CFT3.M2AllRankTraceGram (TraceType)
open AdS4CFT3.M2ActualProtectedTracePolynomialFeatures (literalTrace literalOperator)
open scoped Classical ComplexConjugate

def multiGenerators(N J:ℕ):Set (P N):=
 {F | ∃ks:List ℕ, (∀k∈ks,0<k)∧ks.sum=J∧2≤ks.length∧F=word N ks}
def multiSpan(N J:ℕ):Submodule ℂ (P N):=Submodule.span ℂ (multiGenerators N J)
def valueLin(N J:ℕ):P N →ₗ[ℂ] ℂ:=
 (aeval (AdS4CFT3.M2ActualProtectedTracePolynomialEvaluation.readMatrix (probeMatrix N J))).toLinearMap
lemma valueLin_read(N J:ℕ)(F:P N):valueLin N J F=value N J F:=by simp [valueLin,value]

lemma multiSpan_le_hom(N J:ℕ):multiSpan N J≤GramHom N J:=by
 apply Submodule.span_le.mpr
 rintro F ⟨ks,hp,hc,hl,rfl⟩
 exact word_mem_gram N J ks hp hc

lemma multiSpan_le_kernel{N J:ℕ}(hN:J≤N):multiSpan N J≤LinearMap.ker (valueLin N J):=by
 apply Submodule.span_le.mpr
 rintro F ⟨ks,hp,hc,hl,rfl⟩
 change valueLin N J (word N ks)=0
 rw [valueLin_read]
 exact all_multipart_trace_zero hN ks hp hc hl

def subtractProbe(N J:ℕ)(F:P N):P N:=F-C (value N J F/(J:ℂ))*tr N J

lemma subtract_literal_mem{N J:ℕ}(hN:J≤N)(hJ:0<J)(s:TraceType J):
 subtractProbe N J (literalTrace (N:=N) s)∈multiSpan N J:=by
 by_cases h:cycles s=1
 · unfold subtractProbe
   rw [literal_single s h,single_trace_read hN hJ,div_self (show (J:ℂ)≠0 by exact_mod_cast hJ.ne'),C_1,one_mul,sub_self]
   exact Submodule.zero_mem _
 · have hlen:2≤(orbitList s).length:=by rw [orbitList_length];have H:=positive_cycles s hJ;omega
   unfold subtractProbe
   rw [←orbitList_product,all_multipart_trace_zero hN _ (orbitList_pos s) (orbitList_sum s) hlen,
    zero_div,C_0,zero_mul,sub_zero]
   apply Submodule.subset_span
   exact ⟨orbitList s,orbitList_pos s,orbitList_sum s,hlen,rfl⟩

lemma subtractProbe_linear(N J:ℕ):∃T:P N→ₗ[ℂ] P N,∀F,T F=subtractProbe N J F:=by
 let T: P N →ₗ[ℂ] P N:=LinearMap.id-(LinearMap.smulRight (valueLin N J) ((J:ℂ)⁻¹ • tr N J))
 refine ⟨T,?_⟩
 intro F
 unfold T subtractProbe
 change F-(valueLin N J F) • ((J:ℂ)⁻¹ • tr N J)=_
 rw [valueLin_read,smul_smul,smul_eq_C_mul,div_eq_mul_inv]

theorem subtract_mem{N J:ℕ}(hN:J≤N)(hJ:0<J)(F:GramHom N J):
 subtractProbe N J F.val∈multiSpan N J:=by
 obtain ⟨T,hT⟩:=subtractProbe_linear N J
 rw [←hT]
 obtain ⟨a,E⟩:=F.property
 change literalOperator (N:=N) a=F.val at E
 rw [←E]
 unfold literalOperator
 rw [map_sum]
 simp_rw [map_smul,hT]
 exact (multiSpan N J).sum_mem (fun s _=>(multiSpan N J).smul_mem _ (subtract_literal_mem hN hJ s))

/-- Exact annihilator of the single-trace coefficient within the
original homogeneous algebra, including all trace identities. -/
theorem kernel_multi_iff{N J:ℕ}(hN:J≤N)(hJ:0<J)(F:GramHom N J):
 value N J F.val=0 ↔ F.val∈multiSpan N J:=by
 constructor
 · intro h
   have H:=subtract_mem hN hJ F
   rwa [subtractProbe,h,zero_div,C_0,zero_mul,sub_zero] at H
 · intro H
   have E:=multiSpan_le_kernel hN H
   change valueLin N J F.val=0 at E
   rwa [valueLin_read] at E

lemma particle_value(N J:ℕ):value N J (particle N J)=particleNorm N J:=
 (exact_reproduces (inverseGramVector N J)).symm
lemma projected_mem(N J:ℕ):projectedSingle N J∈GramHom N J:=by
 rw [projectedSingle,←smul_eq_C_mul]
 exact (GramHom N J).smul_mem _ (inverseGramVector N J).property
lemma projected_value{N J:ℕ}(hN:J≤N)(hJ:0<J):value N J (projectedSingle N J)=(J:ℂ):=by
 unfold value projectedSingle
 rw [map_mul,eval_C]
 change (J:ℂ)/particleNorm N J*value N J (particle N J)=_
 rw [particle_value,div_mul_cancel₀ _ (norm_ne hN hJ)]

theorem projection_residual_in_multi{N J:ℕ}(hN:J≤N)(hJ:0<J):
 tr N J-projectedSingle N J∈multiSpan N J:=by
 have H:tr N J∈GramHom N J:=by
  rw [AdS5CFT4.Protected.TraceSplit.literal_cycle N J hJ]
  exact literal_mem_gram N J _
 let F:GramHom N J:=⟨tr N J-projectedSingle N J,(GramHom N J).sub_mem H (projected_mem N J)⟩
 apply (kernel_multi_iff hN hJ F).mp
 change value N J (tr N J-projectedSingle N J)=0
 unfold value
 rw [map_sub]
 change value N J (tr N J)-value N J (projectedSingle N J)=0
 rw [single_trace_read hN hJ,projected_value hN hJ,sub_self]

theorem projection_orthogonal_span{N J:ℕ}(hN:J≤N)(F:P N)(h:F∈multiSpan N J):
 Gaussian.inner (projectedSingle N J) F=0:=by
 let G:P N→ₗ[ℂ] ℂ:={
   toFun:=fun F=>Gaussian.inner (projectedSingle N J) F
   map_add' F H:=inner_add_right _ _ _
   map_smul' c F:=by simpa [smul_eq_C_mul] using inner_scalarR c (projectedSingle N J) F }
 have E:multiSpan N J≤LinearMap.ker G:=by
  apply Submodule.span_le.mpr
  rintro F ⟨ks,hp,hc,hl,rfl⟩
  change Gaussian.inner (projectedSingle N J) (word N ks)=0
  exact projection_all_multi hN ks hp hc hl
 exact E h

#print axioms kernel_multi_iff
#print axioms projection_residual_in_multi
#print axioms projection_orthogonal_span
end AdS5CFT4.Protected.SingleParticle
