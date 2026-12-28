import AdS5CFT4.Protected.SingleParticleJointKernel

/-! The all-charge measured annihilators are genuine differential
operators, not just an Riesz vector defined abstractly on the
trace space. A permutation-trace annihilator is the literal sum
of products of partial derivatives over its matrix color loops.
Its measured adjoint identity is proved on the entire original
polynomial algebra. For a single cycle it agrees with the unique
homogeneous-layer Riesz adjoint, and the physical particle is the
joint kernel of these explicit differential trace operators. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle
open MvPolynomial Finset
open AdS5CFT4.Protected.TraceSplit (P tr literal_cycle)
open AdS5CFT4.Protected.OneBridge (measuredRiesz_unique)
open AdS5CFT4.Perturbative.BargmannTransport (actual_adjoint inner_conj inner_sum_left inner_sum_right)
open AdS4CFT3.M2AllRankTraceGram (TraceType Coloring EdgeWord edgeWord)
open AdS4CFT3.M2ActualProtectedTracePolynomialFeatures (literalTrace)
open AdS4CFT3.M2ActualProtectedTracePolynomialEvaluation (word_product)
open scoped Classical ComplexConjugate
variable {N n:ℕ}
local instance diffGradeFinite(N d:ℕ):FiniteDimensional ℂ (PolyGrade N d):=
 Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)

def finiteAnn : (n : ℕ) → (Fin n → Fin N × Fin N) → P N → P N
 | 0, _, F => F
 | n+1, v, F => finiteAnn n (fun i : Fin n => v i.succ) (pderiv (v 0) F)

lemma one_ann_pair(e:Fin N×Fin N)(F G:P N):
 Gaussian.inner (pderiv e F) G=Gaussian.inner F (X e*G):=by
 calc _=conj (Gaussian.inner G (pderiv e F)):=(inner_conj _ _).symm
      _=conj (Gaussian.inner (X e*G) F):=by rw [actual_adjoint]
      _=_:=inner_conj _ _

theorem finiteAnn_pair(v:EdgeWord N n)(F G:P N):
 Gaussian.inner (finiteAnn n v F) G=Gaussian.inner F ((∏i:Fin n,X (v i))*G):=by
 induction n generalizing F with
 | zero=>simp [finiteAnn]
 | succ n IH=>
  rw [finiteAnn,IH,one_ann_pair,Fin.prod_univ_succ,mul_assoc]

theorem finiteAnn_degree(v:EdgeWord N n)(F:P N){p:ℕ}(h:F.IsHomogeneous p):
 (finiteAnn n v F).IsHomogeneous (p-n):=by
 induction n generalizing F p with
 | zero=>simpa [finiteAnn] using h
 | succ n IH=>
  rw [finiteAnn]
  have H:=IH (pderiv (v 0) F) (v:=fun i:Fin n=>v i.succ) (p:=p-1) h.pderiv
  rwa [show p-1-n=p-(n+1) by omega] at H

def literalLower(s:TraceType n)(F:P N):P N:=
 ∑u:Coloring N n,finiteAnn n (edgeWord s u) F

theorem literalLower_pair(s:TraceType n)(F G:P N):
 Gaussian.inner (literalLower s F) G=Gaussian.inner F (literalTrace s*G):=by
 unfold literalLower literalTrace
 rw [inner_sum_left,sum_mul,inner_sum_right]
 apply sum_congr rfl;intro u hu
 rw [finiteAnn_pair,word_product]

theorem literalLower_degree(s:TraceType n)(F:P N){p:ℕ}(h:F.IsHomogeneous p):
 (literalLower s F).IsHomogeneous (p-n):=by
 unfold literalLower
 exact IsHomogeneous.sum _ _ _ (fun u _=>finiteAnn_degree (edgeWord s u) F h)

def traceDifferential(N q:ℕ)(F:P N):P N:=literalLower (finRotate q) F

theorem actual_trace_lowering{q p:ℕ}(hq:0<q)(F:P N)(h:F.IsHomogeneous p):
 traceDifferential N q F=(measuredLower (p-q) (tr N q) F).val:=by
 let D:PolyGrade N (p-q):=⟨traceDifferential N q F,literalLower_degree _ F h⟩
 have E:D=measuredLower (p-q) (tr N q) F:=by
  apply measuredRiesz_unique (PolyGrade N (p-q)) (creationFunctional _ _ _)
  intro G
  change Gaussian.inner (traceDifferential N q F) G.val=Gaussian.inner F (tr N q*G.val)
  rw [traceDifferential,literalLower_pair,←literal_cycle N q hq]
 exact congrArg Subtype.val E

theorem actual_trace_D_kernel{p:ℕ}(F:GramHom N p):
 (∀q:ℕ,0<q→q<p→traceDifferential N q F.val=0)↔orthMulti F:=by
 have H:∀q:ℕ,0<q→traceDifferential N q F.val=(measuredLower (p-q) (tr N q) F.val).val:=fun q hq=>
  actual_trace_lowering hq F.val (gram_is_invariant F.val F.property).1
 simp_rw [←singleTrace_ground_iff,traceAnnihilatorGround]
 constructor
 · intro E q hq hp;rw [←H q hq];exact E q hq hp
 · intro E q hq hp;rw [H q hq];exact E q hq hp

#print axioms literalLower_pair
#print axioms actual_trace_lowering
#print axioms actual_trace_D_kernel
end AdS5CFT4.Protected.SingleParticle
