import AdS5CFT4.Protected.MeasuredUnitaryConjugation
import AdS5CFT4.Protected.FiniteGaussianRiesz
import AdS5CFT4.Protected.SingleParticleExtremal

/-! Every positive-degree invariant holomorphic creation operator has
an actual measured adjoint on a full homogeneous Cartesian layer.
Unitary conjugation is an isometry, so its adjoint sends invariants
to invariants. The full invariant-ring theorem then implies the
lowered polynomial is a literal trace state. For an exact SPO, the
result must vanish by the entire multitrace orthogonality. This is
not a restriction to a Schur-coordinate ansatz. -/
noncomputable section
namespace AdS5CFT4.Protected.SingleParticle
open Matrix MvPolynomial
open AdS5CFT4.Protected.TraceSplit (P)
open AdS5CFT4.Perturbative.BargmannTransport (inner_add_right)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarR)
open AdS5CFT4.Protected.OneBridge (measuredRiesz measuredRiesz_unique measuredRiesz_reproduces)
open scoped Classical ComplexConjugate
variable {N:ℕ}

abbrev PolyGrade(N d:ℕ):=homogeneousSubmodule (Fin N×Fin N) ℂ d
local instance gradeFinite(N d:ℕ):FiniteDimensional ℂ (PolyGrade N d):=
 Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)

def creationFunctional(r:ℕ)(A F:P N):PolyGrade N r→ₗ[ℂ]ℂ where
 toFun G:=Gaussian.inner F (A*G.val)
 map_add' G H:=by change Gaussian.inner F (A*(G.val+H.val))=_;rw [mul_add,AdS5CFT4.Perturbative.BargmannTransport.inner_add_right]
 map_smul' c G:=by
  change Gaussian.inner F (A*(c • G.val))=c • Gaussian.inner F (A*G.val)
  rw [smul_eq_C_mul,mul_left_comm A]
  exact inner_scalarR c _ _

def measuredLower(r:ℕ)(A F:P N):PolyGrade N r:=
 measuredRiesz _ (creationFunctional r A F)

theorem lower_pair(r:ℕ)(A F:P N)(G:PolyGrade N r):
 Gaussian.inner (measuredLower r A F).val G.val=Gaussian.inner F (A*G.val):=
 measuredRiesz_reproduces _ _ G

def conjugateLayer(U:AdS4CFT3.M2ActualProtectedTracePolynomialEvaluation.Mat N)(G:PolyGrade N r):PolyGrade N r:=
 ⟨conjugateGauge U G.val,homogeneous_conjugateGauge U _ G.property⟩

theorem lower_invariant(r:ℕ)(A F:P N)(ha:invariantU A)(hf:invariantU F):
 invariantU (measuredLower r A F).val:=by
 apply (invariant_fixed _).mpr
 intro U hU
 let D:=measuredLower r A F
 have E:conjugateLayer U D=D:=by
  apply measuredRiesz_unique (PolyGrade N r) (creationFunctional r A F)
  intro H
  let G:=conjugateLayer Uᴴ H
  have HG:conjugateGauge U G.val=H.val:=gauge_inverse U hU _
  have PA:conjugateGauge U A=A:=(invariant_fixed A).mp ha U hU
  have PF:conjugateGauge U F=F:=(invariant_fixed F).mp hf U hU
  change Gaussian.inner (conjugateGauge U D.val) H.val=Gaussian.inner F (A*H.val)
  calc _=Gaussian.inner (conjugateGauge U D.val) (conjugateGauge U G.val):=by rw [HG]
       _=Gaussian.inner D.val G.val:=true_conjugation_isometry U hU _ _
       _=Gaussian.inner F (A*G.val):=lower_pair r A F G
       _=Gaussian.inner (conjugateGauge U F) (conjugateGauge U (A*G.val)):=(true_conjugation_isometry U hU _ _).symm
       _=Gaussian.inner F (A*H.val):=by rw [map_mul,PA,PF,HG]
 exact congrArg Subtype.val E

theorem lower_trace(r:ℕ)(A F:P N)(ha:invariantU A)(hf:invariantU F):
 (measuredLower r A F).val∈GramHom N r:=
 invariant_in_gram _ (measuredLower r A F).property (lower_invariant r A F ha hf)

theorem spo_all_invariant_lowering{q p:ℕ}(hN:p≤N)(hq:0<q)(hqp:q<p)
 (A:P N)(hA:A.IsHomogeneous q)(ha:invariantU A):
 (measuredLower (p-q) A (projectedSingle N p)).val=0:=by
 let F:=projectedSingle N p
 let D:=measuredLower (p-q) A F
 have hf:invariantU F:=(gram_is_invariant F (projected_mem N p)).2
 have hd:D.val∈GramHom N (p-q):=lower_trace _ A F ha hf
 have M:A*D.val∈multiSpan N p:=by
  have E:=pair_product_multi hq (show 0<p-q by omega) (⟨A,invariant_in_gram A hA ha⟩:GramHom N q) (⟨D.val,hd⟩:GramHom N (p-q))
  rwa [show q+(p-q)=p by omega] at E
 have H:Gaussian.inner D.val D.val=0:=(lower_pair _ _ _ D).trans (projection_orthogonal_span hN _ M)
 exact (Gaussian.inner_self_zero_iff _).mp H

#print axioms lower_pair
#print axioms lower_trace
#print axioms spo_all_invariant_lowering
end AdS5CFT4.Protected.SingleParticle
