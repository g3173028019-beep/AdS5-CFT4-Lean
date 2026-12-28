import AdS5CFT4.Protected.GaussianMultiSlotLift
import AdS5CFT4.Protected.CenteredLinearSlotAdjoint

/-! Centered coordinate adjoint in arbitrary finite flavor slot sets,
with true spectator polynomials. The partial derivative sees only
its active flavor; an unused flavor has exactly zero derivative. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial Finset
open AdS5CFT4.Protected.WickReal.Frame (lift_X creation inner_scalarL inner_scalarR)
open AdS5CFT4.Perturbative.BargmannTransport (actual_adjoint inner_sum_left inner_sum_right)
open AdS5CFT4.Protected.TraceSplit (centerDeriv)
open scoped Classical ComplexConjugate
variable {N:ℕ} {κ:Type*}[Fintype κ]

def slotLower(a:κ)(e:Edge N)(G:PMulti N κ):PMulti N κ:=
 ∑f:Edge N,C (centerRows N e f)*pderiv (a,f) G

lemma slotTag_project_linear(a:κ)(e:Edge N):slotTag a (Traceless.project N (X e))=
 ∑f:Edge N,C (centerRows N e f)*X (a,f):=by
 rw [←center_sum_rows,lift_X,creation]
 simp only [map_sum,map_mul,slotTag_X]
 congr 1;funext f
 rw [show slotTag (N:=N) a (C (centerRows N e f))=C (centerRows N e f) by simp [slotTag]]

theorem slot_creation_adj(a:κ)(e:Edge N)(H G:PMulti N κ):
 Gaussian.inner (slotTag a (Traceless.project N (X e))*H) G=Gaussian.inner H (slotLower a e G):=by
 rw [slotTag_project_linear,sum_mul,inner_sum_left]
 simp_rw [mul_assoc,inner_scalarL,real_center_row,actual_adjoint,←inner_scalarR,←inner_sum_right]
 rfl

theorem slot_lower_product(a:κ)(S:Finset κ)(ha:a∈S)(e:Edge N)(H:PMulti N κ)(F:P N)
 (inactive:∀f:Edge N,pderiv (a,f) H=0):
 slotLower a e (H*multiSpread S F)=H*multiSpread S (projectedGradient e F):=by
 unfold slotLower projectedGradient
 simp_rw [pderiv_mul,inactive,zero_mul,zero_add,multi_spread_diff S a ha,map_sum,map_mul]
 rw [mul_sum]
 apply sum_congr rfl;intro f hf
 rw [show multiSpread (N:=N) S (C (centerRows N e f))=C (centerRows N e f) by simp [multiSpread]]
 ring

theorem slot_lower_spread(a:κ)(S:Finset κ)(ha:a∈S)(e:Edge N)(F:P N):
 slotLower a e (multiSpread S F)=multiSpread S (projectedGradient e F):=by
 simpa using slot_lower_product a S ha e (1:PMulti N κ) F (by intro f;simp)

lemma inactive_two_tags(a b c:κ)(hab:a≠b)(hac:a≠c)(H G:P N)(f:Edge N):
 pderiv (a,f) (slotTag b H*slotTag c G)=0:=by
 rw [pderiv_mul,slotTag_diff a b hab,slotTag_diff a c hac,zero_mul,mul_zero,add_zero]

lemma ground_pderiv(e:Edge N)(F:P N)(H:centerDeriv F=0):centerDeriv (pderiv e F)=0:=by
 have E:centerDeriv (pderiv e F)=pderiv e (centerDeriv F):=by
  unfold centerDeriv
  rw [map_sum]
  apply sum_congr rfl;intro i hi
  exact pderiv_comm _ _ _
 rw [E,H,map_zero]

#print axioms slot_creation_adj
#print axioms slot_lower_product
#print axioms ground_pderiv
end AdS5CFT4.Protected.OneBridge
