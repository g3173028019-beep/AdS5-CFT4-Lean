import AdS5CFT4.Gauge.SO6BoundaryBZJet
import AdS5CFT4.Gauge.SO6CSGaugeJet
/-! Exact local representative change from the previously
derived five-dimensional consistent CS descent to the usual
canonical four-dimensional consistent anomaly. Its difference
is the literal ordinary exterior derivative of Tr(Λ BZ₃),
not an asserted equality of scheme-dependent currents. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO6CS.Boundary4
open AdS5CFT4.Gauge.SO6CS Matrix

theorem bz3_word_form(A:One)(P:Two):
    bz3 A P=w12 A (da P)+w21 (da P) A+(3/2:ℂ)•a3 A:=by
  have E:F A P=da P+a2 A:=by funext i j;exact curvature_wedge A P i j
  funext i j k
  unfold bz3
  rw [E]
  have L:w12 A (da P+a2 A) i j k=w12 A (da P) i j k+a3 A i j k:=by
    unfold a3 w12
    simp only [Pi.add_apply,mul_add]
    abel
  have R:w21 (da P+a2 A) A i j k=w21 (da P) A i j k+a3 A i j k:=by
    rw [←assoc_cube]
    unfold w21
    simp only [Pi.add_apply,add_mul]
    abel
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply]
  rw [L,R]
  module

def theta4(A B:One)(P:Two):Ix→Ix→Ix→Ix→ℂ:=fun i j k l=>
    (w22 (w11 A B) (da P) i j k l+w31 (w12 A (da P)) B i j k l+
      (3/2:ℂ)•w31 (a3 A) B i j k l).trace

theorem actual_theta_BZ(A B:One)(P:Two)(i j k l:Ix):
    theta4 A B P i j k l= -(w13 B (bz3 A P) i j k l).trace:=by
  have E:(w22 (w11 A B) (da P) i j k l).trace= -(w13 B (w21 (da P) A) i j k l).trace:=by
    calc _=(w13 A (w12 B (da P)) i j k l).trace:=by rw [assoc_112]
         _= -(w31 (w12 B (da P)) A i j k l).trace:=by rw [trace_switch,neg_neg]
         _=_:=by rw [←assoc_121]
  -- The first cyclic rotation is equivalently obtained directly from trace_switch.
  unfold theta4
  rw [bz3_word_form,w13_add,w13_add,w13_scale]
  simp only [Matrix.trace_add,Matrix.trace_smul,smul_eq_mul]
  rw [E,trace_switch B (w12 A (da P)),trace_switch B (a3 A)]
  ring

def lambdaThree(Λ:Mat)(C:Three):Three:=fun i j k=>Λ*C i j k
def lambdaThreeJet(Λ:Mat)(dΛ:One)(C:Three)(D:Ix→Three):Ix→Three:=fun a i j k=>
    dΛ a*C i j k+Λ*D a i j k

theorem lambdaThree_actualJet {Λ:ℝ→Mat}{C:ℝ→Three}{dΛ:One}{D:Ix→Three}{t:ℝ}{a:Ix}
    (hΛ:Jet Λ (dΛ a) t)(hC:∀i j k,Jet (fun z=>C z i j k) (D a i j k) t)(i j k:Ix):
    Jet (fun z=>lambdaThree (Λ z) (C z) i j k)
      (lambdaThreeJet (Λ t) dΛ (C t) D a i j k) t:=jet_mul hΛ (hC i j k)

theorem exterior_lambda_product(Λ:Mat)(dΛ:One)(C:Three)(D:Ix→Three)(i j k l:Ix):
    exterior3 (lambdaThreeJet Λ dΛ C D) i j k l=
      w13 dΛ C i j k l+Λ*exterior3 D i j k l:=by
  unfold exterior3 lambdaThreeJet w13
  noncomm_ring

theorem trace_lambda_covariant(A:One)(Λ:Mat)(dΛ:One)(C:Three)(D:Ix→Three)(i j k l:Ix):
    (w13 (gaugeDelta A Λ dΛ) C i j k l+Λ*covariant3 A C D i j k l).trace=
      (exterior3 (lambdaThreeJet Λ dΛ C D) i j k l).trace:=by
  rw [actual_covariant_boundary3,exterior_lambda_product]
  have E:w13 (gaugeDelta A Λ dΛ) C i j k l+Λ*(exterior3 D i j k l+w13 A C i j k l+w31 C A i j k l)=
    w13 dΛ C i j k l+Λ*exterior3 D i j k l+
      (w13 A (lambdaThree Λ C) i j k l+w31 (lambdaThree Λ C) A i j k l):=by
    unfold w13 w31 lambdaThree gaugeDelta comm
    noncomm_ring
  rw [E]
  simp only [Matrix.trace_add,trace_switch A (lambdaThree Λ C),add_neg_cancel,add_zero]

def oldDescent4(A:One)(P:Two)(Λ:Mat)(dΛ:One)(i j k l:Ix):ℂ:=
    3*(Λ*w22 (F A P) (F A P) i j k l).trace-theta4 A (gaugeDelta A Λ dΛ) P i j k l

theorem actual_canonical_descent(A:One)(P:Two)(Q:Three)(sym:∀i j k,Q i j k=Q j i k)
    (Λ:Mat)(dΛ:One)(i j k l:Ix):
    oldDescent4 A P Λ dΛ i j k l=(Λ*canonical4 A P Q i j k l).trace+
      (exterior3 (lambdaThreeJet Λ dΛ (bz3 A P) (bz3Jet A P Q)) i j k l).trace:=by
  unfold oldDescent4
  rw [actual_theta_BZ,sub_neg_eq_add,←trace_lambda_covariant A]
  rw [actual_Bardeen_Zumino A P Q sym]
  simp only [Matrix.mul_sub,Matrix.mul_smul,Matrix.trace_add,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul]
  ring
#print axioms actual_theta_BZ
#print axioms trace_lambda_covariant
#print axioms actual_canonical_descent
end AdS5CFT4.Gauge.SO6CS.Boundary4
