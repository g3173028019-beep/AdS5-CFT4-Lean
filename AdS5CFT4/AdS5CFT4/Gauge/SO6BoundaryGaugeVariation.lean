import AdS5CFT4.Gauge.SO6BoundaryCanonicalDescent
/-! Canonical 3-form gauge variation, split into its true
homogeneous commutator and the inhomogeneous derivative
terms. Gauge parameters are distinct local matrices with
commuting ordinary second derivatives. This is the physical
component input for the local Wess--Zumino consistency test. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO6CS.Boundary4
open AdS5CFT4.Gauge.SO6CS Matrix

def paramCommDerivative(Λ Sigma:Mat)(dΛ dSigma:One):One:=fun i=>
    comm (dΛ i) Sigma+comm Λ (dSigma i)
theorem actual_gauge_bracket(A:One)(Λ Sigma:Mat)(dΛ dSigma:One)(i:Ix):
    comm (gaugeDelta A Λ dΛ i) Sigma-comm (gaugeDelta A Sigma dSigma i) Λ=
      gaugeDelta A (comm Λ Sigma) (paramCommDerivative Λ Sigma dΛ dSigma) i:=by
  unfold gaugeDelta paramCommDerivative comm
  noncomm_ring

theorem actual_da_gauge(A:One)(P:Two)(Λ:Mat)(L:One)(LL:Two)
    (sym:∀i j,LL i j=LL j i)(i j:Ix):
    da (gaugeDeltaJet A P Λ L LL) i j=
      comm (da P i j) Λ-w11 A L i j-w11 L A i j:=by
  unfold da gaugeDeltaJet comm w11
  rw [sym i j]
  noncomm_ring

def variationCube(A B:One):Three:=w12 B (a2 A)+w12 A (w11 B A+w11 A B)
def variationCanonical3(A:One)(P:Two)(B:One)(R:Two):Three:=
    w12 B (da P)+w12 A (da R)+(1/2:ℂ)•variationCube A B

theorem actual_variationCube_jet {A:ℝ→One}{B:One}{t:ℝ}
    (hA:∀i,Jet (fun z=>A z i) (B i) t)(i j k:Ix):
    Jet (fun z=>a3 (A z) i j k) (variationCube (A t) B i j k) t:=by
  have H(j k:Ix):Jet (fun z=>a2 (A z) j k) ((w11 B (A t)+w11 (A t) B) j k) t:=by
    have J:=jet_sub (jet_mul (hA j) (hA k)) (jet_mul (hA k) (hA j))
    unfold a2 w11
    convert J using 1 <;> simp only [Pi.add_apply] <;> abel
  have J:=jet_add (jet_sub (jet_mul (hA i) (H j k)) (jet_mul (hA j) (H i k))) (jet_mul (hA k) (H i j))
  unfold a3 variationCube w12
  simp only [Pi.add_apply, mul_add]
  convert J using 1 <;> simp only [Pi.add_apply, mul_add] <;> abel

theorem actual_variationCanonical_jet {A:ℝ→One}{P:ℝ→Two}{B:One}{R:Two}{t:ℝ}
    (hA:∀i,Jet (fun z=>A z i) (B i) t)(hP:∀i j,Jet (fun z=>P z i j) (R i j) t)(i j k:Ix):
    Jet (fun z=>canonical3 (A z) (P z) i j k) (variationCanonical3 (A t) (P t) B R i j k) t:=by
  have D(i j:Ix):Jet (fun z=>da (P z) i j) (da R i j) t:=jet_sub (hP i j) (hP j i)
  have J:=jet_add (jet_sub (jet_mul (hA i) (D j k)) (jet_mul (hA j) (D i k))) (jet_mul (hA k) (D i j))
  have H:Jet (fun z=>w12 (A z) (da (P z)) i j k)
      (w12 B (da (P t)) i j k+w12 (A t) (da R) i j k) t:=by
    unfold w12
    convert J using 1 <;> abel
  exact jet_add H (jet_scale (actual_variationCube_jet hA i j k) (1/2))

def gaugeInhom(A:One)(P:Two)(L:One):Three:=w12 L (da P)+(1/2:ℂ)•
    (w12 L (a2 A)-w12 A (w11 L A)-w12 A (w11 A L))

theorem actual_gauge_cube(A:One)(Λ:Mat)(L:One)(i j k:Ix):
    variationCube A (gaugeDelta A Λ L) i j k=
      comm (a3 A i j k) Λ+w12 L (a2 A) i j k+w12 A (w11 L A) i j k+w12 A (w11 A L) i j k:=by
  unfold variationCube gaugeDelta comm a3 a2 w12 w11
  simp only [Pi.add_apply,mul_add,add_mul]
  noncomm_ring

theorem actual_gauge_ADA(A:One)(P:Two)(Λ:Mat)(L:One)(LL:Two)
    (sym:∀i j,LL i j=LL j i)(i j k:Ix):
    w12 (gaugeDelta A Λ L) (da P) i j k+w12 A (da (gaugeDeltaJet A P Λ L LL)) i j k=
      comm (w12 A (da P) i j k) Λ+w12 L (da P) i j k-
        w12 A (w11 L A) i j k-w12 A (w11 A L) i j k:=by
  have E:da (gaugeDeltaJet A P Λ L LL)=fun a b=>comm (da P a b) Λ-w11 A L a b-w11 L A a b:=by
    funext a b
    exact actual_da_gauge A P Λ L LL sym a b
  rw [E]
  unfold w12 w11 gaugeDelta comm
  noncomm_ring

theorem actual_gauge_canonical_variation(A:One)(P:Two)(Λ:Mat)(L:One)(LL:Two)
    (sym:∀i j,LL i j=LL j i)(i j k:Ix):
    variationCanonical3 A P (gaugeDelta A Λ L) (gaugeDeltaJet A P Λ L LL) i j k=
      comm (canonical3 A P i j k) Λ+gaugeInhom A P L i j k:=by
  unfold variationCanonical3 canonical3 gaugeInhom
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply]
  rw [actual_gauge_ADA A P Λ L LL sym,actual_gauge_cube]
  unfold comm
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,smul_add,smul_sub]
  module
#print axioms actual_gauge_bracket
#print axioms actual_variationCanonical_jet
#print axioms actual_gauge_canonical_variation
end AdS5CFT4.Gauge.SO6CS.Boundary4
