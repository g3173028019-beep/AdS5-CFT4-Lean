import AdS5CFT4.Gauge.SO6BoundaryWZTrace
/-! Actual local Wess--Zumino consistency for the canonical
consistent anomaly representative −Tr(dΛ∧C₃). The canonical
Tr(Λ dC₃) differs by the genuine exact form dTr(Λ C₃),
so the consistency is modulo a true boundary divergence.
All gauge parameters have their own commuting ordinary jets,
not an assumed algebra of anomaly coefficients. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO6CS.Boundary4
open AdS5CFT4.Gauge.SO6CS Matrix

def shiftedAnomaly(A:One)(P:Two)(L:One)(i j k l:Ix):ℂ:=
    -(w13 L (canonical3 A P) i j k l).trace
def shiftedAnomalyVariation(A:One)(P:Two)(B:One)(R:Two)(L:One)(i j k l:Ix):ℂ:=
    -(w13 L (variationCanonical3 A P B R) i j k l).trace
def gaugeAnomalyVariation(A:One)(P:Two)(Λ:Mat)(L:One)(LL:Two)(S:One)(i j k l:Ix):ℂ:=
    shiftedAnomalyVariation A P (gaugeDelta A Λ L) (gaugeDeltaJet A P Λ L LL) S i j k l

theorem actual_shifted_anomaly_variation {A:ℝ→One}{P:ℝ→Two}{B:One}{R:Two}{t:ℝ}
    (hA:∀i,Jet (fun z=>A z i) (B i) t)(hP:∀i j,Jet (fun z=>P z i j) (R i j) t)
    (L:One)(i j k l:Ix):
    HasDerivAt (fun z=>shiftedAnomaly (A z) (P z) L i j k l)
      (shiftedAnomalyVariation (A t) (P t) B R L i j k l) t:=by
  have Q(a:Ix):Jet (fun _:ℝ=>L a) 0 t:=by intro a' b';exact hasDerivAt_const _ _
  have D(a b c:Ix):Jet (fun z=>canonical3 (A z) (P z) a b c)
      (variationCanonical3 (A t) (P t) B R a b c) t:=
    actual_variationCanonical_jet hA hP a b c
  have J:=jet_sub
    (jet_add (jet_sub (jet_mul (Q i) (D j k l)) (jet_mul (Q j) (D i k l))) (jet_mul (Q k) (D i j l)))
    (jet_mul (Q l) (D i j k))
  simp only [zero_mul,zero_add] at J
  have E:HasDerivAt (fun z=>(w13 L (canonical3 (A z) (P z)) i j k l).trace)
      (w13 L (variationCanonical3 (A t) (P t) B R) i j k l).trace t:=by
    unfold w13 Matrix.trace Matrix.diag
    exact HasDerivAt.fun_sum (u:=Finset.univ) (fun a _=>J a a)
  exact E.neg

theorem actual_canonical_shift(A:One)(P:Two)(Q:Three)(Λ:Mat)(L:One)(i j k l:Ix):
    (Λ*canonical4 A P Q i j k l).trace=
      shiftedAnomaly A P L i j k l+
      (exterior3 (lambdaThreeJet Λ L (canonical3 A P) (canonical3Jet A P Q)) i j k l).trace:=by
  rw [exterior_lambda_product,Matrix.trace_add]
  unfold shiftedAnomaly canonical4
  ring

def wzPrimitive(A L S:One):Three:=w21 (w11 L S-w11 S L) A
def wzPrimitiveJet(A L S:One)(P LL SS:Two):Ix→Three:=
    jet21 (w11 L S-w11 S L) A (jet11 L S LL SS-jet11 S L SS LL) P

theorem actual_WZ_primitive_jet {A L S:ℝ→One}{P LL SS:Two}{a:Ix}{t:ℝ}
    (hA:∀i,Jet (fun z=>A z i) (P a i) t)
    (hL:∀i,Jet (fun z=>L z i) (LL a i) t)
    (hS:∀i,Jet (fun z=>S z i) (SS a i) t)(i j k:Ix):
    Jet (fun z=>wzPrimitive (A z) (L z) (S z) i j k)
      (wzPrimitiveJet (A t) (L t) (S t) P LL SS a i j k) t:=by
  have E(i j:Ix):Jet (fun z=>(w11 (L z) (S z)-w11 (S z) (L z)) i j)
      ((jet11 (L t) (S t) LL SS-jet11 (S t) (L t) SS LL) a i j) t:=
    jet_sub (actual_jet11 hL hS i j) (actual_jet11 hS hL i j)
  exact actual_jet21 E hA i j k

theorem actual_WZ_primitive_exterior(A L S:One)(P LL SS:Two)
    (hL:∀i j,LL i j=LL j i)(hS:∀i j,SS i j=SS j i)(i j k l:Ix):
    exterior3 (wzPrimitiveJet A L S P LL SS) i j k l=
      w22 (w11 L S) (da P) i j k l-w22 (w11 S L) (da P) i j k l:=by
  have L0:da LL=0:=by funext a b;unfold da;rw [hL a b,sub_self];rfl
  have S0:da SS=0:=by funext a b;unfold da;rw [hS a b,sub_self];rfl
  have D:exterior2 (jet11 L S LL SS-jet11 S L SS LL)=0:=by
    funext a b c
    unfold exterior2
    simp only [Pi.sub_apply]
    rw [show (jet11 L S LL SS a b c-jet11 S L SS LL a b c)-
      (jet11 L S LL SS b a c-jet11 S L SS LL b a c)+
      (jet11 L S LL SS c a b-jet11 S L SS LL c a b)=
      exterior2 (jet11 L S LL SS) a b c-exterior2 (jet11 S L SS LL) a b c by
        unfold exterior2;abel,
      exterior_leibniz11,exterior_leibniz11,L0,S0]
    simp [w21,w12]
  unfold wzPrimitiveJet
  rw [exterior_leibniz21,D]
  simp [w31,w22,Pi.sub_apply,sub_mul]
  abel

theorem actual_local_WZ_consistency(A:One)(P:Two)(Λ Sigma:Mat)(L S:One)(LL SS:Two)
    (hL:∀i j,LL i j=LL j i)(hS:∀i j,SS i j=SS j i)(i j k l:Ix):
    gaugeAnomalyVariation A P Λ L LL S i j k l-
      gaugeAnomalyVariation A P Sigma S SS L i j k l-
      shiftedAnomaly A P (paramCommDerivative Λ Sigma L S) i j k l=
      (exterior3 (wzPrimitiveJet A L S P LL SS) i j k l).trace:=by
  have V(A':One)(P':Two)(Λ':Mat)(L':One)(LL':Two)(h':∀i j,LL' i j=LL' j i):
      variationCanonical3 A' P' (gaugeDelta A' Λ' L') (gaugeDeltaJet A' P' Λ' L' LL')=
        (fun a b c=>comm (canonical3 A' P' a b c) Λ')+gaugeInhom A' P' L':=by
    funext a b c
    exact actual_gauge_canonical_variation A' P' Λ' L' LL' h' a b c
  unfold gaugeAnomalyVariation shiftedAnomalyVariation shiftedAnomaly
  rw [V A P Λ L LL hL,V A P Sigma S SS hS]
  simp only [w13_add,Matrix.trace_add]
  have H:=trace_homogeneous_cancels (canonical3 A P) Λ Sigma L S i j k l
  have N:=trace_inhom_difference A P L S i j k l
  rw [actual_WZ_primitive_exterior A L S P LL SS hL hS]
  linear_combination H+N
#print axioms actual_shifted_anomaly_variation
#print axioms actual_canonical_shift
#print axioms actual_WZ_primitive_jet
#print axioms actual_local_WZ_consistency
end AdS5CFT4.Gauge.SO6CS.Boundary4
