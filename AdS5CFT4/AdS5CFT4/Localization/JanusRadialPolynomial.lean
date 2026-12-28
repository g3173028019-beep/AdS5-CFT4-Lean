import AdS5CFT4.Localization.JanusComplexMoments
import AdS5CFT4.Localization.TTStarLaguerreTower
/-! Actual finite polynomial insertions across the two-hemisphere
Janus Gaussian: arbitrary polynomial radial sources, and the
independently Gram-normal-ordered same-side Laguerre tower. Both
laws are integrated in the original complex-width measure, with
no power-series differentiation under an unbounded local source. -/
open Polynomial Finset MeasureTheory
open scoped BigOperators
noncomputable section
namespace AdS5CFT4.Localization.JanusRadialCorrelation
open JanusGaugeFrame TTStarRadialMeasure TTStarLaguerreTower

def polyIntegrand{N:ℕ}(b:ℂ)(p:ℂ[X])(u:SU N):ℂ:=
  p.eval ((‖u‖^2:ℝ):ℂ)*Complex.exp (-b*((‖u‖^2:ℝ):ℂ))
lemma poly_expansion{N:ℕ}(b:ℂ)(p:ℂ[X])(u:SU N):
    polyIntegrand b p u=∑k∈range (p.natDegree+1),p.coeff k*integrand k b u:=by
  unfold polyIntegrand integrand
  conv_lhs=>rw [p.as_sum_range_C_mul_X_pow]
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,sum_mul]
  apply sum_congr rfl;intro k _;ring
theorem poly_L1{N:ℕ}(N0:1<N){b:ℂ}(B:0<b.re)(p:ℂ[X]):
    Integrable (polyIntegrand (N:=N) b p) volume:=by
  rw [show polyIntegrand (N:=N) b p=(fun u↦∑k∈range (p.natDegree+1),p.coeff k*integrand k b u) by
    funext u;exact poly_expansion b p u]
  exact integrable_finsetSum _ (fun k _↦(moment_integrable N0 k B).const_mul _)

def read{N:ℕ}(N0:1<N){b:ℂ}(B:0<b.re):ℂ[X] →ₗ[ℂ] ℂ where
  toFun p:=(∫u:SU N,polyIntegrand b p u)/Z N b
  map_add' p q:=by
    have E:(fun u:SU N↦polyIntegrand b (p+q) u)=fun u↦polyIntegrand b p u+polyIntegrand b q u:=by
      funext u;unfold polyIntegrand;rw [eval_add,add_mul]
    simp only [E]
    rw [integral_add (poly_L1 N0 B p) (poly_L1 N0 B q),add_div]
  map_smul' c p:=by
    have E:(fun u:SU N↦polyIntegrand b (c •p) u)=fun u↦c*polyIntegrand b p u:=by
      funext u;unfold polyIntegrand;rw [eval_smul];simp [smul_eq_mul,mul_assoc]
    simp only [E,integral_const_mul,smul_eq_mul,RingHom.id_apply,mul_div_assoc]
theorem read_power{N:ℕ}(N0:1<N){b:ℂ}(B:0<b.re)(k:ℕ):
    read N0 B (X^k)=(rising (shape N) k:ℂ)/b^k:=by
  change (∫u:SU N,polyIntegrand b (X^k) u)/Z N b=_
  simp only [polyIntegrand,eval_pow,eval_X]
  exact normalized_moment N0 k B

def sidePoly(N n:ℕ)(y:ℝ):ℂ[X]:=
  ∑j∈range (n+1),C (((P (shape N) n).coeff j:ℝ):ℂ)*C ((y:ℂ)^j)*X^j
theorem side_eval(N n:ℕ)(y:ℝ)(x:ℂ):
    (sidePoly N n y).eval x=((P (shape N) n).map Complex.ofRealHom).eval ((y:ℂ)*x):=by
  have E:P (shape N) n=∑j∈range (n+1),C ((P (shape N) n).coeff j)*X^j:=by
    conv_lhs=>rw [(P (shape N) n).as_sum_range_C_mul_X_pow]
    rw [degree]
  rw [E]
  simp only [sidePoly,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow,Polynomial.map_X,
    eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,mul_pow]
  apply sum_congr rfl;intro j _
  change ((P (shape N) n).coeff j:ℂ)*(y:ℂ)^j*x^j=_
  simp [mul_assoc]

def crossTower{N:ℕ}(N0:1<N){b:ℂ}(B:0<b.re)(yL yR:ℝ)(m n:ℕ):ℂ:=
  read N0 B (sidePoly N m yL * sidePoly N n yR)
theorem cross_actual{N:ℕ}(N0:1<N){b:ℂ}(B:0<b.re)(yL yR:ℝ)(m n:ℕ):
    crossTower N0 B yL yR m n=
      (∫u:SU N,((P (shape N) m).map Complex.ofRealHom).eval ((yL:ℂ)*(‖u‖^2:ℝ))*
        ((P (shape N) n).map Complex.ofRealHom).eval ((yR:ℂ)*(‖u‖^2:ℝ))*
        Complex.exp (-b*((‖u‖^2:ℝ):ℂ)))/Z N b:=by
  unfold crossTower
  change (∫u:SU N,polyIntegrand b (sidePoly N m yL*sidePoly N n yR) u)/Z N b=_
  simp_rw [polyIntegrand,eval_mul,side_eval]

theorem cross_coefficients{N:ℕ}(N0:1<N){b:ℂ}(B:0<b.re)(yL yR:ℝ)(m n:ℕ):
    crossTower N0 B yL yR m n=
      ∑j∈range (m+1),∑l∈range (n+1),
        ((P (shape N) m).coeff j:ℂ)*((P (shape N) n).coeff l:ℂ)*(yL:ℂ)^j*(yR:ℂ)^l*
          (rising (shape N) (j+l):ℂ)/b^(j+l):=by
  unfold crossTower sidePoly
  rw [sum_mul,map_sum]
  apply sum_congr rfl;intro j _
  rw [mul_sum,map_sum]
  apply sum_congr rfl;intro l _
  let a:ℂ:=((P (shape N) m).coeff j:ℂ)*(yL:ℂ)^j
  let c:ℂ:=((P (shape N) n).coeff l:ℂ)*(yR:ℂ)^l
  have E:(C ((P (shape N) m).coeff j:ℂ)*C ((yL:ℂ)^j)*X^j)*
       (C ((P (shape N) n).coeff l:ℂ)*C ((yR:ℂ)^l)*X^l)=(a*c) • X^(j+l):=by
    unfold a c
    simp only [Polynomial.smul_eq_C_mul,pow_add,map_mul]
    ring
  rw [E,map_smul,smul_eq_mul,read_power]
  unfold a c
  ring
#print axioms poly_L1
#print axioms cross_actual
#print axioms cross_coefficients
end AdS5CFT4.Localization.JanusRadialCorrelation
