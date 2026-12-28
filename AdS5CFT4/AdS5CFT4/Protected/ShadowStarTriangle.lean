import AdS5CFT4.Protected.ShadowStarInversion

/-! Exact absolutely convergent real-weight Riesz star–triangle
in genuine boundary dimension n. The original spatial integral,
inversion Jacobian, two-point convolution and symmetric Gamma
coefficient are independent physical ingredients. -/
noncomputable section
namespace AdS5CFT4.Protected.Shadow
open Real MeasureTheory Set Filter EuclideanGeometry
open AdS5CFT4.Protected.Witten (E)
open scoped Topology
variable {n:ℕ}[Nonempty (Fin n)]

def starCoeff(n:ℕ)(a b c:ℝ):ℝ:=π^((n:ℝ)/2)*
  (Real.Gamma ((n:ℝ)/2-a)*Real.Gamma ((n:ℝ)/2-b)*Real.Gamma ((n:ℝ)/2-c))/
    (Real.Gamma a*Real.Gamma b*Real.Gamma c)
def starEdges(a b c:ℝ)(p q r:E n):ℝ:=
  (dist q r)^(-2*((n:ℝ)/2-a))*(dist r p)^(-2*((n:ℝ)/2-b))*(dist p q)^(-2*((n:ℝ)/2-c))
lemma conv_star_coeff(a b c:ℝ)(hb:0<b)(hc:0<c)(hB:b<(n:ℝ)/2)(hC:c<(n:ℝ)/2)(hS:a<(n:ℝ)/2)(hs:a+b+c=(n:ℝ)):
    convCoeff n b c=starCoeff n a b c:=by
  rw [coeff_gamma b c hb hc hB hC (by linarith)]
  unfold starCoeff excess
  rw [show b+c-(n:ℝ)/2=(n:ℝ)/2-a by linarith,show (n:ℝ)-b-c=a by linarith]
  ring
lemma edge_pull(a b c:ℝ)(p q r:E n)(hpq:p≠q)(hpr:p≠r)(hqr:q≠r)(hs:a+b+c=(n:ℝ)):
    ((dist q p)^(-2*b)*(dist r p)^(-2*c))*
      (dist (inv p q) (inv p r))^(-2*excess n b c)=starEdges a b c p q r:=by
  have Q:0<dist q p:=dist_pos.mpr hpq.symm
  have R:0<dist r p:=dist_pos.mpr hpr.symm
  have U:0<dist q r:=dist_pos.mpr hqr
  have D:=dist_inversion_inversion hpq.symm hpr.symm (1:ℝ)
  change dist (inv p q) (inv p r)=1^2/(dist q p*dist r p)*dist q r at D
  rw [D,one_pow,mul_rpow (by positivity) U.le,div_rpow (by positivity) (by positivity),
    one_rpow,mul_rpow Q.le R.le,one_div,mul_inv_rev,←Real.rpow_neg Q.le,←Real.rpow_neg R.le]
  have Hb : -2*b+-(-2*excess n b c)=-2*((n:ℝ)/2-c):=by unfold excess;ring
  have Hc : -2*c+-(-2*excess n b c)=-2*((n:ℝ)/2-b):=by unfold excess;ring
  unfold starEdges
  rw [dist_comm p q]
  calc _=((dist q p)^(-2*b)*(dist q p)^(-(-2*excess n b c)))*
      ((dist r p)^(-2*c)*(dist r p)^(-(-2*excess n b c)))*
      (dist q r)^(-2*excess n b c):=by ring
       _=_:=by
         rw [←Real.rpow_add Q,←Real.rpow_add R,Hb,Hc,show excess n b c=(n:ℝ)/2-a by unfold excess;linarith]
         ring
theorem actual_star_triangle(a b c:ℝ)(ha:0<a)(hb:0<b)(hc:0<c)
    (hA:a<(n:ℝ)/2)(hB:b<(n:ℝ)/2)(hC:c<(n:ℝ)/2)(hs:a+b+c=(n:ℝ))
    (p q r:E n)(hpq:p≠q)(hpr:p≠r)(hqr:q≠r):
    (∫x:E n,tripleRiesz a b c p q r x)=starCoeff n a b c*starEdges a b c p q r:=by
  have H:inv p q≠inv p r:=fun E=>hqr (inversion_injective p one_ne_zero E)
  rw [inversion_pull p (tripleRiesz a b c p q r)]
  have I:(∫x:E n,(1/dist x p^(2*n))*tripleRiesz a b c p q r (inv p x))=
      ∫x:E n,((dist q p)^(-2*b)*(dist r p)^(-2*c))*pairRiesz b c (inv p q) (inv p r) x:=by
    apply integral_congr_ae
    filter_upwards [volume.ae_ne p] with x hx
    exact inverted_triple a b c hs p q r x hpq hpr hx
  rw [I,integral_const_mul,actual_riesz_convolution b c hb hc hB hC (by linarith) (inv p q) (inv p r) H,
    conv_star_coeff a b c hb hc hB hC hA hs]
  rw [show ((dist q p)^(-2*b)*(dist r p)^(-2*c))*(starCoeff n a b c*(dist (inv p q) (inv p r))^(-2*excess n b c))=
    starCoeff n a b c*(((dist q p)^(-2*b)*(dist r p)^(-2*c))*(dist (inv p q) (inv p r))^(-2*excess n b c)) by ring,
    edge_pull a b c p q r hpq hpr hqr hs]
theorem actual_star_L1(a b c:ℝ)(ha:0<a)(hb:0<b)(hc:0<c)
    (hA:a<(n:ℝ)/2)(hB:b<(n:ℝ)/2)(hC:c<(n:ℝ)/2)(hs:a+b+c=(n:ℝ))
    (p q r:E n)(hpq:p≠q)(hpr:p≠r)(hqr:q≠r):
    Integrable (tripleRiesz a b c p q r):=by
  apply Integrable.of_integral_ne_zero
  rw [actual_star_triangle a b c ha hb hc hA hB hC hs p q r hpq hpr hqr]
  unfold starCoeff starEdges
  have P:0<Real.Gamma ((n:ℝ)/2-a):=Gamma_pos_of_pos (sub_pos.mpr hA)
  have Q:0<Real.Gamma ((n:ℝ)/2-b):=Gamma_pos_of_pos (sub_pos.mpr hB)
  have R:0<Real.Gamma ((n:ℝ)/2-c):=Gamma_pos_of_pos (sub_pos.mpr hC)
  have A:0<Real.Gamma a:=Gamma_pos_of_pos ha
  have B:0<Real.Gamma b:=Gamma_pos_of_pos hb
  have C:0<Real.Gamma c:=Gamma_pos_of_pos hc
  have H:0<dist q r:=dist_pos.mpr hqr
  have J:0<dist r p:=dist_pos.mpr hpr.symm
  have K:0<dist p q:=dist_pos.mpr hpq
  positivity
#print axioms actual_star_triangle
#print axioms actual_star_L1
end AdS5CFT4.Protected.Shadow
