import AdS5CFT4.Gauge.RNVaidyaDust
/-! Although the Maxwell part itself obeys NEC, it has zero
contraction along the radial principal null directions. Therefore
the total classical source also violates NEC whenever the external
charged null dust does. This is a genuine original stress
contraction, not a generic claim about charged geometries. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNVaidya
open Real AdS5CFT4.Moduli.Black AdS5CFT4.Moduli.Charge
open AdS5CFT4.Gauge.Vaidya Ix
def transverseNorm(p:Ix→ℝ):ℝ:=∑i:Fin 3,(p (x i))^2
theorem null_constraint(L r F:ℝ)(p:Ix→ℝ)(N:AdS5CFT4.Gauge.Vaidya.pair (metric L r F) p p=0):
    F*(p v)^2-2*p v*p Ix.r=(r^2/L^2)*transverseNorm p:=by
  unfold AdS5CFT4.Gauge.Vaidya.pair at N
  simp [sum5,metric,mul_ite,ite_mul] at N
  unfold transverseNorm
  simp [Fin.sum_univ_three] at N ⊢
  nlinarith
theorem true_maxwell_null(L r F e:ℝ)(p:Ix→ℝ)(N:AdS5CFT4.Gauge.Vaidya.pair (metric L r F) p p=0):
    AdS5CFT4.Gauge.Vaidya.pair (source L r F (electric e)) p p=(e^2*r^2/(2*L^2))*transverseNorm p:=by
  have Z:=null_constraint L r F p N
  unfold AdS5CFT4.Gauge.Vaidya.pair
  simp_rw [source_components]
  simp [sum5,sourceCoeff,mul_ite,ite_mul,Fin.sum_univ_three,transverseNorm] at *
  calc
    _=e^2/3*(F*(p v)^2-2*p v*p Ix.r)+(r^2*e^2/(6*L^2))*
      ((p (x 0))^2+(p (x 1))^2+(p (x 2))^2):=by ring
    _=_:=by rw [Z];ring
def totalSource(L G a dm da r F:ℝ)(i j:Ix):ℝ:=
  source L r F (electric (fluxE a r)) i j+8*Real.pi*G*stress G a dm da r i j
theorem total_null(L G a dm da r F:ℝ)(p:Ix→ℝ)(N:AdS5CFT4.Gauge.Vaidya.pair (metric L r F) p p=0):
    AdS5CFT4.Gauge.Vaidya.pair (totalSource L G a dm da r F) p p=
      ((fluxE a r)^2*r^2/(2*L^2))*transverseNorm p+8*Real.pi*G*amplitude G a dm da r*p v*p v:=by
  have E:AdS5CFT4.Gauge.Vaidya.pair (totalSource L G a dm da r F) p p=
      AdS5CFT4.Gauge.Vaidya.pair (source L r F (electric (fluxE a r))) p p+
      (8*Real.pi*G)*AdS5CFT4.Gauge.Vaidya.pair (stress G a dm da r) p p:=by
    unfold AdS5CFT4.Gauge.Vaidya.pair totalSource sum5
    simp [Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul,mul_add,add_mul]
    ring
  rw [E,true_maxwell_null _ _ _ _ _ N,stress_pair];ring
theorem total_NEC_iff {L G r:ℝ}(lp:0<L)(gp:0<G)(rp:0<r)(a dm da F:ℝ):
    (∀p:Ix→ℝ,AdS5CFT4.Gauge.Vaidya.pair (metric L r F) p p=0→0≤AdS5CFT4.Gauge.Vaidya.pair (totalSource L G a dm da r F) p p)↔
      2*a*da≤3*dm*r^2:=by
  rw [←sub_nonneg,←amplitude_nonneg_iff gp rp]
  constructor
  · intro H
    have N:=actual_outgoing_null L r F
    have R:=H (outgoing F) N
    rw [total_null _ _ _ _ _ _ _ _ N] at R
    simp [transverseNorm,outgoing] at R
    exact nonneg_of_mul_nonneg_right R (by positivity:0<8*Real.pi*G)
  · intro H p N
    rw [total_null _ _ _ _ _ _ _ _ N]
    have T:0≤transverseNorm p:=by unfold transverseNorm;positivity
    rw [show 8*Real.pi*G*amplitude G a dm da r*p v*p v=
      (8*Real.pi*G)*amplitude G a dm da r*(p v)^2 by ring]
    positivity
#print axioms true_maxwell_null
#print axioms total_NEC_iff
end AdS5CFT4.Gauge.RNVaidya
