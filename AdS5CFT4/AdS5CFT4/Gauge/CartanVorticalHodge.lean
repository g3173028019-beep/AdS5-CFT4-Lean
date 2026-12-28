import AdS5CFT4.Gauge.CartanVorticalResponse
/-! Full leading neutral EF radial Maxwell equation with all
independent 4-form slots. In ingoing coordinates the original
twice-raised normalizable response has one extra transverse
time component F^{vz}; its complementary star carries dr
already, so its actual derivative vanishes. This differs from
the diagonal static chart at the level of the original star. -/
noncomputable section
namespace AdS5CFT4.Gauge.CartanVortical
open Real AdS5CFT4.Gauge.CartanChiral
open AdS5CFT4.Moduli.Black (lapse)
theorem full_raised_response (L H ω r p:ℝ)(i j:Idx):
    raisedResponse L H ω r p i j=
      (L/r)^2*p*(ePair 0 4 i j+lapse L H r*ePair 1 4 i j):=by
  unfold raisedResponse
  simp_rw [rest_inverse]
  fin_cases i <;>fin_cases j <;>norm_num [Fin.sum_univ_succ,responseForm,ePair] <;>ring
/-- Ordered 3-form coefficient from the actual Hodge complement.
On the increasing triples 023 and 123 the respective signs are
+ and −; the latter does not contribute to radial d*. -/
def star023 (L H ω r p:ℝ):ℝ:=sqrt (-(restMatrix L H ω r).det)*raisedResponse L H ω r p 1 4
def star123 (L H ω r p:ℝ):ℝ:= -sqrt (-(restMatrix L H ω r).det)*raisedResponse L H ω r p 0 4
theorem star_pair {L H ω r p:ℝ}(lp:0<L)(rp:0<r):
    star023 L H ω r p=(r/L)*lapse L H r*p ∧ star123 L H ω r p= -(r/L)*p:=by
  constructor
  · exact actual_radial_flux lp rp
  · unfold star123
    rw [actual_rest_volume lp rp,full_raised_response]
    norm_num [ePair]
    field_simp [lp.ne',rp.ne'] <;>ring
def actualStar (L H ω r p:ℝ)(a b c:Idx):ℝ:=
  if a=0∧b=2∧c=3 then star023 L H ω r p
  else if a=1∧b=2∧c=3 then star123 L H ω r p
  else 0
/-- All ascending triple values: complement expression is only
nonzero on 023 and 123. Alternating extension is not needed for the
ascending four-form d* evaluation. -/
theorem other_complement_zero (L H ω r p:ℝ)(i j:Idx)
    (h1:¬(i=0∧j=4))(h2:¬(i=4∧j=0))(h3:¬(i=1∧j=4))(h4:¬(i=4∧j=1)):
    raisedResponse L H ω r p i j=0:=by
  rw [full_raised_response]
  simp [ePair,h1,h2,h3,h4]
def actualDStar (L H ω:ℝ)(p:ℝ→ℝ)(r:ℝ)(i:Idx):ℝ:=
  if i=4 then -deriv (fun u=>star023 L H ω u (p u)) r else
  if i=0 then deriv (fun u=>actualStar L H ω u (p u) 2 3 4) r else
  if i=2 then -deriv (fun u=>actualStar L H ω u (p u) 0 3 4) r else
  if i=3 then -deriv (fun u=>actualStar L H ω u (p u) 0 2 4) r else 0
theorem true_dstar (L H ω:ℝ)(p:ℝ→ℝ)(r:ℝ)(i:Idx):
    actualDStar L H ω p r i=if i=4 then -deriv (fun u=>radialFlux L H ω u (p u)) r else 0:=by
  fin_cases i <;>norm_num [actualDStar,actualStar,star023,radialFlux]
theorem all_leading_Maxwell {L H ω μ ν r:ℝ}(lp:0<L)(rp:0<r)(i:Idx):
    actualDStar L H ω (deriv (responsePotential L ω μ ν)) r i+
      wedgeSlots (exterior (electricA ω H μ) (rest r)) (exterior (electricA ω H ν) (rest r)) i=0:=by
  rw [true_dstar,actual_CS_product rp]
  by_cases h:i=4
  · simp only [h,ite_true]
    have A:=actual_radial_equation (ω:=ω) (μ:=μ) (ν:=ν) (H:=H) lp rp
    rw [actual_CS_product rp] at A
    change -deriv (physicalFlux L H ω μ ν) r+2*ω*deriv (fun u=>phi H μ u*phi H ν u) r=0
    simpa using A
  · simp [h]
#print axioms full_raised_response
#print axioms all_leading_Maxwell
end AdS5CFT4.Gauge.CartanVortical
