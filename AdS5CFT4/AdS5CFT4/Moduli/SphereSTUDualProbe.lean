import AdS5CFT4.Moduli.SphereSTUOneThermo
/-! Probe D3 wrapping the exterior round S³ in the one-charge
spherical STU uplift, at the charged pole μ₁²=1. The uplift
metric/F₅ ansatz is the physical input (CEJM + Cvetič et al.
hep-th/9903214 eqs.2.1,2.7,2.8). The chosen charge pole makes
the ten-dimensional external induced metric especially simple.
No claim about every internal latitude or probe backreaction. -/
noncomputable section
namespace AdS5CFT4.Moduli.SphereSTUDualProbe
open Real SphereSTUOne
open scoped BigOperators

def muSq(i:Fin 3):ℝ:=if i=0 then 1 else 0
def delta(q r:ℝ):ℝ:=∑i:Fin 3,X q r i*muSq i
def extWarp(q r:ℝ):ℝ:=sqrt (delta q r)
def fiberMetric(L q r:ℝ):ℝ:=L^2/(extWarp q r*X q r 0)
theorem delta_pole(q r:ℝ):delta q r=1/R q r^4:=by
  simp [delta,muSq,X,Fin.sum_univ_three]
theorem sqrt_delta(q r:ℝ):extWarp q r=1/R q r^2:=by
  unfold extWarp
  rw [delta_pole]
  apply (sqrt_eq_iff_eq_sq (by positivity [R_pos q r]) (by positivity [R_pos q r])).mpr
  field_simp [(R_pos q r).ne'] <;>ring

theorem measured_uplift{L m q r:ℝ}(qp:0≤q)(rp:0<r):
    extWarp q r*timeCoeff L m q r= -f L m q r/H q r ∧
    extWarp q r*radialCoeff L m q r=1/f L m q r ∧
    extWarp q r*radiusSq q r=r^2 ∧
    fiberMetric L q r=L^2*H q r:=by
  rw [sqrt_delta]
  have E:=R_six qp rp
  refine ⟨?_,?_,?_,?_⟩
  · unfold timeCoeff
    rw [←E]
    field_simp [(R_pos q r).ne'] <;>ring
  · unfold radialCoeff
    field_simp [(R_pos q r).ne'] <;>ring
  · unfold radiusSq
    field_simp [(R_pos q r).ne'] <;>ring
  · unfold fiberMetric X
    rw [sqrt_delta]
    simp
    rw [←E]
    field_simp [(R_pos q r).ne'] <;>ring

/-- Literal worldvolume pullback at fixed μ₁=1. The arbitrary
radial/time jet v and angular velocity ω enter the same time row. -/
def timePull(L q h r v ω:ℝ):ℝ:=
  extWarp q r*(timeCoeff L (mAt L q h) q r+radialCoeff L (mAt L q h) q r*v^2)+
  fiberMetric L q r*(ω+phi L q h r/L)^2
def induced(L q h r v ω:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=
  Matrix.diagonal ![timePull L q h r v ω,extWarp q r*radiusSq q r,
   extWarp q r*radiusSq q r,extWarp q r*radiusSq q r]
def velocityGap(L q h r v ω:ℝ):ℝ:=
  f L (mAt L q h) q r/H q r-v^2/f L (mAt L q h) q r-
    L^2*H q r*(ω+phi L q h r/L)^2

theorem induced_time{L q h r:ℝ}(qp:0≤q)(rp:0<r)(v ω:ℝ):
    timePull L q h r v ω= -velocityGap L q h r v ω:=by
  obtain ⟨T,D,S,F⟩:=measured_uplift (L:=L) (m:=mAt L q h) qp rp
  unfold timePull velocityGap
  rw [mul_add,←mul_assoc,D,T,F]
  ring

theorem induced_det{L q h r:ℝ}(qp:0≤q)(rp:0<r)(v ω:ℝ):
    -(induced L q h r v ω).det=r^6*velocityGap L q h r v ω:=by
  rw [induced,Matrix.det_diagonal,Fin.prod_univ_succ,Fin.prod_univ_succ,
    Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_zero]
  simp
  rw [induced_time qp rp,(measured_uplift (L:=L) (m:=mAt L q h) qp rp).2.2.1]
  ring

theorem original_DBI_sqrt{L q h r v ω:ℝ}(qp:0≤q)(rp:0<r)(V:0≤velocityGap L q h r v ω):
    sqrt (-(induced L q h r v ω).det)=r^3*sqrt (velocityGap L q h r v ω):=by
  rw [induced_det qp rp,sqrt_mul (by positivity),show r^6=(r^3)^2 by ring,sqrt_sq (pow_nonneg rp.le 3)]

#print axioms measured_uplift
#print axioms induced_det
#print axioms original_DBI_sqrt
end AdS5CFT4.Moduli.SphereSTUDualProbe
