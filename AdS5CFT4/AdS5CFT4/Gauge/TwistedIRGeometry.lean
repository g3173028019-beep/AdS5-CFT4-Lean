import AdS5CFT4.Gauge.TwistedMagneticAttractor
/-! Selected actual five-dimensional STU radial wall with curved
compact hyperbolic surface, proper radial r, Lorentzian two-plane,
and variable surface size W exp(2U). Fixed magnetic flux through
the same coordinate two-form is kept independent of U. Both radial
and angular partials of the original metric are retained. -/
noncomputable section
namespace AdS5CFT4.Gauge.TwistedMagnetic.IR
open Matrix Real
open scoped BigOperators
abbrev Ix:=Fin 3 ⊕ Fin 2
def bdiag(A:ℝ)(i:Fin 3):ℝ:=if i=0 then 1 else if i=1 then -Real.exp (2*A) else Real.exp (2*A)
def area(W U:ℝ):ℝ:=W*Real.exp (2*U)
def metric(W:ℝ)(A U:ℝ→ℝ)(r y:ℝ)(i j:Ix):ℝ:=
  match i,j with
  | .inl i,.inl j=>if i=j then bdiag (A r) i else 0
  | .inr i,.inr j=>hg (area W (U r)) y i j
  | _,_=>0
def invMetric(W:ℝ)(A U:ℝ→ℝ)(r y:ℝ)(i j:Ix):ℝ:=
  match i,j with
  | .inl i,.inl j=>if i=j then (bdiag (A r) i)⁻¹ else 0
  | .inr i,.inr j=>hi (area W (U r)) y i j
  | _,_=>0
def pder (i:Ix)(f:ℝ→ℝ→ℝ)(r y:ℝ):ℝ:=match i with
  | .inl i=>if i=0 then deriv (fun t=>f t y) r else 0
  | .inr i=>if i=1 then deriv (f r) y else 0
theorem bdiag_ne(A:ℝ)(i:Fin 3):bdiag A i≠0:=by
  fin_cases i <;>norm_num [bdiag,Real.exp_ne_zero]
theorem area_pos {W:ℝ}(hw:0<W)(U:ℝ):0<area W U:=by unfold area;positivity
theorem actual_inverse {W r y:ℝ}(hw:0<W)(hy:0<y)(A U:ℝ→ℝ)(i j:Ix):
    (∑k:Ix,invMetric W A U r y i k*metric W A U r y k j)=if i=j then 1 else 0:=by
  rcases i with i|i <;>rcases j with j|j <;>simp [invMetric,metric,Fintype.sum_sum_type]
  · by_cases e:i=j
    · subst j;simp [ite_mul,mul_ite,bdiag_ne]
    · simp [ite_mul,mul_ite,e,Ne.symm e]
  · simpa [Fin.sum_univ_two] using inverse_hyperbolic (area_pos hw (U r)) hy i j
def bSlope(dA:ℝ)(i:Fin 3):ℝ:=if i=0 then 0 else dA
theorem actual_radial_bdiag {A:ℝ→ℝ}{r dA:ℝ}(d:HasDerivAt A dA r)(i:Fin 3):
    HasDerivAt (fun t=>bdiag (A t) i) (2*bdiag (A r) i*bSlope dA i) r:=by
  have E:HasDerivAt (fun t=>Real.exp (2*A t)) (Real.exp (2*A r)*(2*dA)) r:=(d.const_mul 2).exp
  fin_cases i
  · norm_num [bdiag,bSlope,hasDerivAt_const]
  · norm_num [bdiag,bSlope]
    convert E.neg using 1 <;>ring
  · norm_num [bdiag,bSlope]
    convert E using 1 <;>ring
theorem actual_radial_hg(W y:ℝ){U:ℝ→ℝ}{r dU:ℝ}(d:HasDerivAt U dU r)(i j:Fin 2):
    HasDerivAt (fun t=>hg (area W (U t)) y i j) (2*hg (area W (U r)) y i j*dU) r:=by
  by_cases e:i=j
  · subst j
    unfold hg area
    simp only [eq_self_iff_true,if_true]
    apply (((d.const_mul 2).exp.const_mul W).div_const (y^2)).congr_deriv
    ring
  · simp [hg,e,hasDerivAt_const]
def radialMetricJet(W A U dA dU y:ℝ)(i j:Ix):ℝ:=match i,j with
  | .inl i,.inl j=>if i=j then 2*bdiag A i*bSlope dA i else 0
  | .inr i,.inr j=>2*hg (area W U) y i j*dU
  | _,_=>0
def surfaceMetricJet(W U y:ℝ)(i j:Ix):ℝ:=match i,j with
  | .inr i,.inr j=>if i=j then -2*area W U/y^3 else 0
  | _,_=>0
theorem actual_metric_part {W r y dA dU:ℝ}{A U:ℝ→ℝ}(hy:0<y)
    (da:HasDerivAt A dA r)(du:HasDerivAt U dU r)(i j k:Ix):
    pder k (fun r y=>metric W A U r y i j) r y=
      match k with
      | .inl k=>if k=0 then radialMetricJet W (A r) (U r) dA dU y i j else 0
      | .inr k=>if k=1 then surfaceMetricJet W (U r) y i j else 0:=by
  rcases k with k|k
  · by_cases K:k=0
    · subst k
      rcases i with i|i <;>rcases j with j|j <;>simp [pder,metric,radialMetricJet]
      · by_cases e:i=j
        · subst j;simpa using (actual_radial_bdiag da i).deriv
        · simp [e]
      · exact (actual_radial_hg W y du i j).deriv
    · simp [pder,K]
  · by_cases K:k=1
    · subst k
      rcases i with i|i <;>rcases j with j|j <;>simp [pder,metric,surfaceMetricJet]
      · by_cases e:i=j
        · subst j;simpa [hg] using (metric_jet (area W (U r)) hy).deriv
        · simp [hg,e]
    · simp [pder,K]
#print axioms actual_inverse
#print axioms actual_metric_part
end AdS5CFT4.Gauge.TwistedMagnetic.IR
