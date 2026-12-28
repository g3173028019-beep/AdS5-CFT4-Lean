import AdS5CFT4.Gauge.TwistedIRGeometry
/-! The actual warped five-dimensional Christoffel connection,
including curved Σ directions. Unlike a flat brane wall, the two
angular derivatives of the warp metric carry the genuine H²
connection and its intrinsic curvature. -/
noncomputable section
namespace AdS5CFT4.Gauge.TwistedMagnetic.IR
open Matrix Real
open scoped BigOperators
def gamma(W:ℝ)(A U:ℝ→ℝ)(r y:ℝ)(k i j:Ix):ℝ:=∑l:Ix,invMetric W A U r y k l/2*
    (pder i (fun r y=>metric W A U r y l j) r y+
     pder j (fun r y=>metric W A U r y l i) r y-
     pder l (fun r y=>metric W A U r y i j) r y)
def baseCh(A dA:ℝ)(k i j:Fin 3):ℝ:=
  if k=0 then (if i=j∧i≠0 then -bdiag A i*dA else 0)
  else if i=0∧j=k then dA else if j=0∧i=k then dA else 0
def model(W A U dA dU y:ℝ)(k i j:Ix):ℝ:=match k,i,j with
  | .inl k,.inl i,.inl j=>baseCh A dA k i j
  | .inl k,.inr i,.inr j=>if k=0 then -hg (area W U) y i j*dU else 0
  | .inr k,.inl i,.inr j=>if i=0∧k=j then dU else 0
  | .inr k,.inr i,.inl j=>if j=0∧k=i then dU else 0
  | .inr k,.inr i,.inr j=>sym y k i j
  | _,_,_=>0
theorem actual_connection {W r y dA dU:ℝ}{A U:ℝ→ℝ}(hw:0<W)(hy:0<y)
    (da:HasDerivAt A dA r)(du:HasDerivAt U dU r)(k i j:Ix):
    gamma W A U r y k i j=model W (A r) (U r) dA dU y k i j:=by
  have harea:=area_pos hw (U r)
  have hExp:Real.exp (2*A r)≠0:=Real.exp_ne_zero _
  unfold gamma
  simp_rw [actual_metric_part hy da du]
  rcases k with k|k <;>rcases i with i|i <;>rcases j with j|j <;>
    simp [invMetric,model,Fintype.sum_sum_type,radialMetricJet,surfaceMetricJet]
  all_goals fin_cases k <;>fin_cases i <;>fin_cases j <;>
    norm_num [Fin.sum_univ_three,Fin.sum_univ_two,bdiag,bSlope,baseCh,hg,hi,sym] <;>
    field_simp [hExp,harea.ne',hy.ne'] <;>ring
def baseCh1(A dA ddA:ℝ)(k i j:Fin 3):ℝ:=
  if k=0 then (if i=j∧i≠0 then -bdiag A i*(ddA+2*dA^2) else 0)
  else if i=0∧j=k then ddA else if j=0∧i=k then ddA else 0
def radialChJet(W A U dA dU ddA ddU y:ℝ)(k i j:Ix):ℝ:=match k,i,j with
  | .inl k,.inl i,.inl j=>baseCh1 A dA ddA k i j
  | .inl k,.inr i,.inr j=>if k=0 then -hg (area W U) y i j*(ddU+2*dU^2) else 0
  | .inr k,.inl i,.inr j=>if i=0∧k=j then ddU else 0
  | .inr k,.inr i,.inl j=>if j=0∧k=i then ddU else 0
  | _,_,_=>0
def surfaceChJet(W U dU y:ℝ)(k i j:Ix):ℝ:=match k,i,j with
  | .inl k,.inr i,.inr j=>if k=0∧i=j then 2*area W U/y^3*dU else 0
  | .inr k,.inr i,.inr j=>symD y k i j
  | _,_,_=>0
theorem actual_radial_model {W r y ddA ddU:ℝ}{A U Ad Ud:ℝ→ℝ}
    (da:HasDerivAt A (Ad r) r)(du:HasDerivAt U (Ud r) r)
    (dda:HasDerivAt Ad ddA r)(ddu:HasDerivAt Ud ddU r)(k i j:Ix):
    HasDerivAt (fun t=>model W (A t) (U t) (Ad t) (Ud t) y k i j)
      (radialChJet W (A r) (U r) (Ad r) (Ud r) ddA ddU y k i j) r:=by
  rcases k with k|k <;>rcases i with i|i <;>rcases j with j|j <;>
    simp [model,radialChJet,hasDerivAt_const]
  case inl.inl.inl =>
    unfold baseCh baseCh1
    split_ifs with K I J H
    · have B:=actual_radial_bdiag da i
      apply (B.neg.fun_mul dda).congr_deriv
      have n:i≠0:=I.2
      simp [bSlope,n] <;>ring
    all_goals first | exact hasDerivAt_const _ _ | exact dda
  case inl.inr.inr =>
    split_ifs
    · apply ((actual_radial_hg W y du i j).fun_mul ddu).neg.congr_deriv
      ring
    · exact hasDerivAt_const _ _
  all_goals split_ifs <;> first | exact ddu | exact hasDerivAt_const _ _
theorem actual_surface_model {W A U dA dU y:ℝ}(hy:0<y)(k i j:Ix):
    HasDerivAt (fun t=>model W A U dA dU t k i j)
      (surfaceChJet W U dU y k i j) y:=by
  rcases k with k|k <;>rcases i with i|i <;>rcases j with j|j <;>
    simp [model,surfaceChJet,hasDerivAt_const]
  case inl.inr.inr =>
    by_cases K:k=0
    · subst k
      by_cases E:i=j
      · subst j
        simp [hg]
        apply ((metric_jet (area W U) hy).mul_const dU).neg.congr_deriv
        ring
      · simp [hg,E,hasDerivAt_const]
    · simp [K,hasDerivAt_const]
  case inr.inr.inr =>
    have I:HasDerivAt (fun t:ℝ=>1/t) (-1/y^2) y:=inverse_jet hy
    have J:HasDerivAt (fun t:ℝ=> -1/t) (1/y^2) y:=by
      convert I.neg using 1 <;> first | funext t;simp [neg_div] | ring
    have I':HasDerivAt (fun t:ℝ=>t⁻¹) (-1/y^2) y:=by simpa [one_div] using I
    have J':HasDerivAt (fun t:ℝ=> -1/t) (y^2)⁻¹ y:=by simpa [one_div] using J
    fin_cases k <;>fin_cases i <;>fin_cases j <;>norm_num [sym,symD] <;>
      first | exact I' | exact J' | exact hasDerivAt_const y (0:ℝ)
#print axioms actual_connection
#print axioms actual_radial_model
#print axioms actual_surface_model
end AdS5CFT4.Gauge.TwistedMagnetic.IR
