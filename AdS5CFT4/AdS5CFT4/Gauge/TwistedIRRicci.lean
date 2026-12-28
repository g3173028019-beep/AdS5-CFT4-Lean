import AdS5CFT4.Gauge.TwistedIRConnection
/-! Actual coordinate Ricci and scalar Laplacian of the warped
Lorentzian wall, with genuine proper radial and H² coordinate
derivatives. No effective potential coefficient is postulated. -/
noncomputable section
namespace AdS5CFT4.Gauge.TwistedMagnetic.IR
open Matrix Real Filter Set
open scoped BigOperators Topology
theorem actual_ch_part {W r y:ℝ}{A U Ad Ud:ℝ→ℝ}{ddA ddU:ℝ}(hw:0<W)(hy:0<y)
    (da:∀r,HasDerivAt A (Ad r) r)(du:∀r,HasDerivAt U (Ud r) r)
    (dda:HasDerivAt Ad ddA r)(ddu:HasDerivAt Ud ddU r)(m k i j:Ix):
    pder m (fun r y=>gamma W A U r y k i j) r y=
      match m with
      | .inl m=>if m=0 then radialChJet W (A r) (U r) (Ad r) (Ud r) ddA ddU y k i j else 0
      | .inr m=>if m=1 then surfaceChJet W (U r) (Ud r) y k i j else 0:=by
  rcases m with m|m
  · by_cases M:m=0
    · subst m;simp [pder]
      rw [show (fun t=>gamma W A U t y k i j)=(fun t=>model W (A t) (U t) (Ad t) (Ud t) y k i j) from
        funext (fun t=>actual_connection hw hy (da t) (du t) k i j)]
      exact (actual_radial_model (da r) (du r) dda ddu k i j).deriv
    · simp [pder,M]
  · by_cases M:m=1
    · subst m;simp [pder]
      have E:(fun t=>gamma W A U r t k i j)=ᶠ[𝓝 y] (fun t=>model W (A r) (U r) (Ad r) (Ud r) t k i j):=
        (eventually_gt_nhds hy).mono (fun t ht=>actual_connection hw ht (da r) (du r) k i j)
      exact ((actual_surface_model hy k i j).congr_of_eventuallyEq E).deriv
    · simp [pder,M]
def ricci(W:ℝ)(A U:ℝ→ℝ)(r y:ℝ)(i j:Ix):ℝ:=
  ∑k:Ix,(pder k (fun r y=>gamma W A U r y k i j) r y-
     pder j (fun r y=>gamma W A U r y k i k) r y+
     ∑l:Ix,(gamma W A U r y k k l*gamma W A U r y l i j-
       gamma W A U r y k j l*gamma W A U r y l i k))
theorem actual_inner_ricci {W r y:ℝ}{A U Ad Ud:ℝ→ℝ}{ddA ddU:ℝ}(hw:0<W)(hy:0<y)
    (da:∀r,HasDerivAt A (Ad r) r)(du:∀r,HasDerivAt U (Ud r) r)
    (dda:HasDerivAt Ad ddA r)(ddu:HasDerivAt Ud ddU r)(i j:Fin 2):
    ricci W A U r y (.inr i) (.inr j)=
      hg (area W (U r)) y i j*(-1/area W (U r)-ddU-2*Ad r*Ud r-2*Ud r^2):=by
  unfold ricci
  simp_rw [actual_connection hw hy (da r) (du r),actual_ch_part hw hy da du dda ddu]
  fin_cases i <;>fin_cases j <;>
    norm_num [Fintype.sum_sum_type,Fin.sum_univ_three,Fin.sum_univ_two,model,radialChJet,surfaceChJet,
      baseCh,baseCh1,hg,sym,symD] <;>
    field_simp [hy.ne',(area_pos hw (U r)).ne'] <;>ring
theorem actual_outer_ricci {W r y:ℝ}{A U Ad Ud:ℝ→ℝ}{ddA ddU:ℝ}(hw:0<W)(hy:0<y)
    (da:∀r,HasDerivAt A (Ad r) r)(du:∀r,HasDerivAt U (Ud r) r)
    (dda:HasDerivAt Ad ddA r)(ddu:HasDerivAt Ud ddU r)(i j:Fin 3):
    ricci W A U r y (.inl i) (.inl j)=
      if i=j then (if i=0 then -2*(ddA+(Ad r)^2+ddU+(Ud r)^2)
        else -bdiag (A r) i*(ddA+2*(Ad r)^2+2*Ad r*Ud r)) else 0:=by
  unfold ricci
  simp_rw [actual_connection hw hy (da r) (du r),actual_ch_part hw hy da du dda ddu]
  fin_cases i <;>fin_cases j <;>
    norm_num [Fintype.sum_sum_type,Fin.sum_univ_three,Fin.sum_univ_two,model,radialChJet,surfaceChJet,
      baseCh,baseCh1,hg,sym,symD,bdiag] <;>ring
def scalarCurvature(W:ℝ)(A U:ℝ→ℝ)(r y:ℝ):ℝ:=
    ∑i:Ix,∑j:Ix,invMetric W A U r y i j*ricci W A U r y i j
theorem actual_scalar_curvature {W r y:ℝ}{A U Ad Ud:ℝ→ℝ}{ddA ddU:ℝ}(hw:0<W)(hy:0<y)
    (da:∀r,HasDerivAt A (Ad r) r)(du:∀r,HasDerivAt U (Ud r) r)
    (dda:HasDerivAt Ad ddA r)(ddu:HasDerivAt Ud ddU r):
    scalarCurvature W A U r y=
      -4*ddA-6*Ad r^2-2/area W (U r)-4*ddU-6*Ud r^2-8*Ad r*Ud r:=by
  unfold scalarCurvature
  simp_rw [Fintype.sum_sum_type]
  simp [invMetric,actual_outer_ricci hw hy da du dda ddu,actual_inner_ricci hw hy da du dda ddu,
    Fin.sum_univ_three,Fin.sum_univ_two,bdiag,hg,hi]
  field_simp [hy.ne',(area_pos hw (U r)).ne',Real.exp_ne_zero] <;>ring
def laplacian(W:ℝ)(A U ψ:ℝ→ℝ)(r y:ℝ):ℝ:=∑i:Ix,∑j:Ix,invMetric W A U r y i j*
    (pder i (fun t v=>pder j (fun t _=>ψ t) t v) r y-
      ∑k:Ix,gamma W A U r y k i j*pder k (fun t _=>ψ t) r y)
theorem actual_radial_laplacian {W r y da du ddψ:ℝ}{A U ψ ψd:ℝ→ℝ}(hw:0<W)(hy:0<y)
    (A0:HasDerivAt A da r)(U0:HasDerivAt U du r)
    (P:∀r,HasDerivAt ψ (ψd r) r)(P1:HasDerivAt ψd ddψ r):
    laplacian W A U ψ r y=ddψ+2*(da+du)*ψd r:=by
  unfold laplacian
  simp_rw [actual_connection hw hy A0 U0]
  have E:(fun t=>deriv ψ t)=ψd:=funext fun t=>(P t).deriv
  norm_num [pder,E,P1.deriv,Fintype.sum_sum_type,Fin.sum_univ_three,Fin.sum_univ_two,invMetric,model,baseCh,hg,hi,bdiag]
  field_simp [hy.ne',(area_pos hw (U r)).ne',Real.exp_ne_zero] <;>ring
#print axioms actual_inner_ricci
#print axioms actual_outer_ricci
#print axioms actual_scalar_curvature
#print axioms actual_radial_laplacian
end AdS5CFT4.Gauge.TwistedMagnetic.IR
