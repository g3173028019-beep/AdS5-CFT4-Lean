import AdS5CFT4.Gauge.TwistedIRGeometry
/-! Literal magnetic two-form with fixed topological flux while
the physical area and scalar-dependent kinetic factors vary.
All index raises and stress use the new warped five-metric. -/
noncomputable section
namespace AdS5CFT4.Gauge.TwistedMagnetic.IR
open Matrix Real Filter Set
open scoped BigOperators Topology
def volumeDensity(W:ℝ)(A U:ℝ→ℝ)(r y:ℝ):ℝ:=
    Real.sqrt (-(Matrix.det (metric W A U r y :Matrix Ix Ix ℝ)))
theorem actual_volume {W r y:ℝ}(hw:0<W)(hy:0<y)(A U:ℝ→ℝ):
    volumeDensity W A U r y=Real.exp (2*A r)*area W (U r)/y^2:=by
  have E:(metric W A U r y:Matrix Ix Ix ℝ)=Matrix.diagonal (fun i:Ix=>match i with
      | .inl i=>bdiag (A r) i | .inr _=>area W (U r)/y^2):=by
    ext i j
    rcases i with i|i <;>rcases j with j|j <;>simp [metric,hg,Matrix.diagonal_apply]
  unfold volumeDensity
  rw [E,Matrix.det_diagonal,Fintype.prod_sum_type]
  norm_num [Fin.prod_univ_three,Fin.prod_univ_two,bdiag]
  rw [←Real.sqrt_sq (show 0≤Real.exp (2*A r)*area W (U r)/y^2 by positivity [area_pos hw (U r)])]
  apply congrArg Real.sqrt
  ring
def upF(W:ℝ)(A U:ℝ→ℝ)(r y L a:ℝ)(i j:Ix):ℝ:=
  ∑k:Ix,∑l:Ix,invMetric W A U r y i k*invMetric W A U r y j l*F L a y k l
def fSq(W:ℝ)(A U:ℝ→ℝ)(r y L a:ℝ):ℝ:=∑i:Ix,∑j:Ix,F L a y i j*upF W A U r y L a i j
theorem actual_raised {W r y:ℝ}(hw:0<W)(hy:0<y)(A U:ℝ→ℝ)(L a:ℝ)(i j:Ix):
    upF W A U r y L a i j=raisedClosed (area W (U r)) y L a i j:=by
  have P:=area_pos hw (U r)
  rcases i with i|i <;>rcases j with j|j <;>
    simp [upF,invMetric,F,TwistedMagnetic.raisedClosed,Fintype.sum_sum_type]
  fin_cases i <;>fin_cases j <;>norm_num [Fin.sum_univ_two,hi,eps] <;>
    field_simp [P.ne',hy.ne'] <;>ring
theorem actual_flux_sq {W r y:ℝ}(hw:0<W)(hy:0<y)(A U:ℝ→ℝ)(L a:ℝ):
    fSq W A U r y L a=2*(L*a/area W (U r))^2:=by
  unfold fSq
  simp_rw [actual_raised hw hy]
  norm_num [Fintype.sum_sum_type,Fin.sum_univ_two,F,raisedClosed,eps]
  field_simp [(area_pos hw (U r)).ne',hy.ne'];ring
def stress(W:ℝ)(A U:ℝ→ℝ)(r y L a:ℝ)(i j:Ix):ℝ:=
    ((∑k:Ix,∑l:Ix,F L a y i k*invMetric W A U r y k l*F L a y j l)-
        metric W A U r y i j*fSq W A U r y L a/6)/2
theorem actual_stress {W r y:ℝ}(hw:0<W)(hy:0<y)(A U:ℝ→ℝ)(L a:ℝ)(i j:Ix):
    stress W A U r y L a i j=matter (area W (U r)) L a i*metric W A U r y i j:=by
  unfold stress
  rw [actual_flux_sq hw hy]
  rcases i with i|i <;>rcases j with j|j <;>simp [F,invMetric,metric,matter,Fintype.sum_sum_type]
  · split_ifs <;>ring
  · fin_cases i <;>fin_cases j <;>
      norm_num [Fin.sum_univ_two,eps,hi,hg] <;>
      field_simp [(area_pos hw (U r)).ne',hy.ne'] <;>ring
def maxDensity(W:ℝ)(A U K:ℝ→ℝ)(r y L a:ℝ)(i j:Ix):ℝ:=
    volumeDensity W A U r y*K r*upF W A U r y L a i j
theorem actual_max_density {W r y:ℝ}(hw:0<W)(hy:0<y)(A U K:ℝ→ℝ)(L a:ℝ)(i j:Ix):
    maxDensity W A U K r y L a i j=match i,j with
      | .inr i,.inr j=> -Real.exp (2*A r)*K r*(L*a)/area W (U r)*eps i j
      | _,_=>0:=by
  unfold maxDensity
  rw [actual_volume hw hy,actual_raised hw hy]
  rcases i with i|i <;>rcases j with j|j <;>simp [raisedClosed]
  field_simp [(area_pos hw (U r)).ne',hy.ne'] <;>ring
theorem actual_maxwell {W r y:ℝ}(hw:0<W)(hy:0<y)(A U K:ℝ→ℝ)(L a:ℝ)(j:Ix):
    ∑i:Ix,pder i (fun r y=>maxDensity W A U K r y L a i j) r y=0:=by
  have E(i:Fin 3):pder (.inl i) (fun r y=>maxDensity W A U K r y L a (.inl i) j) r y=0:=by
    have J:(fun t=>maxDensity W A U K t y L a (.inl i) j)=(fun _=>0):=by
      funext t;rw [actual_max_density hw hy] <;>cases j <;>rfl
    simp [pder,J]
  have H(i:Fin 2):pder (.inr i) (fun r y=>maxDensity W A U K r y L a (.inr i) j) r y=0:=by
    cases j with
    | inl j=>
      have J:(fun t=>maxDensity W A U K r t L a (.inr i) (.inl j))=ᶠ[𝓝 y] fun _=>0:=
        (eventually_gt_nhds hy).mono fun t ht=>actual_max_density hw ht A U K L a (.inr i) (.inl j)
      simp [pder,((hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq J).deriv]
    | inr j=>
      have J:(fun t=>maxDensity W A U K r t L a (.inr i) (.inr j))=ᶠ[𝓝 y]
        fun _=>-Real.exp (2*A r)*K r*(L*a)/area W (U r)*eps i j:=
        (eventually_gt_nhds hy).mono fun t ht=>actual_max_density hw ht A U K L a (.inr i) (.inr j)
      simp [pder,((hasDerivAt_const y _).congr_of_eventuallyEq J).deriv]
  simp [Fintype.sum_sum_type,E,H]
#print axioms actual_volume
#print axioms actual_flux_sq
#print axioms actual_stress
#print axioms actual_maxwell
end AdS5CFT4.Gauge.TwistedMagnetic.IR
