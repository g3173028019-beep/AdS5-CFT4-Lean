import AdS5CFT4.SUSY.RieszClusterCurvatureSpectral
/-! Actual measured curvature entry bound in terms of the marginal-source
transition norms to the exterior of the cluster. The physical gap controls
only cluster-versus-complement energies, irrespective of internal degeneracy. -/
noncomputable section
namespace AdS5CFT4.SUSY.Riesz
open Matrix BigOperators Complex Metric Set Filter MeasureTheory
open scoped Topology Matrix.Norms.Operator
variable {J:Type*} [Fintype J] [DecidableEq J]

def rowStrength(s:Finset J)(A:Mat J)(a:J):ℝ:=Real.sqrt (∑k∈s,‖A a k‖^2)
def columnStrength(s:Finset J)(A:Mat J)(b:J):ℝ:=Real.sqrt (∑k∈s,‖A k b‖^2)

lemma sourceScale_norm:‖sourceScale^2‖=4*Real.pi^4:=by
  rw [norm_pow]
  unfold sourceScale
  simp only [norm_neg,norm_mul,norm_pow,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  ring

lemma actual_pair_gap_bound(x y a b e f:ℂ)(g:ℝ)(hg:0<g)(Ga:g≤‖e‖)(Gb:g≤‖f‖):
    ‖(x*y-a*b)/(e*f)‖≤(‖x‖*‖y‖+‖a‖*‖b‖)/g^2:=by
  have P:g^2≤‖e‖*‖f‖:=by rw [pow_two];gcongr
  rw [norm_div,norm_mul]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity) P |>.trans' ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  have D:=norm_sub_le (x*y) (a*b)
  simpa only [norm_mul] using D

theorem actual_curvature_gap_bound{H:Mat J}(h:H.IsHermitian)(Cx Cy:Mat J)(c:ℂ)(r:ℝ)
    (hr:0<r)(G:∀i,(h.eigenvalues i:ℂ)∉sphere c r)(a b:J)
    (Ia:indicatorIndex h c r a=1)(Ib:indicatorIndex h c r b=1)
    (g:ℝ)(hg:0<g)
    (GA:∀k,indicatorIndex h c r k=0→g≤‖(h.eigenvalues a:ℂ)-(h.eigenvalues k:ℂ)‖)
    (GB:∀k,indicatorIndex h c r k=0→g≤‖(h.eigenvalues b:ℂ)-(h.eigenvalues k:ℂ)‖):
    let s:=Finset.univ.filter (fun k:J=>indicatorIndex h c r k=0)
    let A:=rotate h Cx
    let B:=rotate h Cy
    ‖rotate h (marginalCurvature H Cx Cy c r) a b‖≤
      (4*Real.pi^4/g^2)*(rowStrength s A a*columnStrength s B b+
        rowStrength s B a*columnStrength s A b):=by
  dsimp only
  have E:=actual_interior_curvature h Cx Cy c r hr G a b Ia Ib
  rw [E,norm_mul,sourceScale_norm]
  let s:=Finset.univ.filter (fun k:J=>indicatorIndex h c r k=0)
  let A:=rotate h Cx
  let B:=rotate h Cy
  have S:‖∑k∈s,(A a k*B k b-B a k*A k b)/
      (((h.eigenvalues a:ℂ)-(h.eigenvalues k:ℂ))*((h.eigenvalues b:ℂ)-(h.eigenvalues k:ℂ)))‖≤
      (rowStrength s A a*columnStrength s B b+rowStrength s B a*columnStrength s A b)/g^2:=by
    calc
      _≤∑k∈s,‖(A a k*B k b-B a k*A k b)/
          (((h.eigenvalues a:ℂ)-(h.eigenvalues k:ℂ))*((h.eigenvalues b:ℂ)-(h.eigenvalues k:ℂ)))‖:=norm_sum_le _ _
      _≤∑k∈s,(‖A a k‖*‖B k b‖+‖B a k‖*‖A k b‖)/g^2:=by
        apply Finset.sum_le_sum
        intro k hk
        have I:(indicatorIndex h c r k)=0:=(Finset.mem_filter.mp hk).2
        exact actual_pair_gap_bound _ _ _ _ _ _ g hg (GA k I) (GB k I)
      _=((∑k∈s,‖A a k‖*‖B k b‖)+(∑k∈s,‖B a k‖*‖A k b‖))/g^2:=by
        rw [←Finset.sum_div,Finset.sum_add_distrib]
      _≤_:=by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply add_le_add
        · exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
        · exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  exact mul_le_mul_of_nonneg_left S (by positivity) |>.trans_eq (by ring)

#print axioms actual_curvature_gap_bound
end AdS5CFT4.SUSY.Riesz
