import AdS5CFT4.Localization.KonishiLineIntegral
/-! Two different bulk insertion points: actual sum of the two
ordered Wilson-line endpoint assignments. This is not half of the
square of a *single* leg when radii or projected times differ. -/
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology
namespace AdS5CFT4.Localization.BulkLineTwo
open KonishiLine

theorem crossed_i{r s:ℝ}(R:0<r)(S:0<s)(z w:ℝ):
    Integrable (fun t↦leg r z t*cumulative s w t):=by
  apply ((leg_i R z).const_mul (π/s)).mono'
  · have A:Continuous (fun t:ℝ↦r^2+(t-z)^2):=by fun_prop
    have B:Continuous (leg r z):=A.inv₀ (fun t↦(show 0<r^2+(t-z)^2 by positivity).ne')
    exact (B.mul (show Continuous (cumulative s w) from by unfold cumulative;fun_prop)).aestronglyMeasurable
  · apply ae_of_all;intro t
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (leg_pos R z t)]
    exact (mul_le_mul_of_nonneg_left (cum_bound S w t) (leg_pos R z t).le).trans_eq (by ring)

def orderedTwo(r z s w:ℝ):ℝ:=
  (∫t:ℝ,leg r z t*(∫u in Iio t,leg s w u))+
  (∫t:ℝ,leg s w t*(∫u in Iio t,leg r z u))

theorem actual_two_sew{r s:ℝ}(R:0<r)(S:0<s)(z w:ℝ):
    orderedTwo r z s w=π^2/(r*s):=by
  have D(t:ℝ):HasDerivAt (fun t↦cumulative r z t*cumulative s w t)
      (leg r z t*cumulative s w t+leg s w t*cumulative r z t) t:=by
    convert (cum_D R z t).mul (cum_D S w t) using 1 <;> ring
  have B:=(cum_bot R z).mul (cum_bot S w)
  have T:=(cum_top R z).mul (cum_top S w)
  have E:=integral_of_hasDerivAt_of_tendsto D ((crossed_i R S z w).add (crossed_i S R w z)) B T
  rw [integral_add (crossed_i R S z w) (crossed_i S R w z)] at E
  unfold orderedTwo
  simp_rw [left_line S w,left_line R z]
  calc _=(π/r)*(π/s)-0*0:=E
       _=_:=by ring

#print axioms crossed_i
#print axioms actual_two_sew
end AdS5CFT4.Localization.BulkLineTwo
