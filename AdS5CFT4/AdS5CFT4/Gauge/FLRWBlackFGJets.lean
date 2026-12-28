import AdS5CFT4.Gauge.FLRWBlackChart
/-! Actual UV coefficients of the planar black FLRW FG chart.
The time component is a rational function B²/P, not a truncation
selected to fit known stress coefficients. Exact polynomial
division retains the measured order-six and order-eight remainder. -/
noncomputable section
namespace AdS5CFT4.Gauge.FLRW
open Real Filter
open scoped Topology

def n2(a v w:ℝ):ℝ:= -w/a+v^2/(2*a^2)
def n4(μ a v w:ℝ):ℝ:=(w/(2*a)-v^2/(4*a^2))^2-3*μ/(4*a^4)
def s2(a v:ℝ):ℝ:= -v^2/(2*a^2)
def s4(μ a v:ℝ):ℝ:=quarticCoeff μ a v/a^2
def b4(μ a v w:ℝ):ℝ:=v^2*w/(8*a^2)-quarticCoeff μ a v/a
def rem6(μ a v w:ℝ):ℝ:= -w*b4 μ a v w-quarticCoeff μ a v*n2 a v w+v^2*n4 μ a v w/2
def rem8(μ a v w:ℝ):ℝ:=b4 μ a v w^2-quarticCoeff μ a v*n4 μ a v w

theorem exact_B_division(μ a v w z:ℝ)(an:a≠0):
    blackNumerator μ a v w z^2=
      (1+n2 a v w*z^2+n4 μ a v w*z^4)*scaleSq μ a v z+
      z^6*(rem6 μ a v w+rem8 μ a v w*z^2):=by
  unfold blackNumerator scaleSq rem6 rem8 b4 n2 n4 quarticCoeff
  field_simp [an]
  ring

theorem actual_black_lapse_sq {μ a v w z:ℝ}(an:a≠0)(pos:0<scaleSq μ a v z):
    blackLapse μ a v w z^2=
      1+n2 a v w*z^2+n4 μ a v w*z^4+
      z^6*(rem6 μ a v w+rem8 μ a v w*z^2)/scaleSq μ a v z:=by
  unfold blackLapse
  rw [div_pow,blackScale_sq pos,exact_B_division μ a v w z an]
  field_simp [pos.ne'] <;>ring

theorem actual_black_scale_sq {μ a v z:ℝ}(an:a≠0)(pos:0<scaleSq μ a v z):
    blackScale μ a v z^2/a^2=1+s2 a v*z^2+s4 μ a v*z^4:=by
  rw [blackScale_sq pos]
  unfold scaleSq s2 s4
  field_simp [an]
  ring

theorem near_positive_scale(μ v:ℝ){a:ℝ}(an:a≠0):
    ∀ᶠ z:ℝ in 𝓝 0,0<scaleSq μ a v z:=by
  have C:ContinuousAt (scaleSq μ a v) 0:=by unfold scaleSq;fun_prop
  exact continuousAt_const.eventually_lt C (by simpa [scaleSq] using sq_pos_of_ne_zero an)

theorem actual_lapse_fourth_read(μ v w:ℝ){a:ℝ}(an:a≠0):
    Tendsto (fun z=>(blackLapse μ a v w z^2-1-n2 a v w*z^2)/z^4)
      (𝓝[≠] 0) (𝓝 (n4 μ a v w)):=by
  let f:ℝ→ℝ:=fun z=>n4 μ a v w+z^2*(rem6 μ a v w+rem8 μ a v w*z^2)/scaleSq μ a v z
  have C:ContinuousAt f 0:=by
    unfold f scaleSq
    fun_prop (disch:=simp [an])
  have T:=C.tendsto.mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  have F:f 0=n4 μ a v w:=by simp [f]
  rw [F] at T
  apply T.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (near_positive_scale μ v an),
    self_mem_nhdsWithin (s:={(0:ℝ)}ᶜ)] with z p zn
  have zne:z≠0:=zn
  rw [actual_black_lapse_sq an p]
  unfold f
  field_simp [zne,p.ne'] <;>ring

theorem actual_scale_fourth_read(μ v:ℝ){a:ℝ}(an:a≠0):
    Tendsto (fun z=>(blackScale μ a v z^2/a^2-1-s2 a v*z^2)/z^4)
      (𝓝[≠] 0) (𝓝 (s4 μ a v)):=by
  apply tendsto_const_nhds.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (near_positive_scale μ v an),
    self_mem_nhdsWithin (s:={(0:ℝ)}ᶜ)] with z p zn
  have zne:z≠0:=zn
  rw [actual_black_scale_sq an p]
  field_simp [zne] <;>ring

#print axioms actual_black_lapse_sq
#print axioms actual_lapse_fourth_read
#print axioms actual_scale_fourth_read
end AdS5CFT4.Gauge.FLRW
