import AdS5CFT4.Moduli.LLMMultiFluxColors
/-! Actual finite-height RR source derivative and gauge smoothness.
Use the orientation sign e=+1 for a black band and e=−1 for a white
gap. They use different sphere factors and original gauge fields. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Flux.Multi
open Real Set Filter Finset
open scoped Topology BigOperators
variable {ι:Type*}[DecidableEq ι]

def slopeTotal(B:Bands ι)(r y:ℝ):ℝ:=∑i∈B.I,(slope (B.b i) r y-slope (B.a i) r y)
def source(B:Bands ι)(e r y:ℝ):ℝ:=e*(slopeTotal B r y-2*(Z B r y-e/2))
def gauge(B:Bands ι)(e r y:ℝ):ℝ:=magneticBt y (e*Z B r y)*V B r y

theorem z_jet (B:Bands ι){y:ℝ}(hy:0<y)(r:ℝ):
    HasDerivAt (Z B r) (∑i∈B.I,(dyZ (B.b i) r y-dyZ (B.a i) r y)) y:=by
  unfold Z
  apply HasDerivAt.const_add
  apply HasDerivAt.fun_sum
  intro i hi
  obtain ⟨a0,ab⟩:=B.positive i hi
  exact (height_jet_nonneg (a0.trans ab.le) hy r).fun_sub (height_jet_nonneg a0 hy r)

theorem slope_eq (B:Bands ι)(r y:ℝ):
    slopeTotal B r y=y*∑i∈B.I,(dyZ (B.b i) r y-dyZ (B.a i) r y):=by
  unfold slopeTotal slope
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  ring

theorem source_jet (B:Bands ι){y:ℝ}(hy:0<y)(e r:ℝ):
    HasDerivAt (fun z=> (Z B r z-e/2)/z^2)
      ((slopeTotal B r y-2*(Z B r y-e/2))/y^3) y:=by
  apply (((z_jet B hy r).sub_const (e/2)).div ((hasDerivAt_id y).fun_pow 2) (pow_ne_zero _ hy.ne')).congr_deriv
  rw [slope_eq]
  dsimp
  field_simp <;>ring

theorem total_slope_bound (B:Bands ι){y:ℝ}(hy:0<y)(r:ℝ):
    |slopeTotal B r y|≤(B.I.card:ℝ):=by
  unfold slopeTotal
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _≤∑i∈B.I,(1:ℝ):=by
      apply sum_le_sum;intro i hi
      obtain ⟨a0,ab⟩:=B.positive i hi
      exact (abs_sub _ _).trans (by linarith [slope_bound_nonneg a0 hy r,slope_bound_nonneg (a0.trans ab.le) hy r])
    _=_:=by simp

theorem source_bound (B:Bands ι){y e:ℝ}(hy:0<y)(sign:e=1 ∨ e= -1)(r:ℝ):
    |source B e r y|≤(B.I.card:ℝ)+2:=by
  have sl:=abs_le.mp (total_slope_bound B hy r)
  have z:=fields_range B hy r
  rcases sign with h|h <;>subst e <;>unfold source <;>apply abs_le.mpr <;>constructor <;>linarith

theorem radial_smooth (B:Bands ι){y:ℝ}(hy:0<y):
    ContDiff ℝ 1 (fun r=>Z B r y) ∧ ContDiff ℝ 1 (fun r=>V B r y) ∧
    Continuous (fun r=>slopeTotal B r y):=by
  refine ⟨?_,?_,?_⟩
  · unfold Z
    apply contDiff_const.add
    exact ContDiff.sum (fun i _=>(disk_smooth_all hy (R:=B.b i)).1.sub (disk_smooth_all hy (R:=B.a i)).1)
  · unfold V
    exact ContDiff.sum (fun i _=>(disk_smooth_all hy (R:=B.b i)).2.1.sub (disk_smooth_all hy (R:=B.a i)).2.1)
  · unfold slopeTotal
    exact continuous_finsetSum _ (fun i _=>(disk_smooth_all hy (R:=B.b i)).2.2.sub (disk_smooth_all hy (R:=B.a i)).2.2)

theorem source_continuous (B:Bands ι){y:ℝ}(hy:0<y)(e:ℝ):Continuous (fun r=>source B e r y):=by
  obtain ⟨z,_,s⟩:=radial_smooth B hy
  have z':=z.continuous
  unfold source;fun_prop

theorem gauge_smooth (B:Bands ι){y e:ℝ}(hy:0<y)(sign:e=1 ∨ e= -1):
    ContDiff ℝ 1 (fun r=>gauge B e r y):=by
  obtain ⟨z,v,_⟩:=radial_smooth B hy
  have nz:∀r,1+2*(e*Z B r y)≠0:=by
    intro r;have h:=fields_range B hy r
    rcases sign with k|k <;>rw [k] <;>linarith
  unfold gauge magneticBt
  fun_prop (disch:=assumption)

theorem axis_gauge (B:Bands ι)(e:ℝ){y:ℝ}(hy:0<y):gauge B e 0 y=0:=by
  have zero:V B 0 y=0:=by simp [V,disk_on_axis hy]
  simp [gauge,zero]

theorem gauge_boundary (B:Bands ι)(e:ℝ){r:ℝ}(ed:boundary B r):
    Tendsto (gauge B e r) (𝓝[>] 0) (𝓝 0):=by
  have r0:0≤r:=(boundary_positive B ed).le
  have z:=Z_limit B r0
  rw [total_boundary B ed] at z
  have v:=yV_limit B r0
  have h:Tendsto (fun y:ℝ=>y) (𝓝[>] 0) (𝓝 0):=nhdsWithin_le_nhds
  have rat:=(((z.const_mul e).const_mul 2).const_sub (1:ℝ)).div
    (((z.const_mul e).const_mul 2).const_add (1:ℝ)) (by simp)
  have L:=(((h.mul v).mul rat).div_const 4).neg
  convert L using 1
  · funext y
    unfold gauge magneticBt
    simp only [Pi.div_apply]
    ring
  · simp

theorem total_slope_off (B:Bands ι){r:ℝ}(r0:0≤r)
    (off:∀i∈B.I,(B.a i=0 ∨ r≠B.a i) ∧ r≠B.b i):
    Tendsto (slopeTotal B r) (𝓝[>] 0) (𝓝 0):=by
  unfold slopeTotal
  have h:Tendsto (fun y=>∑i∈B.I,(slope (B.b i) r y-slope (B.a i) r y)) (𝓝[>]0) (𝓝 (∑i∈B.I,((0:ℝ)-0))):=by
    apply tendsto_finsetSum
    intro i hi
    obtain ⟨a0,ab⟩:=B.positive i hi
    exact (disk_slope_away (a0.trans ab.le) r0 (.inr (off i hi).2)).sub (disk_slope_away a0 r0 (off i hi).1)
  simpa using h

theorem source_limit (B:Bands ι){r e:ℝ}(r0:0≤r)(sign:e=1 ∨ e= -1)
    (off:∀i∈B.I,(B.a i=0 ∨ r≠B.a i) ∧ r≠B.b i)
    (col:colorTotal B r= -e/2):
    Tendsto (source B e r) (𝓝[>] 0) (𝓝 2):=by
  have z:=Z_limit B r0
  rw [col] at z
  have s:=total_slope_off B r0 off
  have ans:=(s.sub ((z.sub_const (e/2)).const_mul 2)).const_mul e
  unfold source
  rcases sign with k|k <;>subst e <;>norm_num at ans ⊢ <;>exact ans

#print axioms source_jet
#print axioms source_bound
#print axioms gauge_boundary
#print axioms source_limit
end AdS5CFT4.Moduli.LLM.Flux.Multi
