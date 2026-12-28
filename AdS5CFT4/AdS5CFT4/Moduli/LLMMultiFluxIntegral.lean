import AdS5CFT4.Moduli.LLMMultiFluxJets
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! Fixed-height integration of the original RR gauge derivative
before taking the edge limit. The same oriented formula covers each
black band and finite white gap, with the correct sign and sphere. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Flux.Multi
open Real Set Filter MeasureTheory Finset
open scoped Topology Interval BigOperators
variable {ι:Type*}[DecidableEq ι]

structure Cycle (B:Bands ι) where
  lo:ℝ
  hi:ℝ
  e:ℝ
  lo_nonneg:0≤lo
  ordered:lo<hi
  sign:e=1 ∨ e= -1
  lo_edge:lo=0 ∨ boundary B lo
  hi_edge:boundary B hi
  region:∀r∈Ioo lo hi,colorTotal B r= -e/2
  interior:∀r∈Ioo lo hi,∀i∈B.I,(B.a i=0 ∨ r≠B.a i) ∧ r≠B.b i

/-- Charge-oriented spatial pullback of the original LLΜ RR
two-form, at positive (regulated) height y. The coefficient r is
the measured plane polar Jacobian. -/
def polar(B:Bands ι)(e y r:ℝ):ℝ:=
  -e*deriv (fun s=>gauge B e s y) r+
    e*r/4*y^3*deriv (fun s=>(Z B r s-e/2)/s^2) y

theorem fixed_flux (B:Bands ι)(C:Cycle B){y:ℝ}(hy:0<y):
    (∫r in C.lo..C.hi,polar B C.e y r)=
      C.e*(gauge B C.e C.lo y-gauge B C.e C.hi y)+
      (∫r in C.lo..C.hi,r*source B C.e r y)/4:=by
  let p:ℝ→ℝ:=fun r=>gauge B C.e r y
  have sm:ContDiff ℝ 1 p:=gauge_smooth B hy C.sign
  have dp:Continuous (deriv p):=sm.continuous_deriv (by norm_num)
  have cc:=source_continuous B hy C.e
  have ci:Continuous (fun r=>r*source B C.e r y/4):=by fun_prop
  have point(r:ℝ):polar B C.e y r= -C.e*deriv p r+r*source B C.e r y/4:=by
    rw [polar,(source_jet B hy C.e r).deriv]
    unfold source p
    field_simp <;>ring
  simp_rw [point]
  rw [intervalIntegral.integral_add (dp.const_mul _ |>.intervalIntegrable _ _) (ci.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_deriv_eq_sub
      (fun x _=>(sm.differentiable (by norm_num)).differentiableAt) (dp.intervalIntegrable _ _)]
  simp_rw [div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const]
  dsimp [p]
  ring

theorem source_integral_limit (B:Bands ι)(C:Cycle B):
    Tendsto (fun y=>∫r in C.lo..C.hi,r*source B C.e r y) (𝓝[>] 0) (𝓝 (C.hi^2-C.lo^2)):=by
  have h:(∫r in C.lo..C.hi,r*2)=C.hi^2-C.lo^2:=by
    rw [intervalIntegral.integral_mul_const,integral_id];ring
  rw [←h]
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _=>C.hi*((B.I.card:ℝ)+2))
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with y hy
    exact (continuous_id.mul (source_continuous B hy C.e)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with y hy
    filter_upwards with r
    intro hr
    rw [uIoc_of_le C.ordered.le] at hr
    have r0:0≤r:=C.lo_nonneg.trans hr.1.le
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg r0]
    calc
      _≤r*((B.I.card:ℝ)+2):=mul_le_mul_of_nonneg_left (source_bound B hy C.sign r) r0
      _≤C.hi*((B.I.card:ℝ)+2):=mul_le_mul_of_nonneg_right hr.2 (by positivity)
  · exact intervalIntegrable_const
  · filter_upwards [volume.ae_ne C.hi] with r ne
    intro hr
    rw [uIoc_of_le C.ordered.le] at hr
    have interior:r∈Ioo C.lo C.hi:=⟨hr.1,lt_of_le_of_ne hr.2 ne⟩
    exact (source_limit B (C.lo_nonneg.trans hr.1.le) C.sign (C.interior r interior) (C.region r interior)).const_mul r

theorem lower_gauge_limit (B:Bands ι)(C:Cycle B):
    Tendsto (gauge B C.e C.lo) (𝓝[>] 0) (𝓝 0):=by
  rcases C.lo_edge with z|ed
  · rw [z];apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with y hy using (axis_gauge B C.e hy).symm
  · exact gauge_boundary B C.e ed

theorem total_flux_limit (B:Bands ι)(C:Cycle B):
    Tendsto (fun y=>∫r in C.lo..C.hi,polar B C.e y r) (𝓝[>] 0) (𝓝 ((C.hi^2-C.lo^2)/4)):=by
  have h:=(((lower_gauge_limit B C).sub (gauge_boundary B C.e C.hi_edge)).const_mul C.e).add
    ((source_integral_limit B C).div_const 4)
  simp only [sub_self,mul_zero,zero_add] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with y hy using (fixed_flux B C hy).symm

theorem sphere_collapse (B:Bands ι)(e:ℝ){r:ℝ}(ed:boundary B r):
    Tendsto (fun y=>sphereMinus y (e*Z B r y)) (𝓝[>] 0) (𝓝 0):=by
  have z:=Z_limit B (boundary_positive B ed).le
  rw [total_boundary B ed] at z
  have E:Tendsto (fun y:ℝ=>y) (𝓝[>] 0) (𝓝 0):=nhdsWithin_le_nhds
  have rat:=(((z.const_mul e).const_mul 2).const_sub (1:ℝ)).div
    (((z.const_mul e).const_mul 2).const_add (1:ℝ)) (by simp)
  simpa [sphereMinus] using E.mul (continuous_sqrt.continuousAt.tendsto.comp rat)

#print axioms fixed_flux
#print axioms total_flux_limit
#print axioms sphere_collapse
end AdS5CFT4.Moduli.LLM.Flux.Multi
