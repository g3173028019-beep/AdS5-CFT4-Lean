import AdS5CFT4.Moduli.LLMFluxRingFields
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Pullback of the LLM magnetic two-form to fixed (t,y) in the black
annulus. We take the charge orientation: minus the dr∧dφ orientation
of the standard tilded magnetic component. In the Cartesian Hodge star
the polar area Jacobian is r. The derivative of the edge-divergent V
is not discarded pointwise: its exact integral is computed at each y
before sending the two boundary circles to the color interfaces. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Flux
open Real Set Metric Filter MeasureTheory
open scoped Topology Interval
theorem polar_jacobian(r θ:ℝ):cos θ*(r*cos θ)-(-r*sin θ)*sin θ=r:=by
  linear_combination r*(sin_sq_add_cos_sq θ)

theorem radial_disc_smooth {R y:ℝ}(hR:0<R)(hy:0<y):
    ContDiff ℝ 1 (fun r↦disc R r y):=by
  unfold disc B;apply ContDiff.sqrt
  · fun_prop
  · intro r;positivity

theorem radial_fields_smooth {R y:ℝ}(hR:0<R)(hy:0<y):
    ContDiff ℝ 1 (fun r↦diskZ R r y) ∧ ContDiff ℝ 1 (fun r↦diskV R r y) :=by
  have d:=radial_disc_smooth hR hy
  have dn:∀r,disc R r y≠0:=fun r↦(disc_pos hR hy r).ne'
  constructor
  · unfold diskZ B;fun_prop (disch:=first |assumption|exact fun r↦mul_ne_zero two_ne_zero (dn r))
  · unfold diskV A;fun_prop (disch:=assumption)

theorem radial_source_continuous {a b y:ℝ}(ha:0<a)(ab:a<b)(hy:0<y):
    Continuous (fun r↦chargeSource a b r y):=by
  have s{R:ℝ}(hR:0<R):Continuous (fun r↦slope R r y):=by
    have dc:Continuous (fun r↦disc R r y):=(radial_disc_smooth hR hy).continuous
    unfold slope dyZ;fun_prop (disch:=exact fun r↦pow_ne_zero _ (disc_pos hR hy r).ne')
  have za:=(radial_fields_smooth ha hy).1.continuous
  have zb:=(radial_fields_smooth (ha.trans ab) hy).1.continuous
  have sa:=s ha;have sb:=s (ha.trans ab)
  unfold chargeSource ringSlope ringZ;fun_prop

theorem radial_gauge_smooth {a b y:ℝ}(ha:0<a)(ab:a<b)(hy:0<y):
    ContDiff ℝ 1 (fun r↦potentialPhi a b r y):=by
  obtain ⟨za,va⟩:=radial_fields_smooth ha hy
  obtain ⟨zb,vb⟩:=radial_fields_smooth (ha.trans ab) hy
  have zr:ContDiff ℝ 1 (fun r↦ringZ a b r y):=by unfold ringZ;fun_prop
  have den:∀r,1+2*ringZ a b r y≠0:=fun r↦(ring_positive_den ha ab hy r).ne'
  unfold potentialPhi magneticBt ringV;fun_prop (disch:=assumption)

/-- Original oriented LLM two-form per unit φ angle; it uses the
literal y³ times geometric scalar derivative and the *total* radial
derivative of the magnetic scalar times Kaluza–Klein connection. -/
def magneticPolar(a b y r:ℝ):ℝ:=
  -deriv (fun s↦potentialPhi a b s y) r+
   r/4*y^3*deriv (fun s↦(ringZ a b r s-1/2)/s^2) y

theorem fixed_height_flux {a b y:ℝ}(ha:0<a)(ab:a<b)(hy:0<y):
    (∫r in a..b,magneticPolar a b y r)=potentialPhi a b a y-potentialPhi a b b y+
    (∫r in a..b,r*chargeSource a b r y)/4:=by
  let p:ℝ→ℝ:=fun s↦potentialPhi a b s y
  have sm:ContDiff ℝ 1 p:=radial_gauge_smooth ha ab hy
  have dp:Continuous (deriv p):=sm.continuous_deriv (by norm_num)
  have cc:=radial_source_continuous ha ab hy
  have ci:Continuous (fun r↦(r*chargeSource a b r y)/4):=by fun_prop
  have point(r:ℝ):magneticPolar a b y r= -deriv p r + (r*chargeSource a b r y)/4:=by
    rw [magneticPolar,(source_jet ha ab hy r).deriv];change -deriv p r+_ = _;field_simp
  simp_rw [point];rw [intervalIntegral.integral_add (f:=fun r↦ -deriv p r) (a:=a) (b:=b) (dp.neg.intervalIntegrable _ _) (ci.intervalIntegrable _ _),
    intervalIntegral.integral_neg,intervalIntegral.integral_deriv_eq_sub (fun x _↦(sm.differentiable (by norm_num)).differentiableAt) (dp.intervalIntegrable _ _)]
  simp_rw [div_eq_mul_inv];rw [intervalIntegral.integral_mul_const];dsimp [p];ring

theorem radial_source_limit {a b:ℝ}(ha:0<a)(ab:a<b):
    Tendsto (fun y↦∫r in a..b,r*chargeSource a b r y) (𝓝[>] 0) (𝓝 (b^2-a^2)):=by
  have c: (∫r in a..b,r*2)=b^2-a^2:=by rw [intervalIntegral.integral_mul_const,integral_id];ring
  rw [←c];apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _↦3*b)
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with y hy
    exact (continuous_id.mul (radial_source_continuous ha ab hy)).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with y hy
    filter_upwards with r;intro hr;rw [uIoc_of_le ab.le] at hr
    have rp:0<r:=ha.trans hr.1
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos rp]
    calc
      _≤r*3:=mul_le_mul_of_nonneg_left (source_bound ha ab hy r) rp.le
      _≤3*b:=by linarith [hr.2]
  · exact intervalIntegrable_const
  · filter_upwards [volume.ae_ne b] with r ne;intro hr;rw [uIoc_of_le ab.le] at hr
    exact (interior_source ha hr.1 (lt_of_le_of_ne hr.2 ne)).const_mul r

theorem magnetic_annulus_limit {a b:ℝ}(ha:0<a)(ab:a<b):
    Tendsto (fun y↦∫r in a..b,magneticPolar a b y r) (𝓝[>] 0) (𝓝 ((b^2-a^2)/4)):=by
  obtain ⟨⟨z1,v1⟩,⟨z2,v2⟩⟩:=edges ha ab
  have p1:=(edge_gauge z1 v1).1
  have p2:=(edge_gauge z2 v2).1
  have h:=(p1.sub p2).add ((radial_source_limit ha ab).div_const 4)
  simp only [sub_self,zero_add] at h
  apply h.congr';filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with y hy using (fixed_height_flux ha ab hy).symm
#print axioms fixed_height_flux
#print axioms magnetic_annulus_limit
end AdS5CFT4.Moduli.LLM.Flux
