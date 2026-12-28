import AdS5CFT4.Gauge.ShearSpectralWeight
import AdS5CFT4.Gauge.ShearSpectralVacuum
/-! # Positive variational squeeze, uniform up to the true horizon
Vary the actual vacuum solution U on the fixed optical half line. The
vacuum cross term is its on-shell total derivative (handled separately).
A pointwise completed square controls *every* finite-action Dirichlet trial,
not only a guessed first-order perturbed profile. No analyticity of
a retarded solution or spectral dispersion postulate is used here. -/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral
open Real Filter Set MeasureTheory
open scoped Topology
theorem epos (x:ℝ):0≤energy x:=add_nonneg (sq_nonneg _) (sq_nonneg _)
theorem contE : ContinuousOn energy (Ioi (0:ℝ)):=by
  intro x hx;obtain ⟨u,v⟩:=vacuum_wave hx
  exact ((u.continuousAt.pow 2).add (v.continuousAt.pow 2)).continuousWithinAt
theorem contWeights {q:ℝ} (p:0<q):ContinuousOn (Z q) (Ioi (0:ℝ)) ∧ ContinuousOn (lowerW q) (Ioi (0:ℝ)):=by
  have w : ∀ x∈Ioi (0:ℝ),ContinuousAt (wt q) x ∧ ContinuousAt w0 x:=by
    intro x hx
    have a:=scaled_inverse p hx
    have X:0<x:=hx
    exact ⟨continuousAt_const.div (a.2.continuousAt.pow 3) (show (y q x)^3≠0 from pow_ne_zero 3 a.1.1.ne'),continuousAt_const.div (continuousAt_id.pow 3) (show (id x)^3≠0 from pow_ne_zero 3 X.ne')⟩
  have z:∀x∈Ioi (0:ℝ),ContinuousAt (Z q) x:=fun x hx=>((w x hx).1.sub (w x hx).2).const_mul _
  exact ⟨fun x hx=>(z x hx).continuousWithinAt,fun x hx=>((z x hx).mul ((w x hx).2.div (w x hx).1 (one_div_ne_zero (pow_ne_zero _ (scaled_inverse p hx).1.1.ne')))).continuousWithinAt⟩
private theorem dominated {q:ℝ} (p:0<q) (upper:Bool):
   let w:=if upper then Z q else lowerW q
   IntegrableOn (fun x=>w x*energy x) (Ioi (0:ℝ)):=by
  let w:=if upper then Z q else lowerW q
  have c:ContinuousOn w (Ioi (0:ℝ)):=by cases upper <;>first | exact (contWeights p).1 | exact (contWeights p).2
  have a:=physical_moment.1.const_mul 16
  apply a.mono' ((c.mul contE).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  obtain ⟨h,b,k⟩:=weights p hx
  have q1:0≤w x:=by cases upper <;>first | exact h | exact h.trans b
  have q2:w x≤16*x:=by cases upper <;>first | exact k | exact b.trans k
  change ‖w x*energy x‖≤16*(x*energy x)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg q1 (epos x))]
  calc _≤16*x*energy x:=mul_le_mul_of_nonneg_right q2 (epos x)
       _=_:=by ring
private theorem dct (upper:Bool):
    let w:=if upper then Z else lowerW
    Tendsto (fun q=>∫x in Ioi (0:ℝ),w q x*energy x) atTop (𝓝 (6/5)):=by
  let w:=if upper then Z else lowerW
  let μ:=volume.restrict (Ioi (0:ℝ))
  let b:=fun x=>16*(x*energy x)
  let target:=fun x=>3/5*(x*energy x)
  have M:∀ᶠ q:ℝ in atTop,AEStronglyMeasurable (fun x=>w q x*energy x) μ:=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with q p
    cases upper
    · exact (dominated p false).aestronglyMeasurable
    · exact (dominated p true).aestronglyMeasurable
  have B:∀ᶠ q:ℝ in atTop,∀ᵐx ∂μ,‖w q x*energy x‖≤b x:=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with q p
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    obtain ⟨h,l,t⟩:=weights p hx
    have a:0≤w q x:=by cases upper <;>first | exact h | exact h.trans l
    have c:w q x≤16*x:=by cases upper <;>first | exact t | exact l.trans t
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg a (epos _))];exact (mul_le_mul_of_nonneg_right c (epos _)).trans_eq (by unfold b;ring)
  have P:∀ᵐx ∂μ,Tendsto (fun q=>w q x*energy x) atTop (𝓝 (target x)):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have L:Tendsto (fun q=>w q x) atTop (𝓝 (3/5*x)):=by cases upper <;>first | exact (limits hx).1 | exact (limits hx).2
    simpa [target,mul_assoc] using L.mul_const (energy x)
  have v:=tendsto_integral_filter_of_dominated_convergence (μ:=μ) b M B (physical_moment.1.const_mul 16) P
  have t:(∫x,target x ∂μ)=6/5:=by dsimp [target,μ];rw [integral_const_mul,physical_moment.2];norm_num
  rw [t] at v;exact v
theorem dom_upper {q:ℝ} (p:0<q):IntegrableOn (fun x=>Z q x*energy x) (Ioi 0):=dominated p true
theorem dom_lower {q:ℝ} (p:0<q):IntegrableOn (fun x=>lowerW q x*energy x) (Ioi 0):=dominated p false
theorem upper_limit:Tendsto (fun q=>∫x in Ioi (0:ℝ),Z q x*energy x) atTop (𝓝 (6/5)):=dct true
def action (q:ℝ) (v:ℝ→ℝ) (x:ℝ):=
  q^4*w0 x*((v x)^2+(deriv v x)^2)+Z q x*((U x+v x)^2+(V x+deriv v x)^2)
def admissible (q:ℝ) (v:ℝ→ℝ):Prop:=
  DifferentiableOn ℝ v (Ioi 0) ∧ Tendsto v (𝓝[>] 0) (𝓝 0) ∧ IntegrableOn (action q v) (Ioi 0)
def values (q:ℝ):Set ℝ:={a|∃v,admissible q v ∧ a=∫x in Ioi (0:ℝ),action q v x}
def minimum (q:ℝ):=sInf (values q)
private theorem zero_trial {q:ℝ} (p:0<q):(∫x in Ioi (0:ℝ),Z q x*energy x)∈values q:=by
  have e:action q (fun _=>0)=fun x=>Z q x*energy x:=by funext x;simp [action,energy]
  exact ⟨fun _=>0,⟨differentiableOn_const 0,tendsto_const_nhds,by rw [e];exact dominated p true⟩,by rw [e]⟩
private theorem square_lower {b z:ℝ} (B:0<b) (Z:0≤z) (u v:ℝ):
    b*z/(b+z)*u^2≤b*v^2+z*(u+v)^2:=by
  have p:0<b+z:=by linarith
  calc _≤b*z/(b+z)*u^2+((b+z)*v+z*u)^2/(b+z):=le_add_of_nonneg_right (div_nonneg (sq_nonneg _) p.le)
       _=_:=by field_simp [p.ne'];ring
theorem bound_point {q x:ℝ} (p:0<q) (h:0<x) (v:ℝ→ℝ):lowerW q x*energy x≤action q v x:=by
  have w:0<w0 x:=by unfold w0;positivity
  have y0:0<wt q x:=one_div_pos.mpr (pow_pos (scaled_inverse p h).1.1 _)
  obtain ⟨a,b,_⟩:=weights p h
  have A:=square_lower (mul_pos (pow_pos p 4) w) (a.trans b) (U x) (v x)
  have B:=square_lower (mul_pos (pow_pos p 4) w) (a.trans b) (V x) (deriv v x)
  have e:q^4*w0 x*Z q x/(q^4*w0 x+Z q x)=lowerW q x:=by
    have e:q^4*w0 x+Z q x=q^4*wt q x:=by unfold Z;ring
    rw [e];unfold lowerW;field_simp [p.ne',y0.ne'] <;>ring
  rw [e] at A B;unfold energy action;linarith only [A,B]
theorem bracket {q:ℝ} (p:0<q):
    (∫x in Ioi (0:ℝ),lowerW q x*energy x)≤minimum q ∧ minimum q≤(∫x in Ioi (0:ℝ),Z q x*energy x):=by
  have min (a:ℝ) (ha:a∈values q):(∫x in Ioi (0:ℝ),lowerW q x*energy x)≤a:=by
    obtain ⟨v,⟨_,_,i⟩,rfl⟩:=ha
    apply integral_mono_ae (dominated p false) i
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx;exact bound_point p hx v
  exact ⟨le_csInf ⟨_,zero_trial p⟩ min,csInf_le ⟨_,min⟩ (zero_trial p)⟩
theorem true_high_frequency : Tendsto minimum atTop (𝓝 (6/5)):=by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (dct false) (dct true)
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with q h;exact (bracket h).1
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with q h;exact (bracket h).2
#print axioms bracket
#print axioms true_high_frequency
end AdS5CFT4.Gauge.ShearSpectral
