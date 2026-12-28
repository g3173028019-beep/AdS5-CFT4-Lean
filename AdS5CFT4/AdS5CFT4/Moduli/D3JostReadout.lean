import AdS5CFT4.Moduli.D3PhysicalJost
import AdS5CFT4.Moduli.D3OutgoingReference

/-! Both amplitudes of the complete D3 Jost state at spatial infinity:
unit outgoing wave and zero incoming wave. The oscillatory multiplier
in the latter term has exactly unit norm, so no fictitious phase limit
at infinity needs to be postulated. -/
noncomputable section
namespace AdS5CFT4.Moduli.Absorb.Outer
open Complex Real Set Filter MeasureTheory
open scoped Topology
theorem far_state (a:ℝ):Tendsto (z a) atTop (𝓝 incomingData) :=by
  have li:Tendsto (fun x:ℝ↦1/x) atTop (𝓝[Icc 0 1] 0):=by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun x:ℝ↦x⁻¹) atTop (𝓝 0)),?_⟩
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x h
    exact ⟨by positivity,(div_le_one (by linarith)).mpr h⟩
  let D:=natural a 1 (by norm_num)
  have d: Tendsto D.u (𝓝[Icc 0 1] 0) (𝓝 incomingData):=by
    have h:=D.ct 0 ⟨le_rfl,zero_le_one⟩
    rw [ContinuousWithinAt,D.zero] at h;exact h
  apply (d.comp li).congr';filter_upwards [eventually_ge_atTop (1:ℝ)] with x h
  have p:0≤1/x:=by positivity
  have q:1/x≤1:=(div_le_one (by linarith)).mpr h
  simpa [z,D] using (read_at (a:=a) (R:=1) (by norm_num) p q).symm

theorem osc_suppresses {F g:ℝ→ℂ}(hn:∀x,‖F x‖=1)(h:Tendsto g atTop (𝓝 0)):
    Tendsto (fun x↦F x*g x) atTop (𝓝 0):=by
  rw [tendsto_zero_iff_norm_tendsto_zero] at h ⊢;simpa only [norm_mul,hn,one_mul] using h
theorem radial_readout(a:ℝ):
    Tendsto (fun x↦phys x (z a x)/osc x) atTop (𝓝 1) ∧
    Tendsto (fun x↦momentum x (z a x)/osc x) atTop (𝓝 I) :=by
  have e:Tendsto (fun x↦(z a x).1) atTop (𝓝 1):=(far_state a).fst_nhds
  have s:Tendsto (fun x↦(z a x).2) atTop (𝓝 0):=(far_state a).snd_nhds
  have m:=osc_suppresses (F:=fun x↦osc (-x)/osc x) (by intro x;simp [norm_div,osc_norm]) s
  have add:=e.add m;have sub:=(e.sub m).const_mul I
  simp only [add_zero,sub_zero,mul_one] at add sub
  constructor
  · apply add.congr;intro x;unfold phys;field_simp [show osc x≠0 from Complex.exp_ne_zero _] <;> ring
  · apply sub.congr;intro x;unfold momentum;field_simp [show osc x≠0 from Complex.exp_ne_zero _] <;> ring

def outgoing {a:ℝ}(D:Near.Data a):Prop:=
  Tendsto (fun x:ℝ↦D.g x/(osc x*((x^Jost.p:ℝ):ℂ))) atTop (𝓝 1) ∧
  Tendsto (fun x:ℝ↦D.v x/(osc x*((x^Jost.p:ℝ):ℂ))) atTop (𝓝 I)
theorem physical_outgoing(a:ℝ):outgoing (family a) :=by
  obtain ⟨u,v⟩:=radial_readout a
  have r:Tendsto (fun x:ℝ↦(Jost.p:ℂ)/(x:ℂ)) atTop (𝓝 0):=by
    have e:=(tendsto_inv_atTop_zero : Tendsto (fun x:ℝ↦x⁻¹) atTop (𝓝 0))
    simpa [div_eq_mul_inv] using ((Complex.continuous_ofReal.tendsto 0).comp e).const_mul (Jost.p:ℂ)
  constructor
  · apply u.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    have n:((x^Jost.p:ℝ):ℂ)≠0:=by exact_mod_cast (Real.rpow_pos_of_pos hx _).ne'
    change _ = ((x^Jost.p:ℝ):ℂ)*_/(_*((x^Jost.p:ℝ):ℂ));field_simp [show osc x≠0 from Complex.exp_ne_zero _]
  · have e:=v.add (r.mul u);simp only [zero_mul,add_zero] at e
    apply e.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    have n:((x^Jost.p:ℝ):ℂ)≠0:=by exact_mod_cast (Real.rpow_pos_of_pos hx _).ne'
    change _ = ((x^Jost.p:ℝ):ℂ)*(momentum x (z a x)+(Jost.p:ℂ)/(x:ℂ)*phys x (z a x))/(_*((x^Jost.p:ℝ):ℂ))
    have xx:(x:ℂ)≠0:=by exact_mod_cast hx.ne'
    field_simp [show osc x≠0 from Complex.exp_ne_zero _] <;> ring
theorem reference_outgoing:outgoing Jost.freeData:=⟨Jost.outgoing_amplitude,Jost.outgoing_slope⟩

#print axioms physical_outgoing
end AdS5CFT4.Moduli.Absorb.Outer
