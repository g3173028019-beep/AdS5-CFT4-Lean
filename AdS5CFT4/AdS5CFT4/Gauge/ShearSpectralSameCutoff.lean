import AdS5CFT4.Gauge.ShearSpectralFluxLimit
/-! # Equal geometric cutoffs, not frequency-dependent contact fitting
The optical radius x differs from the original geometric radius y by
O(y⁵/q⁴) at fixed q. The vacuum normal momentum is singular as y⁻²;
the mismatch still vanishes. Thus the canonical relative coefficient from
the optical half-line is the actual equal-geometric-cutoff coefficient.
-/
noncomputable section
namespace AdS5CFT4.Gauge.ShearSpectral
open Real Set Filter MeasureTheory
open scoped Topology
theorem fixed_inverse_zero {q:ℝ} (p:0<q):
    Tendsto (fun x=>σ (x/q)) (𝓝[>] (0:ℝ)) (𝓝[>] (0:ℝ)):=by
  have i:Tendsto (fun x:ℝ=>x) (𝓝[>] 0) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have a:=i.div_const q;simp only [zero_div] at a
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · apply squeeze_zero' _ _ a
    · filter_upwards [self_mem_nhdsWithin] with x (h:0<x)
      exact (inverse_bound (div_pos h p)).1.le
    · filter_upwards [self_mem_nhdsWithin] with x (h:0<x)
      exact (inverse_bound (div_pos h p)).2
  · filter_upwards [self_mem_nhdsWithin] with x (h:0<x)
    exact (inverse_bound (div_pos h p)).1
theorem fixed_y_zero {q:ℝ} (p:0<q):Tendsto (y q) (𝓝[>] 0) (𝓝[>] 0):=by
  have a:=fixed_inverse_zero p
  apply tendsto_nhdsWithin_iff.mpr
  exact ⟨by change Tendsto (fun x=>q*σ (x/q)) (𝓝[>] 0) (𝓝 0);simpa using (a.mono_right nhdsWithin_le_nhds).const_mul q,by filter_upwards [self_mem_nhdsWithin] with x (h:0<x);exact (scaled_inverse p h).1.1⟩
theorem discrepancy_bound {q x:ℝ} (p:0<q) (h:0<x):
    0≤(x-y q x)/(y q x)^3 ∧
    (x-y q x)/(y q x)^3 ≤ (σ (x/q))^2/(5*q^2*black (σ (x/q))):=by
  obtain ⟨s,E⟩:=inverse_spec (div_pos h p)
  have g:=deviation s
  have yy:0<y q x:=(scaled_inverse p h).1.1
  have eq:x=q*T (σ (x/q)):=by rw [E];field_simp [p.ne']
  have d:(x-y q x)=q*(T (σ (x/q))-σ (x/q)):=by
    unfold y
    calc x-q*σ (x/q)=q*T (σ (x/q))-q*σ (x/q):=congrArg (fun u=>u-q*σ (x/q)) eq
      _=_:=by ring
  have nn:0<black (σ (x/q)):=bpos ⟨s.1.le,s.2⟩
  constructor
  · rw [d];exact div_nonneg (mul_nonneg p.le (sub_nonneg.mpr (T_ge s))) (pow_nonneg yy.le _)
  · rw [d];unfold y
    calc _≤q*((σ (x/q))^5/(5*black (σ (x/q))))/(q*σ (x/q))^3:=
       div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left g.2 p.le) (pow_nonneg yy.le _)
         _=_:=by field_simp [p.ne',s.1.ne',nn.ne'] <;>ring
theorem discrepancy_zero {q:ℝ} (p:0<q):
    Tendsto (fun x=>(x-y q x)/(y q x)^3) (𝓝[>] 0) (𝓝 0):=by
  have a:=fixed_inverse_zero p
  have c:ContinuousAt (fun s:ℝ=>s^2/(5*q^2*black s)) 0:=by unfold black;fun_prop (disch:=positivity)
  have v:=c.tendsto.comp (a.mono_right nhdsWithin_le_nhds)
  have e:(fun s:ℝ=>s^2/(5*q^2*black s)) 0=0:=by simp
  change Tendsto (fun x=>(σ (x/q))^2/(5*q^2*black (σ (x/q)))) (𝓝[>] 0) (𝓝 (0^2/(5*q^2*black 0))) at v
  norm_num at v
  apply squeeze_zero' _ _ v
  · filter_upwards [self_mem_nhdsWithin] with x (h:0<x);exact (discrepancy_bound p h).1
  · filter_upwards [self_mem_nhdsWithin] with x (h:0<x);exact (discrepancy_bound p h).2
theorem cutoff_equiv {q:ℝ} (p:0<q):
    Tendsto (fun x=>vacuumFlux x-vacuumFlux (y q x)) (𝓝[>] 0) (𝓝 0):=by
  have V:=UV_vacuum.1
  have H:∀ᶠ x:ℝ in 𝓝[>] 0,‖U x‖<2:=by
    have b:=V.norm;rw [norm_one] at b
    exact b.eventually (Iio_mem_nhds (by norm_num:(1:ℝ)<2))
  obtain ⟨δ,d,stable⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp H
  have B:=((discrepancy_zero p).const_mul 2);simp only [mul_zero] at B
  apply squeeze_zero_norm' _ B
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds d)] with x (h:0<x) (hx:x<δ)
  have y0:0<y q x:=(scaled_inverse p h).1.1
  have le:y q x≤x:=by have e:=inverse_spec (div_pos h p);unfold y;calc _≤q*T (σ (x/q)):=mul_le_mul_of_nonneg_left (T_ge e.1) p.le
                                                      _=_:=by rw [e.2];field_simp [p.ne']
  rcases le.eq_or_lt with eq|lt
  · rw [eq,sub_self,sub_self,norm_zero];simp
  · obtain ⟨c,cI,eq⟩:=exists_hasDerivAt_eq_slope vacuumFlux (fun t=>w0 t*U t) lt
      (fun t ht=>(vacuumFlux_d (y0.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht=>vacuumFlux_d (y0.trans ht.1))
    have pos:=y0.trans cI.1
    have n:‖U c‖≤2:=(stable ⟨pos,cI.2.trans hx⟩).le
    have e:vacuumFlux x-vacuumFlux (y q x)=w0 c*U c*(x-y q x):=by rw [eq];field_simp [sub_ne_zero.mpr lt.ne'] <;>ring
    rw [e,norm_mul,norm_mul,Real.norm_eq_abs (w0 c),abs_of_nonneg (by unfold w0;positivity:0≤w0 c),Real.norm_eq_abs (x-y q x),abs_of_pos (sub_pos.mpr lt)]
    have w:w0 c≤1/(y q x)^3:=by unfold w0;exact one_div_le_one_div_of_le (pow_pos y0 3) (pow_le_pow_left₀ y0.le cI.1.le 3)
    calc _≤(1/(y q x)^3)*2*(x-y q x):=mul_le_mul_of_nonneg_right (mul_le_mul w n (norm_nonneg _) (by positivity)) (sub_nonneg.mpr lt.le)
         _=_:=by ring
#print axioms cutoff_equiv
end AdS5CFT4.Gauge.ShearSpectral

