import AdS5CFT4.Gauge.BulkSoundEvans

/-! # Vanishing first variation of the normalized normalizable acoustic profile
On the sound branch c'=−i/3 the entire order-q forcing, including its
speed shift, cancels. Therefore ∂_u(Y/u²)=o(q) as a uniform function,
not merely at sampled radii. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound
open Complex Filter Set
open scoped Topology

theorem projected_scale {c q : ℂ} (ok : good c q) (nq : q≠0) :
    q⁻¹•solveD c q=project c ((2*I*c)•(w2 c*solveD c q)+
      (lead c q/q)•(w1 c*profile c q)+q•(w3 c*profile c q)) := by
  calc q⁻¹•solveD c q=q⁻¹•(project c (drive c q)):=by rw [←radial_fixed ok]
       _ = _ := by
         rw [←map_smul];congr 1;ext u
         change q⁻¹*((2*I*c*q*w2 c u)*solveD c q u+(lead c q*w1 c u+q^2*w3 c u)*profile c q u)=
           2*I*c*(w2 c u*solveD c q u)+(lead c q/q)*(w1 c u*profile c q u)+q*(w3 c u*profile c q u)
         field_simp [nq];ring

set_option maxHeartbeats 700000 in
theorem flat_profile {b : ℂ} (hb : b^2=1/3) {c : ℂ→ℂ} (cb : c 0=b) (cd : HasDerivAt c (-I/3) 0) :
    Tendsto (fun q=>q⁻¹•solveD (c q) q) (𝓝[≠] 0) (𝓝 (0:S)) ∧
    Tendsto (fun q=>h2 (c q) q/q) (𝓝[≠] 0) (𝓝 (0:ℂ)) := by
  have C : Tendsto c (𝓝[≠] 0) (𝓝 b) := cb ▸ cd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have Q : Tendsto (id:ℂ→ℂ) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have slope : Tendsto (fun t : ℂ=>(c t-b)/t) (𝓝[≠] 0) (𝓝 (-I/3)) := by
    apply cd.tendsto_slope.congr';filter_upwards with t;rw [slope_def_field,cb,sub_zero]
  have A : Tendsto (fun t : ℂ=>alpha (c t)/t) (𝓝[≠] 0) (𝓝 (-2*I*b)) := by
    have e:=(C.add (tendsto_const_nhds (x:=b))).mul slope |>.const_mul (3:ℂ)
    have v : 3*((b+b)*(-I/3))= -2*I*b := by ring
    rw [v] at e;apply e.congr';filter_upwards [self_mem_nhdsWithin] with t ht;change t≠0 at ht
    unfold alpha;field_simp [ht];linear_combination -3*hb
  have ac : Tendsto (fun q=>alpha (c q)) (𝓝[≠] 0) (𝓝 0) := by
    have k := (show Continuous alpha by unfold alpha;fun_prop).continuousAt.tendsto.comp C
    simpa only [center hb,Function.comp_def] using k
  have l : Tendsto (fun t : ℂ=>lead (c t) t/t) (𝓝[≠] 0) (𝓝 0) := by
    have e:=(A.const_mul (-4:ℂ)).add ((C.const_mul (4*I)).mul (ac.sub_const 2))
    rw [show -4*(-2*I*b)+((4*I)*b)*(0-2)=0 by ring] at e
    apply e.congr';filter_upwards [self_mem_nhdsWithin] with t ht;change t≠0 at ht
    unfold lead;field_simp [ht]
  have J : Tendsto (fun q : ℂ=>(q,c q)) (𝓝[≠] 0) (𝓝 (0,b)) := Q.prodMk_nhds C
  have g:=sound_good hb
  obtain ⟨a,bv,v⟩:=weights (z:=((0,b):Params)) g.1
  obtain ⟨s,y,_,_,_⟩:=actual_regular (z:=(0,b)) g
  have d:=s.continuousAt.tendsto.comp J;have Y:=y.continuousAt.tendsto.comp J
  have k:=bv.continuousAt.tendsto.comp J
  have M:=(op_regular (z:=(0,b)) g.1).2.1.continuousAt.tendsto.comp J
  have D : Tendsto (fun q=>q⁻¹•solveD (c q) q) (𝓝[≠] 0) (𝓝 (0:S)) := by
    have inner:= (((C.const_mul (2*I)).smul (k.mul d)).add (l.smul ((a.continuousAt.tendsto.comp J).mul Y))).add (Q.smul ((v.continuousAt.tendsto.comp J).mul Y))
    have cont : Continuous (fun u : EndS × S => u.1 u.2) := continuous_fst.clm_apply continuous_snd
    have e:=cont.continuousAt.tendsto.comp (M.prodMk_nhds inner)
    change Tendsto _ _ (𝓝 (project b ((2*I*b)•(w2 b*solveD b 0)+(0:ℂ)•(w1 b*profile b 0)+(0:ℂ)•(w3 b*profile b 0)))) at e
    have Z : (2*I*b)•(w2 b*solveD b 0)+(0:ℂ)•(w1 b*profile b 0)+(0:ℂ)•(w3 b*profile b 0)=(0:S) := by
      rw [(center_actual hb).1,mul_zero];ext x
      change 2*I*b*0+0*(_:_)+0*(_:_)=0;ring
    rw [Z,map_zero] at e
    apply e.congr';filter_upwards [J.eventually (good_near (z:=(0,b)) g),self_mem_nhdsWithin] with q h n
    change good (c q) q at h;change q≠0 at n
    exact (projected_scale (c:=c q) (q:=q) h n).symm
  refine ⟨D,?_⟩
  have e:=(C.const_mul (2*I)).mul (moment.continuous.continuousAt.tendsto.comp (k.mul D))
  change Tendsto _ _ (𝓝 (2*I*b*moment (w2 b*(0:S)))) at e;rw [mul_zero,map_zero,mul_zero] at e
  apply e.congr';filter_upwards with q
  change 2*I*c q * moment (w2 (c q)*(q⁻¹•solveD (c q) q))=_
  rw [mul_smul_comm,map_smul];unfold h2;change 2*I*c q*(q⁻¹*moment _)=_;ring

#print axioms flat_profile
end AdS5CFT4.Gauge.BulkSound
