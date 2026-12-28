import AdS5CFT4.Protected.InternalG3TauSourceLocalBounds
/-! True separated local extremal-source boundary dominated integral,
with exact affine Jacobian. -/
noncomputable section
namespace AdS5CFT4.Protected.InternalG3Tau.ExtremeSource
open Real MeasureTheory Filter Set
open scoped Topology
theorem scaled_local_limit(q:ℕ)(hq:0<q){e B:ℝ}(he:0<e)(x y w:E4)(hx:w≠x)(hy:w≠y)
 (chi:E4→ℝ)(hm:Measurable chi)(hc:ContinuousAt chi w)(bd:∀X,|chi X|≤B)
 (supp:∀X,chi X≠0→ e≤dist X x^2∧e≤dist X y^2):
 Tendsto (fun z=>∫v:E4,scaledFlux q x y w chi z v) (𝓝[>] 0)
  (𝓝 (-4*testValue q x y w chi)):=by
 let p:=q+4
 let M:=B*(e^q)⁻¹*(e^4)⁻¹
 let V:=testValue q x y w chi
 have hp:2<p:=by unfold p;omega
 have I:=shape_integrable p hp
 have hB:0≤B:=(abs_nonneg _).trans (bd w)
 have D:Integrable (fun v:E4=>‖shape p v‖*(M*(2*((q:ℝ)+4)))):=I.norm.mul_const _
 let G:=fun v:E4=>shape p v*V*(2*(q:ℝ)-2*(p:ℝ)*(1+‖v‖^2)⁻¹)
 have T:Tendsto (fun z=>∫v:E4,scaledFlux q x y w chi z v) (𝓝[>] 0) (𝓝 (∫v:E4,G v)):=by
   apply tendsto_integral_filter_of_dominated_convergence (fun v:E4=>‖shape p v‖*(M*(2*((q:ℝ)+4))))
   · filter_upwards [self_mem_nhdsWithin] with z hz
     have A:Measurable (fun v:E4=>moved z w v):=by unfold moved;fun_prop
     have B:Measurable (test q x y w chi z):=by
       unfold test
       exact ((hm.comp A).mul (by unfold short moved;fun_prop)).mul (by unfold short moved;fun_prop)
     have C:Measurable (weight q x y w z):=by unfold weight frac moved;fun_prop
     exact (I.aestronglyMeasurable.mul B.aestronglyMeasurable).mul C.aestronglyMeasurable
   · filter_upwards [self_mem_nhdsWithin] with z hz
     exact ae_of_all _ (fun v=>by
       unfold scaledFlux
       rw [norm_mul,norm_mul,Real.norm_eq_abs (test ..),Real.norm_eq_abs (weight ..),mul_assoc]
       exact mul_le_mul_of_nonneg_left (mul_le_mul (test_bound q he x y w chi bd supp hz v)
         (weight_bound q z hz x y w v) (abs_nonneg _) (by positivity)) (norm_nonneg _))
   · exact D
   · exact ae_of_all _ (fun v=>((test_limit q x y w v chi hc hx hy).const_mul (shape p v)).mul (weight_limit q x y w v hx hy))
 have J:Integrable (fun v:E4=>shape p v*(1+‖v‖^2)⁻¹):=
    Integrable.of_integral_ne_zero (by
      rw [shape_frac_mass p hp]
      have A:2<(p:ℝ):=by exact_mod_cast hp
      exact (div_pos (by linarith) (by positivity)).ne')
 have E:(∫v:E4,G v)= -4*V:=by
   have F(v:E4):G v=V*(2*(q:ℝ)*shape p v-2*(p:ℝ)*(shape p v*(1+‖v‖^2)⁻¹)):=by unfold G;ring
   simp_rw [F]
   rw [integral_const_mul,integral_sub (I.const_mul _) (J.const_mul _),integral_const_mul,integral_const_mul,
      shape_unit_mass p hp,shape_frac_mass p hp]
   have NZ:(p:ℝ)≠0:=by unfold p;positivity
   field_simp [NZ]
   unfold p
   push_cast
   ring
 rwa [E] at T

/-- Literal boundary measure at positive cutoff height. -/
theorem actual_affine_jacobian(z:ℝ)(hz:0<z)(w:E4)(F:E4→ℝ):
 (∫X:E4,F X)=∫v:E4,z^4*F (moved z w v):=by
 rw [integral_const_mul]
 unfold moved
 let G:=fun v:E4=>F (w+v)
 change (∫ X:E4,F X)=z^4*∫ v:E4,G (z•v)
 rw [Measure.integral_comp_smul_of_nonneg volume G z (hR:=hz.le),show Module.finrank ℝ E4=4 by simp [E4,AdS5CFT4.Protected.Witten.E],smul_eq_mul]
 unfold G
 rw [integral_add_left_eq_self F w]
 field_simp [hz.ne']

theorem actual_local_extremal_flux(q:ℕ)(hq:0<q){e B:ℝ}(he:0<e)(x y w:E4)(hx:w≠x)(hy:w≠y)
 (chi:E4→ℝ)(hm:Measurable chi)(hc:ContinuousAt chi w)(bd:∀X,|chi X|≤B)
 (supp:∀X,chi X≠0→e≤dist X x^2∧e≤dist X y^2):
 Tendsto (fun z=>∫X:E4,chi X*sourceFlux q z X x y w) (𝓝[>] 0)
  (𝓝 (-4*sourceNorm q*sourceNorm 4*testValue q x y w chi)):=by
 have S:=(scaled_local_limit q hq he x y w hx hy chi hm hc bd supp).const_mul (sourceNorm q*sourceNorm 4)
 rw [show sourceNorm q*sourceNorm 4*(-4*testValue q x y w chi)=
    -4*sourceNorm q*sourceNorm 4*testValue q x y w chi by ring] at S
 apply S.congr'
 filter_upwards [self_mem_nhdsWithin] with z hz
 rw [actual_affine_jacobian z hz w (fun X=>chi X*sourceFlux q z X x y w)]
 simp_rw [actual_scaled_flux q hq z hz x y w _ chi]
 rw [integral_const_mul]

#print axioms actual_local_extremal_flux
end AdS5CFT4.Protected.InternalG3Tau.ExtremeSource
