import AdS5CFT4.Protected.MellinRealTransform
/-! Pointwise absolute integrability of the actual projective contact
shape over the whole positive U,V quadrant. The previous measured
real Mellin transform gives a.e. parameter L1; choose a smaller
positive rectangle of nonzero measure and use pointwise monotonicity
in both positive cross ratios. Thus each desired shape, including
V=1 with U tending to zero, has independently justified Fubini. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Mellin
open Real MeasureTheory Set Filter

theorem actual_shape_L1 {d U V:ℝ}(hd:0<d)(hU:0<U)(hV:0<V):
 Integrable (shape d U V) triples:=by
 let b:Strip:=⟨d,d/3,d/3,by positivity,by positivity,by linarith⟩
 have H:=rectangular_weights b
 have A:∀ᵐ uv:Pair ∂pairs,Integrable (fun a=>weights b a uv) triples:=H.prod_left_ae
 let R:Set Pair:=Ioo 0 U ×ˢ Ioo 0 V
 have B:pairs R≠0:=by
   unfold R pairs rayMeasure
   rw [Measure.prod_prod,Measure.restrict_apply measurableSet_Ioo,Measure.restrict_apply measurableSet_Ioo,
     inter_eq_self_of_subset_left (show Ioo (0:ℝ) U ⊆ Ioi 0 from fun _ h=>h.1),
     inter_eq_self_of_subset_left (show Ioo (0:ℝ) V ⊆ Ioi 0 from fun _ h=>h.1)]
   exact mul_ne_zero ((isOpen_Ioo.measure_pos _ ⟨U/2,by constructor <;>linarith⟩).ne')
      ((isOpen_Ioo.measure_pos _ ⟨V/2,by constructor <;>linarith⟩).ne')
 obtain ⟨uv,huv,I⟩:=Measure.exists_mem_of_measure_ne_zero_of_ae B (ae_restrict_of_ae A)
 have up:0<uv.1:=huv.1.1
 have vp:0<uv.2:=huv.2.1
 let fac:=uv.1^(b.s-1)*uv.2^(b.t-1)
 have F:0<fac:=by dsimp [fac];positivity
 have J:Integrable (shape d uv.1 uv.2) triples:=by
   apply (I.const_mul fac⁻¹).congr
   filter_upwards with a
   change fac⁻¹*(fac*shape d uv.1 uv.2 a)=shape d uv.1 uv.2 a
   rw [←mul_assoc,inv_mul_cancel₀ F.ne',one_mul]
 apply J.mono (by unfold shape Q;fun_prop)
 filter_upwards [cone_ae] with a ha
 have x:0<a.2.2:=ha.2.2
 have y:0<a.1:=ha.1
 have z:0<a.2.1:=ha.2.1
 have q0:0<Q uv.1 uv.2 a.2.2 a.1 a.2.1:=by unfold Q;positivity
 have q1:0<Q U V a.2.2 a.1 a.2.1:=by unfold Q;positivity
 have C:Q uv.1 uv.2 a.2.2 a.1 a.2.1≤ Q U V a.2.2 a.1 a.2.1:=by
   unfold Q
   linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right huv.1.2.le x.le) y.le,
     mul_le_mul_of_nonneg_right huv.2.2.le x.le]
 unfold shape
 rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
 exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos q0 C (by linarith)) (by positivity)

#print axioms actual_shape_L1
end AdS5CFT4.Protected.Witten.Contact.Four.Mellin
