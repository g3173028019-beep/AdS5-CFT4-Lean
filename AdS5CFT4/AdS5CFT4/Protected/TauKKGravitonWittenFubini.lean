import AdS5CFT4.Protected.TauKKGravitonWittenMajor
/-! Genuine signed Feynman parameter/spacetime Fubini with the
strict non-extremal absolute majorant. The off-diagonal spatial
component has exactly the usual centered Gaussian moment
cancellation, here without conditional five-dimensional slicing. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.TauGraviton.WittenRead
open Real MeasureTheory Set Witten Witten.Contact EinsteinShear
open Witten.Contact.Second (weightT ray_weight beta_weight shifted_moment)

def markedJoint(k l:ℕ)(a b:E4)(i j:Fin 4)(t:ℝ)(Z:Point 4):ℝ:=
 num i j Z.2 a b*joint (markedData k l) a b t Z

lemma joint_fixed_section(k l:ℕ)(a b:E4)(i j:Fin 4){z:ℝ}(hz:0<z)(x:E4):
 Integrable (fun t=>markedJoint k l a b i j t (z,x)) rayMeasure ∧
 (∫t,markedJoint k l a b i j t (z,x) ∂rayMeasure)=
 beta (markedData k l).b (markedData k l).a*markedDensity k l a b i j (z,x):=by
 have H:Integrable (fun t=>joint (markedData k l) a b t (z,x)) rayMeasure:=by
  apply Integrable.of_integral_ne_zero
  rw [feed _ a b x hz,frame_factor _ a b x hz]
  exact (mul_pos (beta_pos (markedData k l).hb (markedData k l).ha) (by positivity)).ne'
 unfold markedJoint markedDensity
 exact ⟨H.const_mul _,by rw [integral_const_mul,feed _ a b x hz];ring⟩

lemma norm_joint_section(k l:ℕ)(a b:E4)(i j:Fin 4){z:ℝ}(hz:0<z)(x:E4):
 (∫t,‖markedJoint k l a b i j t (z,x)‖ ∂rayMeasure)=
 beta (markedData k l).b (markedData k l).a*‖markedDensity k l a b i j (z,x)‖:=by
 have E(t:ℝ)(ht:0<t):‖markedJoint k l a b i j t (z,x)‖=
  |num i j x a b| *joint (markedData k l) a b t (z,x):=by
  unfold markedJoint
  dsimp only
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (joint_nonneg _ a b ht hz x)]
 rw [setIntegral_congr_fun (measurableSet_Ioi (a:=(0:ℝ))) (fun t ht=>E t ht),integral_const_mul,feed _ a b x hz]
 unfold markedDensity
 rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0≤frameDensity (markedData k l) a b (z,x) by rw [frame_factor _ a b x hz];positivity)]
 ring

theorem actual_signed_all(k l:ℕ){a b:E4}(ab:a≠b)(i j:Fin 4):
 Integrable (Function.uncurry (markedJoint k l a b i j)) (rayMeasure.prod (halfSpace 4)):=by
 let F:=fun Z:Point 4=>fun t:ℝ=>markedJoint k l a b i j t Z
 have M:Measurable (Function.uncurry F):=by
  unfold F Function.uncurry markedJoint num joint mixedDen;fun_prop
 have hz:∀ᵐ Z:Point 4 ∂(halfSpace 4),0<Z.1:=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
 have J:Integrable (Function.uncurry F) ((halfSpace 4).prod rayMeasure):=by
  apply (integrable_prod_iff M.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [hz] with Z hZ
    exact (joint_fixed_section k l a b i j hZ Z.2).1
  · apply ((actual_marked_L1 k l ab i j).norm.const_mul
      (beta (markedData k l).b (markedData k l).a)).congr
    filter_upwards [hz] with Z hZ
    exact (norm_joint_section k l a b i j hZ Z.2).symm
 exact J.swap

lemma shiftedJ(k l:ℕ)(a b:E4){z t:ℝ}(hz:0<z)(ht:0<t)(u:E4):
 joint (markedData k l) a b t (z,u+center t a b)=
 (z^(2*(markedData k l).u-1)*t^((markedData k l).b-1)*(1+t)^(-(markedData k l).s))*
 weight (k+l+10) (z^2+shiftMass t (dist a b)) u 0:=by
 have sq:=square ht z (u+center t a b) a b
 have D:dist (u+center t a b) (center t a b)=‖u‖:=by simp [dist_eq_norm]
 have hM:0≤‖u‖^2+(z^2+shiftMass t (dist a b)):=by unfold shiftMass;positivity
 have hS:(markedData k l).a+(markedData k l).b=((k+l+10:ℕ):ℝ):=(marked_read k l).2.2.2.2
 unfold joint mixedDen
 rw [sq,D,mul_rpow (by positivity) hM,hS]
 unfold weight
 rw [dist_zero_right,(marked_read k l).2.2.2.2,rpow_neg hM,rpow_natCast]
 ring

theorem actual_spatial_moment(k l:ℕ)(a b:E4){z t:ℝ}(hz:0<z)(ht:0<t){i j:Fin 4}(ij:i≠j):
 (∫x:E4,markedJoint k l a b i j t (z,x))=
 -(b i-a i)*(b j-a j)*weightT t*(∫x:E4,joint (markedData k l) a b t (z,x)):=by
 let c:=center t a b
 let M:=z^2+shiftMass t (dist a b)
 let L:=z^(2*(markedData k l).u-1)*t^((markedData k l).b-1)*(1+t)^(-(markedData k l).s)
 have hM:0<M:=by unfold M;unfold shiftMass;positivity
 have hs:3<((k+l+10:ℕ):ℝ):=by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) l]
 have e(v:E4):markedJoint k l a b i j t (z,v+c)=
  L*((v i+(c i-a i))*(v j+(c j-b j))*weight (k+l+10) M v 0):=by
  unfold markedJoint
  rw [show c=center t a b by rfl,shiftedJ k l a b hz ht]
  unfold num;simp only [PiLp.add_apply];unfold L M;ring
 have H:=integral_add_right_eq_self (μ:=volume) (fun v:E4=>markedJoint k l a b i j t (z,v)) c
 rw [integral_congr_ae (ae_of_all _ e),integral_const_mul,shifted_moment hM hs ij] at H
 have U:=integral_add_right_eq_self (μ:=volume) (fun v:E4=>joint (markedData k l) a b t (z,v)) c
 rw [show c=center t a b by rfl] at U
 simp_rw [shiftedJ k l a b hz ht] at U
 rw [integral_const_mul] at U
 change L*((c i-a i)*(c j-b j)*(∫u:E4,weight (k+l+10) M u 0))=(∫v:E4,markedJoint k l a b i j t (z,v)) at H
 change L*(∫u:E4,weight (k+l+10) M u 0)=∫v:E4,joint (markedData k l) a b t (z,v) at U
 have a':c i-a i=t/(1+t)*(b i-a i):=Mark.center_read a b ht i
 have b':c j-b j=(a j-b j)/(1+t):=by unfold c Witten.Contact.center;simp [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul];field_simp [show 1+t≠0 by positivity] <;>ring
 rw [←H,a',b',←U,weightT]
 field_simp [show 1+t≠0 by positivity] <;>ring

#print axioms actual_signed_all
#print axioms actual_spatial_moment
end AdS5CFT4.Protected.KK.ThreeForm.TauGraviton.WittenRead
