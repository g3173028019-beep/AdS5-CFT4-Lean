import AdS5CFT4.Moduli.LocalizedSphere8
noncomputable section
namespace AdS5CFT4.Protected.D4R4Angular
open Real MeasureTheory Set AdS5CFT4.Moduli.Localized
open scoped RealInnerProductSpace
local instance : IsFiniteMeasure sphere8Measure:=inferInstanceAs (IsFiniteMeasure ((volume:Measure Ambient9).toSphere))
def area : ℝ:=32*π^4/105
def coord(u:Ambient9)(w:Sphere8):ℝ:=inner ℝ u w.val
def mean(f:Sphere8→ℝ):ℝ:=(∫w,f w ∂sphere8Measure)/area
lemma coord_cont(u:Ambient9):Continuous (coord u):=(innerSL ℝ u).continuous.comp continuous_subtype_val
lemma coord_bound(u:Ambient9)(w:Sphere8):|coord u w|≤‖u‖:=by
 have H:‖w.val‖=1:=by simpa [Metric.mem_sphere,dist_zero_right] using w.property
 simpa [coord,H] using abs_real_inner_le_norm u w.val
lemma power_L1(u:Ambient9)(m:ℕ):Integrable (fun w:Sphere8=>(coord u w)^m) sphere8Measure:=by
 apply Integrable.of_bound ((coord_cont u).pow _).aestronglyMeasurable (‖u‖^m)
 exact Filter.Eventually.of_forall (fun w=>by rw [Real.norm_eq_abs];change |(coord u w)^m|≤_;rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (coord_bound u w) _)
lemma mean_const(c:ℝ):mean (fun _=>c)=c:=by
 unfold mean area
 rw [integral_const,smul_eq_mul,sphere8_area]
 field_simp [Real.pi_ne_zero] <;>ring
lemma mean_scale(a:ℝ)(f:Sphere8→ℝ):mean (fun w=>a*f w)=a*mean f:=by unfold mean;rw [integral_const_mul];ring
lemma mean_add {f g:Sphere8→ℝ}(I:Integrable f sphere8Measure)(J:Integrable g sphere8Measure):mean (fun w=>f w+g w)=mean f+mean g:=by unfold mean;rw [integral_add I J];ring
lemma mean_sub {f g:Sphere8→ℝ}(I:Integrable f sphere8Measure)(J:Integrable g sphere8Measure):mean (fun w=>f w-g w)=mean f-mean g:=by unfold mean;rw [integral_sub I J];ring
lemma mean_sub_point (f g:Sphere8→ℝ)(I:Integrable f sphere8Measure)(J:Integrable g sphere8Measure):
 mean (fun w=>f w-g w)=mean f-mean g :=mean_sub I J
lemma mean_add_point (f g:Sphere8→ℝ)(I:Integrable f sphere8Measure)(J:Integrable g sphere8Measure):
 mean (fun w=>f w+g w)=mean f+mean g :=mean_add I J
lemma mean_quad_sub (f g h k:Sphere8→ℝ)(I:Integrable f sphere8Measure)(J:Integrable g sphere8Measure)(K:Integrable h sphere8Measure)(L:Integrable k sphere8Measure):
 mean (fun w=>f w+g w-h w-k w)=mean f+mean g-mean h-mean k:=by
 have A:=mean_sub_point (fun w=>f w+g w-h w) k ((I.add J).sub K) L
 have B:=mean_sub_point (fun w=>f w+g w) h (I.add J) K
 rw [A,B,mean_add_point f g I J]
lemma mean_quad_alt (f g h k:Sphere8→ℝ)(I:Integrable f sphere8Measure)(J:Integrable g sphere8Measure)(K:Integrable h sphere8Measure)(L:Integrable k sphere8Measure):
 mean (fun w=>f w-g w+h w-k w)=mean f-mean g+mean h-mean k:=by
 have A:=mean_sub_point (fun w=>f w-g w+h w) k ((I.sub J).add K) L
 have B:=mean_add_point (fun w=>f w-g w) h (I.sub J) K
 rw [A,B,mean_sub_point f g I J]
/-- True homogeneous extension of measured unit-beam moments. -/
theorem all_vector_moment(m:ℕ)(hm:m≠0)(c:ℝ)(H:∀u:Ambient9,‖u‖=1→mean (fun w=>(coord u w)^m)=c)(u:Ambient9):
 mean (fun w=>(coord u w)^m)=‖u‖^m*c:=by
 by_cases E:u=0
 · subst u;simp [coord,zero_pow hm,mean_const]
 · have P:0<‖u‖:=norm_pos_iff.2 E
   let v:Ambient9:=(‖u‖⁻¹:ℝ)•u
   have V:‖v‖=1:=by unfold v;rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 P),inv_mul_cancel₀ P.ne']
   have J(w:Sphere8):coord u w=‖u‖*coord v w:=by
    unfold v coord;rw [real_inner_smul_left];field_simp [P.ne']
   have K:(fun w:Sphere8=>(coord u w)^m)=fun w=>‖u‖^m*(coord v w)^m:=by funext w;rw [J,mul_pow]
   rw [K,mean_scale,H v V]

def pair(u v:Ambient9)(w:Sphere8):ℝ:=(coord u w)^2*(coord v w)^2
lemma actual_polarization(u v:Ambient9)(w:Sphere8):pair u v w=1/12*((coord (u+v) w)^4+(coord (u-v) w)^4-2*(coord u w)^4-2*(coord v w)^4):=by
 simp [pair,coord,inner_add_left,inner_sub_left] <;>ring
lemma pair_L1(u v:Ambient9):Integrable (pair u v) sphere8Measure:=by
 have H:(pair u v)=fun w=>1/12*((coord (u+v) w)^4+(coord (u-v) w)^4-2*(coord u w)^4-2*(coord v w)^4):=funext (actual_polarization u v)
 rw [H]
 exact ((((power_L1 (u+v) 4).add (power_L1 (u-v) 4)).sub ((power_L1 u 4).const_mul 2)).sub ((power_L1 v 4).const_mul 2)).const_mul _

theorem actual_mixed_fourth(H4:∀u:Ambient9,‖u‖=1→mean (fun w=>(coord u w)^4)=1/33)(u v:Ambient9):
 mean (pair u v)=(‖u‖^2*‖v‖^2+2*(inner ℝ u v)^2)/99:=by
 have E:(pair u v)=fun w=>1/12*((coord (u+v) w)^4+(coord (u-v) w)^4-2*(coord u w)^4-2*(coord v w)^4):=funext (actual_polarization u v)
 rw [E,mean_scale,mean_quad_sub (fun w=>(coord (u+v) w)^4) (fun w=>(coord (u-v) w)^4) (fun w=>2*(coord u w)^4) (fun w=>2*(coord v w)^4) (power_L1 (u+v) 4) (power_L1 (u-v) 4) ((power_L1 u 4).const_mul 2) ((power_L1 v 4).const_mul 2),mean_scale,mean_scale]
 simp_rw [all_vector_moment 4 (by decide) (1/33) H4]
 rw [show ‖u+v‖^4=(‖u+v‖^2)^2 by ring,show ‖u-v‖^4=(‖u-v‖^2)^2 by ring,norm_add_sq_real,norm_sub_sq_real]
 ring

def kernel(c:ℝ):ℝ:=(3+c^2)/2
def zonal(c:ℝ):ℝ:=(9*c^2-1)/8
/-- S8 convolution of the actual D⁴R⁴ angular scalar numerator. -/
theorem actual_spin_zero(H2:∀u:Ambient9,‖u‖=1→mean (fun w=>(coord u w)^2)=1/9)(u:Ambient9)(hu:‖u‖=1):
 mean (fun w=>kernel (coord u w))=14/9:=by
 have E:(fun w=>kernel (coord u w))=fun w=>(3/2:ℝ)+(1/2)*(coord u w)^2:=by funext w;unfold kernel;ring
 rw [E,mean_add (integrable_const _) ((power_L1 u 2).const_mul _),mean_const,mean_scale,H2 u hu];norm_num

theorem actual_spin_two(H2:∀u:Ambient9,‖u‖=1→mean (fun w=>(coord u w)^2)=1/9)
 (H4:∀u:Ambient9,‖u‖=1→mean (fun w=>(coord u w)^4)=1/33)(u v:Ambient9)(hu:‖u‖=1)(hv:‖v‖=1):
 mean (fun w=>kernel (coord u w)*zonal (coord v w))=zonal (inner ℝ u v)/99:=by
 have E:(fun w=>kernel (coord u w)*zonal (coord v w))=fun w=>1/16*(27*(coord v w)^2-3+9*pair u v w-(coord u w)^2):=by
  funext w;unfold kernel zonal pair;ring
 have I:Integrable (fun _:Sphere8=>(3:ℝ)) sphere8Measure:=integrable_const _
 rw [E,mean_scale,mean_quad_alt (fun w=>27*(coord v w)^2) (fun _=>3) (fun w=>9*pair u v w) (fun w=>(coord u w)^2) ((power_L1 v 2).const_mul 27) I ((pair_L1 u v).const_mul 9) (power_L1 u 2),mean_scale,mean_const,mean_scale,H2 u hu,H2 v hv,actual_mixed_fourth H4 u v,hu,hv]
 unfold zonal;ring
lemma actual_angular_polynomial(s x:ℝ):
 s^2+(-s*(1-x)/2)^2+(-s*(1+x)/2)^2=s^2*kernel x:=by unfold kernel;ring
lemma actual_ratio:(14/9:ℝ)/(1/99)=154:=by norm_num
#print axioms all_vector_moment
#print axioms actual_mixed_fourth
#print axioms actual_spin_zero
#print axioms actual_spin_two
#print axioms actual_angular_polynomial
end AdS5CFT4.Protected.D4R4Angular
