import AdS5CFT4.Localization.SurfaceDictionary
/-! # First non-maximal protected one-point insertion Δ=2, k=0
Unlike the maximal-charge mode, the azimuth is absent. Evaluate the
actual two complex planes independently, not by fitting the known
coefficient. Use the given normalized k=0 spherical harmonic in
0805.4199; the remaining constant is a bulk/classical-gauge difference,
not a derivation of the full gauge quantum correction. -/
open Real Complex MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.SurfaceNeutralPrimary
open SurfaceDictionary
def f(b:ℝ)(x:ℂ):ℝ:=1/(‖x‖^2+b)^3
def ant(b r:ℝ):ℝ:= -1/(r^2+b)^2
def rad(b r:ℝ):ℝ:=r/(r^2+b)^3
theorem der {b:ℝ}(B:0<b)(r:ℝ):HasDerivAt (ant b) (4*rad b r) r:=by
  have D:0<r^2+b:=by positivity
  unfold ant
  convert (hasDerivAt_const (𝕜:=ℝ) r (-1:ℝ)).fun_div
    ((((hasDerivAt_id' r).fun_pow 2).add_const b).fun_pow 2) (pow_ne_zero _ D.ne') using 1
  unfold rad;field_simp [D.ne'];ring
theorem radial {b:ℝ}(B:0<b):(∫r in Ioi (0:ℝ),rad b r)=1/(4*b^2):=by
  have T:Tendsto (ant b) atTop (𝓝 0):=tendsto_const_nhds.div_atTop
    ((tendsto_pow_atTop (by decide : 2≠0)).comp (tendsto_atTop_add_const_right _ b (tendsto_pow_atTop (by decide : 2≠0))))
  have I:=integral_Ioi_of_hasDerivAt_of_nonneg' (a:=(0:ℝ)) (fun x _ ↦der B x)
    (fun x hx ↦by have hx':0≤x:=hx.out.le;unfold rad;positivity) T
  rw [integral_const_mul] at I;simp [ant] at I
  field_simp [B.ne'] at I ⊢;linear_combination I
theorem plane {b:ℝ}(B:0<b):(∫x:ℂ,f b x)=π/(2*b^2):=by
  rw [←Complex.integral_comp_polarCoord_symm,polarCoord_target]
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    (g:=fun p:ℝ×ℝ ↦rad b p.1*(1:ℝ)) (by intro p hp;simp [f,rad,Complex.norm_polarCoord_symm,abs_of_pos hp.1.out,smul_eq_mul,div_eq_mul_inv])]
  rw [Measure.volume_eq_prod,setIntegral_prod_mul (rad b) (fun _ ↦(1:ℝ)),radial B];simp [Real.volume_real_Ioo_of_le (by linarith [pi_pos]: -π≤π)]
  field_simp [B.ne'];ring
def vertex(b:ℝ)(a:ℂ)(p:ℂ × ℂ):ℝ:=SurfaceParallelVolume.kernel 0 (‖p.1-a‖^2+b) p.2
theorem P {b:ℝ}(B:0<b)(a w:ℂ):0<‖w-a‖^2+b:=by positivity
theorem row {b:ℝ}(B:0<b)(a w:ℂ):
    (∫x:ℂ,vertex b a (w,x))=(π/3)*f b (w-a):=by
  change (∫x:ℂ,SurfaceParallelVolume.kernel 0 (‖w-a‖^2+b) x)=_
  rw [SurfaceParallelVolume.parallel 0 (P B a w)];unfold f;norm_num
  field_simp [ne_of_gt (P B a w)]
theorem fcont {b:ℝ}(B:0<b):Continuous (f b):=by unfold f;fun_prop (disch:=intro;positivity)
theorem fL1 {b:ℝ}(B:0<b):Integrable (f b):=Integrable.of_integral_ne_zero ((plane B).trans_ne (by positivity))
theorem shiftL1 {b:ℝ}(B:0<b)(a:ℂ):Integrable (fun w:ℂ ↦f b (w-a)):=by
  simpa [Function.comp_def,sub_eq_add_neg] using
    ((measurePreserving_add_right (volume:Measure ℂ) (-a)).integrable_comp (fcont B).aestronglyMeasurable).mpr (fL1 B)
theorem row_L1 {b:ℝ}(B:0<b)(a w:ℂ):Integrable (fun x:ℂ ↦vertex b a (w,x)):=by
  change Integrable (SurfaceParallelVolume.kernel 0 (‖w-a‖^2+b))
  exact SurfaceParallelVolume.L1 0 (P B a w)
theorem vertex_pos {b:ℝ}(B:0<b)(a:ℂ)(p:ℂ × ℂ):0≤vertex b a p:=by unfold vertex SurfaceParallelVolume.kernel;positivity
theorem vertex_cont {b:ℝ}(B:0<b)(a:ℂ):Continuous (vertex b a):=by
  unfold vertex SurfaceParallelVolume.kernel;fun_prop (disch:=intro;positivity)
theorem row_norm {b:ℝ}(B:0<b)(a w:ℂ):
    (∫x:ℂ,‖vertex b a (w,x)‖)=(π/3)*f b (w-a):=by
  simp_rw [Real.norm_eq_abs,abs_of_nonneg (vertex_pos B a _)];exact row B a w
theorem total_L1 {b:ℝ}(B:0<b)(a:ℂ):Integrable (vertex b a):=by
  rw [Measure.volume_eq_prod,integrable_prod_iff (vertex_cont B a).aestronglyMeasurable]
  refine ⟨ae_of_all _ (row_L1 B a),?_⟩
  simp_rw [row_norm B a];exact (shiftL1 B a).const_mul _
theorem worldvolume {b:ℝ}(B:0<b)(a:ℂ):
    (∫p:ℂ × ℂ,vertex b a p)=π^2/(6*b^2):=by
  have I:=total_L1 B a
  rw [Measure.volume_eq_prod,integral_prod _ (by simpa only [←Measure.volume_eq_prod] using I)]
  simp_rw [row B a,integral_const_mul,sub_eq_add_neg]
  rw [integral_add_right_eq_self,plane B];field_simp [B.ne'];ring
def neutral(d u:ℝ):ℝ:=2*3*Real.sqrt 2*(1/Real.sqrt 3)*d^2/(π^2*(Real.cosh u)^2)*
    (∫p:ℂ × ℂ,vertex (b d u) (a d u:ℂ) p)
theorem actual {d:ℝ}(D:0<d)(u:ℝ):neutral d u=(Real.sqrt 2/Real.sqrt 3)*(Real.cosh u)^2/d^2:=by
  unfold neutral;rw [worldvolume (bpos D u)];unfold b
  field_simp [D.ne',ne_of_gt (cosh_pos u),pi_ne_zero,show Real.sqrt 3≠0 by positivity];ring
theorem excess {d:ℝ}(D:0<d)(u:ℝ):
    neutral d u-(Real.sqrt 2/Real.sqrt 3)*(Real.sinh u)^2/d^2=(Real.sqrt 2/Real.sqrt 3)/d^2:=by
  rw [actual D];field_simp [D.ne',show Real.sqrt 3≠0 by positivity]
  linear_combination Real.cosh_sq_sub_sinh_sq u
#print axioms actual
#print axioms excess
end AdS5CFT4.Localization.SurfaceNeutralPrimary
