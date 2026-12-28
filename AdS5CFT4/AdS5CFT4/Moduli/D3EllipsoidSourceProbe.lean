import AdS5CFT4.Moduli.D3EllipsoidSourceAngular
import AdS5CFT4.Moduli.D3EllipsoidIIB
/-! Positive S³ pushforward source read by the actual six-dimensional
D3 point Green kernel from every nonzero position in the orthogonal
two-plane. Compare directly with the independently derived
confocal Cartesian IIB exterior, not only a quadrupole moment. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid.Source4
open Real Set Finset MeasureTheory Metric
open scoped ENNReal
def zeroPlane(v:Fin 2→ℝ):R6:=Fin.append (fun _:Fin 4=>0) v
def size(v:Fin 2→ℝ):ℝ:=∑j:Fin 2,(v j)^2
def shifted(a:A4)(s:ℝ):A4:=fun i=>s+a i
def green(y x:R6):ℝ:=((∑i:Fin 6,(y i-x i)^2)⁻¹)^2
theorem green_meas(y:R6):Measurable (green y):=by
  unfold green
  fun_prop

theorem axes_pos {a:A4}(an:∀i,0≤a i)(i:Fin 6):0≤axes a i:=by
  refine Fin.addCases (m:=4) (n:=2) ?_ ?_ i
  · intro j;simpa [axes] using an j
  · intro j;simp [axes]
theorem shifted_pos {a:A4}(an:∀i,0≤a i){s:ℝ}(sp:0<s)(i:Fin 4):0<shifted a s i:=by
  unfold shifted;exact add_pos_of_pos_of_nonneg sp (an i)

theorem actual_green_axis(a:A4)(an:∀i,0≤a i)(v:Fin 2→ℝ)(u:S3):
    green (zeroPlane v) (source a u)=(quad (shifted a (size v)) u.val)⁻¹^2:=by
  unfold green
  congr 2
  rw [Fin.sum_univ_add (a:=4) (b:=2)]
  simp only [zeroPlane,source,Fin.append_left,Fin.append_right,zero_sub,neg_sq,sub_zero,mul_pow]
  have E(i:Fin 4):(sqrt (a i))^2=(a i):=sq_sqrt (an i)
  simp_rw [E]
  unfold quad shifted
  simp_rw [add_mul,sum_add_distrib,←mul_sum,sphere_unit u,mul_one,size]
  ring

theorem angular_real {b:A4}(bp:∀i,0<b i):
    (∫u:S3,(quad b u.val)⁻¹^2 ∂weight)=(rootProduct b)⁻¹:=by
  have M:Measurable (fun u:S3=>(quad b u.val)⁻¹^2):=
    (((quad_continuous b).measurable.comp measurable_subtype_coe).inv.pow_const 2)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _=>sq_nonneg _) M.aestronglyMeasurable,
    angular_inverse_norm bp,ENNReal.toReal_ofReal (inv_nonneg.mpr (root_pos bp).le)]

theorem source_axis_measured(a:A4)(an:∀i,0≤a i)(v:Fin 2→ℝ)(sp:0<size v):
    (∫x:R6,green (zeroPlane v) x ∂sourceLaw a)=(rootProduct (shifted a (size v)))⁻¹:=by
  rw [sourceLaw,integral_map (source_measurable a).aemeasurable (green_meas _).aestronglyMeasurable]
  simp_rw [actual_green_axis a an v]
  exact angular_real (shifted_pos an sp)

def observer(v:Fin 2→ℝ):D3Transverse:=WithLp.toLp 2 (zeroPlane v)
theorem observer_confocal (a:A4)(v:Fin 2→ℝ)(sp:0<size v):
    confocal (axes a) (size v) (observer v)=1:=by
  unfold confocal
  rw [Fin.sum_univ_add (a:=4) (b:=2)]
  simp only [observer,zeroPlane,axes,p,Fin.append_left,Fin.append_right,zero_pow (by decide:2≠0),
    zero_div,sum_const_zero,add_zero,zero_add]
  rw [←sum_div,←size,div_self sp.ne']

theorem observer_D (a:A4)(an:∀i,0≤a i)(v:Fin 2→ℝ)(sp:0<size v):
    radD (axes a) (observer v)=(size v)⁻¹:=by
  unfold radD crossD
  rw [radius_unique (axes_pos an) sp (observer_confocal a v sp),Fin.sum_univ_add (a:=4) (b:=2)]
  simp only [observer,zeroPlane,axes,p,Fin.append_left,Fin.append_right,zero_pow (by decide:2≠0),
    zero_div,sum_const_zero,add_zero,zero_add]
  rw [←sum_div,←size]
  field_simp [sp.ne']

theorem rootProduct_sq(b:A4)(bp:∀i,0<b i):(rootProduct b)^2=∏i:Fin 4,b i:=by
  unfold rootProduct
  rw [←Finset.prod_pow]
  apply prod_congr rfl
  intro i _
  exact sq_sqrt (bp i).le

theorem observer_product (a:A4)(an:∀i,0≤a i)(v:Fin 2→ℝ)(sp:0<size v):
    sqrt (∏i:Fin 6,p (axes a) (size v) i)=size v*rootProduct (shifted a (size v)):=by
  rw [Fin.prod_univ_add (a:=4) (b:=2)]
  simp only [p,axes,Fin.append_left,Fin.append_right,add_zero,prod_const,card_univ,Fintype.card_fin]
  change sqrt ((∏i:Fin 4,shifted a (size v) i)*(size v)^2)=_
  rw [←rootProduct_sq _ (shifted_pos an sp)]
  rw [show (rootProduct (shifted a (size v)))^2*(size v)^2=
    (size v*rootProduct (shifted a (size v)))^2 by ring,
    sqrt_sq (mul_nonneg sp.le (root_pos (shifted_pos an sp)).le)]

theorem spectator_IIB_match {L:ℝ}(lp:0<L)(a:A4)(an:∀i,0≤a i)(v:Fin 2→ℝ)(sp:0<size v):
    Hcart L (axes a) (observer v)=L^4*(∫x:R6,green (zeroPlane v) x ∂sourceLaw a):=by
  have ex:Exterior (axes a) (observer v):=⟨size v,sp,observer_confocal a v sp⟩
  rw [Hcart_literal lp (axes_pos an) ex,radius_unique (axes_pos an) sp (observer_confocal a v sp),
    observer_D a an v sp,observer_product a an v sp,source_axis_measured a an v sp]
  field_simp [sp.ne',(root_pos (shifted_pos an sp)).ne']

#print axioms actual_green_axis
#print axioms source_axis_measured
#print axioms spectator_IIB_match
end AdS5CFT4.Moduli.Ellipsoid.Source4
