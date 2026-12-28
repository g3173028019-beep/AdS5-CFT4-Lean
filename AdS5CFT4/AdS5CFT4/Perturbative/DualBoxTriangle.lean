import AdS5CFT4.Perturbative.DualEuclideanBoxL1
/-! # Exact reduction of the off-shell box to a finite triangle.
Translate the fourth dual point to the inversion center 0. The actual
four-distance integral then transforms to the three-distance one in
the same four-dimensional volume, with no point at infinity inserted
as an ordinary finite vector. This is a regular Euclidean computation. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Dual.Box
open Real Set MeasureTheory EuclideanGeometry
def triangleDensity (q:Quad) (x:E4):ℝ:=
  dist (inv (q 0)) (inv (q 2))^2*
    (propagator (inv (q 0)) x*propagator (inv (q 1)) x*propagator (inv (q 2)) x)
theorem inv_invol (x:E4):inv (inv x)=x:=inversion_involutive 0 one_ne_zero x
theorem radius_inv (x:E4):dist (inv x) 0=(dist x 0)⁻¹:=by
  unfold inv
  rw [dist_inversion_center]
  norm_num [one_div]
theorem movedProp {a x:E4} (A:a≠0) (X:x≠0):
    propagator a (inv x)=dist x 0^2*(dist a 0^2)⁻¹*propagator (inv a) x:=by
  have B:inv a≠0:=fun H=>A ((inversion_eq_center one_ne_zero).mp H)
  have E:=prop_inv X B
  rw [inv_invol,radius_inv,inv_pow] at E
  exact E
theorem centerProp {x:E4} (_X:x≠0):propagator 0 (inv x)=dist x 0^2:=by
  unfold propagator
  rw [radius_inv,←inv_pow,inv_inv]
theorem actual_triangle_density (q:Quad) (Q:Function.Injective q) (C:q 3=0)
    {x:E4} (X:x≠0):
    |(fderiv ℝ inv x).det| • density q (inv x)=triangleDensity q x:=by
  have A:∀i:Fin 4,i≠3→q i≠0:=fun i H E=>H (Q (E.trans C.symm))
  have h0:dist (q 0) 0≠0:=(dist_pos.mpr (A 0 (by decide))).ne'
  have h1:dist (q 1) 0≠0:=(dist_pos.mpr (A 1 (by decide))).ne'
  have h2:dist (q 2) 0≠0:=(dist_pos.mpr (A 2 (by decide))).ne'
  have hx:dist x 0≠0:=(dist_pos.mpr X).ne'
  rw [inv_jacobian X,smul_eq_mul]
  unfold density normFactor kernel triangleDensity
  rw [Fin.prod_univ_four,C,centerProp X,movedProp (A 0 (by decide)) X,
    movedProp (A 1 (by decide)) X,movedProp (A 2 (by decide)) X,
    dist_inv (A 0 (by decide)) (A 2 (by decide))]
  field_simp
theorem triangle_L1 (q:Quad) (Q:Function.Injective q) (C:q 3=0):
    Integrable (triangleDensity q):=by
  have H:=integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (s:=punctured) (f:=inv)
      (f':=fun x=>fderiv ℝ inv x) (by exact (measurableSet_singleton (0:E4)).compl)
      (fun x X=>(hasFDerivAt_inversion (c:=(0:E4)) (R:=1) (x:=x) X).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
      ((inversion_injective (0:E4) one_ne_zero).injOn) (density q)
  have L:=H.mp (actual_box_L1 q Q).integrableOn
  have K:IntegrableOn (triangleDensity q) punctured:=
    (integrableOn_congr_fun (fun x X=>actual_triangle_density q Q C X)
      (measurableSet_singleton (0:E4)).compl).mp L
  exact integrableOn_univ.mp ((integrableOn_congr_set_ae punctured_full).mp K)
theorem actual_box_triangle (q:Quad) (Q:Function.Injective q) (C:q 3=0):
    box q=∫ x,triangleDensity q x:=by
  have H:=integral_image_eq_integral_abs_det_fderiv_smul volume (s:=punctured) (f:=inv)
      (f':=fun x=>fderiv ℝ inv x) (by exact (measurableSet_singleton (0:E4)).compl)
      (fun x X=>(hasFDerivAt_inversion (c:=(0:E4)) (R:=1) (x:=x) X).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
      ((inversion_injective (0:E4) one_ne_zero).injOn) (density q)
  rw [inv_image] at H
  have E:(∫ x in punctured,|(fderiv ℝ inv x).det|•density q (inv x))=
      ∫ x in punctured,triangleDensity q x:=by
    exact setIntegral_congr_fun (measurableSet_singleton (0:E4)).compl
      (fun x X=>actual_triangle_density q Q C X)
  rw [E] at H
  unfold box
  simpa only [setIntegral_congr_set punctured_full,setIntegral_univ] using H
def centered (q:Quad):Quad:=fun i=>q i-q 3
theorem centered_injective {q:Quad} (Q:Function.Injective q):Function.Injective (centered q):=by
  intro i j H
  apply Q
  unfold centered at H
  simpa only [sub_add_cancel] using congrArg (fun x:E4=>x+q 3) H
theorem shifted_dist (x y a:E4):dist (x-a) (y-a)=dist x y:=by
  simp only [dist_eq_norm]
  congr 1
  abel
theorem centered_density (q:Quad) (x:E4):
    density (centered q) (x-q 3)=density q x:=by
  unfold density normFactor centered kernel propagator
  simp only [shifted_dist]
theorem box_centered (q:Quad):box (centered q)=box q:=by
  unfold box
  calc
    _=∫x,density (centered q) (x-q 3):=(integral_sub_right_eq_self _ _ (μ:=volume)).symm
    _=_:=integral_congr_ae (Filter.Eventually.of_forall (centered_density q))
theorem general_box_triangle (q:Quad) (Q:Function.Injective q):
    box q=∫x,triangleDensity (centered q) x:=by
  rw [←box_centered q]
  exact actual_box_triangle (centered q) (centered_injective Q) (sub_self _)
end AdS5CFT4.Perturbative.Dual.Box
#print axioms AdS5CFT4.Perturbative.Dual.Box.triangle_L1
#print axioms AdS5CFT4.Perturbative.Dual.Box.actual_box_triangle
#print axioms AdS5CFT4.Perturbative.Dual.Box.general_box_triangle
