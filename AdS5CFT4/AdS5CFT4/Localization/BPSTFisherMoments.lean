import AdS5CFT4.Protected.MaxwellSourceMass
/-! # The genuine four-dimensional measured BPST shape moments
No auxiliary Gaussian or assumed angular average: reflect axes, exchange
axes by orthogonal isometries and integrate the actual radial density. -/
open Real Filter Set MeasureTheory
noncomputable section
namespace AdS5CFT4.Localization.BPSTFisherMoments
open AdS5CFT4.Protected.Witten AdS5CFT4.Protected.Witten.MaxwellSource
def centerPair (i j:Fin 4) (u:E4) := u i*u j*scalar 6 u
def radial (u:E4) := (‖u‖^2-1)^2*scalar 6 u
def mixed (i:Fin 4) (u:E4) := u i*(‖u‖^2-1)*scalar 6 u
private theorem mom_int (i j:Fin 4) : Integrable (centerPair i j) := by
  apply (scalarL1 5 (by norm_num)).mono' (by apply Measurable.aestronglyMeasurable;unfold centerPair scalar;fun_prop)
  filter_upwards with u
  have C : 0<1+‖u‖^2 := by positivity
  have M:=mul_le_mul (PiLp.norm_apply_le u i) (PiLp.norm_apply_le u j) (norm_nonneg _) (norm_nonneg _)
  simp only [Real.norm_eq_abs] at M
  rw [centerPair,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (by unfold scalar;positivity : 0≤scalar 6 u)]
  calc _ ≤ (1+‖u‖^2)*scalar 6 u := mul_le_mul_of_nonneg_right (by nlinarith only [M]) (by unfold scalar;positivity)
       _ = _ := by unfold scalar;field_simp [C.ne']
private def flip (i:Fin 4) : E4≃ₗᵢ[ℝ] E4:=LinearIsometryEquiv.piLpCongrRight 2 fun j=>if j=i then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
private def swap (i j:Fin 4): E4≃ₗᵢ[ℝ] E4:=LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
private theorem change_axes (f:E4→ℝ) (e:E4≃ₗᵢ[ℝ] E4) : (∫x,f (e x))=∫x,f x :=
  e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding f
private theorem off {i j:Fin 4} (h:i≠j) : (∫u,centerPair i j u)=0 := by
  have E (u:E4):centerPair i j (flip i u)= -centerPair i j u:=by
    have f1:flip i u i= -u i:=by simp [flip,←PiLp.toLp_apply]
    have f2:flip i u j=u j:=by simp [flip,h.symm,←PiLp.toLp_apply]
    unfold centerPair scalar;rw [f1,f2,(flip i).norm_map];ring
  have H:=change_axes (centerPair i j) (flip i);simp_rw [E] at H;rw [integral_neg] at H;linarith

theorem matrix (i j:Fin 4) : (∫u,centerPair i j u)=if i=j then π^2/120 else 0 := by
  split_ifs with e;swap;exact off e
  subst j
  have diag (k : Fin 4) : (∫u,centerPair k k u)=∫u,centerPair i i u := by
    have E (u:E4):centerPair k k (swap k i u)=centerPair i i u:=by
      have e : swap k i u k=u i:=by change u ((Equiv.swap k i).symm k)=u i;simp
      unfold centerPair scalar;rw [e,(swap k i).norm_map]
    have H:=change_axes (centerPair k k) (swap k i);simp_rw [E] at H;exact H.symm
  have atU (u:E4) : (∑k:Fin 4,centerPair k k u)=scalar 5 u-scalar 6 u := by
    unfold centerPair;simp_rw [←Finset.sum_mul,←sq,←EuclideanSpace.real_norm_sq_eq]
    unfold scalar;field_simp [show 1+‖u‖^2≠0 by positivity] <;>ring
  have P:=integral_finsetSum Finset.univ (fun (k:Fin 4) _=>mom_int k k)
  simp_rw [atU,diag] at P;rw [integral_sub (scalarL1 5 (by norm_num)) (scalarL1 6 (by norm_num)),
    radial_mass 5 (by norm_num),radial_mass 6 (by norm_num)] at P
  norm_num at P;linarith
theorem odd (i:Fin 4) : (∫u,mixed i u)=0 := by
  have H:=change_axes (mixed i) (LinearIsometryEquiv.neg ℝ : E4≃ₗᵢ[ℝ] E4)
  have E (u:E4) : mixed i (-u)= -mixed i u := by simp [mixed,scalar,PiLp.neg_apply]
  change (∫u,mixed i (-u))=_ at H;simp_rw [E] at H;rw [integral_neg] at H;linarith
theorem height : (∫u,radial u)=π^2/30 := by
  have E (u:E4) : radial u=scalar 4 u-4*scalar 5 u+4*scalar 6 u := by
    unfold radial scalar;field_simp [show 1+‖u‖^2≠0 by positivity] <;>ring
  rw [funext E,integral_add (f:=fun u ↦scalar 4 u-4*scalar 5 u) ((scalarL1 4 (by norm_num)).sub ((scalarL1 5 (by norm_num)).const_mul 4))
    ((scalarL1 6 (by norm_num)).const_mul 4),integral_sub (scalarL1 4 (by norm_num)) ((scalarL1 5 (by norm_num)).const_mul 4),
    integral_const_mul,integral_const_mul,radial_mass 4 (by norm_num),radial_mass 5 (by norm_num),radial_mass 6 (by norm_num)]
  norm_num;ring
#print axioms matrix
#print axioms height
end AdS5CFT4.Localization.BPSTFisherMoments

