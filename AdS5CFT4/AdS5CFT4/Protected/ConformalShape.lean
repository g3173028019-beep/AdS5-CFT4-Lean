import AdS5CFT4.Protected.MellinBetaKernels
import AdS5CFT4.Protected.FourPointCrossing

/-! # From arbitrary finite Euclidean positions to the actual two-cross-ratio profile
A diagonal change of positive projective coordinates has an honest 3d
Jacobian. Its three positive scales remove four of the six distance
coefficients using homogeneous degree, leaving exactly U and V. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Mellin
open Real MeasureTheory Set Filter

private def diag (A B C : ℝ) : Shape →L[ℝ] Shape :=
  (A • ContinuousLinearMap.id ℝ ℝ).prodMap ((B • ContinuousLinearMap.id ℝ ℝ).prodMap
    (C • ContinuousLinearMap.id ℝ ℝ))
private theorem diag_eq (A B C:ℝ) (u:Shape) : diag A B C u = (A*u.1,(B*u.2.1,C*u.2.2)) := rfl

theorem diagonal_integral {A B C:ℝ} (ha:0<A) (hb:0<B) (hc:0<C) (f:Shape→ℝ) :
    (∫ u,f u ∂triples) = ∫ u,A*B*C*f (A*u.1,(B*u.2.1,C*u.2.2)) ∂triples := by
  let L:=diag A B C
  have detL : |L.toLinearMap.det|=A*B*C := by
    change |LinearMap.det (LinearMap.prodMap (A • (LinearMap.id : ℝ→ₗ[ℝ]ℝ))
      (LinearMap.prodMap (B • (LinearMap.id : ℝ→ₗ[ℝ]ℝ)) (C • (LinearMap.id : ℝ→ₗ[ℝ]ℝ))))|=_
    simp [LinearMap.det_prodMap,LinearMap.det_smul,abs_of_pos ha,abs_of_pos hb,abs_of_pos hc,mul_assoc]
  have hinj : Function.Injective L := by
    intro u v eq
    exact Prod.ext (mul_left_cancel₀ ha.ne' (congrArg Prod.fst eq))
      (Prod.ext (mul_left_cancel₀ hb.ne' (congrArg (fun t:Shape=>t.2.1) eq))
        (mul_left_cancel₀ hc.ne' (congrArg (fun t:Shape=>t.2.2) eq)))
  have im : L '' cone=cone := by
    ext u;constructor
    · rintro ⟨a,ha',rfl⟩;exact ⟨mul_pos ha ha'.1,mul_pos hb ha'.2.1,mul_pos hc ha'.2.2⟩
    · intro hu
      refine ⟨(u.1/A,(u.2.1/B,u.2.2/C)),⟨div_pos hu.1 ha,div_pos hu.2.1 hb,div_pos hu.2.2 hc⟩,?_⟩
      change (A*(u.1/A),(B*(u.2.1/B),C*(u.2.2/C)))=u
      have e1 : A*(u.1/A)=u.1 := by field_simp
      have e2 : B*(u.2.1/B)=u.2.1 := by field_simp
      have e3 : C*(u.2.2/C)=u.2.2 := by field_simp
      rw [e1,e2,e3]
  letI : Measure.IsAddHaarMeasure (volume : Measure Pair) := by
    change Measure.IsAddHaarMeasure ((volume:Measure ℝ).prod (volume:Measure ℝ));infer_instance
  letI : Measure.IsAddHaarMeasure (volume : Measure Shape) := by
    change Measure.IsAddHaarMeasure ((volume:Measure ℝ).prod (volume:Measure Pair));infer_instance
  have M:=integral_image_eq_integral_abs_det_fderiv_smul volume (s:=cone) (f:=L) (f':=fun _=>L)
    cone_measurable (fun _ _=>L.hasFDerivAt.hasFDerivWithinAt) hinj.injOn f
  rw [im] at M
  simpa only [triple_restriction,detL,smul_eq_mul,L,diag_eq] using M

/-- Six positive squared distances in order (AB,AC,AE,BC,BE,CE). -/
structure Six where
  ab : ℝ
  ac : ℝ
  ae : ℝ
  bc : ℝ
  be : ℝ
  ce : ℝ
  h1 : 0<ab
  h2 : 0<ac
  h3 : 0<ae
  h4 : 0<bc
  h5 : 0<be
  h6 : 0<ce
namespace Six
def F (s:Six) := s.ab*s.ac/s.bc
def sy (s:Six) := s.ac/s.bc
def sz (s:Six) := s.ab/s.bc
def sx (s:Six) := s.ac/s.ce
def crossU (s:Six) := s.ac*s.be/(s.ab*s.ce)
def crossV (s:Six) := s.ae*s.bc/(s.ab*s.ce)
def rawQ (s:Six) (u:Shape) := s.ab*u.1+s.ac*u.2.1+s.ae*u.2.2+
  s.bc*u.1*u.2.1+s.be*u.1*u.2.2+s.ce*u.2.1*u.2.2
def raw (s:Six) (d:ℝ) (u:Shape) :=
  u.2.2^(d-1)*u.1^(d-1)*u.2.1^(d-1)*(rawQ s u)^(-2*d)
lemma qcal (s:Six) (u:Shape) : s.rawQ (s.sy*u.1,(s.sz*u.2.1,s.sx*u.2.2))=
    s.F*Q s.crossU s.crossV u.2.2 u.1 u.2.1 := by
  unfold rawQ sy sz sx F Q crossU crossV;field_simp [s.h1.ne',s.h4.ne',s.h6.ne'];ring
lemma jac (s:Six) : s.sy*s.sz*s.sx/s.F^2=(s.ab*s.ce)⁻¹ := by
  unfold sy sz sx F;field_simp [s.h1.ne',s.h2.ne',s.h4.ne',s.h6.ne'] <;> ring

theorem calibration_point (s:Six) (d:ℝ) {u:Shape} (hu:u∈cone) :
    s.sy*s.sz*s.sx*s.raw d (s.sy*u.1,(s.sz*u.2.1,s.sx*u.2.2))=
      ((s.ab*s.ce)⁻¹)^d*shape d s.crossU s.crossV u := by
  have syP : 0<s.sy:=div_pos s.h2 s.h4;have szP : 0<s.sz:=div_pos s.h1 s.h4
  have sxP : 0<s.sx:=div_pos s.h2 s.h6
  have FP : 0<s.F:=div_pos (mul_pos s.h1 s.h2) s.h4
  have Up : 0<s.crossU:=div_pos (mul_pos s.h2 s.h5) (mul_pos s.h1 s.h6)
  have Vp : 0<s.crossV:=div_pos (mul_pos s.h3 s.h4) (mul_pos s.h1 s.h6)
  have x : 0<u.2.2:=hu.2.2;have y : 0<u.1:=hu.1;have z : 0<u.2.1:=hu.2.1
  have qP : 0<Q s.crossU s.crossV u.2.2 u.1 u.2.1 := by unfold Q;positivity
  have J : (s.sy*s.sz*s.sx)*((s.sy*s.sz*s.sx)^(d-1))*s.F^(-2*d)=((s.ab*s.ce)⁻¹)^d := by
    rw [mul_comm (s.sy*s.sz*s.sx),←rpow_add_one (mul_pos (mul_pos syP szP) sxP).ne', sub_add_cancel,
      ←s.jac,div_rpow (by positivity) (sq_nonneg _),←rpow_two,←rpow_mul FP.le,
      show -2*d=-(2*d) by ring,rpow_neg FP.le,div_eq_mul_inv]
  rw [raw,s.qcal,shape,mul_rpow FP.le qP.le];simp only [Prod.fst,Prod.snd]
  rw [mul_rpow sxP.le x.le,mul_rpow syP.le y.le,mul_rpow szP.le z.le,←J,
    mul_rpow (by positivity) sxP.le,mul_rpow syP.le szP.le];ring
theorem projective_calibration (s:Six) (d:ℝ) :
    (∫ a,s.raw d a ∂triples)=((s.ab*s.ce)⁻¹)^d*
       (∫ a,shape d s.crossU s.crossV a ∂triples) := by
  rw [diagonal_integral (div_pos s.h2 s.h4) (div_pos s.h1 s.h4) (div_pos s.h2 s.h6),←integral_const_mul]
  exact integral_congr_ae (cone_ae.mono (fun _ hu=>calibration_point s d hu))
end Six

def distances {x y w v:E4} (h:separated x y w v) : Six :=
  ⟨dist x w^2,dist x y^2,dist x v^2,dist w y^2,dist w v^2,dist y v^2,
   sq_pos_of_pos (dist_pos.mpr h.2.1),sq_pos_of_pos (dist_pos.mpr h.1),
   sq_pos_of_pos (dist_pos.mpr h.2.2.1),sq_pos_of_pos (dist_pos.mpr h.2.2.2.1.symm),
   sq_pos_of_pos (dist_pos.mpr h.2.2.2.2.2),sq_pos_of_pos (dist_pos.mpr h.2.2.2.2.1)⟩

theorem physical_shape {d:ℝ} (hd:1<d) {x y w v:E4} (h:separated x y w v) :
    D d x y w v=π^2*Gamma (2*d-2)*Gamma (2*d)/(2*Gamma d^4)*
      ((dist x w*dist y v)^2)⁻¹^d*(∫ a,shape d (U x y w v) (V x y w v) a ∂triples) := by
  have H : separated x w y v := ⟨h.2.1,h.1,h.2.2.1,h.2.2.2.1.symm,h.2.2.2.2.2,h.2.2.2.2.1⟩
  have swap : D d x y w v=D d x w y v := by unfold D;apply integral_congr_ae;filter_upwards with P;unfold density;ring
  let s:=distances h
  have q (a:Shape) : projectiveDensity d x w y v a=s.raw d a := by
    unfold projectiveDensity projectiveQ lengths coords pairsQ Six.raw Six.rawQ s distances
    dsimp;rw [one_rpow];ring
  have U1 : s.crossU=U x y w v := by unfold s distances Six.crossU U;dsimp;ring
  have V1 : s.crossV=V x y w v := by unfold s distances Six.crossV V;dsimp;rw [dist_comm w y];ring
  rw [swap,projective_four hd H];simp_rw [q];rw [s.projective_calibration,U1,V1]
  change _*((dist x w^2*dist y v^2)⁻¹^d*_) = _
  rw [←mul_pow];ring

end AdS5CFT4.Protected.Witten.Contact.Four.Mellin
#print axioms AdS5CFT4.Protected.Witten.Contact.Four.Mellin.physical_shape
