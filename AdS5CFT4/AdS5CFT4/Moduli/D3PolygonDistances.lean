import AdS5CFT4.Moduli.D3PolygonCoulombMoments
/-! Actual W mass-squared distances of the two finite source polygons.
The relative half-step is invisible below harmonic degree n but
strictly changes the least cross-ring distance. -/
noncomputable section
open Complex Finset AdS5CFT4.Moduli
open scoped ComplexConjugate BigOperators
namespace AdS5CFT4.Moduli.Polygon
def angle(n:ℕ)(u:ℂ)(a:Fin n):ℂ:=u*ω n^a.val
lemma point_angle(n:ℕ)(ρ:ℝ)(u:ℂ)(a:Fin n):point n ρ u a=(ρ:ℂ)*angle n u a:=by
 unfold point angle;ring
lemma angle_unit(n:ℕ)(hn:0<n)(u:ℂ)(hu:u*conj u=1)(a:Fin n):
 angle n u a*conj (angle n u a)=1:=by
 unfold angle
 simp only [map_mul,map_pow]
 rw [show u*ω n^a.val*(conj u*(conj (ω n))^a.val)=
    (u*conj u)*(ω n^a.val*(conj (ω n))^a.val) by ring,hu,←mul_pow,root_unit n hn,one_pow,one_mul]
lemma angle_pow(n:ℕ)(hn:0<n)(u:ℂ)(a:Fin n):(angle n u a)^n=u^n:=by
 unfold angle
 rw [mul_pow,←pow_mul,Nat.mul_comm a.val n,pow_mul,(root_primitive n hn).pow_eq_one,one_pow,mul_one]
lemma coord_sub(z w:ℂ):coord z-coord w=coord (z-w):=by
 funext i;fin_cases i <;>simp [coord,Complex.sub_re,Complex.sub_im]
lemma coord_zero:coord 0=0:=by funext i;fin_cases i <;>simp [coord]
lemma coord_mass(z:ℂ):massSq (coord z)=Complex.normSq z:=by
 simp [massSq,coord,Fin.sum_univ_succ,Complex.normSq_apply];ring
lemma unit_normSq(z:ℂ)(hz:z*conj z=1):Complex.normSq z=1:=by
 have H:=congrArg Complex.re hz
 simpa [Complex.mul_re,Complex.conj_im,Complex.conj_re,Complex.normSq_apply] using H
lemma ring_radius_sq(n:ℕ)(hn:0<n)(ρ:ℝ)(u:ℂ)(hu:u*conj u=1)(a:Fin n):
 massSq (ringPos n ρ u a)=ρ^2:=by
 rw [ringPos,coord_mass,point_angle,Complex.normSq_mul,
     unit_normSq _ (angle_unit n hn u hu a)]
 simp [Complex.normSq_ofReal,pow_two]
lemma cross_sq(ρ R:ℝ)(u v:ℂ)(hu:u*conj u=1)(hv:v*conj v=1):
 massSq (coord ((ρ:ℂ)*u)-coord ((R:ℂ)*v))=
 (R-ρ)^2+R*ρ*Complex.normSq (u-v):=by
 rw [coord_sub,coord_mass]
 have U:=unit_normSq u hu
 have V:=unit_normSq v hv
 simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero] at ⊢
 simp only [Complex.normSq_apply] at U V
 linear_combination (ρ^2-R*ρ)*U+(R^2-R*ρ)*V
lemma stagger_angle_ne(n:ℕ)(hn:0<n)(a b:Fin n):angle n 1 a≠angle n (halfPhase n) b:=by
 intro H
 have E:=congrArg (fun z:ℂ=>z^n) H
 rw [angle_pow n hn,angle_pow n hn,one_pow,half_pow n hn] at E
 norm_num at E
theorem aligned_cross_lower(n:ℕ)(hn:0<n)(ρ R:ℝ)(hρ:0<ρ)(hR:0<R)(a b:Fin n):
 (R-ρ)^2≤massSq (ringPos n ρ 1 a-ringPos n R 1 b):=by
 simp only [ringPos,point_angle]
 rw [cross_sq ρ R _ _ (angle_unit n hn 1 (by simp) a) (angle_unit n hn 1 (by simp) b)]
 exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg hR.le hρ.le) (Complex.normSq_nonneg _))
theorem staggered_cross_strict(n:ℕ)(hn:0<n)(ρ R:ℝ)(hρ:0<ρ)(hR:0<R)(a b:Fin n):
 (R-ρ)^2<massSq (ringPos n ρ 1 a-ringPos n R (halfPhase n) b):=by
 simp only [ringPos,point_angle]
 rw [cross_sq ρ R _ _ (angle_unit n hn 1 (by simp) a) (angle_unit n hn _ (half_unit n hn) b)]
 exact lt_add_of_pos_right _ (mul_pos (mul_pos hR hρ)
   (Complex.normSq_pos.mpr (sub_ne_zero.mpr (stagger_angle_ne n hn a b))))
def zeroIndex(n:ℕ)(hn:0<n):Fin n:=⟨0,hn⟩
lemma real_anchor(n:ℕ)(hn:0<n)(ρ:ℝ):ringPos n ρ 1 (zeroIndex n hn)=coord (ρ:ℂ):=by simp [ringPos,point,zeroIndex]
theorem aligned_cross_attained(n:ℕ)(hn:0<n)(ρ R:ℝ):
 massSq (ringPos n ρ 1 (zeroIndex n hn)-ringPos n R 1 (zeroIndex n hn))=(R-ρ)^2:=by
 rw [real_anchor,real_anchor,coord_sub,coord_mass]
 simp [Complex.normSq_apply];ring
#print axioms ring_radius_sq
#print axioms aligned_cross_lower
#print axioms aligned_cross_attained
#print axioms staggered_cross_strict
end AdS5CFT4.Moduli.Polygon
