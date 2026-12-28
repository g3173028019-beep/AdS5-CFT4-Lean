import AdS5CFT4.Localization.SphereBridgeArea
/-! # Actual pair law of two normalized Gaussian bridge slices
Orthogonalize the literal independent-increment coefficient vectors.
The earlier exact Gaussian linear-map/independence theorem gives
a true product of two standard Gaussians, not only matching moments.
The normalized second matrix is thus rho U+sqrt(1−rho²)V.
-/
noncomputable section
open Real Finset ProbabilityTheory MeasureTheory
open scoped ProbabilityTheory
namespace AdS5CFT4.Localization.SphereBridge
open DGWGapGaussian
def dot{m:ℕ}(a b:Fin m→ℝ):ℝ:=∑i,a i*b i
def scale{m:ℕ}(s:ℝ)(a:Fin m→ℝ):Fin m→ℝ:=fun i↦s*a i
def minus{m:ℕ}(a b:Fin m→ℝ):Fin m→ℝ:=fun i↦a i-b i
theorem dot_comm{m:ℕ}(a b:Fin m→ℝ):dot a b=dot b a:=by unfold dot;simp_rw [mul_comm (a _) (b _)]
theorem dot_scale_left{m:ℕ}(s:ℝ)(a b:Fin m→ℝ):dot (scale s a) b=s*dot a b:=by
  unfold dot scale;simp_rw [mul_assoc,←mul_sum]
theorem dot_scale_right{m:ℕ}(s:ℝ)(a b:Fin m→ℝ):dot a (scale s b)=s*dot a b:=by
  rw [dot_comm,dot_scale_left,dot_comm b a]
theorem dot_minus_right{m:ℕ}(a b c:Fin m→ℝ):dot a (minus b c)=dot a b-dot a c:=by
  unfold dot minus;simp_rw [mul_sub,sum_sub_distrib]
theorem dot_minus_left{m:ℕ}(a b c:Fin m→ℝ):dot (minus a b) c=dot a c-dot b c:=by
  unfold dot minus;simp_rw [sub_mul,sum_sub_distrib]
theorem lin_scale{m:ℕ}(s:ℝ)(a:Fin m→ℝ)(z:cartan m):lin (scale s a) z=s*lin a z:=by
  unfold lin scale;simp_rw [mul_assoc,←mul_sum]
theorem lin_minus{m:ℕ}(a b:Fin m→ℝ)(z:cartan m):lin (minus a b) z=lin a z-lin b z:=by
  unfold lin minus;simp_rw [sub_mul,sum_sub_distrib]
def normalize{m:ℕ}(a:Fin m→ℝ):Fin m→ℝ:=scale (sqrt (dot a a))⁻¹ a
def corr{m:ℕ}(a b:Fin m→ℝ):ℝ:=dot (normalize a) (normalize b)
def orth{m:ℕ}(a b:Fin m→ℝ):Fin m→ℝ:=
    scale (sqrt (1-(corr a b)^2))⁻¹ (minus (normalize b) (scale (corr a b) (normalize a)))
theorem norm_normalize{m:ℕ}(a:Fin m→ℝ)(A:0<dot a a):dot (normalize a) (normalize a)=1:=by
  unfold normalize
  rw [dot_scale_left,dot_scale_right,←mul_assoc,←sq,inv_pow,sq_sqrt A.le,inv_mul_cancel₀ A.ne']
theorem corr_read{m:ℕ}(a b:Fin m→ℝ):
    corr a b=dot a b/(sqrt (dot a a)*sqrt (dot b b)):=by
  unfold corr normalize
  rw [dot_scale_left,dot_scale_right];ring
theorem corr_square_lt{m:ℕ}(a b:Fin m→ℝ)(A:0<dot a a)(B:0<dot b b)
    (D:0<dot a a*dot b b-(dot a b)^2):(corr a b)^2<1:=by
  rw [corr_read,div_pow,mul_pow,sq_sqrt A.le,sq_sqrt B.le]
  exact (div_lt_one (mul_pos A B)).mpr (sub_pos.mp D)
theorem orth_dot{m:ℕ}(a b:Fin m→ℝ)(A:0<dot a a):
    dot (normalize a) (orth a b)=0:=by
  unfold orth
  rw [dot_scale_right,dot_minus_right,dot_scale_right,norm_normalize a A]
  change _*(corr a b-corr a b*1)=0
  ring
theorem orth_unit{m:ℕ}(a b:Fin m→ℝ)(A:0<dot a a)(B:0<dot b b)
    (D:0<1-(corr a b)^2):dot (orth a b) (orth a b)=1:=by
  unfold orth
  rw [dot_scale_left,dot_scale_right,dot_minus_left,dot_minus_right,dot_minus_right,
    dot_scale_right,dot_scale_left,dot_scale_left,dot_scale_right,
    norm_normalize a A,norm_normalize b B,dot_comm (normalize b) (normalize a)]
  change (sqrt (1-(corr a b)^2))⁻¹*((sqrt (1-(corr a b)^2))⁻¹*(1-corr a b*corr a b-(corr a b*corr a b-corr a b*(corr a b*1))))=1
  have E:sqrt (1-(corr a b)^2)≠0:=(sqrt_pos.mpr D).ne'
  rw [show 1-corr a b*corr a b-(corr a b*corr a b-corr a b*(corr a b*1))=1-(corr a b)^2 by ring]
  rw [←mul_assoc,←sq,inv_pow,sq_sqrt D.le,inv_mul_cancel₀ D.ne']
theorem normalized_recovery{m:ℕ}(a b:Fin m→ℝ)(D:0<1-(corr a b)^2)(z:cartan m):
    lin (normalize b) z=corr a b*lin (normalize a) z+
      sqrt (1-(corr a b)^2)*lin (orth a b) z:=by
  unfold orth
  rw [lin_scale,lin_minus,lin_scale]
  rw [←mul_assoc,mul_inv_cancel₀ (sqrt_pos.mpr D).ne',one_mul]
  ring
theorem actual_independent_orth{m:ℕ}(a b:Fin m→ℝ)(A:0<dot a a)(B:0<dot b b)
    (D:0<1-(corr a b)^2):
    (gaussianCartan m).map (fun z↦(lin (normalize a) z,lin (orth a b) z))=
      stdGaussian.prod stdGaussian:=by
  rw [lin_pair_map _ _ (orth_dot a b A)]
  have E:(∑i,(normalize a i)^2)=1:=by simpa [dot,pow_two] using norm_normalize a A
  have F:(∑i,(orth a b i)^2)=1:=by simpa [dot,pow_two] using orth_unit a b A B D
  have J:(⟨∑i,(normalize a i)^2,by positivity⟩:NNReal)=1:=by exact NNReal.eq E
  have K:(⟨∑i,(orth a b i)^2,by positivity⟩:NNReal)=1:=by exact NNReal.eq F
  rw [J,K];rfl
theorem actual_ou_pair{m:ℕ}(a b:Fin m→ℝ)(A:0<dot a a)(B:0<dot b b)
    (D:0<1-(corr a b)^2):
    (gaussianCartan m).map (fun z↦(lin (normalize a) z,lin (normalize b) z))=
      (stdGaussian.prod stdGaussian).map
        (fun p:ℝ×ℝ↦(p.1,corr a b*p.1+sqrt (1-(corr a b)^2)*p.2)):=by
  have M:Measurable (fun z:cartan m↦(lin (normalize a) z,lin (orth a b) z)):=by
    unfold lin;fun_prop
  rw [←actual_independent_orth a b A B D,Measure.map_map (by fun_prop) M]
  congr 1
  funext z
  apply Prod.ext
  · rfl
  · exact normalized_recovery a b D z
#print axioms orth_unit
#print axioms actual_independent_orth
#print axioms actual_ou_pair
end AdS5CFT4.Localization.SphereBridge
