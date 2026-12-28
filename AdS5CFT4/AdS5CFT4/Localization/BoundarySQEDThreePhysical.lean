import AdS5CFT4.Localization.BoundarySQEDThreeOuter
/-! Complete localized original zero-FI rank-one node (including
coincidences) and measured finite U(3) half-space boundary entropy.
The single NS5 reference and the 2-brane (1,2) boundary are not
identified by duality: each has an independently evaluated integral. -/
noncomputable section
open Real MeasureTheory Matrix Finset Set
namespace AdS5CFT4.Localization.BoundarySQED
open BoundaryNeumann DefectQuarticCauchy
theorem f_pos(a y:ℝ):0<f a y:=by unfold f;positivity
theorem f_bound(a y:ℝ):f a y≤1:=by
  unfold f
  exact inv_le_one_of_one_le₀ (by linarith [one_le_cosh (π*(y-a))])
theorem f_cont(a:ℝ):Continuous (f a):=by unfold f;fun_prop (disch:=intro;positivity)
theorem khalf {a:ℝ}(A:0<a):(∫t in Ioi (0:ℝ),k1 a t)=π/(2*a):=by
  have H:=integral_comp_abs (f:=k1 a)
  have E(t:ℝ):k1 a |t|=k1 a t:=by unfold k1 den;rw [sq_abs]
  simp_rw [E,k1_integral A] at H
  field_simp [A.ne'] at H ⊢
  linear_combination -H
theorem f_exact(a:ℝ):(∫y:ℝ,f a y)=1/2:=by
  have H:=integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun y _↦(changeDeriv y).hasDerivWithinAt) (changeInj.injOn (s:=univ))
    (fun t:ℝ↦changeVar a/π*k1 (changeVar a) t)
  rw [changeImage,setIntegral_univ,integral_const_mul,khalf (changePos a)] at H
  simp_rw [abs_of_pos (mul_pos pi_pos (changePos _)),smul_eq_mul] at H
  have E(y:ℝ):π*changeVar y*(changeVar a/π*k1 (changeVar a) (changeVar y))=f a y:=by
    rw [f_exp];field_simp [pi_ne_zero] <;> ring
  simp_rw [E] at H
  rw [←H]
  field_simp [pi_ne_zero,(changePos a).ne']
theorem fI(a:ℝ):Integrable (f a):=Integrable.of_integral_ne_zero (by rw [f_exact];norm_num)
theorem nodeI(a b c:ℝ):Integrable (fun y:ℝ↦f a y*f b y*f c y):=by
  apply (fI a).mono'
  · exact ((f_cont a).mul (f_cont b) |>.mul (f_cont c)).aestronglyMeasurable
  · apply ae_of_all;intro y
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg (f_pos _ _).le (f_pos _ _).le) (f_pos _ _).le)]
    exact (mul_le_of_le_one_right (mul_nonneg (f_pos _ _).le (f_pos _ _).le) (f_bound c y)).trans
      (mul_le_of_le_one_right (f_pos _ _).le (f_bound b y))
theorem source_correction {σ:ℝ}(S:0<σ):
    rawPartition 3 σ (2*π)=16*exp (3*π^2*σ^2)*partition σ:=by
  rw [actual_exact S,original_partition 3 S]
  norm_num [normProduct,Fin.prod_univ_three]
  rw [show (2*π*σ)^2*3*8/24=4*(π^2*σ^2) by ring,
    show 4*(π^2*σ^2)=3*π^2*σ^2+π^2*σ^2 by ring,exp_add]
  ring
theorem partition_pos {σ:ℝ}(S:0<σ):0<partition σ:=by
  rw [actual_exact S]
  exact mul_pos (mul_pos (mul_pos (pow_pos sqtpPos _) (pow_pos pi_pos _)) (pow_pos S _)) (exp_pos _)
def boundaryF (σ:ℝ):ℝ:= -log (partition σ)+log (spherePartition 3 (sphereWidth σ))/2
theorem boundary_delta {σ:ℝ}(S:0<σ):
    boundaryF σ=BoundaryNeumann.boundaryF 3 σ+log 16+3*π^2*σ^2:=by
  unfold boundaryF BoundaryNeumann.boundaryF
  rw [source_correction S,log_mul (mul_ne_zero (by norm_num) (exp_ne_zero _)) (partition_pos S).ne',
    log_mul (by norm_num) (exp_ne_zero _),log_exp]
  ring
theorem physical_boundary {σ:ℝ}(S:0<σ):
    boundaryF σ= -(couplingSq σ)/8-9/4*log (couplingSq σ)+3/4*log (2*π)+7/2*log 2:=by
  rw [boundary_delta S,boundary_exact 3 S]
  norm_num [normProduct,Fin.prod_univ_three]
  have E:log (16:ℝ)=4*log 2:=by rw [show (16:ℝ)=2^4 by norm_num,log_pow];norm_num
  rw [E]
  unfold couplingSq
  ring
#print axioms nodeI
#print axioms physical_boundary
end AdS5CFT4.Localization.BoundarySQED
