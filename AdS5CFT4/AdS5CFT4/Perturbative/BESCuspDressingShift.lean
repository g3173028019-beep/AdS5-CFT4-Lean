import AdS5CFT4.Perturbative.BESCuspDifference
/-! # The actual first effect of the doubled odd dressing convolution.
The integral equation at t=0 does not sample the dressing kernel
directly (the latter vanishes there). Its first effect arises on
propagation through the even kernel, producing the negative g⁸
coefficient −128 ζ(3)² relative to the undressed kernel. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES.Cusp
open Real MeasureTheory Set
open scoped Topology BoundedContinuousFunction
set_option backward.isDefEq.respectTransparency false
def residue (g:ℝ) (H:contraction g (fullKernel g)<1) (s:ℝ):ℝ:=delta g H s-g^4*s*moment 2
def residueA (g:ℝ) (H:contraction g (fullKernel g)<1):ℝ:=4*g^2*D g H
def residueB (g:ℝ) (H:contraction g (fullKernel g)<1):ℝ:=
  (7/3)*g^6*moment 4+4*g^6*moment 2*moment 1*‖fullSolution g H‖
def residueC (g:ℝ):ℝ:=(4/3)*g^6*moment 2
theorem residue_bound (g:ℝ) (H:contraction g (fullKernel g)<1) {s:ℝ} (S:0<s):
    |residue g H s|≤residueA g H+residueB g H*s+residueC g*s^3:=by
  unfold residue
  rw [delta_eq,show Kd g s 0-4*g^2*(thermalApply (mainKernel g) (delta g H) s+
      thermalApply (dressKernel g) (fullSolution g H) s)-g^4*s*moment 2=
      (Kd g s 0-g^4*s*moment 2)+ -(4*g^2*(thermalApply (mainKernel g) (delta g H) s+
      thermalApply (dressKernel g) (fullSolution g H) s)) by ring]
  calc _≤|Kd g s 0-g^4*s*moment 2|+|-(4*g^2*(thermalApply (mainKernel g) (delta g H) s+thermalApply (dressKernel g) (fullSolution g H) s))|:=abs_add_le _ _
       _≤8*g^6*|s| *((s^2/6+(0:ℝ)^2/8)*moment 2+(7/24)*moment 4)+
         4*g^2*(D g H+g^4*|s| *moment 2*moment 1*‖fullSolution g H‖):=by
         apply add_le_add (Kd_leading g s 0)
         rw [abs_neg,abs_mul,abs_of_nonneg (show 0≤4*g^2 by positivity)]
         exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (apply_delta_bound _ H _) (dress_apply_small _ _ _))) (show 0≤4*g^2 by positivity)
       _=_:=by unfold residueA residueB residueC;rw [abs_of_pos S];ring
theorem residue_L1 (g:ℝ) (H:contraction g (fullKernel g)<1):
    IntegrableOn (fun s=>z s*|residue g H s|) (Ioi (0:ℝ)):=by
  apply weightedAbs_L1 (residue g H) _ (residueA g H) (residueB g H) (residueC g) (fun s S=>residue_bound g H S)
  unfold residue
  exact ((delta g H).continuous.sub ((continuous_const.mul continuous_id).mul continuous_const)).measurable
theorem residue_weighted_bound (g:ℝ) (H:contraction g (fullKernel g)<1):
    weightedAbs (residue g H)≤residueA g H*moment 1+residueB g H*moment 2+residueC g*moment 4:=
  weightedAbs_bound _ _ _ _ (fun _ S=>residue_bound _ H S)
theorem delta_zero (g:ℝ) (H:contraction g (fullKernel g)<1):
    delta g H 0= -(4*g^2)*(∫s in Ioi (0:ℝ),z s*(K0 g 0 s*delta g H s)):=by
  rw [delta_eq,Kd_zero_left]
  unfold thermalApply
  change 0-4*g^2*((∫s in Ioi (0:ℝ),z s*((K0 g 0 s+K1 g 0 s)*delta g H s))+
      (∫s in Ioi (0:ℝ),z s*(Kd g 0 s*fullSolution g H s)))=_
  simp [K1_zero_left,Kd_zero_left]
def leadingDensity (g s:ℝ):ℝ:=g^4*s*moment 2
theorem leadingDensity_nonneg (g:ℝ) {s:ℝ} (S:0<s):0≤leadingDensity g s:=
  mul_nonneg (mul_nonneg (by positivity) S.le) (moment_pos 2 (by decide)).le
def integralResidual (g:ℝ) (H:contraction g (fullKernel g)<1):ℝ:=
  (∫s in Ioi (0:ℝ),z s*(K0 g 0 s*delta g H s))-g^4*(moment 2)^2/2
theorem residue_kernel_bound (g:ℝ) (H:contraction g (fullKernel g)<1):
    |∫s in Ioi (0:ℝ),z s*(K0 g 0 s*residue g H s)|≤
        (residueA g H*moment 1+residueB g H*moment 2+residueC g*moment 4)/2:=by
  have E:=weighted_abs_gate (residue g H) (K0 g 0) (1/2) (by norm_num) (K0_bound g 0) (residue_L1 _ H)
  calc _≤(1/2)*weightedAbs (residue g H):=E
       _≤(1/2)*(residueA g H*moment 1+residueB g H*moment 2+residueC g*moment 4):=
         mul_le_mul_of_nonneg_left (residue_weighted_bound _ H) (by norm_num)
       _=_:=by ring
theorem leadingKernel_error (g:ℝ):
    |∫s in Ioi (0:ℝ),z s*((K0 g 0 s-1/2)*leadingDensity g s)|≤g^6*moment 2*moment 4/2:=by
  have E:∀ᵐ s:ℝ ∂volume.restrict (Ioi 0),
    ‖z s*((K0 g 0 s-1/2)*leadingDensity g s)‖≤(g^6*moment 2/2)*boseMoment 4 s:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s S
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (z_pos S),abs_mul,abs_of_nonneg (leadingDensity_nonneg g (show 0<s from S))]
    calc _≤z s*((g^2*s^2/2)*leadingDensity g s):=mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (by simpa using K0_deficit g 0 s) (leadingDensity_nonneg g (show 0<s from S))) (z_pos S)
         _=_:=by unfold leadingDensity;rw [←show z s*s^3=boseMoment 4 s by simpa using thermal_power 3 s];ring
  have J:=norm_integral_le_of_norm_le ((bose_L1 4 (by decide)).const_mul (g^6*moment 2/2)) E
  rw [Real.norm_eq_abs,integral_const_mul,bose_eval 4 (by decide)] at J
  convert J using 1 <;>unfold moment <;>ring
theorem leading_int (g:ℝ):
    (∫s in Ioi (0:ℝ),z s*(leadingDensity g s/2))=g^4*(moment 2)^2/2:=by
  have E:(fun s:ℝ=>z s*(leadingDensity g s/2))=fun s=>(g^4*moment 2/2)*boseMoment 2 s:=by
    funext s;unfold leadingDensity;rw [←show z s*s=boseMoment 2 s by simpa using thermal_power 1 s];ring
  rw [E,integral_const_mul,bose_eval 2 (by decide)]
  unfold moment;ring
theorem leading_L1 (g:ℝ):IntegrableOn (fun s=>z s*(leadingDensity g s/2)) (Ioi (0:ℝ)):=by
  have E:(fun s:ℝ=>z s*(leadingDensity g s/2))=fun s=>(g^4*moment 2/2)*boseMoment 2 s:=by
    funext s;unfold leadingDensity;rw [←show z s*s=boseMoment 2 s by simpa using thermal_power 1 s];ring
  rw [E];exact (bose_L1 2 (by decide)).const_mul _
theorem residueKernel_L1 (g:ℝ) (H:contraction g (fullKernel g)<1):
    IntegrableOn (fun s=>z s*(K0 g 0 s*residue g H s)) (Ioi (0:ℝ)):=by
  apply ((residue_L1 g H).const_mul (1/2)).mono'
  · apply (z_meas.mul _).aestronglyMeasurable
    exact ((K0_right_cont g 0).mul ((delta g H).continuous.sub ((continuous_const.mul continuous_id).mul continuous_const))).measurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s S
    change |z s*(K0 g 0 s*residue g H s)|≤(1/2)*(z s*|residue g H s|)
    rw [abs_mul,abs_of_nonneg (z_pos S),abs_mul]
    calc _=|K0 g 0 s| *(z s*|residue g H s|):=by ring
         _≤_:=mul_le_mul_of_nonneg_right (K0_bound _ _ _) (mul_nonneg (z_pos S) (abs_nonneg _))
theorem leadingKernel_L1 (g:ℝ):IntegrableOn (fun s=>z s*((K0 g 0 s-1/2)*leadingDensity g s)) (Ioi (0:ℝ)):=by
  apply ((bose_L1 4 (by decide)).const_mul (g^6*moment 2/2)).mono'
  · apply (z_meas.mul _).aestronglyMeasurable
    exact (((K0_right_cont g 0).sub continuous_const).mul ((continuous_const.mul continuous_id).mul continuous_const)).measurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s S
    change |z s*((K0 g 0 s-1/2)*leadingDensity g s)|≤(g^6*moment 2/2)*boseMoment 4 s
    rw [abs_mul,abs_of_nonneg (z_pos S),abs_mul,abs_of_nonneg (leadingDensity_nonneg g (show 0<s from S))]
    calc _≤z s*((g^2*s^2/2)*leadingDensity g s):=mul_le_mul_of_nonneg_left
           (mul_le_mul_of_nonneg_right (by simpa using K0_deficit g 0 s) (leadingDensity_nonneg g (show 0<s from S))) (z_pos S)
         _=_:=by unfold leadingDensity;rw [←show z s*s^3=boseMoment 4 s by simpa using thermal_power 3 s];ring
theorem actual_integral_residual (g:ℝ) (H:contraction g (fullKernel g)<1):
    integralResidual g H=(∫s in Ioi (0:ℝ),z s*(K0 g 0 s*residue g H s))+
      (∫s in Ioi (0:ℝ),z s*((K0 g 0 s-1/2)*leadingDensity g s)):=by
  have E:(fun s:ℝ=>z s*(K0 g 0 s*delta g H s))=fun s=>z s*(K0 g 0 s*residue g H s)+
    z s*((K0 g 0 s-1/2)*leadingDensity g s)+z s*(leadingDensity g s/2):=by
    funext s;unfold residue leadingDensity;ring
  unfold integralResidual
  have A:=integral_add ((residueKernel_L1 g H).add (leadingKernel_L1 g)) (leading_L1 g)
  have B:=integral_add (residueKernel_L1 g H) (leadingKernel_L1 g)
  try simp only [Pi.add_apply] at A B
  rw [E,A,B,leading_int]
  ring
theorem integral_residual_bound (g:ℝ) (H:contraction g (fullKernel g)<1):
    |integralResidual g H|≤(residueA g H*moment 1+residueB g H*moment 2+residueC g*moment 4)/2+
      g^6*moment 2*moment 4/2:=by
  rw [actual_integral_residual]
  exact (abs_add_le _ _).trans (add_le_add (residue_kernel_bound g H) (leadingKernel_error g))
theorem moment_two:moment 2=2*zeta 3:=by unfold moment;norm_num
theorem actual_dressing_shift (g:ℝ) (H:contraction g (fullKernel g)<1):
    |16*g^2*fullSolution g H 0-16*g^2*mainSolution g H 0+128*g^8*(zeta 3)^2|≤
      64*g^4*((residueA g H*moment 1+residueB g H*moment 2+residueC g*moment 4)/2+g^6*moment 2*moment 4/2):=by
  have E:16*g^2*fullSolution g H 0-16*g^2*mainSolution g H 0+128*g^8*(zeta 3)^2=
      -(64*g^4)*integralResidual g H:=by
    unfold integralResidual
    have Z:=delta_zero g H
    have R:delta g H 0=fullSolution g H 0-mainSolution g H 0:=rfl
    rw [R] at Z
    rw [show moment 2=2*zeta 3 from moment_two]
    linear_combination (16*g^2)*Z
  rw [E,abs_mul,abs_neg,abs_of_nonneg (show 0≤64*g^4 by positivity)]
  exact mul_le_mul_of_nonneg_left (integral_residual_bound g H) (by positivity)
end AdS5CFT4.Perturbative.BES.Cusp
#print axioms AdS5CFT4.Perturbative.BES.Cusp.actual_dressing_shift
