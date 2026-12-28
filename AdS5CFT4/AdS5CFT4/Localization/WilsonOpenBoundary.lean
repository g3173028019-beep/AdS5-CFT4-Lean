import AdS5CFT4.Localization.WilsonOpenInverseRoot
/-! The literal measured boundary phase in the inverse Zhukovsky
coordinate. A global disk bound controls the entire angular contour
for each finite g, including the previously divergent endpoint p=0. -/
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate
namespace AdS5CFT4.Localization.WilsonOpen
open Perturbative.BES Perturbative.MagnonRep BoundaryDressing
open CurvatureContour (z z_cont circle_int)
open SchurGas (circle circle_mass)

def diskKernel(a:ℂ)(t:ℝ):ℂ:=z t*a/(1-z t*a)
def diskP(g:ℝ)(a:ℂ):ℂ:=∫t,diskKernel a t*L g t ∂circle
def boundary(g p:ℝ):ℝ:=(diskP g (invPlus g p)-diskP g (invMinus g p)).im

lemma disk_denom_bound{r:ℝ}{a:ℂ}(A:‖a‖≤r)(t:ℝ):
    1-r≤‖1-z t*a‖:=by
  have H:=norm_sub_norm_le (1:ℂ) (z t*a)
  rw [norm_one,norm_mul,z_norm,one_mul] at H
  linarith
lemma disk_denom_ne{r:ℝ}{a:ℂ}(R:r<1)(A:‖a‖≤r)(t:ℝ):1-z t*a≠0:=
  norm_pos_iff.mp ((sub_pos.mpr R).trans_le (disk_denom_bound A t))

lemma disk_int(g:ℝ){a:ℂ}(A:‖a‖<1):Integrable (fun t=>diskKernel a t*L g t) circle:=by
  have U:Continuous (fun t=>z t*a):=z_cont.mul continuous_const
  apply circle_int
  unfold diskKernel
  exact (U.div (continuous_const.sub U) (disk_denom_ne A le_rfl)).mul (L_cont g)

lemma disk_kernel_diff{r:ℝ}(R:r<1){a b:ℂ}(A:‖a‖≤r)(B:‖b‖≤r)(t:ℝ):
    ‖diskKernel a t-diskKernel b t‖≤‖a-b‖/(1-r)^2:=by
  unfold diskKernel
  rw [show z t*a/(1-z t*a)-z t*b/(1-z t*b)=z t*(a-b)/((1-z t*a)*(1-z t*b)) by
    field_simp [disk_denom_ne R A t,disk_denom_ne R B t];ring,
    norm_div,norm_mul,norm_mul,z_norm,one_mul]
  apply div_le_div_of_nonneg_left (norm_nonneg _) (by positivity [sub_pos.mpr R])
  exact (mul_le_mul (disk_denom_bound A t) (disk_denom_bound B t) (by linarith) (norm_nonneg _)).trans_eq' (by ring)

lemma diskP_diff(g:ℝ){r:ℝ}(R:r<1){a b:ℂ}(A:‖a‖≤r)(B:‖b‖≤r):
    ‖diskP g a-diskP g b‖≤4*π*|g| *‖a-b‖/(1-r)^2:=by
  unfold diskP
  rw [←integral_sub (disk_int g (A.trans_lt R)) (disk_int g (B.trans_lt R))]
  have F(t:ℝ):‖diskKernel a t*L g t-diskKernel b t*L g t‖≤4*π*|g| *‖a-b‖/(1-r)^2:=by
    rw [←sub_mul,norm_mul]
    exact (mul_le_mul (disk_kernel_diff R A B t) (L_bound g t) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  refine (norm_integral_le_of_norm_le_const (C:=4*π*|g| *‖a-b‖/(1-r)^2) (Eventually.of_forall F)).trans_eq ?_
  simp [measureReal_def,circle_mass]

lemma diskP_bind(g:ℝ){x:ℂ}(X:1<‖x‖):diskP g x⁻¹=P g x:=by
  have J:x≠0:=norm_pos_iff.mp (zero_lt_one.trans X)
  unfold diskP P
  apply integral_congr_ae
  exact Eventually.of_forall (fun t=>by
    unfold density diskKernel
    have N:=offCircle X.ne' t
    have U:1-z t*x⁻¹≠0:=by
      intro E
      have F:=congrArg (fun v:ℂ=>v*x) E
      have R:(1-z t*x⁻¹)*x=x-z t:=by rw [sub_mul,one_mul,mul_assoc,inv_mul_cancel₀ J,mul_one]
      rw [R,zero_mul] at F
      exact N F
    field_simp [J,N,U]
    <;>ring)

lemma actual_boundary{g s:ℝ}(G:0<g)(S:s∈Ioo 0 (1/4)):
    boundary g (2*angle s)=pPhase g s:=by
  unfold boundary pPhase
  rw [physical_inverse G S,physical_inverse_minus G S,diskP_bind g (pPlus_norm G S),diskP_bind g (pMinus_norm G S)]

def boundaryCap(g:ℝ):ℝ:=8*π*|g| *(ampCap g+1)/(1-rad g)^2
lemma boundaryCap_nonneg(g:ℝ):0≤boundaryCap g:=by unfold boundaryCap;positivity [ampCap_nonneg g]
theorem actual_boundary_lip(g p q:ℝ):|boundary g p-boundary g q|≤boundaryCap g*|p-q|:=by
  unfold boundary
  rw [←Complex.sub_im]
  have E:diskP g (invPlus g p)-diskP g (invMinus g p)-
      (diskP g (invPlus g q)-diskP g (invMinus g q))=
      (diskP g (invPlus g p)-diskP g (invPlus g q))-(diskP g (invMinus g p)-diskP g (invMinus g q)):=by ring
  rw [E]
  refine (Complex.abs_im_le_norm _).trans ((norm_sub_le _ _).trans ?_)
  have A:=diskP_diff g (rad_lt g) (invplus_rad g p) (invplus_rad g q)
  have B:=diskP_diff g (rad_lt g) (invminus_rad g p) (invminus_rad g q)
  have C:‖invMinus g p-invMinus g q‖=‖invPlus g p-invPlus g q‖:=by rw [invminus_conj,invminus_conj,←map_sub,Complex.norm_conj]
  rw [C] at B
  have D:=invplus_lip g p q
  have K:0≤4*π*|g|:=by positivity
  have F:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left D K) (by positivity:0≤(1-rad g)^2)
  exact (add_le_add (A.trans F) (B.trans F)).trans_eq (by unfold boundaryCap;ring)

lemma zero_boundary(g:ℝ):boundary g 0=0:=by
  have A:invPlus g 0=0:=by simp [invPlus,ρ]
  have B:invMinus g 0=0:=by simp [invMinus,ρ]
  simp [boundary,A,B]

lemma pi_boundary{g:ℝ}(G:0<g):boundary g π=0:=by
  have A:invPlus g π= -(amplitude g π:ℂ)*I:=by
    change (amplitude g π:ℂ)*phase (-(π/2))=_
    rw [Perturbative.BetheFiniteG.phase_components_real,Real.cos_neg,Real.sin_neg,Real.cos_pi_div_two,Real.sin_pi_div_two]
    push_cast;ring
  have B:invMinus g π=(amplitude g π:ℂ)*I:=by
    rw [invminus_conj,A,map_mul,Complex.conj_I,map_neg,Complex.conj_ofReal]
    ring
  have N:amplitude g π≠0:=Perturbative.BetheFiniteG.amp_nonzero G.ne' (by simp)
  have R:1<‖(invPlus g π)⁻¹‖:=(Perturbative.BetheFiniteG.physical_xp_exterior G.ne' (by simp))
  have S:1<‖(invMinus g π)⁻¹‖:=(Perturbative.BetheFiniteG.physical_xm_exterior G.ne' (by simp))
  have E:invMinus g π= -invPlus g π:=by rw [A,B];ring
  unfold boundary
  rw [←inv_inv (invPlus g π),←inv_inv (invMinus g π),diskP_bind g R,diskP_bind g S]
  rw [E,inv_neg,parity,sub_self,Complex.zero_im]

#print axioms actual_boundary
#print axioms actual_boundary_lip
#print axioms pi_boundary
end AdS5CFT4.Localization.WilsonOpen
