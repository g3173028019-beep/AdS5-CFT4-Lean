import AdS5CFT4.Perturbative.BETHEFiniteGPairLipschitz
import AdS5CFT4.Perturbative.BETHEFiniteGRoot
import Mathlib.Analysis.Calculus.MeanValue

/-! The real cyclic two-magnon Bethe–Yang root in the genuine
small-momentum chart is unique for sufficiently large length at each
finite coupling. This follows from the actual BES series Lipschitz
estimate, not assuming a monotone counting function. No wrapping. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetheFiniteG
open Real Set BES MagnonRep
set_option backward.isDefEq.respectTransparency false

theorem energy_upper(g p:ℝ):energy g p≤1+4*|g|:=by
  have E:energy g p^2=1+16*g^2*Real.sin (p/2)^2:=by unfold energy;exact Real.sq_sqrt (by positivity)
  have S:Real.sin (p/2)^2≤1:=by
    rw [←sq_abs (Real.sin (p/2))]
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg (Real.sin (p/2))) (abs_sin_le_one (p/2)) 2
  have V:=mul_le_mul_of_nonneg_left S (show 0≤16*g^2 by positivity)
  have X:energy g p^2≤(1+4*|g|)^2:=by nlinarith [sq_abs g,abs_nonneg g]
  exact le_of_sq_le_sq X (by positivity)

theorem half_cos_diff(p q:ℝ):|Real.cos (p/2)-Real.cos (q/2)|≤|p-q|/2:=by
  simpa only [←sub_div,abs_div,abs_of_pos (by norm_num:(0:ℝ)<2)] using abs_cos_sub_cos_le (p/2) (q/2)

def denomCap(g:ℝ):ℝ:=8*g^2+(1+4*|g|)/2

theorem denom_diff (g p q:ℝ):
    |energy g p*Real.cos (p/2)-energy g q*Real.cos (q/2)|≤denomCap g*|p-q|:=by
  rw [show energy g p*Real.cos (p/2)-energy g q*Real.cos (q/2)=
    (energy g p-energy g q)*Real.cos (p/2)+energy g q*(Real.cos (p/2)-Real.cos (q/2)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (energy_pos g q)]
  have A:=mul_le_mul (energy_diff g p q) (abs_cos_le_one (p/2)) (abs_nonneg _) (by positivity:0≤8*g^2*|p-q|)
  have B:=mul_le_mul (energy_upper g q) (half_cos_diff p q) (abs_nonneg _) (by positivity)
  exact (add_le_add A B).trans_eq (by unfold denomCap;ring)

theorem reciprocal_diff(g p q:ℝ)(P:|p|≤1)(Q:|q|≤1):
    |cotRecip g p-cotRecip g q|≤(1+4*denomCap g)*|p-q|:=by
  have A(x:ℝ)(X:|x|≤1):1≤2*(energy g x*Real.cos (x/2)):=by
    have B:=cos_small X
    have C:=energy_ge_one g x
    nlinarith [mul_nonneg (show 0≤energy g x-1 by linarith)
      (show 0≤Real.cos (x/2)-1/2 by linarith)]
  have E(x:ℝ)(X:|x|≤1):cotRecip g x=2*Real.sin (x/2)/(2*(energy g x*Real.cos (x/2))):=by
    unfold cotRecip
    field_simp
  rw [E p P,E q Q]
  refine (quotient_diff_bound (A p P) (A q Q)).trans ?_
  rw [←mul_sub,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2),←mul_sub,abs_mul,
    abs_of_pos (by norm_num:(0:ℝ)<2),abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
  have U:=mul_le_mul_of_nonneg_left (half_sin_diff p q) (show 0≤(2:ℝ) by norm_num)
  have V:=mul_le_mul (mul_le_mul_of_nonneg_left (abs_sin_le_one (q/2)) (show 0≤(2:ℝ) by norm_num))
    (mul_le_mul_of_nonneg_left (denom_diff g p q) (show 0≤(2:ℝ) by norm_num)) (by positivity) (by norm_num)
  nlinarith only [U,V]

theorem arctan_diff (x y:ℝ):|Real.arctan x-Real.arctan y|≤|x-y|:=by
  have D(t:ℝ)(_ : t∈(univ:Set ℝ)):DifferentiableAt ℝ Real.arctan t:=(Real.hasDerivAt_arctan t).differentiableAt
  have B(t:ℝ)(_ : t∈(univ:Set ℝ)):‖deriv Real.arctan t‖≤1:=by
    rw [(Real.hasDerivAt_arctan t).deriv,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact div_le_self (by norm_num) (le_add_of_nonneg_right (sq_nonneg t))
  simpa only [Real.norm_eq_abs,one_mul] using
    convex_univ.norm_image_sub_le_of_norm_deriv_le D B (mem_univ y) (mem_univ x)

def totalCap(g:ℝ):ℝ:=2*(1+4*denomCap g)+2*pairCap g

theorem scattering_lipschitz {g G p q:ℝ}(H:|g|≤G)
    (P:|p|≤radius G)(Q:|q|≤radius G):
    |scatteringAngle g p-scatteringAngle g q|≤totalCap g*|p-q|:=by
  have R:=radius_le_one ((abs_nonneg g).trans H)
  unfold scatteringAngle bareAngle totalCap
  rw [add_sub_add_comm,←mul_sub,←mul_sub]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
  have A:|Real.arctan (cotRecip g p)-Real.arctan (cotRecip g q)|≤(1+4*denomCap g)*|p-q|:=
    (arctan_diff _ _).trans (reciprocal_diff g p q (P.trans R) (Q.trans R))
  have B:=actual_pair_lipschitz H P Q
  exact (add_le_add (mul_le_mul_of_nonneg_left A (by norm_num)) (mul_le_mul_of_nonneg_left B (by norm_num))).trans_eq (by ring)

theorem count_strict {g G:ℝ}(H:|g|≤G)(L:ℕ)(K:totalCap g<(L:ℝ)):
    StrictMonoOn (count g L) (Icc (-(radius G)) (radius G)):=by
  intro p P q Q E
  have A:=scattering_lipschitz H (abs_le.mpr Q) (abs_le.mpr P)
  rw [abs_of_pos (sub_pos.mpr E)] at A
  have B:scatteringAngle g q-scatteringAngle g p≤totalCap g*(q-p):=(abs_le.mp A).2
  unfold count
  nlinarith [mul_pos (sub_pos.mpr K) (sub_pos.mpr E)]

theorem unique_physical_chart_root {g G:ℝ}(H:|g|≤G)(L n:ℕ)(N:0<n)
    (L0:0<L)(T:4*π*(n:ℝ)/(L:ℝ)≤radius G)(U:2*bound G≤(L:ℝ))(K:totalCap g<(L:ℝ)):
    ∃! p:ℝ, p∈Icc (-(radius G)) (radius G) ∧ count g L p=2*π*(n:ℝ) ∧ root g L p:=by
  obtain ⟨p,P,Q,E,F,_⟩:=true_root_uniform g G H L n N L0 T U
  have R:=radius_pos ((abs_nonneg g).trans H)
  have A:p∈Icc (-(radius G)) (radius G):=⟨by linarith,Q.trans T⟩
  refine ⟨p,⟨A,E,F⟩,fun q h=>?_⟩
  exact (count_strict H L K).injOn h.1 A (h.2.1.trans E.symm)

#print axioms count_strict
#print axioms unique_physical_chart_root
end AdS5CFT4.Perturbative.BetheFiniteG
