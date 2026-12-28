import AdS5CFT4.Perturbative.SL2TreeHexagonComparison

/-! Actual length-two, spin-two cyclic root, physical splitting bridge
ell_31=1 (BKV Table 46 opposite bridge ell_23=2), and its tree
hexagon structure constant relative to the vacuum. This is separate
from the prior long-chain existence theorem. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2TreeHexagon
open Real Complex MagnonRep BetheFiniteG

def root3:ℂ:=(Real.sqrt 3:ℂ)
def cubicMarker:ℂ:=(-1+I*root3)/2

theorem root3sq:root3^2=3:=by
  unfold root3
  rw [←Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num

theorem marker_u0:markerTree u0=cubicMarker:=by
  have D:(u0:ℂ)-I/2≠0:=by intro E;have T:=congrArg Complex.im E;simp at T
  apply (div_eq_iff D).mpr
  unfold u0 cubicMarker
  change ((Real.sqrt 3/6:ℝ):ℂ)+I/2=(-1+I*root3)/2*(((Real.sqrt 3/6:ℝ):ℂ)-I/2)
  push_cast
  change _=_
  have R:((Real.sqrt 3:ℂ))^2=3:=root3sq
  unfold root3
  linear_combination -(1/12:ℂ)*I*R + ((Real.sqrt 3:ℂ)/4)*Complex.I_sq

theorem marker_minus_u0:markerTree (-u0)=(-1-I*root3)/2:=by
  have D:((-u0:ℝ):ℂ)-I/2≠0:=by intro E;have T:=congrArg Complex.im E;simp at T
  apply (div_eq_iff D).mpr
  unfold u0
  push_cast
  have R:((Real.sqrt 3:ℂ))^2=3:=root3sq
  unfold root3
  linear_combination -(1/12:ℂ)*I*R + (-(Real.sqrt 3:ℂ)/4)*Complex.I_sq

theorem h_forward:hTree u0 (-u0)=(1+I*root3)/4:=by
  have N:((u0- -u0:ℝ):ℂ)-I≠0:=by intro E;have T:=congrArg Complex.im E;simp at T
  unfold hTree
  apply (div_eq_iff N).mpr
  unfold u0
  push_cast
  have R:((Real.sqrt 3:ℂ))^2=3:=root3sq
  unfold root3
  linear_combination -(1/12:ℂ)*I*R+((Real.sqrt 3:ℂ)/4)*Complex.I_sq

theorem h_reverse:hTree (-u0) u0=(1-I*root3)/4:=by
  have N:((-u0-u0:ℝ):ℂ)-I≠0:=by intro E;have T:=congrArg Complex.im E;simp at T
  unfold hTree
  apply (div_eq_iff N).mpr
  unfold u0
  push_cast
  have R:((Real.sqrt 3:ℂ))^2=3:=root3sq
  unfold root3
  linear_combination -(1/12:ℂ)*I*R-((Real.sqrt 3:ℂ)/4)*Complex.I_sq

theorem scatter_u0:scatterTree u0 (-u0)=cubicMarker:=by
  unfold scatterTree
  rw [h_forward,h_reverse]
  apply (div_eq_iff (by intro E; have T:=congrArg Complex.re E; simp [root3,Complex.mul_re] at T)).mpr
  unfold cubicMarker
  have A:(I*root3)^2= -3:=by rw [mul_pow,Complex.I_sq,root3sq];ring
  calc
    _=(-1+2*I*root3-(I*root3)^2)/8:=by rw [A];ring
    _=_:=by ring

theorem marker_cube:cubicMarker^3=1:=by
  have A:(I*root3)^2= -3:=by rw [mul_pow,Complex.I_sq,root3sq];ring
  unfold cubicMarker
  calc
    _=((I*root3)^3-3*(I*root3)^2+3*(I*root3)-1)/8:=by ring
    _=1:=by rw [pow_succ (I*root3) 2,A];ring

theorem konishi_tree_root:phase (pTree u0)^2*scatterTree u0 (-u0)=1:=by
  rw [phase_marker _ u0pos.ne',marker_u0,scatter_u0,←pow_succ,marker_cube]

theorem partition_exact_value:partitionTree u0 1=3*(1+I*root3)/2:=by
  unfold partitionTree
  rw [h_forward,scatter_u0,marker_u0,marker_minus_u0,pow_one,pow_one]
  have A:(I*root3)^2= -3:=by rw [mul_pow,Complex.I_sq,root3sq];ring
  unfold cubicMarker
  calc
    _=(3+3*I*root3)/2-((I*root3)^2+3)/4:=by ring
    _=_:=by rw [A];ring

theorem partition_norm_value:‖partitionTree u0 1‖^2=9:=by
  rw [partition_exact_value,Complex.sq_norm]
  unfold root3
  simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im]
  nlinarith [Real.sq_sqrt (by norm_num:0 ≤ (3:ℝ))]

theorem konishi_tree_weight:
    ‖partitionTree u0 1‖^2/(jacobianMatrix (fderiv ℝ (counts 2) (u0,-u0))).det=1/6:=by
  rw [partition_norm_value,konishi_tree_det]
  norm_num

/-- Independent previously measured gauge OPE coefficient 2/binom(2j,j)
normalized by its own BPS j=0 member. No equality of overall external
operator normalization is imposed; both quantities are relative weights. -/
def gaugeTreeRatio(j:ℕ):ℝ:=(2/((2*j).choose j:ℝ))/(2/((2*0).choose 0:ℝ))

theorem normalized_gauge_match:
    ‖partitionTree u0 1‖^2/(jacobianMatrix (fderiv ℝ (counts 2) (u0,-u0))).det=gaugeTreeRatio 2:=by
  rw [konishi_tree_weight]
  norm_num [gaugeTreeRatio,Nat.choose]

theorem tree_scatter_phase {u v:ℝ}(N:u-v≠0):
    phase (deltaTree (u,v))=scatterTree u v:=by
  let d:=u-v
  have D:(d:ℂ)≠0:=Complex.ofReal_ne_zero.mpr N
  have A:(d:ℂ)-I≠0:=rational_no_pole d
  have B:(d:ℂ)+I≠0:=by intro E;have T:=congrArg Complex.im E;simp at T
  have E:1-I*((1/d:ℝ):ℂ)≠0:=by intro J;have T:=congrArg Complex.re J;simp at T
  unfold deltaTree scatterTree hTree
  rw [physical_rational_phase,show (v-u:ℝ)= -d by unfold d;ring]
  change (1+I*((1/d:ℝ):ℂ))/(1-I*((1/d:ℝ):ℂ))=
    ((d:ℂ)/((d:ℂ)-I))/(((-d:ℝ):ℂ)/(((-d:ℝ):ℂ)-I))
  push_cast
  rw [show -(d:ℂ)-I= -((d:ℂ)+I) by ring,neg_div_neg_eq]
  field_simp [A,B,D,E] <;>ring

theorem cubic_marker_inverse:markerTree u0*markerTree (-u0)=1:=by
  rw [marker_u0,marker_minus_u0]
  have A:(I*root3)^2= -3:=by rw [mul_pow,Complex.I_sq,root3sq];ring
  unfold cubicMarker
  calc
    _=(1-(I*root3)^2)/4:=by ring
    _=1:=by rw [A];ring

theorem konishi_tree_level_matched:
    phase (pTree u0)*phase (pTree (-u0))=1∧
    phase (pTree (-u0))^2*scatterTree (-u0) u0=1:=by
  have K:phase (pTree u0)*phase (pTree (-u0))=1:=by
    rw [phase_marker _ u0pos.ne',phase_marker _ (neg_ne_zero.mpr u0pos.ne'),cubic_marker_inverse]
  have X:hTree u0 (-u0)≠0:=by rw [h_forward];intro E;have T:=congrArg Complex.re E;simp [root3,Complex.mul_re] at T
  have Y:hTree (-u0) u0≠0:=by rw [h_reverse];intro E;have T:=congrArg Complex.re E;simp [root3,Complex.mul_re] at T
  have R:scatterTree u0 (-u0)*scatterTree (-u0) u0=1:=by unfold scatterTree;field_simp [X,Y]
  have C:phase (pTree u0)^2*phase (pTree (-u0))^2=1:=by rw [←mul_pow,K,one_pow]
  refine ⟨K,?_⟩
  calc
    _=(phase (pTree u0)^2*scatterTree u0 (-u0))*(phase (pTree (-u0))^2*scatterTree (-u0) u0):=by rw [konishi_tree_root,one_mul]
    _=(phase (pTree u0)^2*phase (pTree (-u0))^2)*(scatterTree u0 (-u0)*scatterTree (-u0) u0):=by ring
    _=1:=by rw [C,R,mul_one]

#print axioms konishi_tree_root
#print axioms normalized_gauge_match
#print axioms konishi_tree_level_matched
end AdS5CFT4.Perturbative.SL2TreeHexagon
