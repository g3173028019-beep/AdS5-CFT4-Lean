import AdS5CFT4.Moduli.TenS5SL3Potential
noncomputable section
namespace AdS5CFT4.Moduli.ChiralSL3
open Finset Matrix Real ChiralTTGeometry ChiralE6
open scoped Matrix BigOperators
def lowDot(y x:Vec):ℝ:=∑i:Axis,if i<3 then y i*x i else 0
def highDot(y x:Vec):ℝ:=∑i:Axis,if i<3 then 0 else y i*x i
def fullDot(y x:Vec):ℝ:=∑i:Axis,y i*x i
def rotSlot(g:Pair15)(y:Vec)(i:Axis):ℝ:=(if i=bOf g then y (aOf g) else 0)-(if i=aOf g then y (bOf g) else 0)
def rotPair(g:Pair15)(y x:Vec):ℝ:=y (aOf g)*x (bOf g)-y (bOf g)*x (aOf g)
/-- Literal normalized angular K_[ab]^m K_[cd]^n M^{ab,cd},
BHS 1506.01385 Eq5.24/5.25 with standard round tangent frame. -/
def originalCoK(P Q:Mat3)(y x:Vec)(i:Axis):ℝ:=∑g:Pair15,∑k:Pair15,sectorUpper P Q (.inl g) (.inl k)*rotSlot g y i*rotPair k y x
def diagonalCoK(P Q:Mat3)(y x:Vec)(i:Axis):ℝ:=∑g:Pair15,gaugeCoeff P Q g*rotSlot g y i*rotPair g y x
lemma actual_original_CoK(P Q:Mat3)(y x:Vec)(i:Axis):originalCoK P Q y x i=diagonalCoK P Q y x i:=by
 unfold originalCoK diagonalCoK;apply sum_congr rfl;intro g _;rw [sum_eq_single g]
 · rw [actual_sector_gauge_diag]
 · intro k _ hk;rw [actual_sector_gauge_off P Q g k hk.symm];ring
 · simp
lemma actual_dot_split(y x:Vec):fullDot y x=lowDot y x+highDot y x:=by
 unfold fullDot lowDot highDot;rw [←sum_add_distrib];apply sum_congr rfl;intro i _;by_cases h:i<3 <;>simp [h]
/-- Exact original angular row for arbitrary y,x, not merely an
inferred product metric. Mixed SO6 generators have weight 1,
inside weights P00/Q00. -/
theorem actual_CoK_row(P Q:Mat3)(y x:Vec)(i:Axis):originalCoK P Q y x i=fullDot y y*x i-fullDot y x*y i+(if i<3 then (P 0 0-1)*(lowDot y y*x i-lowDot y x*y i) else (Q 0 0-1)*(highDot y y*x i-highDot y x*y i)):=by
 rw [actual_original_CoK];unfold diagonalCoK gaugeCoeff rotSlot rotPair lowDot highDot fullDot
 fin_cases i <;>norm_num [aOf,bOf,mixed,Fin.sum_univ_succ] <;>ring
/-- At true unit sphere Y, axial tangent plane eigenvalue a or b. -/
theorem actual_CoK_low(P Q:Mat3)(y x:Vec)(hy:fullDot y y=1)(hL:lowDot y x=0)(hH:highDot y x=0)(hx:∀ i : Axis, 3 ≤ i → x i=0)(i:Axis):originalCoK P Q y x i=(1+(P 0 0-1)*lowDot y y)*x i:=by
 have H:fullDot y x=0:=by rw [actual_dot_split,hL,hH,add_zero]
 rw [actual_CoK_row,hy,H,hL,hH]
 by_cases h:i<3
 · simp [h];ring
 · rw [hx i (not_lt.mp h)];simp [h]
theorem actual_CoK_high(P Q:Mat3)(y x:Vec)(hy:fullDot y y=1)(hL:lowDot y x=0)(hH:highDot y x=0)(hx:∀ i : Axis, i < 3 → x i=0)(i:Axis):originalCoK P Q y x i=(1+(Q 0 0-1)*highDot y y)*x i:=by
 have H:fullDot y x=0:=by rw [actual_dot_split,hL,hH,add_zero]
 rw [actual_CoK_row,hy,H,hL,hH]
 by_cases h:i<3
 · rw [hx i h];simp [h]
 · simp [h];ring
/-- Mixed latitude direction tangent and separately radial in each
three-plane, hence eigenvalue one independent of all scalars. -/
theorem actual_CoK_latitude(P Q:Mat3)(y x:Vec)(hy:fullDot y y=1)(ht:fullDot y x=0)
 (hL:∀ i : Axis, i < 3 → lowDot y y*x i=lowDot y x*y i)(hH:∀ i : Axis, 3 ≤ i → highDot y y*x i=highDot y x*y i)(i:Axis):originalCoK P Q y x i=x i:=by
 rw [actual_CoK_row,hy,ht];by_cases h:i<3
 · rw [if_pos h,hL i h];ring
 · rw [if_neg h,hH i (not_lt.mp h)];ring
def sphereY(c s:ℝ)(u v:Tri→ℝ):Vec:=fun i=>if i<3 then c*u (subAxis i) else s*v (subAxis i)
def sphereLatitude(c s:ℝ)(u v:Tri→ℝ):Vec:=sphereY (-s) c u v
/-- Actual polar unit sphere dot products in 3+3 chart, c=cosθ,s=sinθ. -/
lemma actual_polar_dots(c s:ℝ)(u v:Tri→ℝ)(hu:∑j:Tri,(u j)^2=1)(hv:∑j:Tri,(v j)^2=1):
 lowDot (sphereY c s u v) (sphereY c s u v)=c^2∧highDot (sphereY c s u v) (sphereY c s u v)=s^2∧lowDot (sphereY c s u v) (sphereLatitude c s u v)= -c*s∧highDot (sphereY c s u v) (sphereLatitude c s u v)=c*s:=by
 norm_num [lowDot,highDot,sphereY,sphereLatitude,subAxis,Fin.sum_univ_succ] at hu hv ⊢
 constructor
 · linear_combination c^2*hu
 · constructor
   · linear_combination s^2*hv
   · constructor
     · linear_combination (-c*s)*hu
     · linear_combination (c*s)*hv
/-- Actual geometric latitude probe of the full five-scalar metric. -/
theorem actual_polar_latitude(P Q:Mat3)(c s:ℝ)(u v:Tri→ℝ)(hc:c^2+s^2=1)(hu:∑j:Tri,(u j)^2=1)(hv:∑j:Tri,(v j)^2=1)(i:Axis):originalCoK P Q (sphereY c s u v) (sphereLatitude c s u v) i=sphereLatitude c s u v i:=by
 obtain ⟨A,B,C,D⟩:=actual_polar_dots c s u v hu hv
 apply actual_CoK_latitude
 · rw [actual_dot_split,A,B,hc]
 · rw [actual_dot_split,C,D];ring
 · intro j hj;rw [A,C];simp [sphereY,sphereLatitude,hj];ring
 · intro j hj;rw [B,D];simp [sphereY,sphereLatitude,not_lt_of_ge hj];ring
def lowLift(e:Tri→ℝ):Vec:=fun i=>if i<3 then e (subAxis i) else 0
def highLift(e:Tri→ℝ):Vec:=fun i=>if i<3 then 0 else e (subAxis i)
theorem actual_polar_low_eigen(P Q:Mat3)(c s:ℝ)(u v e:Tri→ℝ)(hc:c^2+s^2=1)(hu:∑j:Tri,(u j)^2=1)(hv:∑j:Tri,(v j)^2=1)(he:∑j:Tri,u j*e j=0)(i:Axis):originalCoK P Q (sphereY c s u v) (lowLift e) i=(P 0 0*c^2+s^2)*lowLift e i:=by
 obtain ⟨A,B,_,_⟩:=actual_polar_dots c s u v hu hv
 have U:fullDot (sphereY c s u v) (sphereY c s u v)=1:=by rw [actual_dot_split,A,B,hc]
 have L:lowDot (sphereY c s u v) (lowLift e)=0:=by norm_num [lowDot,sphereY,lowLift,subAxis,Fin.sum_univ_succ] at he ⊢;linear_combination c*he
 have H:highDot (sphereY c s u v) (lowLift e)=0:=by norm_num [highDot,sphereY,lowLift,Fin.sum_univ_succ]
 rw [actual_CoK_low P Q _ _ U L H (fun j hj=>by simp [lowLift,not_lt_of_ge hj]) i,A]
 linear_combination -(lowLift e i)*hc
theorem actual_polar_high_eigen(P Q:Mat3)(c s:ℝ)(u v e:Tri→ℝ)(hc:c^2+s^2=1)(hu:∑j:Tri,(u j)^2=1)(hv:∑j:Tri,(v j)^2=1)(he:∑j:Tri,v j*e j=0)(i:Axis):originalCoK P Q (sphereY c s u v) (highLift e) i=(Q 0 0*s^2+c^2)*highLift e i:=by
 obtain ⟨A,B,_,_⟩:=actual_polar_dots c s u v hu hv
 have U:fullDot (sphereY c s u v) (sphereY c s u v)=1:=by rw [actual_dot_split,A,B,hc]
 have L:lowDot (sphereY c s u v) (highLift e)=0:=by norm_num [lowDot,sphereY,highLift,Fin.sum_univ_succ]
 have H:highDot (sphereY c s u v) (highLift e)=0:=by norm_num [highDot,sphereY,highLift,subAxis,Fin.sum_univ_succ] at he ⊢;linear_combination s*he
 rw [actual_CoK_high P Q _ _ U L H (fun j hj=>by simp [highLift,hj]) i,B]
 linear_combination -(highLift e i)*hc
#print axioms actual_original_CoK
#print axioms actual_CoK_row
#print axioms actual_CoK_low
#print axioms actual_CoK_high
#print axioms actual_polar_latitude
#print axioms actual_polar_low_eigen
#print axioms actual_polar_high_eigen
end AdS5CFT4.Moduli.ChiralSL3
