import AdS5CFT4.SUSY.TwistSolitonCurvature
/-! Actual diagonal equal-gauge truncation of the canonical STU
equations in the spatial cigar. The physical STU gauge potential is
L times the dimensionless-in-angle R one-form A; all three copies
have equal strength and X_i=1. Thus the gauge coefficient is 3L²,
as in the independent canonical STU stress convention, and the
scalar source cancels on the constraint Σδlog X_i=0. This checks
the five-dimensional equations, not the full uplift variation. -/
noncomputable section
open Real Matrix BigOperators
namespace AdS5CFT4.SUSY.SpatialSoliton
def phi:Ix:=3
def gMat(g:Ix→ℝ)(i j:Ix):ℝ:=δ i j*g i
def igMat(g:Ix→ℝ)(i j:Ix):ℝ:=δ i j/g i
def F(E:ℝ)(i j:Ix):ℝ:=E*(δ i rd*δ j phi-δ i phi*δ j rd)
def raised(g:Ix→ℝ)(E:ℝ)(i j:Ix):ℝ:=
  ∑a:Ix,∑b:Ix,igMat g i a*igMat g j b*F E a b
def fsq(g:Ix→ℝ)(E:ℝ):ℝ:=∑i:Ix,∑j:Ix,F E i j*raised g E i j
def bil(g:Ix→ℝ)(E:ℝ)(i j:Ix):ℝ:=∑a:Ix,∑b:Ix,F E i a*igMat g a b*F E j b
def traceSource(L:ℝ)(g:Ix→ℝ)(E:ℝ)(i j:Ix):ℝ:=
 (-4/L^2)*gMat g i j+(3*L^2/2)*(bil g E i j-gMat g i j*fsq g E/6)
lemma raised_diagonal(g:Ix→ℝ)(E:ℝ)(i j:Ix):
 raised g E i j=F E i j/(g i*g j):=by
 unfold raised igMat δ
 simp only [ite_div,one_div,zero_div,ite_mul,mul_ite,zero_mul,mul_zero]
 simp [Finset.sum_ite_eq,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
lemma all_raised{L r k E:ℝ}(hL:0<L)(hr:0<r)(hk:0<k)(i j:Ix):
 raised (gDiag L r k) E i j=F E i j:=by
 rw [raised_diagonal]
 fin_cases i<;>fin_cases j<;>
 norm_num [gDiag,F,δ,rd,phi] <;>field_simp [hk.ne'] <;>ring
lemma fsq_actual{L r k E:ℝ}(hL:0<L)(hr:0<r)(hk:0<k):
 fsq (gDiag L r k) E=2*E^2:=by
 unfold fsq
 simp_rw [all_raised hL hr hk]
 norm_num [F,δ,rd,phi,Fin.sum_univ_succ]
 ring
lemma bil_diagonal(g:Ix→ℝ)(E:ℝ)(i j:Ix):
 bil g E i j=∑a:Ix,F E i a*F E j a/g a:=by
 unfold bil igMat δ
 simp_rw [ite_div,one_div,zero_div,mul_ite,ite_mul,mul_zero,zero_mul]
 simp [Finset.sum_ite_eq,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
lemma bil_actual{L r k E:ℝ}(hL:0<L)(hr:0<r)(hk:0<k)(i j:Ix):
 bil (gDiag L r k) E i j=
 if i=j then (if i=3 ∨ i=4 then E^2*gDiag L r k i else 0) else 0:=by
 rw [bil_diagonal]
 fin_cases i<;>fin_cases j<;>
 norm_num [gDiag,F,δ,rd,phi,Fin.sum_univ_succ] <;>
 field_simp [hL.ne',hr.ne',hk.ne'] <;>simp <;>ring
theorem source_read{L r k E:ℝ}(hL:0<L)(hr:0<r)(hk:0<k)(i j:Ix):
 traceSource L (gDiag L r k) E i j=
 if i=j then gDiag L r k i*(-4/L^2+(if i=3 ∨ i=4 then L^2*E^2 else -L^2*E^2/2)) else 0:=by
 rw [traceSource,fsq_actual hL hr hk,bil_actual hL hr hk]
 by_cases H:i=j
 · subst j;by_cases C:i=3∨i=4<;>simp [C,gMat,δ]<;>ring
 · simp [H,gMat,δ]
def fourWedge(E E':ℝ)(i j k l:Ix):ℝ:=
 F E i j*F E' k l-F E i k*F E' j l+F E i l*F E' j k+
 F E k l*F E' i j-F E j l*F E' i k+F E j k*F E' i l
theorem CS_vanish(E E':ℝ)(i j k l:Ix):fourWedge E E' i j k l=0:=by
 unfold fourWedge F;ring
lemma equal_scalar_variation(c:ℝ)(v:Fin 3→ℝ)(h:∑i,v i=0):
 ∑i,c*v i=0:=by rw [←Finset.mul_sum,h,mul_zero]
def metricVol(L r k:ℝ):ℝ:=Real.sqrt (-(∏i:Ix,gDiag L r k i))
theorem vol_actual{L r k:ℝ}(hL:0<L)(hr:0<r)(hk:0<k):
 metricVol L r k=r^3/L^3:=by
 unfold metricVol
 have H: -(∏i:Ix,gDiag L r k i)=(r^3/L^3)^2:=by
  simp [Fin.prod_univ_succ,gDiag]
  field_simp [hL.ne',hk.ne'] <;>ring
 rw [H,Real.sqrt_sq (by positivity)]
def flux(L Q r:ℝ):ℝ:=metricVol L r (K L (r0 L Q) r)*DA L Q r
theorem flux_exact{L Q r:ℝ}(hL:0<L)(hQ:0<Q)(hr:r0 L Q<r):
 flux L Q r= -2*Q^3*L:=by
 have H0:0<r0 L Q:=by unfold r0;positivity
 have HR:=lt_trans H0 hr
 have HK:0<K L (r0 L Q) r:=by unfold K;exact mul_pos (by positivity) (f_pos H0 hr)
 rw [flux,vol_actual hL HR HK,DA]
 field_simp [hL.ne',HR.ne'] <;>ring
theorem Maxwell{L Q r:ℝ}(hL:0<L)(hQ:0<Q)(hr:r0 L Q<r):
 HasDerivAt (flux L Q) 0 r:=by
 apply (hasDerivAt_const r (-2*Q^3*L)).congr_of_eventuallyEq
 filter_upwards [Ioi_mem_nhds hr] with t ht
 exact flux_exact hL hQ ht
#print axioms CS_vanish
#print axioms flux_exact
#print axioms Maxwell
end AdS5CFT4.SUSY.SpatialSoliton
