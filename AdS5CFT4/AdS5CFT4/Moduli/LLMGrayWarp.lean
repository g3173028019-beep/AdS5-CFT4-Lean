import AdS5CFT4.Moduli.LLMGrayBulk
import AdS5CFT4.Moduli.LLMDiskPrimitive
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Exact warp factors on the symmetry axis of a half-gray finite disk,
including both physical S³-radius derivatives. No asymptotic substitution
inside the metric or its curvature is made here. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Gray
open Real Filter Set
open scoped Topology
def W(R y:ℝ):ℝ:=R^2+2*y^2
def D(R y:ℝ):ℝ:=sqrt (W R y)
def Z(R y:ℝ):ℝ:=y^2/(2*(R^2+y^2))
def P(R y:ℝ):ℝ:=y*D R y/R
def M(R y:ℝ):ℝ:=y*R/D R y
def H(R y:ℝ):ℝ:=2*y*(R^2+y^2)/(R*D R y)
theorem posW {R:ℝ}(hR:0<R)(y:ℝ):0<W R y:=by unfold W;positivity
theorem posD {R:ℝ}(hR:0<R)(y:ℝ):0<D R y:=sqrt_pos.mpr (posW hR y)
theorem dsquared {R:ℝ}(hR:0<R)(y:ℝ):D R y^2=W R y:=sq_sqrt (posW hR y).le
theorem axis_input {R y:ℝ}(hr:0<R)(hy:0<y):grayField R 0 y=Z R y:=by
  rw [show (0:ℂ)=((0:ℝ):ℂ) by simp,gray_disk_field hr.le (by norm_num) hy]
  have sp:0<R^2+y^2:=by positivity
  have d:disc R 0 y=R^2+y^2:=by
    unfold disc B;rw [show ((0:ℝ)^2+y^2-R^2)^2+4*y^2*R^2=(R^2+y^2)^2 by ring,sqrt_sq sp.le]
  unfold grayDisk diskZ Z;rw [d];unfold B;field_simp;ring
theorem axis_warps {R y:ℝ}(hr:0<R)(hy:0<y):
    hInv y (Z R y)=H R y ∧ spherePlus y (Z R y)=P R y ∧ sphereMinus y (Z R y)=M R y:=by
  have sp:0<R^2+y^2:=by positivity
  have wp:=posW hr y;have dp:=posD hr y;have sq:=dsquared hr y
  have a:1+2*Z R y=W R y/(R^2+y^2):=by unfold Z W;field_simp;ring
  have b:1-2*Z R y=R^2/(R^2+y^2):=by unfold Z;field_simp;ring
  have pl:(1+2*Z R y)/(1-2*Z R y)=(D R y/R)^2:=by rw [a,b,div_pow,sq];field_simp
  have mi:(1-2*Z R y)/(1+2*Z R y)=(R/D R y)^2:=by rw [a,b,div_pow,sq];field_simp
  have hi:(1-4*Z R y^2)=(R*D R y/(R^2+y^2))^2:=by
    rw [show 1-4*Z R y^2=(1+2*Z R y)*(1-2*Z R y) by ring,a,b,div_pow,mul_pow,sq];field_simp <;>ring
  rw [spherePlus,sphereMinus,hInv,pl,mi,hi,sqrt_sq (by positivity),sqrt_sq (by positivity),sqrt_sq (by positivity)]
  unfold H P M;constructor
  · field_simp
  · constructor <;>ring
def dP(R y:ℝ):ℝ:=P R y*(1/y+2*y/W R y)
def dM(R y:ℝ):ℝ:=M R y*(1/y-2*y/W R y)
theorem axis_slopes {R y:ℝ}(hr:0<R)(hy:0<y):
    HasDerivAt (P R) (dP R y) y ∧ HasDerivAt (M R) (dM R y) y:=by
  have w:HasDerivAt (W R) (4*y) y:=by
    apply ((((hasDerivAt_id y).fun_pow 2).const_mul 2).const_add (R^2)).congr_deriv;norm_num;ring
  have dc:HasDerivAt (D R) (2*y/D R y) y:=by
    apply (w.sqrt (posW hr y).ne').congr_deriv
    change 4*y/(2*D R y)=_;field_simp;ring
  have d:=posD hr y;have wp:=posW hr y;have sq:=dsquared hr y
  constructor
  · apply (((hasDerivAt_id y).fun_mul dc).div_const R).congr_deriv
    unfold dP P;simp only [id_eq];field_simp;ring_nf;rw [sq];ring
  · apply (((hasDerivAt_id y).mul_const R).div dc d.ne').congr_deriv
    unfold dM M;simp only [id_eq];field_simp;ring_nf;rw [sq];ring
def Ksection(R y:ℝ):ℝ:= -H R y*dP R y*dM R y/(4*(P R y*M R y))
def finiteScaled(R y:ℝ):ℝ:= -(R^2+y^2)/(2*R*D R y)*(1-4*y^4/(W R y)^2)
theorem scaled_curvature {R y:ℝ}(hR:0<R)(hy:0<y):y*Ksection R y=finiteScaled R y:=by
  have dp:=posD hR y;have wp:=posW hR y
  unfold Ksection dP dM finiteScaled H P M;field_simp;ring
theorem gray_curvature_limit {R:ℝ}(hR:0<R):
    Tendsto (fun y:ℝ↦y*Ksection R y) (𝓝[>] 0) (𝓝 (-1/2)) ∧
    Tendsto (Ksection R) (𝓝[>] 0) atBot :=by
  have z:D R 0=R:=by simp [D,W,sqrt_sq hR.le]
  have c:ContinuousAt (finiteScaled R) 0:=by
    unfold finiteScaled;have dn:=posD hR 0;have wn:=posW hR 0
    have dc:Continuous (D R):=by unfold D W;fun_prop
    have wc:Continuous (W R):=by unfold W;fun_prop
    fun_prop (disch:=positivity)
  have l:Tendsto (fun y:ℝ↦y*Ksection R y) (𝓝[>] 0) (𝓝 (-1/2)):=by
    have e:finiteScaled R 0= -1/2:=by rw [finiteScaled,z];simp only [zero_pow (by decide:2≠0),zero_pow (by decide:4≠0),add_zero,mul_zero,zero_div,sub_zero,mul_one];field_simp <;>ring
    rw [←e];apply (c.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with y hy using (scaled_curvature hR hy).symm
  refine ⟨l,?_⟩
  apply (l.neg_mul_atTop (by norm_num) tendsto_inv_nhdsGT_zero).congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with y hy
  have n:y≠0:=ne_of_gt hy;change (y*Ksection R y)*y⁻¹=Ksection R y;field_simp
#print axioms axis_input
#print axioms axis_slopes
#print axioms gray_curvature_limit
end AdS5CFT4.Moduli.LLM.Gray
