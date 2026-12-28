import AdS5CFT4.SUSY.SchurIIBKillingConnection
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! Regular Cartesian global-AdS5 coframe at the center rather than
singular spherical angular coordinates at r=0. Static e0=√f dt,
spatial e=I+α y⊗y with f=1+|y|²/L² and
α=−1/(L²√f(1+√f)). Every genuine first directional derivative at
the origin vanishes, so the torsion-free metric spin connection
there is zero. The time component of the already checked physical
IIB Killing equation may therefore be integrated with constant γ0. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin
abbrev CY:=Fin 4→ℝ
def centerR2(y:CY):ℝ:=∑i,y i^2
def centerF(L:ℝ)(y:CY):ℝ:=1+centerR2 y/L^2
def centerE0(L:ℝ)(y:CY):ℝ:=√(centerF L y)
def centerAlpha(L:ℝ)(y:CY):ℝ:= -1/(L^2*centerE0 L y*(1+centerE0 L y))
def centerEsp(L:ℝ)(y:CY)(i j:Fin 4):ℝ:= (if i=j then 1 else 0)+centerAlpha L y*y i*y j
lemma centerR2_nonneg(y:CY):0≤centerR2 y:=by unfold centerR2; positivity
lemma centerF_pos(L:ℝ)(y:CY):0<centerF L y:=by
 have H:=centerR2_nonneg y
 unfold centerF;positivity
lemma centerFrameCoeff{L:ℝ}(hL:0<L)(y:CY):
 2*centerAlpha L y+(centerAlpha L y)^2*centerR2 y= -1/(L^2+centerR2 y):=by
 have H:0<centerE0 L y:=sqrt_pos.mpr (centerF_pos L y)
 have E:centerE0 L y^2=1+centerR2 y/L^2:=by
  rw [centerE0,Real.sq_sqrt (centerF_pos L y).le,centerF]
 have R:centerR2 y=L^2*(centerE0 L y^2-1):=by
  rw [E];field_simp [hL.ne'];ring
 unfold centerAlpha
 rw [R]
 have P:1+centerE0 L y≠0:=by positivity
 field_simp [hL.ne',H.ne',P] <;>ring
lemma centerGram(L:ℝ)(y:CY)(i j:Fin 4):
 ∑k:Fin 4,centerEsp L y i k*centerEsp L y j k=
 (if i=j then 1 else 0)+(2*centerAlpha L y+(centerAlpha L y)^2*centerR2 y)*y i*y j:=by
 unfold centerEsp centerR2
 simp only [add_mul,mul_add,Finset.sum_add_distrib]
 have A:∑k:Fin 4,(if i=k then (1:ℝ) else 0)*(if j=k then 1 else 0)=if i=j then 1 else 0:=by
  simp [ite_mul,mul_ite,eq_comm]
 have B:∑k:Fin 4,(if i=k then (1:ℝ) else 0)*(centerAlpha L y*y j*y k)=centerAlpha L y*y j*y i:=by
  simp [ite_mul,eq_comm]
 have C:∑k:Fin 4,centerAlpha L y*y i*y k*(if j=k then (1:ℝ) else 0)=centerAlpha L y*y i*y j:=by
  simp [mul_ite,eq_comm]
 have D:∑k:Fin 4,centerAlpha L y*y i*y k*(centerAlpha L y*y j*y k)=
   ((centerAlpha L y)^2*y i*y j)*(∑k:Fin 4,y k^2):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro k hk;ring
 rw [A,B,C,D]
 ring
theorem actual_global_spatial_metric{L:ℝ}(hL:0<L)(y:CY)(i j:Fin 4):
 ∑k:Fin 4,centerEsp L y i k*centerEsp L y j k=
 (if i=j then 1 else 0)-y i*y j/(L^2+centerR2 y):=by
 rw [centerGram,centerFrameCoeff hL]
 ring
theorem actual_global_time_metric(L:ℝ)(y:CY):
 -centerE0 L y^2= -(1+centerR2 y/L^2):=by
 rw [centerE0,Real.sq_sqrt (centerF_pos L y).le,centerF]
lemma centerR2_scale(t:ℝ)(v:CY):centerR2 (t • v)=t^2*centerR2 v:=by
 unfold centerR2
 simp_rw [Pi.smul_apply,smul_eq_mul,mul_pow,←Finset.mul_sum]
lemma centerF_path(L:ℝ)(v:CY):HasDerivAt (fun t:ℝ=>centerF L (t • v)) 0 0:=by
 have H:=(((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (centerR2 v/L^2)).const_add 1
 convert H using 1
 · ext t
   rw [centerF,centerR2_scale]
   simp only [Pi.pow_apply]
   ring
 · simp
lemma centerF_zero(L:ℝ)(v:CY):centerF L ((0:ℝ) • v)=1:=by
 simp [centerF,centerR2]
theorem centerE0_jet(L:ℝ)(v:CY):HasDerivAt (fun t:ℝ=>centerE0 L (t • v)) 0 0:=by
 unfold centerE0
 have E:centerF L ((0:ℝ) • v)≠0:=by rw [centerF_zero];norm_num
 simpa using (centerF_path L v).sqrt E
lemma centerE0_zero(L:ℝ)(v:CY):centerE0 L ((0:ℝ) • v)=1:=by rw [centerE0,centerF_zero,Real.sqrt_one]
lemma centerAlpha_jet{L:ℝ}(hL:0<L)(v:CY):
 HasDerivAt (fun t:ℝ=>centerAlpha L (t • v)) 0 0:=by
 have E:=centerE0_jet L v
 have A:=E.const_mul (L^2)
 have B:=E.const_add 1
 have J:HasDerivAt (fun t:ℝ=>L^2*centerE0 L (t • v)*(1+centerE0 L (t • v))) 0 0:=by
  convert A.mul B using 1 <;>simp
 have N:(L^2*centerE0 L ((0:ℝ) • v)*(1+centerE0 L ((0:ℝ) • v)))≠0:=by rw [centerE0_zero];positivity
 unfold centerAlpha
 convert (J.inv N).neg using 1
 · ext t;simp only [Pi.neg_apply,Pi.inv_apply];ring
 · simp
theorem centerEsp_jet{L:ℝ}(hL:0<L)(v:CY)(i j:Fin 4):
 HasDerivAt (fun t:ℝ=>centerEsp L (t • v) i j) 0 0:=by
 have H:=centerAlpha_jet hL v
 have A:= (hasDerivAt_id' (0:ℝ)).mul_const (v i)
 have B:= (hasDerivAt_id' (0:ℝ)).mul_const (v j)
 have J:= ((H.mul A).mul B).const_add (if i=j then (1:ℝ) else 0)
 convert J using 1
 · ext t;rfl
 · simp
/-- At the Cartesian identity coframe, vanishing actual coframe
first jets imply no independent skew torsion-free spin connection.
The three-index permutation argument is exact for any dimension. -/
theorem zero_center_conn{I:Type*}(W:I→I→I→ℝ)
 (skew:∀μ a b,W μ a b+W μ b a=0)
 (torsion:∀μ a b,W μ a b-W b a μ=0)(μ a b:I):W μ a b=0:=by
 linear_combination (torsion μ a b+skew b a μ-torsion b μ a-skew a μ b+
    torsion a b μ+skew μ b a)/2
#print axioms actual_global_spatial_metric
#print axioms centerE0_jet
#print axioms centerEsp_jet
#print axioms zero_center_conn
end AdS5CFT4.SUSY.IIBSpin
