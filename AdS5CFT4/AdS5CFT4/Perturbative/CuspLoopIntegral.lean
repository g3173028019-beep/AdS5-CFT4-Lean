import AdS5CFT4.Perturbative.NullCuspArea
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Convergent one-loop fluctuation determinant per physical cusp area

The positively continued bosonic normal channels have squared masses
4,2,2,0,0,0,0,0. The κ-gauge GS sector gives eight fermionic unit channels.
Here the common regulator is removed from the *combined* radial determinant,
not separately from four divergent integrals. The IR massless logarithm
is retained. With p²=x the half-log Fourier measure is dx/(8π). -/
noncomputable section
namespace AdS5CFT4.Perturbative.NullCusp.Q
open Real Filter Set
open scoped Topology Interval
set_option linter.unusedSimpArgs false

def logs (x : ℝ) :=log (x+4)+2*log (x+2)+5*log x-8*log (x+1)
def xm (a x : ℝ) :=(x+a)*log (x+a)
def ant (x : ℝ) :=xm 4 x+2*xm 2 x+5*xm 0 x-8*xm 1 x
def determinantCut (a b : ℝ) :=(∫ x in a..b,logs x)/(8*π)

theorem mass_supertrace : (1+2+5-8:ℤ)=0 ∧ (4+2*2+5*0-8*1:ℤ)=0 :=by norm_num

theorem xm_deriv {x : ℝ} (X : 0<x) {m : ℝ} (M : 0≤m) : HasDerivAt (xm m) (log (x+m)+1) x :=by
  have A:=(hasDerivAt_id' x).add_const m
  have n : x+m≠0:=(add_pos_of_pos_of_nonneg X M).ne'
  convert A.mul (A.log n) using 1
  · rfl
  · field_simp

theorem ant_deriv {x : ℝ} (X : 0<x) : HasDerivAt ant (logs x) x :=by
  have H:=(((xm_deriv X (by norm_num : (0:ℝ)≤4)).add ((xm_deriv X (by norm_num : (0:ℝ)≤2)).const_mul 2)).add
    ((xm_deriv X (by norm_num : (0:ℝ)≤0)).const_mul 5)).sub ((xm_deriv X (by norm_num : (0:ℝ)≤1)).const_mul 8)
  convert H using 1
  · rfl
  · unfold logs;rw [add_zero];ring

theorem determinant_reg {a b : ℝ} (A : 0<a) (B : 0<b) :
    determinantCut a b=(ant b-ant a)/(8*π) :=by
  unfold determinantCut;congr 1
  have pos (x : ℝ) (X : x∈uIcc a b) : 0<x:=lt_of_lt_of_le (lt_min A B) X.1
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x X=>ant_deriv (pos x X))
  have C : ContinuousOn logs (uIcc a b):=by
    refine fun x hx=>?_ 
    apply ContinuousAt.continuousWithinAt;have p:=pos x hx
    unfold logs;fun_prop (disch:=positivity)
  exact C.intervalIntegrable

theorem ant_small : Tendsto ant (𝓝[>] (0:ℝ)) (𝓝 (12*log 2)) :=by
  have c (m : ℝ) : Continuous (xm m) :=Real.continuous_mul_log.comp (continuous_id.add continuous_const)
  have f : Continuous ant :=((c 4).add ((c 2).const_mul 2) |>.add ((c 0).const_mul 5)).sub ((c 1).const_mul 8)
  have v : ant 0=12*log 2:=by
    simp [ant,xm,show (4:ℝ)=2*2 by norm_num,Real.log_mul];ring
  simpa only [v] using (f.tendsto 0).mono_left (nhdsWithin_le_nhds)

def tailPiece (m x : ℝ) :=(x+m)*log (1+m/x)
theorem tail_limit (m : ℝ) : Tendsto (tailPiece m) atTop (𝓝 m) :=by
  have h : Tendsto (fun x : ℝ=>x*(m/x)) atTop (𝓝 m) :=by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x X;field_simp
  have a:=Real.tendsto_mul_log_one_add_of_tendsto h
  have b:=((tendsto_const_nhds (x:=(1:ℝ))).add (tendsto_inv_atTop_zero.const_mul m))
  simp only [mul_zero,add_zero] at b
  have c:=((Real.continuousAt_log one_ne_zero).tendsto.comp b).const_mul m
  simp only [Real.log_one,mul_zero] at c
  have d:=a.add c
  simp only [add_zero] at d
  apply d.congr;intro x
  dsimp [tailPiece,Function.comp_def,div_eq_mul_inv];ring

theorem effective_tail {x : ℝ} (X : 0<x) :
    ant x=tailPiece 4 x+2*tailPiece 2 x+5*tailPiece 0 x-8*tailPiece 1 x :=by
  have e (m : ℝ) (hm : 0≤m) : xm m x=(x+m)*log x+tailPiece m x :=by
    have h : 0<1+m/x:=by positivity
    have Y : x+m=x*(1+m/x):=by field_simp
    unfold xm tailPiece
    rw [show log (x+m)=log x+log (1+m/x) by rw [←Real.log_mul X.ne' h.ne',←Y] ]
    ring
  unfold ant
  rw [e _ (by norm_num),e _ (by norm_num),e _ (by norm_num),e _ (by norm_num)]
  ring

theorem ant_large : Tendsto ant atTop (𝓝 0) :=by
  have H:=(((tail_limit 4).add ((tail_limit 2).const_mul 2)).add ((tail_limit 0).const_mul 5)).sub ((tail_limit 1).const_mul 8)
  norm_num at H
  apply H.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with x X;symm;exact effective_tail X

theorem cutoff_removal {ι : Type*} {l : Filter ι} {a b : ι→ℝ}
    (ir : Tendsto a l (𝓝[>] (0:ℝ))) (uv : Tendsto b l atTop) :
    Tendsto (fun i=>determinantCut (a i) (b i)) l (𝓝 (-3*log 2/(2*π))) :=by
  have H:=((ant_large.comp uv).sub (ant_small.comp ir)).div_const (8*π)
  rw [show (0-12*log 2)/(8*π)= -3*log 2/(2*π) by ring] at H
  apply H.congr'
  filter_upwards [ir.eventually self_mem_nhdsWithin,uv.eventually (eventually_gt_atTop (0:ℝ))] with i A B
  symm;exact determinant_reg A B

end AdS5CFT4.Perturbative.NullCusp.Q
#print axioms AdS5CFT4.Perturbative.NullCusp.Q.cutoff_removal
