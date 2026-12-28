import AdS5CFT4.Moduli.LLMGrayBulk
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! The horizontal gradients on the axis vanish for the genuine finite
half-disk area integral by a planar change of variables; neither a
smooth continuation of |x| nor a guessed radial derivative is used. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Gray
open Real Set Filter MeasureTheory Metric
open scoped Topology
theorem source_even(R y:ℝ)(w:ℂ):grayField R (-w) y=grayField R w y:=by
  unfold grayField;rw [filling_original measurableSet_ball,filling_original measurableSet_ball,
    ←integral_indicator measurableSet_ball,←integral_indicator measurableSet_ball]
  let f:=fun p:ℂ↦(ball (0:ℂ) R).indicator (fun p↦K y (w-p)) p
  have eq(p:ℂ):(ball (0:ℂ) R).indicator (fun p↦K y (-w-p)) p=f (-p):=by
    unfold f;by_cases h:p∈ball (0:ℂ) R
    · have hp:-p∈ball (0:ℂ) R:=by simpa [Metric.mem_ball] using h
      rw [indicator_of_mem h,indicator_of_mem hp]
      unfold K;simp only [sub_neg_eq_add,show -w-p= -(w+p) by ring,norm_neg]
    · have hp:-p∉ball (0:ℂ) R:=by simpa [Metric.mem_ball] using h
      rw [indicator_of_notMem h,indicator_of_notMem hp]
  simp_rw [eq];rw [integral_neg_eq_self]
def point(y:ℝ):Fin 4→ℝ:=![0,0,0,y]
def xy(q:Fin 4→ℝ):ℂ:=⟨q 1,q 2⟩
def warpfun (f:ℝ→ℝ→ℝ)(R:ℝ)(q:Fin 4→ℝ):ℝ:=f (q 3) (grayField R (xy q) (q 3))
def baseD(f:(Fin 4→ℝ)→ℝ)(y:ℝ)(k:Fin 4):ℝ:=deriv (fun t↦f (Function.update (point y) k (point y k+t))) 0
theorem even_D0(g:ℂ→ℝ)(sy:∀w,g (-w)=g w)(p:ℝ→ℂ)(odd:∀t,p (-t)=-p t):
    deriv (fun t↦g (p t)) 0=0:=by
  have eq:(fun t↦g (p (-t)))=(fun t↦g (p t)):=by funext t;rw [odd,sy]
  have d:=deriv_comp_neg (fun t↦g (p t)) (x:=(0:ℝ))
  change deriv (fun t↦g (p (-t))) 0= -deriv (fun t↦g (p t)) (-0) at d
  rw [eq,neg_zero] at d;linarith
theorem axisD_warp (f:ℝ→ℝ→ℝ)(R:ℝ){y v:ℝ}(hy:0<y)(F:ℝ→ℝ)
    (calcF:∀s,0<s→f s (grayField R 0 s)=F s)(jd:HasDerivAt F v y)(k:Fin 4):
    baseD (warpfun f R) y k=if k=3 then v else 0:=by
  have ev(w:ℂ):f y (grayField R (-w) y)=f y (grayField R w y):=by rw [source_even]
  have dx:=even_D0 (fun w↦f y (grayField R w y)) ev (fun t:ℝ↦⟨t,0⟩) (by intro t;apply Complex.ext <;>simp)
  have dw:=even_D0 (fun w↦f y (grayField R w y)) ev (fun t:ℝ↦⟨0,t⟩) (by intro t;apply Complex.ext <;>simp)
  fin_cases k
  · simp [baseD,warpfun,xy,point,Function.update_of_ne]
  · simpa [baseD,warpfun,xy,point,Function.update_of_ne] using dx
  · simpa [baseD,warpfun,xy,point,Function.update_of_ne] using dw
  · change baseD (warpfun f R) y 3=v
    have eq:(fun t:ℝ↦f (y+t) (grayField R 0 (y+t)))=ᶠ[𝓝 0]fun t↦F (y+t):=by
      have pos:∀ᶠ t:ℝ in 𝓝 0,0<y+t:=by
        exact (isOpen_lt continuous_const (continuous_const.add continuous_id)).mem_nhds (by simpa using hy)
      filter_upwards [pos] with s hs using calcF (y+s) hs
    have ind:deriv (fun t:ℝ↦f (y+t) (grayField R 0 (y+t))) 0=v:=eq.deriv_eq.trans (by rw [deriv_comp_const_add,add_zero,jd.deriv])
    simpa [baseD,warpfun,xy,point,Function.update_of_ne,show (⟨0,0⟩:ℂ)=0 from rfl] using ind
#print axioms source_even
#print axioms axisD_warp
end AdS5CFT4.Moduli.LLM.Gray
