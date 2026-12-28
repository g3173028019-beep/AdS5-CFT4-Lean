import AdS5CFT4.Moduli.LLMCrossingSymmetry
import AdS5CFT4.Moduli.LLMGraySphereChart
/-! The original Cartesian LLM connection is zero on the vertical
bulk line directly above the crossing, by inversion symmetry of
the genuinely binary droplet. The actual coordinate directional jets
of the two sphere warp factors on that line are evaluated by the
exact reflected scalar slices, not by a guessed gray continuation. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Crossing
open Real Set MeasureTheory Filter Complex Mixed
open scoped Topology Matrix

theorem inversion_color(p:ℂ):(-p)∈seen black 0 ↔ p∈seen black 0:=by
  change 0<(0-(-p):ℂ).re*(0-(-p):ℂ).im ↔ 0<(0-p:ℂ).re*(0-p:ℂ).im
  simp

theorem center_connection(y:ℝ):
    HalfPlane.fieldX black 0 y=0 ∧ HalfPlane.fieldY black 0 y=0:=by
  let D:=seen black 0
  constructor
  · let F:=D.indicator (fun p:ℂ=>VX p.re p.im y)
    have eq(p:ℂ):F (-p)= -F p:=by
      have h:=inversion_color p
      by_cases hp:p∈D
      · have hn:-p∈D:=h.mpr hp
        unfold F
        rw [indicator_of_mem hn,indicator_of_mem hp]
        simp [VX,den,neg_div]
      · have hn:-p∉D:=fun e=>hp (h.mp e)
        simp [F,indicator_of_notMem hp,indicator_of_notMem hn]
    have I:=integral_neg_eq_self F volume
    simp_rw [eq] at I
    rw [integral_neg] at I
    unfold HalfPlane.fieldX
    rw [←integral_indicator (seen_meas black_meas 0)]
    change (∫p:ℂ,F p)=0
    linarith
  · let F:=D.indicator (fun p:ℂ=>VY p.re p.im y)
    have eq(p:ℂ):F (-p)= -F p:=by
      have h:=inversion_color p
      by_cases hp:p∈D
      · have hn:-p∈D:=h.mpr hp
        unfold F
        rw [indicator_of_mem hn,indicator_of_mem hp]
        simp [VY,den,neg_div]
      · have hn:-p∉D:=fun e=>hp (h.mp e)
        simp [F,indicator_of_notMem hp,indicator_of_notMem hn]
    have I:=integral_neg_eq_self F volume
    simp_rw [eq] at I
    rw [integral_neg] at I
    unfold HalfPlane.fieldY
    rw [←integral_indicator (seen_meas black_meas 0)]
    change (∫p:ℂ,F p)=0
    linarith

theorem center_warps {y:ℝ}(hy:0<y):
    hInv y (zfield black 0 y)=2*y ∧
    spherePlus y (zfield black 0 y)=y ∧ sphereMinus y (zfield black 0 y)=y:=by
  rw [center_z hy]
  simp [hInv,spherePlus,sphereMinus]

def point(y:ℝ):Fin 4→ℝ:=![0,0,0,y]
def xy(q:Fin 4→ℝ):ℂ:=⟨q 1,q 2⟩
def warp(f:ℝ→ℝ→ℝ)(q:Fin 4→ℝ):ℝ:=f (q 3) (zfield black (xy q) (q 3))
def path(y:ℝ)(k:Fin 4)(t:ℝ):Fin 4→ℝ:=Function.update (point y) k (point y k+t)

theorem sphere_axis_jets {y:ℝ}(hy:0<y)(f:ℝ→ℝ→ℝ)(hf:∀u,0<u→f u 0=u)(k:Fin 4):
    HasDerivAt (fun t=>warp f (path y k t)) (if k=3 then 1 else 0) 0:=by
  fin_cases k
  · change HasDerivAt (fun t=>warp f (path y 0 t)) 0 0
    have e:(fun t=>warp f (path y 0 t))=fun _=>y:=by
      funext t
      simpa [warp,path,xy,point,Function.update_of_ne,show (⟨0,0⟩:ℂ)=0 from rfl,center_z hy] using hf y hy
    rw [e];exact hasDerivAt_const _ _
  · change HasDerivAt (fun t=>warp f (path y 1 t)) 0 0
    have e:(fun t=>warp f (path y 1 t))=fun _=>y:=by
      funext t
      simpa [warp,path,xy,point,Function.update_of_ne,axis_horizontal _ hy] using hf y hy
    rw [e];exact hasDerivAt_const _ _
  · change HasDerivAt (fun t=>warp f (path y 2 t)) 0 0
    have e:(fun t=>warp f (path y 2 t))=fun _=>y:=by
      funext t
      simpa [warp,path,xy,point,Function.update_of_ne,axis_vertical _ hy] using hf y hy
    rw [e];exact hasDerivAt_const _ _
  · change HasDerivAt (fun t=>warp f (path y 3 t)) 1 0
    apply ((hasDerivAt_id' (0:ℝ)).const_add y).congr_of_eventuallyEq
    have C:ContinuousAt (fun t:ℝ=>y+t) 0:=by fun_prop
    filter_upwards [continuousAt_const.eventually_lt C (by simpa using hy)] with t T
    simpa [warp,path,xy,point,Function.update_of_ne,show (⟨0,0⟩:ℂ)=0 from rfl,center_z T] using hf (y+t) T

theorem z_axis_jets {y:ℝ}(hy:0<y)(k:Fin 4):
    HasDerivAt (fun t=>zfield black (xy (path y k t)) (path y k t 3)) 0 0:=by
  fin_cases k
  · change HasDerivAt (fun t=>zfield black (xy (path y 0 t)) (path y 0 t 3)) 0 0
    have e:(fun t=>zfield black (xy (path y 0 t)) (path y 0 t 3))=fun _=>0:=by
      funext t;simp [path,xy,point,Function.update_of_ne,show (⟨0,0⟩:ℂ)=0 from rfl,center_z hy]
    rw [e];exact hasDerivAt_const _ _
  · change HasDerivAt (fun t=>zfield black (xy (path y 1 t)) (path y 1 t 3)) 0 0
    have e:(fun t=>zfield black (xy (path y 1 t)) (path y 1 t 3))=fun _=>0:=by
      funext t;simp [path,xy,point,Function.update_of_ne,axis_horizontal _ hy]
    rw [e];exact hasDerivAt_const _ _
  · change HasDerivAt (fun t=>zfield black (xy (path y 2 t)) (path y 2 t 3)) 0 0
    have e:(fun t=>zfield black (xy (path y 2 t)) (path y 2 t 3))=fun _=>0:=by
      funext t;simp [path,xy,point,Function.update_of_ne,axis_vertical _ hy]
    rw [e];exact hasDerivAt_const _ _
  · apply (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    have C:ContinuousAt (fun t:ℝ=>y+t) 0:=by fun_prop
    filter_upwards [continuousAt_const.eventually_lt C (by simpa using hy)] with t T
    simp [path,xy,point,Function.update_of_ne,show (⟨0,0⟩:ℂ)=0 from rfl,center_z T]

#print axioms center_connection
#print axioms center_warps
#print axioms sphere_axis_jets
#print axioms z_axis_jets
end AdS5CFT4.Moduli.LLM.Crossing
