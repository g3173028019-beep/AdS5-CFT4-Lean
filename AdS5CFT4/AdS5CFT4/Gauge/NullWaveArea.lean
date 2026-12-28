import AdS5CFT4.Gauge.NullWaveMetric
import AdS5CFT4.Gauge.NullPlaneNormalVariation
/-! True FG pp-wave pullback for a vacuum null-cut extension.
At G=0 the original induced metric contains a rank-one perturbation
μ z⁴ dF⊗dF. Its actual area, derivative and quadratic dependence
on boundary null-shape amplitude are computed without assigning an
area functional. -/
noncomputable section
namespace AdS5CFT4.Gauge.NullWave
open Real Matrix Filter
open AdS5CFT4.Gauge.NullPlane
abbrev W:=NullPlane.World
def embed (F G:W→ℝ)(q:W):I→ℝ:=![q 0,F q,G q,q 1,q 2]
def tangent (F G:W→ℝ)(q:W)(i:Fin 3)(a:I):ℝ:=
  deriv (fun s=>embed F G (NullPlane.shift q i s) a) 0
def tangentVals (u w:W)(i:Fin 3):I→ℝ:=
  ![if i=0 then 1 else 0,u i,w i,if i=1 then 1 else 0,if i=2 then 1 else 0]
theorem actual_tangent {F G:W→ℝ}{q u w:W}
    (D:∀i,HasDerivAt (fun s=>F (NullPlane.shift q i s)) (u i) 0)
    (E:∀i,HasDerivAt (fun s=>G (NullPlane.shift q i s)) (w i) 0)
    (i:Fin 3)(a:I):tangent F G q i a=tangentVals u w i a:=by
  fin_cases a
  · exact (NullPlane.shift_jet q i 0).deriv
  · exact (D i).deriv
  · exact (E i).deriv
  · exact (NullPlane.shift_jet q i 1).deriv
  · exact (NullPlane.shift_jet q i 2).deriv
def gram (L μ:ℝ)(F G:W→ℝ)(q:W):Matrix (Fin 3) (Fin 3) ℝ:=fun i j=>
  ∑a:I,∑b:I,metric L μ (q 0) a b*tangent F G q i a*tangent F G q j b
def normGram (μ z:ℝ)(u w:W):Matrix (Fin 3) (Fin 3) ℝ:=fun i j=>
  NullPlane.normalized u w i j+μ*z^4*u i*u j
theorem true_pair {L μ z:ℝ}(zp:0<z)(u w:W)(i j:Fin 3):
    (∑a:I,∑b:I,metric L μ z a b*tangentVals u w i a*tangentVals u w j b)=
    L^2/z^2*normGram μ z u w i j:=by
  fin_cases i <;>fin_cases j <;>norm_num [Fin.sum_univ_succ,metric,eta,delta,tangentVals,normGram,NullPlane.normalized] <;>
    field_simp [zp.ne'] <;>ring
theorem true_gram {L μ:ℝ}{F G:W→ℝ}{q u w:W}(zp:0<q 0)
    (D:∀i,HasDerivAt (fun s=>F (NullPlane.shift q i s)) (u i) 0)
    (E:∀i,HasDerivAt (fun s=>G (NullPlane.shift q i s)) (w i) 0):
    gram L μ F G q=(L^2/(q 0)^2) • normGram μ (q 0) u w:=by
  ext i j
  unfold gram
  simp_rw [actual_tangent D E]
  exact true_pair zp u w i j
theorem rank_two (μ z:ℝ)(u w:W):
    (normGram μ z u w).det=
      1-2*dot u w+μ*z^4*dot u u+(dot u w)^2-dot u u*dot w w:=by
  rw [Matrix.det_fin_three]
  norm_num [normGram,NullPlane.normalized,dot]
  ring
def physicalArea (L μ:ℝ)(F G:W→ℝ)(q:W):ℝ:=sqrt ((gram L μ F G q).det)
theorem true_area {L μ:ℝ}{F G:W→ℝ}{q u w:W}(lp:0<L)(zp:0<q 0)
    (D:∀i,HasDerivAt (fun s=>F (NullPlane.shift q i s)) (u i) 0)
    (E:∀i,HasDerivAt (fun s=>G (NullPlane.shift q i s)) (w i) 0):
    physicalArea L μ F G q=L^3/(q 0)^3*sqrt
      (1-2*dot u w+μ*(q 0)^4*dot u u+(dot u w)^2-dot u u*dot w w):=by
  unfold physicalArea
  rw [true_gram zp D E,Matrix.det_smul,rank_two]
  norm_num
  rw [sqrt_mul (by positivity :0≤(L^2/(q 0)^2)^3)]
  have A:(L^2/(q 0)^2)^3=(L^3/(q 0)^3)^2:=by ring
  rw [A,sqrt_sq (by positivity)]
theorem fixed_null_area {L μ:ℝ}{F:W→ℝ}{q u:W}(lp:0<L)(zp:0<q 0)
    (D:∀i,HasDerivAt (fun s=>F (NullPlane.shift q i s)) (u i) 0):
    physicalArea L μ F (fun _=>0) q=
      L^3/(q 0)^3*sqrt (1+μ*(q 0)^4*dot u u):=by
  have Z:∀i:Fin 3,HasDerivAt (fun _:ℝ=>(0:ℝ)) ((0:W) i) 0:=by
    intro i;exact hasDerivAt_const _ _
  rw [true_area lp zp D Z]
  simp [dot]
theorem area_wave_response {L:ℝ}{F:W→ℝ}{q u:W}(lp:0<L)(zp:0<q 0)
    (D:∀i,HasDerivAt (fun s=>F (NullPlane.shift q i s)) (u i) 0):
    HasDerivAt (fun μ=>physicalArea L μ F (fun _=>0) q) (L^3*(q 0)*dot u u/2) 0:=by
  have J:HasDerivAt (fun μ:ℝ=>1+μ*(q 0)^4*dot u u) ((q 0)^4*dot u u) 0:=by
    apply (((hasDerivAt_id' (0:ℝ)).mul_const ((q 0)^4)).mul_const (dot u u) |>.const_add 1).congr_deriv
    simp
  have A:= (J.sqrt (by norm_num)).const_mul (L^3/(q 0)^3)
  have A':HasDerivAt (fun μ:ℝ=>L^3/(q 0)^3*sqrt (1+μ*(q 0)^4*dot u u)) (L^3*(q 0)*dot u u/2) 0:=by
    apply A.congr_deriv
    norm_num
    field_simp [zp.ne'] <;>ring
  exact A'.congr_of_eventuallyEq (Eventually.of_forall (fun μ=>fixed_null_area lp zp D))
#print axioms true_gram
#print axioms area_wave_response
end AdS5CFT4.Gauge.NullWave
