import AdS5CFT4.Gauge.RCurrentJJJActualModes
/-! Actual non-Abelian Yang–Mills local cubic Fourier coefficient for
one longitudinal and two transverse R-current sources. All 5d
curvature slots are retained in the original trace-squared action.
The pure gauge leg has no radial field, so the explicit two-form
cross products select all spatial slots. No scalar model vertex or
three-current conformal structure is substituted. -/
noncomputable section
namespace AdS5CFT4.Gauge.RCurrentJJJ
open Matrix
open scoped BigOperators

theorem spatial_reduce(k:Ix→Ix→ℂ)(L:∀i,k 0 i=0)(R:∀i,k i 0=0):
    (∑i:Ix,∑j:Ix,k i j)=∑i:Fin 4,∑j:Fin 4,k i.succ j.succ:=by
  rw [Fin.sum_univ_succ]
  simp only [L,Finset.sum_const_zero,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fin.sum_univ_succ,R,zero_add]

theorem actual_matrix_spatial_pair (p e r f:Vec)(v vd w:ℝ)(X Z Y:MatC):
    (∑i:Ix,∑j:Ix,(linearCurl (transPart p e v vd X) i j*
      cross (gaugeAmp r Z) (transAmp f w Y) i j).trace)=
      -((v*w*curlPair p e r f:ℝ):ℂ)*(X*bracket Z Y).trace:=by
  rw [spatial_reduce (fun i j=>(linearCurl (transPart p e v vd X) i j*
      cross (gaugeAmp r Z) (transAmp f w Y) i j).trace)
      (fun i=>by rw [cross_radial_left,mul_zero,Matrix.trace_zero])
      (fun i=>by rw [cross_radial_right,mul_zero,Matrix.trace_zero])]
  have E(i j:Fin 4):
      (linearCurl (transPart p e v vd X) i.succ j.succ*
      cross (gaugeAmp r Z) (transAmp f w Y) i.succ j.succ).trace=
      (-((v*w:ℝ):ℂ)*(X*bracket Z Y).trace)*
      ((wedge p e i j*wedge r f i j:ℝ):ℂ):=by
    rw [actual_spatial_linearCurl,actual_spatial_cross,scaled_trace_pair]
    push_cast
    calc
      _=(Complex.I*Complex.I)*((v:ℂ)*(w:ℂ)*(X*bracket Z Y).trace*
          (wedge p e i j:ℂ)*(wedge r f i j:ℂ)):=by ring
      _=_:=by rw [Complex.I_mul_I];ring
  simp_rw [E]
  have H:(∑i:Fin 4,∑j:Fin 4,((wedge p e i j*wedge r f i j:ℝ):ℂ))=
      (curlPair p e r f:ℂ):=by simp [curlPair]
  simp_rw [←Finset.mul_sum]
  rw [H]
  push_cast
  ring

def summedCubic(p e q f:Vec)(v vd w wd:ℝ)(Z X Y:MatC):ℂ:=
  ∑i:Ix,∑j:Ix,mixedEight (fun s t u=>euclideanYM
    (curvature (combine (gaugeAmp (incoming p q) Z) (transAmp e v X) (transAmp f w Y) s t u)
      (combinePart (gaugePart (incoming p q) Z) (transPart p e v vd X) (transPart q f w wd Y) s t u) i j))

private theorem sum_pairNeg(A B:Ix→Ix→ℂ):
    (∑i:Ix,∑j:Ix,-(A i j+B i j)/4)= -((∑i:Ix,∑j:Ix,A i j)+(∑i:Ix,∑j:Ix,B i j))/4:=by
  calc
    _=(-1/4:ℂ)*(∑i:Ix,∑j:Ix,(A i j+B i j)):=by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _=_:=by simp only [Finset.sum_add_distrib];ring

theorem actual_summed_cubic(p e q f:Vec)(v vd w wd:ℝ)(Z X Y:MatC):
    summedCubic p e q f v vd w wd Z X Y=
      -((∑i:Ix,∑j:Ix,(linearCurl (transPart p e v vd X) i j*
        cross (gaugeAmp (incoming p q) Z) (transAmp f w Y) i j).trace)
        +(∑i:Ix,∑j:Ix,(linearCurl (transPart q f w wd Y) i j*
        cross (gaugeAmp (incoming p q) Z) (transAmp e v X) i j).trace))/4:=by
  unfold summedCubic
  simp_rw [actual_Fourier_cubic]
  exact sum_pairNeg _ _

/-- Momentum conservation and transversality reduce the full actual
local longitudinal vertex to the difference of the two squared
boundary momenta, multiplied by the common pair of profiles and the
physical Lie-algebra structure factor. -/
theorem actual_longitudinal_vertex(p e q f:Vec)(v vd w wd:ℝ)(Z X Y:MatC)
    (hp:dot p e=0)(hq:dot q f=0):
    summedCubic p e q f v vd w wd Z X Y=
      colorFactor X Y Z*((dot q q-dot p p)*dot e f*v*w:ℝ):=by
  rw [actual_summed_cubic,actual_matrix_spatial_pair,actual_matrix_spatial_pair,
    structure_trace_left,structure_trace_right]
  calc
    _=colorFactor X Y Z*((v*w*(curlPair p e (incoming p q) f-
      curlPair q f (incoming p q) e)/2:ℝ):ℂ):=by push_cast;ring
    _=_:=by rw [true_longitudinal_kinematics p q e f hp hq];push_cast;ring
#print axioms actual_matrix_spatial_pair
#print axioms actual_longitudinal_vertex
end AdS5CFT4.Gauge.RCurrentJJJ
