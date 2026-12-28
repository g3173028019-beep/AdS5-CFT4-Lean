import AdS5CFT4.Moduli.CoulombThresholdFiniteProbes
/-! Actual six-dimensional probe-space second difference of the
physical inclusive quartic weight. A transverse projector has rank 5;
the Euclidean Laplacian of (uᵀ P u)^2 is 28 uᵀ P u. The exact
centered second-difference identity is valid before taking the limit. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombThreshold
open StaticForce Real Filter Set Finset
open scoped Topology BigOperators
def shifted(u:RealSix)(i:Fin 6)(t:ℝ):RealSix:=fun j=>u j+t*basisProbe i j
lemma shift_dot(v u:RealSix)(i:Fin 6)(t:ℝ):
 dot v (shifted u i t)=dot v u+t*v i:=by
 unfold dot shifted
 simp only [mul_add,sum_add_distrib]
 congr 1
 have E:(∑j:Fin 6,v j*(t*basisProbe i j))= t*dot v (basisProbe i):=by
  unfold dot
  rw [mul_sum]
  apply sum_congr rfl;intro j _;ring
 rw [E,probe_dot]
lemma shift_mass(u:RealSix)(i:Fin 6)(t:ℝ):
 massSq (shifted u i t)=massSq u+2*t*u i+t^2:=by
 unfold massSq shifted
 have E(j:Fin 6):(u j+t*basisProbe i j)^2=u j^2+
   (if i=j then 2*t*u j+t^2 else 0):=by
  by_cases h:i=j <;>simp [basisProbe,h] <;>ring
 simp_rw [E,sum_add_distrib]
 simp <;>ring
def axisSecond(d u:RealSix)(i:Fin 6)(t:ℝ):ℝ:=
 (transverseWeight d (shifted u i t)-2*transverseWeight d u+
   transverseWeight d (shifted u i (-t)))/t^2
def axisDiag(d:RealSix)(i:Fin 6):ℝ:=1-(unitD d i)^2
theorem shift_projected_square{d:RealSix}(hd:d≠0)(u:RealSix)(i:Fin 6)(t:ℝ):
 massSq (orthPart d (shifted u i t))=
    massSq (orthPart d u)+2*t*orthPart d u i+t^2*axisDiag d i:=by
 rw [orthPart_sq hd,orthPart_sq hd,shift_mass,shift_dot]
 unfold orthPart axisDiag
 ring
theorem actual_axis_second_exact{d:RealSix}(hd:d≠0)(u:RealSix)(i:Fin 6){t:ℝ}(tn:t≠0):
 axisSecond d u i t=4*massSq (orthPart d u)*axisDiag d i+
  8*(orthPart d u i)^2+2*(axisDiag d i)^2*t^2:=by
 unfold axisSecond transverseWeight
 simp_rw [shift_projected_square hd]
 field_simp [tn]
 ring
def axisSecondValue(d u:RealSix)(i:Fin 6):ℝ:=
 4*massSq (orthPart d u)*axisDiag d i+8*(orthPart d u i)^2
theorem actual_axis_second_limit{d:RealSix}(hd:d≠0)(u:RealSix)(i:Fin 6):
 Tendsto (axisSecond d u i) (𝓝[>]0) (𝓝 (axisSecondValue d u i)):=by
 have H:ContinuousAt (fun t:ℝ=>axisSecondValue d u i+2*(axisDiag d i)^2*t^2) 0:=by fun_prop
 have E:Tendsto (fun t:ℝ=>axisSecondValue d u i+2*(axisDiag d i)^2*t^2) (𝓝[>]0) (𝓝 (axisSecondValue d u i)):=by
  simpa using H.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
 apply E.congr'
 filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
 exact (actual_axis_second_exact hd u i (show 0<t from ht).ne').symm
theorem actual_polar_laplacian{d:RealSix}(hd:d≠0)(u:RealSix):
 (∑i:Fin 6,axisSecondValue d u i)=28*massSq (orthPart d u):=by
 unfold axisSecondValue axisDiag
 simp only [sum_add_distrib,←mul_sum]
 have E:(∑i:Fin 6,unitD d i^2)=1:=by rw [←massSq,←dot_self_mass,unitD_sq hd]
 have F:(∑i:Fin 6,(1-unitD d i^2))=5:=by
  rw [sum_sub_distrib,E]
  norm_num
 rw [F]
 change 4*massSq (orthPart d u)*5+8*massSq (orthPart d u)=_
 ring
#print axioms actual_axis_second_exact
#print axioms actual_axis_second_limit
#print axioms actual_polar_laplacian
end AdS5CFT4.Moduli.CoulombThreshold
