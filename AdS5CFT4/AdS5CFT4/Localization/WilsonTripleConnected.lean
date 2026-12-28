import AdS5CFT4.Localization.WilsonTripleCycle
/-! The literal original three-circle connected cumulant at finite
rank ≥3, for arbitrary signed real sources. Subtract the actual
one/two-circle expectation products, not a formal planar expansion.
The surviving three-cycle is a true occupied-Hermite trace. -/
noncomputable section
open Real MeasureTheory Finset Matrix
namespace AdS5CFT4.Localization.WilsonTriple
open JointHermite JointHermite3 HermiteKernel

theorem triple_det_expanded(N:ℕ)(t u v:ℝ)(p:tripleR):
    c t u v p*tripleKernel N p=
      direct3 N t u v p+2*cycle3 N t u v p-cross12 N t u v p-cross13 N t u v p-cross23 N t u v p:=by
  unfold tripleKernel direct3 cycle3 cross12 cross13 cross23
  rw [Matrix.det_fin_three]
  simp [kernelMatrix,coords]
  rw [kernel_symmetric N p.1.2 p.1.1,kernel_symmetric N p.2 p.1.1,
    kernel_symmetric N p.2 p.1.2]
  ring

theorem actual_third_distinct(n:ℕ)(t u v:ℝ):
    threeRead n t u v=A (n+3) t*A (n+3) u*A (n+3) v+2*cycleRead (n+3) t u v-
      B (n+3) t u*A (n+3) v-B (n+3) t v*A (n+3) u-A (n+3) t*B (n+3) u v:=by
  rw [actual_triple_read]
  have D:Integrable (direct3 (n+3) t u v) tripleMeasure:=by rw [direct_eq];exact slotSum_int _ _ _ _
  have Y:Integrable (cycle3 (n+3) t u v) tripleMeasure:=by rw [cycle_eq];exact slotSum_int _ _ _ _
  have I:Integrable (cross12 (n+3) t u v) tripleMeasure:=by rw [cross12_eq];exact slotSum_int _ _ _ _
  have J:Integrable (cross13 (n+3) t u v) tripleMeasure:=by rw [cross13_eq];exact slotSum_int _ _ _ _
  have K:Integrable (cross23 (n+3) t u v) tripleMeasure:=by rw [cross23_eq];exact slotSum_int _ _ _ _
  simp_rw [triple_det_expanded]
  change (∫p,((direct3 (n+3) t u v+(fun x↦2*cycle3 (n+3) t u v x))-cross12 (n+3) t u v-cross13 (n+3) t u v-cross23 (n+3) t u v) p ∂tripleMeasure)=_
  rw [integral_sub' (((D.add (Y.const_mul 2)).sub I).sub J) K,
    integral_sub' ((D.add (Y.const_mul 2)).sub I) J,
    integral_sub' (D.add (Y.const_mul 2)) I,integral_add' D (Y.const_mul 2),
    integral_const_mul,direct_read,cross12_read,cross13_read,cross23_read,cycleRead]

def connected3(N:ℕ)(t u v:ℝ):ℝ:=
  mixed3 N t u v-mixed2 N t u*mean N v-mixed2 N t v*mean N u-mean N t*mixed2 N u v+
    2*mean N t*mean N u*mean N v

theorem actual_connected(n:ℕ)(t u v:ℝ):
    connected3 (n+3) t u v=A (n+3) (t+u+v)-B (n+3) (t+u) v-
      B (n+3) (t+v) u-B (n+3) t (u+v)+2*cycleRead (n+3) t u v:=by
  unfold connected3
  rw [mixed3_read,actual_third_distinct]
  have H(a b:ℝ):mixed2 (n+3) a b=A (n+3) (a+b)+A (n+3) a*A (n+3) b-B (n+3) a b:=actual_second (n+1) a b
  have M(a:ℝ):mean (n+3) a=A (n+3) a:=actual_mean (n+1) a
  have R(a b:ℝ):twoRead (n+1) a b=A (n+3) a*A (n+3) b-B (n+3) a b:=pair_AB (n+1) a b
  simp_rw [H,M,R]
  ring

theorem actual_zero_source(n:ℕ)(t u:ℝ):
    connected3 (n+3) t u 0=0:=by
  -- The original unnormalized third trace is the rank constant.
  have T(x:cartan (n+3)):rawTrace (n+3) 0 x=(n+3:ℝ):=by simp [rawTrace,e]
  have one:avg (n+3) (fun _↦(n+3:ℝ))=(n+3:ℝ):=by
    unfold avg
    rw [show (fun _:cartan (n+3)↦(n+3:ℝ))=(fun _↦(n+3:ℝ)*(1:ℝ)) from by simp,
      integral_const_mul,MassLinear.measure_one]
    field_simp [(partition_pos _).ne']
  unfold connected3 mixed3 mixed2 mean
  have Tfun:rawTrace (n+3) 0=(fun _↦(n+3:ℝ)):=funext T
  simp_rw [Tfun,one]
  simp_rw [avg,integral_mul_const,←mul_div_assoc]
  ring
#print axioms actual_third_distinct
#print axioms actual_connected
#print axioms actual_zero_source
end AdS5CFT4.Localization.WilsonTriple
