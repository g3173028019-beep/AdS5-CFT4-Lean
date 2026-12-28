import AdS5CFT4.Protected.ChargeThreeVectorBoundary
import AdS5CFT4.Protected.VectorCurrentWard
import AdS5CFT4.Protected.KKSourceLegs

/-! The true boundary flux previously derived from A33 is tested on
its actual linking sphere around one scalar insertion. With weight-three
physical source normalization it measures precisely the independent
weight-three scalar response, not an assumed current Ward coefficient. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.VectorExchange.Three
open Real MeasureTheory Set Filter Metric
open AdS5CFT4.Protected.ChiralKK (source response leg_response)
open scoped Topology

def boundary33(x a b:E4)(j:Fin 4):ℝ:=Bdry3 x a b j/(2*dist a b^2)
def normal33(a b:E4)(r:ℝ)(o:Sphere):ℝ:=r^3*∑i:Fin 4,(o:E4) i*boundary33 (a+r • (o:E4)) a b i
lemma actual_normal(a b:E4)(r:ℝ)(o:Sphere):
 normal33 a b r o=normal a b r o/(2*dist a b^2):=by
 unfold normal33 normal boundary33
 change r^3*(∑i:Fin 4,(o:E4) i*(Bdry3 (a+r • (o:E4)) a b i/(2*dist a b^2)))=r^3*(∑i:Fin 4,(o:E4) i*Bdry3 (a+r • (o:E4)) a b i)/(2*dist a b^2)
 simp_rw [←mul_div_assoc,←Finset.sum_div];ring

theorem true_linking_Ward33{a b:E4}(d:a≠b):
 Tendsto (fun r:ℝ=>(source 3)^2*(∫o:Sphere,normal33 a b r o ∂Ω)) (𝓝[>]0)
 (𝓝 (-response 3/dist a b^6)) :=by
 let c:ℝ:=(source 3)^2/(2*dist a b^2*BF.normC^2)
 have H:=(linking_Ward d).const_mul c
 have E:c*(-BF.normC/dist a b^4)= -response 3/dist a b^6:=by
  unfold c;rw [leg_response (by omega:2≤3)]
  norm_num [BF.normC]
  field_simp [pi_ne_zero,(dist_pos.mpr d).ne'] <;>ring
 rw [E] at H
 apply H.congr
 intro r;unfold c
 simp_rw [actual_normal,integral_div]
 field_simp [(dist_pos.mpr d).ne',show BF.normC≠0 by unfold BF.normC;positivity] <;>ring

#print axioms true_linking_Ward33
end AdS5CFT4.Protected.Witten.VectorExchange.Three
