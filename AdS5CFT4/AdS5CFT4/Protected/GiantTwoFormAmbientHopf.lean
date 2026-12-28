import AdS5CFT4.Protected.GiantTwoFormGaugeCompletion
import AdS5CFT4.Protected.IIBMixedVectorAmbient
/-! Actual S⁵ rotation one-form pulled back to the maximal giant
equatorial S³. The sum of two isometry-related degree-one angular
Killing modes is precisely the body-axis Hopf covector. A single
plane rotation alone has nonconstant magnitude on this S³ and
would not produce the closed homogeneous gauge mode. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantTwoForm
open GiantFluct GiantBI AdS4CFT3.OneLoop.Frame
open AdS5CFT4.Protected.KK.InternalTwo
open AdS5CFT4.Protected.KK.ThreeForm.MixedOne (Kambient)
open Finset Quaternion Complex
open scoped Quaternion Classical

def embed(q:H):Chart6:=![0,q.re,q.imI,q.imJ,q.imK,0]
def secondK(x:Chart6)(i:Axis):ℂ:=if i=4 then x 3 else if i=3 then -((x 4:ℝ):ℂ) else 0
def bulkHopf(x:Chart6)(i:Axis):ℂ:=Kambient x i-secondK x i
def ambientPair(x v:Chart6):ℂ:=∑i:Axis,bulkHopf x i*v i

lemma actual_embed_norm(q:H):(∑i:Axis,(embed q i)^2)=Quaternion.normSq q:=by
 norm_num [embed,Quaternion.normSq_def',Fin.sum_univ_succ]
 ring

theorem unit_embed(q:H)(hq:‖q‖=1):(∑i:Axis,(embed q i)^2)=1:=by
 rw [actual_embed_norm,Quaternion.normSq_eq_norm_mul_self,hq,one_mul]

theorem ambient_tangent(x:Chart6):ambientPair x x=0:=by
 unfold ambientPair bulkHopf Kambient secondK
 norm_num [Fin.sum_univ_succ]
 ring

def exchangePlanes:Equiv.Perm Axis:=Equiv.swap 1 3*Equiv.swap 2 4
lemma plane_rotation(x:Chart6)(i:Axis):secondK x i=Kambient (x∘exchangePlanes) (exchangePlanes i):=by
 fin_cases i <;>simp [secondK,Kambient,exchangePlanes,Equiv.Perm.mul_apply,Equiv.swap_apply_def]

theorem actual_Hopf_pullback(q:H)(i:Fin 3)(hq:‖q‖=1):
 ambientPair (embed q) (embed (frame i q))=hopf 1 i q:=by
 have E:Quaternion.normSq q=1:=by rw [Quaternion.normSq_eq_norm_mul_self,hq,one_mul]
 have C:(q.re:ℂ)^2+(q.imI:ℂ)^2+(q.imJ:ℂ)^2+(q.imK:ℂ)^2=1:=by
   have F:=E
   rw [Quaternion.normSq_def'] at F
   exact_mod_cast F
 fin_cases i <;>
  norm_num [ambientPair,bulkHopf,Kambient,secondK,embed,frame,AdS4CFT3.OneLoop.Frame.axis,
   hopf,GiantBI.axis,Fin.sum_univ_succ,Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul]
 all_goals (try linear_combination C)
 all_goals ring

def ambientCurl(v w:Chart6):ℂ:=ambientPair v w-ambientPair w v
lemma explicit_curl(v w:Chart6):ambientCurl v w=
 2*((v 1:ℂ)*w 2-(v 2:ℂ)*w 1-(v 3:ℂ)*w 4+(v 4:ℂ)*w 3):=by
 unfold ambientCurl ambientPair bulkHopf Kambient secondK
 norm_num [Fin.sum_univ_succ]
 ring

theorem actual_Hopf_curl_pullback(q:H)(i j:Fin 3)(hq:‖q‖=1):
 ambientCurl (embed (frame i q)) (embed (frame j q))=hodgeBody (hopf (-2)) i j q:=by
 have E:Quaternion.normSq q=1:=by rw [Quaternion.normSq_eq_norm_mul_self,hq,one_mul]
 have C:(q.re:ℂ)^2+(q.imI:ℂ)^2+(q.imJ:ℂ)^2+(q.imK:ℂ)^2=1:=by
   rw [Quaternion.normSq_def'] at E
   exact_mod_cast E
 rw [explicit_curl]
 fin_cases i <;>fin_cases j <;>
  norm_num [embed,frame,AdS4CFT3.OneLoop.Frame.axis,hodgeBody,hopf,GiantBI.axis,
   Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul]
 all_goals (first | (ring;done) | (linear_combination 2*C;done) | (linear_combination -2*C;done) | linear_combination C)

#print axioms actual_Hopf_pullback
#print axioms actual_Hopf_curl_pullback
end AdS5CFT4.Protected.GiantTwoForm
