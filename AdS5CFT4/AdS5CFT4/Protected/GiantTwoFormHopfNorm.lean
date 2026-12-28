import AdS5CFT4.Protected.GiantTwoFormBulkBinding
import AdS5CFT4.Protected.IIBMixedVectorMeasure
/-! Absolute norm of the selected combined Hopf one-form on S⁵.
The two plane supports are disjoint in the actual Euclidean tangent
metric. The second norm is independently measured using a null
polarization and the genuine round angular measure. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantTwoForm
open AdS5CFT4.Protected.KK.InternalTwo
open AdS5CFT4.Protected.KK.ThreeForm.MixedOne
open Finset Real Complex MeasureTheory
open scoped Classical ComplexConjugate BigOperators

def p34:RoundFive.Six:=![0,0,0,1,I,0]
def q34:RoundFive.Six:=![0,0,0,1,-I,0]
def plane34(s:RoundFive.S):ℝ:=(sphereCart s 3)^2+(sphereCart s 4)^2
lemma p34_null:RoundFive.scalar p34 p34=0:=by norm_num [p34,RoundFive.scalar,Fin.sum_univ_succ,I_sq]
lemma q34_null:RoundFive.scalar q34 q34=0:=by norm_num [q34,RoundFive.scalar,Fin.sum_univ_succ,I_sq]
lemma p34q34:RoundFive.scalar p34 q34=2:=by norm_num [p34,q34,RoundFive.scalar,Fin.sum_univ_succ,I_sq]

lemma p34_read(s:RoundFive.S):RoundFive.harmonic p34 s=(sphereCart s 3:ℂ)+I*sphereCart s 4:=by
 unfold RoundFive.harmonic RoundFive.scalar RoundFive.real6 p34 sphereCart
 norm_num [Fin.sum_univ_succ,RoundFive.real6]

lemma q34_bar(s:RoundFive.S):RoundFive.harmonic q34 s=conj (RoundFive.harmonic p34 s):=by
 unfold RoundFive.harmonic RoundFive.scalar RoundFive.real6 p34 q34
 simp [Fin.sum_univ_succ]

lemma p34_norm(s:RoundFive.S):normSq (RoundFive.harmonic p34 s)=plane34 s:=by
 rw [p34_read]
 unfold plane34
 simp [normSq_apply]
 ring

theorem plane34_measured:(∫s:RoundFive.S,plane34 s ∂RoundFive.angular)=π^3/3:=by
 have E:=RoundFive.two_null p34 q34 p34_null q34_null 1
 have C (z:ℂ):z*conj z=(normSq z:ℂ):=by rw [mul_comm,←normSq_eq_conj_mul_self]
 simp_rw [q34_bar,p34q34,pow_one,C,p34_norm] at E
 rw [integral_complex_ofReal] at E
 norm_num [RoundFive.sphereTwo] at E
 apply Complex.ofReal_injective
 push_cast at E ⊢
 linear_combination E

lemma cart_cont(i:Axis):Continuous (fun s:RoundFive.S=>sphereCart s i):=by
 fin_cases i <;>unfold sphereCart RoundFive.real6 <;>fun_prop

lemma plane_integrable(i j:Axis):
 Integrable (fun s:RoundFive.S=>(sphereCart s i)^2+(sphereCart s j)^2) RoundFive.angular:=by
 letI:CompactSpace RoundFive.S:=isCompact_iff_compactSpace.mp (isCompact_sphere (0:RoundFive.T) 1)
 exact ((cart_cont i).pow 2 |>.add ((cart_cont j).pow 2)).integrable_of_hasCompactSupport
   (HasCompactSupport.of_compactSpace _)

def hopfMeasure:ℝ:=∫s:RoundFive.S,∑i:Axis,normSq (bulkHopf (sphereCart s) i) ∂RoundFive.angular

theorem point_hopf_norm(x:Chart6):
 (∑i:Axis,normSq (bulkHopf x i))=(x 1)^2+(x 2)^2+(x 3)^2+(x 4)^2:=by
 unfold bulkHopf secondK Kambient
 norm_num [Fin.sum_univ_succ,normSq_ofReal]
 ring

theorem actual_hopf_measure:hopfMeasure=2*π^3/3:=by
 unfold hopfMeasure
 have E(s:RoundFive.S):(∑i:Axis,normSq (bulkHopf (sphereCart s) i))=
   Kunit s+plane34 s:=by
   rw [point_hopf_norm,Kunit,K_point_norm]
   unfold plane34;ring
 simp_rw [E]
 have H:Integrable Kunit RoundFive.angular:=by
   have eq:Kunit=(fun s:RoundFive.S=>(sphereCart s 1)^2+(sphereCart s 2)^2):=funext (fun s=>K_point_norm (sphereCart s))
   rw [eq]
   exact plane_integrable 1 2
 have H2:Integrable plane34 RoundFive.angular:=plane_integrable 3 4
 rw [integral_add H H2]
 change Kmeasure+_ = _
 rw [K_measured,plane34_measured]
 ring

def hopfKinetic(L G10:ℝ):ℝ:=L^7*hopfMeasure/(32*π*G10)
theorem actual_bulk_norm{L G10 G5:ℝ}(hL:0<L)(h10:0<G10)(h5:0<G5)
 (eh:AdS5CFT4.Moduli.EHZeroModeMatches L G10 G5):
 hopfKinetic L G10=L^2/(48*π*G5):=by
 have E:hopfKinetic L G10=2*mixedKinetic L G10:=by
   unfold hopfKinetic mixedKinetic oneRadiusNorm
   rw [actual_hopf_measure,K_measured]
   ring
 rw [E,measured_proca_coefficient hL h10 h5 eh]
 ring

#print axioms actual_hopf_measure
#print axioms actual_bulk_norm
end AdS5CFT4.Protected.GiantTwoForm
