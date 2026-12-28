import AdS5CFT4.Protected.ChargeThreeVectorMellin
import AdS5CFT4.Protected.MixedEqualPairRAngular

/-! The actual SO(6) generator acting on the finite-degree scalar
polarization, fifteen-plane gluing, and ten-dimensional massless
metric/F5 source normalization are independent of the new 33 Green
response. This lemma joins them and reads the actual normalized pole.
The remaining massive KK vector, tensor, contact diagrams and loops
are not identified by this selected massless channel. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33Vector
open Real Filter Finset Witten RoundFive
open AdS5CFT4.Protected.ChiralKK (source response leg_response positive_source)
open AdS5CFT4.Protected.MixedExchange.EqualPairR (vertex form antisym_pair)
open AdS5CFT4.Protected.KK.RVector (inverseCoupling)
open AdS5CFT4.Protected.Witten.VectorExchange.Mixed.MellinRead (C0)
open scoped Topology

def rTensor(n:ℕ)(a b c e:Six):ℂ:=∑i:Fin 6,∑j:Fin 6,if i<j then vertex 3 i j a b*vertex (n+3) i j c e else 0

def tensorShape(n:ℕ)(a b c e:Six):ℂ:=scalar a b^2*scalar c e^(n+2)*(scalar a c*scalar b e-scalar a e*scalar b c)

theorem actual_tensor(n:ℕ)(a b c e:Six):rTensor n a b c e=3*((n:ℂ)+3)*tensorShape n a b c e:=by
 unfold rTensor tensorShape
 have E(i j:Fin 6):(if i<j then vertex 3 i j a b*vertex (n+3) i j c e else 0)=
  (3*((n:ℂ)+3)*scalar a b^2*scalar c e^(n+2))*(if i<j then form i j a b*form i j c e else 0):=by
   by_cases h:i<j
   · simp [h,vertex,show n+3-1=n+2 by omega];push_cast;ring
   · simp [h]
 simp_rw [E,←Finset.mul_sum];rw [antisym_pair];ring

def external(n:ℕ):ℝ:=(source 3)^2*(source (n+3))^2/(response 3*response (n+3))
lemma external_read(n:ℕ):external n=((n:ℝ)+2)/(2*π^4):=by
 unfold external;rw [leg_response (by omega:2≤3),leg_response (by omega:2≤n+3)]
 push_cast;norm_num
 have H:0<(n:ℝ)+2:=by positivity
 field_simp [pi_ne_zero,H.ne',(positive_source (by omega:2≤3)).ne',(positive_source (by omega:2≤n+3)).ne'] <;>ring

def physicalFactor(L G:ℝ)(n:ℕ)(a b c e:Six):ℂ:=((external n/inverseCoupling L G:ℝ):ℂ)*rTensor n a b c e

theorem factor_read(L G:ℝ){N:ℕ}(hN:0<N)(n:ℕ)
 (H:inverseCoupling L G=(N:ℝ)^2/(8*π^2))(a b c e:Six):
 physicalFactor L G n a b c e=(((12*((n:ℝ)+2)*((n:ℝ)+3)/(π^2*(N:ℝ)^2)):ℝ):ℂ)*tensorShape n a b c e:=by
 unfold physicalFactor;rw [external_read,H,actual_tensor]
 push_cast
 have Q:(N:ℂ)≠0:=Nat.cast_ne_zero.mpr hN.ne'
 have P:(π:ℂ)≠0:=by exact_mod_cast pi_ne_zero
 field_simp [P,Q] <;>ring

def physicalAmplitude(L G:ℝ)(n:ℕ)(a b c e:Six)(S T:ℝ):ℂ:=physicalFactor L G n a b c e*(alongT ((n:ℝ)+3) S T:ℂ)

theorem physical_primary(L G:ℝ){N:ℕ}(hN:0<N)(n:ℕ)(H:inverseCoupling L G=(N:ℝ)^2/(8*π^2))(a b c e:Six)(T:ℝ):
 Tendsto (fun S:ℝ=>((2-S:ℝ):ℂ)*physicalAmplitude L G n a b c e S T) (𝓝[<]2)
 (𝓝 ((((6*((n:ℝ)+2)*((n:ℝ)+3)*(T-(n:ℝ)-5))/(Gamma ((n:ℝ)+3)*(N:ℝ)^2):ℝ):ℂ)*tensorShape n a b c e)):=by
 let B:=physicalFactor L G n a b c e
 have K:=Complex.continuous_ofReal.continuousAt.tendsto.comp (actual_primary_residue ((n:ℝ)+3) T)
 have F:=K.const_mul B
 have E:B*((C0 ((n:ℝ)+3)*(T-((n:ℝ)+3)-2):ℝ):ℂ)=
  (((6*((n:ℝ)+2)*((n:ℝ)+3)*(T-(n:ℝ)-5))/(Gamma ((n:ℝ)+3)*(N:ℝ)^2):ℝ):ℂ)*tensorShape n a b c e:=by
  unfold B;rw [factor_read L G hN n H];unfold C0;push_cast
  have P:(π:ℂ)≠0:=by exact_mod_cast pi_ne_zero
  have Q:(N:ℂ)≠0:=Nat.cast_ne_zero.mpr hN.ne'
  field_simp [P,Q] <;>ring
 rw [E] at F
 apply F.congr
 intro S;unfold physicalAmplitude B;simp only [Function.comp_apply];push_cast;ring

#print axioms actual_tensor
#print axioms factor_read
#print axioms physical_primary
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33Vector
