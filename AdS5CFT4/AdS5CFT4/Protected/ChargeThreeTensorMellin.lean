import AdS5CFT4.Protected.ChargeThreeTensorMellinCoefficients
import AdS5CFT4.Protected.ChargeThreeVectorOPE

/-! True real transform and stress primary of the selected 33 graviton
exchange. The extra conformal response is included before taking the
primary pole; its contribution is regular on S→2 from below. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33Tensor
open Real MeasureTheory Set Filter Mellin Finset
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal
open AdS5CFT4.Protected.Witten.VectorExchange.Mixed.MellinRead (C0)
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33Vector (low1 low2 b2 x y d1 d2)
open AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33BF (base1 base_rise first_slot fourStrip)
open scoped Topology

def fullProfile(n:ℕ)(q:Pair33BF.Strip)(U V:ℝ):ℝ:=shape1 n (base1 q).w U V+shape2 n (b2 q).w U V

theorem actual_transform(n:ℕ)(q:Pair33BF.Strip)(hp:q.p=Pair33Vector.p n):
 Integrable (Mixed.weighted (base1 q) (fullProfile n q)) pairs ∧
 (∫uv,Mixed.weighted (base1 q) (fullProfile n q) uv ∂pairs)=gammaSix (rise (b2 q) .ab)*(firstRel q+secondRel q):=by
 have L1:=(firstTerms n).transform_sum (base1 q)
 have L2:=(secondTerms n).transform_sum (b2 q)
 have L3:Integrable (Mixed.weighted (b2 q) (fun U V=>noMark n*amplitudeScale (b2 q).w*profile (b2 q).w U V)) pairs:=by
  apply ((Mixed.weighted_profile_L1 (b2 q)).const_mul (noMark n*amplitudeScale (b2 q).w)).congr
  exact Eventually.of_forall (fun uv=>by unfold Mixed.weighted;ring)
 have L3I:(∫uv,Mixed.weighted (b2 q) (fun U V=>noMark n*amplitudeScale (b2 q).w*profile (b2 q).w U V) uv ∂pairs)=gammaSix (rise (b2 q) .ab)*(noMark n*mellinConstant (b2 q).w/d2 q):=by
  have E(uv:Pair):Mixed.weighted (b2 q) (fun U V=>noMark n*amplitudeScale (b2 q).w*profile (b2 q).w U V) uv=(noMark n*amplitudeScale (b2 q).w)*Mixed.weighted (b2 q) (profile (b2 q).w) uv:=by unfold Mixed.weighted;ring
  simp_rw [E];rw [integral_const_mul,actual_gamma_raised,(Pair33Vector.b2_slots q).1]
  change (noMark n*amplitudeScale (b2 q).w)*transform (b2 q)=_
  rw [mul_assoc,actual_unequal_mellin_coefficient]
  field_simp [show d2 q≠0 by unfold d2;linarith [q.hs]] <;>ring
 have E(uv:Pair):Mixed.weighted (base1 q) (fullProfile n q) uv=
  Mixed.weighted (base1 q) ((firstTerms n).shapes (base1 q).w) uv+
  (Mixed.weighted (b2 q) ((secondTerms n).shapes (b2 q).w) uv+
   Mixed.weighted (b2 q) (fun U V=>noMark n*amplitudeScale (b2 q).w*profile (b2 q).w U V) uv):=by
  unfold Mixed.weighted fullProfile shape1 shape2
  have H:(base1 q).s=(b2 q).s:=rfl
  have J:(base1 q).t=(b2 q).t:=rfl
  rw [H,J];ring
 refine ⟨(L1.1.add (L2.1.add L3)).congr (Eventually.of_forall fun uv=>(E uv).symm),?_⟩
 have I23:Integrable (fun uv:Pair=>Mixed.weighted (b2 q) ((secondTerms n).shapes (b2 q).w) uv+Mixed.weighted (b2 q) (fun U V=>noMark n*amplitudeScale (b2 q).w*profile (b2 q).w U V) uv) pairs:=L2.1.add L3
 simp_rw [E];rw [integral_add L1.1 I23,integral_add L2.1 L3,L1.2,L2.2,L3I,first_read n q hp,base_rise,←show b2 q=Pair33Four.base (fourStrip q) from rfl,actual_gamma_raised (b2 q) .ab,(Pair33Vector.b2_slots q).1]
 rw [show gammaSix (b2 q)*(firstRel q*d2 q)+(gammaSix (b2 q)*d2 q*(secondTerms n).relative (b2 q)+gammaSix (b2 q)*d2 q*(noMark n*mellinConstant (b2 q).w/d2 q))=
  gammaSix (b2 q)*d2 q*(firstRel q+((secondTerms n).relative (b2 q)+noMark n*mellinConstant (b2 q).w/d2 q)) by ring,second_read n q hp]

def dd1(S:ℝ):ℝ:=(2-S)/2
def dd2(S:ℝ):ℝ:=(4-S)/2
def yy(S x:ℝ):ℝ:=S/2-x
def ee(p S:ℝ):ℝ:=(2*p-S)/2

def bareFirst(p S x:ℝ):ℝ:=2*p*C0 p*((x^2-x*yy S x+yy S x^2)/(dd1 S*dd2 S)-1)
def bareSecond(p S x:ℝ):ℝ:=C0 p/(5*dd2 S)*
 (p*(p+1)*(3*x^2-4*x*yy S x+3*yy S x^2-3*dd2 S*ee p S)+3*p^2*(p-2)*dd2 S+6*p*ee p S-8*p^2+20*p)
def bare(p S x:ℝ):ℝ:=bareFirst p S x+bareSecond p S x
lemma true_bare(q:Pair33BF.Strip):firstRel q+secondRel q=bare q.p q.S (x q):=by
 have Y:y q=yy q.S (x q):=by unfold y yy x;linarith [q.sum]
 rw [firstRel,secondRel,Y];rfl

theorem primary_residue(p z:ℝ):Tendsto (fun S:ℝ=>(2-S)*bare p S z) (𝓝[<]2)
 (𝓝 (4*p*C0 p*(1-3*z+3*z^2))) :=by
 let f:=fun S:ℝ=>2*p*C0 p*(2*(z^2-z*yy S z+yy S z^2)/dd2 S-(2-S))+(2-S)*bareSecond p S z
 have H:ContinuousAt f 2:=by unfold f bareSecond dd2 yy ee;fun_prop (disch:=norm_num)
 have V:f 2=4*p*C0 p*(1-3*z+3*z^2):=by unfold f dd2 yy;norm_num <;>ring
 rw [←V];apply (H.tendsto.mono_left nhdsWithin_le_nhds).congr'
 filter_upwards [self_mem_nhdsWithin] with S hS
 change S<2 at hS;unfold f bare bareFirst dd1 dd2
 field_simp [show 2-S≠0 by linarith,show 4-S≠0 by linarith] <;>ring

/-- Absolute graviton normalization from the independent five-dimensional
Einstein kinetic coefficient, with the same convention as the prior 22pp
stress exchange. `z` is the Mellin ac slot, not a radial coordinate. -/
def tensorFactor(L G:ℝ)(n:ℕ):ℝ:=(1/2:ℝ)*(8*π*G/L^3)*Pair33Vector.external n
def physicalAmplitude(L G:ℝ)(n:ℕ)(S z:ℝ):ℝ:=tensorFactor L G n*bare ((n:ℝ)+3) S z

theorem physical_primary(L G CT:ℝ)(n:ℕ)(z:ℝ)(h:16*π*G/L^3=80/(π^2*CT)):
 Tendsto (fun S:ℝ=>(2-S)*physicalAmplitude L G n S z) (𝓝[<]2)
 (𝓝 (20*((n:ℝ)+3)*((n:ℝ)+2)/(π^4*Gamma ((n:ℝ)+3)*CT)*(1-3*z+3*z^2))) :=by
 have H:=(primary_residue ((n:ℝ)+3) z).const_mul (tensorFactor L G n)
 have F:tensorFactor L G n=10*((n:ℝ)+2)/(π^6*CT):=by
  unfold tensorFactor;rw [Pair33Vector.external_read]
  calc _=(16*π*G/L^3)*(((n:ℝ)+2)/(8*π^4)):=by ring
       _=_:=by rw [h];simp only [div_eq_mul_inv,mul_inv_rev,inv_pow];ring
 have E:tensorFactor L G n*(4*((n:ℝ)+3)*C0 ((n:ℝ)+3)*(1-3*z+3*z^2))=20*((n:ℝ)+3)*((n:ℝ)+2)/(π^4*Gamma ((n:ℝ)+3)*CT)*(1-3*z+3*z^2):=by
  rw [F];unfold C0;simp only [div_eq_mul_inv,mul_inv_rev,inv_pow];field_simp [pi_ne_zero];ring
 rw [E] at H;apply H.congr;intro S;unfold physicalAmplitude;ring

#print axioms actual_transform
#print axioms primary_residue
#print axioms physical_primary
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33Tensor
