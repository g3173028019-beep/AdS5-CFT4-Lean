import AdS5CFT4.Protected.MixedEqualPairSpinMellin
import AdS5CFT4.Protected.MixedBFEqualPairOPE

/-! First physical S=2 residues with the same pair order and absolute
gravitational kinetic factor as the earlier genuine 2222 diagram.
Only real open-strip transforms have been proved. The continuous
canceled-pole residue agrees with the actual full four-leg
transform on this strip, not an assumed meromorphic contour. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair22
open Real Set Filter
open AdS5CFT4.Protected.Witten.VectorExchange.Mixed.MellinRead (C0)
open AdS5CFT4.Protected.ChiralKK
open AdS5CFT4.Protected.Witten.MixedExchange (charge charge_gt)
open scoped Topology

def dd(S:ℝ):ℝ:=(2-S)/2
def yy(S z:ℝ):ℝ:=1-dd S-z
lemma physical_y(q:Strip):y q=yy q.S (x q):=by unfold y yy dd x;linarith [q.sum]
def bareVec(p S z:ℝ):ℝ:=-C0 p*(z-yy S z)/dd S
def bareTen(p S z:ℝ):ℝ:=8*p*C0 p/3*((z^2-z*yy S z+(yy S z)^2)/dd S-(dd S+1))
lemma vector_read(q:Strip):vectorAmplitude q=bareVec q.p q.S (x q):=by rw [vectorAmplitude,physical_y];rfl
lemma tensor_read(q:Strip):tensorAmplitude q=bareTen q.p q.S (x q):=by rw [tensorAmplitude,physical_y];rfl

def vecResidue(p z:ℝ):ℝ:=2*C0 p*(1-2*z)
def tenResidue(p z:ℝ):ℝ:=16*p*C0 p/3*(1-3*z+3*z^2)
theorem true_vector_residue(p z:ℝ):Tendsto (fun S:ℝ=>(2-S)*bareVec p S z) (𝓝[<] 2) (𝓝 (vecResidue p z)):=by
 let f:=fun S:ℝ=>-2*C0 p*(z-yy S z)
 have H:Continuous f:=by unfold f yy dd;fun_prop
 have E:f 2=vecResidue p z:=by unfold f vecResidue yy dd;ring
 rw [←E];apply (H.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
 filter_upwards [self_mem_nhdsWithin] with S hS
 change S<2 at hS;unfold f bareVec dd
 field_simp [show 2-S≠0 by linarith]
theorem true_tensor_residue(p z:ℝ):Tendsto (fun S:ℝ=>(2-S)*bareTen p S z) (𝓝[<] 2) (𝓝 (tenResidue p z)):=by
 let f:=fun S:ℝ=>8*p*C0 p/3*(2*(z^2-z*yy S z+(yy S z)^2)-(2-S)*(dd S+1))
 have H:Continuous f:=by unfold f yy dd;fun_prop
 have E:f 2=tenResidue p z:=by unfold f tenResidue yy dd;ring
 rw [←E];apply (H.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
 filter_upwards [self_mem_nhdsWithin] with S hS
 change S<2 at hS;unfold f bareTen dd
 field_simp [show 2-S≠0 by linarith]

def spinExternal(n:ℕ):ℝ:=(source 2)^2*(source (charge n))^2/(response 2*response (charge n))
lemma spin_external(n:ℕ):spinExternal n=((charge n:ℝ)-1)/(4*π^4):=by
 have hp:2≤charge n:=by unfold charge;omega
 unfold spinExternal
 rw [response_product]
 field_simp [pi_ne_zero,(positive_source hp).ne',(positive_source (by decide:2≤(2:ℕ))).ne',(sub_pos.mpr (charge_gt n)).ne']

def tensorFactor(L G:ℝ)(n:ℕ):ℝ:=(1/2:ℝ)*(8*π*G/L^3)*spinExternal n
def unitTensor(L G:ℝ)(n:ℕ)(S z:ℝ):ℝ:=tensorFactor L G n*bareTen (charge n:ℝ) S z
theorem physical_tensor_factor(L G C:ℝ)(n:ℕ)(h:16*π*G/L^3=80/(π^2*C)):
 tensorFactor L G n=5*((charge n:ℝ)-1)/(π^6*C):=by
 unfold tensorFactor
 rw [spin_external]
 calc _=(16*π*G/L^3)*(((charge n:ℝ)-1)/(16*π^4)):=by ring
      _=_:=by rw [h];simp only [div_eq_mul_inv,mul_inv_rev,inv_pow];ring

/-- The same stress kinetic coefficient as the independently measured
C_T response. The factor of two compared with the gamma-exponent
residue convention is included. -/
theorem physical_tensor_residue(L G C:ℝ)(n:ℕ)(z:ℝ)(h:16*π*G/L^3=80/(π^2*C)):
 Tendsto (fun S:ℝ=>(2-S)*unitTensor L G n S z) (𝓝[<] 2)
 (𝓝 (40*(charge n:ℝ)*((charge n:ℝ)-1)/(3*π^4*Gamma (charge n:ℝ)*C)*(1-3*z+3*z^2))):=by
 have H:=(true_tensor_residue (charge n:ℝ) z).const_mul (tensorFactor L G n)
 have E:tensorFactor L G n*tenResidue (charge n:ℝ) z=
  40*(charge n:ℝ)*((charge n:ℝ)-1)/(3*π^4*Gamma (charge n:ℝ)*C)*(1-3*z+3*z^2):=by
  rw [physical_tensor_factor L G C n h]
  unfold tenResidue C0
  simp only [div_eq_mul_inv,mul_inv_rev,inv_pow]
  field_simp [pi_ne_zero];ring
 rw [E] at H;apply H.congr;intro S;unfold unitTensor;ring
#print axioms true_vector_residue
#print axioms true_tensor_residue
#print axioms physical_tensor_residue
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair22
