import AdS5CFT4.Protected.ChargeThreeFourMellin
import AdS5CFT4.Protected.ChargeFourPairSphere
import AdS5CFT4.Protected.ChiralThreeDictionary

/-! Kinematic source/response normalization of the genuine Δ=4 scalar
exchange, with independent real labeled unit-kinetic couplings g,h.
The normalized all-null LMRS cubic OPE and true S⁵ Fischer sewing fix
its physical residue rather than assuming a Mellin pole table. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33Four
open Real Set Filter AdS5CFT4.Protected.ChiralKK
open AdS5CFT4.Protected.MixedExchange.ChargeFour
open scoped Topology

def pairCharges(n:ℕ):Charges:=⟨n+1,2,2,by omega,by omega,by omega⟩
lemma pair_sites(n:ℕ):sites (pairCharges n)=4*((n:ℝ)+3)^2:=by
 unfold sites pairCharges Charges.k₁ Charges.k₂ Charges.k₃;push_cast;ring

lemma pair_contact(n:ℕ):contactCoefficient (pairCharges n).data=π^2/(12*((n:ℝ)+2)*((n:ℝ)+1)):=by
 rw [contact_in_gamma]
 unfold spaceGamma pairCharges Charges.k₁ Charges.k₂ Charges.k₃ Charges.m
 push_cast;norm_num [Gamma_nat_eq_factorial]
 have G:0<(n:ℝ)+1:=by positivity
 have H:0<(n:ℝ)+2:=by positivity
 have A:=Gamma_add_one G.ne'
 have B:=Gamma_add_one H.ne'
 rw [show (n:ℝ)+1+1=(n:ℝ)+2 by ring] at A
 rw [show (n:ℝ)+2+1=(n:ℝ)+3 by ring] at B
 rw [show (n:ℝ)+1+2=(n:ℝ)+3 by ring,B,A,Gamma_nat_eq_factorial n]
 have K:(n.factorial:ℝ)≠0:=by positivity
 field_simp [G.ne',H.ne',K] <;>ring

def normalizedCubicProduct(g h:ℝ)(n:ℕ):ℝ:=
 g*h*(source 3)^2*(source (n+3))^2*(source 4)^2*contactCoefficient (pairCharges 0).data*contactCoefficient (pairCharges n).data/
 (response 3*response (n+3)*response 4)

def normalizedAmplitude(g h:ℝ)(n:ℕ)(S:ℝ):ℝ:=g*h*(source 3)^2*(source (n+3))^2/(response 3*response (n+3))*bareAmplitude ((n:ℝ)+3) S

lemma actual_cubic_product(g h:ℝ)(n:ℕ):normalizedCubicProduct g h n=g*h/(384*π^2*((n:ℝ)+1)):=by
 unfold normalizedCubicProduct
 rw [pair_contact 0,pair_contact n,leg_response (by norm_num:2≤3),leg_response (show 2≤n+3 by omega),leg_response (by norm_num:2≤4)]
 push_cast;norm_num only [Nat.cast_ofNat,zero_add,show (3:ℝ)-1=2 by norm_num,show (4:ℝ)-1=3 by norm_num,one_mul,mul_one]
 have G:0<(n:ℝ)+1:=by positivity
 have H:0<(n:ℝ)+2:=by positivity
 field_simp [G.ne',H.ne',pi_ne_zero,(positive_source (by norm_num:2≤3)).ne',(positive_source (by omega:2≤n+3)).ne',(positive_source (by norm_num:2≤4)).ne']
 ring

lemma normalized_read(g h:ℝ)(n:ℕ){S:ℝ}(hS:S<4):
 normalizedAmplitude g h n S=g*h*((n:ℝ)+2)/(32*π^2*Gamma ((n:ℝ)+3)*(4-S)):=by
 unfold normalizedAmplitude bareAmplitude
 rw [leg_response (by norm_num:2≤3),leg_response (show 2≤n+3 by omega)]
 push_cast
 have G:0<(n:ℝ)+3:=by positivity
 have H:0<(n:ℝ)+2:=by positivity
 field_simp [pi_ne_zero,(Gamma_pos_of_pos G).ne',H.ne',show 4-S≠0 by linarith,
  (positive_source (by norm_num:2≤3)).ne',(positive_source (by omega:2≤n+3)).ne']
 ring

/-- Ratio of the independently measured normalized cubic product to the
physical real Mellin residue, with the actual 4−S convention. -/
def residueRatio(n:ℕ):ℝ:=12*((n:ℝ)+2)*((n:ℝ)+1)/Gamma ((n:ℝ)+3)

theorem actual_normalized_residue(g h:ℝ)(n:ℕ):Tendsto
 (fun S:ℝ=>(4-S)*normalizedAmplitude g h n S) (𝓝[<] 4)
 (𝓝 (normalizedCubicProduct g h n*residueRatio n)):=by
 have E:normalizedCubicProduct g h n*residueRatio n=g*h*((n:ℝ)+2)/(32*π^2*Gamma ((n:ℝ)+3)):=by
  rw [actual_cubic_product,residueRatio]
  field_simp [pi_ne_zero,(Gamma_pos_of_pos (show 0<(n:ℝ)+3 by positivity)).ne',show (n:ℝ)+1≠0 by positivity] <;>ring
 rw [E];apply tendsto_const_nhds.congr'
 filter_upwards [self_mem_nhdsWithin] with S hs
 change S<4 at hs
 rw [normalized_read _ _ _ hs]
 field_simp [pi_ne_zero,(Gamma_pos_of_pos (show 0<(n:ℝ)+3 by positivity)).ne',show 4-S≠0 by linarith]

open RoundFive in
theorem actual_pair_vertex{N:ℕ}(hN:0<N)(n:ℕ)(a b v:Six)(ha:scalar a a=0)(hb:scalar b b=0)(hv:scalar v v=0)
 {x y z:E4}(xy:x≠y)(yz:y≠z)(xz:x≠z):
 unitWitten N (pairCharges n) a b v x y z=
 ((2*((n:ℝ)+3)/N*angularShape (pairCharges n).data x y z:ℝ):ℂ)*
 (scalar a b^(n+1)*scalar b v^2*scalar a v^2):=by
 rw [normalized_all hN _ _ _ _ ha hb hv xy yz xz,pair_sites,sqrt_mul (by norm_num:0≤(4:ℝ)),sqrt_sq (by positivity:0≤(n:ℝ)+3)]
 unfold tensorInvariant pairCharges;norm_num

open RoundFive in
def sewn(N n:ℕ)(a b c e:Six):ℂ:=
 (((6/(N:ℝ))*(2*((n:ℝ)+3)/N):ℝ):ℂ)*scalar a b*scalar c e^(n+1)*tensor4 a b c e

open RoundFive in
def physicalResidue(N n:ℕ)(a b c e:Six):ℂ:=(residueRatio n:ℂ)*sewn N n a b c e

theorem selected_3333_residue{N:ℕ}(hN:0<N):
 physicalResidue N 0 AdS5CFT4.Protected.MixedExchange.em AdS5CFT4.Protected.MixedExchange.ep
 AdS5CFT4.Protected.MixedExchange.ep AdS5CFT4.Protected.MixedExchange.em=108/(5*(N:ℂ)^2):=by
 unfold physicalResidue sewn residueRatio
 rw [selected_tensor4,AdS5CFT4.Protected.MixedExchange.tests.2.2.2,AdS5CFT4.Protected.MixedExchange.tests.2.2.1]
 norm_num [Gamma_nat_eq_factorial]
 push_cast
 have H:(N:ℂ)≠0:=Nat.cast_ne_zero.mpr hN.ne'
 field_simp [H];ring

#print axioms actual_normalized_residue
#print axioms actual_pair_vertex
#print axioms selected_3333_residue
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Pair33Four
