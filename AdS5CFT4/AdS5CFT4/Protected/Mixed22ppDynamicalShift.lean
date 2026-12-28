import AdS5CFT4.Protected.Mixed22ppDynamicalSeed

/-! Each monomial of the real 22pp Ward prefactor acts by an
*actual* multiplication of the D-function profile. In the separately
shifted positive seed domains, its Mellin transform has the literal
shifted arguments. No common real full-correlator strip. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Dynamical
open Real MeasureTheory Set Filter Mellin
open AdS5CFT4.Protected.Ward2222 (invariantPref)
open AdS5CFT4.Protected.MultipletWard (six)
open AdS5CFT4.SUSY.MixedWardMellin (seed)

def wardShift(n:ℕ)(i j:ℕ)(U V:ℝ):ℝ:=U^(-((i:ℝ)+j))*V^(j:ℝ)*kernel n U V
lemma actual_position_pref(n:ℕ)(U V S T:ℝ)(hU:0<U)(hV:0<V):
 six S T (wardShift n 0 0 U V) (wardShift n 0 1 U V) (wardShift n 0 2 U V)
 (wardShift n 1 0 U V) (wardShift n 1 1 U V) (wardShift n 2 0 U V)=
 invariantPref U⁻¹ (V/U) S T*kernel n U V:=by
 rw [AdS5CFT4.Protected.MultipletWard.spacetime_pref]
 unfold six wardShift
 norm_num [rpow_neg hU.le,Real.rpow_natCast]
 field_simp [hU.ne'] <;>ring

def shiftedSeed(q:SeedStrip)(i j:ℕ):ℝ×ℝ×ℝ:= (q.a-(i:ℝ),q.c+(i:ℝ)+j,q.d-(j:ℝ))
lemma shifted_external_sum(q:SeedStrip)(i j:ℕ):
 (shiftedSeed q i j).1+(shiftedSeed q i j).2.1+(shiftedSeed q i j).2.2=2:=by
 unfold shiftedSeed;dsimp only;linarith [q.sum]

/-- A shifted term's true integral in the strict domain inherited
from the positive D-function; the unshifted external variables need
not lie in the common positive six-Gamma strip. -/
theorem actual_shifted_transform(q:SeedStrip)(i j:ℕ):
 let r:=shiftedSeed q i j
 Integrable (sourceWeighted q.n r.2.1 r.2.2 (wardShift q.n i j)) pairs ∧
 (∫uv,sourceWeighted q.n r.2.1 r.2.2 (wardShift q.n i j) uv ∂pairs)=
 q.shiftedGamma*seed q.a q.d q.c:=by
 dsimp only
 have E:∀ᵐuv:Pair ∂pairs,sourceWeighted q.n (shiftedSeed q i j).2.1 (shiftedSeed q i j).2.2 (wardShift q.n i j) uv=
 sourceWeighted q.n q.c q.d (kernel q.n) uv:=by
  filter_upwards [uvPositive] with uv P
  obtain ⟨hU,hV⟩:=P
  unfold sourceWeighted wardShift shiftedSeed
  dsimp only
  have A:uv.1^(q.c+(i:ℝ)+j-1)*uv.1^(-((i:ℝ)+j))=uv.1^(q.c-1):=by rw [←rpow_add hU];congr 1;ring
  have B:uv.2^(q.d-(j:ℝ)-1)*uv.2^(j:ℝ)=uv.2^(q.d-1):=by rw [←rpow_add hV];congr 1;ring
  rw [←A,←B];ring
 have H:=actual_seed_transform q
 exact ⟨H.1.congr (E.mono fun _ e=>e.symm),(integral_congr_ae E).trans H.2⟩

def shiftedA(q:SeedStrip)(i:ℕ):ℝ:=q.a-i
def shiftedB(q:SeedStrip)(i:ℕ):ℝ:=q.b-i
def shiftedC(q:SeedStrip)(i j:ℕ):ℝ:=q.c+i+j
def shiftedD(q:SeedStrip)(j:ℕ):ℝ:=q.d-j

lemma gamma_one_general(x:ℝ)(hx:x≠0):
 Gamma (x+1)=x*Gamma x:=Gamma_add_one hx
lemma gamma_two_general(x:ℝ)(hx:x≠0)(hx1:x+1≠0):
 Gamma (x+2)=x*(x+1)*Gamma x:=by
 rw [show x+2=(x+1)+1 by ring,Gamma_add_one hx1,Gamma_add_one hx];ring

lemma actual_shifted_slots(q:SeedStrip)(i j:ℕ)(hij:i+j≤2):
 q.a=shiftedA q i+i ∧ q.b=shiftedB q i+i ∧
 q.d=shiftedD q j+j ∧ q.c+2=shiftedC q i j+(↑(2-i-j:ℕ):ℝ):=by
 unfold shiftedA shiftedB shiftedC shiftedD
 rw [Nat.cast_sub (by omega : j≤2-i),Nat.cast_sub (by omega : i≤2)]
 exact ⟨by ring,by ring,by ring,by ring⟩

/-- Gamma recursion here does not require the *unshifted* base slot
to be positive; it requires the actual finite recursion factors to
be nonzero. This is important for the corner terms of the position
Ward product, whose physical base gamma arguments can be negative. -/
lemma rise_general(x:ℝ)(i:ℕ)(hi:i≤2)(hx:x≠0)(hx1:x+1≠0):
 Gamma (x+i)=AdS5CFT4.Protected.MultipletWard.rise x i*Gamma x:=by
 interval_cases i
 · norm_num [AdS5CFT4.Protected.MultipletWard.rise]
 · norm_num [AdS5CFT4.Protected.MultipletWard.rise,Gamma_add_one hx]
 · norm_num [AdS5CFT4.Protected.MultipletWard.rise,gamma_two_general x hx hx1] <;>ring

theorem actual_shifted_gamma(q:SeedStrip)(i j:ℕ)(hij:i+j≤2)
 (ha:shiftedA q i≠0)(ha1:shiftedA q i+1≠0)
 (hb:shiftedB q i≠0)(hb1:shiftedB q i+1≠0)
 (hc:shiftedC q i j≠0)(hc1:shiftedC q i j+1≠0)
 (hd:shiftedD q j≠0)(hd1:shiftedD q j+1≠0):
 q.shiftedGamma=
 (Gamma (shiftedA q i)*Gamma (shiftedB q i)*Gamma (shiftedD q j)^2*Gamma (shiftedC q i j)^2)*
 (AdS5CFT4.Protected.MultipletWard.rise (shiftedA q i) i*
  AdS5CFT4.Protected.MultipletWard.rise (shiftedB q i) i*
  (AdS5CFT4.Protected.MultipletWard.rise (shiftedD q j) j)^2*
  (AdS5CFT4.Protected.MultipletWard.rise (shiftedC q i j) (2-i-j))^2):=by
 obtain ⟨A,B,D,C⟩:=actual_shifted_slots q i j hij
 unfold SeedStrip.shiftedGamma
 rw [A,B,D,C,rise_general _ i (by omega) ha ha1,rise_general _ i (by omega) hb hb1,
  rise_general _ j (by omega) hd hd1,rise_general _ (2-i-j) (by omega) hc hc1]
 ring

#print axioms actual_position_pref
#print axioms actual_shifted_transform
#print axioms actual_shifted_gamma
end AdS5CFT4.Protected.Witten.Contact.Four.Unequal.Dynamical
