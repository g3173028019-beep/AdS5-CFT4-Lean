import AdS5CFT4.Localization.VafaWittenPartition
import AdS5CFT4.Localization.BFHeisenberg
/-! # Selected finite-N holographic global-topology bridge (K3, N=2)
The bulk two-form level-N topological Hilbert space has true phases
stdAddChar on the mod-N intersection lattice (Witten hep-th/9812012).
For the same K3 hyperbolic basis and N=2, independently identify
each complex phase with the *actual* Vafa--Witten discrete magnetic
character, not only its dimension or aggregate modular factors.
Then the normalized bulk Fourier matrix (2^(-11)) exactly appears
in the gauge-side modular S transformation. Physical mod-two
intersection and BF reduction are specified inputs, as is the
gauge topological eta formula. No full IIB/string duality is claimed.
-/
open Complex ZMod AddChar Finset UpperHalfPlane
noncomputable section
namespace AdS5CFT4.Localization.VafaWittenBFBridge
open VafaWittenFlux VafaWittenEta VafaWittenPartition
def bit(a:Bool):ZMod 2:=if a then 1 else 0
def h(a b:Pair):ZMod 2:=bit a.1*bit b.2+bit a.2*bit b.1
def quadratic(a:Pair):ZMod 2:=bit a.1*bit a.2
def intersection {g:ℕ}(a b:Flux g):ZMod 2:=∑i,h (a i) (b i)
def quadraticFlux {g:ℕ}(a:Flux g):ZMod 2:=∑i,quadratic (a i)
theorem bit_char_one:stdAddChar (1:ZMod 2)=(-1:ℂ):=by
  rw [←show ((1:ℤ):ZMod 2)=1 by norm_num,stdAddChar_coe]
  convert exp_pi_mul_I using 1
  congr 1;push_cast;ring
theorem phase_pair(a b:Pair):stdAddChar (h a b)=(phase a b:ℂ):=by
  rcases a with ⟨a,a'⟩;rcases b with ⟨c,d⟩
  cases a <;>cases a' <;>cases c <;>cases d <;>simp [h,bit,phase,bit_char_one]
  rw [map_add_eq_mul,bit_char_one];norm_num
theorem quadratic_pair(a:Pair):stdAddChar (quadratic a)=(qpair a:ℂ):=by
  rcases a with ⟨a,b⟩;cases a <;>cases b <;>simp [quadratic,bit,qpair,bit_char_one]
theorem char_sum {ι:Type*}(s:Finset ι)(f:ι→ZMod 2):
    stdAddChar (∑i∈s,f i)=∏i∈s,stdAddChar (f i):=by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s H I => rw [sum_insert H,prod_insert H,map_add_eq_mul,I]
theorem character_eq {g:ℕ}(a b:Flux g):stdAddChar (intersection a b)=(chi a b:ℂ):=by
  unfold intersection chi;rw [char_sum];simp_rw [phase_pair,Int.cast_prod]
theorem quadratic_eq {g:ℕ}(a:Flux g):stdAddChar (quadraticFlux a)=(q a:ℂ):=by
  unfold quadraticFlux q;rw [char_sum];simp_rw [quadratic_pair,Int.cast_prod]
abbrev state:Type:=Flux 11→ℂ
noncomputable def bulkS(ψ:state)(v:Flux 11):ℂ:=((2:ℂ)^11)⁻¹*∑u:Flux 11,stdAddChar (intersection v u)*ψ u
noncomputable def bulkT(ψ:state)(v:Flux 11):ℂ:=stdAddChar (quadraticFlux v)*ψ v
theorem dictionary_S(z:ℍ)(v:Flux 11):
    Z v (S z)=w z*bulkS (fun v ↦Z v z) v:=by
  rw [S_flux];unfold bulkS;simp_rw [character_eq];ring
theorem dictionary_T(z:ℍ)(v:Flux 11):
    Z v (T z)=bulkT (fun v ↦Z v z) v:=by unfold bulkT;rw [quadratic_eq,T_flux]
theorem dimension:Module.finrank ℂ state=2^22:=by
  unfold state;rw [Module.finrank_pi];rw [all_count];norm_num
#print axioms character_eq
#print axioms dictionary_S
#print axioms dictionary_T
#print axioms dimension
end AdS5CFT4.Localization.VafaWittenBFBridge
