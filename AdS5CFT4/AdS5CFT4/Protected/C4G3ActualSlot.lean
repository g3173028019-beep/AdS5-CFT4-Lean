import AdS5CFT4.Protected.C4G3WedgeSigns
import AdS5CFT4.Protected.IIBThreeFormHarmonicJets
/-! Literal C4∧G3∧G3 vertex in the indicated local potential gauge.
The fluctuation C4 carries an actual angular Hodge derivative.
The other two fields come from the original coordinate d10 of
external two-form modes. This is a polarization of the IIB
topological term, not a full nonlinear KK invariant vertex. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.C4Cubic
open Complex Finset MixedOne
open scoped Classical

def angularC4(L:ℝ)(h:Chart→ℂ)(Y:Chart→ℂ):Field10:=
 productField 0 4 (yField h) (starFieldS L 1 (d5 (yField Y)))

def externalG(B:Field)(Y:Chart→ℂ):Field10:=d10 (productField 2 0 B (yField Y))

def originalSlot(L:ℝ)(h U Y Z:Chart→ℂ)(B C:Field)(x:ProductChart)
 (I J K M P Q:Slot):ℂ:=(csSign I J K M P Q:ℂ)*
 angularC4 L h U x I J*externalG B Y x K M*externalG C Z x P Q

lemma external_30(B:Field)(Y:Chart→ℂ)(x:ProductChart)(K:Slot)
 (hK:K.card=3)(hB:smoothAt B x.1)(hY:DifferentiableAt ℝ Y x.2):
 externalG B Y x K ∅=d5 B x.1 K*Y x.2:=by
 unfold externalG
 rw [potential_read B Y x K ∅ hB hY]
 have N:K.card≠2:=by omega
 simp [splitG,productField,hK,N,yField]

lemma external_21(B:Field)(Y:Chart→ℂ)(x:ProductChart)(K:Slot)(i:Idx)
 (hK:K.card=2)(hB:smoothAt B x.1)(hY:DifferentiableAt ℝ Y x.2):
 externalG B Y x K {i}=B x.1 K*partDeriv Y x.2 i:=by
 unfold externalG
 rw [potential_read B Y x K {i} hB hY]
 have N:K.card≠3:=by omega
 simp [splitG,productField,hK,N,yField,singleton_grad]

lemma magnetic_4{L:ℝ}(hL:0<L)(h U:Chart→ℂ)(x:ProductChart)(i:Idx):
 angularC4 L h U x ∅ ((univ:Slot).erase i)=
 h x.1*(signS ({i}:Slot):ℂ)*((sScale L x.2)^3:ℝ)*partDeriv U x.2 i:=by
 unfold angularC4 productField
 have H:((univ:Slot).erase i).card=4:=by simp
 simp only [H,card_empty,and_self,if_true,yField]
 rw [sphere_grad_coeff hL]
 ring

theorem actual_30_21{L:ℝ}(hL:0<L)(h U Y Z:Chart→ℂ)(B C:Field)(x:ProductChart)
 (K:Slot)(i:Idx)(hK:K.card=3)(hB:smoothAt B x.1)(hC:smoothAt C x.1)
 (hY:DifferentiableAt ℝ Y x.2)(hZ:DifferentiableAt ℝ Z x.2):
 originalSlot L h U Y Z B C x ∅ ((univ:Slot).erase i) K ∅ Kᶜ {i}=
 h x.1*(sort5 K Kᶜ:ℂ)*d5 B x.1 K*C x.1 Kᶜ*Y x.2*
 ((sScale L x.2)^3:ℝ)*partDeriv U x.2 i*partDeriv Z x.2 i:=by
 have hk':Kᶜ.card=2:=by simp [card_compl,hK]
 unfold originalSlot
 rw [sign_30_21 K i hK,magnetic_4 hL,external_30 _ _ _ _ hK hB hY,external_21 _ _ _ _ _ hk' hC hZ]
 have S:((signS ({i}:Slot):ℂ)*(signS ({i}:Slot):ℂ))=1:=by exact_mod_cast ssign_square i
 push_cast
 linear_combination (h x.1*(sort5 K Kᶜ:ℂ)*d5 B x.1 K*C x.1 Kᶜ*Y x.2*((sScale L x.2):ℂ)^3*partDeriv U x.2 i*partDeriv Z x.2 i)*S

theorem actual_21_30{L:ℝ}(hL:0<L)(h U Y Z:Chart→ℂ)(B C:Field)(x:ProductChart)
 (K:Slot)(i:Idx)(hK:K.card=2)(hB:smoothAt B x.1)(hC:smoothAt C x.1)
 (hY:DifferentiableAt ℝ Y x.2)(hZ:DifferentiableAt ℝ Z x.2):
 originalSlot L h U Y Z B C x ∅ ((univ:Slot).erase i) K {i} Kᶜ ∅=
 -h x.1*(sort5 K Kᶜ:ℂ)*B x.1 K*d5 C x.1 Kᶜ*Z x.2*
 ((sScale L x.2)^3:ℝ)*partDeriv U x.2 i*partDeriv Y x.2 i:=by
 have hk':Kᶜ.card=3:=by simp [card_compl,hK]
 unfold originalSlot
 rw [sign_21_30 K i hK,magnetic_4 hL,external_21 _ _ _ _ _ hK hB hY,external_30 _ _ _ _ hk' hC hZ]
 have S:((signS ({i}:Slot):ℂ)*(signS ({i}:Slot):ℂ))=1:=by exact_mod_cast ssign_square i
 push_cast
 linear_combination (-h x.1*(sort5 K Kᶜ:ℂ)*B x.1 K*d5 C x.1 Kᶜ*Z x.2*((sScale L x.2):ℂ)^3*partDeriv U x.2 i*partDeriv Y x.2 i)*S

#print axioms actual_30_21
#print axioms actual_21_30
end AdS5CFT4.Protected.KK.ThreeForm.C4Cubic
