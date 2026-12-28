import AdS5CFT4.Protected.ChargeThreeHookSelectedNorm

/-! The AF s-s-A cubic uses a single angular derivative, whereas the
physical current appearing in the AdS differential equation is
antisymmetric. On any genuine transverse degree-three test the
measured symmetric angular total gradient vanishes. This proves the
essential factor of two rather than inferring it from a fitted OPE. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange.ThreeHook
open KK.Polarization RoundFive MvPolynomial Finset HookProjection
open RoundFive.GeneralMoment
open AdS5CFT4.Perturbative.BargmannTransport
open scoped Classical ComplexConjugate

def angularOne(a b:Six)(i:Axis):P:=lin b^3*pderiv i (lin a^3)
lemma angularOne_hom(a b:Six)(i:Axis):(angularOne a b i).IsHomogeneous 5:=by
 unfold angularOne
 exact ((lin_hom b).pow 3).mul (show (pderiv i (lin a^3)).IsHomogeneous 2 from ((lin_hom a).pow 3).pderiv)
lemma angularOne_sum(a b:Six)(i:Axis):angularOne a b i+angularOne b a i=pderiv i (lin a^3*lin b^3):=by unfold angularOne;rw [pderiv_mul];ring
lemma angularOne_diff(a b:Six)(i:Axis):angularOne a b i-angularOne b a i=current3 a b i:=(actual_scalar_derivative a b i).symm

lemma measured_onePair(a b:Six)(V:VPoly)(H:∀i,(V i).IsHomogeneous 3)(L:∀i,lap (V i)=0):
 spherePair V (angularOne a b)=(harmonicScale 4:ℂ)/2*pairing V (fun i=>lap (angularOne a b i)):=by
 unfold spherePair pairing
 simp_rw [measured_raised 3 _ _ (H _) (angularOne_hom _ _ _) (L _),←Finset.mul_sum]

lemma measured_one_diff(a b:Six)(V:VPoly)(H:∀i,(V i).IsHomogeneous 3)(L:∀i,lap (V i)=0):
 spherePair V (current3 a b)=spherePair V (angularOne a b)-spherePair V (angularOne b a):=by
 rw [measured_onePair _ _ _ H L,measured_onePair _ _ _ H L]
 unfold spherePair pairing
 simp_rw [measured_raised 3 _ _ (H _) (current_hom _ _ _) (L _),←angularOne_diff,map_sub,
 AdS5CFT4.Perturbative.BargmannTransport.inner_sub_right,←Finset.mul_sum,Finset.sum_sub_distrib]
 ring

lemma measured_one_plus_zero(a b:Six)(V:VPoly)(H:∀i,(V i).IsHomogeneous 3)(L:∀i,lap (V i)=0)(T:radial V=0):
 spherePair V (angularOne a b)+spherePair V (angularOne b a)=0:=by
 rw [measured_onePair _ _ _ H L,measured_onePair _ _ _ H L]
 unfold pairing
 rw [←mul_add,←sum_add_distrib]
 simp_rw [←AdS5CFT4.Perturbative.BargmannTransport.inner_add_right,←map_add,angularOne_sum,lap_comm_deriv,←actual_adjoint]
 rw [←inner_sum_left,←radial,T]
 simp [Gaussian.inner_coeff]

theorem actual_single_angular(a b:Six)(ha:scalar a a=0)(hb:scalar b b=0)(V:VPoly)
 (H:∀i,(V i).IsHomogeneous 3)(L:∀i,lap (V i)=0)(T:radial V=0):
 spherePair V (angularOne a b)=(3/4*scalar a b)*spherePair V (hook3 a b):=by
 have P:=measured_one_diff a b V H L
 have Q:=measured_one_plus_zero a b V H L T
 rw [actual_sphere_current3 _ _ ha hb V H L] at P
 linear_combination (-P+Q)/2

theorem exact_selected_cubic:
 spherePair (hook3 ep em) (angularOne ep em)=(Real.pi:ℂ)^3/320:=by
 rw [actual_single_angular _ _ tests.1 tests.2.1 _ (hook3_hom _ _)
  (actual_harmonic_hook3 _ _ tests.1 tests.2.1) (actual_radial_hook3 _ _),tests.2.2.1,selected_hook_norm]
 ring

#print axioms actual_single_angular
#print axioms exact_selected_cubic
end AdS5CFT4.Protected.MixedExchange.ThreeHook
