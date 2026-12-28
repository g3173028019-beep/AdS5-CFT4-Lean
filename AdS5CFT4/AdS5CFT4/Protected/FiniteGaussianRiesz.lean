import AdS5CFT4.Protected.ProtectedGaussianEuler

/-! A generic finite-dimensional Riesz construction for the actual
positive polynomial Gaussian Gram, on ANY finite-dimensional
submodule of the original Cartesian polynomial variables. It is
independent of a Schur/Young basis and applies to the full
homogeneous polynomial layer as well as the trace sector.
The result reproduces every test polynomial, not just basis vectors. -/
noncomputable section
namespace AdS5CFT4.Protected.OneBridge
open MvPolynomial Finset
open AdS5CFT4.Perturbative.BargmannTransport (inner_sum_left inner_sum_right inner_add_right inner_conj)
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR)
open scoped Classical ComplexConjugate
variable {N:ℕ}(V:Submodule ℂ (P N))[FiniteDimensional ℂ V]

def fullBasis:Module.Basis (Fin (Module.finrank ℂ V)) ℂ V:=Module.finBasis ℂ V
def fullCoordinates:V→ₗ[ℂ](Fin (Module.finrank ℂ V)→ℂ) where
 toFun F:=fun i=>Gaussian.inner ((fullBasis V) i).val F.val
 map_add' F G:=by ext i;exact inner_add_right _ _ _
 map_smul' c F:=by ext i;simpa only [Submodule.coe_smul,smul_eq_C_mul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply] using inner_scalarR c ((fullBasis V) i).val F.val
def fullGramEnd:V→ₗ[ℂ]V:=
 (fullBasis V).equivFun.symm.toLinearMap.comp (fullCoordinates V)

lemma full_decomposition(F:V):(F.val:P N)=∑i:Fin (Module.finrank ℂ V),C ((fullBasis V).repr F i)*((fullBasis V) i).val:=by
 have H:=congrArg Subtype.val ((fullBasis V).sum_repr F)
 change ((∑i:Fin (Module.finrank ℂ V),(fullBasis V).repr F i • fullBasis V i:V).val:P N)=F.val at H
 rw [Submodule.coe_sum] at H
 simp_rw [Submodule.coe_smul,smul_eq_C_mul] at H
 exact H.symm

lemma fullCoordinates_zero(F:V):fullCoordinates V F=0↔F=0:=by
 constructor
 · intro H
   have E(i:Fin (Module.finrank ℂ V)):Gaussian.inner ((fullBasis V) i).val F.val=0:=congrArg (fun f=>f i) H
   have Z:Gaussian.inner F.val F.val=0:=by
    calc _=Gaussian.inner (∑i:Fin (Module.finrank ℂ V),C ((fullBasis V).repr F i)*((fullBasis V) i).val) F.val:=by rw [←full_decomposition V F]
         _=0:=by rw [inner_sum_left];simp_rw [inner_scalarL,E,mul_zero];simp
   apply Subtype.ext;exact (Gaussian.inner_self_zero_iff _).mp Z
 · intro H;rw [H,map_zero]
lemma fullCoordinates_injective:Function.Injective (fullCoordinates V):=by
 intro F G H
 have E:fullCoordinates V (F-G)=0:=by rw [map_sub,H,sub_self]
 exact sub_eq_zero.mp ((fullCoordinates_zero V (F-G)).mp E)

def fullGramIso:V≃ₗ[ℂ]V:=
 LinearEquiv.ofBijective (fullGramEnd V) (by
  have H:Function.Injective (fullGramEnd V):=(fullBasis V).equivFun.symm.injective.comp (fullCoordinates_injective V)
  exact ⟨H,LinearMap.surjective_of_injective H⟩)

def measuredRiesz(l:V→ₗ[ℂ]ℂ):V:=
 (fullGramIso V).symm ((fullBasis V).equivFun.symm (fun i=>conj (l (fullBasis V i))))

lemma measuredRiesz_basis(l:V→ₗ[ℂ]ℂ)(i:Fin (Module.finrank ℂ V)):
 Gaussian.inner (measuredRiesz V l).val (fullBasis V i).val=l (fullBasis V i):=by
 have E:(fullGramEnd V) (measuredRiesz V l)=(fullBasis V).equivFun.symm (fun i=>conj (l (fullBasis V i))):=
  (fullGramIso V).apply_symm_apply _
 have H:fullCoordinates V (measuredRiesz V l)=(fun i=>conj (l (fullBasis V i))):=(fullBasis V).equivFun.symm.injective E
 have G:=congrArg (fun f=>f i) H
 change Gaussian.inner ((fullBasis V) i).val (measuredRiesz V l).val=conj (l (fullBasis V i)) at G
 rw [←inner_conj,G];exact Complex.conj_conj _

theorem measuredRiesz_reproduces(l:V→ₗ[ℂ]ℂ)(F:V):
 Gaussian.inner (measuredRiesz V l).val F.val=l F:=by
 rw [full_decomposition V F,inner_sum_right]
 simp_rw [inner_scalarR,measuredRiesz_basis]
 have E:=congrArg l ((fullBasis V).sum_repr F)
 simp only [map_sum,map_smul,smul_eq_mul,RingHom.id_apply] at E
 exact E

theorem measuredRiesz_unique(l:V→ₗ[ℂ]ℂ)(F:V)
 (H:∀G:V,Gaussian.inner F.val G.val=l G):F=measuredRiesz V l:=by
 apply fullCoordinates_injective V
 funext i
 change Gaussian.inner (fullBasis V i).val F.val=Gaussian.inner (fullBasis V i).val (measuredRiesz V l).val
 rw [←inner_conj,H,←inner_conj,measuredRiesz_basis]

#print axioms measuredRiesz_reproduces
#print axioms measuredRiesz_unique
end AdS5CFT4.Protected.OneBridge
