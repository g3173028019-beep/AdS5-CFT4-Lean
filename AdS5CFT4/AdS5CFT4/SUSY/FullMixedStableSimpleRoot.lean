import AdS5CFT4.SUSY.FullMixedStableParity
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
/-! Remove the explicit no-Jordan/one-eigenline assumptions
from the physical first-order rule by genuine algebraic
simplicity of the planar characteristic root. Also verify
the exact similarity of the whole stable 1/N family under
formal sign reversal of 1/N. -/
noncomputable section
namespace AdS5CFT4.SUSY.FullMixed
open scoped Classical
variable {V:Type*}[AddCommGroup V][Module ℂ V][FiniteDimensional ℂ V]

theorem simple_root_first_order (A B J:Module.End ℂ V)
    (JJ:∀x,J (J x)=x)(JA:∀x,J (A x)=A (J x))(JB:∀x,J (B x)= -B (J x))
    (e μ:ℂ)(v w:V)(hv:v≠0)(Eig:A v=e • v)
    (simple:A.charpoly.rootMultiplicity e=1)
    (First:A w+B v=e • w+μ • v):μ=0:=by
  let D:=A-e • (1:Module.End ℂ V)
  have G:Module.finrank ℂ (A.maxGenEigenspace e)=1:=
    (LinearMap.finrank_maxGenEigenspace_eq A e).trans simple
  have V0:D v=0:=by simp [D,Eig]
  have VG:v∈A.maxGenEigenspace e:=(Module.End.mem_maxGenEigenspace _ _ _).mpr
    ⟨1,by rw [pow_one];exact V0⟩
  have S:A.maxGenEigenspace e=ℂ ∙ v:=
    eq_span_singleton_of_mem_of_finrank_eq_one G VG hv
  apply first_order_no_shift A B J JJ JA JB e μ v w hv Eig _ _ First
  · intro x E
    have X:x∈A.maxGenEigenspace e:=(Module.End.mem_maxGenEigenspace _ _ _).mpr
      ⟨1,by rw [pow_one];simp [E]⟩
    rw [S] at X
    obtain ⟨c,C⟩:=Submodule.mem_span_singleton.mp X
    exact ⟨c,C.symm⟩
  · intro x X
    have X0:D x=v:=by simpa [D] using X
    have XG:x∈A.maxGenEigenspace e:=(Module.End.mem_maxGenEigenspace _ _ _).mpr
      ⟨2,by change (D^2) x=0;rw [pow_two,Module.End.mul_apply,X0,V0]⟩
    rw [S] at XG
    obtain ⟨c,C⟩:=Submodule.mem_span_singleton.mp XG
    have F:D x=0:=by rw [←C,map_smul,V0,smul_zero]
    exact hv (X0.symm.trans F)

def stableFamily {K L m:ℕ}(h:LPair K L→LPair K L→ℂ)(z:ℂ):Module.End ℂ (StableQuot K L m):=
  stablePlanarH h+z • stableNonplanarH h
def parityEquiv (K L m:ℕ):StableQuot K L m≃ₗ[ℂ]StableQuot K L m where
  toLinearMap:=stableParity
  invFun:=stableParity
  left_inv:=stable_JJ
  right_inv:=stable_JJ
theorem family_conjugation {K L m:ℕ}(h:LPair K L→LPair K L→ℂ)(z:ℂ):
    (parityEquiv K L m).conj (stableFamily h z)=stableFamily h (-z):=by
  apply LinearMap.ext
  intro v
  change stableParity (stableFamily h z (stableParity v))=stableFamily h (-z) v
  simp [stableFamily,stable_JA,stable_JB,stable_JJ,map_add,map_smul,smul_neg,neg_smul]

theorem family_even_charpoly {K L m:ℕ}(h:LPair K L→LPair K L→ℂ)(z:ℂ):
    (stableFamily (m:=m) h z).charpoly=(stableFamily (m:=m) h (-z)).charpoly:=by
  rw [←family_conjugation (m:=m) h z,LinearEquiv.charpoly_conj]

theorem actual_simple_planar_root_first_order {K L m:ℕ}
    (h:LPair K L→LPair K L→ℂ)(e μ:ℂ)(v w:StableQuot K L m)(hv:v≠0)
    (Eig:stablePlanarH h v=e • v)(simple:(stablePlanarH (m:=m) h).charpoly.rootMultiplicity e=1)
    (First:stablePlanarH h w+stableNonplanarH h v=e • w+μ • v):μ=0 :=
  simple_root_first_order (stablePlanarH h) (stableNonplanarH h) stableParity
    stable_JJ (stable_JA h) (stable_JB h) e μ v w hv Eig simple First

#print axioms simple_root_first_order
#print axioms family_even_charpoly
#print axioms actual_simple_planar_root_first_order
end AdS5CFT4.SUSY.FullMixed
