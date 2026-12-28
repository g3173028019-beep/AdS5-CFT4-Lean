import AdS5CFT4.Protected.FtermIntegerMonomial
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Matrix.Mul
noncomputable section
namespace AdS5CFT4.Protected.FtermBound
open Finset MvPolynomial Matrix
open AdS5CFT4.Perturbative.HolomorphicFterm
open scoped Classical
variable {F ι:Type*} [Fintype F] [LinearOrder F] [Fintype ι] [DecidableEq ι]
abbrev AmbientLabel(F ι:Type*)(l:ℕ):={d:Coord F ι→₀ℕ // d.degree=l}
noncomputable instance ambientFintype(l:ℕ):Fintype (AmbientLabel F ι l):=(Finsupp.finite_of_degree_eq (σ:=Coord F ι) l).fintype
def ambientVector{l:ℕ}(P:Poly F ι):AmbientLabel F ι l→ℂ:=fun d=>P.coeff d.val
def ambientIntMatrix(l:ℕ):Matrix (AmbientLabel F ι l) (AmbientLabel F ι l) ℤ:=fun d e=>entryI d.val e.val
/-- All actual homogeneous polynomials in the full Cartesian color coordinates. -/
theorem actual_ambient_expansion{l:ℕ}(P:Poly F ι)(HP:P.IsHomogeneous l):
 P=∑e:AmbientLabel F ι l,monomial e.val (P.coeff e.val):=by
 classical
 ext d
 simp only [coeff_sum,coeff_monomial]
 by_cases hd:d.degree=l
 · let a:AmbientLabel F ι l:=⟨d,hd⟩
   have E (e:AmbientLabel F ι l):(if d=e.val then P.coeff e.val else 0)=(if e=a then P.coeff d else 0):=by
    by_cases he:e=a
    · subst e;simp [a]
    · have h:d≠e.val:=fun K=>he (Subtype.ext K.symm)
      simp [h,he]
   simp_rw [E];simp
 · have E (e:AmbientLabel F ι l):d≠e.val:=fun h=>hd (by rw [h];exact e.property)
   simp [E,HP.coeff_eq_zero hd]
lemma H_C_mul(c:ℂ)(P:Poly F ι):H (C c*P)=C c*H P:=by
 have E:=(Hmap (F:=F) (ι:=ι)).map_smul c P
 change H (c•P)=c•H P at E
 simpa only [MvPolynomial.smul_eq_C_mul] using E
lemma actual_ambient_H_expansion{l:ℕ}(P:Poly F ι)(HP:P.IsHomogeneous l):
 H P=∑e:AmbientLabel F ι l,C (P.coeff e.val)*H (monomial e.val 1):=by
 have E:=congrArg (Hmap (F:=F) (ι:=ι)) (actual_ambient_expansion P HP)
 rw [map_sum] at E
 change H P=∑e:AmbientLabel F ι l,H (monomial e.val (P.coeff e.val)) at E
 have M (e:AmbientLabel F ι l):monomial e.val (P.coeff e.val)=C (P.coeff e.val)*monomial e.val (1:ℂ):=by rw [C_mul_monomial,mul_one]
 simp_rw [M,H_C_mul] at E
 exact E
/-- Coordinate read of the actual full color Hamiltonian, not an assumed integer trace quotient. -/
theorem actual_ambient_integer_matrix{l:ℕ}(P:Poly F ι)(HP:P.IsHomogeneous l):
 ((ambientIntMatrix (F:=F) (ι:=ι) l).map (Int.castRingHom ℂ))*ᵥambientVector (l:=l) P=ambientVector (l:=l) (H P):=by
 funext d
 change (∑e:AmbientLabel F ι l,(entryI d.val e.val:ℂ)*P.coeff e.val)=(H P).coeff d.val
 rw [actual_ambient_H_expansion P HP]
 simp only [coeff_sum,coeff_C_mul,actual_integer_entry]
 apply sum_congr rfl;intro e _;ring
lemma ambientVector_nonzero{l:ℕ}(P:Poly F ι)(HP:P.IsHomogeneous l)(P0:P≠0):ambientVector (l:=l) P≠0:=by
 intro E;apply P0;ext d
 by_cases hd:d.degree=l
 · have Q:=congrFun E (⟨d,hd⟩:AmbientLabel F ι l)
   simpa [ambientVector] using Q
 · simp [HP.coeff_eq_zero hd]
theorem actual_ambient_eigen{l:ℕ}(P:Poly F ι)(HP:P.IsHomogeneous l)(P0:P≠0)(γ:ℂ)(HE:H P=C γ*P):
 ambientVector (l:=l) P≠0∧((ambientIntMatrix (F:=F) (ι:=ι) l).map (Int.castRingHom ℂ))*ᵥambientVector (l:=l) P=γ•ambientVector (l:=l) P:=by
 refine ⟨ambientVector_nonzero P HP P0,?_⟩
 rw [actual_ambient_integer_matrix P HP,HE]
 funext d;simp [ambientVector,coeff_C_mul]
#print axioms actual_ambient_expansion
#print axioms actual_ambient_integer_matrix
#print axioms actual_ambient_eigen
end AdS5CFT4.Protected.FtermBound
