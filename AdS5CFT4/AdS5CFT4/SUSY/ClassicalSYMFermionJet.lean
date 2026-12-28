import AdS5CFT4.SUSY.ClassicalSYMFermionAction
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-! Genuine degree-two Grassmann coefficient readout of the
gaugino boundary term. The actual coefficientwise spacetime
derivation acts on the R-valued odd coefficients, leaving the
exterior generators fixed. Two literal contractions read the
antisymmetrized coefficient, so the product rule is verified
on each such boundary coefficient rather than treating odd
entries as commuting functions. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.ClassicalSYM
open IIBSpin AdS5CFT4.Gauge
variable {R:Type*}[CommRing R][Algebra ℂ R]{K:Type*}{N:ℕ}

abbrev CoeffOdd(R K:Type*):=K→R
def augment:Grass R (CoeffOdd R K)→ₐ[R]R:=
 ExteriorAlgebra.lift R ⟨0,by intro v;simp⟩
def read2(a b:K):Grass R (CoeffOdd R K)→ₗ[R]R:=
 augment.toLinearMap.comp ((CliffordAlgebra.contractLeft (LinearMap.proj b)).comp
   (CliffordAlgebra.contractLeft (LinearMap.proj a)))

lemma read2_wedge(a b:K)(x y:CoeffOdd R K):
 read2 a b (ExteriorAlgebra.ι R x*ExteriorAlgebra.ι R y)=x a*y b-x b*y a:=by
 unfold read2
 simp only [LinearMap.comp_apply,AlgHom.toLinearMap_apply]
 change augment (CliffordAlgebra.contractLeft (LinearMap.proj b)
    (CliffordAlgebra.contractLeft (LinearMap.proj a)
      (CliffordAlgebra.ι _ x*CliffordAlgebra.ι _ y)))=_
 rw [CliffordAlgebra.contractLeft_ι_mul,CliffordAlgebra.contractLeft_ι]
 simp [CliffordAlgebra.contractLeft_ι,augment,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,smul_smul,LinearMap.proj_apply]
 ring

def jetOdd(p:Chart R)(μ:Space)(X:OddColor N (CoeffOdd R K)):OddColor N (CoeffOdd R K):=
 fun i j a=>p.partialD μ (X i j a)
def jetSpin(p:Chart R)(μ:Space)(X:OddSpin N (CoeffOdd R K)):OddSpin N (CoeffOdd R K):=
 fun s=>jetOdd p μ (X s)
def reducedJet(p:Chart R)(X:OddSpin N (CoeffOdd R K)):FermionJet N (CoeffOdd R K):=
 fun i=>Sum.elim (fun μ=>jetSpin p μ X) (fun _=>0) (labelEquiv i)

theorem color_read_product(p:Chart R)(μ:Space)(a b:K)(X Y:OddColor N (CoeffOdd R K)):
 p.partialD μ (read2 a b (oddTrace (R:=R) X Y))=
 read2 a b (oddTrace (jetOdd p μ X) Y)+read2 a b (oddTrace X (jetOdd p μ Y)):=by
 simp only [oddTrace,Matrix.trace,Matrix.diag,Matrix.mul_apply,oddEmbed,map_sum,read2_wedge,jetOdd]
 simp only [map_sub,p.leibniz,Finset.sum_sub_distrib,Finset.sum_add_distrib]
 abel

lemma spin_read_product(p:Chart R)(μ:Space)(a b:K)(A:SpinMat R)
 (hA:∀i j,p.partialD μ (A i j)=0)(X Y:OddSpin N (CoeffOdd R K)):
 p.partialD μ (read2 a b (spinPair A X Y))=
 read2 a b (spinPair A (jetSpin p μ X) Y)+read2 a b (spinPair A X (jetSpin p μ Y)):=by
 simp only [spinPair,map_sum,map_smul,smul_eq_mul,p.leibniz,hA,zero_mul,zero_add,color_read_product,jetSpin,mul_add,
   Finset.sum_add_distrib]

lemma kinetic_read_product(p:Chart R)(μ:Space)(a b:K)(i:I10)
 (const:∀z:ℂ,p.partialD μ (algebraMap ℂ R z)=0)(X Y:OddSpin N (CoeffOdd R K)):
 p.partialD μ (read2 a b (kineticPair i X Y))=
 read2 a b (kineticPair i (jetSpin p μ X) Y)+read2 a b (kineticPair i X (jetSpin p μ Y)):=
 spin_read_product p μ a b (kineticCoeff R i) (fun _ _=>const _) X Y

lemma kinetic_zero_left(i:I10)(X:OddSpin N (CoeffOdd R K)):kineticPair (R:=R) i 0 X=0:=by
 simp [kineticPair,spinPair,oddTrace,oddEmbed]
lemma kinetic_zero_right(i:I10)(X:OddSpin N (CoeffOdd R K)):kineticPair (R:=R) i X 0=0:=by
 simp [kineticPair,spinPair,oddTrace,oddEmbed]

theorem physical_boundary_read(p:Chart R)(a b:K)(X Y:OddSpin N (CoeffOdd R K))
 (const:∀μ z,p.partialD μ (algebraMap ℂ R z)=0):
 read2 a b (boundaryJet X Y (reducedJet p X) (reducedJet p Y))=
 ∑μ:Space,p.partialD μ (read2 a b (kineticPair (labelEquiv.symm (.inl μ)) X Y)):=by
 unfold boundaryJet
 rw [map_sum]
 have E:=Equiv.sum_comp labelEquiv
   (fun l:Label=>read2 a b
     (kineticPair (labelEquiv.symm l) (Sum.elim (fun μ=>jetSpin p μ X) (fun _=>0) l) Y+
      kineticPair (labelEquiv.symm l) X (Sum.elim (fun μ=>jetSpin p μ Y) (fun _=>0) l)))
 have H: (∑i:I10,read2 a b (kineticPair i (reducedJet p X i) Y+kineticPair i X (reducedJet p Y i)))=
    ∑l:Label,read2 a b (kineticPair (labelEquiv.symm l) (Sum.elim (fun μ=>jetSpin p μ X) (fun _=>0) l) Y+
      kineticPair (labelEquiv.symm l) X (Sum.elim (fun μ=>jetSpin p μ Y) (fun _=>0) l)):=by
  simpa [reducedJet] using E
 rw [H,Fintype.sum_sum_type]
 simp only [Sum.elim_inl,Sum.elim_inr,kinetic_zero_left,kinetic_zero_right,add_zero,map_zero,Finset.sum_const_zero]
 apply Finset.sum_congr rfl
 intro μ hμ
 rw [map_add,kinetic_read_product p μ a b _ (const μ)]

theorem polynomial_boundary_read(a b:K)(X Y:OddSpin N (CoeffOdd (MvPolynomial Space ℂ) K)):
 read2 a b (boundaryJet X Y (reducedJet (polynomialChart ℂ) X) (reducedJet (polynomialChart ℂ) Y))=
 ∑μ:Space,MvPolynomial.pderiv μ (read2 a b (kineticPair (labelEquiv.symm (.inl μ)) X Y)):=by
 apply physical_boundary_read
 intro μ z
 change MvPolynomial.pderiv μ (MvPolynomial.C z)=0
 simp

theorem actual_yukawa_split(p:Chart R)(B:Connection N R)(Y:ScalarLabel→Colour N R)
 (ψ:OddSpin N (CoeffOdd R K)):
 density (pack B Y) ψ (reducedJet p ψ)=half R • (
 (∑μ:Space,kineticPair (labelEquiv.symm (.inl μ)) ψ
    (jetSpin p μ ψ+adjointOdd (B μ) ψ))+
 (∑a:ScalarLabel,kineticPair (labelEquiv.symm (.inr a)) ψ (adjointOdd (Y a) ψ))) :=by
 unfold density covJet reducedJet
 apply congrArg (fun z:Grass R (CoeffOdd R K)=>half R • z)
 have E:=Equiv.sum_comp labelEquiv
   (fun l:Label=>kineticPair (R:=R) (labelEquiv.symm l) ψ
     (Sum.elim (fun μ=>jetSpin p μ ψ) (fun _=>0) l+adjointOdd (pack B Y l) ψ))
 rw [Fintype.sum_sum_type] at E
 simpa [pack] using E

#print axioms actual_yukawa_split
#print axioms read2_wedge
#print axioms polynomial_boundary_read
end AdS5CFT4.SUSY.ClassicalSYM
