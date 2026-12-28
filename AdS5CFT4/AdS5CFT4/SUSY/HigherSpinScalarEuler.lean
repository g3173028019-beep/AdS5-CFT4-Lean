import AdS5CFT4.SUSY.HigherSpinScalarDivergence
/-! Read the actual interacting N=4 scalar Euler equation in a
constant complex internal polarization. The source S represents
the original scalar Euler RHS (zero in the consistent bosonic
truncation; gaugino source separately supplied by the full action).
No Yang-Mills gauge equation is needed to identify this operator. -/
namespace AdS5CFT4.SUSY.HigherSpinScalar
open AdS5CFT4.Gauge BigOperators
variable {R:Type*}[CommRing R]{N:ℕ}
def polarized(u:ScalarLabel→R)(Y:ScalarLabel→Colour N R):Colour N R:=∑i:ScalarLabel,u i • Y i
def polarizationTensor(u:ScalarLabel→R)(i j:ScalarLabel):R:=u i*u j
theorem actual_R_trace(u:ScalarLabel→R)(hu:∑i:ScalarLabel,u i^2=0):
 (∑i:ScalarLabel,polarizationTensor u i i)=0:=by simpa [polarizationTensor,pow_two] using hu
lemma cov_const(p:Chart R)(B:Connection N R)(μ:Space)(a:R)(ha:∀ν,p.partialD ν a=0)(X:Colour N R):
 cov p B μ (a • X)=a • cov p B μ X:=by
 exact coupled_smul_const p (pack B (fun _=>0)) (.inl μ) a ha X
lemma cov_sum(p:Chart R)(B:Connection N R)(μ:Space){ι:Type*}[Fintype ι](X:ι→Colour N R):
 cov p B μ (∑i:ι,X i)=∑i:ι,cov p B μ (X i):=by
 simp only [cov,bracket,map_sum,Finset.mul_sum,Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
lemma cov_polarized(p:Chart R)(B:Connection N R)(u:ScalarLabel→R)
 (H:∀μ i,p.partialD μ (u i)=0)(Y:ScalarLabel→Colour N R)(μ:Space):
 cov p B μ (polarized u Y)=polarized u (fun i=>cov p B μ (Y i)):=by
 unfold polarized
 rw [cov_sum]
 simp_rw [cov_const p B μ _ (fun ν=>H ν _)]
theorem actual_D2_polarized(p:Chart R)(B:Connection N R)(u:ScalarLabel→R)
 (H:∀μ i,p.partialD μ (u i)=0)(Y:ScalarLabel→Colour N R):
 D2 p B (polarized u Y)=polarized u (fun i=>D2 p B (Y i)):=by
 unfold D2
 simp_rw [cov_polarized _ _ _ H]
 unfold polarized
 simp_rw [Finset.smul_sum]
 exact Finset.sum_comm
lemma bracket_const(X Y:Colour N R)(a:R):bracket X (a • Y)=a • bracket X Y:=by
 simp [bracket,Matrix.mul_smul,Matrix.smul_mul,smul_sub]
lemma bracket_sum(X:Colour N R){ι:Type*}[Fintype ι](Y:ι→Colour N R):
 bracket X (∑i:ι,Y i)=∑i:ι,bracket X (Y i):=by
 simp [bracket,Finset.mul_sum,Finset.sum_mul,Finset.sum_sub_distrib]
def scalarPotential(Y:ScalarLabel→Colour N R)(X:Colour N R):Colour N R:=
 ∑j:ScalarLabel,bracket (Y j) (bracket (Y j) X)
theorem actual_potential_polarized(Y:ScalarLabel→Colour N R)(u:ScalarLabel→R):
 scalarPotential Y (polarized u Y)=polarized u (fun i=>scalarPotential Y (Y i)):=by
 unfold scalarPotential polarized
 simp_rw [bracket_sum,bracket_const,Finset.smul_sum]
 exact Finset.sum_comm
def rhs(Y S:ScalarLabel→Colour N R)(u:ScalarLabel→R):Colour N R:=
 polarized u S-scalarPotential Y (polarized u Y)
theorem actual_scalar_Euler_read(p:Chart R)(B:Connection N R)(u:ScalarLabel→R)
 (H:∀μ i,p.partialD μ (u i)=0)(Y S:ScalarLabel→Colour N R)
 (he:∀i,euler p (weight euclidWeight) (pack B Y) (.inr i)=S i):
 D2 p B (polarized u Y)=rhs Y S u:=by
 have O(i:ScalarLabel):D2 p B (Y i)+scalarPotential Y (Y i)=S i:=by
  have E:=he i
  rw [euler_scalar] at E
  simpa [euclidWeight,D2,scalarPotential] using E
 have A:polarized u S=polarized u (fun i=>D2 p B (Y i)+scalarPotential Y (Y i)):=by
  congr 1
  funext i
  exact (O i).symm
 rw [rhs,A,actual_potential_polarized,actual_D2_polarized _ _ _ H]
 simp [polarized,smul_add,Finset.sum_add_distrib]
/-- Unlike total stress conservation, the tracefree scalar current
breaks by the actual scalar Euler source, its derivative, and a
genuine nonabelian curvature force. -/
theorem actual_EOM_divergence(p:Chart R)(B:Connection N R)(u:ScalarLabel→R)
 (H:∀μ i,p.partialD μ (u i)=0)(Y S:ScalarLabel→Colour N R)
 (he:∀i,euler p (weight euclidWeight) (pack B Y) (.inr i)=S i)(ν:Space):
 let X:=polarized u Y
 let J:=rhs Y S u
 (∑μ:Space,p.partialD μ (current24 p B X μ ν))=
 18*pair J (cov p B ν X)-6*pair X (cov p B ν J)+24*curvatureForce p B X ν:=by
 dsimp only
 rw [actual_divergence,actual_scalar_Euler_read p B u H Y S he]
#print axioms actual_R_trace
#print axioms actual_D2_polarized
#print axioms actual_potential_polarized
#print axioms actual_scalar_Euler_read
#print axioms actual_EOM_divergence
end AdS5CFT4.SUSY.HigherSpinScalar
