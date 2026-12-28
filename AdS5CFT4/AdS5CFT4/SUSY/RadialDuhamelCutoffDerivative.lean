import AdS5CFT4.SUSY.RadialDuhamelSmearedPhysicalCut
/-! Actual finite cutoff derivative of the literal radial
transfer for an affine physical first marginal jet.
Its value is the previously verified finite cutoff insertion.
This local model does NOT assert a particular full interacting
Hamiltonian path away from the selected coupling; any actual
path with the same first jet has exactly the same derivative. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialDuhamel
open NormedSpace BigOperators Matrix Filter FiniteSchur
open scoped Matrix.Norms.Operator Topology
variable {I:Type*}[Fintype I][DecidableEq I]

theorem actual_fixed_mixed_derivative(Q:ℝ→HMat I)(D:HMat I)(u v:Option I→ℂ)(t:ℝ)
    (H:HasDerivAt Q D t):
    HasDerivAt (fun s=>mixedRead u (Q s) v) (mixedRead u D v) t:=by
  have A(i j:Option I):HasDerivAt (fun s=>Q s i j) (D i j) t:=
    (transferEntryCLM i j).hasFDerivAt.comp_hasDerivAt t H
  have V:=HasDerivAt.sum (u:=Finset.univ) (fun i _=>HasDerivAt.sum (u:=Finset.univ)
    (fun j _=>((A i j).const_mul (star (u i))).mul_const (v j)))
  unfold mixedRead overlap
  convert V using 1
  · funext s
    simp only [dotProduct,Matrix.mulVec,Pi.star_apply,Finset.sum_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _
    ring
  · simp only [dotProduct,Matrix.mulVec,Pi.star_apply,Finset.mul_sum]
    ring_nf

def cutAffinePath(s:Finset ℕ)(E:ℕ→ℝ)(C:ℕ→ℕ→ℂ)(a t:ℝ):HMat (CutIndex s):=
  realEnergyMatrix (cutEnergy s E a)+t • marginalMatrix (cutSource s C)

lemma actual_cut_affine_entry(s:Finset ℕ)(E:ℕ→ℝ)(C:ℕ→ℕ→ℂ)(a t:ℝ)(i j:Option (CutIndex s)):
    HasDerivAt (fun u=>cutAffinePath s E C a u i j) (marginalMatrix (cutSource s C) i j) t:=by
  have D:=((hasDerivAt_id t).ofReal_comp).mul_const (marginalMatrix (cutSource s C) i j)
  have J:=D.const_add (realEnergyMatrix (cutEnergy s E a) i j)
  unfold cutAffinePath
  simpa only [Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,id_eq,Complex.ofReal_one,one_mul] using J

theorem actual_cut_affine_hermitian(s:Finset ℕ)(E:ℕ→ℝ)(C:ℕ→ℕ→ℂ)(a t:ℝ)
    (H:∀i j,star (C i j)=C j i):(cutAffinePath s E C a t).IsHermitian:=by
  have A:star (realEnergyMatrix (cutEnergy s E a))=realEnergyMatrix (cutEnergy s E a):=by
    unfold realEnergyMatrix
    ext i j
    by_cases J:i=j
    · subst j;simp [Matrix.star_apply,Complex.star_def]
    · simp [Matrix.star_apply,Matrix.diagonal_apply,J,Ne.symm J]
  have B:star (cutSource s C)=cutSource s C:=by
    ext i j
    cases i <;>cases j <;>simp [Matrix.star_apply,cutSource,H]
  unfold cutAffinePath
  change star (_+_) = _+_
  rw [actual_marginal_matrix_real,star_add,A,star_smul,star_smul,B]
  simp

def cutPhysicalTransfer(s:Finset ℕ)(E:ℕ→ℝ)(C:ℕ→ℕ→ℂ)(u v:ℕ→ℂ)(σ τ a t:ℝ):ℂ:=
  mixedRead (cutVector s E σ u) (physicalRadial (cutAffinePath s E C a) τ t) (cutVector s E σ v)

theorem actual_cut_physical_transfer_derivative(s:Finset ℕ)(E:ℕ→ℝ)(C:ℕ→ℕ→ℂ)(u v:ℕ→ℂ)(σ τ a:ℝ):
    HasDerivAt (cutPhysicalTransfer s E C u v σ τ a) (cutPhysicalInsertion s E C u v σ τ a) 0:=by
  have J:=actual_radial_marginal_derivative (cutAffinePath s E C a) (cutSource s C) τ 0
    (actual_cut_affine_entry s E C a 0)
  have D:=actual_fixed_mixed_derivative _ _ (cutVector s E σ u) (cutVector s E σ v) 0 J
  unfold cutPhysicalTransfer cutPhysicalInsertion
  simpa only [cutAffinePath,zero_smul,add_zero] using D

theorem actual_cut_derivative_limit(E:ℕ→ℝ)(C:ℕ→ℕ→ℂ)(u v:ℕ→ℂ)(σ τ a:ℝ)
    (hτ:0≤τ)(G:∀i,a≤E i)
    (SU:Summable (fun i=>Complex.normSq (u i)))
    (SV:Summable (fun i=>Complex.normSq (v i)))
    (SC:Summable (fun p:ℕ×ℕ=>Complex.normSq (smearSource E σ C p.1 p.2))):
    Tendsto (fun s:Finset ℕ=>deriv (cutPhysicalTransfer s E C u v σ τ a) 0) atTop
      (𝓝 (∑'p:ℕ×ℕ,smearedPair E C u v σ τ p)):=by
  simp_rw [(actual_cut_physical_transfer_derivative _ E C u v σ τ a).deriv]
  exact actual_cut_physical_smeared_limit E C u v σ τ a hτ G SU SV SC

#print axioms actual_cut_physical_transfer_derivative
#print axioms actual_cut_derivative_limit
end AdS5CFT4.SUSY.RadialDuhamel
