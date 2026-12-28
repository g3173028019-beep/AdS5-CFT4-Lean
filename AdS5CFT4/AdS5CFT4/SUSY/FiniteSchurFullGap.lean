import AdS5CFT4.SUSY.FiniteSchurStateConnection
/-! Certified complementary gap implies a genuine gap in the
FULL physical spectrum around the constructed simple state.
Other spectral values lie outside the certified window; the
selected energy lies in its sharper interior. The selected
eigenline is checked in the original frame. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.FiniteSchur
variable {I:Type*}[Fintype I][DecidableEq I]

lemma actual_basis_eigen(H:HMat I)(h:H.IsHermitian)(i:Option I):
    H *ᵥ ⇑(h.eigenvectorBasis i)=(h.eigenvalues i:ℂ) • ⇑(h.eigenvectorBasis i):=by
  funext j
  have E:=congrFun (h.mulVec_eigenvectorBasis i) j
  change (H *ᵥ ⇑(h.eigenvectorBasis i)) j=(h.eigenvalues i:ℝ) • (h.eigenvectorBasis i) j at E
  change (H *ᵥ ⇑(h.eigenvectorBasis i)) j=(h.eigenvalues i:ℂ)*(h.eigenvectorBasis i) j
  simpa only [Complex.real_smul] using E

theorem actual_full_selected_gap(H:HMat I)(h:H.IsHermitian)(g x:ℝ)(hg:0<g)
    (G:∀i,g≤|seedEnergy H-compE H h i|)
    (C:∑i,couplingWeight (measuredCoupling H h) i≤g^2/16)
    (v:Option I→ℂ)(N:normVecSq v=1)(E:H *ᵥ v=(x:ℂ) • v)
    (W:x∈window (seedEnergy H) g):
    (∀i,h.eigenvalues i≠x→3*g/8≤|x-h.eigenvalues i|)∧
    (∀i,h.eigenvalues i=x→∃k:ℂ,⇑(h.eigenvectorBasis i)=k • v):=by
  obtain ⟨y,w,hy,inter,wn,we,sw,uniq⟩:=actual_finite_hermitian_isolation H h g hg G C
  have nz:v≠0:=by
    intro Z
    rw [Z] at N
    simp [normVecSq] at N
  obtain ⟨Q,k,F⟩:=uniq x W v nz E
  subst y
  constructor
  · intro i ne
    by_contra J
    have D:|x-h.eigenvalues i|<3*g/8:=lt_of_not_ge J
    have A:=abs_sub_le (h.eigenvalues i) x (seedEnergy H)
    rw [abs_sub_comm (h.eigenvalues i) x] at A
    have B:|h.eigenvalues i-seedEnergy H|≤g/2:=by linarith
    have O:h.eigenvalues i∈window (seedEnergy H) g:=by
      obtain ⟨L,R⟩:=abs_le.mp B
      exact ⟨by linarith,by linarith⟩
    exact ne (uniq _ O _ (eigenvector_nonzero H h i) (actual_basis_eigen H h i)).1
  · intro i Eq
    have W':h.eigenvalues i∈window (seedEnergy H) g:=Eq.symm ▸ W
    obtain ⟨_,p,L⟩:=uniq _ W' _ (eigenvector_nonzero H h i) (actual_basis_eigen H h i)
    have kn:k≠0:=by
      intro Z
      apply nz
      rw [F,Z,zero_smul]
    refine ⟨p/k,?_⟩
    rw [L,F,smul_smul]
    congr 1
    field_simp

#print axioms actual_full_selected_gap
end AdS5CFT4.SUSY.FiniteSchur
