import AdS5CFT4.SUSY.ThermalTripleEuclideanInverse
/-! Selected nonresonant physical energy packet on which a single
Hermitian operator is to be reconstructed from its measured thermal
two- and three-point dynamics. All energies are simple and every
nonzero ordered gap has a unique ordered pair. These are strong explicit
spectral assumptions, not claims for the complete CFT descendant
spectrum. -/
noncomputable section
namespace AdS5CFT4.SUSY.ThermalSourceTomography
open Real Complex Filter Set
open scoped Topology ComplexConjugate
open ThermalTriple (Source Triple reference)

structure Spectrum where
  energy:ℕ→ℝ
  nonnegative:∀i,0≤energy i
  simple:Function.Injective energy
  uniqueGap:∀i j k l:ℕ,i≠j→energy j-energy i=energy l-energy k→i=k ∧ j=l
  beta:ℝ
  beta_pos:0<beta
  finiteZ:Summable (fun i=>Real.exp (-beta*energy i))

structure Operator(S:Spectrum) where
  matrix:Source
  hermitian:∀i j,matrix j i=conj (matrix i j)
  ref:reference S.energy S.beta matrix
  anchor:∀i:ℕ,i≠0→matrix 0 i≠0

def partition(S:Spectrum):ℝ:=∑'i,Real.exp (-S.beta*S.energy i)

lemma partition_pos(S:Spectrum):0<partition S:=
  (Real.exp_pos (-S.beta*S.energy 0)).trans_le (S.finiteZ.le_tsum 0 (fun _ _=>(Real.exp_pos _).le))

lemma actual_pair_reference(S:Spectrum)(A:Operator S):
    Summable (fun p:ℕ×ℕ=>Real.exp (-S.beta*S.energy p.1)*‖A.matrix p.1 p.2‖^2):=by
  apply Summable.of_nonneg_of_le (fun _=>by positivity) ?_ A.ref
  intro p
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply Real.exp_le_exp.mpr
  have E:=mul_nonneg S.beta_pos.le (S.nonnegative p.1)
  linarith

def twoData(S:Spectrum)(A:Operator S):ThermalLehmann.Data where
  energy:=S.energy
  nonnegative:=S.nonnegative
  beta:=S.beta
  beta_pos:=S.beta_pos
  matrixElement:=fun p=>A.matrix p.1 p.2
  hermitian:=fun p=>A.hermitian p.2 p.1
  finiteZ:=S.finiteZ
  finiteReference:=actual_pair_reference S A

def threeData(S:Spectrum)(A:Operator S):ThermalTriple.Data where
  energy:=S.energy
  nonnegative:=S.nonnegative
  beta:=S.beta
  beta_pos:=S.beta_pos
  finiteZ:=S.finiteZ
  A:=A.matrix
  B:=A.matrix
  C:=A.matrix
  refA:=A.ref
  refB:=A.ref
  refC:=A.ref

theorem actual_pair_fiber(S:Spectrum)(A:Operator S)(i j:ℕ)(N:i≠j):
    ThermalLehmann.spectralMass (twoData S A) (S.energy j-S.energy i)=
      Real.exp (-S.beta*S.energy i)*‖A.matrix i j‖^2/partition S:=by
  let d:=twoData S A
  let p:ThermalLehmann.GapFiber d (S.energy j-S.energy i):=⟨(i,j),rfl⟩
  unfold ThermalLehmann.spectralMass
  rw [tsum_eq_single p]
  · rfl
  · intro q hq
    exfalso
    apply hq
    have R:=S.uniqueGap i j q.val.1 q.val.2 N q.property.symm
    apply Subtype.ext
    exact Prod.ext R.1.symm R.2.symm

theorem actual_triangle_fiber(S:Spectrum)(A:Operator S)(i j k:ℕ)(N:i≠j):
    ThermalTriple.rawSpectralWeight (threeData S A) (S.energy j-S.energy i) (S.energy k-S.energy j)=
      (Real.exp (-S.beta*S.energy i):ℂ)*A.matrix i j*A.matrix j k*A.matrix k i/(partition S:ℂ):=by
  let d:=threeData S A
  let p:ThermalTriple.Fiber d (S.energy j-S.energy i) (S.energy k-S.energy j):=
    ⟨(i,j,k),rfl,rfl⟩
  unfold ThermalTriple.rawSpectralWeight
  rw [tsum_eq_single p]
  · change (Real.exp (-S.beta*S.energy i):ℂ)*(A.matrix i j*A.matrix j k*A.matrix k i)/(partition S:ℂ)=_
    ring
  · intro q hq
    exfalso
    apply hq
    have R:=S.uniqueGap i j q.val.1 q.val.2.1 N q.property.1.symm
    have B:S.energy q.val.2.2-S.energy q.val.2.1=S.energy k-S.energy j:=q.property.2
    rw [←R.2] at B
    have K:q.val.2.2=k:=S.simple (by linarith)
    apply Subtype.ext
    exact Prod.ext R.1.symm (Prod.ext R.2.symm K)

#print axioms actual_pair_fiber
#print axioms actual_triangle_fiber
end AdS5CFT4.SUSY.ThermalSourceTomography
