import AdS5CFT4.SUSY.RadialDuhamelSmearedCutoff
import AdS5CFT4.SUSY.RadialDuhamelLiteralDiagonal
/-! The convergent countable smeared pair sum is the limit of
actual finite diagonal measured physical Duhamel insertions,
not an independently postulated sequence of spectral sums.
Each cutoff uses the literal selected energy entries and
source matrix; the optional dummy slot has exactly zero
source and wavefunction and contributes nothing. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialDuhamel
open BigOperators Matrix Finset Filter FiniteSchur
open scoped Topology Matrix.Norms.Operator

abbrev CutIndex(s:Finset ℕ):= {i:ℕ//i∈s}

def cutEnergy(s:Finset ℕ)(E:ℕ→ℝ)(a:ℝ):Option (CutIndex s)→ℝ
  | none => a
  | some i => E i

def cutSource(s:Finset ℕ)(C:ℕ→ℕ→ℂ):HMat (CutIndex s)
  | some i,some j=>C i j
  | _,_=>0

def cutVector(s:Finset ℕ)(E:ℕ→ℝ)(σ:ℝ)(u:ℕ→ℂ):Option (CutIndex s)→ℂ
  | none=>0
  | some i=>smearVector E σ u i

def cutPhysicalInsertion(s:Finset ℕ)(E:ℕ→ℝ)(C:ℕ→ℕ→ℂ)(u v:ℕ→ℂ)(σ τ a:ℝ):ℂ:=
  mixedRead (cutVector s E σ u)
    ((2*Real.pi^2*τ:ℝ) • insert (-τ • realEnergyMatrix (cutEnergy s E a))
      (cutSource s C) (-τ • realEnergyMatrix (cutEnergy s E a))) (cutVector s E σ v)

theorem actual_cut_physical_pair_read(s:Finset ℕ)(E:ℕ→ℝ)(C:ℕ→ℕ→ℂ)(u v:ℕ→ℂ)(σ τ a:ℝ):
    cutPhysicalInsertion s E C u v σ τ a=
      ∑i∈s,∑j∈s,smearedPair E C u v σ τ (i,j):=by
  unfold cutPhysicalInsertion
  rw [actual_diagonal_physical_pair]
  simp only [Fintype.sum_option,cutVector,cutEnergy,cutSource,star_zero,zero_mul,mul_zero,
    sum_const_zero,zero_add]
  change (∑i:CutIndex s,∑j:CutIndex s,smearedPair E C u v σ τ (i,j))=_
  have Q(i:CutIndex s):∑j:CutIndex s,smearedPair E C u v σ τ (i,j)=
      ∑j∈s,smearedPair E C u v σ τ (i,j):=
    (Finset.sum_subtype s (fun j=>Iff.rfl) (fun j=>smearedPair E C u v σ τ (i,j))).symm
  simp_rw [Q]
  exact (Finset.sum_subtype s (fun i=>Iff.rfl)
    (fun i=>∑j∈s,smearedPair E C u v σ τ (i,j))).symm

theorem actual_cut_physical_smeared_limit(E:ℕ→ℝ)(C:ℕ→ℕ→ℂ)(u v:ℕ→ℂ)(σ τ a:ℝ)
    (hτ:0≤τ)(G:∀i,a≤E i)
    (SU:Summable (fun i=>Complex.normSq (u i)))
    (SV:Summable (fun i=>Complex.normSq (v i)))
    (SC:Summable (fun p:ℕ×ℕ=>Complex.normSq (smearSource E σ C p.1 p.2))):
    Tendsto (fun s:Finset ℕ=>cutPhysicalInsertion s E C u v σ τ a) atTop
      (𝓝 (∑'p:ℕ×ℕ,smearedPair E C u v σ τ p)):=by
  simp_rw [actual_cut_physical_pair_read]
  exact actual_smeared_pair_cutoff E C u v σ τ a hτ G SU SV SC

#print axioms actual_cut_physical_pair_read
#print axioms actual_cut_physical_smeared_limit
end AdS5CFT4.SUSY.RadialDuhamel
