import AdS5CFT4.Perturbative.QSCCoefficientLaurentBox

/-! Truncation minima of the true continuum loss.
Because finite-degree arrays are dense in the actual
compact infinite coefficient box and the same physical
mixed Q family is continuous, minimizing the bounded
finite-polynomial subproblems converges monotonically
to the actual infinite-Laurent optimum. No numerical
zero or interchange of unrelated Q branches is assumed. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Set Filter
open scoped PiCountable Topology

variable {glo ghi dlo dhi:ℝ}{M:ℕ  →  ℝ}

structure BoxOptimum(F:KonishiCoeffBox glo ghi dlo dhi M  →  ℝ)(N:∀n,0≤M n) where
  full:KonishiCoeffBox glo ghi dlo dhi M
  finite:ℕ  →  KonishiCoeffBox glo ghi dlo dhi M
  fullMin:∀p,F full≤F p
  finiteMin:∀L p,F (coeffTruncate N L (finite L))≤F (coeffTruncate N L p)

def BoxOptimum.fullValue {F:KonishiCoeffBox glo ghi dlo dhi M  →  ℝ}{N:∀n,0≤M n}(O:BoxOptimum F N):ℝ:=F O.full
def BoxOptimum.finiteValue {F:KonishiCoeffBox glo ghi dlo dhi M  →  ℝ}{N:∀n,0≤M n}(O:BoxOptimum F N)(L:ℕ):ℝ:=
  F (coeffTruncate N L (O.finite L))

theorem coefficient_box_optimum (F:KonishiCoeffBox glo ghi dlo dhi M  →  ℝ)(C:Continuous F)
    (N:∀n,0≤M n)(NE:Nonempty (KonishiCoeffBox glo ghi dlo dhi M)):Nonempty (BoxOptimum F N):=by
  obtain ⟨x0⟩:=NE
  have U:(Set.univ:Set (KonishiCoeffBox glo ghi dlo dhi M)).Nonempty:=⟨x0,Set.mem_univ _⟩
  obtain ⟨x,_,HX⟩:=isCompact_univ.exists_isMinOn U C.continuousOn
  have A(L:ℕ):∃p:KonishiCoeffBox glo ghi dlo dhi M,∀q,F (coeffTruncate N L p)≤F (coeffTruncate N L q):=by
    have C0:Continuous (fun q:KonishiCoeffBox glo ghi dlo dhi M => F (coeffTruncate N L q)):=
      C.comp (coeff_truncate_cont N L)
    obtain ⟨p,_,H⟩:=isCompact_univ.exists_isMinOn U C0.continuousOn
    exact ⟨p,fun q => H (Set.mem_univ q)⟩
  choose p HP using A
  exact ⟨⟨x,p,fun q => HX (Set.mem_univ q),HP⟩⟩

theorem BoxOptimum.finite_antitone {F:KonishiCoeffBox glo ghi dlo dhi M  →  ℝ}{N:∀n,0≤M n}(O:BoxOptimum F N):
    Antitone O.finiteValue:=by
  intro L K H
  have A:=O.finiteMin K (coeffTruncate N L (O.finite L))
  rw [coeff_truncate_exact_subset N L K H] at A
  exact A

theorem BoxOptimum.finite_tendsto {F:KonishiCoeffBox glo ghi dlo dhi M  →  ℝ}{N:∀n,0≤M n}(O:BoxOptimum F N)
    (C:Continuous F):Tendsto O.finiteValue atTop (𝓝 O.fullValue):=by
  have U:Tendsto (fun L:ℕ => F (coeffTruncate N L O.full)) atTop (𝓝 (F O.full)):=
    C.continuousAt.tendsto.comp (coeff_truncate_tendsto N O.full)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds U
  · exact Eventually.of_forall (fun L => O.fullMin (coeffTruncate N L (O.finite L)))
  · exact Eventually.of_forall (fun L => O.finiteMin L O.full)

#print axioms coefficient_box_optimum
#print axioms BoxOptimum.finite_antitone
#print axioms BoxOptimum.finite_tendsto
end AdS5CFT4.Perturbative.QSC.MixedQ
