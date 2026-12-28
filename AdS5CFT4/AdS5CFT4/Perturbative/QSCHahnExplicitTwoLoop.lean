import AdS5CFT4.Perturbative.QSCHahnDeformationJets
import AdS5CFT4.Perturbative.QSCHahnTwoLoopFiniteReadout
/-! Explicit deformation-jet solution of the genuine NLO Baxter
equation for every positive even spin. B is parametrized by η=δ²,
so the actual quadratic δ coefficient is its first η derivative.
Reflecting B yields the other source term; homogeneous top-degree
normalization is fixed by the actual leading coefficient, then
the earlier independent lowerSolve uniqueness identifies the result. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.Hahn
open Complex Polynomial Finset Filter
open scoped Topology Asymptotics

theorem quadratic_B_jet(S:ℕ)(x:ℂ):
    (fun z:ℂ=>deformF 0 1 (z^2) S x-f S x-z^2*deformJet 0 1 S x)
      =o[𝓝 0] (fun z:ℂ=>z^2):=by
  have H: Tendsto (fun z:ℂ=>z^2) (𝓝 0) (𝓝 0):=by
    have C:ContinuousAt (fun z:ℂ=>z^2) 0:=by fun_prop
    simpa using C.tendsto
  simpa [deformF_zero,Function.comp_def,smul_eq_mul] using
    (deform_hasDeriv 0 1 S x).isLittleO.comp_tendsto H

def jetPoly(d e:ℂ)(S:ℕ):Polynomial ℂ:=
  ∑ n∈range (S+1),C (coefficient S n*weightJet d e S n)*risingPoly n

theorem jet_eval(d e:ℂ)(S:ℕ)(x:ℂ):(jetPoly d e S).eval x=deformJet d e S x:=by
  simp [jetPoly,deformJet,eval_finsetSum,rising_eval]

theorem jet_degree(d e:ℂ)(S:ℕ):(jetPoly d e S).natDegree≤S:=by
  unfold jetPoly
  apply natDegree_sum_le_of_forall_le
  intro n hn
  refine (natDegree_C_mul_le _ _).trans ?_
  rw [(rising_monic_degree n).2]
  exact Nat.le_of_lt_succ (mem_range.mp hn)

theorem jet_top(d e:ℂ)(S:ℕ):(jetPoly d e S).coeff S=
    coefficient S S*weightJet d e S S:=by
  rw [jetPoly,finsetSum_coeff,sum_eq_single S]
  · have H:=(rising_monic_degree S).1.coeff_natDegree
    rw [(rising_monic_degree S).2] at H
    rw [coeff_C_mul,H,mul_one]
  · intro n hn hN
    rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt (by
      rw [(rising_monic_degree n).2];have :=mem_range.mp hn;omega),mul_zero]
  · intro h
    exact False.elim (h (mem_range.mpr (by omega)))

theorem base_top(S:ℕ):(fPoly S).coeff S=coefficient S S:=by
  rw [fPoly,finsetSum_coeff,sum_eq_single S]
  · have H:=(rising_monic_degree S).1.coeff_natDegree
    rw [(rising_monic_degree S).2] at H
    rw [coeff_C_mul,H,mul_one]
  · intro n hn hN
    rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt (by
      rw [(rising_monic_degree n).2];have :=mem_range.mp hn;omega),mul_zero]
  · intro h
    exact False.elim (h (mem_range.mpr (by omega)))

theorem reflect_top(p:Polynomial ℂ)(S:ℕ)(hp:p.natDegree≤S):
    (p.comp (C 1-X)).coeff S=(-1:ℂ)^S*p.coeff S:=by
  by_cases H:p.natDegree=S
  · have K:(p.comp (C 1-X)).natDegree=S:=by rw [natDegree_comp,one_minus_degree,mul_one,H]
    rw [←K,coeff_natDegree,leadingCoeff_comp (by rw [one_minus_degree];decide),
      one_minus_lc,H,K,←H,coeff_natDegree]
    ring
  · have N:p.natDegree<S:=lt_of_le_of_ne hp H
    have T:(p.comp (C 1-X)).natDegree<S:=by
      rw [natDegree_comp,one_minus_degree,mul_one];exact N
    rw [coeff_eq_zero_of_natDegree_lt T,coeff_eq_zero_of_natDegree_lt N,mul_zero]

theorem jet_shift(d e:ℂ)(S:ℕ)(x:ℂ):
    shiftOp S (jetPoly d e S) x=
      d*(crossOp (f S) x-2*(S:ℂ)*f S x)-e*backwardOp (f S) x:=by
  unfold shiftOp
  simp_rw [jet_eval]
  exact actual_jet_difference d e S x

def deformationRaw (M:ℕ):Polynomial ℂ:=
  C (halfGamma (2*M))*jetPoly 1 0 (2*M)-
    C 2*jetPoly 0 1 (2*M)-C 2*(jetPoly 0 1 (2*M)).comp (C 1-X)

def topNorm (M:ℕ):ℂ:=
  -halfGamma (2*M)*weightJet 1 0 (2*M) (2*M)+
       4*weightJet 0 1 (2*M) (2*M)

def explicitNLO (M:ℕ):Polynomial ℂ:=
  deformationRaw M+C (topNorm M)*fPoly (2*M)

theorem raw_source(M:ℕ)(x:ℂ):
    shiftOp (2*M) (deformationRaw M) x=sourceF (2*M) (halfGamma (2*M)) x:=by
  unfold deformationRaw
  rw [shift_sub,shift_sub,shift_scale,shift_scale,shift_scale,shift_reflect,
    jet_shift,jet_shift,jet_shift]
  have R(y:ℂ):f (2*M) (1-y)=f (2*M) y:=by rw [reflection,sign_even,one_mul]
  unfold sourceF crossOp backwardOp
  rw [R x,show 1-x-1=1-(x+1) by ring,R (x+1)]
  ring

theorem raw_degree(M:ℕ):(deformationRaw M).natDegree≤2*M:=by
  unfold deformationRaw
  apply le_trans (natDegree_sub_le _ _)
  apply max_le
  · apply le_trans (natDegree_sub_le _ _)
    apply max_le
    · exact (natDegree_C_mul_le _ _).trans (jet_degree 1 0 _)
    · exact (natDegree_C_mul_le _ _).trans (jet_degree 0 1 _)
  · apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_comp,one_minus_degree,mul_one]
    exact jet_degree 0 1 _

theorem explicit_top_zero(M:ℕ):(explicitNLO M).coeff (2*M)=0:=by
  unfold explicitNLO deformationRaw
  simp only [coeff_add,coeff_sub,coeff_C_mul]
  rw [reflect_top _ _ (jet_degree 0 1 _),jet_top,jet_top,base_top,sign_even,one_mul]
  unfold topNorm
  ring

theorem explicit_lower {M:ℕ}(h:0<M):(explicitNLO M).natDegree<2*M:=by
  have A:(explicitNLO M).natDegree≤2*M:=by
    unfold explicitNLO
    apply le_trans (natDegree_add_le _ _)
    exact max_le (raw_degree M) ((natDegree_C_mul_le _ _).trans (by rw [degree]))
  by_cases Z:explicitNLO M=0
  · simp [Z];omega
  · apply lt_of_le_of_ne A
    intro Q
    have H:=explicit_top_zero M
    rw [←Q,coeff_natDegree] at H
    exact Z (leadingCoeff_eq_zero.mp H)

theorem explicit_source(M:ℕ)(x:ℂ):
    shiftOp (2*M) (explicitNLO M) x=sourceF (2*M) (halfGamma (2*M)) x:=by
  unfold explicitNLO
  rw [shift_add,shift_scale,raw_source,shift_hahn]
  simp [hgap]

theorem actual_explicit_NLO {M:ℕ}(h:0<M):explicitNLO M=nloPoly M:=by
  have H:=nlo_spec h
  apply lower_solution_unique (explicit_lower h) (H.1.trans_lt (by omega))
  intro x
  rw [explicit_source,H.2]

end AdS5CFT4.Perturbative.QSC.Hahn
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.quadratic_B_jet
#print axioms AdS5CFT4.Perturbative.QSC.Hahn.actual_explicit_NLO
