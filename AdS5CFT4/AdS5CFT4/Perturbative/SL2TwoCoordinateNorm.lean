import AdS5CFT4.Perturbative.SL2TwoCoordinateGram
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! Exact norm of the arbitrary-length two-derivative noncompact
coordinate eigenstate in the actual measured divided-jet Fock
basis. The unordered-pair count includes coincident derivatives
once, and the cyclic finite cosine sum is evaluated exactly. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2.TwoCoordinate
open Real Finset
open AdS5CFT4.Perturbative.SL2.GeneralABA
set_option backward.isDefEq.respectTransparency false

theorem sym2_diag_sum{α:Type*}[Fintype α][DecidableEq α](f:Sym2 α→ℝ):
    (∑z:Sym2 α,if z.IsDiag then f z else 0)=∑i:α,f (Sym2.diag i):=by
  classical
  rw [←Finset.sum_filter]
  change (∑z∈univ.filter Sym2.IsDiag,f z)=_
  rw [←Finset.sum_subtype_eq_sum_filter]
  simp only [Finset.subtype_univ]
  apply Fintype.sum_equiv Sym2.diagElemEquiv
  intro z
  change f z.val=f (Sym2.diag (z.val.diagElem z.prop))
  rw [Sym2.diag_diagElem z.prop]

theorem sym2_weighted_sum{α:Type*}[Fintype α][DecidableEq α](f:Sym2 α→ℝ):
    2*(∑z:Sym2 α,f z)=(∑i:α,∑j:α,f (Sym2.mk i j))+∑i:α,f (Sym2.diag i):=by
  classical
  rw [←Fintype.sum_prod_type (fun ij:α×α=>f (Sym2.mk ij.1 ij.2))]
  let ind:α×α→Sym2 α:=Sym2.mk.uncurry
  change _=(∑ij,f (ind ij))+_
  rw [←Fintype.sum_fiberwise' ind f]
  have K:∀z:Sym2 α,Fintype.card {ij:α×α//ind ij=z}=if z.IsDiag then 1 else 2:=by
    intro z
    rw [←Nat.card_eq_fintype_card]
    exact Sym2.ncard_mk_fiber z
  simp only [sum_const,card_univ,nsmul_eq_mul,K]
  rw [←sym2_diag_sum]
  rw [←sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro z Z
  by_cases D:z.IsDiag <;> simp [D] <;> ring

theorem cosine_sum_zero {L n:ℕ}(N:0<n)(M:2*n<L+1):
    (∑d∈range (L+1),cos (2*mode L n*(d:ℝ)+mode L n))=0:=by
  have P:=mode_range N M
  have S:sin (mode L n)≠0:=(sin_pos_of_pos_of_lt_pi P.1 P.2).ne'
  have H:=Real.sin_mul_sum_cos (L+1) (2*mode L n) (mode L n)
  rw [show 2*mode L n/2=mode L n by ring,
    show ((L+1:ℕ):ℝ)*(2*mode L n)/2=(n:ℝ)*(2*π) by
      push_cast;linear_combination mode_wrap L n] at H
  rw [show sin ((n:ℝ)*(2*π))=0 by
    rw [show (n:ℝ)*(2*π)=((2*n:ℕ):ℝ)*π by push_cast;ring,sin_nat_mul_pi],zero_mul] at H
  exact (mul_eq_zero.mp H).resolve_left S

theorem cos_sq_full_sum {L n:ℕ}(N:0<n)(M:2*n<L+1):
    (∑d∈range (L+1),(cos (mode L n*((d:ℝ)+1/2)))^2)=((L:ℝ)+1)/2:=by
  have E:∀d:ℕ,(cos (mode L n*((d:ℝ)+1/2)))^2=(1+cos (2*mode L n*(d:ℝ)+mode L n))/2:=by
    intro d
    rw [show 2*mode L n*(d:ℝ)+mode L n=2*(mode L n*((d:ℝ)+1/2)) by ring,cos_two_mul]
    ring
  simp_rw [E]
  rw [←sum_div,sum_add_distrib,cosine_sum_zero N M]
  simp

theorem relative_sq_sum {L n:ℕ}[NeZero L](N:0<n)(M:2*n<L+1):
    (∑d:ZMod L,(relativeWave (mode L n) d)^2)=((L:ℝ)+1)/2-(cos (mode L n/2))^2:=by
  classical
  let E:Fin L≃ZMod L:=(ZMod.finEquiv L).toEquiv
  have T:(∑d:ZMod L,(relativeWave (mode L n) d)^2)=
      ∑d:Fin L,cos (mode L n*((d.val:ℝ)+1/2))^2:=by
    apply Fintype.sum_equiv E.symm
    intro d
    have V:d.val=(E.symm d).val:=by
      rcases Nat.exists_eq_succ_of_ne_zero (NeZero.ne L) with ⟨k,rfl⟩
      rfl
    simp [relativeWave,V]
  rw [T,Fin.sum_univ_eq_sum_range (fun d:ℕ=>cos (mode L n*((d:ℝ)+1/2))^2)]
  have H:=cos_sq_full_sum N M
  rw [sum_range_succ] at H
  have V:cos (mode L n*((L:ℝ)+1/2))=cos (mode L n/2):=by
    rw [show mode L n*((L:ℝ)+1/2)=(n:ℝ)*(2*π)-mode L n/2 by
      linear_combination mode_wrap L n,cos_nat_mul_two_pi_sub]
  rw [V] at H
  linarith

theorem actual_pair_norm {L n:ℕ}(N:0<n)(M:2*n<(L+1)+1)(s:Finset (Fin 4)):
    wordMeasuredNorm (actualPairWord L n s)=((L:ℝ)+1)*((L:ℝ)+2)/4:=by
  classical
  let f:Sym2 (Fin (L+1))→ℝ:=fun z=>Complex.normSq (actualPairRead L n z)
  have F:∀i j:Fin (L+1),f (Sym2.mk i j)=
    (physicalWave (L+1) n (ZMod.finEquiv (L+1) i) (ZMod.finEquiv (L+1) j))^2:=by
    intro i j;unfold f actualPairRead
    rw [Sym2.lift_mk,Complex.normSq_ofReal]
    ring
  have J:∀i:Fin (L+1), (∑j:Fin (L+1),f (Sym2.mk i j))=
      ∑d:ZMod (L+1),(relativeWave (mode (L+1) n) d)^2:=by
    intro i
    let E:Fin (L+1)≃ZMod (L+1):=(ZMod.finEquiv (L+1)).toEquiv.trans (Equiv.subRight (ZMod.finEquiv (L+1) i))
    apply Fintype.sum_equiv E
    intro j
    rw [F];rfl
  have D:∀i:Fin (L+1),f (Sym2.diag i)=(cos (mode (L+1) n/2))^2:=by
    intro i;rw [show Sym2.diag i=Sym2.mk i i from rfl,F]
    simp [physicalWave,relative_zero]
  have H:=sym2_weighted_sum f
  simp_rw [J,D] at H
  rw [relative_sq_sum N M] at H
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at H
  rw [actual_pair_word_norm]
  change (∑z,f z)=_
  linarith

#print axioms actual_pair_norm
end AdS5CFT4.Perturbative.SL2.TwoCoordinate
