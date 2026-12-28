import AdS5CFT4.Perturbative.SL2RLLFactors
import AdS5CFT4.Perturbative.SL2PhysicalGramOrthogonal
/-! Apply the uniquely selected cross-primary RLL scalar factors
to the complete actual measured descendant basis. Operator inverse
and derivative at zero give the actual one-loop light-ray matrix,
not an assumed Hamiltonian. This still does not prove the remaining
RLL components or the full three-site Yang–Baxter identity. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2
open Finset Matrix Module

abbrev OccupationSpace(n:ℕ):=Fin (n+1)→ℝ

def checkR(n:ℕ)(z:ℝ):Module.End ℝ (OccupationSpace n):=
  (occupationBasis n).constr ℝ (fun s=>rFactor s.val z • spectrumMode n s)

theorem checkR_mode(n:ℕ)(z:ℝ)(s:Fin (n+1)):
    checkR n z (spectrumMode n s)=rFactor s.val z • spectrumMode n s:=by
  rw [←occupationBasis_eq n s,checkR,Basis.constr_basis,occupationBasis_eq]

theorem checkR_zero(n:ℕ):checkR n 0=LinearMap.id:=by
  apply (occupationBasis n).ext
  intro s
  rw [occupationBasis_eq,checkR_mode,r_factor_zero,one_smul,LinearMap.id_apply]

theorem checkR_inverse(n:ℕ)(z:ℝ)(U:|z|<1):
    (checkR n z).comp (checkR n (-z))=LinearMap.id:=by
  apply (occupationBasis n).ext
  intro s
  rw [occupationBasis_eq,LinearMap.comp_apply,checkR_mode,map_smul,checkR_mode,
    smul_smul,mul_comm,r_factor_inversion _ _ U,one_smul,LinearMap.id_apply]

theorem checkR_apply(n:ℕ)(z:ℝ)(v:OccupationSpace n):
    checkR n z v=∑ s:Fin (n+1),((occupationBasis n).repr v s*rFactor s.val z) • spectrumMode n s:=by
  conv_lhs => rw [←(occupationBasis n).sum_repr v]
  simp_rw [map_sum,map_smul,occupationBasis_eq,checkR_mode,smul_smul]

theorem checkR_jet(n:ℕ)(v:OccupationSpace n):
    HasDerivAt (fun z=>checkR n z v) (occupation n *ᵥ v) 0:=by
  simp_rw [checkR_apply]
  have H:=HasDerivAt.fun_sum (u:=univ) (fun s _=>
    ((r_factor_jet s.val).const_mul ((occupationBasis n).repr v s)).smul_const (spectrumMode n s))
  convert H using 1
  change (occupation n).mulVecLin v=_
  conv_lhs => rw [←(occupationBasis n).sum_repr v]
  simp_rw [map_sum,map_smul,occupationBasis_eq]
  apply sum_congr rfl;intro s _
  have E:=physicalDesc_eigen n s.val (by omega)
  change (occupation n).mulVecLin (spectrumMode n s)=spectrumEnergy n s • spectrumMode n s at E
  rw [E,smul_smul]
  rfl

#print axioms checkR_inverse
#print axioms checkR_jet
end AdS5CFT4.Perturbative.SL2
