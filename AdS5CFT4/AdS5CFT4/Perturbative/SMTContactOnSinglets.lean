import AdS5CFT4.Perturbative.SMTPhysicalSinglet

/-! Exact finite-N singlet elimination of the harmonic
normal-order contact, keeping real color generators and the
full quartic operator. The zero current kills every physical
multitrace by an independently measured Ward identity.
The replacement contact is not assumed in Eq.(28). -/
noncomputable section
namespace AdS5CFT4.Perturbative.SMT
open Matrix Finset MvPolynomial
open scoped Kronecker
variable {ι:Type*}[Fintype ι][DecidableEq ι]

theorem modeShift_zero(K:ℕ):modeShift K 0=1:=by
  ext u v
  by_cases h:u=v
  · subst v;simp [modeShift,Matrix.one_apply]
  · have E:v.val≠u.val:=fun H=>h (Fin.ext H.symm)
    simp [modeShift,Matrix.one_apply,h,E]

def weightedAdjoint(K:ℕ)(i j:ι):Matrix (ModeColor K ι) (ModeColor K ι) ℂ:=
  weightedMode K ⊗ₖ (adColor i j)ᴴ

def weightedQuartic(K:ℕ)(p:P (ModeColor K ι)):P (ModeColor K ι):=
  ∑i:ι,∑j:ι,lift2 (weightedAdjoint K i j) (chargeCoeff K 0 i j) p

theorem weighted_actual_casimir(K:ℕ):
    (∑i:ι,∑j:ι,weightedAdjoint K i j*chargeCoeff K 0 i j)=
     weightedMode K ⊗ₖ colorCasimir (ι:=ι):=by
  unfold weightedAdjoint chargeCoeff
  simp_rw [←Matrix.mul_kronecker_mul,modeShift_zero,Matrix.mul_one]
  ext r s
  simp only [Matrix.sum_apply]
  change (∑i:ι,∑j:ι,weightedMode K r.1 s.1*((adColor i j)ᴴ*adColor i j) r.2 s.2)=
    weightedMode K r.1 s.1*colorCasimir (ι:=ι) r.2 s.2
  simp_rw [←Finset.mul_sum]
  have H:=congrArg (fun M:Matrix (ι×ι) (ι×ι) ℂ=>M r.2 s.2) (measured_color_casimir (ι:=ι))
  simp only [Matrix.sum_apply] at H
  rw [H]

theorem actual_weighted_singlet_square(K:ℕ)(p:P (ModeColor K ι))
    (hp:∀i j,current K 0 i j p=0):
    weightedQuartic K p+lift1 (weightedMode K ⊗ₖ colorCasimir (ι:=ι)) p=0:=by
  have E:(∑i:ι,∑j:ι,lift1 (weightedAdjoint K i j) (current K 0 i j p))=0:=by
    simp [hp,lift1]
  unfold current at E
  simp_rw [exact_lift_product,Finset.sum_add_distrib] at E
  change weightedQuartic K p+(∑i:ι,∑j:ι,
      lift1 (weightedAdjoint K i j*chargeCoeff K 0 i j) p)=0 at E
  simp_rw [←lift1_sum] at E
  rw [weighted_actual_casimir] at E
  exact E

theorem exact_singlet_quartic(K:ℕ)(p:P (ModeColor K ι))(hp:∀i j,current K 0 i j p=0):
    physicalInteraction K p=physicalNormal K p-weightedQuartic K p:=by
  rw [harmonic_normal_operator]
  have H:=actual_weighted_singlet_square K p hp
  linear_combination H

theorem actual_all_multitraces_interaction(K:ℕ)(W:List (List (Fin (K+1)))):
    physicalInteraction K (modeMulti (ι:=ι) K W)=
      physicalNormal K (modeMulti (ι:=ι) K W)-weightedQuartic K (modeMulti (ι:=ι) K W):=
  exact_singlet_quartic K _ (fun i j=>physical_multitrace_singlet K i j W)

theorem weighted_coefficient(K:ℕ)(i j:ι)(r s:ModeColor K ι):
    weightedAdjoint K i j r s=
      if r.1=s.1 then harmonicContact r.1.val*((adColor i j)ᴴ) r.2 s.2 else 0:=by
  change weightedMode K r.1 s.1*((adColor i j)ᴴ) r.2 s.2=_
  rw [weighted_mode_entry]
  split <;>simp

#print axioms actual_weighted_singlet_square
#print axioms actual_all_multitraces_interaction
#print axioms weighted_coefficient
end AdS5CFT4.Perturbative.SMT
