import AdS5CFT4.Gauge.TensorHorizonFormalSeries
/-! At every determinant root of every nonzero Matsubara level,
there are two linearly independent formal regular tensor solutions:
the leading nonzero horizon coefficient is restored and the nth
coefficient is independently free. The proof uses the actual
lower-triangular indicial recurrence and the all-order compatible
series, not just the vanishing of a determinant. Analytic convergence
and global boundary pole/zero continuation remain separate. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum.Frobenius
open Complex PowerSeries
open scoped PowerSeries
theorem lower_zero (q κ:ℂ):lowerOp q κ (0:ℂ⟦X⟧)=0:=by unfold lowerOp;simp
theorem nonzero_jet_leading {n:ℕ} (hn:0<n) {κ:ℂ} {a:Fin n→ℂ} (an:a≠0)
    (H:∀i:Fin n,coeff i (residual (horizonQ n) κ (jet n a))=0):
    a ⟨0,hn⟩≠0:=by
  intro lead
  have all:∀r:ℕ,∀hr:r<n,a ⟨r,hr⟩=0:=by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r IH =>
      intro hr
      cases r with
      | zero=>exact lead
      | succ m=>
        have hm:m<n:=by omega
        have P:∀s≤m,coeff s (jet n a)=coeff s (0:ℂ⟦X⟧):=by
          intro s hs
          have hsn:s<n:=by omega
          have E:=jet_coeff n a (⟨s,hsn⟩:Fin n)
          change coeff s (jet n a)=a ⟨s,hsn⟩ at E
          rw [E,map_zero]
          exact IH s (by omega) hsn
        have C:=lower_coeff_congr P (horizonQ n) κ
        rw [lower_zero,map_zero] at C
        have E:=H ⟨m,hm⟩
        change coeff m (residual (horizonQ n) κ (jet n a))=0 at E
        rw [residual_coeff,C,add_zero] at E
        have nz:indicial (horizonQ n) m≠0:=by
          intro e
          have a0:= (indicial_matsubara n m).mp e
          omega
        have Z:= (mul_eq_zero.mp E).resolve_left nz
        have J:=jet_coeff n a (⟨m+1,hr⟩:Fin n)
        exact J.symm.trans Z
  apply an
  funext i;exact all i i.isLt
theorem formal_two_modes_at_root {n:ℕ} (hn:0<n) (κ:ℂ) (root:(hMatrix n κ).det=0):
    ∃F G:ℂ⟦X⟧,
      residual (horizonQ n) κ F=0 ∧ residual (horizonQ n) κ G=0 ∧
      coeff 0 F≠0 ∧ coeff 0 G=0 ∧ coeff n G=1 ∧
      (∀c d:ℂ,c•F+d•G=0→c=0∧d=0):=by
  obtain ⟨a,an,H⟩:=(obstruction_exact_jet n κ).mp root
  have L:=nonzero_jet_leading hn an H
  let F:=formalTower n κ a 0
  let G:=formalTower n κ (0:Fin n→ℂ) 1
  have H0:∀i:Fin n,coeff i (residual (horizonQ n) κ (jet n (0:Fin n→ℂ)))=0:=by
    intro i;rw [jet_actual_matrix,Matrix.mulVec_zero];rfl
  have F0:coeff 0 F≠0:=by
    have E:coeff 0 F=a ⟨0,hn⟩:=(formal_tower_initial κ a 0).1 ⟨0,hn⟩
    rwa [E]
  have G0:coeff 0 G=0:=(formal_tower_initial κ (0:Fin n→ℂ) 1).1 ⟨0,hn⟩
  have Gn:coeff n G=1:=(formal_tower_initial κ (0:Fin n→ℂ) 1).2
  refine ⟨F,G,formal_tower_original hn κ a 0 H,formal_tower_original hn κ (0:Fin n→ℂ) 1 H0,F0,G0,Gn,?_⟩
  intro c d E
  have R:=congrArg (fun Y:ℂ⟦X⟧=>coeff 0 Y) E
  rw [map_add,map_smul,map_smul,G0,smul_zero,add_zero,map_zero,smul_eq_mul] at R
  have c0:c=0:=(mul_eq_zero.mp R).resolve_right F0
  have S:=congrArg (fun Y:ℂ⟦X⟧=>coeff n Y) E
  rw [map_add,map_smul,map_smul,c0,zero_smul,zero_add,Gn,map_zero,smul_eq_mul,mul_one] at S
  exact ⟨c0,S⟩
theorem every_matsubara_two_formal_modes {n:ℕ} (hn:0<n):
    ∃κ:ℂ,∃F G:ℂ⟦X⟧,residual (horizonQ n) κ F=0 ∧ residual (horizonQ n) κ G=0 ∧
      coeff 0 F≠0 ∧ coeff 0 G=0 ∧ coeff n G=1 ∧
      (∀c d:ℂ,c•F+d•G=0→c=0∧d=0):=by
  obtain ⟨κ,H⟩:=every_level_has_obstruction hn
  exact ⟨κ,formal_two_modes_at_root hn κ H⟩
#print axioms nonzero_jet_leading
#print axioms every_matsubara_two_formal_modes
end AdS5CFT4.Gauge.TensorMomentum.Frobenius

