import AdS5CFT4.Gauge.TensorHorizonFormalModes
/-! Exact dimension jump of the local regular FORMAL solution space.
The original recurrence determines every coefficient except a₀
and the resonant aₙ; a nonsingular obstruction forces all initial
data a₀,…,aₙ₋₁ to vanish. At each determinant root two independent
formal solutions span the entire regular formal solution space.
Analytic convergence and global pole skipping remain distinct. -/
noncomputable section
namespace AdS5CFT4.Gauge.TensorMomentum.Frobenius
open Complex PowerSeries
open scoped PowerSeries
theorem regular_formal_unique (n:ℕ) (κ:ℂ) {Y Z:ℂ⟦X⟧}
    (AY:residual (horizonQ n) κ Y=0) (AZ:residual (horizonQ n) κ Z=0)
    (a0:coeff 0 Y=coeff 0 Z) (an:coeff n Y=coeff n Z):Y=Z:=by
  ext r
  induction r using Nat.strong_induction_on with
  | ind r IH =>
    by_cases z:r=0
    · simpa only [z] using a0
    · by_cases e:r=n
      · simpa only [e] using an
      · obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero z
        have H:∀j≤m,coeff j Y=coeff j Z:=fun j hj=>IH j (by omega)
        have R:=lower_coeff_congr H (horizonQ n) κ
        have P:=congrArg (coeff m) AY
        have Q:=congrArg (coeff m) AZ
        rw [residual_coeff,map_zero] at P Q
        have K:indicial (horizonQ n) m≠0:=fun a=>e ((indicial_matsubara n m).mp a)
        rw [R] at P
        have E:indicial (horizonQ n) m*(coeff (m+1) Y-coeff (m+1) Z)=0:=by linear_combination P-Q
        exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left K)
theorem solution_C_add (n:ℕ) (κ c d:ℂ) {F G:ℂ⟦X⟧}
    (H:residual (horizonQ n) κ F=0) (J:residual (horizonQ n) κ G=0):
    residual (horizonQ n) κ (C c*F+C d*G)=0:=by
  rw [residual_add,residual_C_mul,residual_C_mul,H,J,mul_zero,mul_zero,add_zero]
theorem formal_root_spans {n:ℕ} (p:0<n) (κ:ℂ) (root:(hMatrix n κ).det=0):
    ∃F G:ℂ⟦X⟧,residual (horizonQ n) κ F=0 ∧ residual (horizonQ n) κ G=0 ∧
      (∀c d:ℂ,C c*F+C d*G=0→c=0∧d=0) ∧
      (∀Y:ℂ⟦X⟧,residual (horizonQ n) κ Y=0→∃c d:ℂ,Y=C c*F+C d*G):=by
  obtain ⟨F,G,H,J,F0,G0,Gn,L⟩:=formal_two_modes_at_root p κ root
  refine ⟨F,G,H,J,?_,?_⟩
  · intro c d E;apply L c d;simpa only [smul_eq_C_mul] using E
  · intro Y E
    let c:=coeff 0 Y/coeff 0 F
    let d:=coeff n Y-c*coeff n F
    refine ⟨c,d,regular_formal_unique n κ E (solution_C_add n κ c d H J) ?_ ?_⟩
    · rw [map_add,coeff_C_mul,coeff_C_mul,G0,mul_zero,add_zero]
      unfold c;field_simp [F0]
    · rw [map_add,coeff_C_mul,coeff_C_mul,Gn,mul_one];unfold d;ring
def initialJetData (n:ℕ) (Y:ℂ⟦X⟧):Fin n→ℂ:=fun i=>coeff i Y
theorem actual_prefix_kernel (n:ℕ) (κ:ℂ) (Y:ℂ⟦X⟧) (E:residual (horizonQ n) κ Y=0):
    Matrix.mulVec (hMatrix n κ) (initialJetData n Y)=0:=by
  funext i
  rw [←jet_actual_matrix]
  change coeff i (residual (horizonQ n) κ (jet n (initialJetData n Y)))=0
  have H:∀ j ≤ i.val,coeff j (jet n (initialJetData n Y))=coeff j Y:=by
    intro j hj
    have p:j<n:=lt_of_le_of_lt hj i.isLt
    exact jet_coeff n (initialJetData n Y) (⟨j,p⟩:Fin n)
  have A:=lower_coeff_congr H (horizonQ n) κ
  have P:=congrArg (coeff i) E
  rw [residual_coeff,map_zero] at P
  rw [residual_coeff,A]
  by_cases q:i.val+1=n
  · have Z:indicial (horizonQ n) i=0:=(indicial_matsubara n i).2 q
    rw [Z,zero_mul,zero_add] at P ⊢
    exact P
  · have p:i.val+1<n:=by have s:=i.isLt;omega
    have B:coeff (i.val+1) (jet n (initialJetData n Y))=coeff (i.val+1) Y:=jet_coeff n (initialJetData n Y) (⟨i.val+1,p⟩:Fin n)
    rw [B];exact P
theorem ordinary_matsubara_spans {n:ℕ} (p:0<n) (κ:ℂ) (nonroot:(hMatrix n κ).det≠0):
    ∃G:ℂ⟦X⟧,residual (horizonQ n) κ G=0 ∧ coeff n G=1 ∧
      (∀Y:ℂ⟦X⟧,residual (horizonQ n) κ Y=0→Y=C (coeff n Y)*G):=by
  have H0:∀i:Fin n,coeff i (residual (horizonQ n) κ (jet n (0:Fin n→ℂ)))=0:=by
    intro i;rw [jet_actual_matrix,Matrix.mulVec_zero];rfl
  let G:=formalTower n κ (0:Fin n→ℂ) 1
  have J:=formal_tower_original p κ (0:Fin n→ℂ) 1 H0
  have Gn:coeff n G=1:=(formal_tower_initial κ (0:Fin n→ℂ) 1).2
  have G0:coeff 0 G=0:=(formal_tower_initial κ (0:Fin n→ℂ) 1).1 ⟨0,p⟩
  refine ⟨G,J,Gn,?_⟩
  intro Y E
  have v:initialJetData n Y=0:=Matrix.eq_zero_of_mulVec_eq_zero nonroot (actual_prefix_kernel n κ Y E)
  have Y0:coeff 0 Y=0:=congrArg (fun a:Fin n→ℂ=>a ⟨0,p⟩) v
  have J':residual (horizonQ n) κ (C (coeff n Y)*G)=0:=by rw [residual_C_mul,J,mul_zero]
  apply regular_formal_unique n κ E J'
  · rw [coeff_C_mul,G0,mul_zero,Y0]
  · rw [coeff_C_mul,Gn,mul_one]
#print axioms formal_root_spans
#print axioms ordinary_matsubara_spans
end AdS5CFT4.Gauge.TensorMomentum.Frobenius

