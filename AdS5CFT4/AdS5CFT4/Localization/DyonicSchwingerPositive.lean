import AdS5CFT4.Localization.DyonicSchwingerLattice
/-! Genuine absolute convergence on t₂>0, t₁,t₃≥0 and actual relation
to Im(ρτ), so the primitive-charge Schwinger kernel is the literal
positive-domain source in Eq.4.4 rather than a formal automorphic guess. -/
noncomputable section
open Real UpperHalfPlane Matrix EisensteinSeries
open scoped MatrixGroups UpperHalfPlane
namespace AdS5CFT4.Localization.DyonicSchwinger
open IIBR4Lattice DGWLattice

theorem cost_explicit(z:ℍ)(v:Lattice):
    cost z v=π*‖(v 0:ℂ)*(z:ℂ)+v 1‖^2/z.im:=by
  unfold cost eisSummand
  simp only [norm_zpow]
  norm_num
  ring

theorem linear_nonzero(z:ℍ)(v:Lattice)(V:v≠0):
    (v 0:ℂ)*(z:ℂ)+v 1≠0:=by
  intro E
  have I:=congrArg Complex.im E
  simp at I
  have J:v 0=0:=I.resolve_right z.im_pos.ne'
  rw [J,Int.cast_zero,zero_mul,zero_add] at E
  have L:v 1=0:=by exact_mod_cast E
  apply V
  funext j
  fin_cases j <;>assumption

theorem cost_strict(z:ℍ)(v:Lattice)(V:v≠0):0<cost z v:=by
  rw [cost_explicit]
  have A:=norm_pos_iff.mpr (linear_nonzero z v V)
  have B:=z.im_pos
  positivity

theorem charge_cost(ρ:SL(2,ℤ))(z:ℍ):
    (ρ•z).im=π/cost z (charge ρ):=by
  rw [ModularGroup.im_smul_eq_div_normSq,cost_explicit,←Complex.sq_norm]
  have E:denom ρ z=(charge ρ 0:ℂ)*(z:ℂ)+charge ρ 1:=rfl
  rw [E]
  have A:‖(charge ρ 0:ℂ)*(z:ℂ)+charge ρ 1‖≠0:=norm_ne_zero_iff.mpr (linear_nonzero z _ (charge_nonzero ρ))
  field_simp [A,z.im_pos.ne',pi_ne_zero]

open Classical in
theorem literal_heat(ρ:SL(2,ℤ))(z:ℍ)(t1 t2 t3:ℝ)(v:Lattice):
    heat ρ z t1 t2 t3 v=
      if (∃k:ℤ,v=k•charge ρ) then 0 else
        exp (-t1*(ρ•z).im/π-
          t2*π*‖(v 0:ℂ)*(z:ℂ)+v 1‖^2/z.im-
          t3*π*(ρ•z).im*(pairing (charge ρ) v:ℝ)^2):=by
  unfold heat
  by_cases P:pairing (charge ρ) v=0
  · rw [if_pos P,if_pos ((parallel_iff ρ v).mp P)]
  · have Q:¬∃k:ℤ,v=k•charge ρ:=fun J↦P ((parallel_iff ρ v).mpr J)
    simp only [if_neg P,if_neg Q,charge_cost,cost_explicit z v]
    congr 1
    field_simp [pi_ne_zero] <;>ring

theorem exp_quad_bound{u:ℝ}(U:0<u):exp (-u)  ≤  2/u^2:=by
  have H:=pow_div_factorial_le_exp u U.le 2
  norm_num at H
  rw [exp_neg]
  apply (le_div_iff₀ (pow_pos U 2)).2
  rw [inv_mul_eq_div]
  apply (div_le_iff₀ (exp_pos u)).2
  linarith only [H]

theorem heat_bound(ρ:SL(2,ℤ))(z:ℍ){t1 t2 t3:ℝ}(A:0  ≤  t1)(B:0<t2)(C:0  ≤  t3)
    (v:Lattice):0  ≤  heat ρ z t1 t2 t3 v ∧
      heat ρ z t1 t2 t3 v  ≤  (2*z.im^2/(t2*π)^2)*‖eisSummand 4 v z‖:=by
  unfold heat
  by_cases H:pairing (charge ρ) v=0
  · rw [if_pos H]
    have Y:=z.im_pos
    exact ⟨le_rfl,by positivity⟩
  · rw [if_neg H]
    have V:v≠0:=by intro Z;apply H;subst v;simp [pairing]
    have X:=cost_strict z v V
    have Y:=cost_strict z _ (charge_nonzero ρ)
    refine ⟨(exp_pos _).le,?_⟩
    calc
      _ ≤ exp (-t2*cost z v):=by
        apply exp_le_exp.mpr
        have E:0 ≤ t1/cost z (charge ρ):=div_nonneg A Y.le
        have F:0 ≤ t3*π^2*(pairing (charge ρ) v:ℝ)^2/cost z (charge ρ):=by positivity
        linarith only [E,F]
      _ ≤ 2/(t2*cost z v)^2:=by
        have L:=exp_quad_bound (u:=t2*cost z v) (mul_pos B X)
        simpa only [neg_mul] using L
      _=_:=by
        rw [cost_explicit]
        unfold eisSummand
        simp only [norm_zpow];norm_num
        have E:‖(v 0:ℂ)*(z:ℂ)+v 1‖≠0:=norm_ne_zero_iff.mpr (linear_nonzero z v V)
        field_simp [E,B.ne',z.im_pos.ne',pi_ne_zero] <;>ring

theorem absolute(ρ:SL(2,ℤ))(z:ℍ){t1 t2 t3:ℝ}(A:0  ≤  t1)(B:0<t2)(C:0  ≤  t3):
    Summable (fun v↦heat ρ z t1 t2 t3 v):=by
  have M:Summable (fun v:Lattice↦(2*z.im^2/(t2*π)^2)*‖eisSummand 4 v z‖):=
    (summable_norm_eisSummand (k:=4) (by decide) z).mul_left _
  exact M.of_nonneg_of_le (fun v↦(heat_bound ρ z A B C v).1) (fun v↦(heat_bound ρ z A B C v).2)
#print axioms literal_heat
#print axioms absolute
end AdS5CFT4.Localization.DyonicSchwinger
