import AdS5CFT4.Perturbative.MagnonResidueRank
/-! # A genuine rank-eight degeneration of the actual two-magnon intertwiner.
At T=U² c₁−c₂=0 the polynomial normalization vanishes. Away from the
additional displayed exceptional divisors the numerator itself has rank
exactly eight. Its independent image has symmetric fermionic rather than
symmetric bosonic highest-weight channel in this ordering. We do not
identify a particular analytic string-sheet pole or its dressing residue.
A literal nondegenerate complex-momentum short-shell point is exhibited. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Intertwining
set_option backward.isDefEq.respectTransparency false
theorem actual_pole_rank (g u v c1 c2:ℂ)
    (T0:T u c1 c2=0) (R:residual g u v c1 c2=0)
    (U:u≠0) (C:c1≠0) (V:v^2-1≠0)
    (W0:W g v c1 c2≠0) (J:u^2*v^2-1≠0):
    Module.finrank ℂ (LinearMap.range (scatterLinear (solution g u v c1 c2)))=8:=by
  have H:c2=u^2*c1:=by unfold T at T0;linear_combination -T0
  subst c2
  have A:(solution g u v c1 (u^2*c1)).a+(solution g u v c1 (u^2*c1)).b=0:=by rw [normalization,normFactor,T0];simp
  have C0:(solution g u v c1 (u^2*c1)).c≠0:=by
    have E:(solution g u v c1 (u^2*c1)).c=c1*(v^2-1)*(u^2*c1*(v^2-1)):=by dsimp [solution];ring
    rw [E];exact mul_ne_zero (mul_ne_zero C V) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ U) C) V)
  have G0:(solution g u v c1 (u^2*c1)).g≠0:=by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero C U) V) W0
  have S0:(solution g u v c1 (u^2*c1)).d+(solution g u v c1 (u^2*c1)).e≠0:=by
    have E:(solution g u v c1 (u^2*c1)).d+(solution g u v c1 (u^2*c1)).e=
        c1*u*(u^2*v^2-1)*W g v c1 (u^2*c1):=by dsimp [solution];ring
    rw [E];exact mul_ne_zero (mul_ne_zero (mul_ne_zero C U) J) W0
  have M:(solution g u v c1 (u^2*c1)).g*(solution g u v c1 (u^2*c1)).l-
      (solution g u v c1 (u^2*c1)).k*(solution g u v c1 (u^2*c1)).h=0:=by
    dsimp [solution];ring
  have D:((solution g u v c1 (u^2*c1)).a-(solution g u v c1 (u^2*c1)).b)*
      ((solution g u v c1 (u^2*c1)).d-(solution g u v c1 (u^2*c1)).e)-
       4*(solution g u v c1 (u^2*c1)).f*(solution g u v c1 (u^2*c1)).c=0:=by
    simp only [residual,dpar,bpar] at R
    dsimp [solution,normFactor,T,W,dpar,bpar]
    linear_combination (-2*c1*u*v*(v^2-1)*(v^2*(1+g*(1-v^2)*(u^2*c1))-g*(1-v^2)*c1))*R
  exact image_rank_eight _ C0 G0 S0 A M D
theorem concrete_short_shell:
    let g:ℂ:=4/15;let u:ℂ:=2;let v:ℂ:=2;let c1:ℂ:=1/4;let c2:ℂ:=1
    u^2*c1*dpar g u c1+bpar g u=0 ∧ v^2*c2*dpar g v c2+bpar g v=0 ∧
    normFactor g u v c1 c2=0 ∧ Module.finrank ℂ (LinearMap.range (scatterLinear (solution g u v c1 c2)))=8:=by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [dpar,bpar]
  · norm_num [dpar,bpar]
  · norm_num [normFactor,T,W,dpar,bpar]
  · apply actual_pole_rank <;>norm_num [T,W,residual,bpar,dpar]
end AdS5CFT4.Perturbative.MagnonRep.Intertwining
#print axioms AdS5CFT4.Perturbative.MagnonRep.Intertwining.actual_pole_rank
#print axioms AdS5CFT4.Perturbative.MagnonRep.Intertwining.concrete_short_shell
