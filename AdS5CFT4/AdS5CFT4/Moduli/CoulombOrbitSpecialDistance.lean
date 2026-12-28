import AdS5CFT4.Moduli.CoulombOrbitGeneralVacuum
/-! SU(N) versus U(N) does not alter the actual adjoint orbit
distance: correct the determinant by a central phase without
altering any conjugated scalar. The tracefree physical vacua
are already characterized by zero center of mass. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombDistance
open Matrix Finset Set
open scoped Matrix

theorem special_cost_realized {N:ℕ}(hN:0<N)(X Y:Scalars N)(U:UnitaryColor N):
    ∃W:UnitaryColor N,W.val.det=1∧gaugeCost X Y W=gaugeCost X Y U:=by
  classical
  have hu : U.val.det ∈ unitary ℂ := Matrix.det_of_mem_unitary U.prop
  have hd : ‖U.val.det‖=1 := CStarRing.norm_of_mem_unitary hu
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq U.val.det⁻¹ hN
  have hc1 : ‖c‖=1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').mp <| by
    simp [←norm_pow,hc,hd]
  have hcstar:star c*c=1:=by rw [Complex.star_def,Complex.conj_mul',hc1];norm_num
  let W:UnitaryColor N:=⟨c • U.val,by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [star_smul,smul_mul_assoc,mul_smul_comm,Matrix.UnitaryGroup.star_mul_self,smul_smul,hcstar,one_smul]⟩
  refine ⟨W,?_,?_⟩
  · change (c • U.val).det=1
    rw [Matrix.det_smul,Fintype.card_fin,hc,inv_mul_cancel₀ (Matrix.UnitaryGroup.det_isUnit U).ne_zero]
  · unfold gaugeCost
    apply sum_congr rfl;intro I _
    change frobeniusSq (X I-(c • U.val)*Y I*(c • U.val)ᴴ)=_
    rw [show (c • U.val)*Y I*(c • U.val)ᴴ=U.val*Y I*U.valᴴ by
      rw [Matrix.conjTranspose_smul,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,smul_smul,hcstar,one_smul]]

theorem special_general_vacuum_distance {N:ℕ}(hN:0<N){X Y:Scalars N}
    (hX:HermitianScalars X)(hY:HermitianScalars Y){g:ℝ}(hg:g≠0)
    (vx:scalarPotential g X=0)(vy:scalarPotential g Y=0):
    ∃x y:Positions N,GaugeEquivalent X (diagonalScalars x)∧GaugeEquivalent Y (diagonalScalars y)∧
      ∃d:ℝ,IsLeast {z|∃U:UnitaryColor N,U.val.det=1∧gaugeCost X Y U=z} d∧
        IsLeast {z|∃σ:Equiv.Perm (Fin N),permCost x y σ=z} d:=by
  obtain ⟨x,y,hx,hy,d,hu,hm⟩:=original_vacuum_distance hX hY hg vx vy
  refine ⟨x,y,hx,hy,d,⟨?_,?_⟩,hm⟩
  · obtain ⟨U,hU⟩:=hu.1
    obtain ⟨W,Wd,We⟩:=special_cost_realized hN X Y U
    exact ⟨W,Wd,We.trans hU⟩
  · rintro z ⟨U,_,h⟩
    exact hu.2 ⟨U,h⟩

#print axioms special_cost_realized
#print axioms special_general_vacuum_distance
end AdS5CFT4.Moduli.CoulombDistance
