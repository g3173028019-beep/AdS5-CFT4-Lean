import AdS5CFT4.Perturbative.BESAllPhase

/-! Actual physical real BES charges differentiable by operations on the
literal positive-energy radical, without expanding explicit derivatives
of high powers. This gives a small reusable input to series derivatives. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real MagnonRep

theorem energy_differentiable(g:ℝ):Differentiable ℝ (energy g):=by
  unfold energy
  exact (by fun_prop:Differentiable ℝ (fun p:ℝ=>1+16*g^2*sin (p/2)^2)).sqrt
    (fun p=>by positivity)

theorem amplitude_differentiable(g:ℝ):Differentiable ℝ (amplitude g):=by
  unfold amplitude ρ
  exact ((by fun_prop:Differentiable ℝ (fun p:ℝ=>4*sin (p/2))).div
    ((energy_differentiable g).const_add 1)
    (fun p=>by unfold energy;positivity)).const_mul g

theorem charge_differentiable(g:ℝ)(n:ℕ):Differentiable ℝ (fun p=>chargeReal g p n):=by
  unfold chargeReal
  exact (((amplitude_differentiable g).pow (n+1)).const_mul 2 |>.mul
    (by fun_prop:Differentiable ℝ (fun p:ℝ=>sin (((n:ℝ)+1)*(p/2))))).div_const _

theorem pairTerm_differentiable(g:ℝ)(k:ℕ×ℕ):
    Differentiable ℝ (fun p=>allTerm g p (-p) k):=by
  by_cases H:k.1<k.2
  · simp only [allTerm,H,if_true,chargeWedge]
    have A:=charge_differentiable g k.1
    have B:=charge_differentiable g k.2
    have C:=A.comp differentiable_neg
    have D:=B.comp differentiable_neg
    exact ((A.mul D).sub (C.mul B)).const_mul _
  · simp [allTerm,H]

#print axioms pairTerm_differentiable
end AdS5CFT4.Perturbative.BES
