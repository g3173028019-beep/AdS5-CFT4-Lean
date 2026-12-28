import AdS5CFT4.Perturbative.QSCSmallSpinMuUpperAnalytic

/-! Actual all-five small-spin upper half-plane holomorphy from
the independently proven uniform harmonic and regular inverses.
No global zero-mode or gluing selection is made. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.SmallSpin
open Complex
open AdS5CFT4.Perturbative.QSC (Mu matrix)
set_option backward.isDefEq.respectTransparency false

theorem regB_diff(c:ℝ)(C:0<c):Differentiable ℂ (regB c):=by
  unfold regB
  exact (differentiable_const _).add ((differentiable_id.pow 2).mul (tailRegular_entire c 1 C))

theorem Arem_diff(c:ℝ)(C:0<c):Differentiable ℂ (Arem c):=
  differentiable_id.mul ((tailRegular_entire c 2 C).add (regB_diff c C))

theorem Brem_diff(c:ℝ)(C:0<c):Differentiable ℂ (Brem c):=
  ((differentiable_const _).mul differentiable_id).mul (tailRegular_entire c 1 C)

theorem Crem_diff(c:ℝ)(C:0<c):Differentiable ℂ (Crem c):=
  ((differentiable_id.pow 2).mul (((regB_diff c C).pow 2).sub
    ((tailRegular_entire c 1 C).pow 2))).add ((differentiable_const _).mul (regB_diff c C))

theorem Drem_diff(c:ℝ)(C:0<c):Differentiable ℂ (Drem c):=
  differentiable_id.mul ((tailRegular_entire c 2 C).sub (regB_diff c C))

theorem period_diff:Differentiable ℂ speriod:=by unfold speriod Complex.sinh;fun_prop

theorem mu13_holomorphic(g:ℝ)(G:0<g)(ε:ℂ):DifferentiableOn ℂ (firstMu13 g ε) upper:=by
  have E:series13 g=fun u=> -tailInverse g (fun _=>1) u:=by
    funext u
    simp [series13,tailInverse,tailTerm,tail13,invX,raised]
  have P:Differentiable ℂ (poly13 g):=by unfold poly13;fun_prop
  have S:= (tail_inverse_holomorphic g G (fun _=>1) (differentiable_const _)).neg
  unfold firstMu13
  rw [E]
  exact (differentiableOn_const (c:=_)).mul (P.differentiableOn.add ((differentiableOn_const (c:=_)).mul S))

theorem mu12_holomorphic(g:ℝ)(G:0<g)(ε:ℂ):DifferentiableOn ℂ (mu12 g ε) upper:=by
  let c:=2*Real.pi*g
  have C:0<c:=by dsimp [c];positivity
  unfold mu12
  exact (differentiableOn_const (c:=_)).mul
    (((differentiableOn_const (c:=_)).mul (harmonic_inverse_holomorphic g G)).add
      (tail_inverse_holomorphic g G (Arem c) (Arem_diff c C)) |>.sub
        (period_diff.differentiableOn.mul (tail_inverse_holomorphic g G (fun _=>1) (differentiable_const _))))

theorem mu14_holomorphic(g:ℝ)(G:0<g)(ε:ℂ):DifferentiableOn ℂ (mu14 g ε) upper:=by
  let c:=2*Real.pi*g
  have C:0<c:=by dsimp [c];positivity
  have P:Differentiable ℂ (primU g):=by unfold primU yy;fun_prop
  have Y:Differentiable ℂ yy:=by unfold yy;fun_prop
  unfold mu14
  exact (mu12_holomorphic g G ε).neg.add ((differentiableOn_const (c:=_)).mul
    ((tail_inverse_holomorphic g G (Brem c) (Brem_diff c C)).add
      ((differentiableOn_const (c:=_)).mul P.differentiableOn) |>.sub
      (period_diff.differentiableOn.mul Y.differentiableOn)))

theorem mu24_holomorphic(g:ℝ)(G:0<g)(ε:ℂ):DifferentiableOn ℂ (mu24 g ε) upper:=by
  let c:=2*Real.pi*g
  have C:0<c:=by dsimp [c];positivity
  have Y:Differentiable ℂ yy:=by unfold yy;fun_prop
  unfold mu24
  exact (differentiableOn_const (c:=_)).mul ((((differentiableOn_const (c:=_)).mul Y.differentiableOn).add
    (tail_inverse_holomorphic g G (Crem c) (Crem_diff c C))).add
    (period_diff.differentiableOn.mul (((differentiableOn_const (c:=_)).mul
      (harmonic_inverse_holomorphic g G)).add (tail_inverse_holomorphic g G (Drem c) (Drem_diff c C)))))

theorem mu34_holomorphic(g:ℝ)(G:0<g)(ε:ℂ):DifferentiableOn ℂ (mu34 g ε) upper:=
  ((differentiableOn_const (c:=_)).mul (mu14_holomorphic g G ε)).add
    (period_diff.differentiableOn.mul (mu13_holomorphic g G ε))

theorem actual_all_five_holomorphic(g:ℝ)(G:0<g)(ε:ℂ):
    DifferentiableOn ℂ (fun u=>(firstMu g ε u).a) upper ∧
    DifferentiableOn ℂ (fun u=>(firstMu g ε u).b) upper ∧
    DifferentiableOn ℂ (fun u=>(firstMu g ε u).c) upper ∧
    DifferentiableOn ℂ (fun u=>(firstMu g ε u).d) upper ∧
    DifferentiableOn ℂ (fun u=>(firstMu g ε u).e) upper:=
  ⟨mu12_holomorphic g G ε,mu13_holomorphic g G ε,mu14_holomorphic g G ε,
    mu24_holomorphic g G ε,mu34_holomorphic g G ε⟩

#print axioms actual_all_five_holomorphic
end AdS5CFT4.Perturbative.QSC.SmallSpin
