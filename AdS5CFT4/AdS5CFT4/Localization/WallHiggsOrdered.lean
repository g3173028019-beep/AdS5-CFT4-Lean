import AdS5CFT4.Localization.WallHiggsMomentMap
/-! Actual position-ordered moment-map contractions and their
normalized FI-dependent integrals. The two possible length-three
cycles have distinct order-dependent coefficients. This computes
a tested component of the commutator without postulating an OPE. -/
noncomputable section
open Real MeasureTheory
namespace AdS5CFT4.Localization.WallHiggs
open BoundaryMatter

theorem green_pos_arg(ℓ σ t:ℝ)(T:0<t):green ℓ σ t=plus ℓ σ t:=by simp [green,T]
theorem green_neg_arg(ℓ σ t:ℝ)(T:t<0):green ℓ σ t=minus ℓ σ t:=by simp [green,T,not_lt.mpr T.le]

theorem actualCycles(ℓ σ:ℝ){x y:ℝ}(X:0<x)(Y:0<y):
    let g:=prop ℓ σ ![0,x,x+y]
    g 0 1*g 1 2*g 2 0=coeffM ℓ σ^2*coeffP ℓ σ ∧
    g 0 2*g 2 1*g 1 0=coeffP ℓ σ^2*coeffM ℓ σ:=by
  dsimp only
  constructor
  · change green ℓ σ (0-x)*green ℓ σ (x-(x+y))*green ℓ σ (x+y-0)=_
    rw [green_neg_arg _ _ _ (by linarith),green_neg_arg _ _ _ (by linarith),green_pos_arg _ _ _ (by linarith)]
    unfold plus minus
    rw [show coeffM ℓ σ*exp (-σ*(0-x))*(coeffM ℓ σ*exp (-σ*(x-(x+y))))*
          (coeffP ℓ σ*exp (-σ*(x+y-0)))=
          (coeffM ℓ σ^2*coeffP ℓ σ)*(exp (-σ*(0-x))*exp (-σ*(x-(x+y)))*exp (-σ*(x+y-0))) by ring]
    rw [←exp_add,←exp_add,show -σ*(0-x)+ -σ*(x-(x+y))+ -σ*(x+y-0)=0 by ring,exp_zero,mul_one]
  · change green ℓ σ (0-(x+y))*green ℓ σ (x+y-x)*green ℓ σ (x-0)=_
    rw [green_neg_arg _ _ _ (by linarith),green_pos_arg _ _ _ (by linarith),green_pos_arg _ _ _ (by linarith)]
    unfold plus minus
    rw [show coeffM ℓ σ*exp (-σ*(0-(x+y)))*(coeffP ℓ σ*exp (-σ*(x+y-x)))*
          (coeffP ℓ σ*exp (-σ*(x-0)))=
          (coeffP ℓ σ^2*coeffM ℓ σ)*(exp (-σ*(0-(x+y)))*exp (-σ*(x+y-x))*exp (-σ*(x-0))) by ring]
    rw [←exp_add,←exp_add,show -σ*(0-(x+y))+ -σ*(x+y-x)+ -σ*(x-0)=0 by ring,exp_zero,mul_one]

theorem ordered_triples{ℓ:ℝ}(L:0<ℓ)(σ:ℝ){x y:ℝ}(X:0<x)(Y:0<y):
    J3JPJM (prop ℓ σ ![0,x,x+y])=(h σ)^2/(2*ℓ^3) ∧
    J3JMJP (prop ℓ σ ![0,x,x+y])=-(h σ)^2/(2*ℓ^3):=by
  have H:=rootTriple (prop ℓ σ ![0,x,x+y])
  have C:=actualCycles ℓ σ X Y
  dsimp only at C
  rw [H.1,H.2,C.1,C.2]
  have E: (coeffM ℓ σ^2*coeffP ℓ σ-coeffP ℓ σ^2*coeffM ℓ σ)/2=
      (h σ)^2/(2*ℓ^3):=by
    calc _=(coeffP ℓ σ*coeffM ℓ σ)*(coeffM ℓ σ-coeffP ℓ σ)/2:=by ring
          _=_:=by
            rw [show coeffM ℓ σ-coeffP ℓ σ= -ℓ⁻¹ by linarith [jump L σ],contraction_square L]
            field_simp [L.ne']
  refine ⟨E,?_⟩
  rw [neg_div,←E]
  ring

def average(η:ℝ)(f:ℝ→ℝ):ℂ:=
  (∫σ,weight 2 η σ*(f σ:ℂ))/(∫σ,weight 2 η σ)
theorem average_hsquare(η c:ℝ):
    average η (fun σ=>c*(h σ)^2)=(c*(1+η^2)/6:ℝ):=by
  have E(σ:ℝ):weight 2 η σ*(↑(c*(h σ)^2):ℂ)=(c:ℂ)*weight 4 η σ:=by
    unfold weight
    push_cast
    ring
  unfold average
  simp_rw [E]
  rw [integral_const_mul,measured_partition (by decide:0<(4:ℕ)),
    measured_partition (by decide:0<(2:ℕ))]
  have H:=gammaStep (by decide:0<(2:ℕ)) η
  norm_num at H
  rw [H]
  push_cast
  have G:(gammaWeight 2 η:ℂ)≠0:=by exact_mod_cast (gammaWeight_pos (by decide:0<(2:ℕ)) η).ne'
  field_simp [G]
  <;>ring

theorem average_hsquare_L1(η c:ℝ):Integrable (fun σ:ℝ=>weight 2 η σ*(↑(c*(h σ)^2):ℂ)):=by
  have E(σ:ℝ):weight 2 η σ*(↑(c*(h σ)^2):ℂ)=(c:ℂ)*weight 4 η σ:=by
    unfold weight
    push_cast
    ring
  simp_rw [E]
  exact (weight_L1 (by decide:0<(4:ℕ)) η).const_mul _

theorem actual_diag_integral{ℓ:ℝ}(L:0<ℓ)(η:ℝ){δ:ℝ}(D:δ≠0):
    average η (fun σ=>J3J3 (prop ℓ σ ![δ,0]))=(-(1+η^2)/(12*ℓ^2):ℝ):=by
  simp_rw [diag_measured_point L _ D,show ∀σ:ℝ,-(h σ)^2/(2*ℓ^2)=(-1/(2*ℓ^2))*(h σ)^2 by intro;ring,average_hsquare]
  congr 1
  ring

theorem actual_ordered_integrals{ℓ:ℝ}(L:0<ℓ)(η:ℝ){x y:ℝ}(X:0<x)(Y:0<y):
    average η (fun σ=>J3JPJM (prop ℓ σ ![0,x,x+y]))=((1+η^2)/(12*ℓ^3):ℝ) ∧
    average η (fun σ=>J3JMJP (prop ℓ σ ![0,x,x+y]))=(-(1+η^2)/(12*ℓ^3):ℝ):=by
  simp_rw [(ordered_triples L _ X Y).1,(ordered_triples L _ X Y).2,
    show ∀σ:ℝ,(h σ)^2/(2*ℓ^3)=(1/(2*ℓ^3))*(h σ)^2 by intro;ring,
    show ∀σ:ℝ,-(h σ)^2/(2*ℓ^3)=(-1/(2*ℓ^3))*(h σ)^2 by intro;ring,average_hsquare]
  constructor <;> congr 1 <;> ring

theorem measured_commutator_test{ℓ:ℝ}(L:0<ℓ)(η:ℝ){δ x y:ℝ}
    (D:δ≠0)(X:0<x)(Y:0<y):
    average η (fun σ=>J3JPJM (prop ℓ σ ![0,x,x+y])) -
    average η (fun σ=>J3JMJP (prop ℓ σ ![0,x,x+y]))=
    ((-2/ℓ:ℝ):ℂ)*average η (fun σ=>J3J3 (prop ℓ σ ![δ,0])):=by
  rw [(actual_ordered_integrals L η X Y).1,(actual_ordered_integrals L η X Y).2,actual_diag_integral L η D]
  push_cast
  ring

def pointCasimir(ℓ σ δ:ℝ):ℝ:=let g:=prop ℓ σ ![δ,0]
  J3J3 g+(JPJM g+JMJP g)/2
theorem measured_Casimir{ℓ:ℝ}(L:0<ℓ)(η:ℝ){δ:ℝ}(D:δ≠0):
    average η (fun σ=>pointCasimir ℓ σ δ)=(-(1+η^2)/(4*ℓ^2):ℝ):=by
  have E(σ:ℝ):pointCasimir ℓ σ δ=(-3/(2*ℓ^2))*(h σ)^2:=by
    dsimp only [pointCasimir]
    rw [diag_measured_point L σ D,(root_measured_point L σ D).1,(root_measured_point L σ D).2]
    ring
  simp_rw [E,average_hsquare]
  congr 1
  ring

#print axioms ordered_triples
#print axioms average_hsquare_L1
#print axioms measured_commutator_test
#print axioms measured_Casimir
end AdS5CFT4.Localization.WallHiggs
