import AdS5CFT4.Perturbative.HarmonicWordRotation
/-! # Reconstructed full selected oscillator transition coefficients from
signed graded words and the real massless angular kernel.
Enforce the actual two central-charge constraints, which force even total
and migrated occupation. The integrals are evaluated rather than presumed.
The input one-loop MHV operator is the angular rotation minus its forward
term; no higher-loop or off-shell identity is used. -/
noncomputable section
namespace AdS5CFT4.Perturbative.HarmonicCut
open Complex Real Matrix Finset MeasureTheory
open scoped BigOperators Interval
set_option backward.isDefEq.respectTransparency false
def moves (w:List Leg) (y:Sites):ℕ:=leftMoves w y+rightMoves w y
theorem number_split (w:List Leg) (y:Sites) (H:w.length=y.length):moves w y+stay w y=w.length:=by
  induction w generalizing y with
  | nil=>simp [moves,leftMoves,rightMoves,stay]
  | cons x w I=>
    cases y with
    | nil=>simp at H
    | cons z y=>
      have J:=I y (by simpa using H)
      rcases x with ⟨p,a⟩;cases p <;>cases z <;>
        simp [moves,leftMoves,rightMoves,stay,List.zip_cons_cons] at J ⊢ <;>omega
theorem parity_length (w:List Leg):
    (siteCharge false w+siteCharge true w-(w.length:ℤ))%2=0:=by
  induction w with
  | nil=>simp [siteCharge]
  | cons x w H=>
    rcases x with ⟨p,a⟩;cases p <;>cases a <;>
      simp [siteCharge,charge] at H ⊢ <;>omega
theorem migration_parity (w:List Leg) (y:Sites) (H:w.length=y.length):
    (siteCharge false w-siteCharge false (reassign w y)-(moves w y:ℤ))%2=0:=by
  induction w generalizing y with
  | nil=>simp [siteCharge,reassign,moves,leftMoves,rightMoves]
  | cons x w I=>
    cases y with
    | nil=>simp at H
    | cons z y=>
      have J:=I y (by simpa using H)
      rcases x with ⟨p,a⟩;cases p <;>cases z <;>cases a <;>
        simp [moves,leftMoves,rightMoves,siteCharge,reassign,charge,List.zip_cons_cons] at J ⊢ <;>omega
theorem even_occupations (w:List Leg) (y:Sites) (H:w.length=y.length)
    (W:physical w) (Y:physical (reassign w y)):
    ∃p q:ℕ,moves w y=2*p ∧ stay w y=2*q:=by
  have A:=parity_length w;have B:=migration_parity w y H
  rw [W.1,W.2] at A;rw [W.1,Y.1] at B
  have C:=number_split w y H
  refine ⟨moves w y/2,stay w y/2,?_,?_⟩ <;>omega
theorem angular_off (p q:ℕ):
    (∫θ:ℝ in (0:ℝ)..π/2,2*(Real.cos θ/Real.sin θ)*Real.sin θ^(2*(p+1))*Real.cos θ^(2*q))=
      (p.factorial:ℝ)*q.factorial/(p+q+1).factorial:=by
  rw [←moved_coefficient];unfold moved
  apply intervalIntegral.integral_congr;intro θ _;dsimp only
  by_cases S:Real.sin θ=0
  · simp [S,zero_pow (show 2*p+1≠0 by omega)]
  · rw [show 2*(p+1)=2*p+1+1 by omega,pow_succ (Real.sin θ)]
    rw [pow_succ (Real.cos θ)];field_simp [S] <;>ring
def angularCoeff (a b c:ℕ):ℝ:=
  if a+b=0 then harmonic (c/2) else -((-1:ℝ)^a)*
    (((a+b)/2-1).factorial:ℝ)*(c/2).factorial/((a+b)/2+c/2).factorial
theorem coefficient_nontrivial (p q a:ℕ) (A:a≤2*(p+1)):
    angularCoeff a (2*(p+1)-a) (2*q)=
      -((-1:ℝ)^a)*((p.factorial:ℝ)*q.factorial/(p+q+1).factorial):=by
  unfold angularCoeff
  have E:a+(2*(p+1)-a)=2*(p+1):=by omega
  rw [E];simp only [show 2*(p+1)≠0 by omega,ite_false,show (2*(p+1))/2=p+1 by omega,
    show 2*q/2=q by omega,Nat.add_sub_cancel]
  rw [show p+1+q=p+q+1 by omega];ring
def action (w:List Leg):Graded:=by
  classical
  exact ((choices w.length).map (fun y=>if physical (reassign w y) then
    algebraMap ℂ Graded (angularCoeff (leftMoves w y) (rightMoves w y) (stay w y):ℂ)*val (reassign w y) else 0)).sum
theorem measured_off (w:List Leg) (y:Sites) (H:w.length=y.length) (W:physical w)
    (Y:physical (reassign w y)) (N:moves w y≠0):
    ∃p q:ℕ,moves w y=2*(p+1) ∧ stay w y=2*q ∧
      angularCoeff (leftMoves w y) (rightMoves w y) (stay w y)=
      -((-1:ℝ)^leftMoves w y)*(∫θ:ℝ in (0:ℝ)..π/2,2*(Real.cos θ/Real.sin θ)*Real.sin θ^(2*(p+1))*Real.cos θ^(2*q)):=by
  obtain ⟨p,q,P,Q⟩:=even_occupations w y H W Y
  have A:p≠0:=by intro H;rw [H,mul_zero] at P;exact N P
  obtain ⟨p,rfl⟩:=Nat.exists_eq_succ_of_ne_zero A
  refine ⟨p,q,P,Q,?_⟩
  have L:leftMoves w y≤2*(p+1):=by unfold moves at P;omega
  have R:rightMoves w y=2*(p+1)-leftMoves w y:=by unfold moves at P;omega
  rw [R,Q,coefficient_nontrivial p q _ L,angular_off]
end AdS5CFT4.Perturbative.HarmonicCut
#print axioms AdS5CFT4.Perturbative.HarmonicCut.measured_off
