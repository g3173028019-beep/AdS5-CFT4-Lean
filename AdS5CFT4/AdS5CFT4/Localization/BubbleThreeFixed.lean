import AdS5CFT4.Localization.BubbleThreeADHM
/-! Full fixed-orbit classification in the two-node stable complex
ADHM resolution. Stability is exactly reachability of both graded
one-dimensional nodes from the nonzero framings. A torus orbit is
fixed if every nonzero torus element can be compensated by nonzero
complex gauge scalings at the two nodes. A single generic evaluation
(t,c)=(2,3) suffices for necessity, with exact converse for all t,c. -/
noncomputable section
namespace AdS5CFT4.Localization.BubbleThree

def stable(d:Data):Prop:=
  (d.ih≠0 ∨ (d.b≠0 ∧ d.il≠0)) ∧
  (d.il≠0 ∨ (d.a≠0 ∧ d.ih≠0))
def gradedStable(d:Data):Prop:=
  ∀H L:Prop,(d.ih≠0→H)→(d.il≠0→L)→(d.a≠0→H→L)→(d.b≠0→L→H)→H∧L
theorem actual_stability(d:Data):gradedStable d↔stable d:=by
  unfold gradedStable stable
  constructor
  · intro H
    apply H
    all_goals tauto
  · rintro ⟨HH,LL⟩ H L F G A B
    constructor
    · rcases HH with U|⟨U,V⟩
      · exact F U
      · exact B U (G V)
    · rcases LL with U|⟨U,V⟩
      · exact G U
      · exact A U (F V)

-- Multiplicative torus character t=e^(iε/2), c=e^(ia).
-- Equations are the actual compensated action after clearing nonzero scalings.
structure Compensated(d:Data)(t c gH gL:ℂ):Prop where
  A:t*gL*d.a=gH*d.a
  B:t*gH*d.b=gL*d.b
  IH:t*gH*d.ih=c*d.ih
  IL:t*c*gL*d.il=d.il
  JH:t*c*d.jh=gH*d.jh
  JL:t*d.jl=c*gL*d.jl
def fixed(d:Data):Prop:=
  ∀t c:ℂ,t≠0→c≠0→∃gH gL:ℂ,gH≠0∧gL≠0∧Compensated d t c gH gL

def both(d:Data):Prop:=d.ih≠0∧d.il≠0∧d.a=0∧d.b=0∧d.jh=0∧d.jl=0
def down(d:Data):Prop:=d.ih≠0∧d.a≠0∧d.il=0∧d.b=0∧d.jh=0∧d.jl=0
def up(d:Data):Prop:=d.il≠0∧d.b≠0∧d.ih=0∧d.a=0∧d.jh=0∧d.jl=0

theorem necessary(d:Data)(S:stable d)(F:fixed d):both d ∨ down d ∨ up d:=by
  obtain ⟨gH,gL,H,L,C⟩:=F 2 3 (by norm_num) (by norm_num)
  have hi(dH:d.ih≠0):gH=3/2:=by
    have E:=mul_right_cancel₀ dH C.IH
    linear_combination E/2
  have li(dL:d.il≠0):gL=1/6:=by
    have E:=mul_right_cancel₀ dL (show 2*3*gL*d.il=1*d.il by simpa using C.IL)
    linear_combination E/6
  by_cases IH:d.ih=0
  · have IL:d.il≠0:=by
      rcases S.1 with HH|⟨_,LL⟩
      · exact (HH IH).elim
      · exact LL
    have B:d.b≠0:=by rcases S.1 with HH|⟨BB,_⟩;exact (HH IH).elim;exact BB
    have gLeq:=li IL
    have gHeq:gH=1/12:=by
      have E:=mul_right_cancel₀ B C.B
      rw [gLeq] at E
      linear_combination E/2
    right;right
    refine ⟨IL,B,IH,?_,?_,?_⟩
    · by_contra A
      have E:=mul_right_cancel₀ A C.A
      rw [gHeq,gLeq] at E
      norm_num at E
    · by_contra J
      have E:=mul_right_cancel₀ J C.JH
      rw [gHeq] at E
      norm_num at E
    · by_contra J
      have E:=mul_right_cancel₀ J C.JL
      rw [gLeq] at E
      norm_num at E
  · have gHeq:=hi IH
    by_cases IL:d.il=0
    · have A:d.a≠0:=by rcases S.2 with LL|⟨AA,_⟩;exact (LL IL).elim;exact AA
      have gLeq:gL=3/4:=by
        have E:=mul_right_cancel₀ A C.A
        rw [gHeq] at E
        linear_combination E/2
      right;left
      refine ⟨IH,A,IL,?_,?_,?_⟩
      · by_contra B
        have E:=mul_right_cancel₀ B C.B
        rw [gHeq,gLeq] at E
        norm_num at E
      · by_contra J
        have E:=mul_right_cancel₀ J C.JH
        rw [gHeq] at E
        norm_num at E
      · by_contra J
        have E:=mul_right_cancel₀ J C.JL
        rw [gLeq] at E
        norm_num at E
    · have gLeq:=li IL
      left
      refine ⟨IH,IL,?_,?_,?_,?_⟩
      · by_contra A
        have E:=mul_right_cancel₀ A C.A
        rw [gHeq,gLeq] at E
        norm_num at E
      · by_contra B
        have E:=mul_right_cancel₀ B C.B
        rw [gHeq,gLeq] at E
        norm_num at E
      · by_contra J
        have E:=mul_right_cancel₀ J C.JH
        rw [gHeq] at E
        norm_num at E
      · by_contra J
        have E:=mul_right_cancel₀ J C.JL
        rw [gLeq] at E
        norm_num at E

theorem sufficient(d:Data)(H:both d ∨ down d ∨ up d):stable d∧moment d∧fixed d:=by
  rcases H with ⟨IH,IL,A,B,JH,JL⟩|⟨IH,A,IL,B,JH,JL⟩|⟨IL,B,IH,A,JH,JL⟩
  · refine ⟨⟨Or.inl IH,Or.inl IL⟩,?_,?_⟩
    · simp [moment,A,B,JH,JL]
    · intro t c T C
      refine ⟨c/t,1/(t*c),div_ne_zero C T,div_ne_zero one_ne_zero (mul_ne_zero T C),?_⟩
      constructor <;>simp [A,B,JH,JL] <;>field_simp [T,C] <;>simp
  · refine ⟨⟨Or.inl IH,Or.inr ⟨A,IH⟩⟩,?_,?_⟩
    · simp [moment,B,IL,JH,JL]
    · intro t c T C
      refine ⟨c/t,c/t^2,div_ne_zero C T,div_ne_zero C (pow_ne_zero _ T),?_⟩
      constructor <;>simp [B,IL,JH,JL] <;>field_simp [T,C] <;>simp <;>ring
  · refine ⟨⟨Or.inr ⟨B,IL⟩,Or.inl IL⟩,?_,?_⟩
    · simp [moment,A,IH,JH,JL]
    · intro t c T C
      refine ⟨1/(t^2*c),1/(t*c),div_ne_zero one_ne_zero (mul_ne_zero (pow_ne_zero _ T) C),
        div_ne_zero one_ne_zero (mul_ne_zero T C),?_⟩
      constructor <;>simp [A,IH,JH,JL] <;>field_simp [T,C] <;>simp <;>ring

theorem fixed_class(d:Data):stable d∧moment d∧fixed d↔both d∨down d∨up d:=
  ⟨fun H↦necessary d H.1 H.2.2,sufficient d⟩
#print axioms actual_stability
#print axioms fixed_class
end AdS5CFT4.Localization.BubbleThree
