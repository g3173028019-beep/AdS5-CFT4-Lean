import AdS5CFT4.Protected.IIBFirstMassiveNonzeroModes
import AdS5CFT4.Protected.IIBFirstMassiveOddBasis
import AdS5CFT4.Protected.IIBFirstMassiveBosonBranch
import AdS5CFT4.Protected.IIBFirstMassiveZeroModes
import AdS5CFT4.Perturbative.FlatShortStringMass

/-! First massive type-IIB closed-string level above the free
GS massless ground. Each mover has the two measured eight-state
degree-one oscillator branches times the sixteen actual zero-mode
components. The identification of the GS light-cone Spin(8) ground
states as 8_v (even), 8_c (odd), and of its fermionic oscillator as
8_s, is the standard flat-space triality/quantization input.
No curved-background interaction or exact Konishi dimension is assumed. -/
noncomputable section
namespace AdS5CFT4.Protected.IIBMassive
open AdS5CFT4.SUSY.IIBSpin (S16 M16)
open scoped Classical

/-- Distinct bosonic and fermionic analytic oscillator realizations;
their nonzero normalized ground-to-first states were proved above. -/
abbrev FirstOsc := I8⊕I8
abbrev FirstMover:= S16×FirstOsc
abbrev FirstClosed:=FirstMover×FirstMover

def oscParity:FirstOsc→Bool:=Sum.elim (fun _=>false) (fun _=>true)
def moverParity(q:FirstMover):Bool:=xor (oscParity q.2) (chiralityPositive q.1)
abbrev ParityMover(p:Bool):={q:FirstMover // moverParity q=p}
abbrev EvenMover:=ParityMover false
abbrev OddMover:=ParityMover true

@[simp] lemma zero_card:Fintype.card S16=16:=by decide
@[simp] lemma trans_card:Fintype.card I8=8:=by decide
theorem mover_count:Fintype.card FirstMover=256:=by simp [FirstMover,FirstOsc]
theorem actual_closed_count:Fintype.card FirstClosed=65536:=by
 rw [Fintype.card_prod,mover_count]

def parityEquiv(p:Bool):ParityMover p≃((Half p×I8)⊕(Half (!p)×I8)) where
 toFun q:=match H:q.val.2 with
 | .inl i=>.inl (⟨q.val.1,by simpa [moverParity,oscParity,H] using q.property⟩,i)
 | .inr i=>.inr (⟨q.val.1,by
    have E:=q.property
    simp only [moverParity,H,oscParity,Sum.elim_inr] at E
    cases p <;>cases h:chiralityPositive q.val.1 <;>simp_all⟩,i)
 invFun q:=match q with
 | .inl (s,i)=>⟨(s.val,.inl i),by simpa [moverParity,oscParity] using s.property⟩
 | .inr (s,i)=>⟨(s.val,.inr i),by
    have E:=s.property
    simp only [moverParity,oscParity,Sum.elim_inr]
    cases p <;>cases h:chiralityPositive s.val <;>simp_all⟩
 left_inv q:=by rcases q with ⟨⟨s,i|i⟩,H⟩ <;>rfl
 right_inv q:=by rcases q with ⟨s,i⟩|⟨s,i⟩ <;>rfl

theorem parity_count(p:Bool):Fintype.card (ParityMover p)=128:=by
 rw [Fintype.card_congr (parityEquiv p),Fintype.card_sum,Fintype.card_prod,Fintype.card_prod]
 simp [half_dimension]
theorem mover_parity_count:Fintype.card EvenMover=128 ∧ Fintype.card OddMover=128:=
 ⟨parity_count false,parity_count true⟩
abbrev EvenClosed:= {q:FirstClosed // xor (moverParity q.1) (moverParity q.2)=false}
abbrev OddClosed:= {q:FirstClosed // xor (moverParity q.1) (moverParity q.2)=true}

def evenClosedEquiv:EvenClosed≃ ((EvenMover×EvenMover)⊕(OddMover×OddMover)) where
 toFun v:=if H:moverParity v.val.1=false then
   .inl (⟨v.val.1,H⟩,⟨v.val.2,by have E:=v.property;simp [H] at E;exact E⟩)
  else .inr (⟨v.val.1,Bool.eq_true_of_not_eq_false H⟩,⟨v.val.2,by
    have E:=v.property
    rw [Bool.eq_true_of_not_eq_false H] at E
    cases e:moverParity v.val.2 <;>simp [e] at E ⊢
    ⟩)
 invFun p:=match p with
 | .inl (a,b)=>⟨(a.val,b.val),by simp [a.property,b.property]⟩
 | .inr (a,b)=>⟨(a.val,b.val),by simp [a.property,b.property]⟩
 left_inv p:=by
  apply Subtype.ext
  dsimp only
  split_ifs <;>rfl
 right_inv p:=by rcases p with ⟨a,b⟩|⟨a,b⟩ <;>simp [a.property,b.property]

theorem even_closed_count:Fintype.card EvenClosed=32768:=by
 rw [Fintype.card_congr evenClosedEquiv,Fintype.card_sum,Fintype.card_prod,Fintype.card_prod,mover_parity_count.1,mover_parity_count.2]

/-- Actual oscillator vectors, using both independently verified
Gaussian-coordinate and exterior insertion/removal number operators.
Parity and zero-mode labels do not change the oscillator occupation. -/
abbrev ExcitedState:=Bosc⊕Fosc
def actualExcitation:FirstOsc→ExcitedState:=Sum.elim (fun i=>.inl (bfirst i)) (fun i=>.inr (ffirst i))
def actualNumber:ExcitedState→ExcitedState:=Sum.elim (fun v=>.inl (bnumber v)) (fun v=>.inr (fnumber v))

theorem actual_mode_one(q:FirstMover):actualNumber (actualExcitation q.2)=actualExcitation q.2:=by
 rcases q.2 with i|i <;>simp [actualNumber,actualExcitation,bone_energy,fone_energy]

theorem actual_closed_level_match(q:FirstClosed):
 actualNumber (actualExcitation q.1.2)=actualExcitation q.1.2 ∧
 actualNumber (actualExcitation q.2.2)=actualExcitation q.2.2:=
 ⟨actual_mode_one q.1,actual_mode_one q.2⟩

theorem first_massive_scale {α L lam:ℝ}(A:0<α)(R:0<L)(E:L^4=lam*α^2):
 L*Real.sqrt (4/α)=2*Real.sqrt (Real.sqrt lam):=by
 have H:Real.sqrt lam=L^2/α:=by
   have E':lam=(L^2/α)^2:=by rw [div_pow];apply (eq_div_iff (by positivity:α^2≠0)).2;linear_combination -E
   rw [E',Real.sqrt_sq (by positivity)]
 exact AdS5CFT4.Perturbative.PPWave.Flat.first_massive_radius A R H

#print axioms actual_closed_count
#print axioms mover_parity_count
#print axioms even_closed_count
#print axioms actual_closed_level_match
#print axioms first_massive_scale
end AdS5CFT4.Protected.IIBMassive
