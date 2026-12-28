import AdS5CFT4.Gauge.IIBProductFrame
/-! Arbitrary nonlinear external Einstein geometry consistently uplifts
with a fixed round Einstein S5 and the canonical self-dual product
five-form. In adapted oriented regular frames, the genuine product
Ricci is block diagonal; the same actual coordinate five-form has its
full frame volume coefficients and satisfies the Bianchi identity.
Other fields are frozen (constant axiodilaton, vanishing three-forms);
this is the universal pure metric truncation, not the full SO(6) one. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBProduct
open Matrix Real Filter Set
open scoped Topology BigOperators
set_option maxRecDepth 3000
open AdS5CFT4.Moduli.IIB
open AdS5CFT4.Moduli.IIB.RR

def externalEinstein (P:Patch)(x:X)(L:ℝ):Prop:=(ricci P x:M)=(-(4/L^2):ℝ)•P.g x
def internalEinstein (P:Patch)(x:X)(L:ℝ):Prop:=(ricci P x:M)=(4/L^2:ℝ)•P.g x

def tenEinstein(A B:Patch)(x:XX)(E F:M)(L:ℝ):Prop:=
  ∀i j:J,frameProductRicci A B x E F i j=RRstress (4/L) (join i) (join j)

theorem physical_source_left {L:ℝ}(lp:0<L)(i j:I):
    RRstress (4/L) (join (Sum.inl i)) (join (Sum.inl j))=(-(4/L^2):ℝ)*flat5 i j:=by
  rw [left_src]
  field_simp [lp.ne'] <;>ring

theorem physical_source_right {L:ℝ}(lp:0<L)(i j:I):
    RRstress (4/L) (join (Sum.inr i)) (join (Sum.inr j))=(4/L^2:ℝ)*(1:M) i j:=by
  rw [right_src]
  simp only [Matrix.one_apply]
  field_simp [lp.ne'] <;>ring

theorem ten_equations_iff(A B:Patch)(x:XX)(ha:x.1∈A.U)(hb:x.2∈B.U)
    (E:OrientedFrame (A.g x.1) flat5)(F:OrientedFrame (B.g x.2) 1){L:ℝ}(lp:0<L):
    tenEinstein A B x E.E F.E L ↔ externalEinstein A x.1 L ∧ internalEinstein B x.2 L:=by
  unfold tenEinstein externalEinstein internalEinstein
  have T:=actual_frame_split A B x ha hb E.E F.E
  constructor
  · intro h
    refine ⟨(einstein_iff_frame E _ _).mp ?_,(einstein_iff_frame F _ _).mp ?_⟩
    · ext i j
      have K:=h (.inl i) (.inl j)
      rw [T,physical_source_left lp] at K
      exact K
    · ext i j
      have K:=h (.inr i) (.inr j)
      rw [T,physical_source_right lp] at K
      exact K
  · rintro ⟨hA,hB⟩ i j
    rw [T,hA,hB,pull_smul,pull_smul,E.isometry,F.isometry]
    cases i with
    | inl i=>cases j with
      | inl j=>exact (physical_source_left lp i j).symm
      | inr j=>exact (mixed_src (4/L) i j).1.symm
    | inr i=>cases j with
      | inl j=>exact (mixed_src (4/L) j i).2.symm
      | inr j=>exact (physical_source_right lp i j).symm

theorem pure_gravity_product(A B:Patch)(x:XX)(ha:x.1∈A.U)(hb:x.2∈B.U)
    (E:OrientedFrame (A.g x.1) flat5)(F:OrientedFrame (B.g x.2) 1){L:ℝ}(lp:0<L)
    (sphere:internalEinstein B x.2 L)
    (dA:∀i j,DifferentiableAt ℝ (fun y=>A.g y i j) x.1)
    (dB:∀i j,DifferentiableAt ℝ (fun y=>B.g y i j) x.2):
    (tenEinstein A B x E.E F.E L ↔ externalEinstein A x.1 L) ∧
    HodgePair (F5 (4/L)) (F5 (4/L)) ∧
    extDeriv (actualF5 A B (4/L)) x=0 ∧
    actualF5 A B (4/L) x (leftVec E.E)=-(4/L) ∧
    actualF5 A B (4/L) x (rightVec F.E)=4/L:=by
  refine ⟨?_,star_selfdual _,actual_F5_closed A B x ha hb dA dB _,
    actual_F5_on_left A B x E _,actual_F5_on_right A B x F _⟩
  rw [ten_equations_iff A B x ha hb E F lp]
  simp [sphere]

#print axioms physical_source_left
#print axioms physical_source_right
#print axioms ten_equations_iff
#print axioms pure_gravity_product
end AdS5CFT4.Gauge.IIBProduct
