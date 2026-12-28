import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Tactic
/-! # Actual source coefficient of the NG four-leg contact vertex
The negative of the bosonic quartic density is
 Y² tr(H)/4 − tr(H)²/8 + tr(H²)/4.
For four independent sources J_i with polarizations and legs, B_ij
is the symmetric bilinear internal contraction, D_ij the symmetric
gradient dot product, K_i the undifferentiated scalar. Expanding
these three contractions gives the literal ordered quartic source
polynomial below. Compute its actual MvPolynomial coefficient of
J₀J₁J₂J₃ and reduce the 24 distinct assignments to the three pairings.
No additional disconnected or exchange vertex is assumed.
-/
open Finset MvPolynomial Finsupp
noncomputable section
namespace AdS5CFT4.Localization.DefectQuarticSource
abbrev I:=Fin 4
abbrev Tuple:=(I×I)×(I×I)
abbrev Form:=I→I→ℝ

def distinct (p:Tuple):Prop:=
  p.1.1≠p.1.2 ∧p.1.1≠p.2.1 ∧p.1.1≠p.2.2 ∧p.1.2≠p.2.1 ∧p.1.2≠p.2.2 ∧p.2.1≠p.2.2
instance (p:Tuple):Decidable (distinct p):=by unfold distinct;infer_instance
def orderSet:Finset Tuple:=univ.filter distinct
def explicitOrders:Finset Tuple:=
  {((0,1),(2,3)),((0,1),(3,2)),((0,2),(1,3)),((0,2),(3,1)),((0,3),(1,2)),((0,3),(2,1)),
   ((1,0),(2,3)),((1,0),(3,2)),((1,2),(0,3)),((1,2),(3,0)),((1,3),(0,2)),((1,3),(2,0)),
   ((2,0),(1,3)),((2,0),(3,1)),((2,1),(0,3)),((2,1),(3,0)),((2,3),(0,1)),((2,3),(1,0)),
   ((3,0),(1,2)),((3,0),(2,1)),((3,1),(0,2)),((3,1),(2,0)),((3,2),(0,1)),((3,2),(1,0))}
theorem orders:orderSet=explicitOrders:=by decide

def exponent(p:Tuple):I→₀ℕ:=
  single p.1.1 1+single p.1.2 1+single p.2.1 1+single p.2.2 1
def target:I→₀ℕ:=single 0 1+single 1 1+single 2 1+single 3 1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 500000 in
theorem exponent_iff(p:Tuple):exponent p=target↔distinct p:=by
  rw [Finsupp.ext_iff]
  have H:∀p:Tuple,(∀i:I,exponent p i=target i)↔distinct p:=by
    simp only [exponent,target,Finsupp.add_apply,Finsupp.single_apply]
    decide
  exact H p

def term (K:I→ℝ)(B D:Form)(i j k l:I):ℝ:=
  B i j*B k l*(K i*K j*D k l/4-D i j*D k l/8+D i k*D j l/4)

def sourcePoly(K:I→ℝ)(B D:Form):MvPolynomial I ℝ:=
  ∑p:Tuple,monomial (exponent p) (term K B D p.1.1 p.1.2 p.2.1 p.2.2)
def coefficient(K:I→ℝ)(B D:Form):ℝ:=(sourcePoly K B D).coeff target
def channel(K:I→ℝ)(B D:Form)(i j k l:I):ℝ:=
  B i j*B k l*(K i*K j*D k l+K k*K l*D i j-D i j*D k l+D i k*D j l+D i l*D j k)

theorem measured_coefficient(K:I→ℝ)(B D:Form):
    coefficient K B D=∑p∈orderSet,term K B D p.1.1 p.1.2 p.2.1 p.2.2:=by
  unfold coefficient sourcePoly orderSet
  rw [MvPolynomial.coeff_sum,Finset.sum_filter]
  simp only [MvPolynomial.coeff_monomial]
  apply sum_congr rfl
  intro p _
  by_cases H:distinct p
  · simp [H,((exponent_iff p).mpr H).symm]
  · have N:exponent p≠target:=fun E ↦H (exponent_iff p |>.mp E)
    simp [H,N,Ne.symm N]

theorem three_pairings(K:I→ℝ)(B D:Form)
    (HB:∀i j,B i j=B j i)(HD:∀i j,D i j=D j i):
    coefficient K B D=channel K B D 0 1 2 3+channel K B D 0 2 1 3+channel K B D 0 3 1 2:=by
  rw [measured_coefficient,orders,explicitOrders]
  simp [term,channel]
  simp only [HB 1 0,HB 2 0,HB 3 0,HB 2 1,HB 3 1,HB 3 2,
    HD 1 0,HD 2 0,HD 3 0,HD 2 1,HD 3 1,HD 3 2]
  ring

#print axioms orders
#print axioms exponent_iff
#print axioms measured_coefficient
#print axioms three_pairings
end AdS5CFT4.Localization.DefectQuarticSource
