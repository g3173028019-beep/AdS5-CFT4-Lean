import Mathlib
/-! The unbarred metric contraction in the actual local IIB G3
kinetic variation δτ G3·G3. In an increasing-slot 5+5 coordinate
coframe the internal potential φ(x)W(y) has original derivative
bidegrees (1,2) and (0,3), as previously checked in IIBInternalProduct.
We independently contract all its original 3-form slots bilinearly,
not by substituting the Hermitian G3 norm or a mass formula. -/
noncomputable section
namespace AdS5CFT4.Protected.InternalG3Tau
open Finset Complex
open scoped Classical
abbrev Idx:=Fin 5
abbrev Slot:=Finset Idx
abbrev Coeff:=Slot→ℂ
def eps(I:Slot):ℂ:=if (0:Idx)∈I then -1 else 1
def pairA(a:ℝ)(p:ℕ)(C D:Coeff):ℂ:=
 ∑I:Slot,if I.card=p then eps I*C I*D I/((a:ℂ)^2)^p else 0
def pairS(b:ℝ)(q:ℕ)(C D:Coeff):ℂ:=
 ∑J:Slot,if J.card=q then C J*D J/((b:ℂ)^2)^q else 0
def bilinear10(a b:ℝ)(G H:Slot→Slot→ℂ):ℂ:=
 ∑I:Slot,∑J:Slot,if I.card+J.card=3 then
 eps I*G I J*H I J/(((a:ℂ)^2)^I.card*((b:ℂ)^2)^J.card) else 0
def actualG(A B C D:Coeff)(I J:Slot):ℂ:=
 (if I.card=1∧J.card=2 then A I*B J else 0)+
 (if I.card=0∧J.card=3 then C I*D J else 0)

lemma point_split(a b:ℝ)(A B C D E F G H:Coeff)(I J:Slot):
 (if I.card+J.card=3 then eps I*actualG A B C D I J*actualG E F G H I J/
 (((a:ℂ)^2)^I.card*((b:ℂ)^2)^J.card) else 0)=
 (if I.card=1 then eps I*A I*E I/((a:ℂ)^2)^1 else 0)*
  (if J.card=2 then B J*F J/((b:ℂ)^2)^2 else 0)+
 (if I.card=0 then eps I*C I*G I else 0)*
  (if J.card=3 then D J*H J/((b:ℂ)^2)^3 else 0):=by
 by_cases X:I.card=1∧J.card=2
 · have Y:¬(I.card=0∧J.card=3):=by omega
   have Z:I.card≠0:=by omega
   simp [actualG,X,X.1,X.2,Y,Z,div_mul_div_comm] <;>ring
 by_cases X':I.card=0∧J.card=3
 · have Z:I.card≠1:=by omega
   simp [actualG,X,X',X'.1,X'.2,Z,div_mul_div_comm] <;>ring
 by_cases I1:I.card=1 <;>by_cases I0:I.card=0 <;>by_cases J2:J.card=2 <;>by_cases J3:J.card=3 <;>
   simp_all [actualG]

theorem actual_bilinear_split(a b:ℝ)(A B C D E F G H:Coeff):
 bilinear10 a b (actualG A B C D) (actualG E F G H)=
 pairA a 1 A E*pairS b 2 B F+pairA a 0 C G*pairS b 3 D H:=by
 unfold bilinear10
 simp_rw [point_split,sum_add_distrib,←mul_sum]
 unfold pairA pairS
 simp only [pow_zero,div_one]
 rw [←sum_mul,←sum_mul]

/-- Hodge sign of the increasing slot followed by its complement.
Its square is one, independently of the chosen orientation. -/
def starSign(J:Slot):ℂ:=(-1:ℂ)^(∑i∈J,((Jᶜ).filter (fun j => j < i)).card)
lemma sign_sq(J:Slot):starSign J^2=1:=by
 unfold starSign
 rw [pow_right_comm]
 norm_num
def complementPerm:Equiv.Perm Slot:=
 ⟨fun J=>Jᶜ,fun J=>Jᶜ,fun J=>compl_compl J,fun J=>compl_compl J⟩

def star2(b:ℝ)(W:Coeff)(J:Slot):ℂ:=(b:ℂ)*starSign Jᶜ*W Jᶜ

set_option maxRecDepth 4000 in
/-- The actual Euclidean Hodge gains one power of b in mapping a
two-form to a three-form. Opposite curl eigenvalues give a positive
unbarred bilinear coefficient μ² in the paired three-form slot. -/
theorem opposite_curl_pair(b mu:ℝ)(hb:b≠0)(W V D E:Coeff)
 (plus:∀J:Slot,J.card=3→D J=I*(mu:ℂ)*star2 b W J)
 (minus:∀J:Slot,J.card=3→E J=I*(-(mu:ℂ))*star2 b V J):
 pairS b 3 D E=(mu:ℂ)^2*pairS b 2 W V:=by
 have P(J:Slot):(if J.card=3 then D J*E J/((b:ℂ)^2)^3 else 0)=
   (if Jᶜ.card=2 then (mu:ℂ)^2*(W Jᶜ*V Jᶜ/((b:ℂ)^2)^2) else 0):=by
   have T:J.card=3↔Jᶜ.card=2:=by
     rw [card_compl,show Fintype.card Idx=5 by decide]
     have B:J.card≤5:=by simpa using card_le_univ J
     omega
   by_cases K:J.card=3
   · rw [if_pos K,if_pos (T.mp K)]
     have Q:D J*E J=(mu:ℂ)^2*(b:ℂ)^2*(W Jᶜ*V Jᶜ):=by
       rw [plus J K,minus J K]
       unfold star2
       calc
         _=(- (I*I))*(mu:ℂ)^2*(b:ℂ)^2*starSign Jᶜ^2*(W Jᶜ*V Jᶜ):=by ring
         _=_:=by rw [Complex.I_mul_I,neg_neg,sign_sq];ring
     rw [Q]
     field_simp [show (b:ℂ)≠0 by exact_mod_cast hb] <;>ring

   · rw [if_neg K,if_neg (fun H=>K (T.mpr H))]
 unfold pairS
 simp_rw [P]
 have X:(∑J:Slot,if Jᶜ.card=2 then (mu:ℂ)^2*(W Jᶜ*V Jᶜ/((b:ℂ)^2)^2) else 0)=
   ∑J:Slot,if J.card=2 then (mu:ℂ)^2*(W J*V J/((b:ℂ)^2)^2) else 0:=
   Equiv.sum_comp complementPerm (fun J:Slot=>if J.card=2 then (mu:ℂ)^2*(W J*V J/((b:ℂ)^2)^2) else 0)
 rw [X,mul_sum]
 apply sum_congr rfl;intro J _;split_ifs <;>simp

#print axioms actual_bilinear_split
#print axioms opposite_curl_pair
end AdS5CFT4.Protected.InternalG3Tau
