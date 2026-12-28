import AdS5CFT4.SUSY.SchurCurrentWick
import Mathlib.Analysis.Calculus.Deriv.Inv
/-! Actual stress tensor fourth-order Wick pole and stress-letter OPE.
The input fields are one even symplectic pair and one odd bc pair.
The Leibniz derivative signs follow from the actual reciprocal kernel;
the alternating Wick crossing sign is explicit for odd fields. -/
noncomputable section
namespace AdS5CFT4.SUSY.Schur
open Finset Matrix
lemma actual_z {z w:ℝ}(H:z-w≠0):
 HasDerivAt (fun t:ℝ=>(t-w)⁻¹) (-(z-w)⁻¹^2) z:=by
 convert (((hasDerivAt_id z).sub_const w).inv H) using 1
 · rfl
 · simp <;>ring
lemma actual_w {z w:ℝ}(H:z-w≠0):
 HasDerivAt (fun t:ℝ=>(z-t)⁻¹) ((z-w)⁻¹^2) w:=by
 convert (((hasDerivAt_id w).const_sub z).inv H) using 1
 · rfl
 · simp <;>ring
lemma actual_mixed {z w:ℝ}(H:z-w≠0):
 HasDerivAt (fun t:ℝ=>(t-w)⁻¹^2) (-2*(z-w)⁻¹^3) z:=by
 convert ((actual_z H).pow 2) using 1 <;>ring
def geps:M2:=!![0,1;1,0]
structure Atom where
 i:Fin 2
 d:ℕ
structure BilTerm where
 a:Atom
 b:Atom
 c:ℝ
def k(pair:M2)(a b:Atom):ℝ:=(-1:ℝ)^a.d*((a.d+b.d).factorial:ℝ)*pair a.i b.i
/-- The (1,3)(2,4) pairing crosses once; (1,4)(2,3) is nested. -/
def wickBoth(pair:M2)(odd:Bool)(a b:BilTerm):ℝ:=
 a.c*b.c*((if odd then -1 else 1)*k pair a.a b.a*k pair a.b b.b+k pair a.a b.b*k pair a.b b.a)
def sb:Fin 2→BilTerm:=![⟨⟨0,0⟩,⟨1,1⟩,1/2⟩,⟨⟨0,1⟩,⟨1,0⟩,-1/2⟩]
def bc:Fin 1→BilTerm:=![⟨⟨0,0⟩,⟨1,1⟩,-1⟩]
def centralPole {n:ℕ}(pair:M2)(odd:Bool)(T:Fin n→BilTerm):ℝ:=
 ∑i,∑j,wickBoth pair odd (T i) (T j)
theorem real_fourth_poles:
 centralPole eps false sb= -1/2 ∧ centralPole geps true bc= -1:=by
  norm_num [centralPole,wickBoth,sb,bc,k,eps,geps,Fin.sum_univ_two,Fin.sum_univ_one]
/-- Pole coefficients in T(z)Φᵢ(w). A differentiated contracted field
contributes a double pole and the first Taylor term of the survivor;
an undifferentiated contracted field contributes the simple pole. -/
def weightTerm(pair:M2)(odd:Bool)(b:BilTerm)(i:Fin 2)(X:Fin 2→ℕ→ℝ):ℝ:=
 b.c*((if odd then -1 else 1)*(if b.a.d=1 then k pair b.a ⟨i,0⟩*X b.b.i b.b.d else 0)+
   (if b.b.d=1 then k pair b.b ⟨i,0⟩*X b.a.i b.a.d else 0))
def transTerm(pair:M2)(odd:Bool)(b:BilTerm)(i:Fin 2)(X:Fin 2→ℕ→ℝ):ℝ:=
 b.c*((if odd then -1 else 1)*k pair b.a ⟨i,0⟩*X b.b.i (b.b.d+b.a.d)+
   k pair b.b ⟨i,0⟩*X b.a.i (b.a.d+b.b.d))
def weightPole {n:ℕ}(pair:M2)(odd:Bool)(T:Fin n→BilTerm)(i:Fin 2)(X:Fin 2→ℕ→ℝ):ℝ:=
 ∑j,weightTerm pair odd (T j) i X
def translationPole {n:ℕ}(pair:M2)(odd:Bool)(T:Fin n→BilTerm)(i:Fin 2)(X:Fin 2→ℕ→ℝ):ℝ:=
 ∑j,transTerm pair odd (T j) i X
theorem actual_sb_weight(i:Fin 2)(X:Fin 2→ℕ→ℝ):
 weightPole eps false sb i X=X i 0/2 ∧ translationPole eps false sb i X=X i 1:=by
  fin_cases i <;>constructor <;>norm_num [weightPole,translationPole,weightTerm,transTerm,sb,k,eps,Fin.sum_univ_two] <;>ring
theorem actual_bc_weight(i:Fin 2)(X:Fin 2→ℕ→ℝ):
 weightPole geps true bc i X=(if i=0 then X i 0 else 0) ∧
 translationPole geps true bc i X=X i 1:=by
  fin_cases i <;>norm_num [weightPole,translationPole,weightTerm,transTerm,bc,k,geps,Fin.sum_univ_one]
def virasoroCentral(D:ℕ):ℝ:=2*∑a:Fin D,(centralPole eps false sb+centralPole geps true bc)
theorem actual_central(D:ℕ):virasoroCentral D= -3*(D:ℝ):=by
  unfold virasoroCentral;rw [real_fourth_poles.1,real_fourth_poles.2];simp;ring
#print axioms actual_mixed
#print axioms real_fourth_poles
#print axioms actual_sb_weight
#print axioms actual_bc_weight
#print axioms actual_central
end AdS5CFT4.SUSY.Schur
