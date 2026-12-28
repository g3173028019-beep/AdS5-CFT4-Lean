import AdS5CFT4.Moduli.SE5DynamicTenTauContraction
noncomputable section
namespace AdS5CFT4.Moduli.SE5DynamicF5SelfDual
open Finset Real AdS5CFT4.Moduli.SE5DynamicTenTauContraction
open scoped BigOperators
abbrev ASlot:=Finset (Fin 5)
abbrev KSlot:=Finset (Fin 4)
def orient {n:ℕ}(S:Finset (Fin n)):ℤ:=(-1:ℤ)^(∑i∈S,((Sᶜ).filter (fun j=>j < i)).card)
def lor(S:ASlot):ℤ:=if (0:Fin 5)∈S then -1 else 1
def extSign(S:ASlot):ℤ:=orient Sᶜ*lor Sᶜ
set_option maxRecDepth 4000 in
lemma actual_ext_sign:∀S:ASlot,extSign S*extSign Sᶜ= -1:=by decide
def starE(A:ASlot→ℝ)(S:ASlot):ℝ:=(extSign S:ℝ)*A Sᶜ
lemma actual_ext_star_square(A:ASlot→ℝ)(S:ASlot):starE (starE A) S= -A S:=by
 unfold starE;rw [compl_compl]
 have H:((extSign S:ℝ))*((extSign Sᶜ:ℝ))= -1:=by exact_mod_cast actual_ext_sign S
 rw [←mul_assoc,H,neg_one_mul]
def starK(A:KSlot→ℝ)(S:KSlot):ℝ:=(orient Sᶜ:ℝ)*A Sᶜ
def Jint(S:KSlot):ℤ:=if S={(0:Fin 4),1} ∨ S={(2:Fin 4),3} then 1 else 0
def J(S:KSlot):ℝ:=Jint S
set_option maxRecDepth 4000 in
lemma actual_J_sign:∀S:KSlot,orient Sᶜ*Jint Sᶜ=Jint S:=by decide
lemma actual_KE_star_J(S:KSlot):starK J S=J S:=by unfold starK J;exact_mod_cast actual_J_sign S
def JJ(S:KSlot):ℝ:=if S=univ then 2 else 0
lemma actual_KE_star_JJ:starK JJ ∅=2:=by norm_num [starK,JJ,orient,Fin.sum_univ_succ]
def scale(w:ℝ)(p q r:ℕ):ℝ:=sqrt |(Matrix.diagonal (metG w)).det| * w^(p+r)*(1/w)^q
def parity(p q r:ℕ):ℝ:= -(-1:ℝ)^(q*(5-p)+r*((5-p)+(4-q)))
lemma actual_scales(w:ℝ)(hw:0<w):scale w 5 0 0=w^4 ∧ scale w 0 4 1=1/w^4 ∧
 scale w 3 2 0=1 ∧ scale w 2 2 1=1 ∧ scale w 1 4 0=1/w^4 ∧ scale w 4 0 1=w^4:=by
 simp only [scale,actual_warp_volume w hw];refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>norm_num <;>field_simp [hw.ne'] <;>ring
theorem actual_F5_selfdual_coefficients(w Z:ℝ)(hw:0<w):
 parity 5 0 0*(-1)*scale w 5 0 0*(4*Z/w^4)/2=2*Z ∧
 parity 0 4 1*scale w 0 4 1*(2*Z)*2=4*Z/w^4 ∧
 parity 3 2 0*(-1)*scale w 3 2 0=1 ∧ parity 2 2 1*scale w 2 2 1=1 ∧
 parity 1 4 0*2*scale w 1 4 0= -2/w^4 ∧
 parity 4 0 1*(-1)*(1/2)*scale w 4 0 1*(-2/w^4)=1:=by
 obtain ⟨A,B,C,D,E,F⟩:=actual_scales w hw
 rw [A,B,C,D,E,F]
 refine ⟨?_,?_,?_,?_,?_,?_⟩ <;>norm_num [parity] <;>field_simp [hw.ne'] <;>ring
#print axioms actual_ext_star_square
#print axioms actual_KE_star_J
#print axioms actual_KE_star_JJ
#print axioms actual_scales
#print axioms actual_F5_selfdual_coefficients
end AdS5CFT4.Moduli.SE5DynamicF5SelfDual
