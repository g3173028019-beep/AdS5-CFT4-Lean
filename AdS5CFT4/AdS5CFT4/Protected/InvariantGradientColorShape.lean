import AdS5CFT4.Protected.InvariantGradientWard
/-! The elementary matrix-unit consequences of the actual color Ward
identity. Derive both diagonal and off-diagonal entries, including the
two-color exceptional small-rank configuration; no irreducibility
assumption on an abstract representation is used. -/
noncomputable section
namespace AdS5CFT4.Protected.InvariantGradient
open scoped Classical
variable {N:ℕ}
abbrev Block(N:ℕ):=Fin N→Fin N→Fin N→Fin N→ℂ
def Law(B:Block N):Prop:=∀a b u v k l:Fin N,
 (if v=b then B u a k l else 0)-(if u=a then B b v k l else 0)=
 (if l=a then B u v k b else 0)-(if k=b then B u v a l else 0)
def D(B:Block N)(i j:Fin N):ℂ:=B i i j j
def E(B:Block N)(i j:Fin N):ℂ:=B i j i j

theorem off_only(B:Block N)(W:Law B)(u v k l:Fin N)(H:u≠v)(J:¬(u=k∧v=l)):
 B u v k l=0:=by
 have A:=W u u u v k l
 have C:=W v v u v k l
 by_cases K:k=u
 · subst k
   have L:l≠v:=fun h=>J ⟨rfl,h.symm⟩
   simp [H,Ne.symm H,L] at C
   exact C
 · by_cases L:l=u
   · subst l
     simp [H,Ne.symm H,K] at A
     linear_combination -A/2
   · simp [H,Ne.symm H,K,L] at A
     exact A

theorem diag_off_zero(B:Block N)(W:Law B)(u k l:Fin N)(H:k≠l):
 B u u k l=0:=by
 have A:=W k k u u k l
 by_cases U:u=k
 · simpa [U,H,Ne.symm H] using A.symm
 · simpa [U,H,Ne.symm H] using A.symm

lemma off_diag_left(B:Block N)(W:Law B)(a b:Fin N)(H:a≠b):
 E B b a=D B a a-D B a b:=by
 have A:=W a b a a b a
 simp [H,Ne.symm H,D,E] at *
 linear_combination -A
lemma off_diag_right(B:Block N)(W:Law B)(a b:Fin N)(H:a≠b):
 E B b a=D B b b-D B b a:=by
 have A:=W a b b b b a
 simp [H,Ne.symm H,D,E] at *
 exact A
lemma off_column(B:Block N)(W:Law B)(a b:Fin N)(H:a≠b):
 E B a b=D B a a-D B b a:=by
 have A:=W a b a b a a
 simp [H,Ne.symm H,D,E] at *
 exact A.symm

lemma off_symm(B:Block N)(W:Law B)(a b:Fin N)(H:a≠b):E B a b=E B b a:=by
 rw [off_diag_left B W b a (Ne.symm H),off_diag_right B W a b H]
lemma diag_symm(B:Block N)(W:Law B)(a b:Fin N):D B a b=D B b a:=by
 by_cases H:a=b
 · simp [H]
 · have A:=off_diag_left B W a b H
   have C:=off_column B W a b H
   rw [off_symm B W a b H] at C
   linear_combination A-C
lemma diag_equal(B:Block N)(W:Law B)(a b:Fin N):D B a a=D B b b:=by
 by_cases H:a=b
 · simp [H]
 · have A:=off_diag_left B W a b H
   rw [off_diag_right B W a b H,diag_symm B W b a] at A
   linear_combination -A

lemma cross_row(B:Block N)(W:Law B)(c a b:Fin N)(A:c≠a)(C:c≠b):
 D B c a=D B c b:=by
 have H:=W a b c c b a
 simp [A,C,D] at *
 linear_combination H

theorem cross_common(B:Block N)(W:Law B)(a b c d:Fin N)(A:a≠b)(C:c≠d):
 D B a b=D B c d:=by
 by_cases H:a=c
 · subst c;exact cross_row B W a b d A C
 · rw [cross_row B W a b c A H,diag_symm B W a c,cross_row B W c a d (Ne.symm H) C]

#print axioms off_only
#print axioms diag_off_zero
#print axioms diag_equal
#print axioms cross_common
end AdS5CFT4.Protected.InvariantGradient
