import AdS5CFT4.Protected.UpliftMagneticSelection
/-! # The original magnetic ε-contraction on the mixed Cartan sheet
Use the northern open patch µ=(p,q,0,0,0,s), s=sqrt(1−p²−q²).
At T=I the only nonzero gauged transverse spatial covector at the specified
external magnetic backgrounds is Dµ⁵ = gs A⁵⁶. No order-g source is put into
the Maxwell equation by hand: it comes from the actual moving covector in the
dual five-form. Here internal indices 1,...,6 are represented by Fin 6 = 0,...,5. -/
noncomputable section
namespace AdS5CFT4.Protected.CartanFlux
open Matrix BigOperators AdS5CFT4.Protected.Uplift
abbrev V:=Fin 6→ℝ
abbrev R6:=Matrix (Fin 6) (Fin 6) ℝ
def mu (p q s:ℝ):V:=![p,q,0,0,0,s]
def dP (sp:ℝ):V:=![1,0,0,0,0,sp]
def dQ (sq:ℝ):V:=![0,1,0,0,0,sq]
def D4 (y:ℝ):V:=![0,0,0,0,y,0]
def unit34a:V:=![0,0,1,0,0,0]
def unit34b:V:=![0,0,0,1,0,0]
def unit56a:V:=![0,0,0,0,1,0]
def unit56b:V:=![0,0,0,0,0,1]
/-- Original oriented 6-index symbol contracted on the first two fixed
Cartan plane vectors, three pulled-back Dµ covectors, and one position µ.
The six ε sign terms from permuting Dµ and both orientations of F are
accounted for by epsilon_antisym / contraction below, before using a minor. -/
def alt (a b c d e f:V):ℝ:=(Matrix.of ![a,b,c,d,e,f]).det
lemma swap_first (a b c d e f:V):alt b a c d e f= -alt a b c d e f:=by
  let A:R6:=Matrix.of ![a,b,c,d,e,f]
  have h:=Matrix.det_permute (Equiv.swap (0:Fin 6) 1) A
  have E:A.submatrix (Equiv.swap (0:Fin 6) 1) id=Matrix.of ![b,a,c,d,e,f]:=by
    ext i j;fin_cases i <;> rfl
  rw [E,Equiv.Perm.sign_swap (by decide)] at h;simpa [alt,A] using h
lemma swap_mid₁ (a b c d e f:V):alt a b d c e f= -alt a b c d e f:=by
  let A:R6:=Matrix.of ![a,b,c,d,e,f];have h:=Matrix.det_permute (Equiv.swap (2:Fin 6) 3) A
  have E:A.submatrix (Equiv.swap (2:Fin 6) 3) id=Matrix.of ![a,b,d,c,e,f]:=by ext i j;fin_cases i <;> rfl
  rw [E,Equiv.Perm.sign_swap (by decide)] at h;simpa [alt,A] using h
lemma swap_mid₂ (a b c d e f:V):alt a b c e d f= -alt a b c d e f:=by
  let A:R6:=Matrix.of ![a,b,c,d,e,f];have h:=Matrix.det_permute (Equiv.swap (3:Fin 6) 4) A
  have E:A.submatrix (Equiv.swap (3:Fin 6) 4) id=Matrix.of ![a,b,c,e,d,f]:=by ext i j;fin_cases i <;> rfl
  rw [E,Equiv.Perm.sign_swap (by decide)] at h;simpa [alt,A] using h
def alternatingThree (a b c d e f:V):ℝ:=
  alt a b c d e f-alt a b d c e f-alt a b c e d f+alt a b e c d f+alt a b d e c f-alt a b e d c f
lemma epsilon_antisym (a b c d e f:V):alternatingThree a b c d e f=6*alt a b c d e f:=by
  unfold alternatingThree
  rw [swap_mid₁ a b c d e f,swap_mid₂ a b c d e f,swap_mid₁ a b c e d f,
    swap_mid₂ a b d c e f,swap_mid₁ a b d e c f,swap_mid₂ a b c d e f,swap_mid₁ a b c d e f,
    swap_mid₂ a b d c e f,swap_mid₁ a b c d e f];ring
def sourceContraction (a b c d e f:V):ℝ:=(alternatingThree a b c d e f-alternatingThree b a c d e f)/12
lemma contraction (a b c d e f:V):sourceContraction a b c d e f=alt a b c d e f:=by
  rw [sourceContraction,epsilon_antisym,epsilon_antisym,swap_first];ring
lemma pop {n:ℕ} (A:Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (j:Fin (n+1)) (u:ℝ)
    (row:∀ i,A 0 i=if i=j then u else 0):
    A.det=(-1:ℝ)^(j:ℕ)*u*(A.submatrix Fin.succ j.succAbove).det:=by
  rw [Matrix.det_succ_row_zero,Finset.sum_eq_single j]
  · rw [row];simp
  · intro k _ h;rw [row];simp [h]
  · simp
/-- The same angular factor can be obtained directly by expanding the 6×6
physical minor. The opposite plane (5,6) cannot contribute on this sheet. -/
theorem oriented_minor (p q s sp sq y:ℝ):
    alt unit34a unit34b (D4 y) (dP sp) (dQ sq) (mu p q s)=y*(s-p*sp-q*sq) ∧
    alt unit56a unit56b (D4 y) (dP sp) (dQ sq) (mu p q s)=0:=by
  constructor
  · let A:R6:=Matrix.of ![unit34a,unit34b,D4 y,dP sp,dQ sq,mu p q s]
    let B:=A.submatrix Fin.succ (2:Fin 6).succAbove
    let C:=B.submatrix Fin.succ (2:Fin 5).succAbove
    let D:=C.submatrix Fin.succ (2:Fin 4).succAbove
    have H:A.det=B.det:=by
      rw [pop A 2 1 (by intro i;fin_cases i <;> rfl)];norm_num [B]
    have J:B.det=C.det:=by
      rw [pop B 2 1 (by intro i;fin_cases i <;> rfl)];norm_num [C]
    have K:C.det=y*D.det:=by
      rw [pop C 2 y (by intro i;fin_cases i <;> rfl)];norm_num [D]
    have d:D= !![1,0,sp;0,1,sq;p,q,s]:=by ext i j;fin_cases i <;> fin_cases j <;> rfl
    have ds:D.det=s-p*sp-q*sq:=by rw [d,Matrix.det_fin_three];simp;ring
    change A.det=_;rw [H,J,K,ds]
  · unfold alt;apply Matrix.det_eq_zero_of_column_eq_zero (2:Fin 6)
    intro i;fin_cases i <;> rfl
def north (p q:ℝ):ℝ:=Real.sqrt (1-p^2-q^2)
lemma north_p {p q:ℝ} (h:p^2+q^2<1):HasDerivAt (fun x=>north x q) (-p/north p q) p:=by
  have D:=(((hasDerivAt_const p 1).fun_sub (hasDerivAt_pow 2 p)).sub_const (q^2)).sqrt (by change 1-p^2-q^2≠0;linarith)
  convert D using 1 <;> first | rfl | simp only [Nat.reduceSubDiff,pow_one];unfold north;ring
lemma north_q {p q:ℝ} (h:p^2+q^2<1):HasDerivAt (fun x=>north p x) (-q/north p q) q:=by
  have D:=((hasDerivAt_const q (1-p^2)).fun_sub (hasDerivAt_pow 2 q)).sqrt (by change 1-p^2-q^2≠0;linarith)
  convert D using 1 <;> first | rfl | simp only [Nat.reduceSubDiff,pow_one];unfold north;ring
theorem real_patch {p q:ℝ} (h:p^2+q^2<1) (A:ℝ):
    sourceContraction unit34a unit34b (D4 (A*north p q)) (dP (deriv (fun x=>north x q) p))
      (dQ (deriv (fun x=>north p x) q)) (mu p q (north p q))=A:=by
  rw [contraction,(oriented_minor ..).1,(north_p h).deriv,(north_q h).deriv]
  have s:(north p q)^2=1-p^2-q^2:=Real.sq_sqrt (by linarith)
  have ps:0<north p q:=Real.sqrt_pos.mpr (by linarith)
  field_simp [ps.ne'];linear_combination A*s
end AdS5CFT4.Protected.CartanFlux
#print axioms AdS5CFT4.Protected.CartanFlux.real_patch
