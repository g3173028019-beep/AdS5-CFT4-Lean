import AdS5CFT4.SUSY.OnShell
import Mathlib.Tactic
/-! # N=4 centrally extended massive Poincaré algebra in rest frame
Physical input: {Q_(αA),Q†_(βB)}=2M δ, and {Q_(αA),Q_(βB)}=
2 ε_αβ Z_AB, with complex-skew Z brought to two real nonnegative
skew blocks z₁ε,z₂ε by a chosen frame/phase. This selected canonical
form is input, not a claimed proof of the full skew-Takagi theorem.
The diagonal oscillator combinations below are actual sums of
the original charges and adjoints, not assigned independent labels. -/
noncomputable section
namespace AdS5CFT4.SUSY.MassiveRest
open Complex
abbrev Two:=Fin 2
abbrev Pair:=Two×Two
abbrev Charge:=Two×Two×Two
def eps(i j:Two):ℂ:=if i=0∧j=1 then 1 else if i=1∧j=0 then -1 else 0
def flip(i:Two):Two:=if i=0 then 1 else 0
def up(p:Pair):Charge:=(p.1,0,p.2)
def down(p:Pair):Charge:=(p.1,1,flip p.2)
def pairSign(p:Pair):ℂ:=eps p.2 (flip p.2)
def modeSign(s:Bool):ℂ:=if s then 1 else -1
def central(z:Two→ℝ)(i j:Charge):ℂ:=
 if i.1=j.1 then 2*(z i.1:ℂ)*eps i.2.1 j.2.1*eps i.2.2 j.2.2 else 0
lemma up_eq(p q:Pair):up p=up q↔p=q:=by
 rcases p with ⟨i,a⟩;rcases q with ⟨j,b⟩
 simp [up]
lemma down_eq(p q:Pair):down p=down q↔p=q:=by
 rcases p with ⟨i,a⟩;rcases q with ⟨j,b⟩
 fin_cases a <;>fin_cases b <;>simp [down,flip]
lemma up_down_ne(p q:Pair):up p≠down q:=by simp [up,down]
lemma down_up_ne(p q:Pair):down p≠up q:=(up_down_ne q p).symm
lemma central_up_up(z:Two→ℝ)(p q:Pair):central z (up p) (up q)=0:=by
 simp [central,up,eps]
lemma central_down_down(z:Two→ℝ)(p q:Pair):central z (down p) (down q)=0:=by
 simp [central,down,eps]
lemma central_up_down(z:Two→ℝ)(p q:Pair):central z (up p) (down q)=
 if p=q then 2*(z p.1:ℂ)*pairSign p else 0:=by
 rcases p with ⟨i,a⟩;rcases q with ⟨j,b⟩
 fin_cases a <;>fin_cases b <;>by_cases H:i=j <;>simp [central,up,down,eps,flip,pairSign,H]
lemma central_down_up(z:Two→ℝ)(p q:Pair):central z (down p) (up q)=
 if p=q then 2*(z p.1:ℂ)*pairSign p else 0:=by
 rcases p with ⟨i,a⟩;rcases q with ⟨j,b⟩
 fin_cases a <;>fin_cases b <;>by_cases H:i=j <;>simp [central,up,down,eps,flip,pairSign,H] <;>ring
lemma pairSign_square(p:Pair):pairSign p*pairSign p=1:=by
 rcases p with ⟨i,a⟩;fin_cases a <;>norm_num [pairSign,eps,flip]
lemma pairSign_conj(p:Pair):star (pairSign p)=pairSign p:=by
 rcases p with ⟨i,a⟩;fin_cases a <;>simp [pairSign,eps,flip]
lemma modeSign_conj(s:Bool):star (modeSign s)=modeSign s:=by cases s <;>simp [modeSign]
variable {A:Type*} [Ring A] [Algebra ℂ A]
def anti(x y:A):A:=x*y+y*x
lemma anti_comm(x y:A):anti x y=anti y x:=by unfold anti;abel
lemma anti_add_left(x y z:A):anti (x+y) z=anti x z+anti y z:=by unfold anti;rw [add_mul,mul_add];abel
lemma anti_add_right(x y z:A):anti x (y+z)=anti x y+anti x z:=by unfold anti;rw [mul_add,add_mul];abel
lemma anti_smul_left(c:ℂ)(x y:A):anti (c • x) y=c • anti x y:=by
 unfold anti;rw [smul_mul_assoc,mul_smul_comm,smul_add]
lemma anti_smul_right(c:ℂ)(x y:A):anti x (c • y)=c • anti x y:=by
 unfold anti;rw [smul_mul_assoc,mul_smul_comm,smul_add]
structure RestData(M:ℝ)(z:Two→ℝ) where
 q : Charge→A
 qb : Charge→A
 mixed : ∀i j, anti (q i) (qb j)=(if i=j then (2*(M:ℂ)) • (1:A) else 0)
 same : ∀i j, anti (q i) (q j)=central z i j • (1:A)
 sameBar : ∀i j, anti (qb i) (qb j)=central z i j • (1:A)
def lowering{M:ℝ}{z:Two→ℝ}(D:RestData (A:=A) M z)(p:Pair)(s:Bool):A:=
 (1/2:ℂ) • (D.q (up p)+(modeSign s*pairSign p) • D.qb (down p))
def raising{M:ℝ}{z:Two→ℝ}(D:RestData (A:=A) M z)(p:Pair)(s:Bool):A:=
 (1/2:ℂ) • (D.qb (up p)+(modeSign s*pairSign p) • D.q (down p))
lemma expansion(x y u v:A)(c d:ℂ):
 anti ((1/2:ℂ) • (x+c • y)) ((1/2:ℂ) • (u+d • v))=
 (1/4:ℂ) • (anti x u+d • anti x v+c • anti y u+(c*d) • anti y v):=by
 rw [anti_smul_left,anti_smul_right,smul_smul,anti_add_left,anti_add_right,
   anti_add_right,anti_smul_left,anti_smul_left,anti_smul_right,anti_smul_right,smul_smul]
 congr 1 <;>norm_num <;>abel
theorem lower_lower{M:ℝ}{z:Two→ℝ}(D:RestData (A:=A) M z)(p q:Pair)(s t:Bool):
 anti (lowering D p s) (lowering D q t)=0:=by
 unfold lowering
 rw [expansion,D.same,D.mixed,anti_comm (D.qb _) (D.q _),D.mixed,D.sameBar]
 simp [central_up_up,central_down_down,up_down_ne]
theorem raise_raise{M:ℝ}{z:Two→ℝ}(D:RestData (A:=A) M z)(p q:Pair)(s t:Bool):
 anti (raising D p s) (raising D q t)=0:=by
 unfold raising
 rw [expansion,D.sameBar,anti_comm (D.qb _) (D.q _),D.mixed,D.mixed,D.same]
 simp [central_up_up,central_down_down,up_down_ne,down_up_ne]
theorem lower_raise{M:ℝ}{z:Two→ℝ}(D:RestData (A:=A) M z)(p q:Pair)(s t:Bool):
 anti (lowering D p s) (raising D q t)=
 if p=q∧s=t then ((M:ℂ)+modeSign s*(z p.1:ℂ)) • (1:A) else 0:=by
 unfold lowering raising
 rw [expansion,D.mixed,D.same,D.sameBar,anti_comm (D.qb _) (D.q _),D.mixed,
   central_up_down,central_down_up]
 by_cases H:p=q
 · subst q
   rcases p with ⟨i,a⟩
   fin_cases a <;>cases s <;>cases t <;>
    simp [up_eq,down_eq,pairSign,modeSign,eps,flip,smul_smul] <;>module
 · simp [up_eq,down_eq,H,Ne.symm H]
#print axioms central_up_down
#print axioms central_down_up
#print axioms lower_lower
#print axioms raise_raise
#print axioms lower_raise
end AdS5CFT4.SUSY.MassiveRest
