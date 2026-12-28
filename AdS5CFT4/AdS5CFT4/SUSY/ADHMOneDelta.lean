import AdS5CFT4.SUSY.ADHMOneMoment
import Mathlib.LinearAlgebra.Matrix.Notation
/-! Actual k=1 undeformed ADHM Dirac matrix, in quaternion
coordinates centred at B1,B2. The two upper columns are
I† and J; the actual lower quaternion block makes their
Gram addition scalar. Hence full Δ†Δ factorization is
precisely the two moment equations μ_C=μ_R=0. This is the
original ADHM factorization step, not a full ASD gauge
connection derivation or a noncommutative FI factorization.
-/
noncomputable section
open scoped Matrix
namespace AdS5CFT4.SUSY.ADHMOne
variable {N:ℕ}
abbrev Ambient(N:ℕ):=Fin N⊕Fin 2
abbrev Delta(N:ℕ):=Matrix (Ambient N) (Fin 2) ℂ
def upper(d:Data N):Matrix (Fin N) (Fin 2) ℂ:=fun k j=>![star (d.I k),d.J k] j
def qblock(z w:ℂ):Matrix (Fin 2) (Fin 2) ℂ:=!![z,-star w;w,star z]
def lower(d:Data N)(x y:ℂ):Matrix (Fin 2) (Fin 2) ℂ:=qblock (d.B1-x) (d.B2-y)
def delta(d:Data N)(x y:ℂ):Delta N:=fun i j=>Sum.elim (fun k=>upper d k j) (fun a=>lower d x y a j) i
def radius2(d:Data N)(x y:ℂ):ℝ:=Complex.normSq (d.B1-x)+Complex.normSq (d.B2-y)
lemma actual_upper(d:Data N):
 (upper d)ᴴ*upper d=!![(length2 d.I:ℂ),pairing d.I d.J;star (pairing d.I d.J),(length2 d.J:ℂ)]:=by
 ext i j
 fin_cases i <;>fin_cases j <;>
 simp [upper,Matrix.mul_apply,Matrix.conjTranspose_apply,star_star,pairing,length2,
   Complex.star_def,map_sum,map_mul,Complex.ofReal_sum]
 · apply Finset.sum_congr rfl;intro k _;exact Complex.mul_conj _
 · apply Finset.sum_congr rfl;intro k _;ring
 · apply Finset.sum_congr rfl;intro k _;rw [mul_comm];exact Complex.mul_conj _
lemma quaternion_gram(z w:ℂ):
 (qblock z w)ᴴ*qblock z w=((Complex.normSq z+Complex.normSq w:ℝ):ℂ) • (1:Matrix (Fin 2) (Fin 2) ℂ):=by
 ext i j
 fin_cases i <;>fin_cases j <;>
 simp [qblock,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply,Complex.star_def,
   Complex.ofReal_add,Matrix.one_apply,Matrix.smul_apply] <;>
 first | (rw [mul_comm (starRingEnd ℂ z) z,Complex.mul_conj,mul_comm (starRingEnd ℂ w) w,Complex.mul_conj]) |
   (rw [Complex.mul_conj,Complex.mul_conj];ring) | ring
theorem actual_delta_sum(d:Data N)(x y:ℂ):
 (delta d x y)ᴴ*delta d x y=(upper d)ᴴ*upper d+(lower d x y)ᴴ*lower d x y:=by
 ext i j
 simp [delta,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_sum_type]
theorem actual_gram(d:Data N)(x y:ℂ):
 (delta d x y)ᴴ*delta d x y=
 !![((length2 d.I+radius2 d x y:ℝ):ℂ),pairing d.I d.J;
    star (pairing d.I d.J),((length2 d.J+radius2 d x y:ℝ):ℂ)]:=by
 rw [actual_delta_sum,actual_upper,lower,quaternion_gram]
 ext i j;fin_cases i <;>fin_cases j <;>simp [radius2,Matrix.one_apply,Matrix.smul_apply,Matrix.add_apply]
theorem actual_factorization(d:Data N)(x y:ℂ):
 (∃f:ℂ,(delta d x y)ᴴ*delta d x y=f • (1:Matrix (Fin 2) (Fin 2) ℂ))
 ↔cLevel d∧rLevel 0 d:=by
 rw [actual_gram]
 constructor
 · rintro ⟨f,H⟩
   have a:=congrArg (fun M:Matrix (Fin 2) (Fin 2) ℂ=>M 0 0) H
   have b:=congrArg (fun M:Matrix (Fin 2) (Fin 2) ℂ=>M 1 1) H
   have c:=congrArg (fun M:Matrix (Fin 2) (Fin 2) ℂ=>M 0 1) H
   simp [Matrix.one_apply,Matrix.smul_apply] at a b c
   refine ⟨c,?_⟩
   unfold rLevel muR
   have E:=a.trans b.symm
   have H:=congrArg Complex.re E
   simp at H
   linarith
 · rintro ⟨c,r⟩
   refine ⟨((length2 d.I+radius2 d x y:ℝ):ℂ),?_⟩
   have C:pairing d.I d.J=0:=c
   have R:length2 d.I=length2 d.J:=sub_eq_zero.mp r
   ext i j;fin_cases i <;>fin_cases j <;>simp [C,R,Matrix.one_apply]
def gramRadius(d:Data N)(x y:ℂ):ℝ:=length2 d.I+radius2 d x y
lemma radius2_nonneg(d:Data N)(x y:ℂ):0≤radius2 d x y:=by unfold radius2;exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
theorem stable_gram(d:Data N)(x y:ℂ)(st:stable d)(c:cLevel d)(r:rLevel 0 d):
 0<gramRadius d x y∧(delta d x y)ᴴ*delta d x y=
 (gramRadius d x y:ℂ) • (1:Matrix (Fin 2) (Fin 2) ℂ):=by
 constructor
 · unfold gramRadius
   exact add_pos_of_pos_of_nonneg (stable_pos d st) (radius2_nonneg _ _ _)
 · rw [actual_gram]
   have C:pairing d.I d.J=0:=c
   have R:length2 d.I=length2 d.J:=sub_eq_zero.mp r
   ext i j;fin_cases i <;>fin_cases j <;>simp [gramRadius,C,R,Matrix.one_apply]
#print axioms actual_gram
#print axioms actual_factorization
#print axioms stable_gram
end AdS5CFT4.SUSY.ADHMOne
