import Mathlib
noncomputable section
open Real Matrix Set
namespace AdS5CFT4.Moduli.CoulombTorusSystole

def domain(x y:ℝ):Prop:=0<y ∧ |x|≤1/2 ∧ 1≤x^2+y^2
def num(x y:ℝ)(p q:ℤ):ℝ:=((p:ℝ)+x*(q:ℝ))^2+(y*(q:ℝ))^2
def lengthSq(x y:ℝ)(p q:ℤ):ℝ:=num x y p q/y
def metric(x y:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![1/y,x/y;x/y,(x^2+y^2)/y]
def cycle(p q:ℤ):Fin 2→ℝ:=![(p:ℝ),(q:ℝ)]
theorem actual_area_one {x y:ℝ}(hy:0<y):(metric x y).det=1:=by
  rw [metric,Matrix.det_fin_two_of];field_simp [hy.ne'] <;> ring
theorem actual_length {x y:ℝ}(hy:0<y)(p q:ℤ):
    dotProduct (cycle p q) ((metric x y).mulVec (cycle p q))=lengthSq x y p q:=by
  norm_num [cycle,metric,Matrix.mulVec,dotProduct,Fin.sum_univ_two,lengthSq,num]
  field_simp [hy.ne'] <;> ring

theorem int_square {p:ℤ}(hp:p≠0):1≤(p:ℝ)^2:=by
  rcases (show p≤ -1 ∨ 1≤p by omega) with H|H
  · have J:(p:ℝ)≤ -1:=by exact_mod_cast H
    nlinarith [sq_nonneg ((p:ℝ)+1)]
  · have J:1≤(p:ℝ):=by exact_mod_cast H
    nlinarith [sq_nonneg ((p:ℝ)-1)]
theorem four_square {q:ℤ}(q0:q≠0)(q1:q≠1)(qm:q≠ -1):4≤(q:ℝ)^2:=by
  rcases (show q≤ -2 ∨ 2≤q by omega) with H|H
  · have J:(q:ℝ)≤ -2:=by exact_mod_cast H
    nlinarith [sq_nonneg ((q:ℝ)+2)]
  · have J:2≤(q:ℝ):=by exact_mod_cast H
    nlinarith [sq_nonneg ((q:ℝ)-2)]
theorem x_sq {x y:ℝ}(D:domain x y):x^2≤1/4:=by
  obtain ⟨a,b⟩:=abs_le.mp D.2.1
  nlinarith [mul_nonneg (show 0≤1/2-x by linarith) (show 0≤x+1/2 by linarith)]
theorem y_sq {x y:ℝ}(D:domain x y):3/4≤y^2:=by linarith [x_sq D,D.2.2]

theorem shifted_sq {x:ℝ}(hx:|x|≤1/2)(p:ℤ):x^2≤((p:ℝ)+x)^2:=by
  by_cases P:p=0
  · simp [P]
  · have A:1≤|(p:ℝ)|:=by
      apply (sq_le_sq₀ (by norm_num) (abs_nonneg _)).mp
      rw [sq_abs];nlinarith [int_square P]
    have B:=abs_add_le ((p:ℝ)+x) (-x)
    rw [show (p:ℝ)+x+-x=(p:ℝ) by ring,abs_neg] at B
    have C:|x|≤|(p:ℝ)+x|:=by linarith
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg x) (abs_nonneg ((p:ℝ)+x))).mpr C

theorem large_q {x y:ℝ}(D:domain x y)(p:ℤ){q:ℤ}(q0:q≠0)(q1:q≠1)(qm:q≠ -1):
    x^2+y^2+2≤num x y p q:=by
  have H:=mul_le_mul_of_nonneg_left (four_square q0 q1 qm) (sq_nonneg y)
  unfold num
  nlinarith [x_sq D,y_sq D,sq_nonneg ((p:ℝ)+x*(q:ℝ))]
theorem next_bound {x y:ℝ}(D:domain x y)(p:ℤ){q:ℤ}(q0:q≠0):x^2+y^2≤num x y p q:=by
  by_cases Q:q=1
  · subst q;simpa [num] using add_le_add_right (shifted_sq D.2.1 p) (y^2)
  by_cases M:q= -1
  · subst q
    have H:=shifted_sq (x:= -x) (by simpa using D.2.1) p
    norm_num [num] at H ⊢
    nlinarith
  linarith [large_q D p q0 Q M]
theorem minimum_bound {x y:ℝ}(D:domain x y){p q:ℤ}(NZ:p≠0∨q≠0):1≤num x y p q:=by
  by_cases Q:q=0
  · subst q;simpa [num] using int_square (NZ.resolve_right (by simp))
  exact D.2.2.trans (next_bound D p Q)

def primitiveMass(x y:ℝ):Set ℝ:={l|∃p q:ℤ,p.natAbs.Coprime q.natAbs ∧ (p≠0∨q≠0) ∧ l=lengthSq x y p q}
def nonparallelMass(x y:ℝ):Set ℝ:={l|∃p q:ℤ,p.natAbs.Coprime q.natAbs ∧ q≠0 ∧ l=lengthSq x y p q}
theorem shortest {x y:ℝ}(D:domain x y):IsLeast (primitiveMass x y) (1/y):=by
  constructor
  · exact ⟨1,0,by decide,Or.inl (by norm_num),by simp [lengthSq,num]⟩
  · rintro l ⟨p,q,_,NZ,rfl⟩
    unfold lengthSq
    exact (div_le_div_iff_of_pos_right D.1).mpr (minimum_bound D NZ)
theorem next_shortest {x y:ℝ}(D:domain x y):IsLeast (nonparallelMass x y) ((x^2+y^2)/y):=by
  constructor
  · exact ⟨0,1,by decide,by norm_num,by simp [lengthSq,num]⟩
  · rintro l ⟨p,q,_,Q,rfl⟩
    unfold lengthSq
    exact (div_le_div_iff_of_pos_right D.1).mpr (next_bound D p Q)

theorem nonparallel_tie {x y:ℝ}(D:domain x y){p q:ℤ}(Q:q≠0)(H:num x y p q=1):
    (q=1∨q= -1) ∧ x^2+y^2=1 ∧ (p=0∨(p:ℝ)+2*x*(q:ℝ)=0):=by
  have A:q=1∨q= -1:=by
    by_contra U;push_neg at U
    linarith [large_q D p Q U.1 U.2,D.2.2]
  have B:x^2+y^2=1:=by
    have NB:=next_bound D p Q
    rw [H] at NB
    exact le_antisymm NB D.2.2
  have P:(p:ℝ)*((p:ℝ)+2*x*(q:ℝ))=0:=by
    rcases A with rfl|rfl
    · simp only [num,Int.cast_one,mul_one] at H ⊢
      linear_combination H-B
    · simp only [num,Int.cast_neg,Int.cast_one,mul_neg,mul_one,neg_pow,even_two.neg_pow] at H ⊢
      linear_combination H-B
  refine ⟨A,B,?_⟩
  rcases mul_eq_zero.mp P with P|P
  · exact Or.inl (by exact_mod_cast P)
  · exact Or.inr P

theorem max_shortest {x y:ℝ}(D:domain x y):1/y≤2/sqrt 3:=by
  have A:sqrt 3/2≤y:=by
    apply (sq_le_sq₀ (by positivity) D.1.le).mp
    rw [div_pow,sq_sqrt (by norm_num:(0:ℝ)≤3)]
    linarith [y_sq D]
  exact (div_le_div_iff₀ D.1 (sqrt_pos.mpr (by norm_num))).mpr (by linarith)
theorem max_equality {x y:ℝ}(D:domain x y)(H:1/y=2/sqrt 3):y=sqrt 3/2 ∧ (x=1/2∨x= -1/2):=by
  have Y:= (div_eq_div_iff D.1.ne' (sqrt_pos.mpr (by norm_num:(0:ℝ)<3)).ne').mp H
  have A:y=sqrt 3/2:=by linarith
  have Y2:y^2=3/4:=by rw [A,div_pow,sq_sqrt (by norm_num:(0:ℝ)≤3)];norm_num
  have B:(x-1/2)*(x+1/2)=0:=by nlinarith [x_sq D,D.2.2]
  rcases mul_eq_zero.mp B with P|P
  · exact ⟨A,Or.inl (by linarith)⟩
  · exact ⟨A,Or.inr (by linarith)⟩
theorem hex_attains:domain (1/2) (sqrt 3/2) ∧ 1/(sqrt 3/2)=2/sqrt 3:=by
  have P:0<sqrt (3:ℝ):=sqrt_pos.mpr (by norm_num)
  constructor
  · refine ⟨by positivity,by norm_num,?_⟩
    have K:=sq_sqrt (by norm_num:(0:ℝ)≤3)
    nlinarith [K]
  · field_simp [P.ne'] <;> ring
#print axioms actual_length
#print axioms shortest
#print axioms next_shortest
#print axioms nonparallel_tie
#print axioms max_shortest
#print axioms max_equality
#print axioms hex_attains
end AdS5CFT4.Moduli.CoulombTorusSystole
