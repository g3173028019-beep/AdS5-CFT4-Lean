import AdS5CFT4.Protected.GlobalTwoFormCoexactBeta
/-! Actual equal-time four-form contraction for general
coexact angular polarization; no orthogonality of different
global frequency eigenmodes is assumed. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalTwoForm.Coexact
open Finset Complex
open AdS5CFT4.Protected.KK.ThreeForm (Slot Coeff)
open scoped ComplexConjugate Interval
open Real MeasureTheory

lemma r_selection(i j:Fin 3):
 (rs i≠ts j)∧(rs i=rs j↔i=j)∧rs i≠ss j:=by
 fin_cases i <;>fin_cases j <;>decide
lemma s_selection(i j:Fin 3):
 (ss i≠ts j)∧ss i≠rs j∧(ss i=ss j↔i=j):=by
 fin_cases i <;>fin_cases j <;>decide
lemma read_r(Y:Fin 3→ℂ)(f g h:ℂ)(i:Fin 3):
 twoAll Y f g h (rs i)=Y i*g:=by
 unfold twoAll twoAlong
 simp_rw [if_neg (r_selection i _).1,(r_selection i _).2.1,if_neg (r_selection i _).2.2,mul_ite,mul_zero]
 simp [eq_comm]
lemma read_s(Y:Fin 3→ℂ)(f g h:ℂ)(i:Fin 3):
 twoAll Y f g h (ss i)=Y i*(sg i:ℂ)*h:=by
 unfold twoAll twoAlong
 simp_rw [if_neg (s_selection i _).1,if_neg (s_selection i _).2.1,(s_selection i _).2.2,mul_ite,mul_zero]
 simp [eq_comm,mul_assoc]

def wedge(B C:Coeff):ℂ:=
 conj (B {1,2})*C {3,4}-conj (B {1,3})*C {2,4}+
 conj (B {1,4})*C {2,3}+conj (B {2,3})*C {1,4}-
 conj (B {2,4})*C {1,3}+conj (B {3,4})*C {1,2}

def angularGram(Y:Fin 3→ℂ):ℂ:=∑i,conj (Y i)*Y i

theorem actual_wedge(Y:Fin 3→ℂ)(f g h u v w:ℂ):
 wedge (twoAll Y f g h) (twoAll Y u v w)=angularGram Y*(conj g*w+conj h*v):=by
 change
 conj (twoAll Y f g h (rs 0))*twoAll Y u v w (ss 0)-
 conj (twoAll Y f g h (rs 1))*twoAll Y u v w (ss 1)+
 conj (twoAll Y f g h (rs 2))*twoAll Y u v w (ss 2)+
 conj (twoAll Y f g h (ss 2))*twoAll Y u v w (rs 2)-
 conj (twoAll Y f g h (ss 1))*twoAll Y u v w (rs 1)+
 conj (twoAll Y f g h (ss 0))*twoAll Y u v w (rs 0)=_
 simp only [read_r,read_s,angularGram,Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
 norm_num [sg,map_mul]
 ring

def smoothG(n m:ℕ)(r:ℝ):ℝ:= -Real.sin r^(n+1)*Real.cos r^(m+1)
theorem exact_G(n m:ℕ)(r:ℝ):G (n+2) m r=(smoothG n m r:ℂ):=by
 unfold G radial bScale smoothG
 by_cases a:Real.sin r=0
 · simp [a,pow_succ]
 · by_cases b:Real.cos r=0
   · simp [b,pow_succ]
   · push_cast
     simp only [←Complex.ofReal_sin,←Complex.ofReal_cos,pow_succ]
     field_simp [show (Real.sin r:ℂ)≠0 by exact_mod_cast a,show (Real.cos r:ℂ)≠0 by exact_mod_cast b] <;>ring

theorem actual_radial_wedge(n m:ℕ)(Y:Fin 3→ℂ)(r:ℝ):
 wedge (twoAll Y (F (n+2) m r) (G (n+2) m r) (H (n+2) m r))
       (twoAll Y (F (n+2) m r) (G (n+2) m r) (H (n+2) m r))=
 -(wd (n+1) m r:ℂ)*angularGram Y:=by
 rw [actual_wedge,exact_G]
 unfold H
 unfold wd smoothG radial
 simp only [conj_ofReal]
 push_cast
 simp only [←Complex.ofReal_sin,←Complex.ofReal_cos]
 rw [show 2*(n+1)+1=(n+2)+(n+1) by omega,show 2*m+1=m+(m+1) by omega,pow_add,pow_add]
 ring

theorem integrated_radial_wedge(n m:ℕ)(Y:Fin 3→ℂ):
 (∫r in (0:ℝ)..(Real.pi/2),
  wedge (twoAll Y (F (n+2) m r) (G (n+2) m r) (H (n+2) m r))
        (twoAll Y (F (n+2) m r) (G (n+2) m r) (H (n+2) m r)))=
 -(((n+1).factorial:ℝ)*(m.factorial:ℝ)/((n+1+m+1).factorial:ℝ):ℂ)*angularGram Y:=by
 simp_rw [actual_radial_wedge]
 rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_neg]
 have E:(∫r in (0:ℝ)..(Real.pi/2),(wd (n+1) m r:ℂ))=(mass (n+1) m:ℂ):=by
   rw [intervalIntegral.integral_ofReal];rfl
 rw [E,exact_mass]
 push_cast;rfl

#print axioms actual_wedge
#print axioms integrated_radial_wedge
end AdS5CFT4.Protected.GlobalTwoForm.Coexact
