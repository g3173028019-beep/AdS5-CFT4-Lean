import AdS5CFT4.Perturbative.SL2AllOccupations
import Mathlib.LinearAlgebra.Matrix.Symmetric
/-! The literal physical occupation mixing matrix, obtained from
the already integrated one-leg shifts. On each fixed total
derivative number n the matrix is real symmetric in the divided
derivative basis. -/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2
open Finset Real
open scoped Interval

theorem shiftLeg_integrable(k l:ℕ)(x y:ℝ):
    IntervalIntegrable (shiftLeg k l x y) MeasureTheory.volume 0 1:=by
  have C:Continuous (fun a:ℝ=>mon k l x y*(∑j∈range k,(1-a)^j)-
        ∑r∈range k,transferTerm k l r x y a):=by unfold transferTerm;fun_prop
  apply (C.intervalIntegrable 0 1).congr_uIoo
  intro a A
  rw [Set.uIoo_of_le zero_le_one] at A
  rw [actual_shift_expansion k l x y a A.1.ne',removable k A.1.ne']

theorem line_mon_eval(k l:ℕ)(x y:ℝ):
    lineKernel (mon k l) x y=
      ((harmonic k:ℝ)+(harmonic l:ℝ))*mon k l x y-
      (∑r∈range k,x^(k-(r+1))*y^(l+r+1)/(r+1:ℝ))-
      (∑r∈range l,x^(k+r+1)*y^(l-(r+1))/(r+1:ℝ)):=by
  unfold lineKernel
  have E:(fun a=> (2*mon k l x y-mon k l ((1-a)*x+a*y) y-
        mon k l x ((1-a)*y+a*x))/a)=
      fun a=>shiftLeg k l x y a+shiftLeg l k y x a:=by
    funext a;unfold shiftLeg mon;ring
  rw [E,intervalIntegral.integral_add (shiftLeg_integrable k l x y) (shiftLeg_integrable l k y x),
    shiftLeg_eval,shiftLeg_eval]
  have R:∑r∈range l,y^(l-(r+1))*x^(k+r+1)/(r+1:ℝ)=
      ∑r∈range l,x^(k+r+1)*y^(l-(r+1))/(r+1:ℝ):=sum_congr rfl (fun _ _=>by ring)
  rw [R]
  unfold mon
  ring

def h(n i j:ℕ):ℝ:=if i=j then (harmonic j:ℝ)+(harmonic (n-j):ℝ) else -1/|(i:ℝ)-j|

theorem h_diag(n j:ℕ):h n j j=(harmonic j:ℝ)+(harmonic (n-j):ℝ):=by simp [h]
theorem h_left(n i j:ℕ)(I:i<j):h n i j= -1/((j:ℝ)-i):=by
  unfold h
  rw [if_neg I.ne,abs_of_neg (by exact sub_neg.mpr (by exact_mod_cast I))]
  ring
theorem h_right (n i j : ℕ) (I : j < i):h n i j= -1/((i:ℝ)-j):=by
  unfold h
  rw [if_neg I.ne',abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast I.le))]

theorem h_symm(n i j:ℕ):h n i j=h n j i:=by
  by_cases E:i=j
  · simp [E]
  · simp [h,E,Ne.symm E,abs_sub_comm]

def occupation(n:ℕ):Matrix (Fin (n+1)) (Fin (n+1)) ℝ:=fun i j=>h n i j

theorem occupation_symm(n:ℕ):(occupation n).IsSymm:=by
  ext i j;exact h_symm n j i

theorem measured_column(n j:ℕ)(J:j≤n)(x y:ℝ):
    lineKernel (mon j (n-j)) x y=∑ i∈range (n+1),h n i j*mon i (n-i) x y:=by
  rw [line_mon_eval]
  let f(i:ℕ):ℝ:=h n i j*mon i (n-i) x y
  change _=∑ i∈range (n+1),f i
  have S:∑i∈range (n+1),f i=(∑i∈range j,f i)+f j+∑r∈range (n-j),f (j+(r+1)):=by
    rw [show n+1=j+(n-j+1) by omega,sum_range_add,sum_range_succ']
    simp only [add_zero]
    ring
  rw [S]
  have A:∑i∈range j,f i= -(∑r∈range j,x^(j-(r+1))*y^(n-j+r+1)/(r+1:ℝ)):=by
    rw [←sum_range_reflect f j,←sum_neg_distrib]
    apply sum_congr rfl
    intro r R
    have R':r<j:=mem_range.mp R
    unfold f
    rw [h_left n _ _ (by omega)]
    have E:(j:ℝ)-((j-1-r:ℕ):ℝ)=r+1:=by rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)];push_cast;ring
    rw [E]
    unfold mon
    rw [show j-1-r=j-(r+1) by omega,show n-(j-(r+1))=n-j+r+1 by omega]
    ring
  have B:∑r∈range (n-j),f (j+(r+1))=
    -(∑r∈range (n-j),x^(j+r+1)*y^(n-j-(r+1))/(r+1:ℝ)):=by
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro r R
    unfold f
    rw [h_right n (j+(r+1)) j (by omega)]
    push_cast
    have E:(j:ℝ)+(r+1)-j=r+1:=by ring
    rw [E]
    unfold mon
    rw [show j+(r+1)=j+r+1 by omega,show n-(j+r+1)=n-j-(r+1) by omega]
    ring
  rw [A,B]
  unfold f
  rw [h_diag]
  ring

#print axioms measured_column
#print axioms occupation_symm
end AdS5CFT4.Perturbative.SL2
