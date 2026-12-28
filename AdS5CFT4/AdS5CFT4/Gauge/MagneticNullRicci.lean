import AdS5CFT4.Gauge.MagneticNullConnection

/-! All original null-deformed Ricci rows in closed pointwise form.
The derivative-dependent corrections are exact for finite h (not
linearized around the magnetic wall). -/
noncomputable section
namespace AdS5CFT4.Gauge.MagneticNull
open Matrix

theorem trace_mix (A V d:ℝ) : Matrix.trace (mix A V d)=2*A+2*V := by
  simp [mix,Matrix.trace,Fintype.sum_sum_type,Fin.sum_univ_two]
  ring

theorem square_trace_mix (A V d:ℝ) : Matrix.trace (mix A V d*mix A V d)=2*A^2+2*V^2 := by
  rw [mix,Matrix.fromBlocks_multiply]
  simp [Matrix.trace,Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.mul_apply]
  ring

theorem K_mul_mix (P W h A V d:ℝ) :
    K P W h A V d * mix A V d =
      Matrix.fromBlocks (!![P*(A^2*h+A*d),P*A^2;P*A^2,0]:Matrix (Fin 2) (Fin 2) ℝ)
        0 0 ((W*V^2) • (1:Matrix (Fin 2) (Fin 2) ℝ)) := by
  rw [K,mix,Matrix.fromBlocks_multiply]
  have E:(!![P*(A*h+d/2),P*A;P*A,0]:Matrix (Fin 2) (Fin 2) ℝ)*
      !![A,0;d/2,A]=!![P*(A^2*h+A*d),P*A^2;P*A^2,0]:=by
    ext i j
    fin_cases i <;>fin_cases j <;>norm_num [Matrix.mul_apply,Fin.sum_univ_two] <;>ring
  rw [E]
  simp [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  ring

def R (P W h A V d a b dd:ℝ) (i j:I):ℝ:=
  rawRic (K P W h A V d) (mix A V d) (Kjet P W h A V d a b dd) (mix a b dd) i j

def EA (A V a:ℝ):ℝ:=a+2*(A+V)*A
def EV (A V b:ℝ):ℝ:=b+2*(A+V)*V
def nullD (A V d dd:ℝ):ℝ:=dd+2*(A+V)*d

def ricSlice (P W h A V d a b dd:ℝ):Matrix S S ℝ :=
  Matrix.fromBlocks (!![-P*h*EA A V a-P/2*nullD A V d dd, -P*EA A V a;
    -P*EA A V a,0]:Matrix (Fin 2) (Fin 2) ℝ) 0 0
    ((-W*EV A V b) • (1:Matrix (Fin 2) (Fin 2) ℝ))

theorem actual_radial (P W h A V d a b dd:ℝ) :
    R P W h A V d a b dd (.inl ()) (.inl ())= -2*a-2*b-2*A^2-2*V^2 := by
  rw [R,radial_row,trace_mix,square_trace_mix]
  ring

theorem actual_mixed_ricci (P W h A V d a b dd:ℝ) (i:S) :
    R P W h A V d a b dd (.inl ()) (.inr i)=0 ∧
    R P W h A V d a b dd (.inr i) (.inl ())=0 := by
  exact mixed_row (K P W h A V d) (mix A V d) (Kjet P W h A V d a b dd) (mix a b dd) i

theorem actual_slice (P W h A V d a b dd:ℝ) (i j:S) :
    R P W h A V d a b dd (.inr i) (.inr j)=ricSlice P W h A V d a b dd i j := by
  rw [R,slice_row,trace_mix,K_mul_mix]
  rcases i with i|i <;>rcases j with j|j
  · fin_cases i <;>fin_cases j <;>norm_num [K,Kjet,ricSlice,EA,EV,nullD] <;>ring
  · simp [K,Kjet,ricSlice]
  · simp [K,Kjet,ricSlice]
  · by_cases h0:i=j <;>simp [K,Kjet,ricSlice,EA,EV,nullD,Matrix.one_apply,h0,eq_comm]
    <;>ring

#print axioms trace_mix
#print axioms actual_radial
#print axioms actual_slice
end AdS5CFT4.Gauge.MagneticNull
