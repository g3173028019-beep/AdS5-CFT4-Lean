import AdS5CFT4.Localization.WallAssembly
/-! # Finite-rank evaluation and self-mirror symmetry of the S-wall quiver
The proof starts from the nested U(1)…U(n−1) real Cartan integrals.
The regular-FI identity is denominator-cleared and valid at every
mass (including colliding gauge eigenvalues in a larger quiver).
Only the displayed quotient needs distinct masses as well. -/
open Real MeasureTheory Matrix Finset
noncomputable section
namespace AdS5CFT4.Localization.WallClosed
open WallHyper WallQuiver WallAssembly
theorem B_succ {n:ℕ}(e:E (n+1)):
    B e=Complex.I^n*((∏i:Fin n,s (e i.succ-e 0):ℝ):ℂ)*B (tail e):=by
  have H:h (n+1)=n+h n:=by simp [h,Nat.choose_succ_succ]
  unfold B;rw [H,pow_add,Δ_cons e,Complex.ofReal_mul];unfold tail;ac_rfl
theorem cleared :∀ {n:ℕ}(m e:E n),Function.Injective e→
    B e*(Δ m:ℂ)*Z n m e=(A m e).det:=by
  intro n;induction n with
  |zero=>intro m e E; simp [Z,B,h,Δ,AdS4CFT3.QuantumGas.pairProd]
  |succ n ih=>
    intro m e E
    have J:=integrated m e (fun x ↦Z n x (tail e)) (fun x ↦ih x (tail e) (E.comp (Fin.succ_injective n)))
    rw [bordered m e,gram_det m e E,B_succ,Δ_cons m]
    simp only [Z,Complex.ofReal_mul]
    have F:(n.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
    rw [show (fun i:Fin n ↦m i.succ)=tail m from rfl]
    field_simp [F]
    linear_combination (((∏ i:Fin n,s (e i.succ-e 0):ℝ):ℂ)*((∏ i:Fin n,s (m i.succ-m 0):ℝ):ℂ)*plane (e 0) m)*J
theorem quotient {n:ℕ}(m e:E n)(M:Function.Injective m)(E:Function.Injective e):
    Z n m e=(A m e).det/(Complex.I^(h n)*(Δ m:ℂ)*(Δ e:ℂ)):=by
  apply (eq_div_iff ?_).mpr
  · have T:=cleared m e E;unfold B at T;linear_combination T
  · exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (by exact_mod_cast Δ_nonzero M)) (by exact_mod_cast Δ_nonzero E)
theorem mirror {n:ℕ}(m e:E n)(M:Function.Injective m)(E:Function.Injective e):Z n m e=Z n e m:=by
  have A':(A m e).transpose=A e m:=by ext i j;exact phase_comm _ _
  rw [quotient m e M E,quotient e m E M,←A',Matrix.det_transpose];ring
#print axioms cleared
#print axioms mirror
end AdS5CFT4.Localization.WallClosed
