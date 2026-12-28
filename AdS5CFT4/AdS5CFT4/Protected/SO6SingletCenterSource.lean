import AdS5CFT4.Protected.SO6SingletSecondRow
/-! Actual SU(N) evaluation in six independent matrix coordinates.
The result is valid also when eigenvalues coincide; the original
polynomial is differentiated before restriction to trace-free data.
The vertex's original U(N) commutator convention is from BKS. -/
noncomputable section
namespace AdS5CFT4.Protected.SixSinglet
open Matrix MvPolynomial Finset
open AdS5CFT4.Perturbative.SO6.Gauss
open scoped Classical
def clean{N:ℕ}(Y:Matrix (Fin N) (Fin N) ℂ):Matrix (Fin N) (Fin N) ℂ:=
 Y-((N:ℂ)⁻¹*Y.trace)•1
def suEval{N:ℕ}(Y:F→Matrix (Fin N) (Fin N) ℂ):P (Fin N)→+*ℂ:=
 eval (fun e=>clean (Y e.1) e.2.1 e.2.2)

theorem read_su{N:ℕ}(Y:F→Matrix (Fin N) (Fin N) ℂ)(s:F):
 (suEval Y).mapMatrix (field s)=clean (Y s):=by
 apply Matrix.ext
 intro i j
 simp [suEval,field]

theorem tracefree_su{N:ℕ}(hN:0<N)(Y:F→Matrix (Fin N) (Fin N) ℂ)(s:F):
 suEval Y (field s).trace=0:=by
 rw [AddMonoidHom.map_trace]
 change ((suEval Y).mapMatrix (field s)).trace=_
 rw [read_su]
 have H:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 simp [clean,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul]
 field_simp [H];ring

theorem actual_K_square{N:ℕ}(hN:0<N)(Y:F→Matrix (Fin N) (Fin N) ℂ):
 suEval Y (fullVertex C2)=24*(N:ℂ)*suEval Y C2+24*suEval Y (A-B):=by
 simpa using K_squared_join (suEval Y) (tracefree_su hN Y)
theorem actual_E_square{N:ℕ}(hN:0<N)(Y:F→Matrix (Fin N) (Fin N) ℂ):
 suEval Y (fullVertex E2)=4*(N:ℂ)*suEval Y C2+20*suEval Y (A-B):=by
 simpa using E_squared_join (suEval Y) (tracefree_su hN Y)
#print axioms actual_E_square
#print axioms tracefree_su
#print axioms actual_K_square
end AdS5CFT4.Protected.SixSinglet
