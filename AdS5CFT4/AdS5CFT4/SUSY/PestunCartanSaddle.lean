import AdS5CFT4.SUSY.PestunAuxWave
/-! The actual local bosonic off-shell gaugino equation
on the selected smooth constant Cartan scalar ansatz.
Pestun 0712.2824v3 Eq.3.4 and the contour Φ0=i a,
K_i=i k_i. All field strengths and other scalars vanish.
Using the source CKS ∇_μ ε=Γ_μ tildeε, the sole
nonauxiliary term after dividing by i is computed from
the actual real four spatial gamma products. K_i is not
postulated; it is the unique zero of the literal
sixteen-component QΨ on this ansatz.
-/
noncomputable section
open Matrix BigOperators Finset
namespace AdS5CFT4.SUSY.PestunLocal
open AdS5CFT4.SUSY.PestunS4 (X4 rootOmega sqNorm)

lemma actual_at_dot{r:ℝ}(R:0<r)(x:X4)(u v:V):
 (atRotor r x *ᵥ u) ⬝ᵥ (atRotor r x *ᵥ v)=u ⬝ᵥ v:=by
 rw [←Matrix.dotProduct_transpose_mulVec,Matrix.mulVec_mulVec,(actual_at_orth R x).1,Matrix.one_mulVec]
 exact dotProduct_comm _ _
theorem actual_nu_ward{r:ℝ}(R:0<r)(x:X4)(i j:Fin 7):
 nuWave r x i ⬝ᵥ nuWave r x j=(if i=j then 1 else 0):=by
 unfold nuWave
 rw [actual_at_dot R,actual_aux_orth]
theorem actual_eps_norm{r:ℝ}(R:0<r)(x:X4):
 epsWave r x ⬝ᵥ epsWave r x=1:=by
 rw [actual_source_rotor,actual_at_dot R,actual_north_norm]
theorem actual_eps_nu_orth{r:ℝ}(R:0<r)(x:X4)(i:Fin 7):
 epsWave r x ⬝ᵥ nuWave r x i=0:=by
 rw [actual_source_rotor,nuWave,actual_at_dot R,actual_north_aux_orth]
def rawSaddleQ(r:ℝ)(x:X4)(a:ℝ)(k:Fin 7→ℝ):V:=
 (a/2:ℝ) • (∑i:Fin 4,gam (world i) *ᵥ (gam (world i) *ᵥ tildeWave r x))+
 ∑i:Fin 7,k i • nuWave r x i
def auxW(r:ℝ)(x:X4)(i:Fin 7):ℝ:=2*(nuWave r x i ⬝ᵥ tildeWave r x)
def targetK(r a:ℝ)(i:Fin 7):ℝ:=if i=6 then a/r else 0
theorem actual_w_component{r:ℝ}(R:0<r)(x:X4)(i:Fin 7):
 auxW r x i=if i=6 then -(1/r) else 0:=by
 unfold auxW
 rw [actual_tilde_aux r R x,dotProduct_smul,actual_nu_ward R]
 by_cases H:i=6 <;>simp [H] <;>ring
theorem actual_w_norm{r:ℝ}(R:0<r)(x:X4):
 ∑i:Fin 7,(auxW r x i)^2=1/r^2:=by
 simp_rw [actual_w_component R x]
 simp [div_pow]
theorem actual_curvature_fermion_term(r:ℝ)(x:X4)(a:ℝ):
 (a/2:ℝ) • (∑i:Fin 4,gam (world i) *ᵥ (gam (world i) *ᵥ tildeWave r x))=
 (2*a) • tildeWave r x:=by
 simp_rw [Matrix.mulVec_mulVec,actual_gam_sq,Matrix.one_mulVec]
 rw [Fin.sum_univ_four]
 module
theorem actual_Q_coefficients{r:ℝ}(R:0<r)(x:X4)(a:ℝ)(k:Fin 7→ℝ):
 rawSaddleQ r x a k=∑i:Fin 7,(k i-targetK r a i) • nuWave r x i:=by
 unfold rawSaddleQ
 rw [actual_curvature_fermion_term,actual_tilde_aux r R x,smul_smul]
 simp only [sub_smul,sum_sub_distrib]
 have E:(∑i:Fin 7,targetK r a i • nuWave r x i)=(a/r:ℝ) • nuWave r x 6:=by
  simp [targetK,ite_smul]
 rw [E]
 have F:(2*a)* (-(1/(2*r)):ℝ)= -(a/r):=by field_simp [R.ne'] <;>ring
 rw [F,neg_smul]
 abel
theorem actual_Q_read{r:ℝ}(R:0<r)(x:X4)(a:ℝ)(k:Fin 7→ℝ)(i:Fin 7):
 nuWave r x i ⬝ᵥ rawSaddleQ r x a k=k i-targetK r a i:=by
 rw [actual_Q_coefficients R]
 simp only [dotProduct_sum,dotProduct_smul,actual_nu_ward R,smul_eq_mul,mul_ite,mul_one,mul_zero]
 simp [eq_comm]
theorem actual_Q_zero{r:ℝ}(R:0<r)(x:X4)(a:ℝ)(k:Fin 7→ℝ):
 rawSaddleQ r x a k=0↔k=targetK r a:=by
 constructor
 · intro H;funext i
   have E:=actual_Q_read R x a k i
   rw [H,dotProduct_zero] at E
   linarith only [E]
 · intro H;rw [H,actual_Q_coefficients R]
   simp
theorem actual_Q_norm{r:ℝ}(R:0<r)(x:X4)(a:ℝ)(k:Fin 7→ℝ):
 rawSaddleQ r x a k ⬝ᵥ rawSaddleQ r x a k=∑i:Fin 7,(k i-targetK r a i)^2:=by
 conv_lhs=>enter [1];rw [actual_Q_coefficients R]
 simp_rw [sum_dotProduct,smul_dotProduct,actual_Q_read R,smul_eq_mul,pow_two]
#print axioms actual_w_norm
#print axioms actual_Q_zero
#print axioms actual_Q_norm
end AdS5CFT4.SUSY.PestunLocal
