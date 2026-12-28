import AdS5CFT4.Localization.MassWilsonHessian
import AdS5CFT4.Localization.CartanCameronMartin
/-! # Actual centered SU(N) and full U(N) round Wilson mixed source
For every shift-invariant Cartan integrand, the real Cameron–Martin
identity factors the U(1) Gaussian center even in the presence of the
interacting massive determinant or the connected Barnes insertion.
Thus SU(N) versus U(N) does not introduce an extra mass response.
The zero-instanton localization identification remains physical input.
-/
noncomputable section
open MeasureTheory Real Finset Set Filter
namespace AdS5CFT4.Localization.MassWilson
open MassAction MassLinear MassHessian

def oneBody{N:ℕ}(b:Bool)(t:ℝ)(x:cartan N)(i:Fin N):ℝ:=
  exp (t*(if b then traceFree x i else x i))

def traceCircle{N:ℕ}(b:Bool)(t:ℝ)(x:cartan N):ℝ:=
  (∑i:Fin N,oneBody b t x i)/(N:ℝ)

theorem center_coord{N:ℕ}(N0:0<N)(x:cartan N)(i:Fin N):|traceFree x i|≤2*size x:=by
  have A:=coord_le x i
  have B:|∑j:Fin N,x j|≤size x:=by exact abs_sum_le_sum_abs _ _
  have C:(1:ℝ)≤N:=by exact_mod_cast N0
  have D:|∑j:Fin N,x j|/(N:ℝ)≤size x:=by
    apply (div_le_iff₀ (by positivity)).mpr
    exact B.trans (le_mul_of_one_le_right (size_nonneg x) C)
  unfold traceFree
  refine (abs_sub _ _).trans ?_
  rw [abs_div,abs_of_nonneg (by positivity:(0:ℝ)≤N)]
  linarith

theorem mark_bound{N:ℕ}(N0:0<N)(b:Bool)(t:ℝ)(x:cartan N)(i:Fin N):
    oneBody b t x i≤exp (2*|t| *size x):=by
  unfold oneBody
  apply exp_le_exp.mpr
  have H:|if b then traceFree x i else x i|≤2*size x:=by
    cases b
    · simp only [Bool.false_eq_true,ite_false]
      linarith [coord_le x i,size_nonneg x]
    · simpa using center_coord N0 x i
  exact (le_abs_self _).trans (by rw [abs_mul];nlinarith [mul_le_mul_of_nonneg_left H (abs_nonneg t)])

theorem trace_positive{N:ℕ}(N0:0<N)(b:Bool)(t:ℝ)(x:cartan N):0<traceCircle b t x:=by
  unfold traceCircle
  apply div_pos
  · apply sum_pos
    · intro i _
      exact exp_pos _
    · exact ⟨⟨0,N0⟩,mem_univ _⟩
  · positivity

theorem trace_bound{N:ℕ}(N0:0<N)(b:Bool)(t:ℝ)(x:cartan N):
    traceCircle b t x≤exp (2*|t| *size x):=by
  unfold traceCircle
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _≤∑_i:Fin N,exp (2*|t| *size x):=sum_le_sum (fun i _↦mark_bound N0 b t x i)
    _=_:=by simp;ring

theorem trace_meas{N:ℕ}(b:Bool)(t:ℝ):Measurable (traceCircle (N:=N) b t):=by
  unfold traceCircle oneBody traceFree
  cases b <;> simp <;> fun_prop

def circleTest{N:ℕ}(N0:0<N)(b:Bool)(t:ℝ):Test N where
  w:=traceCircle b t
  measurable:=trace_meas b t
  positive:=trace_positive N0 b t
  cap:=1
  slope:=2*|t|
  bound:=fun x↦by simpa using trace_bound N0 b t x

/-- Every literal common-shift-invariant function, not just a polynomial,
retains the decoupled center when a marked Cartan exponential is inserted. -/
theorem centered_mark{N:ℕ}(N0:0<N)(G:cartan N→ℝ)
    (invG:∀x:cartan N,∀c:ℝ,G (fun i↦x i+c)=G x)(i:Fin N)(t:ℝ):
    (∫x:cartan N,exp (t*traceFree x i)*G x ∂weylMeasure N)=
      exp (-t^2/(2*N))*(∫x:cartan N,exp (t*x i)*G x ∂weylMeasure N):=by
  let c:ℝ:= -t/N
  let f:cartan N→ℝ:=fun x↦weylWeight x*exp (t*x i)*G x
  have A:=CartanCameronMartin.translate (fun _ : Fin N↦c) f
  have S(x:cartan N):∑j:Fin N,c*x j=c*∑j:Fin N,x j:=by rw [mul_sum]
  have E(x:cartan N):exp (c*∑j:Fin N,x j)*f x=
      weylWeight x*(exp (t*traceFree x i)*G x):=by
    unfold f traceFree c
    rw [show t*(x i-(∑j:Fin N,x j)/N)=t*x i+(-t/N)*∑j:Fin N,x j by ring,
      Real.exp_add]
    ring
  have T(x:cartan N):f (x+fun _ : Fin N↦c)=exp (t*c)*f x:=by
    unfold f
    simp only [Pi.add_apply]
    change weylWeight (fun j↦x j+c)*exp (t*(x i+c))*G (fun j↦x j+c)=_
    rw [weylWeight_shift,invG,mul_add,exp_add]
    ring
  simp_rw [S,E,T] at A
  rw [integral_const_mul,←mul_assoc,←exp_add] at A
  have H:(∑_j:Fin N,c^2/2)+t*c= -t^2/(2*N):=by
    unfold c
    have K:(N:ℝ)≠0:=by exact_mod_cast N0.ne'
    simp
    field_simp [K]
    ring
  rw [H] at A
  simp only [integral_weylMeasure]
  simpa [f,mul_assoc] using A

theorem determinant_shift{N:ℕ}(s m:ℝ)(x:cartan N)(c:ℝ):
    F s m (fun i↦x i+c)=F s m x:=by
  have E(i j:Fin N):gap s (fun i↦x i+c) i j=gap s x i j:=by unfold gap;ring
  simp [F,L,E]

theorem insertion_shift{N:ℕ}(s:ℝ)(x:cartan N)(c:ℝ):
    insert s (fun i↦x i+c)=insert s x:=by
  have E(i j:Fin N):gap s (fun i↦x i+c) i j=gap s x i j:=by unfold gap;ring
  simp [MassAction.insert,E]

#print axioms centered_mark
end AdS5CFT4.Localization.MassWilson
