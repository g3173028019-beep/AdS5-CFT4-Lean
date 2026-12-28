import AdS5CFT4.Perturbative.SU2FoldedDerivatives
import AdS5CFT4.Perturbative.HopfSpinString

/-! Genuine folded string embedding into the two
orthogonal rotation planes of S⁵ at its AdS center.
The ordinary conformal-coordinate jets are independently
known through the folds. Show each constrained
embedding component has the same normal multiplier,
measure both Virasoro constraints by the real induced
metric, and retain arbitrary second spin frequency
ω₂²−ω₁²=w². -/
noncomputable section
namespace AdS5CFT4.Perturbative.SU2Folded
open Real AdS5CFT4.Perturbative.Penrose
open scoped BigOperators
variable {q:ℝ}

def omega2(q ω:ℝ):ℝ:=sqrt (ω^2+w q^2)
def kappa(q ω:ℝ):ℝ:=sqrt (ω^2+w q^2*q^2)
theorem omega2_sq(q ω:ℝ):omega2 q ω^2=ω^2+w q^2:=sq_sqrt (by positivity)
theorem kappa_sq(q ω:ℝ):kappa q ω^2=ω^2+w q^2*q^2:=sq_sqrt (by positivity)

def amp(Q:0 < q)(H:q < 1)(p:Bool)(s:ℝ):ℝ:=if p then physR Q H s else physC Q H s
def dAmp(Q:0 < q)(H:q < 1)(p:Bool)(s:ℝ):ℝ:=
  if p then dsR q (theta Q H s) else dsC q (theta Q H s)
def ddAmp(Q:0 < q)(H:q < 1)(p:Bool)(s:ℝ):ℝ:=
  if p then ddR q (theta Q H s) else ddC q (theta Q H s)
def frequency(q ω:ℝ)(p:Bool):ℝ:=if p then omega2 q ω else ω

def f(Q:0 < q)(H:q < 1)(p:Bool)(ω a b t s:ℝ):ℝ:=
  amp Q H p s*CircularString.wave a b (frequency q ω p*t)

theorem actual_component_jets(Q:0 < q)(H:q < 1)(p:Bool)(ω a b t s:ℝ):
    let Ω:=frequency q ω p
    let W:=CircularString.wave a b (Ω*t)
    HasDerivAt (fun τ=>f Q H p ω a b τ s) (amp Q H p s*Ω*CircularString.wave b (-a) (Ω*t)) t ∧
    HasDerivAt (fun τ=>amp Q H p s*Ω*CircularString.wave b (-a) (Ω*τ))
      (-Ω^2*f Q H p ω a b t s) t ∧
    HasDerivAt (fun z=>f Q H p ω a b t z) (dAmp Q H p s*W) s ∧
    HasDerivAt (fun z=>dAmp Q H p z*W) (ddAmp Q H p s*W) s:=by
  let Ω:=frequency q ω p
  let W:=CircularString.wave a b (Ω*t)
  have A:=(CircularString.curve_wave a b t Ω 0).const_mul (amp Q H p s)
  have B:=(CircularString.curve_wave b (-a) t Ω 0).const_mul (amp Q H p s*Ω)
  simp only [add_zero] at A B
  have F:HasDerivAt (amp Q H p) (dAmp Q H p s) s:=by
    cases p
    · exact physical_c_deriv Q H s
    · exact physical_r_deriv Q H s
  have G:HasDerivAt (dAmp Q H p) (ddAmp Q H p s) s:=by
    cases p
    · exact physical_c_second Q H s
    · exact physical_r_second Q H s
  refine ⟨?_,?_,?_,?_⟩
  · convert A using 1
    · rfl
    · dsimp [Ω];ring
  · convert B using 1
    · dsimp [Ω,f,CircularString.wave];ring
  · exact F.mul_const W
  · exact G.mul_const W

def normalCoeff(q ω x:ℝ):ℝ:= -ω^2+w q^2*(q^2-2*r q x^2)

theorem actual_normal_jets(Q:0 < q)(H:q < 1)(p:Bool)(ω a b t s:ℝ):
    -(frequency q ω p)^2*f Q H p ω a b t s-
      ddAmp Q H p s*CircularString.wave a b (frequency q ω p*t)=
      normalCoeff q ω (theta Q H s)*f Q H p ω a b t s:=by
  cases p <;>simp [f,ddAmp,amp,physC,physR,frequency,normalCoeff,ddR,ddC,omega2_sq] <;>ring

theorem actual_component_equation(Q:0 < q)(H:q < 1)(p:Bool)(ω a b t s:ℝ):
    deriv (fun τ=>deriv (fun z=>f Q H p ω a b z s) τ) t-
      deriv (fun σ=>deriv (fun z=>f Q H p ω a b t z) σ) s=
      normalCoeff q ω (theta Q H s)*f Q H p ω a b t s:=by
  simp_rw [(fun τ=>(actual_component_jets Q H p ω a b τ s).1.deriv)]
  rw [(actual_component_jets Q H p ω a b t s).2.1.deriv]
  simp_rw [(fun σ=>(actual_component_jets Q H p ω a b t σ).2.2.1.deriv)]
  rw [(actual_component_jets Q H p ω a b t s).2.2.2.deriv]
  exact actual_normal_jets Q H p ω a b t s

def X(Q:0 < q)(H:q < 1)(ω t s:ℝ):Four:=
  ![f Q H false ω 1 0 t s,f Q H false ω 0 1 t s,
    f Q H true ω 1 0 t s,f Q H true ω 0 1 t s]
def Vt(Q:0 < q)(H:q < 1)(ω t s:ℝ):Four:=
  ![-physC Q H s*ω*sin (ω*t),physC Q H s*ω*cos (ω*t),
    -physR Q H s*omega2 q ω*sin (omega2 q ω*t),physR Q H s*omega2 q ω*cos (omega2 q ω*t)]
def Vs(Q:0 < q)(H:q < 1)(ω t s:ℝ):Four:=
  ![dsC q (theta Q H s)*cos (ω*t),dsC q (theta Q H s)*sin (ω*t),
    dsR q (theta Q H s)*cos (omega2 q ω*t),dsR q (theta Q H s)*sin (omega2 q ω*t)]

theorem tau_measured(Q:0 < q)(H:q < 1)(ω t s:ℝ)(j:Fin 4):
    HasDerivAt (fun u=>X Q H ω u s j) (Vt Q H ω t s j) t:=by
  fin_cases j
  · convert (actual_component_jets Q H false ω 1 0 t s).1 using 1 <;>
      simp [X,Vt,CircularString.wave,frequency,amp] <;>ring
  · convert (actual_component_jets Q H false ω 0 1 t s).1 using 1 <;>
      simp [X,Vt,CircularString.wave,frequency,amp]
  · convert (actual_component_jets Q H true ω 1 0 t s).1 using 1 <;>
      simp [X,Vt,CircularString.wave,frequency,amp] <;>ring
  · convert (actual_component_jets Q H true ω 0 1 t s).1 using 1 <;>
      simp [X,Vt,CircularString.wave,frequency,amp]

theorem sigma_measured(Q:0 < q)(H:q < 1)(ω t s:ℝ)(j:Fin 4):
    HasDerivAt (fun u=>X Q H ω t u j) (Vs Q H ω t s j) s:=by
  fin_cases j
  · simpa [X,Vs,CircularString.wave,frequency,dAmp] using
      (actual_component_jets Q H false ω 1 0 t s).2.2.1
  · simpa [X,Vs,CircularString.wave,frequency,dAmp] using
      (actual_component_jets Q H false ω 0 1 t s).2.2.1
  · simpa [X,Vs,CircularString.wave,frequency,dAmp] using
      (actual_component_jets Q H true ω 1 0 t s).2.2.1
  · simpa [X,Vs,CircularString.wave,frequency,dAmp] using
      (actual_component_jets Q H true ω 0 1 t s).2.2.1

theorem actual_sphere_embedding(Q:0 < q)(H:q < 1)(ω t s:ℝ):
    d4 (X Q H ω t s) (X Q H ω t s)=1:=by
  simp [d4,Fin.sum_univ_four,X,f,amp,frequency,CircularString.wave,physC,physR]
  let x:=theta Q H s
  linear_combination (c q x)^2*(sin_sq_add_cos_sq (ω*t))+
    (r q x)^2*(sin_sq_add_cos_sq (omega2 q ω*t))+c_sq Q H x

theorem actual_Virasoro(Q:0 < q)(H:q < 1)(ω t s:ℝ):
    d4 (Vt Q H ω t s) (Vs Q H ω t s)=0 ∧
    -(kappa q ω)^2+d4 (Vt Q H ω t s) (Vt Q H ω t s)+
      d4 (Vs Q H ω t s) (Vs Q H ω t s)=0:=by
  let x:=theta Q H s
  constructor
  · simp [d4,Fin.sum_univ_four,Vt,Vs];ring
  · have T:d4 (Vt Q H ω t s) (Vt Q H ω t s)=ω^2*c q x^2+omega2 q ω^2*r q x^2:=by
      simp [d4,Fin.sum_univ_four,Vt,physC,physR]
      change _=ω^2*c q x^2+omega2 q ω^2*r q x^2
      linear_combination (ω*c q x)^2*(sin_sq_add_cos_sq (ω*t))+
        (omega2 q ω*r q x)^2*(sin_sq_add_cos_sq (omega2 q ω*t))
    have S:d4 (Vs Q H ω t s) (Vs Q H ω t s)=dsC q x^2+dsR q x^2:=by
      simp [d4,Fin.sum_univ_four,Vs]
      change _=dsC q x^2+dsR q x^2
      linear_combination (dsC q x)^2*(sin_sq_add_cos_sq (ω*t))+
        (dsR q x)^2*(sin_sq_add_cos_sq (omega2 q ω*t))
    rw [T,S,actual_radius_speed Q H,omega2_sq,kappa_sq]
    have C:=c_sq Q H x
    unfold r at *
    linear_combination ω^2*C+(w q)^2*q^2*(sin_sq_add_cos_sq x)

#print axioms actual_component_equation
#print axioms actual_sphere_embedding
#print axioms actual_Virasoro
end AdS5CFT4.Perturbative.SU2Folded
