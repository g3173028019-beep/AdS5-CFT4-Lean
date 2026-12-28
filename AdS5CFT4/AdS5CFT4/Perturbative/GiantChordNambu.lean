import AdS5CFT4.Perturbative.GiantChordGeometry

/-! Derive the rotating Nambu–Goto square root using the
literal target-space induced Lorentzian Gram. The angular
worldsheet current is evaluated with the spatial phase
derivative held independent before imposing the open
endpoint zero-flux boundary. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantChord
open Real

def radicand(x y u v h ω:ℝ):ℝ:=
  (1-ω^2)*(u^2+v^2)+(r2 x y*h+ω*(x*v-y*u))^2
def fluxZero(x y u v ω:ℝ):ℝ:=-ω*(x*v-y*u)/r2 x y

def density(T x y u v h ω:ℝ):ℝ:=T*sqrt (radicand x y u v h ω)

theorem determinant_reduction (x y u v h ω:ℝ)(A:0<r2 x y):
    ((x*v-y*u)+ω*r2 x y*h)^2-
      (-(1-ω^2)*r2 x y)*(u^2+v^2+(x*u+y*v)^2/r2 x y+r2 x y*h^2)
      =radicand x y u v h ω:=by
  unfold radicand
  field_simp [A.ne']
  unfold r2
  ring

theorem actual_density {x y χ:ℝ→ℝ}{σ u v h:ℝ}
    (X:HasDerivAt x u σ)(Y:HasDerivAt y v σ)(C:HasDerivAt χ h σ)
    (A:0<r2 (x σ) (y σ))(T ω t:ℝ):
    let V:=timeTangent x y χ ω t σ
    let S:=spaceTangent x y χ ω t σ
    T*sqrt ((dot V S)^2-(-1+dot V V)*dot S S)=density T (x σ) (y σ) u v h ω:=by
  dsimp only
  obtain ⟨R,S,U⟩:=lorentz_gram X Y C A ω t
  rw [S,R,U,determinant_reduction _ _ _ _ _ _ A]
  rfl

theorem zero_square(x y u v ω:ℝ)(A:0<r2 x y):
    r2 x y*fluxZero x y u v ω+ω*(x*v-y*u)=0:=by
  unfold fluxZero;field_simp [A.ne'];ring

theorem zero_radicand(x y u v ω:ℝ)(A:0<r2 x y):
    radicand x y u v (fluxZero x y u v ω) ω=(1-ω^2)*(u^2+v^2):=by
  unfold radicand;rw [zero_square _ _ _ _ _ A];ring

theorem reduced_density(x y u v ω T:ℝ)(A:0<r2 x y)(W:0<1-ω^2):
    density T x y u v (fluxZero x y u v ω) ω=T*sqrt (1-ω^2)*sqrt (u^2+v^2):=by
  unfold density
  rw [zero_radicand _ _ _ _ _ A,Real.sqrt_mul W.le];ring

theorem density_lower(x y u v ω h T:ℝ)(W:0≤1-ω^2)(P:0≤T):
    T*sqrt (1-ω^2)*sqrt (u^2+v^2)≤density T x y u v h ω:=by
  rw [mul_assoc,←Real.sqrt_mul W]
  apply mul_le_mul_of_nonneg_left _ P
  apply Real.sqrt_le_sqrt
  unfold radicand
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem phaseDerivative(x y u v h ω T:ℝ)(A:0<radicand x y u v h ω):
    HasDerivAt (fun z=>density T x y u v z ω)
      (T*r2 x y*(r2 x y*h+ω*(x*v-y*u))/sqrt (radicand x y u v h ω)) h:=by
  have D:HasDerivAt (fun z=>radicand x y u v z ω)
      (2*r2 x y*(r2 x y*h+ω*(x*v-y*u))) h:=by
    convert ((((hasDerivAt_id h).const_mul (r2 x y)).add_const (ω*(x*v-y*u))).pow 2).const_add
      ((1-ω^2)*(u^2+v^2)) using 1 <;>simp [radicand] <;>ring
  unfold density
  convert (D.sqrt A.ne').const_mul T using 1
  field_simp [(sqrt_pos.2 A).ne'] <;>ring

theorem angularDerivative(x y u v h ω T:ℝ)(A:0<radicand x y u v h ω):
    HasDerivAt (fun z=>-density T x y u v h z)
      (T*(ω*(u^2+v^2)-(x*v-y*u)*(r2 x y*h+ω*(x*v-y*u)))/sqrt (radicand x y u v h ω)) ω:=by
  have F:=(((hasDerivAt_const ω (1:ℝ)).sub ((hasDerivAt_id ω).pow 2))).mul_const (u^2+v^2)
  have G:=(((hasDerivAt_id ω).mul_const (x*v-y*u)).const_add (r2 x y*h)).pow 2
  have D:HasDerivAt (fun z=>radicand x y u v h z)
      (-2*ω*(u^2+v^2)+2*(x*v-y*u)*(r2 x y*h+ω*(x*v-y*u))) ω:=by
    convert F.add G using 1
    · rfl
    · simp;ring
  unfold density
  convert ((D.sqrt A.ne').const_mul T).neg using 1
  field_simp [(sqrt_pos.2 A).ne'] <;>ring

theorem physical_zero_flux(x y u v ω T:ℝ)(A:0<r2 x y)
    (W:0<1-ω^2)(V:0<u^2+v^2):
    let h:=fluxZero x y u v ω
    HasDerivAt (fun z=>density T x y u v z ω) 0 h ∧
    HasDerivAt (fun z=>-density T x y u v h z)
      (T*ω*sqrt (u^2+v^2)/sqrt (1-ω^2)) ω:=by
  dsimp only
  have R:0<radicand x y u v (fluxZero x y u v ω) ω:=by
    rw [zero_radicand _ _ _ _ _ A];positivity
  obtain D:=phaseDerivative x y u v _ ω T R
  obtain H:=angularDerivative x y u v _ ω T R
  rw [zero_square _ _ _ _ _ A] at D H
  simp only [mul_zero,sub_zero,zero_div] at D H
  refine ⟨D,?_⟩
  rw [zero_radicand _ _ _ _ _ A,Real.sqrt_mul W.le] at H
  convert H using 1
  have S:=Real.sq_sqrt V.le
  field_simp [(sqrt_pos.2 V).ne',(sqrt_pos.2 W).ne']
  rw [S]

#print axioms actual_density
#print axioms physical_zero_flux
end AdS5CFT4.Perturbative.GiantChord
