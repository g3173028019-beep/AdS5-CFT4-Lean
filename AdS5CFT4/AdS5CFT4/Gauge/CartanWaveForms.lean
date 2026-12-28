import AdS5CFT4.Gauge.RMaxwell
/-! Weak-field cross-Cartan wave. All quantities refer to the unit SO(2)
sources in the neutral black D3 EF frame. Coordinate order (v,r,x¹,x²,x⁰)
is an even permutation of the original oriented static chart. The physical
CS coefficient C=L/g₅² is the independently calibrated mixed Cartan
covariant inflow (three times the six-permutation consistent coefficient).
Keep the CS term linear in the external magnetic source. -/
noncomputable section
namespace AdS5CFT4.Gauge.CartanWave
open Complex Filter AdS5CFT4.Moduli.Black
open scoped Topology

abbrev Idx := Fin 5
abbrev Two := Idx → Idx → ℂ
def ix (i:Idx):Ix := if i=0 then .v else if i=1 then .r else
  if i=2 then .x 1 else if i=3 then .x 2 else .x 0
def waveTwo (a b e:ℂ):Two := fun i j=>RCurrent.two a b e (ix i) (ix j)
def magnet (B:ℂ):Two := fun i j=>if i=2 ∧ j=3 then B else if i=3 ∧ j=2 then -B else 0
/-- Ordered 2+2 shuffle, precisely the original exterior-product component. -/
def wedge (F G:Two) (i j k l:Idx):ℂ :=
  F i j*G k l-F i k*G j l+F i l*G j k+F k l*G i j-F j l*G i k+F j k*G i l
theorem real_CS_slots (a b e B:ℂ):
    wedge (waveTwo a b e) (magnet B) 1 2 3 4=B*b ∧
    wedge (waveTwo a b e) (magnet B) 0 2 3 4=B*e ∧
    wedge (waveTwo a b e) (magnet B) 0 1 2 4=0 ∧
    wedge (waveTwo a b e) (magnet B) 0 1 3 4=0 ∧
    wedge (waveTwo a b e) (magnet B) 0 1 2 3= -B*a:=by
  norm_num [waveTwo,ix,wedge,magnet,RCurrent.two]
  <;> repeat' constructor <;> try ring <;> simp

/-- Actual complementary raised-two-form Hodge components, including the
orientation sign of the ascending complementary pair. -/
def hodge234 (L g2 r f:ℝ) (a b e:ℂ):ℂ :=
  -RCurrent.density L g2 r f a b e .r .v
def hodge023 (L g2 r f:ℝ) (a b e:ℂ):ℂ :=
  RCurrent.density L g2 r f a b e .r (.x 0)
def hodge123 (L g2 r f:ℝ) (a b e:ℂ):ℂ :=
  -RCurrent.density L g2 r f a b e .v (.x 0)
def rho (L g2 r:ℝ) (a:ℂ):ℂ := ((r/L)^3/g2:ℝ)*a
def J (L g2 r f:ℝ) (b e:ℂ):ℂ := -((r/L/g2:ℝ):ℂ)*(e+f*b)
def W (L g2 r:ℝ) (b:ℂ):ℂ := ((r/L/g2:ℝ):ℂ)*b

theorem actual_hodge {L r:ℝ} (hl:0<L) (hr:0<r) (g2 f:ℝ) (a b e:ℂ):
    hodge234 L g2 r f a b e=rho L g2 r a ∧
    hodge023 L g2 r f a b e= -J L g2 r f b e ∧
    hodge123 L g2 r f a b e= -W L g2 r b:=by
  obtain ⟨A,B,D⟩:=RCurrent.maxwell_rows hl hr g2 f a b e
  exact ⟨A,by unfold hodge023 J;linear_combination -B,congrArg Neg.neg D⟩

/-- Actual d* of a field with e^{sv+ikx⁰} dependence. The three
nonzero four-slots are ordinary signed coordinate derivatives at v=x⁰=0. -/
def amp (s k:ℂ) (v z:ℝ):ℂ := Complex.exp (s*v+ I*k*z)
theorem amp_v (s k:ℂ):HasDerivAt (fun v:ℝ=>amp s k v 0) s 0:=by
  have H:=(((hasDerivAt_id' (0:ℝ)).ofReal_comp).const_mul s).cexp
  simpa [amp] using H
theorem amp_z (s k:ℂ):HasDerivAt (fun z:ℝ=>amp s k 0 z) (I*k) 0:=by
  have H:=(((hasDerivAt_id' (0:ℝ)).ofReal_comp).const_mul (I*k)).cexp
  simpa [amp] using H

def dStar0 (s k:ℂ) (u v w:ℝ→ℂ) (r:ℝ):ℂ :=
  deriv u r-deriv (fun z=>amp s k 0 z*w r) 0
def dStar1 (s k:ℂ) (u v w:ℝ→ℂ) (r:ℝ):ℂ :=
  deriv (fun t=>amp s k t 0*u r) 0-deriv (fun z=>amp s k 0 z*v r) 0
def dStar4 (s k:ℂ) (u v w:ℝ→ℂ) (r:ℝ):ℂ :=
  deriv (fun t=>amp s k t 0*w r) 0-deriv v r

/-- The radial Maxwell constraint is an actual omitted-r equation of
d*F+C F_other∧F_B, not an assumed boundary hydrodynamic equation.
The two evolution equations follow from the same signed components. -/
theorem actual_Maxwell (s k C B a b e:ℂ) (ρ j w:ℝ→ℂ) (r:ℝ) (D:DifferentiableAt ℝ j r):
    dStar0 s k ρ (-j) (-w) r+C*wedge (waveTwo a b e) (magnet B) 1 2 3 4=
      deriv ρ r+I*k*w r+C*B*b ∧
    dStar1 s k ρ (-j) (-w) r+C*wedge (waveTwo a b e) (magnet B) 0 2 3 4=
      s*ρ r+I*k*j r+C*B*e ∧
    dStar4 s k ρ (-j) (-w) r+C*wedge (waveTwo a b e) (magnet B) 0 1 2 3=
      deriv j r-s*w r-C*B*a:=by
  have A:=real_CS_slots a b e B
  rw [dStar0,dStar1,dStar4,A.1,A.2.1,A.2.2.2.2]
  rw [((amp_z s k).mul_const ((-w) r)).deriv,
    ((amp_v s k).mul_const (ρ r)).deriv,
    ((amp_z s k).mul_const ((-j) r)).deriv,
    ((amp_v s k).mul_const ((-w) r)).deriv]
  have E:deriv (-j) r= -deriv j r:=D.hasDerivAt.neg.deriv
  rw [E]
  simp <;> repeat' constructor <;> try ring <;> simp
#print axioms real_CS_slots
#print axioms actual_hodge
#print axioms actual_Maxwell
end AdS5CFT4.Gauge.CartanWave
