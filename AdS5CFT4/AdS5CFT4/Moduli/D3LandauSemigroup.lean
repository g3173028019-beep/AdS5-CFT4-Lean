import AdS5CFT4.Moduli.D3MagneticInitial
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! Exact magnetic phase and the genuine convolution semigroup law on
the entire unbounded plane. Together with the heat equation and delta
initial data this constructs the orbital heat propagator used in the
one-loop determinant; its diagonal is not postulated as a spectrum. -/
noncomputable section
namespace AdS5CFT4.Moduli.Schwinger
open Real MeasureTheory Filter Set
open scoped BigOperators
abbrev MP := Fin 2→ℝ

def magExponent (B k : ℝ) (x y : MP) : ℂ :=
  -(k:ℂ)*(((x 0:ℂ)-y 0)^2+((x 1:ℂ)-y 1)^2) +
  Complex.I * B/2*((x 1:ℂ)*y 0-(x 0:ℂ)*y 1)
def propagator (B s : ℝ) (x y : MP) := (amp B s:ℂ)*Complex.exp (magExponent B (width B s) x y)

theorem heat_diagonal (B s:ℝ) (x:MP) : propagator B s x x = (mkernel B s 0 0:ℝ) := by
  simp [propagator,magExponent,mkernel,mul_comm (x 0:ℂ) (x 1:ℂ)]

def linearCoeff (B u v:ℝ) (x y:MP) : Fin 2→ℂ :=
  ![2*(u:ℂ)*x 0+2*v*y 0+Complex.I*B/2*((x 1:ℂ)-y 1),
    2*(u:ℂ)*x 1+2*v*y 1+Complex.I*B/2*((y 0:ℂ)-x 0)]
def constantCoeff (u v:ℝ) (x y:MP) : ℂ :=
  -(u:ℂ)*((x 0:ℂ)^2+(x 1:ℂ)^2)-v*((y 0:ℂ)^2+(y 1:ℂ)^2)

theorem magnetic_convolution_polynomial (B u v:ℝ) (x z y:MP) :
    magExponent B u x z+magExponent B v z y=
    constantCoeff u v x y+ (-(↑(u+v):ℂ)*(∑ i,(z i:ℂ)^2)+∑i,linearCoeff B u v x y i*z i) := by
  simp [magExponent,constantCoeff,linearCoeff,Fin.sum_univ_two]
  push_cast; ring

theorem heat_width_add {B s t:ℝ} (hb:0<B) (hs:0<s) (ht:0<t) :
    width B (s+t)=(width B s*width B t+B^2/16)/(width B s+width B t) ∧
    amp B s*amp B t*π/(width B s+width B t)=amp B (s+t) := by
  have ss := Real.sinh_pos_iff.mpr (mul_pos hb hs)
  have st := Real.sinh_pos_iff.mpr (mul_pos hb ht)
  have cs := Real.cosh_pos (B*s); have ct := Real.cosh_pos (B*t)
  unfold width amp
  rw [mul_add,Real.sinh_add,Real.cosh_add]
  constructor <;> field_simp <;> ring

private theorem exp_collapse {B u v : ℝ} (h:0<u+v) (x y:MP) :
    constantCoeff u v x y + (∑i,linearCoeff B u v x y i^2)/(4*(↑(u+v):ℂ)) =
      magExponent B ((u*v+B^2/16)/(u+v)) x y := by
  have p : (u:ℂ)+v≠0 := by exact_mod_cast h.ne'
  simp only [constantCoeff,magExponent,linearCoeff,Fin.sum_univ_two,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_fin_one]
  push_cast; field_simp [p]
  ring_nf
  simp [Complex.I_sq]; ring

theorem magnetic_semigroup {B s t:ℝ} (hb:0<B) (hs:0<s) (ht:0<t) (x y:MP) :
    (∫ z:MP,propagator B s x z*propagator B t z y)=propagator B (s+t) x y := by
  let u:=width B s; let v:=width B t
  have hu : 0<u := (amp_width hb hs).2.1
  have hv : 0<v := (amp_width hb ht).2.1
  have hp : 0<u+v := add_pos hu hv
  let c:=linearCoeff B u v x y
  let d:=constantCoeff u v x y
  have eqn (z:MP) : propagator B s x z*propagator B t z y =
      (amp B s*amp B t:ℝ)*Complex.exp d*
      Complex.exp (-(↑(u+v):ℂ)*(∑i,(z i:ℂ)^2)+∑i,c i*z i) := by
    unfold propagator; push_cast
    rw [mul_mul_mul_comm,←Complex.exp_add,magnetic_convolution_polynomial,Complex.exp_add]; dsimp [u,v,c,d]; push_cast; ring
  simp_rw [eqn]
  rw [integral_const_mul,GaussianFourier.integral_cexp_neg_mul_sum_add (by simpa using hp) c]
  have gd : (Fintype.card (Fin 2):ℂ)/2=1 := by norm_num
  rw [gd,Complex.cpow_one]
  obtain ⟨w,a⟩:=heat_width_add hb hs ht
  have ww := exp_collapse (B:=B) hp x y
  rw [←w] at ww
  unfold propagator
  calc
    _ = ↑(amp B s*amp B t*π/(u+v))*Complex.exp (d+(∑i,c i^2)/(4*(↑(u+v):ℂ))) := by
      rw [Complex.exp_add]; push_cast; ring
    _ = _ := by rw [a,ww]

#print axioms magnetic_semigroup
end AdS5CFT4.Moduli.Schwinger
