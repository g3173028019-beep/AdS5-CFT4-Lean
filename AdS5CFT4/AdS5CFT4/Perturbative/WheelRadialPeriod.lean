import AdS5CFT4.Perturbative.WheelRadialGreen
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-! # Exact real three-radius wheel mode integral

One projective radius is fixed to one. The other three logarithmic radii
range over ℝ. Two independent paths of two edges meet at the opposite
vertex; the two convolutions give a square, evaluated without a radial
ordering ansatz. The final factor is 5/(2 k³). -/
noncomputable section
namespace AdS5CFT4.Perturbative.Wheel
open Real Set MeasureTheory
set_option linter.unusedSimpArgs false

def tailMoment (r:ℝ) (n:ℕ) (y:ℝ) :=y^n*exp (-(r*y))
theorem tail_value {r:ℝ} (R:0<r) (n:ℕ) :
    IntegrableOn (tailMoment r n) (Ioi 0) ∧
    (∫y in Ioi 0,tailMoment r n y)= (1/r)^(n+1)*(n.factorial:ℝ):=by
  have A:=integral_rpow_mul_exp_neg_mul_Ioi (a:=(n:ℝ)+1) (by positivity) R
  simp only [add_sub_cancel_right,Real.rpow_natCast,Gamma_nat_eq_factorial] at A
  rw [show (n:ℝ)+1=(↑(n+1):ℝ) by simp,Real.rpow_natCast] at A
  have N:(1/r)^(n+1)*(n.factorial:ℝ)≠0:=by positivity
  exact ⟨Integrable.of_integral_ne_zero (by simpa only [tailMoment,A] using N),A⟩

def meet (k y:ℝ) :=(green k y*(|y|+1/k))^2
theorem half_meet {k:ℝ} (K:0<k) : (∫y in Ioi 0,meet k y)=5/(4*k^3):=by
  let r:=2*k;have R:0<r:=by dsimp [r];positivity
  obtain ⟨I0,J0⟩:=tail_value R 0
  obtain ⟨I1,J1⟩:=tail_value R 1
  obtain ⟨I2,J2⟩:=tail_value R 2
  have E:EqOn (meet k) (fun y=>tailMoment r 2 y+(2/k)*tailMoment r 1 y+((1/k)^2)*tailMoment r 0 y) (Ioi 0):=by
    intro y H;change 0<y at H;unfold meet green tailMoment;dsimp
    rw [abs_of_pos H,mul_pow,←Real.exp_nat_mul];norm_num only [Nat.cast_ofNat];rw [show (2:ℝ)*(-k*y)= -(r*y) by dsimp [r];ring];ring
  have Ia : IntegrableOn (fun y=>tailMoment r 2 y+(2/k)*tailMoment r 1 y) (Ioi 0):=I2.add (I1.const_mul _)
  have Ib : IntegrableOn (fun y=>((1/k)^2)*tailMoment r 0 y) (Ioi 0):=I0.const_mul _
  have Ic : IntegrableOn (fun y=>(2/k)*tailMoment r 1 y) (Ioi 0):=I1.const_mul _
  rw [setIntegral_congr_fun measurableSet_Ioi E,integral_add Ia Ib,
      integral_add I2 Ic,integral_const_mul,integral_const_mul,J0,J1,J2]
  norm_num [r];field_simp [K.ne'];ring

theorem meet_integral {k:ℝ} (K:0<k) : Integrable (meet k) ∧ (∫y:ℝ,meet k y)=5/(2*k^3):=by
  have R:=half_meet K
  have E:(∫y in Iic 0,meet k y)=(∫y in Ioi 0,meet k y):=by
    simpa [meet,green] using (integral_comp_neg_Ioi 0 (meet k)).symm
  have U: IntegrableOn (meet k) (Ioi 0):=Integrable.of_integral_ne_zero (by rw [R];positivity)
  have V: IntegrableOn (meet k) (Iic 0):=Integrable.of_integral_ne_zero (by rw [E,R];positivity)
  refine ⟨by simpa only [Iic_union_Ioi,integrableOn_univ] using V.union U,?_⟩
  rw [←intervalIntegral.integral_Iic_add_Ioi V U,E,R];ring

def fourEdges (k x y z:ℝ) :=green k x*green k (y-x)*green k (z-y)*green k z
theorem paths (k x y z:ℝ) : fourEdges k x y z=path2 k y x*path2 k y z:=by
  unfold fourEdges path2 green;rw [abs_sub_comm z y];ring
theorem radial_cycle {k:ℝ} (K:0<k) : (∫ y:ℝ,∫ x:ℝ,∫ z:ℝ,fourEdges k x y z)=5/(2*k^3):=by
  simp_rw [paths,integral_const_mul,integral_mul_const,radial_two K,←sq]
  exact (meet_integral K).2

end AdS5CFT4.Perturbative.Wheel
#print axioms AdS5CFT4.Perturbative.Wheel.radial_cycle
