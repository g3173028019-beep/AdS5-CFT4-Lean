import AdS5CFT4.SUSY.PWMMInstantonMatrix
import AdS5CFT4.SUSY.PWMMInstantonPotential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-! Physical Euclidean time t on the round cylinder:
r=exp(2t/R), X=-2Y/R. Actual coordinate derivatives equal
the independent original magnetic matrix curvature.
All SO(6) fields and A_t are zero. -/
noncomputable section
namespace AdS5CFT4.SUSY.PWMM.Instanton
open Matrix Finset
open scoped BigOperators Matrix

def rad (R t:ℝ):ℝ:=Real.exp (2/R*t)
def Y (r:ℝ):XYZ 3:=triplet (a r) (b r) (d₁ r) (d₂ r) (d₃ r)
def Yd (r:ℝ):XYZ 3:=flow (a r) (b r) (d₁ r) (d₂ r) (d₃ r)
def X (R t:ℝ):XYZ 3:=fun i=>-(α R) • Y (rad R t) i
def V (R t:ℝ):XYZ 3:=fun i=>-(α R)^2 • Yd (rad R t) i

lemma rad_jet (R t:ℝ):HasDerivAt (rad R) (rad R t*(2/R)) t:=by
  unfold rad
  simpa using ((hasDerivAt_id t).const_mul (2/R)).exp

lemma compose_jet (R t:ℝ) (h k:ℝ→ℝ)
    (H:HasDerivAt h (k (rad R t)/rad R t) (rad R t)):
    HasDerivAt (fun x=>h (rad R x)) ((2/R)*k (rad R t)) t := by
  convert H.comp t (rad_jet R t) using 1
  · rfl
  field_simp [Real.exp_pos (2/R*t) |>.ne',show rad R t≠0 from (Real.exp_pos _).ne'] <;> ring

theorem actual_Y_jet (R t:ℝ) (i j k:Fin 3) :
    HasDerivAt (fun t:ℝ=>Y (rad R t) i j k)
      (α R * Yd (rad R t) i j k) t := by
  have H:0<rad R t:=Real.exp_pos _
  have A:HasDerivAt (fun t:ℝ=>(a (rad R t):ℂ)) (α R*(va (rad R t):ℂ)) t := by
    simpa [α] using (compose_jet R t a va (ladder_a H)).ofReal_comp
  have B:HasDerivAt (fun t:ℝ=>(b (rad R t):ℂ)) (α R*(vb (rad R t):ℂ)) t := by
    simpa [α] using (compose_jet R t b vb (ladder_b H)).ofReal_comp
  have D:HasDerivAt (fun t:ℝ=>(d₁ (rad R t):ℂ)) (α R*(v₁ (rad R t):ℂ)) t := by
    simpa [α] using (compose_jet R t d₁ v₁ (cartan₁ H)).ofReal_comp
  have E:HasDerivAt (fun t:ℝ=>(d₂ (rad R t):ℂ)) (α R*(v₂ (rad R t):ℂ)) t := by
    simpa [α] using (compose_jet R t d₂ v₂ (cartan₂ H)).ofReal_comp
  have F:HasDerivAt (fun t:ℝ=>(d₃ (rad R t):ℂ)) (α R*(v₃ (rad R t):ℂ)) t := by
    simpa [α] using (compose_jet R t d₃ v₃ (cartan₃ H)).ofReal_comp
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [Y,Yd,flow,triplet,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.diagonal_apply,
      va,vb,v₁,v₂,v₃,map_add,map_sub,map_mul,map_div,map_one,map_ofNat,map_pow] <;>
    norm_num <;>
    first | exact hasDerivAt_const _ _ | simpa [va,vb,v₁,v₂,v₃] using D |
      simpa [va,vb,v₁,v₂,v₃] using E | simpa [va,vb,v₁,v₂,v₃] using F |
      (convert A.div_const 2 using 1 <;> (try funext x) <;> simp [va] <;> ring; done) |
      (convert B.div_const 2 using 1 <;> (try funext x) <;> simp [vb] <;> ring; done) |
      (convert (A.const_mul (-Complex.I)).div_const 2 using 1 <;> (try funext x) <;> simp [va] <;> ring; done) |
      (convert (A.const_mul Complex.I).div_const 2 using 1 <;> (try funext x) <;> simp [va] <;> ring; done) |
      (convert (B.const_mul (-Complex.I)).div_const 2 using 1 <;> (try funext x) <;> simp [vb] <;> ring; done) |
      (convert (B.const_mul Complex.I).div_const 2 using 1 <;> (try funext x) <;> simp [vb] <;> ring; done)

theorem actual_X_jet (R t:ℝ) (i j k:Fin 3):
    HasDerivAt (fun t=>X R t i j k) (V R t i j k) t := by
  convert (actual_Y_jet R t i j k).const_mul (-(α R)) using 1
  · rfl
  · simp [V,pow_two];ring

theorem actual_selfdual (R t:ℝ) (i:Fin 3):V R t i=magnetic R (X R t) i := by
  unfold X V Y Yd
  rw [physical_magnetic_toda]

#print axioms actual_Y_jet
#print axioms actual_X_jet
#print axioms actual_selfdual
end AdS5CFT4.SUSY.PWMM.Instanton
