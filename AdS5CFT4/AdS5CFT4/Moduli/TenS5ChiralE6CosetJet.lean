import AdS5CFT4.Moduli.TenS5ChiralE6Strain
noncomputable section
namespace AdS5CFT4.Moduli.ChiralE6
open Matrix Finset Real ChiralTTGeometry
open ChiralMoving (flowD actual_D0)
open scoped Matrix BigOperators
lemma actual_D27zero(d s p:Vec)(n:Idx):Dweight (flowD d s p 0) n=Dweight d n:=by
 have E:flowD d s p 0=d:=funext (actual_D0 d s p)
 rw [E]
lemma actual_D27invJet(d s p:Vec)(tp:∀i,0<d i)(n:Idx):HasDerivAt (fun x=>(Dweight (flowD d s p x) n)⁻¹) (-logWeight s n*(Dweight d n)⁻¹) 0:=by
 have H:=actual_D27Jet d s p tp n
 apply (H.inv (actual_Dpos _ n).ne').congr_deriv
 rw [actual_D27zero];field_simp [(actual_Dpos d n).ne'] <;>ring
lemma actual_affine_boost_jet(q b:ℝ)(i j:Idx):HasDerivAt (fun x:ℝ=>boost (q+b*x) i j) (b*(X*boost q) i j) 0:=by
 have H:HasDerivAt (fun x:ℝ=>q+b*x) b 0:=by simpa using (((hasDerivAt_id' (0:ℝ)).const_mul b).const_add q)
 have J:HasDerivAt (fun x:ℝ=>boost (q+b*x) i j) ((X*boost q) i j*b) 0:=HasDerivAt.comp_of_eq (0:ℝ) (actual_boost_jet q i j) H (by simp)
 exact J.congr_deriv (by ring)
lemma actual_upper_entry(d:Vec)(χ:ℝ)(i j:Idx):upper d χ i j=Dweight d i*boost (-χ) i j*Dweight d j:=by unfold upper Dmat;rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
lemma actual_lower_entry(d:Vec)(χ:ℝ)(i j:Idx):lower d χ i j=(Dweight d i)⁻¹*boost χ i j*(Dweight d j)⁻¹:=by unfold lower Dinv;rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
def upperJet(d s:Vec)(χ b:ℝ):M27:=Dmat d*(strainMat s*boost (-χ)+boost (-χ)*strainMat s-b•(X*boost (-χ)))*Dmat d
def lowerJet(d s:Vec)(χ b:ℝ):M27:=Dinv d*(-(strainMat s*boost χ)-boost χ*strainMat s+b•(X*boost χ))*Dinv d
/-- Actual original 27 upper matrix component derivative on moving
SL6 exponential path and affine χ path at the measured event. -/
theorem actual_upper_jet(d s p:Vec)(tp:∀i,0<d i)(χ b:ℝ)(i j:Idx):HasDerivAt (fun x=>upper (flowD d s p x) (χ+b*x) i j) (upperJet d s χ b i j) 0:=by
 have E:(fun x:ℝ=>upper (flowD d s p x) (χ+b*x) i j)=(fun x:ℝ=>Dweight (flowD d s p x) i*boost (-χ+(-b)*x) i j*Dweight (flowD d s p x) j):=by
   funext x;rw [actual_upper_entry];have H:-(χ+b*x)= -χ+(-b)*x:=by ring
   rw [H]
 rw [E]
 apply (((actual_D27Jet d s p tp i).fun_mul (actual_affine_boost_jet (-χ) (-b) i j)).fun_mul (actual_D27Jet d s p tp j)).congr_deriv
 unfold upperJet Dmat strainMat
 simp only [actual_D27zero,mul_zero,add_zero,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul];ring
/-- Independent actual lower inverse matrix derivative (not guessed
from the upper formula), same original path and signs. -/
theorem actual_lower_jet(d s p:Vec)(tp:∀i,0<d i)(χ b:ℝ)(i j:Idx):HasDerivAt (fun x=>lower (flowD d s p x) (χ+b*x) i j) (lowerJet d s χ b i j) 0:=by
 have E:(fun x:ℝ=>lower (flowD d s p x) (χ+b*x) i j)=(fun x:ℝ=>(Dweight (flowD d s p x) i)⁻¹*boost (χ+b*x) i j*(Dweight (flowD d s p x) j)⁻¹):=funext (fun x=>actual_lower_entry _ _ i j)
 rw [E]
 apply (((actual_D27invJet d s p tp i).fun_mul (actual_affine_boost_jet χ b i j)).fun_mul (actual_D27invJet d s p tp j)).congr_deriv
 unfold lowerJet Dinv strainMat
 simp only [actual_D27zero,mul_zero,add_zero,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.add_apply,Matrix.sub_apply,Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul];ring
#print axioms actual_D27invJet
#print axioms actual_affine_boost_jet
#print axioms actual_upper_jet
#print axioms actual_lower_jet
end AdS5CFT4.Moduli.ChiralE6
