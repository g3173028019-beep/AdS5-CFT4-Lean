import AdS5CFT4.Moduli.TauKKOffModeBilinear
import AdS5CFT4.Protected.TauKKGlobalModeJet
/-! A real example of the cubic source from the genuine complex
positive-frequency, normalized global AdS5 ground mode of the
degree-one KK scalar (Δ=5, m²L²=5). Unlike the norm contraction,
the complex bilinear of its derivative has no radial sign change. -/
noncomputable section
namespace AdS5CFT4.Moduli.TauOffMode
open AdS5CFT4.Protected KK.ThreeForm KK.ThreeForm.TauQuartic
open AdS5CFT4.Moduli.GlobalKG
open GlobalQuartic (normalizedMode actual_norm_factor normFactor literal_ground_power)
open Complex Real Finset
open scoped BigOperators ComplexConjugate

def extBilinear(L x:ℝ):ℂ:=∑i:Fin 5,∑j:Fin 5,(compactInverse L x i j:ℂ)*
  modeJet L 5 x i*modeJet L 5 x j

theorem actual_external_bilinear {L x:ℝ}(Lp:0<L)(x1:x<1):
    extBilinear L x=((25/L^2*normalizedMode L 5 x^2:ℝ):ℂ):=by
  unfold extBilinear
  rw [show (∑i:Fin 5,∑j:Fin 5,(compactInverse L x i j:ℂ)*modeJet L 5 x i*modeJet L 5 x j)=
    ∑i:Fin 5,(inverseDiag L x i:ℂ)*(modeJet L 5 x i)^2 by
      apply sum_congr rfl;intro i _
      rw [sum_eq_single i]
      · simp [compactInverse,Matrix.diagonal_apply,pow_two,mul_assoc]
      · intro j _ h;simp [compactInverse,Matrix.diagonal_apply,Ne.symm h]
      · simp]
  norm_num [Fin.sum_univ_succ,inverseDiag,modeJet]
  rw [actual_radial_ground_deriv (by norm_num:2≤(5:ℝ)) x1]
  push_cast
  -- Work in complex algebra to preserve the actual positive-frequency phase.
  field_simp [show (L:ℂ)≠0 by exact_mod_cast Lp.ne',
    show (1:ℂ)-(x:ℂ)≠0 by exact_mod_cast (sub_pos.mpr x1).ne']
  ring_nf
  rw [Complex.I_sq]
  ring

def ground(L x:ℝ):ℝ:=normalizedMode L 5 x

theorem ground_pos{L x:ℝ}(Lp:0<L)(x1:x<1):0<ground L x:=by
  unfold ground normalizedMode
  rw [literal_ground_power (by norm_num:2≤(5:ℝ)),actual_norm_factor Lp (by norm_num)]
  positivity

def extProduct(L x:ℝ)(s:RoundFive.S):ℂ:=
  ∑i:Fin 5,∑j:Fin 5,(compactInverse L x i j:ℂ)*
    (Y s*modeJet L 5 x i)*(Y s*modeJet L 5 x j)
def intProduct(L x:ℝ)(s:RoundFive.S):ℂ:=
  ((L^2:ℝ):ℂ)⁻¹*∑i:KK.InternalTwo.Axis,((ground L x:ℂ)*tangentGradient 1 s i)^2

def productBilinear(L x:ℝ)(s:RoundFive.S):ℂ:=extProduct L x s+intProduct L x s

theorem actual_product_bilinear {L x:ℝ}(Lp:0<L)(x1:x<1)(s:RoundFive.S):
    productBilinear L x s=(24/L^2*(ground L x)^2:ℝ)*Y s^2:=by
  have E:extProduct L x s=Y s^2*extBilinear L x:=by
    unfold extProduct extBilinear
    simp only [mul_sum]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _;ring
  have J:intProduct L x s= -(L^2:ℝ)⁻¹*(ground L x:ℂ)^2*Y s^2:=by
    unfold intProduct
    simp_rw [mul_pow,←mul_sum,actual_bilinear_tangent]
    push_cast
    ring
  rw [productBilinear,E,actual_external_bilinear Lp x1,J]
  unfold ground
  push_cast
  ring

#print axioms actual_external_bilinear
#print axioms ground_pos
#print axioms actual_product_bilinear
end AdS5CFT4.Moduli.TauOffMode
