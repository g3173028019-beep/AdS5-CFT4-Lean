import AdS5CFT4.Gauge.RNHelicalReducedAction
/-! End-to-end selected IR BF certificate. In the genuine
equal-charge canonical Abelian truncation, the original electric
frame gives E and the mixed-Cartan reduction fixes 2α. The true
helical Maxwell + KK Euler rows reduce to the mass pencil
for a selected eigenmode. This is not a claim that every physical
mode or any exterior RN background is dynamically stable. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNHelical
open Real Matrix
open AdS5CFT4.Gauge.CartanChiral (Pnt exterior)
open AdS5CFT4.Moduli.Charge
theorem signed_helicity_onto(k:ℝ):momentum (k/sqrt 2)=k:=by
  unfold momentum
  field_simp [(sqrt_pos.mpr (by norm_num:0<(2:ℝ))).ne']
theorem physical_k_margin(k:ℝ): -(297/100:ℝ)<lowerMass electric (coupling 1) k:=by
  rw [←signed_helicity_onto k]
  exact sugra_uniform_margin (k/sqrt 2)
theorem both_sugra_roots_margin {k m:ℝ}(H:(rawPencil electric (coupling 1) k m).det=0):
    1/400<1/4+m/12:=by
  rcases (true_mass_roots electric (coupling 1) k m).mp H with H|H
  · rw [H];linarith [physical_k_margin k]
  · rw [H];linarith [physical_k_margin k,mass_order electric (coupling 1) k]
theorem actual_rows_to_mass {E α k m a K:ℝ}
    (N:a≠0∨K≠0)
    (X:(m-k^2-cs E α k)*a+E*K=0)
    (Y:E*m*a+(m-k^2)*K=0):(rawPencil E α k m).det=0:=by
  rw [raw_det]
  unfold polynomial
  rcases N with A|B
  · have P:((m-k^2-cs E α k)*(m-k^2)-E^2*m)*a=0:=by
      linear_combination (m-k^2)*X-E*Y
    exact (mul_eq_zero.mp P).resolve_right A
  · have P:((m-k^2-cs E α k)*(m-k^2)-E^2*m)*K=0:=by
      linear_combination (m-k^2-cs E α k)*Y-E*m*X
    exact (mul_eq_zero.mp P).resolve_right B
theorem true_IR_sugra_BF {H A m k a K:ℝ}(hp:0<H)(ap:0<A)(ext:A^2=6*H^6)
    {P:Pnt}(Pz:0<P 1)(N:a≠0∨K≠0)
    (X:(m-k^2-cs (((P 1)^2/ellSq 1)*exterior (throatPotential H A) P 0 1) (coupling 1) k)*a+
      (((P 1)^2/ellSq 1)*exterior (throatPotential H A) P 0 1)*K=0)
    (Y:(((P 1)^2/ellSq 1)*exterior (throatPotential H A) P 0 1)*m*a+(m-k^2)*K=0):
    1/400<1/4+m/12:=by
  rw [original_electric_frame hp ap ext Pz] at X Y
  exact both_sugra_roots_margin (actual_rows_to_mass N X Y)
#print axioms true_IR_sugra_BF
#print axioms both_sugra_roots_margin
end AdS5CFT4.Gauge.RNHelical
