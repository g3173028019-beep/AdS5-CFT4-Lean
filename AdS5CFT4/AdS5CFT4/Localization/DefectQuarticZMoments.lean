import AdS5CFT4.Localization.DefectQuarticCauchy
/-! # Independent half-line Cauchy moments
They will integrate the actual worldsheet contact in the opposite
order (z first). A finite set of first/second powers has an exact
linear integral; all terms individually L¹.
-/
open Real Set MeasureTheory Finset Matrix
noncomputable section
namespace AdS5CFT4.Localization.DefectQuarticZMoments
open DefectQuarticCauchy

theorem half1{a:ℝ}(A:0<a):(∫z in Ioi (0:ℝ),k1 a z)=π/(2*a):=by
  have E:=integral_comp_abs (f:=k1 a)
  have H:(fun z:ℝ ↦k1 a |z|)=k1 a:=by funext z;unfold k1 den;rw [sq_abs]
  rw [H,k1_integral A] at E
  linarith [show π/(2*a)=π/a/2 by ring]
theorem half2{a:ℝ}(A:0<a):(∫z in Ioi (0:ℝ),k2 a z)=π/(4*a^3):=by
  have E:=integral_comp_abs (f:=k2 a)
  have H:(fun z:ℝ ↦k2 a |z|)=k2 a:=by funext z;unfold k2 den;rw [sq_abs]
  rw [H,k2_integral A] at E
  linarith [show π/(4*a^3)=π/(2*a^3)/2 by ring]

def lin(a c e:Fin 3→ℝ)(z:ℝ):ℝ:=∑ i:Fin 3,(c i*k1 (a i) z+e i*k2 (a i) z)
def value(a c e:Fin 3→ℝ):ℝ:=∑ i:Fin 3,(c i/(2*a i)+e i/(4*(a i)^3))
theorem lin_L1(a c e:Fin 3→ℝ)(A:∀i,0<a i):IntegrableOn (lin a c e) (Ioi 0):=by
  unfold lin
  exact integrable_finsetSum _ (fun i _ ↦
    (((k1_integrable (A i)).const_mul (c i)).add ((k2_integrable (A i)).const_mul (e i))).integrableOn)
theorem lin_integral(a c e:Fin 3→ℝ)(A:∀i,0<a i):
    (∫z in Ioi (0:ℝ),lin a c e z)=π*value a c e:=by
  unfold lin value
  have H(i:Fin 3):IntegrableOn (fun z ↦c i*k1 (a i) z+e i*k2 (a i) z) (Ioi 0):=
    (((k1_integrable (A i)).const_mul (c i)).add ((k2_integrable (A i)).const_mul (e i))).integrableOn
  rw [integral_finsetSum _ (fun i _ ↦H i),mul_sum]
  apply sum_congr rfl
  intro i I
  rw [integral_add ((k1_integrable (A i)).integrableOn.const_mul (c i))
    ((k2_integrable (A i)).integrableOn.const_mul (e i)),integral_const_mul,integral_const_mul,half1 (A i),half2 (A i)]
  ring

#print axioms half1
#print axioms half2
#print axioms lin_integral
end AdS5CFT4.Localization.DefectQuarticZMoments
