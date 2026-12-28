import AdS5CFT4.Moduli.LargeChargeSU2CylinderMagnon
noncomputable section
namespace AdS5CFT4.Moduli.LargeChargeSU2Cylinder
open Real Matrix
open scoped BigOperators
def Y0:ℝ:=1/sqrt (2*π^2)
lemma Y0sq:Y0^2=1/(2*π^2):=by
  unfold Y0;rw [div_pow,Real.sq_sqrt (show 0≤(2:ℝ)*π^2 by positivity),one_pow]
/-- For any normalized S³ harmonic, the actual root-mass coefficient is constant between insertions. -/
theorem actual_Wmass {L c d t1 t2 lam:ℝ}(hL:0<L)
    (P:productBetween L c d t1 t2=lam/(4*L^2)):
    8*Y0^2*productBetween L c d t1 t2=lam/(π^2*L^2):=by
  rw [Y0sq,P];field_simp [hL.ne',Real.pi_ne_zero] <;> ring

def omega(L lam k:ℝ):ℝ:=sqrt ((k+1)^2/L^2+lam/(π^2*L^2))
theorem actual_dimension {L lam k:ℝ}(hL:0<L)(hlam:0≤lam):
    (L*omega L lam k)^2=(k+1)^2+lam/π^2:=by
  unfold omega;rw [mul_pow,Real.sq_sqrt (by positivity)];field_simp [hL.ne',Real.pi_ne_zero] <;> ring

def neutralPair(lam:ℝ):ℝ:=2*sqrt (1+lam/π^2)
theorem neutral_gap {lam:ℝ}(h:0<lam):2<neutralPair lam:=by
  have S:=Real.sq_sqrt (show 0≤1+lam/π^2 by positivity)
  unfold neutralPair
  nlinarith [Real.sqrt_nonneg (1+lam/π^2),div_pos h (sq_pos_of_pos Real.pi_pos)]
#print axioms actual_Wmass
#print axioms actual_dimension
end AdS5CFT4.Moduli.LargeChargeSU2Cylinder
